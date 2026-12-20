#!/usr/bin/env python3
"""bk_relay — a hand-run relay between this checkout and a remote collaborator.

The collaborator (a model session with no Lean + mathlib of its own, and no
push access) leaves git bundles in an inbox folder. You run one command here;
it shows what came in and either pushes the branch so CI builds it (`ship`)
or builds it here and writes a report to an outbox folder (`round`). The
collaborator reads CI's public log, or the report. Nothing runs unless you run
it: there is no watcher.

    make bk-ship       fast-forward the bundle's branch and push it; CI builds it
                       (the working tree is not touched)
    make bk-doctor     what is installed, what is missing, how to fix it
    make bk            pull the newest bundle, build here, write the report
    make bk-pull       only show + fast-forward what is in the inbox
    make bk-check      only build + report on the current checkout
    make bk-job JOB=x  run a named long computation from bk/jobs.toml
    make bk-status     what is in the inbox and outbox

Folders (override the root with BK_RUN):

    ~/bk_run/inbox/konigsberg_*.bundle   in:  branches to build
    ~/bk_run/inbox/done/                 bundles already pulled
    ~/bk_run/outbox/latest.md            out: the newest report
    ~/bk_run/outbox/check-<branch>-<sha>.md, job-<name>-<time>.log, doctor.md
    ~/bk_run/outbox/konigsberg_<branch>.bundle   out: your own commits

What `check` does, in order: `lake build` in formal/ (the whole library,
against the pinned mathlib); `lake env lean` on each file in bk/scratch/
(work in progress, not part of the library, one verdict per file); the trust
gates; the live axiom gate. A failing step does not stop the later ones, and
the report says which steps failed and shows the compiler's own lines.

Only the standard library is used, so this runs before `uv sync` has.
"""
from __future__ import annotations

import argparse
import datetime as dt
import os
import platform
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
SCRATCH = ROOT / "bk" / "scratch"
JOBS = ROOT / "bk" / "jobs.toml"
RELAY_REF = "refs/relay/"
BUNDLE_GLOB = "konigsberg_*.bundle"
# Lines of a step's output kept in the report when the step passed / failed.
TAIL_OK = 12
TAIL_FAIL = 160


def run_root() -> Path:
    return Path(os.environ.get("BK_RUN", "~/bk_run")).expanduser()


def inbox() -> Path:
    return run_root() / "inbox"


def outbox() -> Path:
    return run_root() / "outbox"


@dataclass
class Step:
    name: str
    cmd: list[str]
    code: int | None
    seconds: float
    output: str
    note: str = ""

    @property
    def ok(self) -> bool:
        return self.code == 0

    @property
    def verdict(self) -> str:
        if self.code is None:
            return "SKIPPED"
        return "ok" if self.code == 0 else f"FAILED (exit {self.code})"


@dataclass
class Report:
    title: str
    head: list[str] = field(default_factory=list)
    steps: list[Step] = field(default_factory=list)
    no_lean: bool = False

    def failed(self) -> list[str]:
        return [s.name for s in self.steps if s.code not in (0, None)]

    def summary(self) -> str:
        """One line a reader can act on; never "ok" when Lean did not run."""
        if self.failed():
            return "FAILED: " + ", ".join(self.failed())
        if self.no_lean:
            return "LEAN DID NOT RUN (no toolchain): nothing was compiled. Other steps ok."
        return "ALL STEPS OK"

    def render(self) -> str:
        lines = [f"# {self.title}", ""]
        lines += [f"- {h}" for h in self.head]
        lines += ["", "| step | verdict | seconds |", "|---|---|---|"]
        for s in self.steps:
            lines.append(f"| {s.name} | {s.verdict} | {s.seconds:.0f} |")
        lines += ["", self.summary(), ""]
        for s in self.steps:
            lines += [f"## {s.name} — {s.verdict}", ""]
            if s.note:
                lines += [s.note, ""]
            if s.cmd:
                lines += ["`" + " ".join(s.cmd) + "`", ""]
            body = pick_lines(s.output, TAIL_OK if s.ok else TAIL_FAIL, errors=not s.ok)
            if body:
                lines += ["```", *body, "```", ""]
        return "\n".join(lines) + "\n"


def pick_lines(output: str, limit: int, *, errors: bool) -> list[str]:
    """The lines worth sending back: on failure the compiler's error lines with
    the lines after each (Lean prints the goal there), else just the tail."""
    lines = output.rstrip().splitlines()
    if len(lines) <= limit:
        return lines
    if not errors:
        return [f"... ({len(lines) - limit} lines above)", *lines[-limit:]]
    keep: set[int] = set()
    for i, line in enumerate(lines):
        if "error" in line.lower():
            keep.update(range(i, min(i + 12, len(lines))))
        if len(keep) >= limit:
            break
    keep.update(range(max(len(lines) - 15, 0), len(lines)))
    out: list[str] = []
    prev = -1
    for i in sorted(keep):
        if i != prev + 1:
            out.append("...")
        out.append(lines[i])
        prev = i
    return out


def sh(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    name: str = "",
    timeout: float | None = None,
    echo: bool = True,
    env: dict[str, str] | None = None,
) -> Step:
    """Run a command, stream it to the terminal, keep the output for the report."""
    if echo:
        print("+", " ".join(cmd), flush=True)
    start = time.time()
    chunks: list[str] = []
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=cwd or ROOT,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
        )
    except FileNotFoundError:
        return Step(name or cmd[0], cmd, 127, 0.0, f"{cmd[0]}: not found on PATH")
    assert proc.stdout is not None
    try:
        for line in proc.stdout:
            chunks.append(line)
            if echo:
                sys.stdout.write(line)
                sys.stdout.flush()
            if timeout is not None and time.time() - start > timeout:
                proc.kill()
                chunks.append(f"\n[relay] stopped after {timeout:.0f} s (timeout)\n")
                break
        code = proc.wait()
    except KeyboardInterrupt:
        proc.kill()
        proc.wait()
        chunks.append("\n[relay] interrupted from the keyboard\n")
        code = 130
    return Step(name or cmd[0], cmd, code, time.time() - start, "".join(chunks))


def git(*args: str, cwd: Path | None = None) -> tuple[int, str]:
    proc = subprocess.run(
        ["git", *args], cwd=cwd or ROOT, capture_output=True, text=True, check=False
    )
    return proc.returncode, (proc.stdout + proc.stderr).strip()


def branch() -> str:
    return git("rev-parse", "--abbrev-ref", "HEAD")[1]


def short_sha(ref: str = "HEAD") -> str:
    return git("rev-parse", "--short=10", ref)[1]


def dirty() -> list[str]:
    out = git("status", "--porcelain", "--untracked-files=no")[1]
    return [line for line in out.splitlines() if line.strip()]


def write_out(name: str, text: str) -> Path:
    outbox().mkdir(parents=True, exist_ok=True)
    path = outbox() / name
    path.write_text(text, encoding="utf-8")
    return path


def stamp() -> str:
    return dt.datetime.now().astimezone().strftime("%Y-%m-%d %H:%M %Z")


# ---------------------------------------------------------------- doctor


def tool_version(cmd: list[str], cwd: Path | None = None) -> str | None:
    if shutil.which(cmd[0]) is None:
        return None
    try:
        proc = subprocess.run(
            cmd, cwd=cwd or ROOT, capture_output=True, text=True, check=False, timeout=120
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    text = (proc.stdout + proc.stderr).strip().splitlines()
    return text[0] if text and proc.returncode == 0 else None


def mathlib_built() -> bool:
    lib = FORMAL / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib"
    return any(lib.rglob("Mathlib.olean")) if lib.exists() else False


def doctor() -> int:
    want = (FORMAL / "lean-toolchain").read_text().strip()
    rows: list[tuple[str, str, str]] = []  # (item, state, fix)

    def row(item: str, state: str | None, fix: str) -> None:
        rows.append((item, state or "MISSING", "" if state else fix))

    row("git", tool_version(["git", "--version"]), "xcode-select --install")
    row("uv", tool_version(["uv", "--version"]),
        "curl -LsSf https://astral.sh/uv/install.sh | sh")
    elan_fix = ("brew install elan-init" if sys.platform == "darwin" and shutil.which("brew")
                else "see https://lean-lang.org/install/ (elan), then open a new terminal")
    row("elan", tool_version(["elan", "--version"]), elan_fix)
    lake = tool_version(["lake", "--version"], cwd=FORMAL)
    row(f"lake / Lean ({want})", lake, "installed by elan on first `lake` call in formal/")
    row("mathlib oleans (formal/.lake)", "present" if mathlib_built() else None,
        "make lean-setup        (downloads the prebuilt cache, about 5 GB, then builds)")
    geng = shutil.which("geng") or shutil.which("nauty-geng")
    row("nauty geng (empirical tier only)", geng, "make deps")
    inbox().mkdir(parents=True, exist_ok=True)
    outbox().mkdir(parents=True, exist_ok=True)
    row("inbox / outbox", str(run_root()), "")
    bkdb = run_root() / "bkdb"
    bk_head = git("log", "-1", "--format=%h %s", cwd=bkdb)[1] if (bkdb / ".git").exists() else None
    row("bkdb checkout (for bk-job)", bk_head,
        f"git clone https://github.com/brianrabern/bkdb {bkdb}")
    width = max(len(r[0]) for r in rows)
    lines = [f"# bk-doctor — {stamp()} — {platform.node()}", "",
             f"- repo: {ROOT} on `{branch()}` at `{short_sha()}`",
             f"- machine: {platform.system()} {platform.machine()}, {os.cpu_count()} cores",
             "", "```"]
    for item, state, fix in rows:
        lines.append(f"{item.ljust(width)}  {state}")
        if fix:
            lines.append(f"{' ' * width}  fix: {fix}")
    lines.append("```")
    missing = [r[0] for r in rows if r[1] == "MISSING"]
    need = [m for m in missing if "geng" not in m and "bkdb" not in m]
    lines += ["", "READY for `make bk`." if not need
              else "NOT READY for `make bk`: " + ", ".join(need)]
    text = "\n".join(lines) + "\n"
    print(text)
    print("report:", write_out("doctor.md", text))
    return 0 if not need else 1


# ---------------------------------------------------------------- pull


def bundle_heads(bundle: Path) -> list[str]:
    code, out = git("bundle", "list-heads", str(bundle))
    if code != 0:
        return []
    heads = []
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[1].startswith("refs/heads/"):
            heads.append(parts[1][len("refs/heads/"):])
    return heads


def receive() -> tuple[Path, str, str] | None:
    """Verify the newest inbox bundle, fetch it to refs/relay/<branch> and print
    what is new. Returns (bundle, branch, ref); None if there is nothing usable."""
    inbox().mkdir(parents=True, exist_ok=True)
    bundles = sorted(inbox().glob(BUNDLE_GLOB), key=lambda p: p.stat().st_mtime)
    if not bundles:
        print(f"inbox empty ({inbox()}); nothing to pull.")
        return None
    bundle = bundles[-1]
    print(f"bundle: {bundle.name}  ({bundle.stat().st_size} bytes)")
    code, out = git("bundle", "verify", str(bundle))
    if code != 0:
        print("this bundle does not verify against this checkout:\n" + out)
        print("Usually the checkout is behind origin/main: `git fetch origin` and retry.")
        return None
    heads = bundle_heads(bundle)
    if len(heads) != 1:
        print(f"expected exactly one branch in the bundle, found {heads}; not pulling.")
        return None
    name = heads[0]
    ref = RELAY_REF + name
    code, out = git("fetch", "--quiet", str(bundle), f"+refs/heads/{name}:{ref}")
    if code != 0:
        print("fetch failed:\n" + out)
        return None
    have = git("rev-parse", "--verify", "--quiet", f"refs/heads/{name}")[0] == 0
    base = f"refs/heads/{name}" if have else "HEAD"
    print(f"\nincoming on `{name}` (not yet in {base}):")
    print(git("log", "--format=  %h %an: %s", f"{base}..{ref}")[1] or "  (nothing new)")
    print("\nfiles:")
    print(git("diff", "--stat", f"{base}...{ref}")[1] or "  (no changes)")
    return bundle, name, ref


def file_done(bundle: Path) -> None:
    """Move the bundle, and any older ones, out of the inbox."""
    done = inbox() / "done"
    done.mkdir(exist_ok=True)
    for b in sorted(inbox().glob(BUNDLE_GLOB), key=lambda p: p.stat().st_mtime):
        if b.stat().st_mtime <= bundle.stat().st_mtime:
            b.replace(done / b.name)


def pull() -> int:
    """Check the incoming branch out here (for a local build). Needs a clean tree;
    with work in progress, use a second worktree or `ship` instead."""
    got = receive()
    if got is None:
        return 0 if not list(inbox().glob(BUNDLE_GLOB)) else 1
    bundle, name, ref = got
    if dirty():
        print("\nthe working tree has uncommitted changes to tracked files:")
        print("\n".join("  " + d for d in dirty()[:12]))
        print("Nothing was checked out. Either commit or stash them, or keep this tree as it")
        print(f"is and build in a second one:  git worktree add ../konigsberg-bk {name}")
        return 1
    have = git("rev-parse", "--verify", "--quiet", f"refs/heads/{name}")[0] == 0
    if have:
        if branch() != name:
            code, out = git("checkout", "--quiet", name)
            if code != 0:
                print(out)
                return 1
        code, out = git("merge", "--ff-only", "--quiet", ref)
        if code != 0:
            print(f"\n`{name}` here has commits the bundle does not build on; "
                  "not merging automatically.\n" + out)
            print("Your commits reach the collaborator through "
                  f"outbox/konigsberg_{name}.bundle, written by `make bk-check`.")
            return 1
    else:
        code, out = git("checkout", "--quiet", "-b", name, ref)
        if code != 0:
            print(out)
            return 1
    file_done(bundle)
    print(f"\nnow on `{name}` at {short_sha()}; bundle moved to {inbox() / 'done'}")
    return 0


def ship() -> int:
    """Fast-forward the incoming branch and push it to origin, so CI builds it.
    The working tree is not touched, so work in progress on another branch is
    safe. Hand-run: the incoming commits are printed before anything moves."""
    got = receive()
    if got is None:
        return 0 if not list(inbox().glob(BUNDLE_GLOB)) else 1
    bundle, name, ref = got
    if name in ("main", "master"):
        print(f"\nthe bundle carries `{name}`: the default branch is not shipped from here.")
        return 1
    if branch() == name:
        if dirty():
            print(f"\n`{name}` is checked out with uncommitted changes; commit or stash first.")
            return 1
        code, out = git("merge", "--ff-only", "--quiet", ref)
    else:
        # a fetch without "+" only fast-forwards (or creates) the branch
        code, out = git("fetch", "--quiet", ".", f"{ref}:refs/heads/{name}")
    if code != 0:
        print(f"\n`{name}` here has commits the bundle does not build on; not shipping.\n" + out)
        return 1
    step = sh(["git", "push", "origin", f"refs/heads/{name}:refs/heads/{name}"], name="push")
    if not step.ok:
        return 1
    file_done(bundle)
    code, url = git("remote", "get-url", "origin")
    if code == 0:
        print(f"shipped `{name}` at {short_sha(name)}. CI: {url.removesuffix('.git')}/actions")
    return 0


# ---------------------------------------------------------------- check


def scratch_files() -> list[Path]:
    return sorted(SCRATCH.glob("*.lean")) if SCRATCH.exists() else []


def scratch_steps(limit: float | None = None) -> list[Step]:
    """Compile each bk/scratch file by itself; one Step per file."""
    files = scratch_files()
    if not files:
        return [Step("scratch", [], None, 0.0, "", "no files in bk/scratch/")]
    steps = []
    for f in files:
        step = sh(["lake", "env", "lean", str(f)], cwd=FORMAL,
                  name=f"scratch/{f.name}", timeout=limit)
        if step.ok and "declaration uses 'sorry'" in step.output.replace("`", "'"):
            step.note = "compiles, with `sorry` (see the warnings below)"
        steps.append(step)
    return steps


def scratch() -> int:
    """Only the scratch files, verdicts on stdout (the CI step)."""
    rep = Report(f"bk-scratch — `{short_sha()}`")
    rep.steps = scratch_steps()
    print("\n" + "=" * 60)
    for s in rep.steps:
        hole = " (with sorry)" if s.note.startswith("compiles") else ""
        print(f"SCRATCH {s.name}: {s.verdict}{hole}")
    print(rep.summary())
    return 1 if rep.failed() else 0


def export_branch(name: str) -> str:
    """Bundle the commits of this branch that origin/main lacks, for the way back."""
    if git("rev-parse", "--verify", "--quiet", "origin/main")[0] != 0:
        return "no origin/main ref; branch bundle not written"
    if not git("rev-list", "-1", f"origin/main..{name}")[1]:
        return "branch has no commits beyond origin/main; no bundle written"
    outbox().mkdir(parents=True, exist_ok=True)
    path = outbox() / f"konigsberg_{name.replace('/', '_')}.bundle"
    code, out = git("bundle", "create", str(path), f"origin/main..{name}")
    return f"branch bundle: {path.name}" if code == 0 else f"bundle failed: {out}"


def check(*, fast: bool, timeout_min: float) -> int:
    name, sha = branch(), short_sha()
    rep = Report(f"bk-check — `{name}` at `{sha}`")
    machine = f"{platform.system()} {platform.machine()}, {os.cpu_count()} cores"
    rep.head += [f"{stamp()} on {platform.node()} ({machine})",
                 "subject: " + git("log", "-1", "--format=%s")[1]]
    if dirty():
        rep.head.append("UNCOMMITTED changes to tracked files: " + "; ".join(dirty()[:8]))
    lean = tool_version(["lake", "env", "lean", "--version"], cwd=FORMAL)
    rep.head.append("lean: " + (lean or "NOT AVAILABLE (run `make bk-doctor`)"))
    rep.head.append(export_branch(name))
    limit = timeout_min * 60 if timeout_min > 0 else None

    if lean is None:
        rep.no_lean = True
        for label in ("lake build", "scratch", "axioms (live)"):
            rep.steps.append(Step(label, [], None, 0.0, "", "skipped: no Lean toolchain"))
    else:
        rep.steps.append(sh(["lake", "build"], cwd=FORMAL, name="lake build", timeout=limit))
        rep.steps += scratch_steps(limit)

    uv = shutil.which("uv")
    if uv is None:
        rep.steps.append(Step("gates", [], None, 0.0, "", "skipped: uv not on PATH"))
    else:
        for gate in ("check_status", "check_no_sorry", "check_axioms",
                     "check_imports", "check_conventions"):
            rep.steps.append(sh([uv, "run", "python", f"ci/{gate}.py", "formal"],
                                name=f"gate {gate}"))
        if lean is not None:
            rep.steps.append(sh([uv, "run", "python", "ci/check_axioms.py", "formal",
                                 "--run-lean"], name="axioms (live)", timeout=limit))
        if not fast:
            rep.steps.append(sh([uv, "run", "ruff", "check", "."], name="ruff"))
            rep.steps.append(sh([uv, "run", "pytest", "-q"], name="pytest"))

    text = rep.render()
    path = write_out(f"check-{name.replace('/', '_')}-{sha}.md", text)
    write_out("latest.md", text)
    print("\n" + "=" * 60)
    print(rep.summary())
    print("report:", path, "(also outbox/latest.md)")
    return 1 if rep.failed() or rep.no_lean else 0


# ---------------------------------------------------------------- jobs


def venv_env(cwd: Path) -> dict[str, str] | None:
    """PATH with the nearest .venv/bin in front (cwd or up to four parents)."""
    for folder in [cwd, *list(cwd.parents)[:4]]:
        bin_dir = folder / ".venv" / "bin"
        if bin_dir.is_dir():
            env = dict(os.environ)
            env["PATH"] = f"{bin_dir}{os.pathsep}{env.get('PATH', '')}"
            env["VIRTUAL_ENV"] = str(folder / ".venv")
            return env
    return None


def load_jobs() -> dict[str, dict]:
    import tomllib  # Python 3.11+; `uv run` provides it

    if not JOBS.exists():
        return {}
    data = tomllib.loads(JOBS.read_text(encoding="utf-8"))
    return {str(j["name"]): j for j in data.get("job", [])}


def job(name: str | None) -> int:
    jobs = load_jobs()
    if name is None or name not in jobs:
        print("jobs in bk/jobs.toml:")
        for key, j in jobs.items():
            print(f"  {key:<14} {j.get('about', '')}")
        return 0 if name is None else 2
    j = jobs[name]
    cwd = Path(str(j["cwd"]).replace("$BK_RUN", str(run_root()))).expanduser()
    if not cwd.is_absolute():
        cwd = ROOT / cwd
    if not cwd.exists():
        print(f"job `{name}` needs {cwd}, which does not exist. {j.get('needs', '')}")
        return 1
    cmd = [str(c) for c in j["cmd"]]
    hours = float(j.get("timeout_h", 0))
    when = dt.datetime.now().astimezone().strftime("%Y%m%d-%H%M")
    log = outbox() / f"job-{name}-{when}.log"
    outbox().mkdir(parents=True, exist_ok=True)
    head = (f"job {name} — {stamp()} on {platform.node()} ({os.cpu_count()} cores)\n"
            f"cwd {cwd}\ncmd {' '.join(cmd)}\n"
            f"head {git('log', '-1', '--format=%h %s', cwd=cwd)[1]}\n\n")
    log.write_text(head, encoding="utf-8")
    print(head + f"log: {log}\n")
    step = sh(cmd, cwd=cwd, name=name, timeout=hours * 3600 if hours > 0 else None,
              env=venv_env(cwd))
    with log.open("a", encoding="utf-8") as fh:
        fh.write(step.output)
        fh.write(f"\n[relay] exit {step.code} after {step.seconds:.0f} s\n")
    print(f"\n[relay] exit {step.code} after {step.seconds:.0f} s; log: {log}")
    return 0 if step.ok else 1


# ---------------------------------------------------------------- status


def status() -> int:
    for label, folder in (("inbox", inbox()), ("outbox", outbox())):
        print(f"{label}: {folder}")
        if not folder.exists():
            print("  (missing)")
            continue
        files = sorted((p for p in folder.iterdir() if p.is_file()),
                       key=lambda p: p.stat().st_mtime, reverse=True)
        for p in files[:12]:
            when = time.strftime("%m-%d %H:%M", time.localtime(p.stat().st_mtime))
            print(f"  {when}  {p.stat().st_size:>10}  {p.name}")
        if not files:
            print("  (empty)")
    print(f"checkout: `{branch()}` at {short_sha()}"
          + ("  (uncommitted changes)" if dirty() else ""))
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("doctor")
    sub.add_parser("pull")
    sub.add_parser("status")
    sub.add_parser("scratch")
    sub.add_parser("ship")
    for name in ("check", "round"):
        p = sub.add_parser(name)
        p.add_argument("--fast", action="store_true", help="skip ruff and pytest")
        p.add_argument("--timeout-min", type=float, default=0,
                       help="stop a Lean step after this many minutes (0 = no limit)")
    p = sub.add_parser("job")
    p.add_argument("name", nargs="?")
    args = ap.parse_args(argv)
    if args.cmd == "doctor":
        return doctor()
    if args.cmd == "pull":
        return pull()
    if args.cmd == "status":
        return status()
    if args.cmd == "scratch":
        return scratch()
    if args.cmd == "ship":
        return ship()
    if args.cmd == "job":
        return job(args.name)
    if args.cmd == "round" and pull() != 0:
        return 1
    return check(fast=args.fast, timeout_min=args.timeout_min)


if __name__ == "__main__":
    sys.exit(main())
