"""bk_relay: bundles come in fast-forward only, reports carry the compiler's lines."""
from __future__ import annotations

import importlib.util
import os
import shutil
import stat
import subprocess
import sys
from pathlib import Path

import pytest

_PATH = Path(__file__).resolve().parents[1] / "scripts" / "bk_relay.py"
_SPEC = importlib.util.spec_from_file_location("bk_relay", _PATH)
assert _SPEC is not None and _SPEC.loader is not None
bk_relay = importlib.util.module_from_spec(_SPEC)
sys.modules["bk_relay"] = bk_relay  # dataclasses look the module up by name
_SPEC.loader.exec_module(bk_relay)

FAKE_LAKE = r"""#!/bin/sh
# stand-in for lake: `lake build` passes; `lake env lean F` fails iff F contains BAD
if [ "$1" = build ]; then echo "Build completed successfully."; exit 0; fi
if [ "$1" = env ] && [ "$3" = --version ]; then echo "Lean (version 4.31.0, fake)"; exit 0; fi
if [ "$1" = env ]; then
  if grep -q BAD "$3"; then echo "$3:3:4: error: unknown identifier 'BAD'"; exit 1; fi
  if grep -q sorry "$3"; then echo "$3:2:8: warning: declaration uses \`sorry\`"; fi
  exit 0
fi
exit 2
"""


def _git(cwd: Path, *args: str) -> str:
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.org",
               GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@example.org")
    proc = subprocess.run(["git", *args], cwd=cwd, env=env, capture_output=True,
                          text=True, check=True)
    return proc.stdout.strip()


def _commit(repo: Path, name: str, text: str, msg: str) -> str:
    (repo / name).write_text(text)
    _git(repo, "add", name)
    _git(repo, "commit", "-q", "-m", msg)
    return _git(repo, "rev-parse", "HEAD")


@pytest.fixture
def world(tmp_path, monkeypatch):
    """A checkout (`here`), the collaborator's clone (`there`), and a bk_run root."""
    here = tmp_path / "here"
    here.mkdir()
    _git(here, "init", "-q", "-b", "main")
    _commit(here, "a.txt", "one\n", "base")
    _git(here, "update-ref", "refs/remotes/origin/main", "HEAD")
    (here / "formal").mkdir()
    there = tmp_path / "there"
    _git(tmp_path, "clone", "-q", str(here), str(there))
    run = tmp_path / "bk_run"
    (run / "inbox").mkdir(parents=True)
    monkeypatch.setenv("BK_RUN", str(run))
    monkeypatch.setattr(bk_relay, "ROOT", here)
    monkeypatch.setattr(bk_relay, "FORMAL", here / "formal")
    monkeypatch.setattr(bk_relay, "SCRATCH", here / "bk" / "scratch")
    monkeypatch.setattr(bk_relay, "JOBS", here / "bk" / "jobs.toml")
    return here, there, run


def _send(there: Path, run: Path, branch: str, tag: str) -> None:
    out = run / "inbox" / f"konigsberg_{tag}.bundle"
    _git(there, "bundle", "create", str(out), f"origin/main..{branch}")


def test_pull_creates_branch_then_fast_forwards(world, capsys):
    here, there, run = world
    _git(there, "checkout", "-q", "-b", "feat")
    first = _commit(there, "b.txt", "two\n", "first step")
    _send(there, run, "feat", "1")
    assert bk_relay.pull() == 0
    assert _git(here, "rev-parse", "--abbrev-ref", "HEAD") == "feat"
    assert _git(here, "rev-parse", "HEAD") == first
    assert "first step" in capsys.readouterr().out
    assert (run / "inbox" / "done" / "konigsberg_1.bundle").exists()
    assert not list((run / "inbox").glob("*.bundle"))

    second = _commit(there, "b.txt", "three\n", "second step")
    _send(there, run, "feat", "2")
    assert bk_relay.pull() == 0
    assert _git(here, "rev-parse", "HEAD") == second


def test_pull_refuses_dirty_tree_and_diverged_branch(world, capsys):
    here, there, run = world
    _git(there, "checkout", "-q", "-b", "feat")
    _commit(there, "b.txt", "two\n", "first step")
    _send(there, run, "feat", "1")
    (here / "a.txt").write_text("edited\n")
    before = _git(here, "rev-parse", "HEAD")
    assert bk_relay.pull() == 1
    assert _git(here, "rev-parse", "HEAD") == before
    assert "uncommitted" in capsys.readouterr().out
    _git(here, "checkout", "-q", "a.txt")
    assert bk_relay.pull() == 0

    # a local commit on the branch that the next bundle does not build on
    mine = _commit(here, "c.txt", "mine\n", "local work")
    _commit(there, "b.txt", "three\n", "second step")
    _send(there, run, "feat", "2")
    assert bk_relay.pull() == 1
    assert _git(here, "rev-parse", "HEAD") == mine


def test_pull_rejects_bundle_with_missing_base(world, capsys):
    here, there, run = world
    _commit(there, "x.txt", "x\n", "main moved on there only")
    _git(there, "update-ref", "refs/remotes/origin/main", "HEAD")
    _git(there, "checkout", "-q", "-b", "feat")
    _commit(there, "b.txt", "two\n", "first step")
    _send(there, run, "feat", "1")
    assert bk_relay.pull() == 1
    assert _git(here, "rev-parse", "--abbrev-ref", "HEAD") == "main"
    assert "does not verify" in capsys.readouterr().out


def test_check_reports_each_scratch_file(world, monkeypatch):
    here, _there, run = world
    bin_dir = here.parent / "bin"
    bin_dir.mkdir()
    lake = bin_dir / "lake"
    lake.write_text(FAKE_LAKE)
    lake.chmod(lake.stat().st_mode | stat.S_IEXEC)
    monkeypatch.setenv("PATH", f"{bin_dir}{os.pathsep}{os.environ['PATH']}")
    real_which = shutil.which
    monkeypatch.setattr(bk_relay.shutil, "which",
                        lambda name, *a, **k: None if name == "uv" else real_which(name, *a, **k))
    scratch = here / "bk" / "scratch"
    scratch.mkdir(parents=True)
    (scratch / "Good.lean").write_text("theorem t : True := trivial\n")
    (scratch / "Hole.lean").write_text("theorem t : True := by\n  sorry\n")
    (scratch / "Wrong.lean").write_text("theorem t : True :=\n  by\n   BAD\n")

    assert bk_relay.check(fast=True, timeout_min=0) == 1
    text = (run / "outbox" / "latest.md").read_text()
    assert "| lake build | ok |" in text
    assert "| scratch/Good.lean | ok |" in text
    assert "| scratch/Wrong.lean | FAILED (exit 1) |" in text
    assert "error: unknown identifier 'BAD'" in text
    assert "compiles, with `sorry`" in text
    assert "FAILED: scratch/Wrong.lean" in text
    assert "skipped: uv not on PATH" in text
    sha = _git(here, "rev-parse", "--short=10", "HEAD")
    assert (run / "outbox" / f"check-main-{sha}.md").exists()


def test_scratch_prints_one_verdict_per_file(world, monkeypatch, capsys):
    here, _there, _run = world
    bin_dir = here.parent / "bin"
    bin_dir.mkdir()
    lake = bin_dir / "lake"
    lake.write_text(FAKE_LAKE)
    lake.chmod(lake.stat().st_mode | stat.S_IEXEC)
    monkeypatch.setenv("PATH", f"{bin_dir}{os.pathsep}{os.environ['PATH']}")
    scratch = here / "bk" / "scratch"
    scratch.mkdir(parents=True)
    (scratch / "Good.lean").write_text("theorem t : True := trivial\n")
    (scratch / "Hole.lean").write_text("theorem t : True := by\n  sorry\n")
    assert bk_relay.scratch() == 0
    out = capsys.readouterr().out
    assert "SCRATCH scratch/Good.lean: ok\n" in out
    assert "SCRATCH scratch/Hole.lean: ok (with sorry)" in out
    (scratch / "Wrong.lean").write_text("theorem t : True :=\n  by\n   BAD\n")
    assert bk_relay.scratch() == 1
    assert "SCRATCH scratch/Wrong.lean: FAILED (exit 1)" in capsys.readouterr().out


def test_ship_leaves_the_working_tree_alone(world, tmp_path, capsys):
    here, there, run = world
    bare = tmp_path / "origin.git"
    _git(tmp_path, "init", "-q", "--bare", str(bare))
    _git(here, "remote", "add", "origin", str(bare))
    assert bk_relay.ship() == 0  # empty inbox: nothing to do
    assert _git(bare, "branch", "--list") == ""

    (here / "a.txt").write_text("work in progress\n")  # dirty tree, on main
    _git(there, "checkout", "-q", "-b", "feat")
    first = _commit(there, "b.txt", "two\n", "first step")
    _send(there, run, "feat", "1")
    assert bk_relay.ship() == 0
    assert "first step" in capsys.readouterr().out
    assert _git(bare, "rev-parse", "refs/heads/feat") == first
    assert _git(here, "rev-parse", "--abbrev-ref", "HEAD") == "main"
    assert (here / "a.txt").read_text() == "work in progress\n"
    assert not (here / "b.txt").exists()
    assert (run / "inbox" / "done" / "konigsberg_1.bundle").exists()

    second = _commit(there, "b.txt", "three\n", "second step")
    _send(there, run, "feat", "2")
    assert bk_relay.ship() == 0
    assert _git(bare, "rev-parse", "refs/heads/feat") == second
    assert _git(bare, "branch", "--list", "main") == ""


def test_ship_refuses_main_and_diverged_branches(world, tmp_path, capsys):
    here, there, run = world
    bare = tmp_path / "origin.git"
    _git(tmp_path, "init", "-q", "--bare", str(bare))
    _git(here, "remote", "add", "origin", str(bare))
    _commit(there, "m.txt", "m\n", "straight onto main")
    _send(there, run, "main", "m")
    assert bk_relay.ship() == 1
    assert "default branch" in capsys.readouterr().out
    assert _git(bare, "branch", "--list") == ""
    (run / "inbox" / "konigsberg_m.bundle").unlink()

    _git(there, "checkout", "-q", "-b", "feat", "origin/main")
    _commit(there, "b.txt", "two\n", "first step")
    _send(there, run, "feat", "1")
    assert bk_relay.ship() == 0
    # the branch moves on here; the next bundle does not contain that commit
    _git(here, "checkout", "-q", "feat")
    mine = _commit(here, "c.txt", "mine\n", "local work")
    _git(here, "checkout", "-q", "main")
    _commit(there, "b.txt", "three\n", "second step")
    _send(there, run, "feat", "2")
    assert bk_relay.ship() == 1
    assert _git(here, "rev-parse", "feat") == mine
    assert _git(bare, "rev-parse", "refs/heads/feat") != mine


def test_check_without_lean_says_so(world, monkeypatch):
    _here, _there, run = world
    monkeypatch.setattr(bk_relay.shutil, "which", lambda *_a, **_k: None)
    assert bk_relay.check(fast=True, timeout_min=0) == 1
    text = (run / "outbox" / "latest.md").read_text()
    assert "lean: NOT AVAILABLE" in text
    assert "LEAN DID NOT RUN" in text
    assert "ALL STEPS OK" not in text
    assert "| lake build | SKIPPED |" in text


def test_pick_lines_keeps_errors_and_what_follows():
    noise = [f"compiling {i}" for i in range(400)]
    out = "\n".join([*noise[:200], "F.lean:9:2: error: unsolved goals", "⊢ 1 = 2", *noise[200:]])
    picked = bk_relay.pick_lines(out, 40, errors=True)
    assert "F.lean:9:2: error: unsolved goals" in picked
    assert "⊢ 1 = 2" in picked
    assert len(picked) < 60
    tail = bk_relay.pick_lines(out, 5, errors=False)
    assert tail[-1] == "compiling 399"
    assert len(tail) == 6


def test_job_writes_log(world, capsys):
    here, _there, run = world
    (here / "bk").mkdir()
    (here / "bk" / "jobs.toml").write_text(
        '[[job]]\nname = "hello"\nabout = "prints"\ncwd = "$BK_RUN"\n'
        'cmd = ["sh", "-c", "echo result 42"]\n'
        '[[job]]\nname = "nowhere"\ncwd = "$BK_RUN/missing"\ncmd = ["true"]\n'
    )
    assert bk_relay.job("hello") == 0
    logs = list((run / "outbox").glob("job-hello-*.log"))
    assert len(logs) == 1
    body = logs[0].read_text()
    assert "result 42" in body
    assert "[relay] exit 0" in body
    assert bk_relay.job("nowhere") == 1
    assert bk_relay.job(None) == 0
    assert "hello" in capsys.readouterr().out


def test_compute_compare_flags_every_kind_of_difference():
    path = Path(__file__).resolve().parents[1] / "scripts" / "bk_compute.py"
    spec = importlib.util.spec_from_file_location("bk_compute", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    old = mod.normalise("I 0 j 1 w ('own',)   -> INFEASIBLE 7.7s\n\nI 1 j 1 -> INFEASIBLE 1.4s\n"
                        "Counter({('I', 'INFEASIBLE'): 2})\n")
    assert old == ["I 0 j 1 w ('own',)   -> INFEASIBLE", "I 1 j 1 -> INFEASIBLE",
                   "Counter({('I', 'INFEASIBLE'): 2})"]
    assert mod.verdicts(old) == 2
    assert mod.compare(old, mod.normalise("I 0 j 1 w ('own',)   -> INFEASIBLE 99.0s\n"
                                          "I 1 j 1 -> INFEASIBLE 0.2s\n"
                                          "Counter({('I', 'INFEASIBLE'): 2})\n")) == []
    clean = mod.normalise("I 0 j 1 w ('own',)   -> INFEASIBLE 1s\nI 1 j 1 -> CLEAN 3.0s\n"
                          "Counter({('I', 'INFEASIBLE'): 1, ('I', 'CLEAN'): 1})\n")
    problems = mod.compare(old, clean)
    assert any(p.startswith("not refuted here") for p in problems)
    assert any(p.startswith("summary with another verdict") for p in problems)
    assert any(p.startswith("in the committed log only") for p in problems)
    crashed = mod.compare(old, mod.normalise("ModuleNotFoundError: No module named 'pynauty'\n"))
    assert crashed[0].startswith("neither a verdict nor a summary")
    assert len([p for p in crashed if p.startswith("in the committed log only")]) == 3
    req = mod.read_request()
    assert req["what"] == "k2-final4"
    assert len(req["bkdb_ref"]) == 40
