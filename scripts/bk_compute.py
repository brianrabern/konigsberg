#!/usr/bin/env python3
"""bk_compute — run a bkdb computation on a CI runner and compare with its log.

    python3 scripts/bk_compute.py request            # print bkdb_ref=... for the workflow
    python3 scripts/bk_compute.py k2 A path/to/bkdb  # stream A (or B) of the K2 computation

`k2` runs bkdb's own driver `research/swap/hist/k2x_final4.sh <stream>`, which
rewrites `logs/k2x_final4_<stream>.log`, then compares the new verdict lines
with the committed ones after dropping the run times. It answers one question
only: does the same code give the same verdicts on another machine? It is a
reproduction, not a second implementation.

Standard library only.
"""
from __future__ import annotations

import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REQUEST = ROOT / "bk" / "compute" / "request.toml"
TIME_RE = re.compile(r"\s+\d+(?:\.\d+)?s\s*$")


def read_request(path: Path = REQUEST) -> dict[str, str]:
    """Tiny `key = "value"` reader, so that Python 3.10 runners work too."""
    out: dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.split("#", 1)[0].strip()
        if "=" in line:
            key, value = line.split("=", 1)
            out[key.strip()] = value.strip().strip('"')
    return out


def normalise(text: str) -> list[str]:
    """The driver's lines without run times, in order: verdict lines (`... -> VERDICT`)
    and the per-pattern summaries (`Counter({...})`). Anything else it lets through
    (it keeps lines with "Error") is kept too, so that `compare` can report it."""
    return [TIME_RE.sub("", line.rstrip()) for line in text.splitlines() if line.strip()]


VERDICT_IN_COUNTER = re.compile(r"'([A-Z_]+)'\):")


def compare(old: list[str], new: list[str]) -> list[str]:
    """Human-readable differences; empty when the logs agree and every verdict is INFEASIBLE."""
    problems: list[str] = []
    for line in new:
        if "->" in line:
            if not line.endswith("INFEASIBLE"):
                problems.append(f"not refuted here: {line}")
        elif line.startswith("Counter("):
            if set(VERDICT_IN_COUNTER.findall(line)) - {"INFEASIBLE"}:
                problems.append(f"summary with another verdict: {line}")
        else:
            problems.append(f"neither a verdict nor a summary: {line}")
    old_set, new_set = set(old), set(new)
    problems += [f"in the committed log only: {line}" for line in old if line not in new_set]
    problems += [f"in this run only: {line}" for line in new if line not in old_set]
    if not problems and len(old) != len(new):
        problems.append(f"same lines, different counts: {len(old)} committed, {len(new)} here")
    return problems


def verdicts(lines: list[str]) -> int:
    return sum(1 for line in lines if "->" in line)


def k2(stream: str, bkdb: Path) -> int:
    hist = bkdb / "research" / "swap" / "hist"
    log = hist / "logs" / f"k2x_final4_{stream}.log"
    if not log.exists():
        print(f"no committed log {log}; nothing to compare with")
        return 2
    old = normalise(log.read_text(encoding="utf-8"))
    head = subprocess.run(["git", "-C", str(bkdb), "log", "-1", "--format=%H %s"],
                          capture_output=True, text=True, check=False).stdout.strip()
    print(f"bkdb at {head}\nstream {stream}: {verdicts(old)} committed verdict lines", flush=True)
    start = time.time()
    code = subprocess.call(["bash", "k2x_final4.sh", stream], cwd=hist)
    minutes = (time.time() - start) / 60
    new_text = log.read_text(encoding="utf-8")
    new = normalise(new_text)
    print(f"driver exit {code} after {minutes:.1f} min; {verdicts(new)} verdict lines here\n")
    print(new_text)
    problems = compare(old, new)
    print("=" * 60)
    if code == 0 and not problems:
        print(f"K2 stream {stream}: {verdicts(new)} verdicts, all INFEASIBLE, "
              "identical to the committed log. REPRODUCED.")
        return 0
    for p in problems[:80]:
        print(p)
    print(f"K2 stream {stream}: NOT REPRODUCED ({len(problems)} difference(s), driver exit {code}).")
    return 1


def main(argv: list[str]) -> int:
    if len(argv) >= 1 and argv[0] == "request":
        req = read_request()
        for key in ("bkdb_ref", "what", "note"):
            print(f"{key}={req.get(key, '')}")
        return 0
    if len(argv) == 3 and argv[0] == "k2" and argv[1] in ("A", "B"):
        return k2(argv[1], Path(argv[2]).resolve())
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
