"""Run and checkpoint the 15 minimum-word SAT cases for binary P6 at rank 16.

Only a verified DRAT is recorded as UNSAT. LIMIT and TIMEOUT leave the case open.
The coverage conditions are in RANK.md; this launcher does not prove those conditions.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
import time

from minimum_word_cases import check_code, check_symmetries, orbits


def run_case(rep, options):
    case = options.directory / f"word-{rep:02d}"
    case.mkdir(exist_ok=True)
    result = case / "result.json"
    if result.exists():
        return json.loads(result.read_text())

    start = time.monotonic()
    cnf, proof, witness = (case / name for name in ("problem.cnf", "proof.drat", "witness.txt"))
    command = [
        sys.executable, "-B", "bilinear_sat.py", "6", "16", "--left-min-word", str(rep),
        "--modular", "--cross-support", "--asym-min", "3", "--conflicts", str(options.conflicts),
        "--dimacs", str(cnf), "--proof", str(proof), "--output", str(witness),
    ]
    if options.wang:
        command += ["--wang", str(options.wang)]
    try:
        with (case / "solver.log").open("w") as log:
            subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=options.seconds)
        match = re.search(r"^(LIMIT|UNSAT|SAT) conflicts=(\d+)$", (case / "solver.log").read_text(), re.M)
        if match is None:
            raise ValueError(f"Missing solver status in {case}")
        status, conflicts = match.groups()
        if status == "UNSAT":
            with (case / "checker.log").open("w") as log:
                checker = subprocess.run([options.drat_trim, str(cnf), str(proof), "-w"], stdout=log,
                                         stderr=subprocess.STDOUT, timeout=options.seconds)
            if checker.returncode not in (0, 1) or not re.search(r"^s VERIFIED$", (case / "checker.log").read_text(), re.M):
                raise ValueError(f"Missing DRAT verification in {case}")
        elif status == "SAT":
            with (case / "checker.log").open("w") as log:
                subprocess.run([sys.executable, "-B", "verify.py", "--self-test", str(witness)],
                               stdout=log, stderr=subprocess.STDOUT, check=True, timeout=options.seconds)
    except subprocess.TimeoutExpired:
        status, conflicts = "TIMEOUT", "0"

    row = {"word": rep, "status": status, "conflicts": int(conflicts),
           "seconds": round(time.monotonic()-start, 3)}
    staged = result.with_suffix(".tmp")
    staged.write_text(json.dumps(row) + "\n")
    staged.replace(result)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--drat-trim", default="drat-trim")
    parser.add_argument("--conflicts", type=int, required=True)
    parser.add_argument("--seconds", type=int, default=300)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--wang", type=Path)
    parser.add_argument("--words", nargs="*", type=int)
    args = parser.parse_args()
    if not (args.conflicts > 0 and 0 < args.seconds <= 1800 and args.jobs > 0):
        parser.error("positive limits required and at most 1800 seconds per stage")
    check_symmetries(6)
    check_code()
    representatives = [a for a, _ in orbits(6)]
    if args.words is not None and any(a not in representatives for a in args.words):
        parser.error("words must be orbit representatives")
    selected = sorted(set(args.words)) if args.words is not None else representatives
    args.directory = args.directory.resolve()
    args.directory.mkdir(parents=True, exist_ok=True)
    manifest = args.directory / "settings.json"
    settings = json.dumps({"conflicts": args.conflicts, "seconds": args.seconds,
                           "wang": str(args.wang.resolve()) if args.wang else None})
    if manifest.exists() and manifest.read_text() != settings:
        parser.error("different limits or options require a new directory")
    manifest.write_text(settings)
    with ThreadPoolExecutor(args.jobs) as executor:
        for row in executor.map(lambda word: run_case(word, args), selected):
            print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
