#!/usr/bin/env python3
"""Replay the six-input cover, unrestricted proof records and seven-input restrictions.

The only argument is the compiled lower.cpp checker from verify.sh. This
driver does not search for circuits and does not classify all seven-input maps.
"""
import subprocess
import sys

from verify_cover import Cover, HERE, fixed_readouts
from verify_family import check_family


def main(binary):
    cover = Cover()
    headers = ''.join(' '.join(map(str, (*target, cost))) + '\n' for target, cost in cover.cost.items())
    subprocess.run([binary, HERE / "lower.cert"], input=headers, text=True, check=True)
    assert cover.census == {3: 33839290, 4: 13930990521, 5: 189869670480, 6: 5551549440}
    print("Exact six-input census:", cover.census)
    fixed_readouts(cover)
    check_family(cover)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Use verify.sh to build and run both independent checkers")
    main(sys.argv[1])
