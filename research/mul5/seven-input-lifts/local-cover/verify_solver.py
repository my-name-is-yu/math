#!/usr/bin/env python3
"""Replay the constructive entry point on each cost and each chart route.

This check exercises actual seven-input output tables. Coverage of the whole
domain is established by the orbit and history checkers, not by this selection.
"""
from itertools import combinations
from synthesize import synthesize
from verify_lifts import seven_forms


def main():
    cases = [
        ([0,0,0],0), ([1,1,0],1), ([1,2,1^2],2), ([1,2,4],3),
        (seven_forms(0,(1,2,36)),4),
        ([372302,774514,801296],5), ([163885,1058023,196733],6),
        (seven_forms(283),7), (seven_forms(3482,(513,40,8330)),7),
        (seven_forms(132100,(1,36,1088)),6), (seven_forms(1234,(1,656,1292)),6),
    ]
    for forms,k in cases:
        out = synthesize(forms)
        assert len(out['gates']) == k
        for x in range(128):
            bits = x
            for j,(a,b) in enumerate(out['gates']):
                assert 0 < a < 128 and 0 < b < 128
                bits |= (((a&x).bit_count() & (b&x).bit_count() & 1) << (7+j))
            for q,m in zip(forms,out['outputs'],strict=True):
                want = sum((x>>a & x>>b & 1) for j,(a,b) in enumerate(combinations(range(7),2)) if q>>j&1)
                assert (want-(m&bits).bit_count()) % 2 == 0
    print('Optimal constructor replayed on costs 0 through 7, including both chart-change routes.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()
