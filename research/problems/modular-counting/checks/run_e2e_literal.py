"""Run the literal end-to-end reference against brute-force per(A) mod 2^K.

usage: python3 -B run_e2e_literal.py NMAX KMAX [variants]
variants (comma separated): claim, garbagechi, truechi, noshortcut, mod2K, perH, perX
"""
import json
import random
import sys
import time
from common import per_brute, adversarial_family, crosses, rank_f2
import e2e_literal as E

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
VARIANTS = (sys.argv[3] if len(sys.argv) > 3 else "claim").split(",")
NMIN = int(sys.argv[4]) if len(sys.argv) > 4 else 1


def make_garbage_chi(seed):
    table = {}
    rr = random.Random(seed)

    def chi(e, f):
        if len({e[0], e[1], f[0], f[1]}) == 4:
            return E.chi_poly(e, f)
        key = (e, f)
        if key not in table:
            table[key] = rr.randint(-1000, 1000)
        return table[key]
    return chi


def true_chi(e, f):
    if len({e[0], e[1], f[0], f[1]}) < 4:
        return 0
    return 1 if crosses(e, f) else 0


def main():
    rng = random.Random(777)
    results = {}
    counterexamples = []
    for variant in VARIANTS:
        st = E.Stats()
        n_cases = n_bad = 0
        n_eval = 0
        t0 = time.time()
        for N in range(NMIN, NMAX + 1):
            fam = adversarial_family(N, random.Random(1000 + N), count_random=3)
            for name, A in fam:
                pa = per_brute(A)
                for K in range(1, KMAX + 1):
                    kw = {}
                    if variant == "garbagechi":
                        kw["chi"] = make_garbage_chi(N * 100 + K)
                    elif variant == "truechi":
                        kw["chi"] = true_chi
                    mode = variant if variant in ("mod2K", "perH", "perX") else "claim"
                    shortcut = variant != "noshortcut"
                    if variant == "noshortcut":
                        d = N - rank_f2([[a % (1 << K) for a in r] for r in A])
                        if d < 2 * K - 1 or d > 7:
                            continue          # only exercise the inputs the shortcut would skip
                    dK = N - rank_f2([[a % (1 << K) for a in r] for r in A])
                    if dK < 2 * K - 1 or not shortcut:
                        n_eval += 1
                    got = E.claim_per_mod(A, K, stats=st, rng=rng, mode=mode, shortcut=shortcut, **kw)
                    want = pa % (1 << K)
                    n_cases += 1
                    if got != want:
                        n_bad += 1
                        ce = {"variant": variant, "N": N, "K": K, "name": name, "A": A, "got": got, "want": want}
                        prev = [c for c in counterexamples if c["variant"] == variant]
                        if not prev:
                            counterexamples.append(ce)
                        elif (N, K, sum(abs(v) for r in A for v in r)) < (prev[0]["N"], prev[0]["K"], sum(abs(v) for r in prev[0]["A"] for v in r)):
                            counterexamples.remove(prev[0])
                            counterexamples.append(ce)
        results[variant] = dict(cases=n_cases, evaluated_through_formula=n_eval, mismatches=n_bad, seconds=round(time.time() - t0, 1),
                                literal_repeated_x=st.literal_repeated_x,
                                literal_repeated_nonzero=st.literal_repeated_nonzero,
                                skipped_repeated_x=st.skipped_repeated_x,
                                sampled_repeated_x=st.sampled_repeated_x,
                                sampled_nonzero=st.sampled_nonzero,
                                divisibility_failures=st.div_fail)
        print(variant, results[variant], flush=True)
    if counterexamples:
        print("smallest mismatch per variant:", json.dumps(counterexamples))
        tag = "_".join(VARIANTS)
        with open(f"out/mismatch_{tag}_N{NMIN}to{NMAX}.json", "w") as f:
            json.dump(counterexamples, f, indent=1)


if __name__ == "__main__":
    main()
