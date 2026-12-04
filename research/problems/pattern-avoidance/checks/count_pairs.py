"""Expand the classified representatives under the eight plot symmetries."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path


def transform(word, operation):
    values = [int(letter) - 1 for letter in word]
    if operation & 1:
        values.reverse()
    if operation & 2:
        values = [3 - value for value in values]
    if operation & 4:
        values = [values.index(value) for value in range(4)]
    return "".join(str(value + 1) for value in values)


def representative(pair):
    return min("-".join(sorted(transform(word, operation) for word in pair))
               for operation in range(8))


def main():
    labels = {}
    for line in Path(__file__).with_name("pairs.txt").read_text().splitlines():
        fields = line.split()
        if fields and fields[1:2] in (["E"], ["H"]):
            word, label = fields[:2]
            assert word not in labels
            labels[word] = label
    pairs = combinations(map("".join, permutations("1234")), 2)
    orbits = Counter(representative(pair) for pair in pairs)
    assert set(orbits) == set(labels)
    totals = Counter()
    for word, size in orbits.items():
        totals[labels[word]] += size
    assert Counter(labels.values()) == {"E": 35, "H": 21}
    assert totals == {"E": 173, "H": 103}
    print("56 orbits, 173 tractable pairs and 103 hard pairs")


if __name__ == "__main__":
    main()
