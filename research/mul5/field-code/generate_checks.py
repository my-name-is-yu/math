#!/usr/bin/env python3
"""Emit finite Lean sublemmas for the binary-code and field-polar certificates.

Python proposes the children and partitions the finite statements. Lean checks
equality with every possible child in each state and links the root to arbitrary
12-column matrices. The generator does not decide the circuit lower bound.
"""
from pathlib import Path
import sys


def children(depth, columns):
    for mask in range(128):
        nxt = tuple(2*x + ((mask >> i) & 1) for i, x in enumerate(columns))
        if list(nxt) != sorted(nxt):
            continue
        if all(v.bit_count() + sum((v & x).bit_count() % 2 for x in nxt) >= 5
               for v in range(1, 1 << (depth + 1))):
            yield mask, nxt


def frontiers(dest):
    levels = [[(0,) * 7]]
    for depth in range(5):
        levels.append([nxt for cs in levels[-1] for _, nxt in children(depth, cs)])
    assert [len(level) for level in levels] == [1, 4, 13, 40, 104, 0]
    names = {(d, cs): f'node{d}_{i}' for d, level in enumerate(levels)
             for i, cs in enumerate(level)}
    for d in reversed(range(5)):
        for base in range(0, len(levels[d]), 12):
            deps = ['Bridge'] + [f'Front{d+1}_{i//12}' for i in range(0, len(levels[d+1]), 12)]
            lines = [f'import {m}' for m in deps]
            lines += ['namespace FieldCode', 'set_option maxRecDepth 16384', 'set_option maxHeartbeats 0']
            for cs in levels[d][base:base+12]:
                allowed = list(children(d, cs))
                masks = [mask for mask, _ in allowed]
                lines += [f'theorem {names[d, cs]} : explore {d} {5-d} {list(cs)} = false := by',
                          '  apply dead',
                          f'  have checked : options {d} {list(cs)} = {masks} := by decide +kernel',
                          '  rw [checked]']
                if not allowed:
                    lines.append('  simp')
                    continue
                lines += ['  intro i hi', '  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi']
                if len(allowed) == 1:
                    lines.extend(['  subst i', '  exact ' + names[d+1, allowed[0][1]]])
                else:
                    lines.append('  rcases hi with ' + ' | '.join(['rfl'] * len(allowed)))
                    lines.extend('  · exact ' + names[d+1, nxt] for _, nxt in allowed)
            lines.append('end FieldCode')
            (dest / f'Front{d}_{base//12}.lean').write_text('\n'.join(lines) + '\n')


def ranks(dest):
    for part in range(8):
        lines = ['import Field', 'namespace FieldCode.Field', 'set_option maxRecDepth 16384',
                 'set_option maxHeartbeats 0']
        for v in range(part*4+1, min(32, part*4+5)):
            lines.append(f'theorem word{v} : ∀ d : Fin 1024, d.val=0 ∨ '
                         f'differs {v} (.ofFin d) = true := by decide +kernel')
        lines.append('end FieldCode.Field')
        (dest / f'Rank{part}.lean').write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    target = Path(sys.argv[1])
    frontiers(target)
    ranks(target)
