# Does counting clique parity stay hard with symmetric input tables?

The constructions reduce general multicolored clique parity to regular tables with spectral and independence promises. A second construction uses a cyclic group and a single doubling-invariant set. Its parity argument for at least three colors counts the multiplicity of the encoded tuples.

Compare [Godsil and Rooney](https://arxiv.org/abs/1502.00965) for clique problems on Cayley graphs.

## Mathematical notes

- [三乗が恒等行列になる巡回表への還元](cube-identity.md)
- [巡回集合への還元](cyclic.md)
- [正則な二色表への還元](regular-tables.md)

Run python3 checks/frobenius_window.py to check the finite cyclic constructions.
