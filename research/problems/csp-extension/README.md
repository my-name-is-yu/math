# What can a bounded-occurrence exact counter compute?

A fixed occurrence bound admits an exact counter for signed integer unary and binary tables. Applications include bounded-degree graph homomorphisms and modular permanents and hafnians. The uniform permanent machine takes the precision as input. The hafnian theorem gives one machine per precision.

The construction uses the specific counting machinery in [the pinned upstream development](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth).

The [signed table theorem](lean/Theorem.lean), [uniform permanent](lean/PermanentUniform.lean), [bounded-degree homomorphisms](lean/GraphHom.lean) and [fixed-precision hafnian](lean/Hafnian.lean) specify the inputs and quantifiers. Build the upstream eth project at the linked revision, then run ./lean/verify.sh /path/to/formal-math/eth from this directory.
