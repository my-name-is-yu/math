# Limit of the scalar-and-pair output-flag method

For each of the 43,435 projective lines in the nine-coefficient Mul₅ target, the checker constructs an upper bound on the affine-product cost of the two-form map. A scalar is represented by its 5×5 Hankel matrix. For a pair with matrices A,B, choose a left coefficient subspace X inside their common image. The checker chooses matching right coefficient vectors so that the corresponding shared rank-one matrices form Z and the two residual ranks rank(A+Z), rank(B+Z) each fall by the number of products used. These two numerical equalities are checked on the full matrices for every pair. The cost of the common products plus the two residual matrix ranks is therefore a constructive upper bound. Any matrix of rank r is the sum of r rank-one matrices by row reduction. All three choices of basis for the output plane are tested.

Feed those affine-product *upper* values into the monotone output recurrence from [the pencil result](TERMINAL_PENCILS.md). For every larger output space, the result is an upper bound on what **the proof procedure** can establish by iterating projection and deletion and starting from an arbitrarily strong valid scalar or two-output lower bound. It is not an upper bound on the unrestricted cost of that larger map. All subspaces and all hyperplanes are included by binary RREF. Exactly the 90 irreducible-quintic multiples and the six previously certified pencil columns reach eleven. Even allowing the true optimal pair costs as premises would leave the other 415 below eleven in this procedure. The input-restriction method can independently exclude 66 of those.

```sh
c++ -std=c++20 -O3 verify_output_flag_ceiling.cpp -o /tmp/mul5-flag-limit
/tmp/mul5-flag-limit
```

The finite upper-value calculation took 0.81 seconds after compilation. This upper limit on the proof procedure is independent of the general two-output theorem. That theorem enters the lower certificates establishing that all 96 terminals do attain an eleven-gate lower bound by the procedure.
