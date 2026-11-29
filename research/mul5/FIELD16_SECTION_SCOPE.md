# Exact scope of the rank-drop and GF(16) test

Among all eight-dimensional **affine** sections of the ten input bits, exactly 66 final columns permit *both* of the following operations on the eight-dimensional quadratic output quotient: lower its quadratic dimension to at most six, and linearly read out all four coordinates of GF(16) multiplication up to free affine functions after an invertible affine change of restricted inputs. The other 445 columns fail at least one of these two conditions. This is a maximality statement for this specific test.

For the section's linear part L, let J be the span of the nine-bit vectors obtained by polarizing Mul₅ on pairs of basis vectors in L. An affine translation changes only affine terms in the restricted quadratic map, so it leaves J and every scalar polar matrix unchanged. The dimension after the terminal quotient by a nonzero column c is dim J or dim J−1 according to whether c lies outside or inside J. Enumerating the two-dimensional normal spaces gives all 174,251 linear eight-dimensional sections exactly once. If their three nonzero normals are sorted a<b<a+b, the pair (a,b) is unique. For 169,584 sections dim J=9, for 4,614 it is 8, and for 53 it is 7. Hence the two-drop premise forces one of the 53 and c∈J.

Of those 53, 32 distinct linear sections are the images of degree-one polynomial matrix substitutions with nonzero determinant g. The remaining 21 restrict A, B, or A+B to g times a polynomial of degree at most two, for one of the seven nonzero g of degree at most two. Their products, up to an affine square term and an invertible linear change of variables, are g times the (3,5)-coefficient rectangular product. Every scalar polar rank on these sections is at most six. The checker verifies this independently on all 21×511 scalar selectors. Every nonzero scalar coordinate combination of a full GF(16) product has polar rank eight. Indeed, for a nonzero functional ℓ the pairing (u,v)↦ℓ(uv) on the four-dimensional field is nondegenerate. Affine input coordinate changes preserve the rank of its eight-variable alternating polar. Thus these 21 sections yield no direct full-field witness.

For each of the 32 degree-one-matrix sections the restricted polynomial product is gPQ plus affine terms, with four-coefficient P,Q. Its image J is g times the seven-dimensional coefficient space. Write c=gβ. A recoverable four-dimensional field output is a four-dimensional subspace of the seven-dimensional Mul₄ dual that has all 15 nonzero polar ranks eight and annihilates β. Of all 11,811 four-spaces in this seven-dimensional binary space, precisely three have the required rank profile. Their annihilators are exactly the multiples of the three monic irreducible quartics. Hence c belongs to the previously constructed 66-column list. Conversely, the coefficient readouts and polynomial basis changes for each of these 66 columns are replayed by the terminal construction checker.

```sh
c++ -O3 -std=c++20 verify_field16_sections.cpp -o /tmp/mul5-field16-sections
/tmp/mul5-field16-sections
python3 -B verify_field16_annihilators.py
```

The census, scalar ranks and subspace identifications are C. The argument translating these necessary invariants into maximality for direct affine recovery is written. The GF(16) unrestricted circuit lower bound is required only to turn such a witness into a gate-count exclusion.
