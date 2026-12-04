# Two four-mode column states require four pure Gaussian terms in characteristic two

Let V = V₁ ⊕ V₂, where each block has dimension four. Write E₁ and E₂ for their coordinate exterior volumes. The even spinor Ψ = (1 + E₁)(1 + E₂) has Gaussian rank exactly four over every field of characteristic two. Here the rank is the minimum number of scalar multiples of pure spinors whose sum is Ψ. The upper bound is the sum of its four exterior monomials. The lower bound below includes particle-hole charts. It suffices to prove it over the algebraic closure, where a term can be split into two nonzero scalar multiples if a proposed decomposition has fewer than three terms.

## Divided powers and the degree-four test

For an even positive-degree exterior form W, γₖ(W) is the sum of products of k distinct monomial terms of W. In an integral lift, Wᵏ = k! γₖ(W) because the monomial terms commute and square to zero. Identities obtained by expanding and dividing over an exterior algebra with independent integer polynomial coefficients thus hold over the original field. In particular,

    γₖ(X + Y) = Σᵢ γᵢ(X) γₖ₋ᵢ(Y)
    γₖ(XY) = k! γₖ(X) γₖ(Y)
    γₖ(γ₂(X)) = [(2k)! / (2ᵏ k!)] γ₂ₖ(X) = γ₂ₖ(X) in characteristic two.

Here γ₀ = 1, and products are exterior products. The integer in the last identity is odd. A sum of r products of two positive even-degree forms has zero divided powers of order above r. In particular F = E₁ + E₂ cannot be a single product of two 2-forms, since γ₂(F) = E₁E₂ ≠ 0.

A vacuum-chart pure spinor with constant coefficient c ≠ 0 has the form c Exp(Q), where Q is a 2-form and Exp(Q) = Σₖ γₖ(Q). In a sum of R such terms with constant coefficient 1 and degree-two component 0, put aᵢ = √cᵢ, Xᵢ = aᵢQᵢ, and B = Σᵢ Xᵢ. Then Σᵢ aᵢXᵢ = 0, and the degree-four component is

    F = Σᵢ γ₂(Xᵢ) = γ₂(B) + Σᵢ<ⱼ XᵢXⱼ.

The cross term is an alternating quadratic exterior expression on the span of the Xᵢ. Map the R-dimensional coefficient space to this span by sending its basis vectors to the Xᵢ. The cross term is the image of the coefficient-space bivector with entry 1 on every off-diagonal position. The relation with coefficients aᵢ puts a nonzero vector in the kernel of this map. Thus the image bivector has rank at most 2 floor((R−1)/2) and is a sum of at most r = floor((R−1)/2) simple bivectors. The corresponding exterior expression is a sum of at most r products of 2-forms.

For a target whose degree-four component is a sum of t disjoint four-volumes, γₜ(F) ≠ 0. If t > r, expansion by the addition formula gives a nonzero term with a factor γ₂ₖ(B) for k ≥ t−r. An alternating form with rank below 4k has γ₂ₖ = 0, by a Darboux basis. Hence rank B ≥ 4(t−r). If all constants cᵢ are equal, the degree-two equation gives B = 0, so R ≥ 2t+1.

## Three vacuum-chart terms

Suppose Ψ = Σᵢ cᵢ Exp(Qᵢ) with exactly three nonzero constants. The 2-forms span a space of dimension at most two by the degree-two relation. Write X = B. The degree-four equation has the form F = γ₂(X) + W, where W is a product arising from a bivector on this span. If X = 0, then F is a single product, which the degree-four test excludes. If W ≠ 0, the span has dimension two and we can choose a second basis vector Y, with suitable scale, so that W = XY.

In the case W ≠ 0, write Qᵢ = aᵢX + bᵢY, with aᵢ and bᵢ now denoting coordinates in this basis. Write mᵤᵥ = Σᵢ cᵢ aᵢᵘ bᵢᵛ for u+v = 3. The degree-six component of Ψ vanishes, so

    m₃₀ γ₃(X) + m₂₁ γ₂(X)Y + m₁₂ Xγ₂(Y) + m₀₃ γ₃(Y) = 0.

Multiply by X and by Y. The relations Z² = 0, Zγ₂(Z) = γ₃(Z), and Zγ₃(Z) = 0 give two equations for Yγ₃(X) and Xγ₃(Y). Their determinant is m₃₀m₀₃ + m₂₁m₁₂. It is nonzero. To see this, arrange that Q₁,Q₂ are independent and temporarily use them as the coordinate basis. Then Q₃ has coordinates (c₁/c₃,c₂/c₃) by the degree-two equation. In that basis the four moments are

    m₃₀ = c₁(c₃+c₁)²/c₃²
    m₀₃ = c₂(c₃+c₂)²/c₃²
    m₂₁ = c₁²c₂/c₃²
    m₁₂ = c₁c₂²/c₃².

The determinant simplifies to c₁c₂/c₃² because c₁+c₂+c₃ = 1. Under a change of coordinates A, the moment matrix Σᵢ cᵢ (aᵢ,bᵢ)ᵀ(aᵢ²,bᵢ²) changes by A on one side and the entrywise square of A on the other. Its determinant changes by the nonzero factor (det A)³. Therefore Yγ₃(X) = 0 in the chosen basis X,Y.

It follows that γ₂(F) = γ₄(X). If W = 0 this follows directly. If W = XY, then γ₂(XY) = 0 and γ₂(X)XY = Yγ₃(X) = 0. Since γ₂(F) ≠ 0, X has rank eight. In both cases FX = γ₃(X). The form FX has only block bidegrees (4,2) and (2,4), so its dual under a volume pairing has zero cross block. The volume-dual 2-form of γ₃(X) is a nonzero scalar multiple of the inverse alternating matrix of X. In a Darboux basis, γ₃(X) is the sum of products containing three of the four pair terms, so its dual has one complementary pair in each term. This gives the inverse matrix identity in any basis by change of coordinates. Thus X⁻¹ and X are block diagonal, with symplectic restrictions X₁ and X₂.

If W = 0, then γ₂(X) has nonzero (2,2) component X₁X₂, which F lacks. If W = XY, the (3,1) component forces the cross part of Y to vanish, because multiplication by X₁ maps Λ¹V₁ isomorphically to Λ³V₁. The (2,2) equation is then

    X₁ ⊗ X₂ + Y₁ ⊗ X₂ + X₁ ⊗ Y₂ = 0.

Quotient the first factor by the span of X₁, and then the second by the span of X₂. It follows that Y₁ and Y₂ are proportional to X₁ and X₂ respectively. Thus all Qᵢ are linear combinations of X₁ and X₂. Take two Darboux pairs in each block and flatten exterior coefficients across the split with one pair from each block on each side. Each Exp(Qᵢ) factors across the four pairs, so its coefficient matrix has rank one. The four nonzero coefficients of Ψ occupy four distinct rows and four distinct columns under this split, so Ψ has rank four. Three vacuum-chart terms are impossible.

## A target-preserving change of chart

Let E be a four-mode block volume. If I and J are complementary two-subsets in the block, let Wᵢ denote exterior multiplication by eᵢ, and let Dⱼ denote contraction by the dual of eⱼ. Write WᵢWⱼ and DᵢDⱼ as Wᵢⱼ and Dᵢⱼ, or Wᴵ and Dᴶ when using subsets. Consider

    G(I,J,λ) = (1 + λ Wᴵ)(1 + λ Dᴶ).

The two factors preserve Gaussian purity. For either factor write its two Clifford operators as a and b. They are square zero and have zero anticommutator with each other. Conjugation by 1 + λab sends a Clifford vector v to v + λ(a{b,v} + {a,v}b), where the braces denote the scalar anticommutator. The factor is its own inverse, and conjugation preserves the dimension of a spinor's Clifford annihilator. This gives the purity assertion, including outside the vacuum chart. The operators also preserve block parity. Applied to 1+E, each linear correction has the same value λeᴵ, and the quadratic correction vanishes. Thus G fixes 1+E.

For an arbitrary local spinor with coefficients cₛ, its vacuum coefficient after G(I,J,λ) is c∅ + λcᴶ. The vacuum coefficient after G(I,J,λ)G(J,I,μ) is

    c∅ + μcᴵ + λ(cᴶ + μcᵉ + μc∅ + μ²cᴵ),

where cᵉ is the coefficient of E. Taking all pairs I,J gives vacuum covectors spanning the dual of the local even spinor space. Indeed, c∅ and the six degree-two coordinate functions follow from individual operators, and the composition supplies cᵉ. A single fixed product of these words with independent parameters realizes all the covectors used in this span by setting unused parameters to zero.

Use one such parameter word in each block. The resulting vacuum covectors span the dual of the even-even block-parity subspace by taking tensor products. For each summand with a nonzero even-even projection, its vacuum coefficient after the transformation is therefore a nonzero polynomial in the parameters. Over the algebraic closure, a single parameter choice makes all these coefficients nonzero, since their product is a nonzero polynomial. The transformations fix Ψ. If all three terms have nonzero even-even projection, the vacuum-chart obstruction applies.

## Terms supported entirely in odd-odd parity

Pure spinors have definite total parity, and terms of odd total parity sum to zero in a decomposition of Ψ. It suffices to consider even pure terms, which have components only in even-even and odd-odd block parity. A pure term supported entirely in odd-odd parity factors across the blocks. To see this, apply the particle-hole flip indexed by one of its nonzero exterior coefficients. The mask has odd size in each block, so the flip changes the term to an entirely even-even spinor with nonzero vacuum coefficient. Its cross quadratic part vanishes since that part has odd-odd parity. Thus its exponential factors, and undoing the flip sends it to a product of odd local pure spinors. In particular its block bidegree (1,1) coefficient matrix has rank at most one.

If only one summand contributes an even-even projection, put it in the vacuum chart by the preceding change of chart. Its constant is then 1 and the internal part of its degree-two form vanishes. Its pure-block degree-four coefficients then vanish, contrary to Ψ. If no summand contributes an even-even projection, the constants already contradict Ψ.

It remains to consider exactly two terms with nonzero even-even projection and one entirely odd-odd term. Put the first two in the vacuum chart and write their constants as c₁,c₂ and their 2-forms as Qᵢ = Dᵢ + Cᵢ, where Dᵢ is block-internal and Cᵢ is cross-block. The constant equation is c₁+c₂ = 1. Put d = c₁/c₂, so c₁+c₂d² = d. The even-even degree-two equation gives D₂ = dD₁. The pure-block degree-four equations give dγ₂(D₁,ₖ) = Eₖ for k = 1,2, where D₁,ₖ is the restriction of D₁ to block k. Thus both restrictions have rank four. The odd-odd degree-two equation gives C₂ = dC₁ + R for a cross coefficient matrix R of rank at most one. This implies γ₂(R) = 0. Finally the (2,2) equation is

    d D₁,₁ D₁,₂ + c₁ γ₂(C₁) + c₂ γ₂(d C₁ + R) = 0,
    D₁,₁ D₁,₂ = γ₂(C₁ + c₂R).

For a cross 2-form C, γ₂(C) is the matrix of 2-by-2 minors of the cross coefficient matrix, since its row and column indices are pairs of modes within the two blocks. The left side is the rank-one tensor D₁,₁ ⊗ D₁,₂. Rank one of the matrix of minors forces the cross matrix to have rank two, because the rank of its second exterior power is the binomial coefficient of its rank choose two. Its image in Λ²V₁ is then spanned by a decomposable 2-form. But the image of D₁,₁ ⊗ D₁,₂ is spanned by D₁,₁, which has rank four. This contradiction excludes the final case.
