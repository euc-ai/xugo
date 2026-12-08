package hilbert_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

// SemiInnerQuotient — the pairing descends to an inner product on the
// quotient by its null space. It is well defined there because, by
// Cauchy–Schwarz, a null vector pairs to zero with every vector, so the
// pairing of two cosets does not depend on the representatives chosen.
// Its diagonal induces the quotient norm.
var SemiInnerQuotient = semiInnerQuotientThm{family.Add(registry.ProofEntry{
	Name: "SemiInnerQuotient",
	Key:  "prop_1b0effb7dd0c69b0",
	Build: family.Theorem(SemiInnerDef.Statement(Statement{
		Conclusion: "complex_seminorm(M, hilbert_norm(p)) ∧ " +
			"complex_inner_space(«Quotient», quotient_inner(p)) ∧ " +
			"(∀Q:set(A). Q ∈ «Quotient».carrier ⇒ hilbert_norm(quotient_inner(p), Q) = «vQ»(Q))",
		Abbrev: Abbrev{
			{Name: "K", Text: "seminorm_kernel(M, hilbert_norm(p))"},
			{Name: "Quotient", Text: "quotient_module(M, «K»)"},
			{Name: "vQ", Text: "quotient_norm(hilbert_norm(p))"},
		},
	}), func(a *Argument, M *Expr[ModuleOps[Complex, A]], p *Arrow2[A, A, Complex], semi Fact) {
		laws := readSemiInner(a, semi)
		additive := module.AddGroupOn.Read(laws.moduleOn)
		zero := a.TermAs[Real]("&0")
		kernel := a.TermAs[Set[A]]("«K»")
		seminorm := a.Have(
			"the diagonal gives a seminorm on M",
			"complex_seminorm(M, hilbert_norm(p))",
			By(semi, SemiInnerSeminorm.At(M, p)))
		quotient := a.Conjuncts(
			SeminormQuotientNormed.Read(seminorm),
			"the kernel is a submodule",
			"the quotient has the descended norm",
			"the coset norm is the seminorm of a representative")
		sub, normed, normAt := quotient[0], quotient[1], quotient[2]
		within := a.Have(
			"the kernel lies in the carrier",
			"«K» ⊆ M.carrier",
			By(submodule.SubmoduleSubset.Read(sub)))
		subgroup := a.Have(
			"the kernel is a subgroup of the vector addition",
			"subgroup(module_additive_group(M), «K»)",
			By(submodule.SubmoduleSubgroup.Read(sub)))

		leftNull := a.Have(
			"kernel vectors pair to zero in the first argument",
			"∀k y:A. k ∈ «K» ∧ y ∈ M.carrier ⇒ p(k, y) = &0",
			Derive(func(b *Argument) {
				k, y := b.FixAs[A]("k"), b.FixAs[A]("y")
				points := b.Conjuncts(
					b.Assume(),
					"k lies in the kernel",
					"y is a vector of M")
				null := b.Conjuncts(
					b.Unfolded(points[0], SeminormKernelDef),
					"k is a vector of M",
					"the seminorm of k vanishes")
				pair := b.TermAs[Complex]("p(k, y)")
				absZero := b.Have(
					"Cauchy–Schwarz bounds the modulus by zero",
					"|p(k, y)| = &0",
					ByArith(
						null[0],
						points[1],
						null[1],
						semi,
						CauchySchwarz.At(M, p, k, y),
						complex_abs.AbsNonneg.At(pair)))
				b.Show(
					"the pairing vanishes",
					By(absZero, complex_abs.AbsEqZero.At(pair)))
			}))
		rightNull := a.Have(
			"kernel vectors pair to zero in the second argument",
			"∀k y:A. k ∈ «K» ∧ y ∈ M.carrier ⇒ p(y, k) = &0",
			Derive(func(b *Argument) {
				k, y := b.FixAs[A]("k"), b.FixAs[A]("y")
				points := b.Conjuncts(
					b.Assume(),
					"k lies in the kernel",
					"y is a vector of M")
				kM := b.Have(
					"k is a vector of M",
					"k ∈ M.carrier",
					BySets(points[0], within))
				left := b.Have(
					"the pairing with k on the left vanishes",
					"p(k, y) = &0",
					By(points[0], points[1], leftNull.At(k, y)))
				conjugate := b.Have(
					"the pairing with k on the right is the conjugate of the left pairing",
					"p(y, k) = conj(p(k, y))",
					By(kM, points[1], laws.symmetric.At(y, k)))
				b.Show(
					"the conjugate of the zero pairing is zero",
					Simp(Fwd(conjugate), Fwd(left), Fwd(complex_field.ConjOfReal)),
					Basic())
			}))
		invariant := a.Have(
			"replacing a vector by a member of its coset leaves either pairing unchanged",
			Statement{
				Binders:    "∀x u z:A.",
				Hypotheses: []string{"x ∈ M.carrier", "u ∈ left_coset(M.add, x, «K»)", "z ∈ M.carrier"},
				Conclusion: "p(u, z) = p(x, z) ∧ p(z, u) = p(z, x)",
			},
			Derive(func(b *Argument) {
				x, u, z := b.FixAs[A]("x"), b.FixAs[A]("u"), b.FixAs[A]("z")
				points := b.Conjuncts(
					b.Assume(),
					"x is a vector of M",
					"u lies in the coset of x",
					"z is a vector of M")
				xM, uCoset, zM := points[0], points[1], points[2]
				uM := b.Have(
					"the coset lies in M",
					"u ∈ M.carrier",
					BySets(xM, uCoset, within, group.LeftCosetIn.Read(additive).AsFact().At(x, kernel)))
				k, difference := b.LetAs[A]("k", "-x + u")
				kK := b.Have(
					"the difference belongs to the kernel",
					"k ∈ «K»",
					By(
						xM,
						uM,
						uCoset,
						within,
						difference,
						group.InLeftCosetOn.Read(additive).AsFact().At(x, u, kernel)))
				kM := b.Have(
					"k is a vector of M",
					"k ∈ M.carrier",
					BySets(kK, within))
				addBack := b.Have(
					"adding k to x gives u",
					"x + k = u",
					By(Normalized, xM, uM, difference, group.MulInvCancelLeftOn.Read(additive).AsFact().At(x, u)))
				left := b.Have(
					"the kernel difference pairs to zero on the left",
					"p(k, z) = &0",
					By(kK, zM, leftNull.At(k, z)))
				right := b.Have(
					"the kernel difference pairs to zero on the right",
					"p(z, k) = &0",
					By(kK, zM, rightNull.At(k, z)))
				b.Show(
					"additivity in each argument discards the zero term",
					SplitConj(
						Case(
							"in the first argument u = x + k adds the zero pairing of k",
							ByArith(xM, kM, zM, addBack, left, laws.add.At(x, k, z))),
						Case(
							"in the second argument u = x + k adds the zero pairing of k",
							ByArith(xM, kM, zM, addBack, right, semi, SemiInnerAddRight.At(M, p, z, x, k)))))
			}))
		evaluate := a.Have(
			"the quotient pairing of two cosets is the pairing of their representatives",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x ∈ M.carrier", "y ∈ M.carrier"},
				Conclusion: "quotient_inner(p, left_coset(M.add, x, «K»), left_coset(M.add, y, «K»)) = p(x, y)",
			},
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				points := b.Conjuncts(
					b.Assume(),
					"x is a vector of M",
					"y is a vector of M")
				xSelf := b.Have(
					"x belongs to its own coset",
					"x ∈ left_coset(M.add, x, «K»)",
					By(points[0], subgroup, group.InOwnLeftCosetOn.Read(additive).AsFact().At(x, kernel)))
				u, uIn := b.ObtainChosen(
					"the coset of x is nonempty, so its chosen point belongs to it",
					"∃u:A. u ∈ left_coset(M.add, x, «K»)",
					xSelf)
				ySelf := b.Have(
					"y belongs to its own coset",
					"y ∈ left_coset(M.add, y, «K»)",
					By(points[1], subgroup, group.InOwnLeftCosetOn.Read(additive).AsFact().At(y, kernel)))
				w, wIn := b.ObtainChosen(
					"the coset of y is nonempty, so its chosen point belongs to it",
					"∃w:A. w ∈ left_coset(M.add, y, «K»)",
					ySelf)
				yCoset := b.Have(
					"the coset of y lies in M",
					"∀w:A. w ∈ left_coset(M.add, y, «K») ⇒ w ∈ M.carrier",
					BySets(points[1], within, group.LeftCosetIn.Read(additive).AsFact().At(y, kernel)))
				b.Show(
					"the two choices in the induced map give the same pairing as x and y",
					Simp(Fwd(QuotientInnerDef), Fwd(equivalence.InducedMapDef)),
					By(points[0], points[1], uIn, wIn, yCoset.At(w), invariant.At(x, u, w), invariant.At(y, w, x)))
			}))
		representatives := a.Have(
			"every element of the quotient has a representative in M",
			"∀U:set(A). U ∈ «Quotient».carrier ⇒ ∃x:A. U = left_coset(M.add, x, «K») ∧ x ∈ M.carrier",
			By(within, submodule.QuotientCarrierCoset.Read(laws.moduleOn).AsFact().At(kernel)))
		quotientModule := a.Have(
			"the quotient is a complex module",
			"module_on(complex_ring, «Quotient»)",
			By(sub, submodule.QuotientModuleOn.Read(laws.moduleOn).At(kernel)))
		diagonal := a.Have(
			"the diagonal and the norm of a quotient vector are those of a representative",
			Statement{
				Binders:    "∀U:set(A).",
				Hypotheses: []string{"U ∈ «Quotient».carrier"},
				Conclusion: "∃x:A. " +
					"    x ∈ M.carrier ∧ quotient_inner(p, U, U) = p(x, x) ∧ «vQ»(U) = hilbert_norm(p, x)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				x, rep := b.UnpackAs[A](GroupPremises(b.Assume(), representatives.At(U)), "x")
				b.Take(x)
				b.Show(
					"read the pairing and the norm at the representative",
					By(Normalized, rep, evaluate.At(x, x), normAt.At(x)))
			}))
		sameNorm := a.Have(
			"the diagonal of the quotient pairing induces the descended seminorm",
			"∀U:set(A). U ∈ «Quotient».carrier ⇒ hilbert_norm(quotient_inner(p), U) = «vQ»(U)",
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				_, read := b.UnpackAs[A](GroupPremises(b.Assume(), diagonal.At(U)), "x")
				b.Show(
					"both norms are the square root of the real part of the representative diagonal",
					Simp(Fwd(read), Fwd(HilbertNormDef)),
					Basic())
			}))
		zeroDiagonal := a.Have(
			"a diagonal entry vanishes precisely where the seminorm vanishes",
			"∀x:A. x ∈ M.carrier ⇒ (p(x, x) = &0 ⇔ hilbert_norm(p, x) = &0)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				in := b.Assume()
				square := SemiInnerNormSquare.At(M, p, x)
				b.Iff()
				b.Forward(
					"a zero pairing has real part zero, so the squared seminorm is zero",
					func(c *Argument, pairZero Fact) {
						squareZero := c.Have(
							"the norm square vanishes",
							"hilbert_norm(p, x) ^ 2 = &0",
							By(Normalized, in, semi, pairZero, square, complex_field.PartsOfReal.At(zero)))
						c.Show(
							"a real number with square zero is zero",
							ByArith(squareZero))
					})
				b.Backward(
					"a zero seminorm leaves a diagonal with zero real part",
					func(c *Argument, normZero Fact) {
						realZero := c.Have(
							"the real part of the diagonal is zero",
							"re(p(x, x)) = &0",
							ByArith(in, semi, normZero, square))
						c.Show(
							"each diagonal entry equals its embedded real part",
							By(Normalized, in, semi, realZero, SemiInnerDiagonal.At(M, p, x)))
					})
			}))
		quotientZero := a.Have(
			"the descended norm vanishes exactly at the quotient zero",
			"∀U:set(A). U ∈ «Quotient».carrier ⇒ («vQ»(U) = &0 ⇔ U = «Quotient».zero)",
			By(a.Unfolded(normed, NormedSpace)))

		symmetric := a.Have(
			"the quotient pairing is conjugate symmetric",
			Statement{
				Binders:    "∀U W:set(A).",
				Hypotheses: []string{"U ∈ «Quotient».carrier", "W ∈ «Quotient».carrier"},
				Conclusion: "quotient_inner(p, U, W) = conj(quotient_inner(p, W, U))",
			},
			Derive(func(b *Argument) {
				U, W := b.FixAs[Set[A]]("U"), b.FixAs[Set[A]]("W")
				in := b.Conjuncts(
					b.Assume(),
					"U is a quotient vector",
					"W is a quotient vector")
				x, repU := b.UnpackAs[A](GroupPremises(in[0], representatives.At(U)), "x")
				y, repW := b.UnpackAs[A](GroupPremises(in[1], representatives.At(W)), "y")
				xy := b.Have(
					"the first pairing reads the representatives",
					"quotient_inner(p, U, W) = p(x, y)",
					By(Normalized, repU, repW, evaluate.At(x, y)))
				yx := b.Have(
					"the exchanged pairing reads the exchanged representatives",
					"quotient_inner(p, W, U) = p(y, x)",
					By(Normalized, repW, repU, evaluate.At(y, x)))
				b.Show(
					"use conjugate symmetry on the representatives",
					By(Normalized, repU, repW, xy, yx, laws.symmetric.At(x, y)))
			}))
		additivePair := a.Have(
			"the quotient pairing is additive in the first argument",
			Statement{
				Binders: "∀U W T:set(A).",
				Hypotheses: []string{
					"U ∈ «Quotient».carrier", "W ∈ «Quotient».carrier", "T ∈ «Quotient».carrier",
				},
				Conclusion: "quotient_inner(p, «Quotient».add(U, W), T) = " +
					"quotient_inner(p, U, T) + quotient_inner(p, W, T)",
			},
			Derive(func(b *Argument) {
				U, W, T := b.FixAs[Set[A]]("U"), b.FixAs[Set[A]]("W"), b.FixAs[Set[A]]("T")
				in := b.Conjuncts(
					b.Assume(),
					"U is a quotient vector",
					"W is a quotient vector",
					"T is a quotient vector")
				x, repU := b.UnpackAs[A](GroupPremises(in[0], representatives.At(U)), "x")
				y, repW := b.UnpackAs[A](GroupPremises(in[1], representatives.At(W)), "y")
				z, repT := b.UnpackAs[A](GroupPremises(in[2], representatives.At(T)), "z")
				sum := b.TermAs[A]("x + y")
				sumM := b.Have(
					"the sum of the representatives lies in M",
					"x + y ∈ M.carrier",
					By(repU, repW, group.MulIn.Read(additive).AsFact().At(x, y)))
				sumRep := b.Have(
					"the sum of the cosets is represented by the sum of the representatives",
					"«Quotient».add(U, W) = left_coset(M.add, x + y, «K»)",
					By(repU, repW, sub, submodule.QuotientAddCoset.Read(laws.moduleOn).AsFact().At(kernel, x, y)))
				sumZ := b.Have(
					"the pairing of the sum reads its representative",
					"quotient_inner(p, «Quotient».add(U, W), T) = p(x + y, z)",
					By(sumRep, repT, sumM, evaluate.At(sum, z)))
				xz := b.Have(
					"the pairing of U with T reads their representatives",
					"quotient_inner(p, U, T) = p(x, z)",
					By(Normalized, repU, repT, evaluate.At(x, z)))
				yz := b.Have(
					"the pairing of W with T reads their representatives",
					"quotient_inner(p, W, T) = p(y, z)",
					By(Normalized, repW, repT, evaluate.At(y, z)))
				b.Show(
					"use additivity on the representatives",
					By(repU, repW, repT, sumZ, xz, yz, laws.add.At(x, y, z)))
			}))
		homogeneous := a.Have(
			"the quotient pairing is homogeneous in the first argument",
			Statement{
				Binders:    "∀c:complex. ∀U W:set(A).",
				Hypotheses: []string{"U ∈ «Quotient».carrier", "W ∈ «Quotient».carrier"},
				Conclusion: "quotient_inner(p, «Quotient».smul(c, U), W) = c * quotient_inner(p, U, W)",
			},
			Derive(func(b *Argument) {
				c, U, W := b.FixAs[Complex]("c"), b.FixAs[Set[A]]("U"), b.FixAs[Set[A]]("W")
				in := b.Conjuncts(
					b.Assume(),
					"U is a quotient vector",
					"W is a quotient vector")
				x, repU := b.UnpackAs[A](GroupPremises(in[0], representatives.At(U)), "x")
				y, repW := b.UnpackAs[A](GroupPremises(in[1], representatives.At(W)), "y")
				scalarIn := b.Have(
					"every complex number is a scalar of the complex ring",
					"c ∈ complex_ring.carrier",
					By(complexScalar(c)))
				scaled := b.TermAs[A]("c • x")
				scaledM := b.Have(
					"the scaled representative lies in M",
					"c • x ∈ M.carrier",
					By(scalarIn, repU, module.SmulIn.Read(laws.moduleOn).AsFact().At(c, x)))
				scaledRep := b.Have(
					"the multiple of U is represented by the multiple of x",
					"«Quotient».smul(c, U) = left_coset(M.add, c • x, «K»)",
					Simp(Fwd(submodule.QuotientModuleDef)),
					By(repU, scalarIn, sub, submodule.QuotientSmulCoset.Read(laws.moduleOn).AsFact().At(kernel, c, x)))
				scaledY := b.Have(
					"the pairing of the multiple reads its representative",
					"quotient_inner(p, «Quotient».smul(c, U), W) = p(c • x, y)",
					By(scaledRep, repW, scaledM, evaluate.At(scaled, y)))
				xy := b.Have(
					"the pairing of U and W reads their representatives",
					"quotient_inner(p, U, W) = p(x, y)",
					By(Normalized, repU, repW, evaluate.At(x, y)))
				b.Show(
					"use homogeneity on the representatives",
					By(repU, repW, scaledY, xy, laws.scale.At(c, x, y)))
			}))
		positive := a.Have(
			"the quotient diagonal is nonnegative and separates the zero coset",
			Statement{
				Binders:    "∀U:set(A).",
				Hypotheses: []string{"U ∈ «Quotient».carrier"},
				Conclusion: "&0 ≤ re(quotient_inner(p, U, U)) ∧ " +
					"(quotient_inner(p, U, U) = &0 ⇔ U = «Quotient».zero)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				in := b.Assume()
				x, read := b.UnpackAs[A](GroupPremises(in, diagonal.At(U)), "x")
				b.Show(
					"use nonnegativity of the representative diagonal and separation of the descended norm",
					By(in, read, laws.nonnegative.At(x), zeroDiagonal.At(x), quotientZero.At(U)))
			}))
		inner := a.Have(
			"the descended pairing satisfies the inner-product laws",
			"complex_inner_space(«Quotient», quotient_inner(p))",
			Simp(Fwd(InnerProductSpace)),
			By(quotientModule, symmetric, additivePair, homogeneous, positive))
		a.Show(
			"the seminorm and the inner product descend to the same quotient norm",
			By(seminorm, inner, sameNorm))
	}),
})}
