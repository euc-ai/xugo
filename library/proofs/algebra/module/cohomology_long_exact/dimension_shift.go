package cohomology_long_exact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/registry"
)

// DimensionShiftMultiple — dimension shifting for a multiple. Take two
// short exact sequences of cochain complexes 0 → Q' → Q → Q” → 0 and
// 0 → W' → W → W” → 0, a cochain map β : Q → W, and maps α on Q' and γ on
// Q” with which β commutes at the cocycle c and in degree n, and let Q
// have no cohomology in degree n + 1. If k times every n-cocycle z of Q”
// whose image γ(z) lifts to an n-cocycle of W itself lifts to an
// n-cocycle of Q, then k·c is a coboundary of Q' whenever α(c) is a
// coboundary of W'.
var DimensionShiftMultiple = dimensionShiftMultipleThm{family.Add(registry.ProofEntry{
	Name: "DimensionShiftMultiple",
	Key:  "prop_6d8d7ba3eea4acf1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q':complex_ops(A, B). " +
			"∀Q:complex_ops(A, C). " +
			"∀Q'':complex_ops(A, D). " +
			"∀i:(num → B → C). " +
			"∀p:(num → C → D). " +
			"∀W':complex_ops(A, E). " +
			"∀W:complex_ops(A, F). " +
			"∀W'':complex_ops(A, G). " +
			"∀j:(num → E → F). " +
			"∀q:(num → F → G). " +
			"∀α:(num → B → E). " +
			"∀β:(num → C → F). " +
			"∀γ:(num → D → G). " +
			"∀n k:num. " +
			"∀c:B.",
		Hypotheses: []string{
			"short_exact_cochain_complexes(R, Q', Q, Q'', i, p)",
			"short_exact_cochain_complexes(R, W', W, W'', j, q)",
			"cochain_map(R, Q, W, β)",
			"β(n + 1)(i(n + 1)(c)) = j(n + 1)(α(n + 1)(c))",
			"∀y:C. y ∈ Q.terms(n) ⇒ q(n)(β(n)(y)) = γ(n)(p(n)(y))",
			"cochain_exact_at(Q, n + 1)",
			"∀z:D. " +
				"    z ∈ cocycles(Q'', n) ∧ (∃v:F. v ∈ cocycles(W, n) ∧ q(n)(v) = γ(n)(z)) ⇒ " +
				"    ∃y:C. y ∈ cocycles(Q, n) ∧ p(n)(y) = monoid_pow(Q''.add, Q''.zero, z, k)",
			"c ∈ cocycles(Q', n + 1)",
			"α(n + 1)(c) ∈ coboundaries(W', n + 1)",
		},
		Conclusion: "monoid_pow(Q'.add, Q'.zero, c, k) ∈ coboundaries(Q', n + 1)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		_ *Expr[ComplexOps[A, B]],
		Q *Expr[ComplexOps[A, C]],
		_ *Expr[ComplexOps[A, D]],
		i *Arrow2[Nat, B, C],
		p *Arrow2[Nat, C, D],
		_ *Expr[ComplexOps[A, E]],
		_ *Expr[ComplexOps[A, F]],
		_ *Expr[ComplexOps[A, G]],
		_ *Arrow2[Nat, E, F],
		_ *Arrow2[Nat, F, G],
		_ *Arrow2[Nat, B, E],
		_ *Arrow2[Nat, C, F],
		_ *Arrow2[Nat, D, G],
		n, k *Expr[Nat],
		c *Expr[B],
		source, target, βMap, squareAtC, projectionSquare, acyclic, bound, cocycle, imageBoundary Fact,
	) {
		sub, middle, quotient :=
			Read(ShortExactCochainSubComplex, source),
			Read(ShortExactCochainMiddleComplex, source),
			Read(ShortExactCochainQuotientComplex, source)
		inclusion, projection :=
			Read(ShortExactCochainInclusionMap, source), Read(ShortExactCochainProjectionMap, source)
		exact := a.Unfolded(Read(ShortExactCochainDegreewise, source), chain_complex.ExactComplexesDef)
		targetSub, targetMiddle, targetQuotient :=
			Read(ShortExactCochainSubComplex, target),
			Read(ShortExactCochainMiddleComplex, target),
			Read(ShortExactCochainQuotientComplex, target)
		targetInclusion, targetProjection :=
			Read(ShortExactCochainInclusionMap, target), Read(ShortExactCochainProjectionMap, target)
		targetExact := a.Unfolded(
			Read(ShortExactCochainDegreewise, target), chain_complex.ExactComplexesDef)
		subModules, middleModules, quotientModules :=
			cochain_complex.CochainModules.Read(sub),
			cochain_complex.CochainModules.Read(middle),
			cochain_complex.CochainModules.Read(quotient)
		targetSubModules, targetMiddleModules, targetQuotientModules :=
			cochain_complex.CochainModules.Read(targetSub),
			cochain_complex.CochainModules.Read(targetMiddle),
			cochain_complex.CochainModules.Read(targetQuotient)
		subCoboundaryHoms, middleCoboundaryHoms, quotientCoboundaryHoms :=
			cochain_complex.CochainCoboundaryHom.Read(sub),
			cochain_complex.CochainCoboundaryHom.Read(middle),
			cochain_complex.CochainCoboundaryHom.Read(quotient)
		targetSubCoboundaryHoms, targetMiddleCoboundaryHoms :=
			cochain_complex.CochainCoboundaryHom.Read(targetSub),
			cochain_complex.CochainCoboundaryHom.Read(targetMiddle)
		iHoms, iSquare :=
			Read(cochain_complex.CochainMapHom, inclusion), Read(cochain_complex.CochainMapSquare, inclusion)
		pHoms, pSquare :=
			Read(cochain_complex.CochainMapHom, projection), Read(cochain_complex.CochainMapSquare, projection)
		jHoms, jSquare :=
			Read(cochain_complex.CochainMapHom, targetInclusion),
			Read(cochain_complex.CochainMapSquare, targetInclusion)
		qHoms := Read(cochain_complex.CochainMapHom, targetProjection)
		βHoms, βSquare :=
			Read(cochain_complex.CochainMapHom, βMap), Read(cochain_complex.CochainMapSquare, βMap)
		next := a.TermAs[Nat]("n + 1")

		cOpen := a.Have(
			"c lies in Q'.terms(n + 1) and its differential is zero",
			"c ∈ Q'.terms(n + 1) ∧ Q'.d(n + 1)(c) = Q'.zero",
			BySets(a.Unfolded(cocycle, cochain_complex.CocyclesDef)))
		included := a.Have(
			"i carries c to a cocycle of Q, a coboundary as Q has no cohomology in degree n + 1",
			"i(n + 1)(c) ∈ coboundaries(Q, n + 1)",
			By(
				a.Unfolded(acyclic, cochain_complex.CochainExactAtDef),
				cocycle,
				middle,
				inclusion,
				cochain_complex.CochainMapCocycles.Read(sub).At(Q, i, next)))
		_, lift := a.ObtainAs[C](
			"so i(n + 1)(c) is the differential of an n-cochain b of Q",
			"∃b:C. b ∈ Q.terms(n) ∧ Q.d(n)(b) = i(n + 1)(c)",
			BySets(included, cochain_complex.CoboundariesSucc.Read(middle).At(n)))
		_, pull := a.ObtainAs[E](
			"and α(n + 1)(c) is the differential of an n-cochain u of W'",
			"∃u:E. u ∈ W'.terms(n) ∧ W'.d(n)(u) = α(n + 1)(c)",
			BySets(imageBoundary, cochain_complex.CoboundariesSucc.Read(targetSub).At(n)))
		projectedOpen := a.Have(
			"p(n)(b) lies in Q''.terms(n), and its differential is p of i(n + 1)(c), which is zero",
			"p(n)(b) ∈ Q''.terms(n) ∧ Q''.d(n)(p(n)(b)) = Q''.zero",
			ByChase(
				Depth(0),
				subModules,
				middleModules,
				quotientModules,
				middleCoboundaryHoms,
				quotientCoboundaryHoms,
				iHoms,
				pHoms,
				pSquare,
				exact,
				cOpen,
				lift))
		projected := a.Have(
			"p(n)(b) is an n-cocycle of Q''",
			"p(n)(b) ∈ cocycles(Q'', n)",
			BySets(projectedOpen, cochain_complex.CocyclesDef.At(a.TermAs[ComplexOps[A, D]]("Q''"), n)))
		correctedOpen := a.Have(
			"β(n)(b) − j(n)(u) lies in W.terms(n), and its differential is zero",
			"W.add(β(n)(b), W.neg(j(n)(u))) ∈ W.terms(n) ∧ W.d(n)(W.add(β(n)(b), W.neg(j(n)(u)))) = W.zero",
			ByChase(
				Depth(0),
				middleModules,
				targetSubModules,
				targetMiddleModules,
				middleCoboundaryHoms,
				targetSubCoboundaryHoms,
				targetMiddleCoboundaryHoms,
				βHoms,
				βSquare,
				jHoms,
				jSquare,
				squareAtC,
				lift,
				pull))
		correctedImage := a.Have(
			"and q carries it to γ(n)(p(n)(b)), q killing the image of j",
			"q(n)(W.add(β(n)(b), W.neg(j(n)(u)))) = γ(n)(p(n)(b))",
			ByChase(
				Depth(0),
				middleModules,
				quotientModules,
				targetSubModules,
				targetMiddleModules,
				targetQuotientModules,
				βHoms,
				pHoms,
				jHoms,
				qHoms,
				projectionSquare,
				targetExact,
				lift,
				pull))
		lifted := a.Have(
			"so γ(n)(p(n)(b)) lifts to an n-cocycle of W",
			"∃v:F. v ∈ cocycles(W, n) ∧ q(n)(v) = γ(n)(p(n)(b))",
			Derive(func(d *Argument) {
				d.Take(d.Term("W.add(β(n)(b), W.neg(j(n)(u)))"))
				d.Show(
					"β(n)(b) − j(n)(u) is that cocycle",
					BySets(
						correctedOpen,
						correctedImage,
						cochain_complex.CocyclesDef.At(d.TermAs[ComplexOps[A, F]]("W"), n)))
			}))
		_, multipleLift := a.ObtainAs[C](
			"by the bound, k·p(n)(b) lifts to an n-cocycle y of Q",
			"∃y:C. y ∈ cocycles(Q, n) ∧ p(n)(y) = monoid_pow(Q''.add, Q''.zero, p(n)(b), k)",
			By(projected, lifted, bound.At(a.TermAs[D]("p(n)(b)"))))
		yParts := a.Conjuncts(
			multipleLift,
			"y is an n-cocycle of Q",
			"p(n)(y) is k·p(n)(b)")
		yOpen := a.Have(
			"y lies in Q.terms(n) and its differential is zero",
			"y ∈ Q.terms(n) ∧ Q.d(n)(y) = Q.zero",
			BySets(a.Unfolded(yParts[0], cochain_complex.CocyclesDef)))
		b := a.TermAs[C]("b")
		projectedMultiple := a.Have(
			"p(n) carries k·b to k·p(n)(b)",
			"monoid_pow(Q.add, Q.zero, b, k) ∈ Q.terms(n) ∧ "+
				"p(n)(monoid_pow(Q.add, Q.zero, b, k)) = monoid_pow(Q''.add, Q''.zero, p(n)(b), k)",
			By(
				lift,
				At(pHoms, n),
				module_homomorphism.HomMultiple.At(
					R,
					a.TermAs[ModuleOps[A, C]]("complex_module(Q, n)"),
					a.TermAs[ModuleOps[A, D]]("complex_module(Q'', n)"),
					a.TermAs[Fun[C, D]]("p(n)"),
					b,
					k),
				chain_complex.ComplexModuleDef.At(Q, n),
				chain_complex.ComplexModuleDef.At(a.TermAs[ComplexOps[A, D]]("Q''"), n)))
		differentialMultiple := a.Have(
			"Q.d(n) carries k·b to k·i(n + 1)(c)",
			"Q.d(n)(monoid_pow(Q.add, Q.zero, b, k)) = monoid_pow(Q.add, Q.zero, i(n + 1)(c), k)",
			By(
				lift,
				At(middleCoboundaryHoms, n),
				module_homomorphism.HomMultiple.At(
					R,
					a.TermAs[ModuleOps[A, C]]("complex_module(Q, n)"),
					a.TermAs[ModuleOps[A, C]]("complex_module(Q, n + 1)"),
					a.TermAs[Fun[C, C]]("Q.d(n)"),
					b,
					k),
				chain_complex.ComplexModuleDef.At(Q, n),
				chain_complex.ComplexModuleDef.At(Q, next)))
		includedMultiple := a.Have(
			"i(n + 1) carries k·c to k·i(n + 1)(c)",
			"monoid_pow(Q'.add, Q'.zero, c, k) ∈ Q'.terms(n + 1) ∧ "+
				"i(n + 1)(monoid_pow(Q'.add, Q'.zero, c, k)) = monoid_pow(Q.add, Q.zero, i(n + 1)(c), k)",
			By(
				cOpen,
				At(iHoms, next),
				module_homomorphism.HomMultiple.At(
					R,
					a.TermAs[ModuleOps[A, B]]("complex_module(Q', n + 1)"),
					a.TermAs[ModuleOps[A, C]]("complex_module(Q, n + 1)"),
					a.TermAs[Fun[B, C]]("i(n + 1)"),
					c,
					k),
				chain_complex.ComplexModuleDef.At(a.TermAs[ComplexOps[A, B]]("Q'"), next),
				chain_complex.ComplexModuleDef.At(Q, next)))
		_, preimage := a.ObtainAs[B](
			"p(n) kills k·b − y, so exactness at Q pulls it back to an n-cochain x of Q'",
			"∃x:B. x ∈ Q'.terms(n) ∧ i(n)(x) = Q.add(monoid_pow(Q.add, Q.zero, b, k), Q.neg(y))",
			ByChase(
				Depth(1),
				subModules,
				middleModules,
				quotientModules,
				iHoms,
				pHoms,
				exact,
				yOpen,
				yParts[1],
				projectedMultiple))
		boundary := a.Have(
			"i(n + 1) carries Q'.d(n)(x) and k·c to one point, and is one-to-one",
			"Q'.d(n)(x) = monoid_pow(Q'.add, Q'.zero, c, k)",
			ByChase(
				Depth(1),
				subModules,
				middleModules,
				subCoboundaryHoms,
				middleCoboundaryHoms,
				iHoms,
				iSquare,
				exact,
				preimage,
				yOpen,
				projectedMultiple,
				differentialMultiple,
				includedMultiple))
		a.Show(
			"so k·c is the coboundary of x",
			BySets(preimage, boundary, cochain_complex.CoboundariesSucc.Read(sub).At(n)))
	}),
})}
