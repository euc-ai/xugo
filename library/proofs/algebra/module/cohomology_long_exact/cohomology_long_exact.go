// The long exact cohomology sequence: short exact sequences of cochain
// complexes, the connecting map and its naturality, exactness at the three
// places of the sequence, and the cokernels the connecting map identifies.

package cohomology_long_exact

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CoconnectingHomDef — `coconnecting_hom(Q', Q, i, p, n, s)`:
// the connecting homomorphism from degree n cohomology of the quotient
// complex to degree n + 1 cohomology of Q': lift a member of the class
// through p, take its coboundary, pull it back
// through i, take the class.
var CoconnectingHomDef = coconnectingHomDefThm{family.Define(registry.DefEntry{
	Name:  "CoconnectingHomDef",
	Const: "coconnecting_hom",
	Type: "complex_ops(A, B) → " +
		"complex_ops(A, C) → " +
		"(num → B → C) → " +
		"(num → C → D) → " +
		"num → " +
		"set(D) → " +
		"set(B)",
	Key: "prop_f1ce5249aec893b6",

	Equations: []string{
		"∀Q':complex_ops(A, B). " +
			"∀Q:complex_ops(A, C). " +
			"∀i:(num → B → C). " +
			"∀p:(num → C → D). " +
			"∀n:num. " +
			"∀s:set(D). " +
			"    coconnecting_hom(Q', Q, i, p, n, s) = " +
			"    left_coset(Q'.add, " +
			"        εw:B. " +
			"            w ∈ Q'.terms(n + 1) ∧ " +
			"            (∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) ∈ s ∧ i(n + 1)(w) = Q.d(n)(u)), " +
			"        coboundaries(Q', n + 1))",
	},
})}

// ShortExactCochainComplexes — a subcomplex, a middle complex and a
// quotient complex at three types over one ring, with inclusion i and
// projection p,
// exact in every degree; with no single subject, its laws fold under
// the letter S.
var ShortExactCochainComplexes = shortExactCochainComplexesThm{family.DefineStructure(registry.DefEntry{
	Name:  "ShortExactCochainComplexes",
	Const: "short_exact_cochain_complexes",
	Type: "ring_ops(A) → " +
		"complex_ops(A, B) → " +
		"complex_ops(A, C) → " +
		"complex_ops(A, D) → " +
		"(num → B → C) → " +
		"(num → C → D) → " +
		"bool",
	Key:    "prop_c9b5088db0e3293e",
	Letter: "S",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀Q':complex_ops(A, B). " +
			"∀Q:complex_ops(A, C). " +
			"∀Q'':complex_ops(A, D). " +
			"∀i:(num → B → C). " +
			"∀p:(num → C → D). " +
			"    short_exact_cochain_complexes(R, Q', Q, Q'', i, p) ⇔ " +
			"    cochain_complex(R, Q') ∧ " +
			"    cochain_complex(R, Q) ∧ " +
			"    cochain_complex(R, Q'') ∧ " +
			"    cochain_map(R, Q', Q, i) ∧ " +
			"    cochain_map(R, Q, Q'', p) ∧ " +
			"    exact_complexes(Q', Q, Q'', i, p)",
	},
})}

// ShortExactCochainSubComplex — the subcomplex is a cochain complex.
var ShortExactCochainSubComplex = shortExactCochainSubComplexThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactCochainSubComplex",
	Key:   "prop_a6f36c3f4ed9853a",
	Build: ShortExactCochainComplexes.Axiom("cochain_complex(R, Q')"),
})}

// ShortExactCochainMiddleComplex — the middle complex is a cochain complex.
var ShortExactCochainMiddleComplex = shortExactCochainMiddleComplexThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactCochainMiddleComplex",
	Key:   "prop_d482ea2b80a77168",
	Build: ShortExactCochainComplexes.Axiom("cochain_complex(R, Q)"),
})}

// ShortExactCochainQuotientComplex — the quotient complex is a cochain complex.
var ShortExactCochainQuotientComplex = shortExactCochainQuotientComplexThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactCochainQuotientComplex",
	Key:   "prop_f2335137e6534929",
	Build: ShortExactCochainComplexes.Axiom("cochain_complex(R, Q'')"),
})}

// ShortExactCochainInclusionMap — the inclusion is a cochain map.
var ShortExactCochainInclusionMap = shortExactCochainInclusionMapThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactCochainInclusionMap",
	Key:   "prop_43789b7c9f02937d",
	Build: ShortExactCochainComplexes.Axiom("cochain_map(R, Q', Q, i)"),
})}

// ShortExactCochainProjectionMap — the projection is a cochain map.
var ShortExactCochainProjectionMap = shortExactCochainProjectionMapThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactCochainProjectionMap",
	Key:   "prop_efcb70f2201a48b2",
	Build: ShortExactCochainComplexes.Axiom("cochain_map(R, Q, Q'', p)"),
})}

// ShortExactCochainDegreewise — the sequence is exact at every degree.
var ShortExactCochainDegreewise = shortExactCochainDegreewiseThm{family.Add(registry.ProofEntry{
	Name:  "ShortExactCochainDegreewise",
	Key:   "prop_ceb00d43cc9d5611",
	Build: ShortExactCochainComplexes.Axiom("exact_complexes(Q', Q, Q'', i, p)"),
})}

// ---------------------------------------------------------------------------
// The cochain snake lemma
// ---------------------------------------------------------------------------

// CocycleLiftPullback — surjectivity lifts a quotient cocycle, and exactness
// pulls its differential back. The commuting square and the square-zero law
// kill the pullback's differential after i, so injectivity kills it already.
var CocycleLiftPullback = cocycleLiftPullbackThm{family.Add(registry.ProofEntry{
	Name: "CocycleLiftPullback",
	Key:  "prop_3a8779bd7fc20876",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num. ∀z:D.",
		Hypotheses: []string{
			"z ∈ cocycles(Q'', n)",
		},
		Conclusion: "∃u:C. ∃w:B. " +
			"    u ∈ Q.terms(n) ∧ " +
			"    p(n)(u) = z ∧ " +
			"    w ∈ Q'.terms(n + 1) ∧ " +
			"    i(n + 1)(w) = Q.d(n)(u) ∧ " +
			"    w ∈ cocycles(Q', n + 1)",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], z *Expr[D], zCocycle Fact) {
			parts := []Fact{
				Read(ShortExactCochainSubComplex, S),
				Read(ShortExactCochainMiddleComplex, S),
				Read(ShortExactCochainQuotientComplex, S),
				Read(ShortExactCochainInclusionMap, S),
				Read(ShortExactCochainProjectionMap, S),
				Read(ShortExactCochainDegreewise, S),
			}
			sub, middle, quotient := parts[0], parts[1], parts[2]
			iClauses := []Fact{
				Read(cochain_complex.CochainMapHom, parts[3]),
				Read(cochain_complex.CochainMapSquare, parts[3]),
			}
			pClauses := []Fact{
				Read(cochain_complex.CochainMapHom, parts[4]),
				Read(cochain_complex.CochainMapSquare, parts[4]),
			}
			iHoms, iSquare, pHoms, pSquare := iClauses[0], iClauses[1], pClauses[0], pClauses[1]
			exact := a.Unfolded(parts[5], chain_complex.ExactComplexesDef)
			subModules, middleModules, quotientModules :=
				cochain_complex.CochainModules.Read(sub),
				cochain_complex.CochainModules.Read(middle),
				cochain_complex.CochainModules.Read(quotient)
			subCoboundaryHoms, middleCoboundaryHoms, quotientCoboundaryHoms :=
				cochain_complex.CochainCoboundaryHom.Read(sub),
				cochain_complex.CochainCoboundaryHom.Read(middle),
				cochain_complex.CochainCoboundaryHom.Read(quotient)

			zOpen := a.Have(
				"z lies in Q''.terms(n) and its differential is zero",
				"z ∈ Q''.terms(n) ∧ Q''.d(n)(z) = Q''.zero",
				BySets(a.Unfolded(zCocycle, cochain_complex.CocyclesDef)))
			u, lift := a.ObtainAs[C](
				"surjectivity of p(n) gives a lift u of z",
				"∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = z",
				ByChase(Depth(1), middleModules, quotientModules, pHoms, exact, zOpen))
			w, pull := a.ObtainAs[B](
				"the p-square kills the differential of u, so exactness pulls it back through i(n + 1)",
				"∃w:B. w ∈ Q'.terms(n + 1) ∧ i(n + 1)(w) = Q.d(n)(u)",
				ByChase(
					Depth(1),
					subModules,
					middleModules,
					quotientModules,
					middleCoboundaryHoms,
					quotientCoboundaryHoms,
					iHoms,
					pHoms,
					pSquare,
					exact,
					zOpen,
					lift))
			killed := a.Have(
				"the i-square and the square-zero law kill i(n + "+
					"2)(Q'.d(n + 1)(w)); injectivity kills Q'.d(n + 1)(w)",
				"Q'.d(n + 1)(w) = Q'.zero",
				ByChase(
					Depth(1),
					subModules,
					middleModules,
					subCoboundaryHoms,
					middleCoboundaryHoms,
					cochain_complex.CochainCoboundaryTwice.Read(middle),
					iHoms,
					iSquare,
					exact,
					lift,
					pull))
			wCocycle := a.Have(
				"w is a cocycle of Q'",
				"w ∈ cocycles(Q', n + 1)",
				Simp(Fwd(cochain_complex.CocyclesDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()))),
				BySets(pull, killed))
			a.Take(u)
			a.Take(w)
			a.Show(
				"u lifts z and the cocycle w pulls back its differential",
				By(lift, pull, wCocycle))
		}),
})}

// CoconnectingHomCoset — the connecting map on the class of a cocycle
// z, computed from any lift u of z and any pull-back w of Q.d(n)(u): the
// class of w. The map takes the chosen pull-back w₁ of Q.d(n)(u₁), u₁ a
// lift of a member of the class, and w and u realise the choice. Then
// p(n)(u₁) = z + b with b a coboundary of the quotient complex, and b is
// p(n)(c) for a c of Q.terms(n) that Q.d(n) kills: the zero at degree 0, and
// above it Q.d(m)(x), b being the coboundary of p(m)(x) in the quotient.
// So u₁ − u − c lies in the kernel of p(n) and is i(n)(v), whence
// i(n + 1)(w₁ − w) = Q.d(n)(i(n)(v)) = i(n + 1)(Q'.d(n)(v)); i(n + 1) is
// one-to-one, so w₁ − w = Q'.d(n)(v) is a coboundary of Q' at n + 1.
var CoconnectingHomCoset = coconnectingHomCosetThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingHomCoset",
	Key:  "prop_20e009e8600cb31f",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num. ∀z:D. ∀u:C. ∀w:B.",
		Hypotheses: []string{
			"u ∈ Q.terms(n)",
			"p(n)(u) = z",
			"w ∈ Q'.terms(n + 1)",
			"i(n + 1)(w) = Q.d(n)(u)",
		},
		Conclusion: "coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, z, coboundaries(Q'', n))) = " +
			"left_coset(Q'.add, w, coboundaries(Q', n + 1))",
	},
		func(
			a *Argument,
			S ShortExactCochainComplexesFact[on.R],
			n *Expr[Nat],
			z *Expr[D],
			u *Expr[C],
			w *Expr[B],
			hyps Fact,
		) {
			parts := []Fact{
				Read(ShortExactCochainSubComplex, S),
				Read(ShortExactCochainMiddleComplex, S),
				Read(ShortExactCochainQuotientComplex, S),
				Read(ShortExactCochainInclusionMap, S),
				Read(ShortExactCochainProjectionMap, S),
				Read(ShortExactCochainDegreewise, S),
			}
			sub, middle, quotient := parts[0], parts[1], parts[2]
			iClauses := []Fact{
				Read(cochain_complex.CochainMapHom, parts[3]),
				Read(cochain_complex.CochainMapSquare, parts[3]),
			}
			pClauses := []Fact{
				Read(cochain_complex.CochainMapHom, parts[4]),
				Read(cochain_complex.CochainMapSquare, parts[4]),
			}
			iHoms, iSquare, pHoms, pSquare := iClauses[0], iClauses[1], pClauses[0], pClauses[1]
			exact := a.Unfolded(parts[5], chain_complex.ExactComplexesDef)
			subModules, middleModules, quotientModules :=
				cochain_complex.CochainModules.Read(sub),
				cochain_complex.CochainModules.Read(middle),
				cochain_complex.CochainModules.Read(quotient)
			subCoboundaryHoms, middleCoboundaryHoms, quotientCoboundaryHoms :=
				cochain_complex.CochainCoboundaryHom.Read(sub),
				cochain_complex.CochainCoboundaryHom.Read(middle),
				cochain_complex.CochainCoboundaryHom.Read(quotient)
			given := a.Conjuncts(
				hyps,
				"u lies in Q.terms(n)",
				"u lifts z",
				"w lies in Q'.terms(n + 1)",
				"w pulls back Q.d(n)(u)")
			uIn, uLifts, wIn, wPulls := given[0], given[1], given[2], given[3]

			coboundaryFacts := a.Conjuncts(
				a.Have(
					"Q''.zero is a coboundary of Q'' at n, and a coboundary of "+
						"Q'' at n is p(n) of an element of Q.terms(n) that Q.d(n) kills",
					"Q''.zero ∈ coboundaries(Q'', n) ∧ "+
						"(∀b:D. b ∈ coboundaries(Q'', n) ⇒ ∃c:C. c ∈ Q.terms(n) ∧ Q.d(n)(c) = Q.zero ∧ p(n)(c) = b)",
					Derive(func(b *Argument) {
						b.Cases(b.Term("n = 0"))
						b.When(
							"at degree 0 the coboundaries of Q'' are the zero alone, and Q.zero lifts it",
							func(c *Argument, isZero Fact) {
								c.Do(
									isZero.Rw(),
									Unfold(cochain_complex.CoboundariesDef),
									Simp(Fwd(set_basic.InSing.Inst[D]())),
									TrivialSimplify())
								c.FixAs[D]("b")
								bIsZero := c.Assume()
								c.Take(c.Term("Q.zero"))
								c.Show(
									"Q.zero lies in Q.terms(0), and Q.d(0) and p(0) keep zero",
									ByChase(Depth(0), middleModules, quotientModules, middleCoboundaryHoms, pHoms, bIsZero))
							})
						b.Otherwise(
							"above degree 0 they are the image of Q''.d(m), and Q''.d(m)(y) "+
								"is p(m + 1)(Q.d(m)(x)) for a lift x of y, which Q.d(m + 1) kills",
							func(c *Argument, positive Fact) {
								_, isSuc := c.ObtainAs[Nat](
									"a positive degree is a successor",
									"∃m:num. n = m + 1",
									By(positive, nat_arith.NonzeroIsSucc.At(n)))
								c.Do(isSuc.Rw(), Simp(Fwd(Read(cochain_complex.CoboundariesSucc, quotient))))
								c.Do(SplitConj(
									Case(
										"Q''.zero = Q''.d(m)(Q''.zero) is a coboundary",
										ByChase(Depth(0), quotientModules, quotientCoboundaryHoms)),
									Case(
										"a coboundary Q''.d(m)(y) lifts to Q.d(m)(x)",
										Derive(func(d *Argument) {
											d.FixAs[D]("b")
											coboundary := d.Assume()
											_, yIs := d.Obtain(
												"b is Q''.d(m)(y) for a y of Q''.terms(m)",
												"∃y:D. b = Q''.d(m)(y) ∧ y ∈ Q''.terms(m)",
												By(coboundary, set_basic.InImage))
											_, xIs := d.Obtain(
												"y is p(m)(x) for an x of Q.terms(m), p(m) being onto",
												"∃x:C. x ∈ Q.terms(m) ∧ p(m)(x) = y",
												ByChase(Depth(1), middleModules, quotientModules, pHoms, exact, yIs))
											d.Take(d.Term("Q.d(m)(x)"))
											d.Show(
												"Q.d(m)(x) lies in Q.terms(m + 1), Q.d(m + 1) kills "+
													"it, and p(m + 1)(Q.d(m)(x)) = Q''.d(m)(p(m)(x)) = b",
												ByChase(
													Depth(0),
													middleModules,
													quotientModules,
													middleCoboundaryHoms,
													quotientCoboundaryHoms,
													cochain_complex.CochainCoboundaryTwice.Read(middle),
													pHoms,
													pSquare,
													xIs,
													yIs))
										})),
								))
							})
					})),
				"Q''.zero is a coboundary of Q''",
				"a coboundary of Q'' lifts to an element of Q.terms(n) that Q.d(n) kills")
			zeroIn, lifts := coboundaryFacts[0], coboundaryFacts[1]

			ownClass := a.Have(
				"p(n)(u) = z lies in the class of z, as z + Q''.zero",
				"p(n)(u) ∈ left_coset(Q''.add, z, coboundaries(Q'', n))",
				Derive(func(b *Argument) {
					b.Do(Simp(
						Fwd(group.LeftCosetDef.Inst[D]()),
						Fwd(set_basic.InImage.Inst(TypeBinder.BindA[D](), TypeBinder.BindB[D]()))))
					b.Take(b.Term("Q''.zero"))
					b.Show(
						"p(n)(u) = z = z + Q''.zero, and Q''.zero is a coboundary",
						ByChase(Depth(0), middleModules, quotientModules, pHoms, uIn, uLifts, zeroIn))
				}))

			targetCoboundaries := a.Have(
				"the coboundaries of Q' at n + 1 are the image of Q'.d(n)",
				"coboundaries(Q', n + 1) = image(Q'.d(n), Q'.terms(n))",
				By(Read(cochain_complex.CoboundariesSucc, sub).At(n)))

			// The map's value is the class of the chosen pull-back.
			a.Do(Simp(Fwd(CoconnectingHomDef)), targetCoboundaries.Rw())
			_, chosen := a.ObtainChosen(
				"w pulls back Q.d(n)(u), and u lifts a member of the class",
				"∃w₁:B. "+
					"    w₁ ∈ Q'.terms(n + 1) ∧ "+
					"    (∃u₁:C. "+
					"        u₁ ∈ Q.terms(n) ∧ "+
					"        p(n)(u₁) ∈ left_coset(Q''.add, z, coboundaries(Q'', n)) ∧ "+
					"        i(n + 1)(w₁) = Q.d(n)(u₁))",
				wIn,
				uIn,
				wPulls,
				ownClass)
			pullBack := a.Conjuncts(
				chosen,
				"the chosen w₁ lies in Q'.terms(n + 1)",
				"w₁ pulls back Q.d(n)(u₁) for a lift u₁ of a member of the class")
			_, lift := a.Unpack(pullBack[1])
			lifted := a.Conjuncts(
				lift,
				"u₁ lies in Q.terms(n)",
				"p(n)(u₁) lies in the class of z",
				"i(n + 1)(w₁) = Q.d(n)(u₁)")
			_, member := a.Obtain(
				"p(n)(u₁) is z + b for a coboundary b of Q'' at n",
				"∃b:D. p(n)(u₁) = Q''.add(z, b) ∧ b ∈ coboundaries(Q'', n)",
				By(a.Unfolded(lifted[1], group.LeftCosetDef), set_basic.InImage))
			_, lifting := a.Obtain(
				"b is p(n)(c) for a c of Q.terms(n) that Q.d(n) kills",
				"∃c:C. c ∈ Q.terms(n) ∧ Q.d(n)(c) = Q.zero ∧ p(n)(c) = b",
				By(lifts, member))
			images := a.Have(
				"the image of Q'.d(n) is a submodule of Q'.terms(n + 1)",
				"submodule(R, complex_module(Q', n + 1), image(Q'.d(n), Q'.terms(n)))",
				Derive(func(b *Argument) {
					hom := b.Have(
						"Q'.d(n) is a homomorphism of the degree modules",
						"module_homomorphism(R, complex_module(Q', n), complex_module(Q', n + 1), Q'.d(n))",
						By(subCoboundaryHoms.At(n)))
					b.Show(
						"so its image is a submodule of its target module",
						By(module_homomorphism.ImageSubmodule.Read(hom)))
				}))
			a.Show(
				"p(n) kills u₁ − u − c, so it is i(n)(v), and i(n + 1)(w₁ − w) = "+
					"i(n + 1)(Q'.d(n)(v)): w₁ − w = Q'.d(n)(v), i(n + 1) being one-to-one",
				ByChase(
					Depth(1),
					subModules,
					middleModules,
					quotientModules,
					subCoboundaryHoms,
					middleCoboundaryHoms,
					iHoms,
					pHoms,
					iSquare,
					exact,
					uIn,
					uLifts,
					wIn,
					wPulls,
					pullBack[0],
					lifted[0],
					lifted[2],
					member,
					lifting,
					images))
		}),
})}

// CoconnectingHom — a quotient cocycle is related to the cocycle pulled
// back from its lift's coboundary. Sums and scalar multiples of lifts keep
// this relation, and its coset values give the coconnecting homomorphism.
var CoconnectingHom = coconnectingHomThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingHom",
	Key:  "prop_ce64a203d5ae6b4a",
	Build: ShortExactCochainComplexes.Law("∀n:num. "+
		"    module_homomorphism(R, "+
		"        quotient_module(restrict_module(complex_module(Q'', n), cocycles(Q'', n)), "+
		"            coboundaries(Q'', n)), "+
		"        quotient_module(restrict_module(complex_module(Q', n + 1), cocycles(Q', n + 1)), "+
		"            coboundaries(Q', n + 1)), "+
		"        coconnecting_hom(Q', Q, i, p, n))",
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat]) {
			sub, middle, quotient :=
				ShortExactCochainSubComplex.Read(S),
				ShortExactCochainMiddleComplex.Read(S),
				ShortExactCochainQuotientComplex.Read(S)
			iHoms := cochain_complex.CochainMapHom.Read(ShortExactCochainInclusionMap.Read(S))
			pHoms := cochain_complex.CochainMapHom.Read(ShortExactCochainProjectionMap.Read(S))
			dHoms := cochain_complex.CochainCoboundaryHom.Read(middle)
			quotientAt := a.Have(
				"the source degree is a module",
				"module_on(R, complex_module(Q'', n))",
				By(cochain_complex.CochainModules.Read(quotient)))
			subAt := a.Have(
				"the target degree is a module",
				"module_on(R, complex_module(Q', n + 1))",
				By(cochain_complex.CochainModules.Read(sub)))
			quotientDifferential := a.Have(
				"the source differential is linear",
				"module_homomorphism(R, complex_module(Q'', n), complex_module(Q'', n + 1), Q''.d(n))",
				By(cochain_complex.CochainCoboundaryHom.Read(quotient)))
			source := a.Have(
				"source cocycles form a module",
				"module_on(R, restrict_module(complex_module(Q'', n), cocycles(Q'', n)))",
				By(
					submodule.SubmoduleModuleOn.Read(quotientAt),
					cochain_complex.CocyclesKernel.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[D]()),
					module_homomorphism.KernelSubmodule.Read(quotientDifferential)))
			quotientBoundaries := a.Have(
				"source coboundaries form a submodule",
				"submodule(R, complex_module(Q'', n), coboundaries(Q'', n))",
				Derive(func(b *Argument) {
					b.Cases(b.Term("n = 0"))
					b.When(
						"at degree zero the coboundaries form the zero submodule",
						func(c *Argument, isZero Fact) {
							c.Do(isZero.Rw(), Unfold(cochain_complex.CoboundariesDef))
							c.Show(
								"the singleton zero is a submodule",
								By(submodule.ZeroSubmodule.Read(c.Hyp("module_on(R, complex_module(Q'', 0))"))))
						})
					b.Otherwise(
						"at a successor degree the coboundaries form the differential's image",
						func(c *Argument, positive Fact) {
							_, isSuc := c.ObtainAs[Nat](
								"a positive degree is a successor",
								"∃m:num. n = m + 1",
								By(positive, nat_arith.NonzeroIsSucc))
							c.Do(isSuc.Rw(), Simp(
								Fwd(cochain_complex.CoboundariesSucc.Read(quotient)),
								Fwd(chain_complex.ComplexModuleDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[D]()))))
							differential := c.Have(
								"the preceding differential is linear",
								"module_homomorphism(R, complex_module(Q'', m), complex_module(Q'', m + 1), Q''.d(m))",
								By(cochain_complex.CochainCoboundaryHom.Read(quotient)))
							c.Show(
								"the image is a submodule",
								By(
									module_homomorphism.ImageSubmodule.Read(differential),
									chain_complex.ComplexModuleDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[D]())))
						})
				}))
			quotientBoundaryCycles := a.Have(
				"source coboundaries are cocycles",
				"coboundaries(Q'', n) ⊆ cocycles(Q'', n)",
				Derive(func(b *Argument) {
					b.Cases(b.Term("n = 0"))
					b.When(
						"the zero coboundary is a cocycle",
						func(c *Argument, isZero Fact) {
							c.Do(isZero.Rw(), Unfold(cochain_complex.CoboundariesDef), Unfold(cochain_complex.CocyclesDef))
							zero := c.Have(
								"zero belongs to the source degree and the differential kills it",
								"Q''.zero ∈ Q''.terms(0) ∧ Q''.d(0)(Q''.zero) = Q''.zero",
								ByChase(
									Depth(0),
									cochain_complex.CochainModules.Read(quotient),
									cochain_complex.CochainCoboundaryHom.Read(quotient)))
							c.Show(
								"the singleton zero lies in the cocycles",
								BySets(zero))
						})
					b.Otherwise(
						"two consecutive coboundaries vanish",
						func(c *Argument, positive Fact) {
							_, isSuc := c.ObtainAs[Nat](
								"a positive degree is a successor",
								"∃m:num. n = m + 1",
								By(positive, nat_arith.NonzeroIsSucc))
							c.Do(isSuc.Rw(), Simp(
								Fwd(cochain_complex.CoboundariesSucc.Read(quotient)),
								Fwd(cochain_complex.CocyclesDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[D]()))))
							killed := c.Have(
								"the image of the preceding differential lies in this differential's kernel",
								"∀u:D. u ∈ Q''.terms(m) ⇒ Q''.d(m)(u) ∈ Q''.terms(m + 1) ∧ Q''.d(m + 1)(Q''.d(m)(u)) = Q''.zero",
								ByChase(
									Depth(0),
									cochain_complex.CochainModules.Read(quotient),
									cochain_complex.CochainCoboundaryHom.Read(quotient),
									cochain_complex.CochainCoboundaryTwice.Read(quotient)))
							c.Show(
								"the coboundary image lies in the cocycles",
								BySets(killed))
						})
				}))
			sourceBoundaries := a.Have(
				"source coboundaries form a submodule of cocycles",
				"submodule(R, restrict_module(complex_module(Q'', n), cocycles(Q'', n)), coboundaries(Q'', n))",
				By(quotientBoundaries, quotientBoundaryCycles, submodule.SubmoduleRestrict))
			subDifferential := a.Have(
				"the target differential is linear",
				"module_homomorphism(R, complex_module(Q', n + 1), complex_module(Q', n + 1 + 1), Q'.d(n + 1))",
				By(cochain_complex.CochainCoboundaryHom.Read(sub)))
			target := a.Have(
				"target cocycles form a module",
				"module_on(R, restrict_module(complex_module(Q', n + 1), cocycles(Q', n + 1)))",
				By(
					submodule.SubmoduleModuleOn.Read(subAt),
					cochain_complex.CocyclesKernel.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
					module_homomorphism.KernelSubmodule.Read(subDifferential)))
			subBoundaries := a.Have(
				"target coboundaries form a submodule",
				"submodule(R, complex_module(Q', n + 1), coboundaries(Q', n + 1))",
				Simp(Fwd(cochain_complex.CoboundariesSucc.Read(sub)), Fwd(chain_complex.ComplexModuleDef)),
				Derive(func(b *Argument) {
					differential := b.Have(
						"the preceding differential is linear",
						"module_homomorphism(R, complex_module(Q', n), complex_module(Q', n + 1), Q'.d(n))",
						By(cochain_complex.CochainCoboundaryHom.Read(sub)))
					b.Show(
						"the image is a submodule",
						By(
							module_homomorphism.ImageSubmodule.Read(differential),
							chain_complex.ComplexModuleDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]())))
				}))
			subBoundaryCycles := a.Have(
				"target coboundaries are cocycles",
				"coboundaries(Q', n + 1) ⊆ cocycles(Q', n + 1)",
				Simp(Fwd(cochain_complex.CoboundariesSucc.Read(sub)), Fwd(cochain_complex.CocyclesDef)),
				Derive(func(b *Argument) {
					killed := b.Have(
						"the image of the preceding differential lies in this differential's kernel",
						"∀u:B. u ∈ Q'.terms(n) ⇒ Q'.d(n)(u) ∈ Q'.terms(n + 1) ∧ Q'.d(n + 1)(Q'.d(n)(u)) = Q'.zero",
						ByChase(
							Depth(0),
							cochain_complex.CochainModules.Read(sub),
							cochain_complex.CochainCoboundaryHom.Read(sub),
							cochain_complex.CochainCoboundaryTwice.Read(sub)))
					b.Show(
						"the coboundary image lies in the cocycles",
						BySets(killed))
				}))
			targetBoundaries := a.Have(
				"target coboundaries form a submodule of cocycles",
				"submodule(R, "+
					"    restrict_module(complex_module(Q', n + 1), cocycles(Q', n + 1)), "+
					"    coboundaries(Q', n + 1))",
				By(subBoundaries, subBoundaryCycles, submodule.SubmoduleRestrict))

			relationTotal := a.Have(
				"every source cocycle has a related target cocycle",
				Statement{
					Binders: "∀z:D.",
					Hypotheses: []string{
						"z ∈ cocycles(Q'', n)",
					},
					Conclusion: "∃w:B. " +
						"    w ∈ cocycles(Q', n + 1) ∧ (∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = z ∧ i(n + 1)(w) = Q.d(n)(u))",
				},
				By(CocycleLiftPullback.Read(S)))
			relationAdd := a.Have(
				"sums of related pairs are related",
				Statement{
					Binders: "∀z₁ z₂:D. ∀w₁ w₂:B.",
					Hypotheses: []string{
						"z₁ ∈ cocycles(Q'', n)",
						"z₂ ∈ cocycles(Q'', n)",
						"w₁ ∈ cocycles(Q', n + 1)",
						"w₂ ∈ cocycles(Q', n + 1)",
						"∃u₁:C. u₁ ∈ Q.terms(n) ∧ p(n)(u₁) = z₁ ∧ i(n + 1)(w₁) = Q.d(n)(u₁)",
						"∃u₂:C. u₂ ∈ Q.terms(n) ∧ p(n)(u₂) = z₂ ∧ i(n + 1)(w₂) = Q.d(n)(u₂)",
					},
					Conclusion: "∃u:C. " +
						"    u ∈ Q.terms(n) ∧ p(n)(u) = Q''.add(z₁, z₂) ∧ i(n + 1)(Q'.add(w₁, w₂)) = Q.d(n)(u)",
				},
				Derive(func(b *Argument) {
					b.FixAs[D]("z₁")
					b.FixAs[D]("z₂")
					b.FixAs[B]("w₁")
					b.FixAs[B]("w₂")
					related := b.Assume()
					members := b.Have(
						"the target cocycles lie in the target degree",
						"w₁ ∈ Q'.terms(n + 1) ∧ w₂ ∈ Q'.terms(n + 1)",
						BySets(
							related,
							cochain_complex.CocyclesDef.At(b.TermAs[ComplexOps[A, B]]("Q'"), b.TermAs[Nat]("n + 1"))))
					_, firstLift := b.ObtainAs[C](
						"the first related pair has a lift",
						"∃u₁:C. u₁ ∈ Q.terms(n) ∧ p(n)(u₁) = z₁ ∧ i(n + 1)(w₁) = Q.d(n)(u₁)",
						By(related))
					_, secondLift := b.ObtainAs[C](
						"the second related pair has a lift",
						"∃u₂:C. u₂ ∈ Q.terms(n) ∧ p(n)(u₂) = z₂ ∧ i(n + 1)(w₂) = Q.d(n)(u₂)",
						By(related))
					b.Take(b.TermAs[C]("Q.add(u₁, u₂)"))
					b.Show(
						"the sum of the lifts realizes the sum of the related pairs",
						ByChase(Depth(0), pHoms, iHoms, dHoms, members, firstLift, secondLift))
				}))
			relationScale := a.Have(
				"scalar multiples of related pairs are related",
				Statement{
					Binders: "∀c:A. ∀z:D. ∀w:B.",
					Hypotheses: []string{
						"c ∈ R.carrier",
						"z ∈ cocycles(Q'', n)",
						"w ∈ cocycles(Q', n + 1)",
						"∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = z ∧ i(n + 1)(w) = Q.d(n)(u)",
					},
					Conclusion: "∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = Q''.smul(c, z) ∧ i(n + 1)(Q'.smul(c, w)) = Q.d(n)(u)",
				},
				Derive(func(b *Argument) {
					b.FixAs[A]("c")
					b.FixAs[D]("z")
					b.FixAs[B]("w")
					related := b.Assume()
					member := b.Have(
						"the target cocycle lies in the target degree",
						"w ∈ Q'.terms(n + 1)",
						Derive(func(c *Argument) {
							c.Show(
								"a cocycle lies in its degree",
								BySets(
									related,
									cochain_complex.CocyclesDef.At(c.TermAs[ComplexOps[A, B]]("Q'"), c.TermAs[Nat]("n + 1"))))
						}))
					_, lift := b.ObtainAs[C](
						"the related pair has a lift",
						"∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = z ∧ i(n + 1)(w) = Q.d(n)(u)",
						By(related))
					pHom := b.Have(
						"the projection is linear in the source degree",
						"module_homomorphism(R, complex_module(Q, n), complex_module(Q'', n), p(n))",
						By(pHoms))
					iHom := b.Have(
						"the inclusion is linear in the target degree",
						"module_homomorphism(R, complex_module(Q', n + 1), complex_module(Q, n + 1), i(n + 1))",
						By(iHoms))
					dHom := b.Have(
						"the coboundary is linear",
						"module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), Q.d(n))",
						By(dHoms))
					projects := b.Have(
						"u lifts z",
						"p(n)(u) = z",
						By(lift))
					pullsBack := b.Have(
						"w pulls back the coboundary of u",
						"i(n + 1)(w) = Q.d(n)(u)",
						By(lift))
					scaledLift := b.Have(
						"the scaled lift projects to the scaled cocycle",
						"p(n)(Q.smul(c, u)) = Q''.smul(c, z)",
						CalcEq(
							Leg(
								b.TermAs[D]("Q''.smul(c, p(n)(u))"),
								"the projection preserves scaling",
								By(module_homomorphism.HomSmul.Read(pHom), related, lift)),
							FinalLeg(
								"u projects to z",
								projects.Rw(),
								Basic()),
						))
					scaledPullback := b.Have(
						"the scaled target cocycle pulls back the coboundary of the scaled lift",
						"i(n + 1)(Q'.smul(c, w)) = Q.d(n)(Q.smul(c, u))",
						CalcEq(
							Leg(
								b.TermAs[C]("Q.smul(c, i(n + 1)(w))"),
								"the inclusion preserves scaling",
								By(module_homomorphism.HomSmul.Read(iHom), related, member)),
							Leg(
								b.TermAs[C]("Q.smul(c, Q.d(n)(u))"),
								"w pulls back the coboundary",
								pullsBack.Rw(),
								Basic()),
							FinalLeg(
								"the coboundary preserves scaling",
								By(module_homomorphism.HomSmul.Read(dHom), related, lift)),
						))
					b.Take(b.TermAs[C]("Q.smul(c, u)"))
					b.Show(
						"the scaled lift realizes the scaled related pair",
						ByChase(
							Depth(0),
							cochain_complex.CochainModules.Read(middle),
							related,
							lift,
							scaledLift,
							scaledPullback))
				}))
			relationValue := a.Have(
				"related cocycles compute the coconnecting map on their classes",
				Statement{
					Binders: "∀z:D. ∀w:B.",
					Hypotheses: []string{
						"z ∈ cocycles(Q'', n)",
						"w ∈ cocycles(Q', n + 1)",
						"∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = z ∧ i(n + 1)(w) = Q.d(n)(u)",
					},
					Conclusion: "coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, z, coboundaries(Q'', n))) = " +
						"left_coset(Q'.add, w, coboundaries(Q', n + 1))",
				},
				Derive(func(b *Argument) {
					b.FixAs[D]("z")
					b.FixAs[B]("w")
					related := b.Assume()
					member := b.Have(
						"the target cocycle lies in the target degree",
						"w ∈ Q'.terms(n + 1)",
						Derive(func(c *Argument) {
							c.Show(
								"a cocycle lies in its degree",
								BySets(
									related,
									cochain_complex.CocyclesDef.At(c.TermAs[ComplexOps[A, B]]("Q'"), c.TermAs[Nat]("n + 1"))))
						}))
					_, lift := b.ObtainAs[C](
						"the related pair has a lift",
						"∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = z ∧ i(n + 1)(w) = Q.d(n)(u)",
						By(related))
					b.Show(
						"the lift computes the image class",
						By(CoconnectingHomCoset.Read(S), related, member, lift))
				}))
			a.Show(
				"the relation induces a linear map on cohomology",
				By(
					source,
					target,
					sourceBoundaries,
					targetBoundaries,
					relationTotal,
					relationAdd,
					relationScale,
					relationValue,
					Where(
						module_homomorphism.QuotientRelationHom.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[D](), TypeBinder.BindC[B]()),
						"T",
						a.TermAs[Fun2[D, B, Bool]](
							"λz:D. λw:B. ∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = z ∧ i(n + 1)(w) = Q.d(n)(u)"))))
		}),
})}

// CoLongExactStart — the long exact sequence starts one-to-one: in degree
// 0 the map the injection induces on cohomology is one-to-one. The
// coboundaries of degree 0 are the zero alone, so a class of Q there is its
// one element, and i* sends the class of a cocycle w of Q' to the class
// {i(0)(w)}. Two classes of cocycles w₁, w₂ with one image then have
// i(0)(w₁) = i(0)(w₂), and i(0), one-to-one on Q'.terms(0) by the
// degreewise exactness, makes w₁ = w₂.
var CoLongExactStart = coLongExactStartThm{family.Add(registry.ProofEntry{
	Name: "CoLongExactStart",
	Key:  "prop_c56a0dd86b18c627",
	Build: ShortExactCochainComplexes.Law("injective_on(cohomology(Q', 0), cohomology_map(Q, i, 0))",
		func(a *Argument, S ShortExactCochainComplexesFact[on.R]) {
			sub, middle, iCochainMap :=
				ShortExactCochainSubComplex.Read(S),
				ShortExactCochainMiddleComplex.Read(S),
				ShortExactCochainInclusionMap.Read(S)
			iHoms := cochain_complex.CochainMapHom.Read(iCochainMap)
			exact := a.Unfolded(Read(ShortExactCochainDegreewise, S), chain_complex.ExactComplexesDef)
			i, zero := a.TermAs[Fun2[Nat, B, C]]("i"), a.TermAs[Nat]("0")

			singleton := a.Have(
				"a class of Q in degree 0 is its one element, the coboundaries there being the zero alone",
				"∀x:C. x ∈ Q.terms(0) ⇒ left_coset(Q.add, x, coboundaries(Q, 0)) = {x}",
				Derive(func(b *Argument) {
					b.FixAs[C]("x")
					xIn := b.Assume()
					sum := b.Have(
						"adding Q.zero leaves x, Q.terms(0) being a module",
						"Q.add(x, Q.zero) = x",
						ByChase(Depth(0), cochain_complex.CochainModules.Read(middle), xIn))
					b.Show(
						"the coboundaries of degree 0 are {Q.zero}, and its image under y ↦ x + y is {x}",
						Unfold(cochain_complex.CoboundariesDef),
						Unfold(group.LeftCosetDef),
						BySets(sum))
				}))

			// Two classes s and t of degree 0 with one image under i*.
			a.Do(Simp(Fwd(functions.InjectiveOnDef)))
			a.FixAs[Set[B]]("s")
			a.FixAs[Set[B]]("t")
			given := a.Conjuncts(
				a.Assume(),
				"s is a class of Q' in degree 0",
				"so is t",
				"i* sends s and t to one class")
			w1, sIs := a.ObtainAs[B](
				"s is the class of a cocycle w₁",
				"∃w₁:B. s = left_coset(Q'.add, w₁, coboundaries(Q', 0)) ∧ w₁ ∈ cocycles(Q', 0)",
				By(given[0], cochain_complex.InCohomology.Read(sub)))
			sClass := a.Conjuncts(
				sIs,
				"s is the class of w₁",
				"w₁ is a cocycle of Q'")
			w2, tIs := a.ObtainAs[B](
				"t is the class of a cocycle w₂",
				"∃w₂:B. t = left_coset(Q'.add, w₂, coboundaries(Q', 0)) ∧ w₂ ∈ cocycles(Q', 0)",
				By(given[1], cochain_complex.InCohomology.Read(sub)))
			tClass := a.Conjuncts(
				tIs,
				"t is the class of w₂",
				"w₂ is a cocycle of Q'")
			members := a.Have(
				"w₁ and w₂ lie in Q'.terms(0)",
				"w₁ ∈ Q'.terms(0) ∧ w₂ ∈ Q'.terms(0)",
				BySets(
					a.Unfolded(sClass[1], cochain_complex.CocyclesDef),
					a.Unfolded(tClass[1], cochain_complex.CocyclesDef)))
			images := a.Have(
				"so i(0)(w₁) and i(0)(w₂) lie in Q.terms(0)",
				"i(0)(w₁) ∈ Q.terms(0) ∧ i(0)(w₂) ∈ Q.terms(0)",
				ByChase(Depth(0), iHoms, members))

			sImage := a.Have(
				"i* sends s to {i(0)(w₁)}",
				"cohomology_map(Q, i, 0, s) = {i(0)(w₁)}",
				CalcEq(
					Leg(
						a.TermAs[Set[C]]("left_coset(Q.add, i(0)(w₁), coboundaries(Q, 0))"),
						"i* sends the class of w₁ to the class of i(0)(w₁)",
						sClass[0].Rw(),
						By(Read(cochain_complex.CohomologyMapCoset, sub, middle).At(i, zero, w1), iCochainMap, sClass[1])),
					FinalLeg(
						"a class of Q in degree 0 is its one element",
						By(singleton.At(a.TermAs[C]("i(0)(w₁)")), images)),
				))
			tImage := a.Have(
				"i* sends t to {i(0)(w₂)}",
				"cohomology_map(Q, i, 0, t) = {i(0)(w₂)}",
				CalcEq(
					Leg(
						a.TermAs[Set[C]]("left_coset(Q.add, i(0)(w₂), coboundaries(Q, 0))"),
						"i* sends the class of w₂ to the class of i(0)(w₂)",
						tClass[0].Rw(),
						By(Read(cochain_complex.CohomologyMapCoset, sub, middle).At(i, zero, w2), iCochainMap, tClass[1])),
					FinalLeg(
						"a class of Q in degree 0 is its one element",
						By(singleton.At(a.TermAs[C]("i(0)(w₂)")), images)),
				))
			oneSet := a.Have(
				"so the one-point images of s and t agree",
				"{i(0)(w₁)} = {i(0)(w₂)}",
				CalcEq(
					Leg(
						a.TermAs[Set[C]]("cohomology_map(Q, i, 0, s)"),
						"i* sends s to {i(0)(w₁)}",
						By(Normalized, sImage)),
					Leg(
						a.TermAs[Set[C]]("cohomology_map(Q, i, 0, t)"),
						"s and t have one image",
						By(given[2])),
					FinalLeg(
						"i* sends t to {i(0)(w₂)}",
						By(tImage)),
				))
			imagesAgree := a.Have(
				"two one-point sets that agree have one point",
				"i(0)(w₁) = i(0)(w₂)",
				BySets(oneSet))
			same := a.Have(
				"i(0) is one-to-one on Q'.terms(0), so w₁ = w₂",
				"w₁ = w₂",
				By(exact, members, imagesAgree, functions.InjectiveOnDef))
			a.Show(
				"so s and t are the class of one cocycle",
				sClass[0].Rw(),
				tClass[0].Rw(),
				same.Rw(),
				Basic())
		}),
})}

// CoLongExactMiddle — the long exact sequence at H^n(Q): the image of i*
// is the kernel of p*, an equation of two sets of classes read one class
// s at a time. Write N and M for the coboundaries of Q and of the
// quotient complex at n: the zero class of the quotient's cohomology is
// M, the class of its zero. A class in the image is i* of the class of a
// cocycle w of Q', which is the class of the cocycle i(n)(w), and p*
// sends that to the class of p(n)(i(n)(w)), the zero by exactness at
// Q.terms(n). Conversely a class of a cocycle u that p* sends to M has p(n)(u)
// in M, and a coboundary of the quotient is p(n)(c) for a coboundary c of
// Q that Q.d(n) kills: the zero at degree 0, and above it Q.d(m)(x) for a
// lift x of the y whose coboundary in the quotient is p(n)(u). Then p(n)
// kills u − c, so u − c is i(n)(w) for a w of Q'.terms(n); w is a cocycle,
// since i(n + 1)(Q'.d(n)(w)) = Q.d(n)(u − c) is zero and i(n + 1) is
// one-to-one; and u = i(n)(w) + c has the class of i(n)(w), i* of the
// class of w.
var CoLongExactMiddle = coLongExactMiddleThm{family.Add(registry.ProofEntry{
	Name: "CoLongExactMiddle",
	Key:  "prop_20dc3cda61e06f56",
	Build: ShortExactCochainComplexes.Law("∀n:num. "+
		"    exact_at(coboundaries(Q'', n), "+
		"        cohomology(Q', n), "+
		"        cohomology(Q, n), "+
		"        cohomology_map(Q, i, n), "+
		"        cohomology_map(Q'', p, n))",
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat]) {
			parts := []Fact{
				Read(ShortExactCochainSubComplex, S),
				Read(ShortExactCochainMiddleComplex, S),
				Read(ShortExactCochainQuotientComplex, S),
				Read(ShortExactCochainInclusionMap, S),
				Read(ShortExactCochainProjectionMap, S),
				Read(ShortExactCochainDegreewise, S),
			}
			sub, middle, quotient, iCochainMap, pCochainMap := parts[0], parts[1], parts[2], parts[3], parts[4]
			i, p := a.TermAs[Fun2[Nat, B, C]]("i"), a.TermAs[Fun2[Nat, C, D]]("p")
			iClauses := []Fact{
				Read(cochain_complex.CochainMapHom, iCochainMap),
				Read(cochain_complex.CochainMapSquare, iCochainMap),
			}
			pClauses := []Fact{
				Read(cochain_complex.CochainMapHom, pCochainMap),
				Read(cochain_complex.CochainMapSquare, pCochainMap),
			}
			iHoms, iSquare, pHoms, pSquare := iClauses[0], iClauses[1], pClauses[0], pClauses[1]
			exact := a.Unfolded(parts[5], chain_complex.ExactComplexesDef)
			subModules, middleModules, quotientModules :=
				cochain_complex.CochainModules.Read(sub),
				cochain_complex.CochainModules.Read(middle),
				cochain_complex.CochainModules.Read(quotient)
			subCoboundaryHoms, middleCoboundaryHoms, quotientCoboundaryHoms :=
				cochain_complex.CochainCoboundaryHom.Read(sub),
				cochain_complex.CochainCoboundaryHom.Read(middle),
				cochain_complex.CochainCoboundaryHom.Read(quotient)

			coboundaryFacts := a.Conjuncts(
				a.Have(
					"quotient coboundaries include zero and lift to "+
						"coboundaries of Q; adding a coboundary leaves a class",
					"Q''.zero ∈ coboundaries(Q'', n) ∧ "+
						"(∀b:D. b ∈ coboundaries(Q'', n) ⇒ b ∈ Q''.terms(n)) ∧ "+
						"(∀b:D. "+
						"    b ∈ coboundaries(Q'', n) ⇒ "+
						"    ∃c:C. c ∈ coboundaries(Q, n) ∧ c ∈ Q.terms(n) ∧ Q.d(n)(c) = Q.zero ∧ p(n)(c) = b) ∧ "+
						"(∀x c:C. "+
						"    x ∈ Q.terms(n) ∧ c ∈ coboundaries(Q, n) ⇒ "+
						"    left_coset(Q.add, Q.add(x, c), coboundaries(Q, n)) = "+
						"    left_coset(Q.add, x, coboundaries(Q, n)))",
					Derive(func(b *Argument) {
						b.Cases(b.Term("n = 0"))
						b.When(
							"at degree 0 the coboundaries are the zeros alone: "+
								"Q.zero lifts Q''.zero, and adding Q.zero moves nothing",
							func(c *Argument, isZero Fact) {
								c.Do(isZero.Rw(), Unfold(cochain_complex.CoboundariesDef), Simp(
									Fwd(set_basic.InSing.Inst[D]()),
									Fwd(set_basic.InSing.Inst[C]())), TrivialSimplify())
								c.Do(SplitConjAll(
									Case(
										"Q''.zero lies in Q''.terms(0)",
										Derive(func(d *Argument) {
											d.FixAs[D]("b")
											bIsZero := d.Assume()
											d.Show(
												"b is Q''.zero, the zero of Q''.terms(0)",
												ByChase(Depth(0), quotientModules, bIsZero))
										})),
									Case(
										"Q.zero lifts Q''.zero",
										Derive(func(d *Argument) {
											d.FixAs[D]("b")
											bIsZero := d.Assume()
											d.Take(d.Term("Q.zero"))
											d.Show(
												"Q.zero lies in Q.terms(0), and Q.d(0) and p(0) keep zero",
												ByChase(Depth(0), Normalized, middleModules, quotientModules, middleCoboundaryHoms, pHoms, bIsZero))
										})),
									Case(
										"x + Q.zero is x",
										Derive(func(d *Argument) {
											d.FixAs[C]("x")
											d.FixAs[C]("c")
											given := d.Assume()
											same := d.Have(
												"x + c is x, c being Q.zero",
												"Q.add(x, c) = x",
												ByChase(Depth(0), middleModules, given))
											d.Show(
												"so the two classes agree",
												same.Rw(),
												Basic())
										})),
								))
							})
						b.Otherwise(
							"above degree 0 they are the images of Q''.d(m) and Q.d(m), "+
								"Q''.d(m)(y) is p(m + 1)(Q.d(m)(x)) for a lift x of y",
							func(c *Argument, positive Fact) {
								m, isSuc := c.ObtainAs[Nat](
									"a positive degree is a successor",
									"∃m:num. n = m + 1",
									By(positive, nat_arith.NonzeroIsSucc.At(n)))
								c.Do(isSuc.Rw(), Simp(
									Fwd(Read(cochain_complex.CoboundariesSucc, middle)),
									Fwd(Read(cochain_complex.CoboundariesSucc, quotient))))
								c.Do(SplitConjAll(
									Case(
										"Q''.zero = Q''.d(m)(Q''.zero) is a coboundary",
										ByChase(Depth(0), quotientModules, quotientCoboundaryHoms)),
									Case(
										"Q''.d(m) maps Q''.terms(m) into Q''.terms(m + 1)",
										Derive(func(d *Argument) {
											d.FixAs[D]("b")
											coboundary := d.Assume()
											d.Show(
												"b = Q''.d(m)(y) lies in Q''.terms(m + 1)",
												ByChase(Depth(0), quotientModules, quotientCoboundaryHoms, coboundary))
										})),
									Case(
										"a coboundary Q''.d(m)(y) lifts to Q.d(m)(x)",
										Derive(func(d *Argument) {
											d.FixAs[D]("b")
											coboundary := d.Assume()
											_, yIs := d.Obtain(
												"b is Q''.d(m)(y) for a y of Q''.terms(m)",
												"∃y:D. b = Q''.d(m)(y) ∧ y ∈ Q''.terms(m)",
												By(coboundary, set_basic.InImage))
											_, xIs := d.Obtain(
												"y is p(m)(x) for an x of Q.terms(m), p(m) being onto",
												"∃x:C. x ∈ Q.terms(m) ∧ p(m)(x) = y",
												ByChase(Depth(1), middleModules, quotientModules, pHoms, exact, yIs))
											d.Take(d.Term("Q.d(m)(x)"))
											d.Show(
												"Q.d(m)(x) is a coboundary of Q in Q.terms(m + 1), Q.d(m + "+
													"1) kills it, and p(m + 1)(Q.d(m)(x)) = Q''.d(m)(p(m)(x)) = b",
												ByChase(
													Depth(0),
													middleModules,
													quotientModules,
													middleCoboundaryHoms,
													quotientCoboundaryHoms,
													cochain_complex.CochainCoboundaryTwice.Read(middle),
													pHoms,
													pSquare,
													xIs,
													yIs))
										})),
									Case(
										"x + Q.d(m)(v) has the class of x",
										Derive(func(d *Argument) {
											d.FixAs[C]("x")
											d.FixAs[C]("c")
											given := d.Assume()
											images := d.Have(
												"the image of Q.d(m) is a submodule of Q.terms(m + 1)",
												"submodule(R, complex_module(Q, m + 1), image(Q.d(m), Q.terms(m)))",
												Derive(func(e *Argument) {
													hom := e.Have(
														"Q.d(m) is a homomorphism of the degree modules",
														"module_homomorphism(R, complex_module(Q, m), complex_module(Q, m + 1), Q.d(m))",
														By(middleCoboundaryHoms.At(m)))
													e.Show(
														"so its image is a submodule of its target module",
														By(module_homomorphism.ImageSubmodule.Read(hom)))
												}))
											d.Show(
												"x + c and x differ by c, a member of the image",
												ByChase(Depth(0), middleModules, middleCoboundaryHoms, given, images))
										})),
								))
							})
					})),
				"Q''.zero is a coboundary of Q''",
				"a coboundary of Q'' lies in Q''.terms(n)",
				"a coboundary of Q'' lifts to a coboundary of Q that Q.d(n) kills",
				"adding a coboundary of Q leaves a class of Q")
			zeroIn, inQuotient, lifts, absorbs :=
				coboundaryFacts[0], coboundaryFacts[1], coboundaryFacts[2], coboundaryFacts[3]

			// The zero class of H^n(Q''): the coboundaries B'', the class of Q''.zero.
			quotientCoboundaries := a.Have(
				"so the coboundaries of Q'' lie in Q''.terms(n)",
				"coboundaries(Q'', n) ⊆ Q''.terms(n)",
				BySets(inQuotient))
			moduleAtN := a.Have(
				"Q''.terms(n) is a module",
				"module_on(R, complex_module(Q'', n))",
				By(quotientModules))
			groupAtN := a.Simplified(
				module.AddGroupOn.Read(moduleAtN),
				Fwd(module_record.ModuleAdditiveGroupDef))
			zeroClass := a.Have(
				"so the coboundaries of Q'' are the class of Q''.zero, "+
					"the identity of the additive group of Q''.terms(n)",
				"left_coset(Q''.add, Q''.zero, coboundaries(Q'', n)) = coboundaries(Q'', n)",
				By(group.LeftCosetOneOn.Read(groupAtN), quotientCoboundaries))

			// The two sets of classes of Q, a class s at a time: s is in the image of i*, or s is a class that p* sends to the zero class.
			a.Do(Simp(
				Fwd(module_homomorphism.ExactAtDef.Inst(
					TypeBinder.BindD[Set[D]](), TypeBinder.BindB[Set[B]](), TypeBinder.BindC[Set[C]]())),
				Fwd(set_basic.Extension.Inst[Set[C]]()),
				Fwd(group_homomorphism.InKernel.Inst(TypeBinder.BindA[Set[C]](), TypeBinder.BindB[Set[D]]()))))
			a.FixAs[Set[C]]("s")
			a.Iff()
			a.Forward(
				"i* sends the class of a cocycle w to the class of the cocycle "+
					"i(n)(w), and p* sends that to the class of p(n)(i(n)(w)) = Q''.zero",
				func(b *Argument, sIn Fact) {
					_, sIs := b.Obtain(
						"s is i*(t) for a class t of Q' at n",
						"∃t:set(B). s = cohomology_map(Q, i, n, t) ∧ t ∈ cohomology(Q', n)",
						By(sIn, set_basic.InImage.Inst(TypeBinder.BindA[Set[B]](), TypeBinder.BindB[Set[C]]())))
					sImage := b.Conjuncts(
						sIs,
						"s is i*(t)",
						"t is a class of Q' at n")
					w, tIs := b.ObtainAs[B](
						"t is the class of a cocycle w",
						"∃w:B. t = left_coset(Q'.add, w, coboundaries(Q', n)) ∧ w ∈ cocycles(Q', n)",
						By(sImage[1], cochain_complex.InCohomology.Read(sub)))
					tClass := b.Conjuncts(
						tIs,
						"t is the class of w",
						"w is a cocycle of Q'")
					wCocycle := b.Have(
						"w lies in Q'.terms(n) and Q'.d(n) kills it",
						"w ∈ Q'.terms(n) ∧ Q'.d(n)(w) = Q'.zero",
						BySets(b.Unfolded(tClass[1], cochain_complex.CocyclesDef)))
					mappedOpen := b.Have(
						"i(n)(w) lies in Q.terms(n), and Q.d(n)(i(n)(w)) = i(n + 1)(Q'.d(n)(w)) = Q.zero",
						"i(n)(w) ∈ Q.terms(n) ∧ Q.d(n)(i(n)(w)) = Q.zero",
						ByChase(Depth(0), subModules, middleModules, subCoboundaryHoms, iHoms, iSquare, wCocycle))
					mappedCocycle := b.Have(
						"so i(n)(w) is a cocycle of Q",
						"i(n)(w) ∈ cocycles(Q, n)",
						Simp(Fwd(cochain_complex.CocyclesDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()))),
						BySets(mappedOpen))
					mappedClass := b.Have(
						"and its class is a class of Q",
						"left_coset(Q.add, i(n)(w), coboundaries(Q, n)) ∈ cohomology(Q, n)",
						Simp(Fwd(cochain_complex.InCohomology.Read(middle))),
						Derive(func(c *Argument) {
							c.Take(c.TermAs[C]("i(n)(w)"))
							c.Show(
								"the class of i(n)(w) is the class of the cocycle i(n)(w)",
								By(mappedCocycle))
						}))
					killed := b.Have(
						"p(n)(i(n)(w)) = Q''.zero, the sequence being exact at Q.terms(n)",
						"p(n)(i(n)(w)) = Q''.zero",
						ByChase(Depth(0), subModules, middleModules, quotientModules, iHoms, pHoms, exact, wCocycle))
					// i* sends the class of w to the class of i(n)(w), and p* sends that to the class of p(n)(i(n)(w)).
					iClass := b.Have(
						"i* sends the class of w to the class of i(n)(w)",
						"cohomology_map(Q, i, n, left_coset(Q'.add, w, coboundaries(Q', n))) = "+
							"left_coset(Q.add, i(n)(w), coboundaries(Q, n))",
						By(Read(cochain_complex.CohomologyMapCoset, sub, middle).At(i, n, w), iCochainMap, tClass[1]))
					pClass := b.Have(
						"p* sends that class to the class of p(n)(i(n)(w))",
						"cohomology_map(Q'', p, n, left_coset(Q.add, i(n)(w), coboundaries(Q, n))) = "+
							"left_coset(Q''.add, p(n)(i(n)(w)), coboundaries(Q'', n))",
						By(
							Read(cochain_complex.CohomologyMapCoset, middle, quotient).At(p, n, b.TermAs[C]("i(n)(w)")),
							pCochainMap,
							mappedCocycle))
					b.Do(sImage[0].Rw(), tClass[0].Rw(), iClass.Rw(), pClass.Rw())
					b.Show(
						"so s is the class of i(n)(w), and p* sends it to the class of Q''.zero, the zero class",
						killed.Rw(),
						By(mappedClass, zeroClass))
				})
			a.Backward(
				"p* sends the class of a cocycle u to zero: p(n)(u) = p(n)(c), c "+
					"a coboundary, u − c = i(n)(w), and i* sends the class of w to it",
				func(b *Argument, sIn Fact) {
					kernel := b.Conjuncts(
						sIn,
						"s is a class of Q at n",
						"p* sends s to the zero class")
					u, sIs := b.ObtainAs[C](
						"s is the class of a cocycle u",
						"∃u:C. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
						By(kernel[0], cochain_complex.InCohomology.Read(middle)))
					sClass := b.Conjuncts(
						sIs,
						"s is the class of u",
						"u is a cocycle of Q")
					uCocycle := b.Have(
						"u lies in Q.terms(n) and Q.d(n) kills it",
						"u ∈ Q.terms(n) ∧ Q.d(n)(u) = Q.zero",
						BySets(b.Unfolded(sClass[1], cochain_complex.CocyclesDef)))
					imageZero := b.Have(
						"so the class of p(n)(u) is the zero class",
						"left_coset(Q''.add, p(n)(u), coboundaries(Q'', n)) = coboundaries(Q'', n)",
						CalcEq(
							Leg(
								b.TermAs[Set[D]]("cohomology_map(Q'', p, n, s)"),
								"the class of p(n)(u) is p*(s), s being the class of the cocycle u",
								sClass[0].Rw(),
								By(Read(cochain_complex.CohomologyMapCoset, middle, quotient).At(p, n, u), pCochainMap, sClass[1])),
							FinalLeg(
								"which is the zero class",
								By(kernel[1])),
						))
					ownClass := b.Have(
						"p(n)(u) lies in its own class, as p(n)(u) + Q''.zero",
						"p(n)(u) ∈ left_coset(Q''.add, p(n)(u), coboundaries(Q'', n))",
						Derive(func(c *Argument) {
							c.Do(Simp(
								Fwd(group.LeftCosetDef.Inst[D]()),
								Fwd(set_basic.InImage.Inst(TypeBinder.BindA[D](), TypeBinder.BindB[D]()))))
							c.Take(c.Term("Q''.zero"))
							c.Show(
								"p(n)(u) = p(n)(u) + Q''.zero, and Q''.zero is a coboundary",
								ByChase(Depth(0), middleModules, quotientModules, pHoms, uCocycle, zeroIn))
						}))
					c, lifting := b.ObtainAs[C](
						"so p(n)(u), a coboundary of Q'', is p(n)(c) for a coboundary c of Q that Q.d(n) kills",
						"∃c:C. c ∈ coboundaries(Q, n) ∧ c ∈ Q.terms(n) ∧ Q.d(n)(c) = Q.zero ∧ p(n)(c) = p(n)(u)",
						By(lifts, ownClass, imageZero))
					cCoboundary := b.Conjuncts(
						lifting,
						"c is a coboundary of Q",
						"c lies in Q.terms(n)",
						"Q.d(n) kills c",
						"p(n)(c) = p(n)(u)")[0]
					w, wIs := b.ObtainAs[B](
						"p(n) kills u − c, so u − c is i(n)(w) for a w of "+
							"Q'.terms(n), the sequence being exact at Q.terms(n)",
						"∃w:B. w ∈ Q'.terms(n) ∧ i(n)(w) = Q.add(u, Q.neg(c))",
						ByChase(
							Depth(1),
							subModules,
							middleModules,
							quotientModules,
							iHoms,
							pHoms,
							exact,
							uCocycle,
							lifting))
					pull := b.Conjuncts(
						wIs,
						"w lies in Q'.terms(n)",
						"i(n)(w) = u − c")
					killed := b.Have(
						"i(n + 1)(Q'.d(n)(w)) = Q.d(n)(u − c) is zero and i(n + 1) is one-to-one, so Q'.d(n) kills w",
						"Q'.d(n)(w) = Q'.zero",
						ByChase(
							Depth(1),
							subModules,
							middleModules,
							subCoboundaryHoms,
							middleCoboundaryHoms,
							iHoms,
							iSquare,
							exact,
							uCocycle,
							lifting,
							wIs))
					wCocycle := b.Have(
						"so w is a cocycle of Q'",
						"w ∈ cocycles(Q', n)",
						Simp(Fwd(cochain_complex.CocyclesDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()))),
						BySets(pull[0], killed))
					sum := b.Conjuncts(
						b.Have(
							"i(n)(w) lies in Q.terms(n), and u = i(n)(w) + c",
							"i(n)(w) ∈ Q.terms(n) ∧ u = Q.add(i(n)(w), c)",
							ByChase(Depth(0), subModules, middleModules, iHoms, uCocycle, lifting, wIs)),
						"i(n)(w) lies in Q.terms(n)",
						"u = i(n)(w) + c")
					sameClass := b.Have(
						"u and i(n)(w) differ by the coboundary c, so they have one class",
						"left_coset(Q.add, u, coboundaries(Q, n)) = left_coset(Q.add, i(n)(w), coboundaries(Q, n))",
						sum[1].Rw(),
						By(absorbs.At(b.TermAs[C]("i(n)(w)"), c), sum[0], cCoboundary))
					wClass := b.Have(
						"the class of w is a class of Q'",
						"left_coset(Q'.add, w, coboundaries(Q', n)) ∈ cohomology(Q', n)",
						Simp(Fwd(cochain_complex.InCohomology.Read(sub))),
						Derive(func(d *Argument) {
							d.Take(w)
							d.Show(
								"the class of w is the class of the cocycle w",
								By(wCocycle))
						}))
					iClass := b.Have(
						"i* sends the class of w to the class of i(n)(w)",
						"cohomology_map(Q, i, n, left_coset(Q'.add, w, coboundaries(Q', n))) = "+
							"left_coset(Q.add, i(n)(w), coboundaries(Q, n))",
						By(Read(cochain_complex.CohomologyMapCoset, sub, middle).At(i, n, w), iCochainMap, wCocycle))
					b.Do(Simp(Fwd(set_basic.InImage.Inst(TypeBinder.BindA[Set[B]](), TypeBinder.BindB[Set[C]]()))))
					b.Take(b.TermAs[Set[B]]("left_coset(Q'.add, w, coboundaries(Q', n))"))
					b.Show(
						"s is the class of u, which is the class of i(n)(w), i* of the class of w",
						sClass[0].Rw(),
						iClass.Rw(),
						By(sameClass, wClass))
				})
		}),
})}

// CoLongExactQuotient — the long exact sequence at H^n of the quotient
// complex: the image of p* is the kernel of δ, an equation of two sets of
// classes read one class s at a time. Write N for the coboundaries of Q'
// at n + 1, the image of Q'.d(n): the zero class of H^(n+1)(Q') is N, the
// class of the zero of Q'. A class in the image of p* is p* of the class
// of a cocycle u of Q at n: the class of p(n)(u), a cocycle of the
// quotient complex, p being a cochain map; Q.d(n) kills u, so the zero of
// Q' pulls Q.d(n)(u) back, and δ, computed from the lift u itself, sends
// the class of p(n)(u) to the zero class. Conversely a class of a cocycle
// z of the quotient complex that δ sends to the zero class: z lifts to u
// in Q.terms(n), p(n) being onto, and Q.d(n)(u) = i(n + 1)(w) for a w of
// Q'.terms(n + 1); δ sends the class of z to the class of w, which is N, so
// w = Q'.d(n)(v) for a v of Q'.terms(n). Then x = u − i(n)(v) is a cocycle of Q,
// Q.d(n)(x) being i(n + 1)(w) − i(n + 1)(Q'.d(n)(v)), the zero of Q, by the
// square; and p(n)(x) = z, p(n) killing i(n)(v); p* sends the class of x
// to the class of z.
var CoLongExactQuotient = coLongExactQuotientThm{family.Add(registry.ProofEntry{
	Name: "CoLongExactQuotient",
	Key:  "prop_2e609f63e7cce3d4",
	Build: ShortExactCochainComplexes.Law("∀n:num. "+
		"    exact_at(coboundaries(Q', n + 1), "+
		"        cohomology(Q, n), "+
		"        cohomology(Q'', n), "+
		"        cohomology_map(Q'', p, n), "+
		"        coconnecting_hom(Q', Q, i, p, n))",
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat]) {
			parts := []Fact{
				Read(ShortExactCochainSubComplex, S),
				Read(ShortExactCochainMiddleComplex, S),
				Read(ShortExactCochainQuotientComplex, S),
				Read(ShortExactCochainInclusionMap, S),
				Read(ShortExactCochainProjectionMap, S),
				Read(ShortExactCochainDegreewise, S),
			}
			sub, middle, quotient, pCochainMap := parts[0], parts[1], parts[2], parts[4]
			p := a.TermAs[Fun2[Nat, C, D]]("p")
			iClauses := []Fact{
				Read(cochain_complex.CochainMapHom, parts[3]),
				Read(cochain_complex.CochainMapSquare, parts[3]),
			}
			pClauses := []Fact{
				Read(cochain_complex.CochainMapHom, pCochainMap),
				Read(cochain_complex.CochainMapSquare, pCochainMap),
			}
			iHoms, iSquare, pHoms, pSquare := iClauses[0], iClauses[1], pClauses[0], pClauses[1]
			exact := a.Unfolded(parts[5], chain_complex.ExactComplexesDef)
			subModules, middleModules, quotientModules :=
				cochain_complex.CochainModules.Read(sub),
				cochain_complex.CochainModules.Read(middle),
				cochain_complex.CochainModules.Read(quotient)
			subCoboundaryHoms, middleCoboundaryHoms, quotientCoboundaryHoms :=
				cochain_complex.CochainCoboundaryHom.Read(sub),
				cochain_complex.CochainCoboundaryHom.Read(middle),
				cochain_complex.CochainCoboundaryHom.Read(quotient)

			// The zero class of H^(n+1)(Q'): the coboundaries N, the image of Q'.d(n), and the class of Q'.zero.
			coboundariesSub := a.Have(
				"the coboundaries of Q' at n + 1 are the image of Q'.d(n)",
				"coboundaries(Q', n + 1) = image(Q'.d(n), Q'.terms(n))",
				By(Read(cochain_complex.CoboundariesSucc, sub).At(n)))
			images := a.Have(
				"the image of Q'.d(n) is a submodule of Q'.terms(n + 1)",
				"submodule(R, complex_module(Q', n + 1), image(Q'.d(n), Q'.terms(n)))",
				Derive(func(b *Argument) {
					hom := b.Have(
						"Q'.d(n) is a homomorphism of the degree modules",
						"module_homomorphism(R, complex_module(Q', n), complex_module(Q', n + 1), Q'.d(n))",
						By(subCoboundaryHoms.At(n)))
					b.Show(
						"so its image is a submodule of its target module",
						By(module_homomorphism.ImageSubmodule.Read(hom)))
				}))
			subgroup := a.Simplified(
				submodule.SubmoduleSubgroup.Read(images),
				Fwd(module_record.ModuleAdditiveGroupDef))
			moduleAtNext := a.Have(
				"Q'.terms(n + 1) is a module",
				"module_on(R, complex_module(Q', n + 1))",
				By(subModules))
			groupAtNext := a.Simplified(
				module.AddGroupOn.Read(moduleAtNext),
				Fwd(module_record.ModuleAdditiveGroupDef))
			zeroClass := a.Have(
				"so the image of Q'.d(n) is the class of Q'.zero, "+
					"the identity of the additive group of Q'.terms(n + 1)",
				"left_coset(Q'.add, Q'.zero, image(Q'.d(n), Q'.terms(n))) = image(Q'.d(n), Q'.terms(n))",
				By(group.LeftCosetOneOn.Read(groupAtNext), group.SubgroupSubset, subgroup))

			// The two sets of classes of Q'', a class s at a time: s is p* of a class of Q, or s is a class that δ sends to the zero class.
			a.Do(Simp(
				Fwd(module_homomorphism.ExactAtDef.Inst(
					TypeBinder.BindD[Set[B]](), TypeBinder.BindB[Set[C]](), TypeBinder.BindC[Set[D]]())),
				Fwd(set_basic.Extension.Inst[Set[D]]()),
				Fwd(group_homomorphism.InKernel.Inst(TypeBinder.BindA[Set[D]](), TypeBinder.BindB[Set[B]]()))))
			a.FixAs[Set[D]]("s")
			a.Iff()
			a.Forward(
				"p* sends the class of a cocycle u to the class of p(n)(u), "+
					"which δ computes from the lift u and sends to the zero class",
				func(b *Argument, sIn Fact) {
					_, sIs := b.Obtain(
						"s is p*(t) for a class t of Q at n",
						"∃t:set(C). s = cohomology_map(Q'', p, n, t) ∧ t ∈ cohomology(Q, n)",
						By(sIn, set_basic.InImage.Inst(TypeBinder.BindA[Set[C]](), TypeBinder.BindB[Set[D]]())))
					sMap := b.Conjuncts(
						sIs,
						"s is p*(t)",
						"t is a class of Q at n")
					u, tIs := b.ObtainAs[C](
						"t is the class of a cocycle u",
						"∃u:C. t = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
						By(sMap[1], cochain_complex.InCohomology.Read(middle)))
					tClass := b.Conjuncts(
						tIs,
						"t is the class of u",
						"u is a cocycle of Q")
					uCocycle := b.Have(
						"u lies in Q.terms(n) and Q.d(n) kills it",
						"u ∈ Q.terms(n) ∧ Q.d(n)(u) = Q.zero",
						BySets(b.Unfolded(tClass[1], cochain_complex.CocyclesDef)))
					zOpen := b.Have(
						"p(n)(u) lies in Q''.terms(n), and Q''.d(n)(p(n)(u)) "+
							"= p(n + 1)(Q.d(n)(u)), the zero of Q''.terms(n + 1)",
						"p(n)(u) ∈ Q''.terms(n) ∧ Q''.d(n)(p(n)(u)) = Q''.zero",
						ByChase(
							Depth(0),
							middleModules,
							quotientModules,
							middleCoboundaryHoms,
							quotientCoboundaryHoms,
							pHoms,
							pSquare,
							uCocycle))
					zCocycle := b.Have(
						"so p(n)(u) is a cocycle of the quotient complex",
						"p(n)(u) ∈ cocycles(Q'', n)",
						Simp(Fwd(cochain_complex.CocyclesDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[D]()))),
						BySets(zOpen))
					zeroPulls := b.Have(
						"Q.d(n)(u) is Q.zero, which Q'.zero pulls back",
						"Q'.zero ∈ Q'.terms(n + 1) ∧ i(n + 1)(Q'.zero) = Q.d(n)(u)",
						ByChase(Depth(0), subModules, middleModules, middleCoboundaryHoms, iHoms, uCocycle))
					classIs := b.Have(
						"δ, computed from the lift u, sends the class of p(n)(u) to the class of Q'.zero",
						"coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, p(n)(u), coboundaries(Q'', n))) = "+
							"left_coset(Q'.add, Q'.zero, coboundaries(Q', n + 1))",
						By(
							CoconnectingHomCoset.Read(S).At(n, b.TermAs[D]("p(n)(u)"), u, b.TermAs[B]("Q'.zero")),
							zCocycle,
							uCocycle,
							zeroPulls))
					pClass := b.Have(
						"p* sends the class of u to the class of p(n)(u)",
						"cohomology_map(Q'', p, n, left_coset(Q.add, u, coboundaries(Q, n))) = "+
							"left_coset(Q''.add, p(n)(u), coboundaries(Q'', n))",
						By(Read(cochain_complex.CohomologyMapCoset, middle, quotient).At(p, n, u), pCochainMap, tClass[1]))
					zClass := b.Have(
						"the class of p(n)(u) is a class of the quotient complex at n",
						"left_coset(Q''.add, p(n)(u), coboundaries(Q'', n)) ∈ cohomology(Q'', n)",
						Simp(Fwd(cochain_complex.InCohomology.Read(quotient))),
						Derive(func(c *Argument) {
							c.Take(c.Term("p(n)(u)"))
							c.Show(
								"the class of p(n)(u) is the class of the cocycle p(n)(u)",
								By(zCocycle))
						}))
					b.Show(
						"s is p*(t), t the class of u, so s is the class of p(n)(u), which δ sends to the zero class",
						sMap[0].Rw(),
						tClass[0].Rw(),
						pClass.Rw(),
						classIs.Rw(),
						coboundariesSub.Rw(),
						By(zClass, zeroClass))
				})
			a.Backward(
				"δ(s) being zero, a lift u of z has Q.d(n)(u) pull back to a "+
					"coboundary Q'.d(n)(v), and p* sends the class of u − i(n)(v) to s",
				func(b *Argument, sIn Fact) {
					kernel := b.Conjuncts(
						sIn,
						"s is a class of the quotient complex at n",
						"δ sends s to the zero class")
					z, sIs := b.ObtainAs[D](
						"s is the class of a cocycle z",
						"∃z:D. s = left_coset(Q''.add, z, coboundaries(Q'', n)) ∧ z ∈ cocycles(Q'', n)",
						By(kernel[0], cochain_complex.InCohomology.Read(quotient)))
					sClass := b.Conjuncts(
						sIs,
						"s is the class of z",
						"z is a cocycle of the quotient complex")
					zCocycle := b.Have(
						"z lies in Q''.terms(n) and Q''.d(n) kills it",
						"z ∈ Q''.terms(n) ∧ Q''.d(n)(z) = Q''.zero",
						BySets(b.Unfolded(sClass[1], cochain_complex.CocyclesDef)))
					u, uIs := b.ObtainAs[C](
						"z lifts to a u of Q.terms(n), p(n) being onto",
						"∃u:C. u ∈ Q.terms(n) ∧ p(n)(u) = z",
						ByChase(Depth(1), middleModules, quotientModules, pHoms, exact, zCocycle))
					lift := b.Conjuncts(
						uIs,
						"u lies in Q.terms(n)",
						"u lifts z")
					w, wIs := b.ObtainAs[B](
						"p(n + 1) kills Q.d(n)(u), as p(n + 1)(Q.d(n)(u)) = Q''.d(n)(z), "+
							"so Q.d(n)(u) is i(n + 1)(w) for a w of Q'.terms(n + 1)",
						"∃w:B. w ∈ Q'.terms(n + 1) ∧ i(n + 1)(w) = Q.d(n)(u)",
						ByChase(
							Depth(1),
							subModules,
							middleModules,
							quotientModules,
							middleCoboundaryHoms,
							quotientCoboundaryHoms,
							iHoms,
							pHoms,
							pSquare,
							exact,
							zCocycle,
							uIs))
					pull := b.Conjuncts(
						wIs,
						"w lies in Q'.terms(n + 1)",
						"w pulls back Q.d(n)(u)")
					classIs := b.Have(
						"δ sends the class of z to the class of w",
						"coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, z, coboundaries(Q'', n))) = "+
							"left_coset(Q'.add, w, coboundaries(Q', n + 1))",
						By(CoconnectingHomCoset.Read(S).At(n, z, u, w), sClass[1], lift[0], lift[1], pull[0], pull[1]))
					wZero := b.Have(
						"so the class of w is the zero class, the class of Q'.zero",
						"left_coset(Q'.add, w, image(Q'.d(n), Q'.terms(n))) = "+
							"left_coset(Q'.add, Q'.zero, image(Q'.d(n), Q'.terms(n)))",
						CalcEq(
							Leg(
								b.TermAs[Set[B]]("coconnecting_hom(Q', Q, i, p, n, s)"),
								"the class of w is δ(s), s being the class of z",
								coboundariesSub.RwRev(),
								sClass[0].Rw(),
								By(classIs)),
							Leg(
								b.TermAs[Set[B]]("image(Q'.d(n), Q'.terms(n))"),
								"which is the zero class",
								coboundariesSub.RwRev(),
								By(kernel[1])),
							FinalLeg(
								"the class of Q'.zero",
								By(zeroClass)),
						))
					_, vIs := b.ObtainAs[B](
						"so w is a coboundary Q'.d(n)(v)",
						"∃v:B. v ∈ Q'.terms(n) ∧ w = Q'.d(n)(v)",
						ByChase(Depth(0), subModules, subCoboundaryHoms, images, pull[0], wZero))
					xIs := b.Let("x", b.Term("Q.add(u, Q.neg(i(n)(v)))"))
					xOpen := b.Have(
						"x lies in Q.terms(n); the square identifies "+
							"Q.d(n)(x) with i(n + 1)(w − Q'.d(n)(v)), which is zero",
						"x ∈ Q.terms(n) ∧ Q.d(n)(x) = Q.zero",
						ByChase(
							Depth(0),
							subModules,
							middleModules,
							subCoboundaryHoms,
							middleCoboundaryHoms,
							iHoms,
							iSquare,
							uIs,
							pull[1],
							vIs,
							xIs))
					xCocycle := b.Have(
						"so x is a cocycle of Q",
						"x ∈ cocycles(Q, n)",
						Simp(Fwd(cochain_complex.CocyclesDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()))),
						BySets(xOpen))
					xLifts := b.Have(
						"p(n) carries x to z, as p(n) kills i(n)(v) by exactness",
						"p(n)(x) = z",
						ByChase(Depth(0), subModules, middleModules, quotientModules, iHoms, pHoms, exact, uIs, vIs, xIs))
					xClass := b.Have(
						"the class of x is a class of Q at n",
						"left_coset(Q.add, x, coboundaries(Q, n)) ∈ cohomology(Q, n)",
						Simp(Fwd(cochain_complex.InCohomology.Read(middle))),
						Derive(func(c *Argument) {
							c.Take(c.Term("x"))
							c.Show(
								"the class of x is the class of the cocycle x",
								By(xCocycle))
						}))
					xMaps := b.Have(
						"p* sends the class of x to the class of p(n)(x)",
						"cohomology_map(Q'', p, n, left_coset(Q.add, x, coboundaries(Q, n))) = "+
							"left_coset(Q''.add, p(n)(x), coboundaries(Q'', n))",
						By(
							Read(cochain_complex.CohomologyMapCoset, middle, quotient).At(p, n, b.TermAs[C]("x")),
							pCochainMap,
							xCocycle))
					b.Do(Simp(Fwd(set_basic.InImage.Inst(TypeBinder.BindA[Set[C]](), TypeBinder.BindB[Set[D]]()))))
					b.Take(b.Term("left_coset(Q.add, x, coboundaries(Q, n))"))
					b.Show(
						"s, the class of z, is p* of the class of x",
						xMaps.Rw(),
						xLifts.Rw(),
						By(sClass[0], xClass))
				})
		}),
})}

// CoLongExactSub — the long exact sequence at H^(n+1)(Q'): the image of
// the connecting map is the kernel of i's map, an equation of two sets of
// classes read one class s at a time. Write N for the coboundaries of Q at
// n + 1, the image of Q.d(n): the zero class of H^(n+1)(Q) is N, the class
// of the zero of Q. A class in the image is δ of the class of a cocycle z
// of the quotient complex at n. CocycleLiftPullback supplies a lift u in
// Q.terms(n) and a cocycle w in Q'.terms(n + 1) with i(n + 1)(w) = Q.d(n)(u), so δ sends
// the class of z to the class of w. Then i* sends the class of w to the
// class of i(n + 1)(w) = Q.d(n)(u), a member of N, hence to N. Conversely a
// class of a cocycle w that i* sends to N has
// i(n + 1)(w) in N, i(n + 1)(w) = Q.d(n)(u); then z = p(n)(u) is a cocycle
// of the quotient complex, its coboundary being p(n + 1)(i(n + 1)(w)),
// zero by exactness, and δ sends the class of z to the class of w.
var CoLongExactSub = coLongExactSubThm{family.Add(registry.ProofEntry{
	Name: "CoLongExactSub",
	Key:  "prop_7957906c917317cb",
	Build: ShortExactCochainComplexes.Law("∀n:num. "+
		"    exact_at(coboundaries(Q, n + 1), "+
		"        cohomology(Q'', n), "+
		"        cohomology(Q', n + 1), "+
		"        coconnecting_hom(Q', Q, i, p, n), "+
		"        cohomology_map(Q, i, n + 1))",
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat]) {
			parts := []Fact{
				Read(ShortExactCochainSubComplex, S),
				Read(ShortExactCochainMiddleComplex, S),
				Read(ShortExactCochainQuotientComplex, S),
				Read(ShortExactCochainInclusionMap, S),
				Read(ShortExactCochainProjectionMap, S),
				Read(ShortExactCochainDegreewise, S),
			}
			sub, middle, quotient, iCochainMap := parts[0], parts[1], parts[2], parts[3]
			i := a.TermAs[Fun2[Nat, B, C]]("i")
			iHoms := Read(cochain_complex.CochainMapHom, iCochainMap)
			pHoms, pSquare :=
				Read(cochain_complex.CochainMapHom, parts[4]), Read(cochain_complex.CochainMapSquare, parts[4])
			exact := a.Unfolded(parts[5], chain_complex.ExactComplexesDef)
			subModules, middleModules, quotientModules :=
				cochain_complex.CochainModules.Read(sub),
				cochain_complex.CochainModules.Read(middle),
				cochain_complex.CochainModules.Read(quotient)
			middleCoboundaryHoms, quotientCoboundaryHoms :=
				cochain_complex.CochainCoboundaryHom.Read(middle),
				cochain_complex.CochainCoboundaryHom.Read(quotient)

			// The zero class of H^(n+1)(Q): the coboundaries N, the image of Q.d(n), and the class of Q.zero.
			coboundariesQ := a.Have(
				"the coboundaries of Q at n + 1 are the image of Q.d(n)",
				"coboundaries(Q, n + 1) = image(Q.d(n), Q.terms(n))",
				By(Read(cochain_complex.CoboundariesSucc, middle).At(n)))
			images := a.Have(
				"the image of Q.d(n) is a submodule of Q.terms(n + 1)",
				"submodule(R, complex_module(Q, n + 1), image(Q.d(n), Q.terms(n)))",
				Derive(func(b *Argument) {
					hom := b.Have(
						"Q.d(n) is a homomorphism of the degree modules",
						"module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), Q.d(n))",
						By(middleCoboundaryHoms.At(n)))
					b.Show(
						"so its image is a submodule of its target module",
						By(module_homomorphism.ImageSubmodule.Read(hom)))
				}))
			subgroup := a.Simplified(
				submodule.SubmoduleSubgroup.Read(images),
				Fwd(module_record.ModuleAdditiveGroupDef))
			moduleAtNext := a.Have(
				"Q.terms(n + 1) is a module",
				"module_on(R, complex_module(Q, n + 1))",
				By(middleModules))
			groupAtNext := a.Simplified(
				module.AddGroupOn.Read(moduleAtNext),
				Fwd(module_record.ModuleAdditiveGroupDef))
			zeroClass := a.Have(
				"so the image of Q.d(n) is the class of Q.zero, the "+
					"identity of the additive group of Q.terms(n + 1)",
				"left_coset(Q.add, Q.zero, image(Q.d(n), Q.terms(n))) = image(Q.d(n), Q.terms(n))",
				By(group.LeftCosetOneOn.Read(groupAtNext), group.SubgroupSubset, subgroup))

			// The two sets of classes of Q', a class s at a time: s is in the image of δ, or s is a class that i* sends to the zero class.
			a.Do(Simp(
				Fwd(module_homomorphism.ExactAtDef.Inst(
					TypeBinder.BindD[Set[C]](), TypeBinder.BindB[Set[D]](), TypeBinder.BindC[Set[B]]())),
				Fwd(set_basic.Extension.Inst[Set[B]]()),
				Fwd(group_homomorphism.InKernel.Inst(TypeBinder.BindA[Set[B]](), TypeBinder.BindB[Set[C]]()))))
			a.FixAs[Set[B]]("s")
			a.Iff()
			a.Forward(
				"δ sends the class of a cocycle z to the class of a pull-back w "+
					"of Q.d(n)(u), u a lift of z, and i* sends that to the zero class",
				func(b *Argument, sIn Fact) {
					_, sIs := b.Obtain(
						"s is δ(t) for a class t of the quotient complex at n",
						"∃t:set(D). s = coconnecting_hom(Q', Q, i, p, n, t) ∧ t ∈ cohomology(Q'', n)",
						By(sIn, set_basic.InImage.Inst(TypeBinder.BindA[Set[D]](), TypeBinder.BindB[Set[B]]())))
					sDelta := b.Conjuncts(
						sIs,
						"s is δ(t)",
						"t is a class of the quotient complex at n")
					z, tIs := b.ObtainAs[D](
						"t is the class of a cocycle z",
						"∃z:D. t = left_coset(Q''.add, z, coboundaries(Q'', n)) ∧ z ∈ cocycles(Q'', n)",
						By(sDelta[1], cochain_complex.InCohomology.Read(quotient)))
					tClass := b.Conjuncts(
						tIs,
						"t is the class of z",
						"z is a cocycle of the quotient complex")
					u, w, realized := b.Obtain2As[C, B](
						"z lifts to u, whose coboundary pulls back to a cocycle w",
						"∃u:C. ∃w:B. "+
							"    u ∈ Q.terms(n) ∧ "+
							"    p(n)(u) = z ∧ "+
							"    w ∈ Q'.terms(n + 1) ∧ "+
							"    i(n + 1)(w) = Q.d(n)(u) ∧ "+
							"    w ∈ cocycles(Q', n + 1)",
						By(Read(CocycleLiftPullback, S).At(n, z), tClass[1]))
					r := b.Conjuncts(
						realized,
						"u lies in Q.terms(n)",
						"u lifts z",
						"w lies in Q'.terms(n + 1)",
						"w pulls back Q.d(n)(u)",
						"w is a cocycle of Q'")
					classIs := b.Have(
						"δ sends the class of z to the class of w",
						"coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, z, coboundaries(Q'', n))) = "+
							"left_coset(Q'.add, w, coboundaries(Q', n + 1))",
						By(CoconnectingHomCoset.Read(S).At(n, z, u, w), tClass[1], r[0], r[1], r[2], r[3]))
					wClass := b.Have(
						"so the class of w is a class of Q' at n + 1",
						"left_coset(Q'.add, w, coboundaries(Q', n + 1)) ∈ cohomology(Q', n + 1)",
						Simp(Fwd(cochain_complex.InCohomology.Read(sub))),
						Derive(func(c *Argument) {
							c.Take(w)
							c.Show(
								"the class of w is the class of the cocycle w",
								By(r[4]))
						}))
					wZero := b.Have(
						"and i* sends it to the zero class",
						"cohomology_map(Q, i, n + 1, left_coset(Q'.add, w, coboundaries(Q', n + 1))) = "+
							"coboundaries(Q, n + 1)",
						CalcEq(
							Leg(
								b.TermAs[Set[C]]("left_coset(Q.add, i(n + 1)(w), coboundaries(Q, n + 1))"),
								"i* sends the class of w to the class of i(n + 1)(w)",
								By(
									Read(cochain_complex.CohomologyMapCoset, sub, middle).At(i, b.TermAs[Nat]("n + 1"), w),
									iCochainMap,
									r[4])),
							Leg(
								b.TermAs[Set[C]]("left_coset(Q.add, Q.zero, image(Q.d(n), Q.terms(n)))"),
								"i(n + 1)(w) = Q.d(n)(u) is a coboundary, so its class is the class of Q.zero",
								coboundariesQ.Rw(),
								ByChase(Depth(0), middleModules, middleCoboundaryHoms, images, r[0], r[3])),
							FinalLeg(
								"which is the zero class",
								coboundariesQ.Rw(),
								By(zeroClass)),
						))
					b.Show(
						"s is δ(t), t the class of z, so s is the class of w",
						sDelta[0].Rw(),
						tClass[0].Rw(),
						classIs.Rw(),
						By(wClass, wZero))
				})
			a.Backward(
				"a class of a cocycle w that i* sends to the zero class has i(n + "+
					"1)(w) = Q.d(n)(u), and δ sends the class of the cocycle p(n)(u) to it",
				func(b *Argument, sIn Fact) {
					kernel := b.Conjuncts(
						sIn,
						"s is a class of Q' at n + 1",
						"i* sends s to the zero class")
					w, sIs := b.ObtainAs[B](
						"s is the class of a cocycle w",
						"∃w:B. s = left_coset(Q'.add, w, coboundaries(Q', n + 1)) ∧ w ∈ cocycles(Q', n + 1)",
						By(kernel[0], cochain_complex.InCohomology.Read(sub)))
					sClass := b.Conjuncts(
						sIs,
						"s is the class of w",
						"w is a cocycle of Q'")
					wIn := b.Have(
						"w lies in Q'.terms(n + 1)",
						"w ∈ Q'.terms(n + 1)",
						BySets(b.Unfolded(sClass[1], cochain_complex.CocyclesDef)))
					wZero := b.Have(
						"so the class of i(n + 1)(w) is the zero class, the class of Q.zero",
						"left_coset(Q.add, i(n + 1)(w), image(Q.d(n), Q.terms(n))) = "+
							"left_coset(Q.add, Q.zero, image(Q.d(n), Q.terms(n)))",
						CalcEq(
							Leg(
								b.TermAs[Set[C]]("cohomology_map(Q, i, n + 1, s)"),
								"the class of i(n + 1)(w) is i*(s), s being the class of w",
								coboundariesQ.RwRev(),
								sClass[0].Rw(),
								By(
									Read(cochain_complex.CohomologyMapCoset, sub, middle).At(i, b.TermAs[Nat]("n + 1"), w),
									iCochainMap,
									sClass[1])),
							Leg(
								b.TermAs[Set[C]]("image(Q.d(n), Q.terms(n))"),
								"which is the zero class",
								coboundariesQ.RwRev(),
								By(kernel[1])),
							FinalLeg(
								"the class of Q.zero",
								By(zeroClass)),
						))
					u, uIs := b.ObtainAs[C](
						"so i(n + 1)(w) is a coboundary Q.d(n)(u)",
						"∃u:C. u ∈ Q.terms(n) ∧ i(n + 1)(w) = Q.d(n)(u)",
						ByChase(Depth(0), subModules, middleModules, middleCoboundaryHoms, iHoms, images, wIn, wZero))
					lift := b.Conjuncts(
						uIs,
						"u lies in Q.terms(n)",
						"i(n + 1)(w) = Q.d(n)(u)")
					z, zIs := b.LetAs[D]("z", "p(n)(u)")
					zOpen := b.Have(
						"z lies in Q''.terms(n), and Q''.d(n)(z) = p(n + "+
							"1)(Q.d(n)(u)) = p(n + 1)(i(n + 1)(w)) is zero by exactness",
						"z ∈ Q''.terms(n) ∧ Q''.d(n)(z) = Q''.zero",
						ByChase(
							Depth(0),
							subModules,
							middleModules,
							quotientModules,
							quotientCoboundaryHoms,
							iHoms,
							pHoms,
							pSquare,
							exact,
							wIn,
							uIs,
							zIs))
					zCocycle := b.Have(
						"so z is a cocycle of the quotient complex",
						"z ∈ cocycles(Q'', n)",
						Simp(Fwd(cochain_complex.CocyclesDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[D]()))),
						BySets(zOpen))
					classIs := b.Have(
						"δ sends the class of z to the class of w",
						"coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, z, coboundaries(Q'', n))) = "+
							"left_coset(Q'.add, w, coboundaries(Q', n + 1))",
						By(CoconnectingHomCoset.Read(S).At(n, z, u, w), zCocycle, lift[0], zIs, wIn, lift[1]))
					zClass := b.Have(
						"the class of z is a class of the quotient complex at n",
						"left_coset(Q''.add, z, coboundaries(Q'', n)) ∈ cohomology(Q'', n)",
						Simp(Fwd(cochain_complex.InCohomology.Read(quotient))),
						Derive(func(c *Argument) {
							c.Take(z)
							c.Show(
								"the class of z is the class of the cocycle z",
								By(zCocycle))
						}))
					b.Do(Simp(Fwd(set_basic.InImage.Inst(TypeBinder.BindA[Set[D]](), TypeBinder.BindB[Set[B]]()))))
					b.Take(b.Term("left_coset(Q''.add, z, coboundaries(Q'', n))"))
					b.Show(
						"s, the class of w, is δ of the class of z",
						classIs.Rw(),
						By(sClass[0], zClass))
				})
		}),
})}

// CoconnectingNaturality — a map of short exact sequences of cochain
// complexes commutes with their connecting maps.
var CoconnectingNaturality = coconnectingNaturalityThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingNaturality",
	Key:  "prop_8d5723081bedf0bf",
	Reading: "The two squares are asked on the terms only, which is all the connecting " +
		"map reads: a lift, its coboundary and a pull-back, each in a term of its complex. " +
		"The cohomology sequence of a tower is natural in its coefficient module through this.",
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
			"∀i':(num → E → F). " +
			"∀p':(num → F → G). " +
			"∀α:(num → B → E). " +
			"∀β:(num → C → F). " +
			"∀γ:(num → D → G). " +
			"∀n:num. " +
			"∀s:set(D).",
		Hypotheses: []string{
			"short_exact_cochain_complexes(R, Q', Q, Q'', i, p)",
			"short_exact_cochain_complexes(R, W', W, W'', i', p')",
			"cochain_map(R, Q', W', α)",
			"cochain_map(R, Q, W, β)",
			"cochain_map(R, Q'', W'', γ)",
			"∀n:num. ∀x:B. x ∈ Q'.terms(n) ⇒ β(n)(i(n)(x)) = i'(n)(α(n)(x))",
			"∀n:num. ∀y:C. y ∈ Q.terms(n) ⇒ γ(n)(p(n)(y)) = p'(n)(β(n)(y))",
			"s ∈ cohomology(Q'', n)",
		},
		Conclusion: "cohomology_map(W', α, n + 1, coconnecting_hom(Q', Q, i, p, n, s)) = " +
			"coconnecting_hom(W', W, i', p', n, cohomology_map(W'', γ, n, s))",
	},
		func(
			a *Argument,
			_ *Expr[RingOps[A]],
			_ *Expr[ComplexOps[A, B]],
			_ *Expr[ComplexOps[A, C]],
			_ *Expr[ComplexOps[A, D]],
			_ *Arrow2[Nat, B, C],
			_ *Arrow2[Nat, C, D],
			_ *Expr[ComplexOps[A, E]],
			_ *Expr[ComplexOps[A, F]],
			_ *Expr[ComplexOps[A, G]],
			_ *Arrow2[Nat, E, F],
			_ *Arrow2[Nat, F, G],
			α *Arrow2[Nat, B, E],
			_ *Arrow2[Nat, C, F],
			γ *Arrow2[Nat, D, G],
			n *Expr[Nat],
			_ *Expr[Set[D]],
			source, target Fact,
			αMap, βMap, γMap Fact,
			inclusionSquare, projectionSquare Fact,
			sClass Fact,
		) {
			quotient, targetQuotient :=
				Read(ShortExactCochainQuotientComplex, source), Read(ShortExactCochainQuotientComplex, target)
			sub, targetSub :=
				Read(ShortExactCochainSubComplex, source), Read(ShortExactCochainSubComplex, target)
			next := a.TermAs[Nat]("n + 1")
			z, represents := a.ObtainAs[D](
				"choose a cocycle z representing s",
				"∃z:D. s = left_coset(Q''.add, z, coboundaries(Q'', n)) ∧ z ∈ cocycles(Q'', n)",
				By(sClass, cochain_complex.InCohomology.Read(quotient)))
			class := a.Conjuncts(
				represents,
				"s is the class of z",
				"z is a cocycle")
			isClass, cocycle := class[0], class[1]
			u, w, lifted := a.Obtain2As[C, B](
				"lift z to u and pull its coboundary back to a cocycle w",
				"∃u:C. ∃w:B. "+
					"    u ∈ Q.terms(n) ∧ "+
					"    p(n)(u) = z ∧ "+
					"    w ∈ Q'.terms(n + 1) ∧ "+
					"    i(n + 1)(w) = Q.d(n)(u) ∧ "+
					"    w ∈ cocycles(Q', n + 1)",
				By(Read(CocycleLiftPullback, source).At(n, z), cocycle))
			lift := a.Conjuncts(
				lifted,
				"u lies in degree n of Q",
				"u lifts z",
				"w lies in degree n + 1 of Q'",
				"w pulls back the coboundary of u",
				"w is a cocycle")
			uIn, uLifts, wIn, wPullsBack, wCocycle := lift[0], lift[1], lift[2], lift[3], lift[4]
			mappedLift := a.Have(
				"the projection square makes β(n)(u) a lift of γ(n)(z)",
				"p'(n)(β(n)(u)) = γ(n)(z)",
				By(Normalized, projectionSquare.At(n, u), uIn, uLifts))
			mappedPullback := a.Have(
				"the inclusion square and β's differential square identify the coboundary of this lift",
				"i'(n + 1)(α(n + 1)(w)) = W.d(n)(β(n)(u))",
				By(
					inclusionSquare.At(next, w),
					uIn,
					wIn,
					wPullsBack,
					cochain_complex.CochainMapSquare.Read(βMap).At(n, u)))
			middleTerm := a.Have(
				"β sends u into degree n of W",
				"β(n)(u) ∈ W.terms(n)",
				ByChase(Depth(0), uIn, cochain_complex.CochainMapHom.Read(βMap).At(n)))
			subTerm := a.Have(
				"α sends w into degree n + 1 of W'",
				"α(n + 1)(w) ∈ W'.terms(n + 1)",
				ByChase(Depth(0), wIn, cochain_complex.CochainMapHom.Read(αMap).At(next)))
			sourceBoundary := a.Have(
				"the source connecting map sends the class of z to the class of w",
				"coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, z, coboundaries(Q'', n))) = "+
					"left_coset(Q'.add, w, coboundaries(Q', n + 1))",
				By(Read(CoconnectingHomCoset, source).At(n, z, u, w), uIn, uLifts, wIn, wPullsBack))
			subMap := a.Have(
				"α sends the class of w to the class of α(n + 1)(w)",
				"cohomology_map(W', α, n + 1, left_coset(Q'.add, w, coboundaries(Q', n + 1))) = "+
					"left_coset(W'.add, α(n + 1)(w), coboundaries(W', n + 1))",
				By(Read(cochain_complex.CohomologyMapCoset, sub, targetSub).At(α, next, w), αMap, wCocycle))
			quotientMap := a.Have(
				"γ sends the class of z to the class of γ(n)(z)",
				"cohomology_map(W'', γ, n, left_coset(Q''.add, z, coboundaries(Q'', n))) = "+
					"left_coset(W''.add, γ(n)(z), coboundaries(W'', n))",
				By(Read(cochain_complex.CohomologyMapCoset, quotient, targetQuotient).At(γ, n, z), γMap, cocycle))
			targetBoundary := a.Have(
				"the transported lift computes the target connecting map",
				"coconnecting_hom(W', W, i', p', n, left_coset(W''.add, γ(n)(z), coboundaries(W'', n))) = "+
					"left_coset(W'.add, α(n + 1)(w), coboundaries(W', n + 1))",
				By(
					Read(CoconnectingHomCoset, target).At(
						n, a.TermAs[G]("γ(n)(z)"), a.TermAs[F]("β(n)(u)"), a.TermAs[E]("α(n + 1)(w)")),
					middleTerm,
					mappedLift,
					subTerm,
					mappedPullback))
			a.Show(
				"both composites send s to the class of α(n + 1)(w)",
				Simp(Fwd(isClass), Fwd(sourceBoundary), Fwd(subMap), Fwd(quotientMap), Fwd(targetBoundary)),
				Basic())
		}),
})}

// CohomologyOneCokernel — for a short exact sequence 0 → Q' → Q → Q” → 0 of
// cochain complexes with H¹(Q) = 0, H¹(Q') is the cokernel of p on the
// degree-zero cocycles: the connecting map, taken on the classes of the
// degree-zero cocycles of Q”, is onto H¹(Q'), and kills exactly
// p(Z⁰(Q)).
var CohomologyOneCokernel = cohomologyOneCokernelThm{family.Add(registry.ProofEntry{
	Name: "CohomologyOneCokernel",
	Key:  "prop_f0ef4de4ad0db4bd",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q':complex_ops(A, B). " +
			"∀Q:complex_ops(A, C). " +
			"∀Q'':complex_ops(A, D). " +
			"∀i:(num → B → C). " +
			"∀p:(num → C → D).",
		Hypotheses: []string{
			"short_exact_cochain_complexes(R, Q', Q, Q'', i, p)",
			"cocycles(Q, 1) = coboundaries(Q, 1)",
		},
		Conclusion: "module_isomorphic(R, " +
			"    quotient_module(«zeroCocycles», image(p(0), cocycles(Q, 0))), " +
			"    cohomology_module(Q', 1))",
		Abbrev: Abbrev{
			{Name: "zeroCocycles", Text: "restrict_module(complex_module(Q'', 0), cocycles(Q'', 0))"},
			{Name: "classes", Text: "coset_map(Q''.add, coboundaries(Q'', 0))"},
			{Name: "connecting", Text: "coconnecting_hom(Q', Q, i, p, 0)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		QPrime *Expr[ComplexOps[A, B]],
		Q *Expr[ComplexOps[A, C]],
		QDoublePrime *Expr[ComplexOps[A, D]],
		i *Arrow2[Nat, B, C],
		p *Arrow2[Nat, C, D],
		seq, acyclic Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		sub := ShortExactCochainSubComplex.Read(seq)
		middle := ShortExactCochainMiddleComplex.Read(seq)
		quotient := ShortExactCochainQuotientComplex.Read(seq)
		inclusion := ShortExactCochainInclusionMap.Read(seq)
		projection := ShortExactCochainProjectionMap.Read(seq)
		classes := a.Conjuncts(
			a.Unfolded(
				GroupPremises(quotient, At(cochain_complex.CohomologyZeroCocycles, R, QDoublePrime)),
				module_homomorphism.ModuleIsomorphismDef),
			"taking classes in Q'' is linear",
			"one-to-one on the cocycles",
			"onto H⁰(Q'')")
		connectingHom := a.Have(
			"the connecting map is linear from H⁰(Q'') to H¹(Q')",
			"module_homomorphism(R, cohomology_module(Q'', 0), cohomology_module(Q', 1), «connecting»)",
			Simp(Fwd(cochain_complex.CohomologyModuleDef)),
			By(At(CoconnectingHom.Read(seq), zero)))
		vanishing := a.Have(
			"H¹(Q) is the zero class alone",
			"cohomology(Q, 1) = {coboundaries(Q, 1)}",
			By(acyclic, At(cochain_complex.CohomologyTrivialIffExact.Read(middle), one)))
		subExact := a.Have(
			"H⁰(Q'') → H¹(Q') → H¹(Q) is exact",
			"exact_at(coboundaries(Q, 1), "+
				"    cohomology(Q'', 0), "+
				"    cohomology(Q', 1), "+
				"    «connecting», "+
				"    cohomology_map(Q, i, 1))",
			By(At(CoLongExactSub.Read(seq), zero)))
		everyClass := a.Have(
			"every class of H¹(Q') is the connecting image of "+
				"a class of H⁰(Q''), as it maps to zero in H¹(Q) = 0",
			"∀y:set(B). y ∈ cohomology(Q', 1) ⇒ ∃x:set(D). x ∈ cohomology(Q'', 0) ∧ «connecting»(x) = y",
			Derive(func(b *Argument) {
				y := b.FixAs[Set[B]]("y")
				yIn := b.Assume()
				image := b.TermAs[Set[C]]("cohomology_map(Q, i, 1, y)")
				mapped := b.Have(
					"its image in H¹(Q) is the zero class",
					"cohomology_map(Q, i, 1, y) = coboundaries(Q, 1)",
					By(
						yIn,
						vanishing,
						sub,
						middle,
						inclusion,
						At(cochain_complex.CohomologyMapClass, R, QPrime, Q, i, one, y),
						set_basic.InSing.At(image, b.TermAs[Set[C]]("coboundaries(Q, 1)")),
						Normalized))
				b.Show(
					"so it is the connecting image of a class",
					By(yIn, mapped, subExact, module_homomorphism.ExactAtElementwise))
			}))
		cohomologyCarrier := cochain_complex.CohomologyClassCarrier.At(QDoublePrime, zero)
		cohomologyCarrierOne := cochain_complex.CohomologyClassCarrier.At(QPrime, one)
		linear := a.Have(
			"so the connecting map on classes of cocycles is linear",
			"module_homomorphism(R, «zeroCocycles», cohomology_module(Q', 1), «connecting» ∘ «classes»)",
			By(classes[0], connectingHom, module_homomorphism.HomCompose))
		ontoClasses := a.Have(
			"so the connecting map is onto H¹(Q')",
			"image(«connecting», cohomology(Q'', 0)) = cohomology(Q', 1)",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(set_basic.Extension)))
				b.FixAs[Set[B]]("y")
				b.Do(Simp(Fwd(set_basic.InImage)))
				b.Iff()
				b.Forward(
					"the connecting image of a class of H⁰(Q'') is a class of H¹(Q')",
					func(c *Argument, hit Fact) {
						_, from := c.UnpackAs[Set[D]](hit, "x")
						c.Show(
							"the connecting map takes H⁰(Q'') into H¹(Q')",
							By(from, module_homomorphism.HomIn.Read(connectingHom), cohomologyCarrier, cohomologyCarrierOne))
					})
				b.Backward(
					"every class of H¹(Q') is one",
					func(c *Argument, yIn Fact) {
						c.Show(
							"by the exactness above",
							By(yIn, everyClass))
					})
			}))
		onto := a.Have(
			"and so is the connecting map on classes of cocycles, "+
				"every class of H⁰(Q'') being one of a cocycle",
			"image(«connecting» ∘ «classes», «zeroCocycles».carrier) = cohomology_module(Q', 1).carrier",
			By(ontoClasses, classes[2], set_image.ImageCompose, cohomologyCarrier, cohomologyCarrierOne))
		exact := a.Have(
			"the image of H⁰(p) is the kernel of the connecting map",
			"exact_at(coboundaries(Q', 1), "+
				"    cohomology(Q, 0), "+
				"    cohomology(Q'', 0), "+
				"    cohomology_map(Q'', p, 0), "+
				"    «connecting»)",
			By(At(CoLongExactQuotient.Read(seq), zero)))
		killed := a.Have(
			"it kills p(c) for a degree-zero cocycle c of Q, "+
				"the class of p(c) being the image of the class of c",
			Statement{
				Binders:    "∀c:C.",
				Hypotheses: []string{"c ∈ cocycles(Q, 0)"},
				Conclusion: "p(0, c) ∈ «zeroCocycles».carrier ∧ " +
					"(«connecting» ∘ «classes»)(p(0, c)) = cohomology_module(Q', 1).zero",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[C]("c")
				cIn := b.Assume()
				class := b.TermAs[Set[C]]("left_coset(Q.add, c, coboundaries(Q, 0))")
				member := b.Have(
					"p(c) is a degree-zero cocycle of Q''",
					"p(0, c) ∈ «zeroCocycles».carrier",
					By(
						cIn,
						quotient,
						projection,
						At(cochain_complex.CochainMapCocycles.Read(middle), QDoublePrime, p, zero),
						At(module_record.RestrictModuleFields, b.TermAs[ModuleOps[A, D]]("complex_module(Q'', 0)"),
							b.TermAs[Set[D]]("cocycles(Q'', 0)"))))
				classIn := b.Have(
					"the class of c is a class of H⁰(Q)",
					"left_coset(Q.add, c, coboundaries(Q, 0)) ∈ cohomology(Q, 0)",
					By(cIn, At(cochain_complex.InCohomology.Read(middle), zero, class)))
				zeroed := b.Have(
					"its class is H⁰(p) of the class of c, which the connecting map kills",
					"(«connecting» ∘ «classes»)(p(0, c)) = cohomology_module(Q', 1).zero",
					Simp(Fwd(functions.ComposeApply), Fwd(group.CosetMapDef)),
					By(
						cIn,
						classIn,
						quotient,
						projection,
						At(cochain_complex.CohomologyMapCoset.Read(middle), QDoublePrime, p, zero, c),
						module_homomorphism.ExactComposeZero.At(
							b.TermAs[Set[B]]("coboundaries(Q', 1)"),
							b.TermAs[Set[Set[C]]]("cohomology(Q, 0)"),
							b.TermAs[Set[Set[D]]]("cohomology(Q'', 0)"),
							b.TermAs[Fun[Set[C], Set[D]]]("cohomology_map(Q'', p, 0)"),
							b.TermAs[Fun[Set[D], Set[B]]]("«connecting»"),
							class),
						exact,
						cohomologyCarrierOne))
				b.Show(
					"so ψ kills p(c)",
					By(member, zeroed))
			}))
		reached := a.Have(
			"and everything it kills is p(c) for a degree-zero cocycle c of Q",
			Statement{
				Binders: "∀z:D.",
				Hypotheses: []string{
					"z ∈ «zeroCocycles».carrier",
					"(«connecting» ∘ «classes»)(z) = cohomology_module(Q', 1).zero",
				},
				Conclusion: "∃c:C. c ∈ cocycles(Q, 0) ∧ p(0, c) = z",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("z")
				given := b.Conjuncts(
					b.Assume(),
					"z is a degree-zero cocycle of Q''",
					"the connecting map kills its class")
				zCocycle := b.Have(
					"z is a degree-zero cocycle of Q''",
					"z ∈ cocycles(Q'', 0)",
					By(
						given[0],
						At(module_record.RestrictModuleFields, b.TermAs[ModuleOps[A, D]]("complex_module(Q'', 0)"),
							b.TermAs[Set[D]]("cocycles(Q'', 0)"))))
				zClass := b.TermAs[Set[D]]("left_coset(Q''.add, z, coboundaries(Q'', 0))")
				classIn := b.Have(
					"its class is a class of H⁰(Q'')",
					"left_coset(Q''.add, z, coboundaries(Q'', 0)) ∈ cohomology(Q'', 0)",
					By(zCocycle, At(cochain_complex.InCohomology.Read(quotient), zero, zClass)))
				classKilled := b.Have(
					"which the connecting map kills",
					"«connecting»(left_coset(Q''.add, z, coboundaries(Q'', 0))) = coboundaries(Q', 1)",
					By(Normalized, given[1], functions.ComposeApply, group.CosetMapDef, cohomologyCarrierOne))
				x, lifted := b.Obtain(
					"so the class of z is H⁰(p) of a class x of Q",
					"∃x:set(C). "+
						"    x ∈ cohomology(Q, 0) ∧ "+
						"    cohomology_map(Q'', p, 0, x) = left_coset(Q''.add, z, coboundaries(Q'', 0))",
					By(classIn, classKilled, exact, module_homomorphism.ExactAtElementwise))
				parts := b.Conjuncts(
					lifted,
					"x is a class of Q",
					"H⁰(p) takes it to the class of z")
				c, represented := b.ObtainAs[C](
					"x is the class of a degree-zero cocycle c of Q",
					"∃c:C. x = left_coset(Q.add, c, coboundaries(Q, 0)) ∧ c ∈ cocycles(Q, 0)",
					By(parts[0], At(cochain_complex.InCohomology.Read(middle), zero, x)))
				b.Take(c)
				b.Show(
					"the classes of p(c) and z agree, and taking classes is one-to-one on the cocycles",
					By(
						represented,
						parts[1],
						given[0],
						zCocycle,
						quotient,
						projection,
						At(cochain_complex.CohomologyMapCoset.Read(middle), QDoublePrime, p, zero, c),
						At(cochain_complex.CochainMapCocycles.Read(middle), QDoublePrime, p, zero),
						classes[1],
						functions.InjectiveOnDef,
						group.CosetMapDef,
						module_record.RestrictModuleFields))
			}))
		a.Show(
			"so H¹(Q') is the cokernel of p on the degree-zero cocycles",
			By(
				linear,
				onto,
				killed,
				reached,
				module_homomorphism.ExactAtElementwise,
				At(module_homomorphism.CokernelIsomorphic, R,
					a.TermAs[ModuleOps[A, D]]("«zeroCocycles»"),
					a.TermAs[ModuleOps[A, Set[B]]]("cohomology_module(Q', 1)"),
					a.TermAs[Set[C]]("cocycles(Q, 0)"),
					a.TermAs[Fun[C, D]]("p(0)"),
					a.TermAs[Fun[D, Set[B]]]("«connecting» ∘ «classes»"))))
	}),
})}

// CoconnectingCokernel — for a short exact sequence 0 → Q' → Q → Q″ → 0 of
// cochain complexes whose middle complex has no cohomology in degree n + 1,
// Hⁿ⁺¹(Q') is the cokernel of the projection Hⁿ(Q) → Hⁿ(Q″): the
// connecting map is onto Hⁿ⁺¹(Q'), and its kernel is the image of the
// projection.
var CoconnectingCokernel = coconnectingCokernelThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingCokernel",
	Key:  "prop_b8b81222f53fe4b3",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cocycles(Q, n + 1) = coboundaries(Q, n + 1)",
		},
		Conclusion: "module_isomorphic(R, " +
			"    quotient_module(cohomology_module(Q'', n), " +
			"        image(cohomology_map(Q'', p, n), cohomology(Q, n))), " +
			"    cohomology_module(Q', n + 1))",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], acyclic Fact) {
			connecting := a.Have(
				"the connecting map is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q'', n), "+
					"    cohomology_module(Q', n + 1), "+
					"    coconnecting_hom(Q', Q, i, p, n))",
				Simp(Fwd(cochain_complex.CohomologyModuleDef)),
				By(CoconnectingHom.Read(S)))
			a.Show(
				"the connecting map is onto, and its kernel is the image of the projection",
				By(
					acyclic,
					connecting,
					Read(CoconnectingOnto, S).At(n),
					Read(CoLongExactQuotient, S).At(n),
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, D]]("Q''"), n),
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, B]]("Q'"), a.TermAs[Nat]("n + 1")),
					At(module_homomorphism.CokernelIsomorphic,
						a.TermAs[RingOps[A]]("R"),
						a.TermAs[ModuleOps[A, Set[D]]]("cohomology_module(Q'', n)"),
						a.TermAs[ModuleOps[A, Set[B]]]("cohomology_module(Q', n + 1)"),
						a.TermAs[Set[Set[C]]]("cohomology(Q, n)"),
						a.TermAs[Fun[Set[C], Set[D]]]("cohomology_map(Q'', p, n)"),
						a.TermAs[Fun[Set[D], Set[B]]]("coconnecting_hom(Q', Q, i, p, n)"))))
		}),
})}
