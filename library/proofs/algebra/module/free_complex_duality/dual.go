// dual.go — the dual of a based chain complex with coefficients in a
// module N: in degree n the N-valued functions on the generators S(n),
// zero off S(n), and as coboundary the transpose of the boundary read in
// coordinates. The transpose is hom_precompose: a function u on the
// target generators goes to s ↦ Σ_t Φ(δ_s)(t) • u(t) on the source
// generators. Chain maps and chain homotopies transpose the same way,
// reversing the arrows. The dual is a cochain complex, functorial and
// homotopy invariant; it turns a quasi-isomorphism into a cochain
// homotopy equivalence and a degreewise split short exact sequence into
// a short exact sequence of cochain complexes. Together these give the
// long exact sequence of a split zigzag.

package free_complex_duality

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The dual complex, the dual map and the dual homotopy
// ---------------------------------------------------------------------------

// FreeDualComplexDef — `free_dual_complex(R, N, P, S, e, r)`: the dual of
// the based complex (P, S, e, r) with coefficients in N. Degree n holds
// fun_module(N.zero, N.carrier, S(n)) under the pointwise operations, and
// the coboundary out of degree n is the transpose of the boundary
// P.d(n + 1) read in coordinates, r(n) ∘ P.d(n + 1) ∘ e(n + 1).
var FreeDualComplexDef = freeDualComplexDefThm{family.Define(registry.DefEntry{
	Name:  "FreeDualComplexDef",
	Key:   "prop_ee2ed83b7728593a",
	Const: "free_dual_complex",
	Type: "ring_ops(A) → " +
		"module_ops(A, C) → " +
		"complex_ops(A, B) → " +
		"(num → set(I)) → " +
		"(num → (I → A) → B) → " +
		"(num → B → I → A) → " +
		"complex_ops(A, I → C)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀P:complex_ops(A, B). " +
			"∀S:(num → set(I)). " +
			"∀e:(num → (I → A) → B). " +
			"∀r:(num → B → I → A). " +
			"    free_dual_complex(R, N, P, S, e, r) = " +
			"    pack_complex(fun_add⟨D:I⟩(N.add), " +
			"        fun_zero⟨D:I⟩(N.zero), " +
			"        fun_neg⟨D:I⟩(N.neg), " +
			"        fun_smul⟨D:I⟩(N.smul), " +
			"        λn:num. fun_module(N.zero, N.carrier, S(n)), " +
			"        λn:num. hom_precompose(R, N, S(n + 1), «boundary in coordinates»(P, e, r, n)))",
	},
	Reading: "It is Hom(P, N) read on the chosen bases: a homomorphism " +
		"out of the free module on S(n) is its values on the generators, and " +
		"precomposing with the boundary is transposing its matrix.",
})}

// FreeDualMapDef — `free_dual_map(R, N, S, e, r', f, n)`: the transpose in
// degree n of a chain map f read in coordinates, r'(n) ∘ f(n) ∘ e(n), from
// the N-valued functions on the target's generators to those on the
// source's generators S(n).
var FreeDualMapDef = freeDualMapDefThm{family.Define(registry.DefEntry{
	Name:  "FreeDualMapDef",
	Key:   "prop_29357c3ef31f1838",
	Const: "free_dual_map",
	Type: "ring_ops(A) → " +
		"module_ops(A, C) → " +
		"(num → set(I)) → " +
		"(num → (I → A) → B) → " +
		"(num → D → E → A) → " +
		"(num → B → D) → " +
		"num → " +
		"(E → C) → " +
		"I → " +
		"C",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀S:(num → set(I)). " +
			"∀e:(num → (I → A) → B). " +
			"∀r':(num → D → E → A). " +
			"∀f:(num → B → D). " +
			"∀n:num. " +
			"    free_dual_map(R, N, S, e, r', f, n) = " +
			"    hom_precompose(R, N, S(n), «in coordinates»(e(n), f(n), r'(n)))",
	},
	Reading: "S and e are the source's generators and expansion, r' the target's coordinates; " +
		"the map runs the other way, from the target's dual to the source's. f need not be a chain map " +
		"for the definition: the splittings of a short exact sequence transpose by the same formula.",
})}

// freeDualHomotopyDef — `free_dual_homotopy(R, N, S, e, r', h, n)`: the
// transpose of a chain homotopy h, h(n) from degree n of the source into
// degree n + 1 of the target, indexed as cochain_homotopy reads it: degree
// n + 1 holds the transpose of h(n) read in coordinates, and degree 0 the
// zero map.
var freeDualHomotopyDef = freeDualHomotopyDefThm{family.Define(registry.DefEntry{
	Name:  "freeDualHomotopyDef",
	Key:   "prop_e6a69fc95bc621d",
	Const: "free_dual_homotopy",
	Type: "ring_ops(A) → " +
		"module_ops(A, C) → " +
		"(num → set(I)) → " +
		"(num → (I → A) → B) → " +
		"(num → D → E → A) → " +
		"(num → B → D) → " +
		"num → " +
		"(E → C) → " +
		"I → " +
		"C",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀S:(num → set(I)). " +
			"∀e:(num → (I → A) → B). " +
			"∀r':(num → D → E → A). " +
			"∀h:(num → B → D). " +
			"∀n:num. " +
			"    free_dual_homotopy(R, N, S, e, r', h, n) = " +
			"    COND(n = 0, " +
			"        λw:(E → C). λx:I. N.zero, " +
			"        hom_precompose(R, N, S(n - 1), «in coordinates»(e(n - 1), h(n - 1), r'(n))))",
	},
	Reading: "cochain_homotopy reads its homotopy at n + 1 as a map from degree n + 1 down to " +
		"degree n, and never at 0; the transpose of h(n), from the target's degree n + 1 to the " +
		"source's degree n, therefore stands at n + 1. Putting it at n would shift every degree by one.",
})}

// FreeDualComplexModule — each degree of the dual is the module of
// N-valued functions on that degree's generators: the dual packs the
// pointwise operations of N with those functions as its terms.
var FreeDualComplexModule = freeDualComplexModuleThm{family.Add(registry.ProofEntry{
	Name: "FreeDualComplexModule",
	Key:  "prop_3b8e037ce8ff11c5",
	Build: family.Theorem(
		"∀R:ring_ops(A). "+
			"∀N:module_ops(A, C). "+
			"∀P:complex_ops(A, B). "+
			"∀S:(num → set(I)). "+
			"∀e:(num → (I → A) → B). "+
			"∀r:(num → B → I → A). "+
			"∀n:num. "+
			"    complex_module(free_dual_complex(R, N, P, S, e, r), n) = function_module(N, S(n))",
		func(a *Argument) {
			a.Show(
				"both are the module of N's pointwise operations on the N-valued functions on S(n)",
				Simp(
					Fwd(FreeDualComplexDef),
					Fwd(chain_complex.ComplexModuleDef),
					Fwd(function_module.FunctionModuleDef)),
				Basic())
		}),
})}

// FreeDualCochainComplex — the dual of a based complex with coefficients
// in a module is a cochain complex. Each degree is the module of N-valued
// functions on the generators; each coboundary is the transpose of the
// boundary read in coordinates, a linear map of free modules, so it is
// linear; and two coboundaries in a row are the transpose of the composite
// of two boundaries in coordinates, in which e ∘ r cancels in the middle,
// leaving the boundary twice, zero.
var FreeDualCochainComplex = freeDualCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "FreeDualCochainComplex",
	Key:  "prop_5f07ca043f516f0b",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C).",
		Hypotheses: []string{
			"module_on(R, N)",
		},
		Conclusion: "cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			coefficients module.ModuleFact[on.R, on.N],
		) {
			chain := BasedComplexChain.Read(based)
			boundaryInCoordinates := Read(BasedBoundaryInCoordinatesHom, based)
			boundaryCarries := a.Have(
				"the boundary read in coordinates is linear, so it "+
					"carries the free module on S(n + 1) into that on S(n)",
				Statement{
					Binders:    "∀n:num. ∀a:(I → A).",
					Hypotheses: []string{"a ∈ finite_supp(R.zero, R.carrier, S(n + 1))"},
					Conclusion: "r(n)(P.d(n + 1)(e(n + 1)(a))) ∈ finite_supp(R.zero, R.carrier, S(n))",
				},
				By(a.Unfolded(boundaryInCoordinates, module_homomorphism.ModuleHomomorphismDef)))
			coboundaries := a.Have(
				"so each coboundary, its transpose, is linear between the function modules",
				"∀n:num. "+
					"    module_homomorphism(R, "+
					"        function_module(N, S(n)), "+
					"        function_module(N, S(n + 1)), "+
					"        hom_precompose(R, N, S(n + 1), «boundary in coordinates»(P, e, r, n)))",
				By(coefficients, boundaryCarries, free_module.HomPrecomposeHom))
			twice := a.Have(
				"read in coordinates, two boundaries in a row vanish on the free module",
				Statement{
					Binders: "∀n:num. ∀a:(I → A).",
					Hypotheses: []string{
						"a ∈ finite_supp(R.zero, R.carrier, S(n + 1 + 1))",
					},
					Conclusion: "r(n)(P.d(n + 1)(e(n + 1)(r(n + 1)(P.d(n + 1 + 1)(e(n + 1 + 1)(a)))))) = " +
						"fun_zero(R.zero)",
				},
				Derive(func(b *Argument) {
					n, x := b.FixAs[Nat]("n"), b.FixAs[Fun[I, A]]("a")
					xIn := b.Assume()
					next, nextNext := b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("n + 1 + 1")
					expanded := b.TermAs[B]("e(n + 1 + 1)(a)")
					twoSteps := b.Have(
						"n + 1 + 1 is n + 2",
						"n + 1 + 1 = n + 2",
						ByArith())
					inDegree := b.Have(
						"the expansion of a lies in degree n + 1 + 1",
						"e(n + 1 + 1)(a) ∈ P.terms(n + 1 + 1)",
						By(xIn, module_homomorphism.HomIn, At(BasedExpandHom.Read(based), nextNext)))
					b.Show(
						"e(n + 1) undoes r(n + 1) on a boundary, two boundaries in a row vanish, and r(n) keeps zero",
						CalcEq(
							Leg(
								b.TermAs[Fun[I, A]]("r(n)(P.d(n + 1)(P.d(n + 1 + 1)(e(n + 1 + 1)(a))))"),
								"e(n + 1) undoes r(n + 1) on the boundary of e(n + 1 + 1)(a)",
								By(
									xIn,
									b.Unfolded(
										chain_complex.ComplexBoundaryHom.Read(chain).At(next), module_homomorphism.ModuleHomomorphismDef),
									At(
										Read(BasedMapExpandCoordinates, based),
										P,
										S,
										e,
										r,
										nextNext,
										next,
										b.TermAs[Fun[B, B]]("P.d(n + 1 + 1)"),
										x))),
							Leg(
								b.TermAs[Fun[I, A]]("r(n)(P.zero)"),
								"two boundaries in a row vanish",
								By(twoSteps, inDegree, chain_complex.ComplexBoundaryTwice.Read(chain).At(n, expanded))),
							FinalLeg(
								"r(n) is linear, so it keeps zero",
								By(
									At(BasedCoordinatesHom.Read(based), n),
									module_homomorphism.HomZero.At(
										R,
										b.TermAs[ModuleOps[A, B]]("complex_module(P, n)"),
										b.TermAs[ModuleOps[A, Fun[I, A]]]("free_module_record(R, S(n))"),
										b.TermAs[Fun[B, Fun[I, A]]]("r(n)")))),
						))
				}))
			squares := a.Have(
				"so two coboundaries in a row vanish: they compose "+
					"to the transpose of the boundary twice in coordinates",
				Statement{
					Binders: "∀n:num. ∀u:(I → C).",
					Hypotheses: []string{
						"u ∈ fun_module(N.zero, N.carrier, S(n))",
					},
					Conclusion: "hom_precompose(R, " +
						"    N, " +
						"    S(n + 1 + 1), " +
						"    «boundary in coordinates»(P, e, r, n + 1), " +
						"    hom_precompose(R, N, S(n + 1), «boundary in coordinates»(P, e, r, n), u)) = " +
						"fun_zero(N.zero)",
				},
				Derive(func(b *Argument) {
					n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[I, C]]("u")
					uIn := b.Assume()
					next := b.TermAs[Nat]("n + 1")
					top, middle, bottom :=
						b.TermAs[Set[I]]("S(n + 1 + 1)"), b.TermAs[Set[I]]("S(n + 1)"), b.TermAs[Set[I]]("S(n)")
					b.Show(
						"the transposes compose to the transpose of the "+
							"composite, which is the zero map on the free module",
						CalcEq(
							Leg(
								b.TermAs[Fun[I, C]](
									"hom_precompose(R, "+
										"    N, "+
										"    S(n + 1 + 1), "+
										"    λa:(I → A). r(n)(P.d(n + 1)(e(n + 1)(r(n + 1)(P.d(n + 1 + 1)(e(n + 1 + 1)(a)))))), "+
										"    u)"),
								"the composite of two transposes is the transpose of the composite, reversed",
								By(
									uIn,
									boundaryCarries.At(next),
									boundaryInCoordinates.At(n),
									free_module.HomPrecomposeCompose.Read(coefficients).At(
										top,
										middle,
										bottom,
										b.TermAs[Fun2[Fun[I, A], I, A]]("«boundary in coordinates»(P, e, r, n + 1)"),
										b.TermAs[Fun2[Fun[I, A], I, A]]("«boundary in coordinates»(P, e, r, n)"),
										u))),
							Leg(
								b.TermAs[Fun[I, C]]("hom_precompose(R, N, S(n + 1 + 1), λa:(I → A). fun_zero(R.zero), u)"),
								"the composite is zero on the free module, so it has the zero map's transpose",
								By(
									twice.At(n),
									free_module.HomPrecomposeCongruence.Read(module.RingOn.Read(coefficients)).At(
										N,
										top,
										b.TermAs[Fun2[Fun[I, A], I, A]](
											"λa:(I → A). r(n)(P.d(n + 1)(e(n + 1)(r(n + 1)(P.d(n + 1 + 1)(e(n + 1 + 1)(a))))))"),
										b.TermAs[Fun2[Fun[I, A], I, A]]("λa:(I → A). fun_zero(R.zero)")))),
							FinalLeg(
								"and the zero map transposes to zero",
								By(
									b.Unfolded(uIn, function_module.FunModuleDef),
									free_module.HomPrecomposeLinear.Read(coefficients).At(top, bottom, u))),
						))
				}))
			a.Show(
				"the degrees are modules, the coboundaries linear, and two in a row vanish",
				cochain_complex.CochainComplex.Intro(
					By(
						squares,
						At(FreeDualComplexModule, R, N, P, S, e, r),
						coboundaries,
						function_module.FunModuleOn.Read(coefficients))))
		}),
})}

// FreeDualMapIdentity — the identity transposes to the identity on the
// dual's terms: read in coordinates the identity is r(m) ∘ e(m), which is
// the identity on the free module on S(m), so its transpose is the
// transpose of the identity, the identity on the function module.
var FreeDualMapIdentity = freeDualMapIdentityThm{family.Add(registry.ProofEntry{
	Name: "FreeDualMapIdentity",
	Key:  "prop_ff3e4bb1f66f8992",
	Reading: "Claimed at w in the function module only, and the guard " +
		"is load-bearing: hom_precompose is N.zero off the generators, so " +
		"at a w nonzero off S(m) the transpose of the identity is not w.",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). ∀m:num. ∀w:(I → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"w ∈ fun_module(N.zero, N.carrier, S(m))",
		},
		Conclusion: "free_dual_map(R, N, S, e, r, λn:num. λx:B. x, m, w) = w",
	},
		func(
			a *Argument,
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			m *Expr[Nat],
			w *Arrow[I, C],
			coefficients module.ModuleFact[on.R, on.N],
			wIn Fact,
		) {
			coordinates := a.Have(
				"r(m) ∘ e(m) is the identity on the free module on S(m), so it has the identity's transpose",
				"hom_precompose(R, N, S(m), λa:(I → A). r(m)(e(m)(a))) = hom_precompose(R, N, S(m), λa:(I → A). a)",
				By(
					module.RingOn.Read(coefficients),
					free_module.HomPrecomposeCongruence,
					At(BasedCoordinatesExpand.Read(based), m)))
			a.Show(
				"the transpose of the identity read in coordinates is that of r(m) ∘ e(m), the identity at w",
				Simp(Fwd(FreeDualMapDef)),
				By(
					coordinates,
					wIn,
					free_module.HomPrecomposeIdentity.Read(coefficients).At(a.TermAs[Set[I]]("S(m)"), w)))
		}),
})}

// FreeDualCochainMap — a chain map of based complexes transposes to a
// cochain map of the duals, in the opposite direction. In each degree the
// transpose is that of f read in coordinates, a linear map of free modules,
// so it is linear. Each side of the square of transposes is the transpose
// of a composite of two maps in coordinates; with e ∘ r cancelled in the
// middle of each composite, the two are the two ways round f's own square,
// equal on the free module, so their transposes are equal.
var FreeDualCochainMap = freeDualCochainMapThm{family.Add(registry.ProofEntry{
	Name: "FreeDualCochainMap",
	Key:  "prop_b6083a71fefd6c09",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). " +
			"∀Q:complex_ops(A, D). " +
			"∀S':(num → set(E)). " +
			"∀e':(num → (E → A) → D). " +
			"∀r':(num → D → E → A). " +
			"∀f:(num → B → D).",
		Hypotheses: []string{
			"module_on(R, N)",
			"based_chain_complex(R, Q, S', e', r')",
			"chain_map(R, P, Q, f)",
		},
		Conclusion: "cochain_map(R, " +
			"    free_dual_complex(R, N, Q, S', e', r'), " +
			"    free_dual_complex(R, N, P, S, e, r), " +
			"    free_dual_map(R, N, S, e, r', f))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			Q *Expr[ComplexOps[A, D]],
			SPrime *Expr[Fun2[Nat, E, Bool]],
			ePrime *Expr[Fun2[Nat, Fun[E, A], D]],
			rPrime *Expr[Fun3[Nat, D, E, A]],
			f *Arrow2[Nat, B, D],
			coefficients module.ModuleFact[on.R, on.N],
			basedQ, chainMap Fact,
		) {
			boundaryInCoordinatesP, boundaryInCoordinatesQ :=
				Read(BasedBoundaryInCoordinatesHom, based), Read(BasedBoundaryInCoordinatesHom, basedQ)
			inCoordinates := a.Have(
				"f read in coordinates is linear between the free modules in each degree",
				"∀n:num. "+
					"    module_homomorphism(R, "+
					"        free_module_record(R, S(n)), "+
					"        free_module_record(R, S'(n)), "+
					"        «in coordinates»(e(n), f(n), r'(n)))",
				By(based, basedQ, chainMap, BasedMapInCoordinatesHom, chain_complex.ChainMapHom))
			fCarries := a.Have(
				"so it carries the free module on S(n) into that on S'(n)",
				Statement{
					Binders:    "∀n:num. ∀a:(I → A).",
					Hypotheses: []string{"a ∈ finite_supp(R.zero, R.carrier, S(n))"},
					Conclusion: "r'(n)(f(n)(e(n)(a))) ∈ finite_supp(R.zero, R.carrier, S'(n))",
				},
				By(a.Unfolded(inCoordinates, module_homomorphism.ModuleHomomorphismDef)))
			linear := a.Have(
				"so in each degree its transpose is linear, from the N-valued functions on S'(n) to those on S(n)",
				"∀n:num. "+
					"    module_homomorphism(R, "+
					"        function_module(N, S'(n)), "+
					"        function_module(N, S(n)), "+
					"        hom_precompose(R, N, S(n), «in coordinates»(e(n), f(n), r'(n))))",
				By(coefficients, fCarries, free_module.HomPrecomposeHom))
			agree := a.Have(
				"read in coordinates, the two ways round the square agree on the free module",
				Statement{
					Binders: "∀n:num. ∀a:(I → A).",
					Hypotheses: []string{
						"a ∈ finite_supp(R.zero, R.carrier, S(n + 1))",
					},
					Conclusion: "r'(n)(Q.d(n + 1)(e'(n + 1)(r'(n + 1)(f(n + 1)(e(n + 1)(a)))))) = " +
						"r'(n)(f(n)(e(n)(r(n)(P.d(n + 1)(e(n + 1)(a))))))",
				},
				Derive(func(b *Argument) {
					n, x := b.FixAs[Nat]("n"), b.FixAs[Fun[I, A]]("a")
					xIn := b.Assume()
					next := b.TermAs[Nat]("n + 1")
					expanded := b.TermAs[B]("e(n + 1)(a)")
					inDegree := b.Have(
						"the expansion of a lies in degree n + 1 of P",
						"e(n + 1)(a) ∈ P.terms(n + 1)",
						By(xIn, module_homomorphism.HomIn, At(BasedExpandHom.Read(based), next)))
					b.Show(
						"e'(n + 1) ∘ r'(n + 1) cancels on the left and e(n) ∘ "+
							"r(n) on the right, leaving the two sides of f's square",
						CalcEq(
							Leg(
								b.TermAs[Fun[E, A]]("r'(n)(Q.d(n + 1)(f(n + 1)(e(n + 1)(a))))"),
								"e'(n + 1) undoes r'(n + 1) on f(n + 1)(e(n + 1)(a))",
								By(
									xIn,
									basedQ,
									chainMap,
									b.Unfolded(
										chain_complex.ChainMapHom.Read(chainMap).At(next), module_homomorphism.ModuleHomomorphismDef),
									At(
										Read(BasedMapExpandCoordinates, based),
										Q,
										SPrime,
										ePrime,
										rPrime,
										next,
										next,
										b.TermAs[Fun[B, D]]("f(n + 1)"),
										x))),
							FinalLeg(
								"f commutes with the boundaries, and e(n) undoes r(n) on the boundary of e(n + 1)(a)",
								By(
									xIn,
									inDegree,
									chainMap,
									b.Unfolded(
										chain_complex.ComplexBoundaryHom.Read(BasedComplexChain.Read(based)).At(n),
										module_homomorphism.ModuleHomomorphismDef),
									At(
										Read(BasedMapExpandCoordinates, based), P, S, e, r, next, n, b.TermAs[Fun[B, B]]("P.d(n + 1)"), x),
									chain_complex.ChainMapSquare.At(R, P, Q, f, n, expanded))),
						))
				}))
			squares := a.Have(
				"so the transposes commute with the coboundaries",
				Statement{
					Binders: "∀n:num. ∀u:(E → C).",
					Hypotheses: []string{
						"u ∈ fun_module(N.zero, N.carrier, S'(n))",
					},
					Conclusion: "hom_precompose(R, " +
						"    N, " +
						"    S(n + 1), " +
						"    «in coordinates»(e(n + 1), f(n + 1), r'(n + 1)), " +
						"    hom_precompose(R, N, S'(n + 1), «boundary in coordinates»(Q, e', r', n), u)) = " +
						"hom_precompose(R, " +
						"    N, " +
						"    S(n + 1), " +
						"    «boundary in coordinates»(P, e, r, n), " +
						"    hom_precompose(R, N, S(n), «in coordinates»(e(n), f(n), r'(n)), u))",
				},
				Derive(func(b *Argument) {
					n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[E, C]]("u")
					uIn := b.Assume()
					next := b.TermAs[Nat]("n + 1")
					sourceUp, source := b.TermAs[Set[I]]("S(n + 1)"), b.TermAs[Set[I]]("S(n)")
					targetUp, target := b.TermAs[Set[E]]("S'(n + 1)"), b.TermAs[Set[E]]("S'(n)")
					fUp := b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(n + 1), f(n + 1), r'(n + 1))")
					fHere := b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(n), f(n), r'(n))")
					b.Show(
						"each side is the transpose of a composite, and the two composites agree on the free module",
						CalcEq(
							Leg(
								b.TermAs[Fun[I, C]](
									"hom_precompose(R, "+
										"    N, "+
										"    S(n + 1), "+
										"    λa:(I → A). r'(n)(Q.d(n + 1)(e'(n + 1)(r'(n + 1)(f(n + 1)(e(n + 1)(a)))))), "+
										"    u)"),
								"the transpose of f(n + 1) after that of Q's coboundary is the transpose of the composite",
								By(
									uIn,
									fCarries.At(next),
									boundaryInCoordinatesQ.At(n),
									free_module.HomPrecomposeCompose.Read(coefficients).At(
										sourceUp,
										targetUp,
										target,
										fUp,
										b.TermAs[Fun2[Fun[E, A], E, A]]("«boundary in coordinates»(Q, e', r', n)"),
										u))),
							Leg(
								b.TermAs[Fun[I, C]](
									"hom_precompose(R, N, S(n + 1), λa:(I → A). r'(n)(f(n)(e(n)(r(n)(P.d(n + 1)(e(n + 1)(a)))))), u)"),
								"the two composites agree on the free module, so they have one transpose",
								By(
									agree.At(n),
									free_module.HomPrecomposeCongruence.Read(module.RingOn.Read(coefficients)).At(
										N,
										sourceUp,
										b.TermAs[Fun2[Fun[I, A], E, A]](
											"λa:(I → A). r'(n)(Q.d(n + 1)(e'(n + 1)(r'(n + 1)(f(n + 1)(e(n + 1)(a))))))"),
										b.TermAs[Fun2[Fun[I, A], E, A]](
											"λa:(I → A). r'(n)(f(n)(e(n)(r(n)(P.d(n + 1)(e(n + 1)(a))))))")))),
							FinalLeg(
								"which is the transpose of P's coboundary after that of f(n)",
								By(
									uIn,
									b.Unfolded(boundaryInCoordinatesP, module_homomorphism.ModuleHomomorphismDef),
									inCoordinates.At(n),
									free_module.HomPrecomposeCompose.Read(coefficients).At(
										sourceUp,
										source,
										target,
										b.TermAs[Fun2[Fun[I, A], I, A]]("«boundary in coordinates»(P, e, r, n)"),
										fHere,
										u))),
						))
				}))
			a.Show(
				"the transposes are linear in each degree and commute with the coboundaries",
				Simp(Fwd(cochain_complex.CochainMapDef), Fwd(FreeDualMapDef), Fwd(FreeDualComplexModule)),
				By(Normalized, linear, squares))
		}),
})}

// FreeDualMapCompose — a composite of maps linear in degree m transposes
// to the reversed composite of the transposes on the dual's terms in that
// degree; they need not be chain maps. Read in
// coordinates, g ∘ f is g read in coordinates after f read in coordinates,
// e'(m) ∘ r'(m) cancelling between them on Q's terms, and the transpose of
// a composite of linear maps of free modules is the reversed composite of
// their transposes.
var FreeDualMapCompose = freeDualMapComposeThm{family.Add(registry.ProofEntry{
	Name: "FreeDualMapCompose",
	Key:  "prop_e9fb074a7e96e040",
	Reading: "The composite's transpose is read with the source's basis and the " +
		"far target's coordinates; the middle complex's basis cancels on its terms.",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). " +
			"∀Q:complex_ops(A, D). " +
			"∀S':(num → set(E)). " +
			"∀e':(num → (E → A) → D). " +
			"∀r':(num → D → E → A). " +
			"∀W:complex_ops(A, H). " +
			"∀S'':(num → set(F)). " +
			"∀e'':(num → (F → A) → H). " +
			"∀r'':(num → H → F → A). " +
			"∀f:(num → B → D). " +
			"∀g:(num → D → H). " +
			"∀m:num. " +
			"∀w:(F → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"based_chain_complex(R, Q, S', e', r')",
			"based_chain_complex(R, W, S'', e'', r'')",
			"module_homomorphism(R, complex_module(P, m), complex_module(Q, m), f(m))",
			"module_homomorphism(R, complex_module(Q, m), complex_module(W, m), g(m))",
			"w ∈ fun_module(N.zero, N.carrier, S''(m))",
		},
		Conclusion: "free_dual_map(R, N, S, e, r'', λn:num. λx:B. g(n)(f(n)(x)), m, w) = " +
			"free_dual_map(R, N, S, e, r', f, m, free_dual_map(R, N, S', e', r'', g, m, w))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			Q *Expr[ComplexOps[A, D]],
			SPrime *Expr[Fun2[Nat, E, Bool]],
			ePrime *Expr[Fun2[Nat, Fun[E, A], D]],
			rPrime *Expr[Fun3[Nat, D, E, A]],
			W *Expr[ComplexOps[A, H]],
			SDoublePrime *Expr[Fun2[Nat, F, Bool]],
			eDoublePrime *Expr[Fun2[Nat, Fun[F, A], H]],
			rDoublePrime *Expr[Fun3[Nat, H, F, A]],
			f *Arrow2[Nat, B, D],
			g *Arrow2[Nat, D, H],
			m *Expr[Nat],
			w *Arrow[F, C],
			coefficients module.ModuleFact[on.R, on.N],
			basedQ, basedW, linearF, linearG, wIn Fact,
		) {
			inCoordinates := a.Conjuncts(
				a.Have(
					"f and g read in coordinates are linear between the free modules",
					"module_homomorphism(R, "+
						"    free_module_record(R, S(m)), "+
						"    free_module_record(R, S'(m)), "+
						"    «in coordinates»(e(m), f(m), r'(m))) ∧ "+
						"module_homomorphism(R, "+
						"    free_module_record(R, S'(m)), "+
						"    free_module_record(R, S''(m)), "+
						"    «in coordinates»(e'(m), g(m), r''(m)))",
					By(
						basedQ,
						basedW,
						linearF,
						linearG,
						At(
							Read(BasedMapInCoordinatesHom, based),
							Q,
							SPrime,
							ePrime,
							rPrime,
							m,
							m,
							a.TermAs[Fun[B, D]]("f(m)")),
						At(
							Read(BasedMapInCoordinatesHom, basedQ),
							W,
							SDoublePrime,
							eDoublePrime,
							rDoublePrime,
							m,
							m,
							a.TermAs[Fun[D, H]]("g(m)")))),
				"f read in coordinates is linear",
				"and so is g")
			agree := a.Have(
				"read in coordinates, g ∘ f is g after f, e'(m) ∘ r'(m) cancelling between them",
				Statement{
					Binders: "∀a:(I → A).",
					Hypotheses: []string{
						"a ∈ finite_supp(R.zero, R.carrier, S(m))",
					},
					Conclusion: "r''(m)(g(m)(f(m)(e(m)(a)))) = r''(m)(g(m)(e'(m)(r'(m)(f(m)(e(m)(a))))))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[I, A]]("a")
					xIn := b.Assume()
					b.Show(
						"e'(m) undoes r'(m) on f(m)(e(m)(a))",
						By(
							xIn,
							basedQ,
							b.Unfolded(linearF, module_homomorphism.ModuleHomomorphismDef),
							At(
								Read(BasedMapExpandCoordinates, based),
								Q,
								SPrime,
								ePrime,
								rPrime,
								m,
								m,
								b.TermAs[Fun[B, D]]("f(m)"),
								x)))
				}))
			fInCoordinates := a.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(m), f(m), r'(m))")
			gInCoordinates := a.TermAs[Fun2[Fun[E, A], F, A]]("«in coordinates»(e'(m), g(m), r''(m))")
			a.Show(
				"the transpose of g ∘ f in coordinates is that of g after f, the transpose of f after that of g",
				Simp(Fwd(FreeDualMapDef)),
				CalcEq(
					Leg(
						a.TermAs[Fun[I, C]](
							"hom_precompose(R, N, S(m), λa:(I → A). r''(m)(g(m)(e'(m)(r'(m)(f(m)(e(m)(a)))))), w)"),
						"the two maps agree on the free module, so they have one transpose",
						By(
							agree,
							free_module.HomPrecomposeCongruence.Read(module.RingOn.Read(coefficients)).At(
								N,
								a.TermAs[Set[I]]("S(m)"),
								a.TermAs[Fun2[Fun[I, A], F, A]]("λa:(I → A). r''(m)(g(m)(f(m)(e(m)(a))))"),
								a.TermAs[Fun2[Fun[I, A], F, A]]("λa:(I → A). r''(m)(g(m)(e'(m)(r'(m)(f(m)(e(m)(a))))))")))),
					FinalLeg(
						"the transpose of a composite is the reversed composite of the transposes",
						By(
							wIn,
							a.Unfolded(inCoordinates[0], module_homomorphism.ModuleHomomorphismDef),
							inCoordinates[1],
							free_module.HomPrecomposeCompose.Read(coefficients).At(
								a.TermAs[Set[I]]("S(m)"),
								a.TermAs[Set[E]]("S'(m)"),
								a.TermAs[Set[F]]("S''(m)"),
								fInCoordinates,
								gInCoordinates,
								w))),
				))
		}),
})}

// FreeDualHomotopy — a chain homotopy between degreewise linear maps of
// based complexes, chain maps or not, transposes to a cochain homotopy
// between the transposed maps. The transpose of h(n), read in coordinates
// as r'(n + 1) ∘ h(n) ∘ e(n), stands at n + 1 and is linear. Read in
// coordinates, the chain homotopy identity f − g = Q.d ∘ h + h ∘ P.d
// becomes an identity of maps of free modules once e ∘ r cancels in the
// middle of each composite; transposing it — the transpose of a difference
// being the difference of the transposes, and a composite transposing to
// the reversed composite — gives the cochain homotopy identity, and degree
// 0, f − g = Q.d ∘ h, likewise.
var FreeDualHomotopy = freeDualHomotopyThm{family.Add(registry.ProofEntry{
	Name: "FreeDualHomotopy",
	Key:  "prop_49e93d527697abc9",
	Reading: "cochain_homotopy reads its homotopy at n + 1 as a map from degree n + 1 down to n and " +
		"never at 0, so the transpose of h(n) stands at n + 1; putting it at n would shift every degree.",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). " +
			"∀Q:complex_ops(A, D). " +
			"∀S':(num → set(E)). " +
			"∀e':(num → (E → A) → D). " +
			"∀r':(num → D → E → A). " +
			"∀f g h:(num → B → D).",
		Hypotheses: []string{
			"module_on(R, N)",
			"based_chain_complex(R, Q, S', e', r')",
			"∀n:num. module_homomorphism(R, complex_module(P, n), complex_module(Q, n), f(n))",
			"∀n:num. module_homomorphism(R, complex_module(P, n), complex_module(Q, n), g(n))",
			"chain_homotopy(R, P, Q, f, g, h)",
		},
		Conclusion: "cochain_homotopy(R, " +
			"    free_dual_complex(R, N, Q, S', e', r'), " +
			"    free_dual_complex(R, N, P, S, e, r), " +
			"    free_dual_map(R, N, S, e, r', f), " +
			"    free_dual_map(R, N, S, e, r', g), " +
			"    free_dual_homotopy(R, N, S, e, r', h))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			Q *Expr[ComplexOps[A, D]],
			SPrime *Expr[Fun2[Nat, E, Bool]],
			ePrime *Expr[Fun2[Nat, Fun[E, A], D]],
			rPrime *Expr[Fun3[Nat, D, E, A]],
			f, g, h *Arrow2[Nat, B, D],
			coefficients module.ModuleFact[on.R, on.N],
			basedQ, linearF, linearG, homotopy Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(homotopy, chain_complex.ChainHomotopyDef),
				"each h(n) is linear from degree n of P to degree n + 1 of Q",
				"above degree 0, f − g is Q.d ∘ h + h ∘ P.d",
				"in degree 0, f − g is Q.d ∘ h")
			hLinear, step, base := parts[0], parts[1], parts[2]
			chainP, chainQ := BasedComplexChain.Read(based), BasedComplexChain.Read(basedQ)
			boundaryInCoordinatesP, boundaryInCoordinatesQ :=
				Read(BasedBoundaryInCoordinatesHom, based), Read(BasedBoundaryInCoordinatesHom, basedQ)

			inCoordinates := a.Have(
				"f and g read in coordinates are linear between the free modules",
				"∀n:num. "+
					"    module_homomorphism(R, "+
					"        free_module_record(R, S(n)), "+
					"        free_module_record(R, S'(n)), "+
					"        «in coordinates»(e(n), f(n), r'(n))) ∧ "+
					"    module_homomorphism(R, "+
					"        free_module_record(R, S(n)), "+
					"        free_module_record(R, S'(n)), "+
					"        «in coordinates»(e(n), g(n), r'(n)))",
				By(based, basedQ, linearF, linearG, BasedMapInCoordinatesHom))
			fgCarry := a.Have(
				"so they carry the free module on S(n) into that on S'(n)",
				Statement{
					Binders:    "∀n:num. ∀a:(I → A).",
					Hypotheses: []string{"a ∈ finite_supp(R.zero, R.carrier, S(n))"},
					Conclusion: "r'(n)(f(n)(e(n)(a))) ∈ finite_supp(R.zero, R.carrier, S'(n)) ∧ " +
						"r'(n)(g(n)(e(n)(a))) ∈ finite_supp(R.zero, R.carrier, S'(n))",
				},
				By(a.Unfolded(inCoordinates, module_homomorphism.ModuleHomomorphismDef)))
			hCoordinates := a.Have(
				"and so is h, from degree n into degree n + 1",
				"∀n:num. "+
					"    module_homomorphism(R, "+
					"        free_module_record(R, S(n)), "+
					"        free_module_record(R, S'(n + 1)), "+
					"        «in coordinates»(e(n), h(n), r'(n + 1)))",
				By(based, basedQ, hLinear, BasedMapInCoordinatesHom))
			hCarries := a.Have(
				"so h(n) read in coordinates carries the free module on S(n) into that on S'(n + 1)",
				Statement{
					Binders:    "∀n:num. ∀a:(I → A).",
					Hypotheses: []string{"a ∈ finite_supp(R.zero, R.carrier, S(n))"},
					Conclusion: "r'(n + 1)(h(n)(e(n)(a))) ∈ finite_supp(R.zero, R.carrier, S'(n + 1))",
				},
				By(a.Unfolded(hCoordinates, module_homomorphism.ModuleHomomorphismDef)))
			transposeAt := a.Have(
				"the transpose of h(n) stands at n + 1, where cochain_homotopy reads it",
				"∀n:num. "+
					"    free_dual_homotopy(R, N, S, e, r', h, n + 1) = "+
					"    hom_precompose(R, N, S(n), «in coordinates»(e(n), h(n), r'(n + 1)))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					b.Show(
						"n + 1 is not 0, and n + 1 − 1 is n",
						Unfold(freeDualHomotopyDef),
						ByArith())
				}))
			homotopyLinear := a.Have(
				"so the transpose of h is linear from degree n + 1 of the dual of Q to degree n of the dual of P",
				"∀n:num. "+
					"    module_homomorphism(R, "+
					"        function_module(N, S'(n + 1)), "+
					"        function_module(N, S(n)), "+
					"        free_dual_homotopy(R, N, S, e, r', h, n + 1))",
				a.ForEach(func(n *Expr[Nat]) Action {
					return By(transposeAt.At(n), coefficients, hCarries.At(n), free_module.HomPrecomposeHom)
				}))

			coordinatesStep := a.Have(
				"read in coordinates, f − g is h ∘ P.d + Q.d ∘ h above "+
					"degree 0, e ∘ r cancelling in the middle of each composite",
				Statement{
					Binders: "∀n:num. ∀a:(I → A).",
					Hypotheses: []string{
						"a ∈ finite_supp(R.zero, R.carrier, S(n + 1))",
					},
					Conclusion: "fun_add(R.add, " +
						"    r'(n + 1)(f(n + 1)(e(n + 1)(a))), " +
						"    fun_neg(R.neg, r'(n + 1)(g(n + 1)(e(n + 1)(a))))) = " +
						"fun_add(R.add, " +
						"    r'(n + 1)(h(n)(e(n)(r(n)(P.d(n + 1)(e(n + 1)(a)))))), " +
						"    r'(n + 1)(Q.d(n + 1 + 1)(e'(n + 1 + 1)(r'(n + 1 + 1)(h(n + 1)(e(n + 1)(a)))))))",
				},
				Derive(func(b *Argument) {
					n, x := b.FixAs[Nat]("n"), b.FixAs[Fun[I, A]]("a")
					xIn := b.Assume()
					next, nextNext := b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("n + 1 + 1")
					inDegree := b.Have(
						"the expansion of a lies in degree n + 1 of P",
						"e(n + 1)(a) ∈ P.terms(n + 1)",
						By(xIn, module_homomorphism.HomIn, At(BasedExpandHom.Read(based), next)))
					twoSteps := b.Have(
						"n + 1 + 1 is n + 2",
						"n + 1 + 1 = n + 2",
						ByArith())
					identity := b.Have(
						"the homotopy identity at the expansion of a",
						"Q.add(f(n + 1)(e(n + 1)(a)), Q.neg(g(n + 1)(e(n + 1)(a)))) = "+
							"Q.add(Q.d(n + 1 + 1)(h(n + 1)(e(n + 1)(a))), h(n)(P.d(n + 1)(e(n + 1)(a))))",
						By(inDegree, twoSteps, step.At(n, b.TermAs[B]("e(n + 1)(a)"))))
					b.Show(
						"r'(n + 1) is linear and e ∘ r cancels in each composite: a diagram chase",
						ByChase(
							Depth(1),
							xIn,
							inDegree,
							identity,
							hLinear,
							b.Unfolded(hLinear, module_homomorphism.ModuleHomomorphismDef),
							basedQ,
							linearF.At(next),
							linearG.At(next),
							chain_complex.ComplexBoundaryHom.Read(chainP).At(n),
							b.Unfolded(
								chain_complex.ComplexBoundaryHom.Read(chainP).At(n), module_homomorphism.ModuleHomomorphismDef),
							chain_complex.ComplexBoundaryHom.Read(chainQ).At(next),
							At(BasedCoordinatesHom.Read(basedQ), next),
							At(
								Read(BasedMapExpandCoordinates, based), P, S, e, r, next, n, b.TermAs[Fun[B, B]]("P.d(n + 1)"), x),
							At(
								Read(BasedMapExpandCoordinates, based),
								Q,
								SPrime,
								ePrime,
								rPrime,
								next,
								nextNext,
								b.TermAs[Fun[B, D]]("h(n + 1)"),
								x)))
				}))
			coordinatesBase := a.Have(
				"read in coordinates, f − g is Q.d ∘ h in degree 0",
				Statement{
					Binders: "∀a:(I → A).",
					Hypotheses: []string{
						"a ∈ finite_supp(R.zero, R.carrier, S(0))",
					},
					Conclusion: "fun_add(R.add, r'(0)(f(0)(e(0)(a))), fun_neg(R.neg, r'(0)(g(0)(e(0)(a))))) = " +
						"r'(0)(Q.d(0 + 1)(e'(0 + 1)(r'(0 + 1)(h(0)(e(0)(a))))))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[I, A]]("a")
					xIn := b.Assume()
					zero, one := b.TermAs[Nat]("0"), b.TermAs[Nat]("0 + 1")
					inDegree := b.Have(
						"the expansion of a lies in degree 0 of P",
						"e(0)(a) ∈ P.terms(0)",
						By(xIn, module_homomorphism.HomIn, At(BasedExpandHom.Read(based), zero)))
					b.Show(
						"r'(0) is linear and e'(1) undoes r'(1) on h(0)(e(0)(a)): a diagram chase",
						ByChase(
							Depth(1),
							xIn,
							inDegree,
							base,
							hLinear,
							b.Unfolded(hLinear, module_homomorphism.ModuleHomomorphismDef),
							basedQ,
							linearF.At(zero),
							linearG.At(zero),
							chain_complex.ComplexBoundaryHom.Read(chainQ).At(zero),
							At(BasedCoordinatesHom.Read(basedQ), zero),
							At(
								Read(BasedMapExpandCoordinates, based),
								Q,
								SPrime,
								ePrime,
								rPrime,
								zero,
								one,
								b.TermAs[Fun[B, D]]("h(0)"),
								x)))
				}))

			transposedStep := a.Have(
				"so above degree 0 the transposes satisfy the cochain homotopy identity",
				Statement{
					Binders: "∀n:num. ∀u:(E → C).",
					Hypotheses: []string{
						"u ∈ fun_module(N.zero, N.carrier, S'(n + 1))",
					},
					Conclusion: "fun_add(N.add, " +
						"    free_dual_map(R, N, S, e, r', f, n + 1, u), " +
						"    fun_neg(N.neg, free_dual_map(R, N, S, e, r', g, n + 1, u))) = " +
						"fun_add(N.add, " +
						"    hom_precompose(R, " +
						"        N, " +
						"        S(n + 1), " +
						"        «boundary in coordinates»(P, e, r, n), " +
						"        free_dual_homotopy(R, N, S, e, r', h, n + 1, u)), " +
						"    free_dual_homotopy(R, " +
						"        N, " +
						"        S, " +
						"        e, " +
						"        r', " +
						"        h, " +
						"        n + 2, " +
						"        hom_precompose(R, N, S'(n + 1 + 1), «boundary in coordinates»(Q, e', r', n + 1), u)))",
				},
				Derive(func(b *Argument) {
					n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[E, C]]("u")
					uIn := b.Assume()
					uValues := b.Have(
						"u takes its values in N on S'(n + 1)",
						"∀y:E. y ∈ S'(n + 1) ⇒ u(y) ∈ N.carrier",
						By(b.Unfolded(uIn, function_module.FunModuleDef)))
					next, nextNext := b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("n + 1 + 1")
					source, target := b.TermAs[Set[I]]("S(n + 1)"), b.TermAs[Set[E]]("S'(n + 1)")
					twoSteps := b.Have(
						"n + 1 + 1 is n + 2",
						"n + 1 + 1 = n + 2",
						ByArith())
					values := b.Have(
						"both composites carry the free module on S(n + 1) into that on S'(n + 1)",
						Statement{
							Binders: "∀a:(I → A).",
							Hypotheses: []string{
								"a ∈ finite_supp(R.zero, R.carrier, S(n + 1))",
							},
							Conclusion: "r'(n + 1)(h(n)(e(n)(r(n)(P.d(n + 1)(e(n + 1)(a)))))) ∈ " +
								"finite_supp(R.zero, R.carrier, S'(n + 1)) ∧ " +
								"r'(n + 1)(Q.d(n + 1 + 1)(e'(n + 1 + 1)(r'(n + 1 + 1)(h(n + 1)(e(n + 1)(a)))))) ∈ " +
								"finite_supp(R.zero, R.carrier, S'(n + 1))",
						},
						Derive(func(c *Argument) {
							y := c.FixAs[Fun[I, A]]("a")
							yIn := c.Assume()
							c.Show(
								"each is a composite of linear maps once e ∘ r cancels in the middle: a diagram chase",
								ByChase(
									Depth(1),
									yIn,
									hLinear,
									c.Unfolded(hLinear, module_homomorphism.ModuleHomomorphismDef),
									basedQ,
									At(BasedExpandHom.Read(based), next),
									chain_complex.ComplexBoundaryHom.Read(chainP).At(n),
									c.Unfolded(
										chain_complex.ComplexBoundaryHom.Read(chainP).At(n), module_homomorphism.ModuleHomomorphismDef),
									chain_complex.ComplexBoundaryHom.Read(chainQ).At(next),
									At(BasedCoordinatesHom.Read(basedQ), next),
									At(
										Read(BasedMapExpandCoordinates, based), P, S, e, r, next, n, c.TermAs[Fun[B, B]]("P.d(n + 1)"), y),
									At(
										Read(BasedMapExpandCoordinates, based),
										Q,
										SPrime,
										ePrime,
										rPrime,
										next,
										nextNext,
										c.TermAs[Fun[B, D]]("h(n + 1)"),
										y)))
						}))
					b.Show(
						"the difference of the transposes is the transpose of the sum of the "+
							"two composites, which transposes term by term to the reversed composites",
						CalcEq(
							Leg(
								b.TermAs[Fun[I, C]](
									"hom_precompose(R, "+
										"    N, "+
										"    S(n + 1), "+
										"    λa:(I → A). "+
										"        fun_add(R.add, "+
										"            r'(n + 1)(h(n)(e(n)(r(n)(P.d(n + 1)(e(n + 1)(a)))))), "+
										"            r'(n + 1)(Q.d(n + 1 + 1)(e'(n + 1 + 1)(r'(n + 1 + 1)(h(n + 1)(e(n + 1)(a))))))), "+
										"    u)"),
								"f − g read in coordinates is the sum of the two composites",
								By(
									uValues,
									coefficients,
									fgCarry.At(next),
									coordinatesStep.At(n),
									FreeDualMapDef.At(R, N, S, e, rPrime, f, next),
									FreeDualMapDef.At(R, N, S, e, rPrime, g, next),
									free_module.HomPrecomposeDifference.Read(coefficients).At(
										source,
										target,
										b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(n + 1), f(n + 1), r'(n + 1))"),
										b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(n + 1), g(n + 1), r'(n + 1))"),
										b.TermAs[Fun2[Fun[I, A], E, A]](
											"λa:(I → A). "+
												"    fun_add(R.add, "+
												"        r'(n + 1)(h(n)(e(n)(r(n)(P.d(n + 1)(e(n + 1)(a)))))), "+
												"        r'(n + 1)(Q.d(n + 1 + 1)(e'(n + 1 + 1)(r'(n + 1 + 1)(h(n + 1)(e(n + 1)(a)))))))"),
										u))),
							Leg(
								b.TermAs[Fun[I, C]](
									"fun_add(N.add, "+
										"    hom_precompose(R, "+
										"        N, "+
										"        S(n + 1), "+
										"        λa:(I → A). r'(n + 1)(h(n)(e(n)(r(n)(P.d(n + 1)(e(n + 1)(a)))))), "+
										"        u), "+
										"    hom_precompose(R, "+
										"        N, "+
										"        S(n + 1), "+
										"        λa:(I → A). "+
										"            r'(n + 1)(Q.d(n + 1 + 1)(e'(n + 1 + 1)(r'(n + 1 + 1)(h(n + 1)(e(n + 1)(a)))))), "+
										"        u))"),
								"the transpose of a sum is the sum of the transposes",
								By(values, uValues, free_module.HomPrecomposeLinear.Read(coefficients).At(source, target, u))),
							Leg(
								b.TermAs[Fun[I, C]](
									"fun_add(N.add, "+
										"    hom_precompose(R, "+
										"        N, "+
										"        S(n + 1), "+
										"        «boundary in coordinates»(P, e, r, n), "+
										"        free_dual_homotopy(R, N, S, e, r', h, n + 1, u)), "+
										"    hom_precompose(R, "+
										"        N, "+
										"        S(n + 1), "+
										"        λa:(I → A). "+
										"            r'(n + 1)(Q.d(n + 1 + 1)(e'(n + 1 + 1)(r'(n + 1 + 1)(h(n + 1)(e(n + 1)(a)))))), "+
										"        u))"),
								"h ∘ P.d transposes to the transpose of P.d after that of h",
								By(
									uIn,
									transposeAt.At(n),
									b.Unfolded(boundaryInCoordinatesP, module_homomorphism.ModuleHomomorphismDef),
									hCoordinates.At(n),
									free_module.HomPrecomposeCompose.Read(coefficients).At(
										source,
										b.TermAs[Set[I]]("S(n)"),
										target,
										b.TermAs[Fun2[Fun[I, A], I, A]]("«boundary in coordinates»(P, e, r, n)"),
										b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(n), h(n), r'(n + 1))"),
										u))),
							FinalLeg(
								"and Q.d ∘ h to the transpose of h after that of Q.d",
								By(
									uIn,
									twoSteps,
									transposeAt.At(next),
									hCarries.At(next),
									boundaryInCoordinatesQ.At(next),
									free_module.HomPrecomposeCompose.Read(coefficients).At(
										source,
										b.TermAs[Set[E]]("S'(n + 1 + 1)"),
										target,
										b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(n + 1), h(n + 1), r'(n + 1 + 1))"),
										b.TermAs[Fun2[Fun[E, A], E, A]]("«boundary in coordinates»(Q, e', r', n + 1)"),
										u))),
						))
				}))
			transposedBase := a.Have(
				"and in degree 0 they satisfy its degree-0 clause",
				Statement{
					Binders: "∀u:(E → C).",
					Hypotheses: []string{
						"u ∈ fun_module(N.zero, N.carrier, S'(0))",
					},
					Conclusion: "fun_add(N.add, " +
						"    free_dual_map(R, N, S, e, r', f, 0, u), " +
						"    fun_neg(N.neg, free_dual_map(R, N, S, e, r', g, 0, u))) = " +
						"free_dual_homotopy(R, " +
						"    N, " +
						"    S, " +
						"    e, " +
						"    r', " +
						"    h, " +
						"    1, " +
						"    hom_precompose(R, N, S'(0 + 1), «boundary in coordinates»(Q, e', r', 0), u))",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[E, C]]("u")
					uIn := b.Assume()
					zero := b.TermAs[Nat]("0")
					source := b.TermAs[Set[I]]("S(0)")
					composite := b.TermAs[Fun2[Fun[I, A], E, A]](
						"λa:(I → A). r'(0)(Q.d(0 + 1)(e'(0 + 1)(r'(0 + 1)(h(0)(e(0)(a))))))")
					oneStep := b.Have(
						"0 + 1 is 1",
						"0 + 1 = 1",
						ByArith())
					b.Show(
						"the difference of the transposes is the transpose of Q.d "+
							"∘ h in coordinates, the transpose of h after that of Q.d",
						CalcEq(
							Leg(
								b.TermAs[Fun[I, C]](
									"hom_precompose(R, "+
										"    N, "+
										"    S(0), "+
										"    λa:(I → A). r'(0)(Q.d(0 + 1)(e'(0 + 1)(r'(0 + 1)(h(0)(e(0)(a)))))), "+
										"    u)"),
								"f − g read in coordinates is Q.d ∘ h",
								By(
									b.Unfolded(uIn, function_module.FunModuleDef),
									coefficients,
									fgCarry.At(zero),
									coordinatesBase,
									FreeDualMapDef.At(R, N, S, e, rPrime, f, zero),
									FreeDualMapDef.At(R, N, S, e, rPrime, g, zero),
									free_module.HomPrecomposeDifference.Read(coefficients).At(
										source,
										b.TermAs[Set[E]]("S'(0)"),
										b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(0), f(0), r'(0))"),
										b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(0), g(0), r'(0))"),
										composite,
										u))),
							FinalLeg(
								"Q.d ∘ h transposes to the transpose of h after that of Q.d",
								By(
									uIn,
									oneStep,
									transposeAt.At(zero),
									hCarries.At(zero),
									boundaryInCoordinatesQ.At(zero),
									free_module.HomPrecomposeCompose.Read(coefficients).At(
										source,
										b.TermAs[Set[E]]("S'(0 + 1)"),
										b.TermAs[Set[E]]("S'(0)"),
										b.TermAs[Fun2[Fun[I, A], E, A]]("«in coordinates»(e(0), h(0), r'(0 + 1))"),
										b.TermAs[Fun2[Fun[E, A], E, A]]("«boundary in coordinates»(Q, e', r', 0)"),
										u))),
						))
				}))
			a.Show(
				"the transpose of h is linear and satisfies both clauses of a cochain homotopy",
				Simp(Fwd(cochain_complex.CochainHomotopyDef), Fwd(FreeDualComplexModule)),
				By(homotopyLinear, transposedStep, transposedBase))
		}),
})}

// FreeDualHomotopyEquivalence — a chain homotopy equivalence of based
// complexes transposes to a cochain homotopy equivalence of the duals:
// the transposes of f and g are cochain maps, and the homotopy from g ∘ f
// to the identity of P transposes to one from the transpose of g ∘ f to
// that of the identity, which on the terms of the dual are the transpose
// of f after that of g and the identity; a cochain homotopy reads its two
// maps only on the terms, so it joins those. Likewise f ∘ g on Q.
var FreeDualHomotopyEquivalence = freeDualHomotopyEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "FreeDualHomotopyEquivalence",
	Key:  "prop_3f613a3c71abef5a",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). " +
			"∀Q:complex_ops(A, D). " +
			"∀S':(num → set(E)). " +
			"∀e':(num → (E → A) → D). " +
			"∀r':(num → D → E → A). " +
			"∀f:(num → B → D). " +
			"∀g:(num → D → B).",
		Hypotheses: []string{
			"module_on(R, N)",
			"based_chain_complex(R, Q, S', e', r')",
			"chain_homotopy_equivalence(R, P, Q, f, g)",
		},
		Conclusion: "cochain_homotopy_equivalence(R, " +
			"    free_dual_complex(R, N, Q, S', e', r'), " +
			"    free_dual_complex(R, N, P, S, e, r), " +
			"    free_dual_map(R, N, S, e, r', f), " +
			"    free_dual_map(R, N, S', e', r, g))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			Q *Expr[ComplexOps[A, D]],
			SPrime *Expr[Fun2[Nat, E, Bool]],
			ePrime *Expr[Fun2[Nat, Fun[E, A], D]],
			rPrime *Expr[Fun3[Nat, D, E, A]],
			f *Arrow2[Nat, B, D],
			g *Arrow2[Nat, D, B],
			given Fact,
		) {
			hyps := a.Conjuncts(
				given,
				"N is a module",
				"Q is based",
				"f and g are inverse chain homotopy equivalences")
			coefficients, basedQ := hyps[0], hyps[1]
			parts := a.Conjuncts(
				a.Unfolded(hyps[2], chain_complex.ChainHomotopyEquivalenceDef),
				"f is a chain map",
				"g is a chain map",
				"g ∘ f is homotopic to the identity of P",
				"f ∘ g is homotopic to the identity of Q")
			fChain, gChain := parts[0], parts[1]
			k, kHomotopy := a.UnpackAs[Fun2[Nat, B, B]](parts[2], "k")
			l, lHomotopy := a.UnpackAs[Fun2[Nat, D, D]](parts[3], "l")

			fDual := a.Have(
				"the transpose of f is a cochain map from the dual of Q to the dual of P",
				"cochain_map(R, "+
					"    free_dual_complex(R, N, Q, S', e', r'), "+
					"    free_dual_complex(R, N, P, S, e, r), "+
					"    free_dual_map(R, N, S, e, r', f))",
				By(
					FreeDualCochainMap.Read(based).At(N, Q, SPrime, ePrime, rPrime, f),
					coefficients,
					basedQ,
					fChain))
			gDual := a.Have(
				"the transpose of g is a cochain map from the dual of P to the dual of Q",
				"cochain_map(R, "+
					"    free_dual_complex(R, N, P, S, e, r), "+
					"    free_dual_complex(R, N, Q, S', e', r'), "+
					"    free_dual_map(R, N, S', e', r, g))",
				By(FreeDualCochainMap.Read(basedQ).At(N, P, S, e, r, g), coefficients, based, gChain))

			// On P: g ∘ f and the identity are chain maps of P, and k
			// transposes to a homotopy between their transposes.
			gf := a.TermAs[Fun2[Nat, B, B]]("λn:num. λx:B. g(n)(f(n)(x))")
			idP := a.TermAs[Fun2[Nat, B, B]]("λn:num. λx:B. x")
			kTransposed := a.Have(
				"k transposes to a homotopy from the transpose of g ∘ f to that of the identity on the dual of P",
				"cochain_homotopy(R, "+
					"    free_dual_complex(R, N, P, S, e, r), "+
					"    free_dual_complex(R, N, P, S, e, r), "+
					"    free_dual_map(R, N, S, e, r, (λn:num. λx:B. g(n)(f(n)(x)))), "+
					"    free_dual_map(R, N, S, e, r, (λn:num. λx:B. x)), "+
					"    free_dual_homotopy(R, N, S, e, r, k))",
				By(
					FreeDualHomotopy.Read(based).At(N, P, S, e, r, gf, idP, k),
					coefficients,
					based,
					chain_complex.ChainMapHom,
					chain_complex.ChainMapCompose.At(R, P, Q, P, f, g),
					chain_complex.ChainMapIdentity.Read(BasedComplexChain.Read(based)),
					fChain,
					gChain,
					kHomotopy))
			agreeOnP := a.Have(
				"on the terms of the dual of P, f's transpose after g's is the "+
					"transpose of g ∘ f, and the identity's transpose is the identity",
				Statement{
					Binders: "∀n:num. ∀u:(I → C).",
					Hypotheses: []string{
						"u ∈ free_dual_complex(R, N, P, S, e, r).terms(n)",
					},
					Conclusion: "free_dual_map(R, N, S, e, r', f, n, free_dual_map(R, N, S', e', r, g, n, u)) = " +
						"free_dual_map(R, N, S, e, r, λn:num. λx:B. g(n)(f(n)(x)), n, u) ∧ " +
						"u = free_dual_map(R, N, S, e, r, λn:num. λx:B. x, n, u)",
				},
				Derive(func(b *Argument) {
					n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[I, C]]("u")
					inFunctions := b.Simplified(b.Assume(), Fwd(FreeDualComplexDef))
					b.Show(
						"the terms of the dual are the N-valued functions on S(n), where both laws of the transpose hold",
						By(
							FreeDualMapCompose.Read(based).At(N, Q, SPrime, ePrime, rPrime, P, S, e, r, f, g, n, u),
							FreeDualMapIdentity.Read(based).At(N, n, u),
							coefficients,
							basedQ,
							based,
							chain_complex.ChainMapHom.Read(fChain).At(n),
							chain_complex.ChainMapHom.Read(gChain).At(n),
							inFunctions))
				}))
			homotopyOnDualP := a.Have(
				"so k's transpose is a homotopy from the transpose "+
					"of f after that of g to the identity of the dual of P",
				"cochain_homotopy(R, "+
					"    free_dual_complex(R, N, P, S, e, r), "+
					"    free_dual_complex(R, N, P, S, e, r), "+
					"    (λn:num. λy:(I → C). "+
					"        free_dual_map(R, N, S, e, r', f, n, free_dual_map(R, N, S', e', r, g, n, y))), "+
					"    (λn:num. λy:(I → C). y), "+
					"    free_dual_homotopy(R, N, S, e, r, k))",
				By(cochain_complex.CochainHomotopyCongruence, kTransposed, agreeOnP))

			// On Q: likewise with f ∘ g and l.
			fg := a.TermAs[Fun2[Nat, D, D]]("λn:num. λy:D. f(n)(g(n)(y))")
			idQ := a.TermAs[Fun2[Nat, D, D]]("λn:num. λy:D. y")
			lTransposed := a.Have(
				"l transposes to a homotopy from the transpose of f ∘ g to that of the identity on the dual of Q",
				"cochain_homotopy(R, "+
					"    free_dual_complex(R, N, Q, S', e', r'), "+
					"    free_dual_complex(R, N, Q, S', e', r'), "+
					"    free_dual_map(R, N, S', e', r', (λn:num. λy:D. f(n)(g(n)(y)))), "+
					"    free_dual_map(R, N, S', e', r', (λn:num. λy:D. y)), "+
					"    free_dual_homotopy(R, N, S', e', r', l))",
				By(
					FreeDualHomotopy.Read(basedQ).At(N, Q, SPrime, ePrime, rPrime, fg, idQ, l),
					coefficients,
					basedQ,
					chain_complex.ChainMapHom,
					chain_complex.ChainMapCompose.At(R, Q, P, Q, g, f),
					chain_complex.ChainMapIdentity.Read(BasedComplexChain.Read(basedQ)),
					fChain,
					gChain,
					lHomotopy))
			agreeOnQ := a.Have(
				"on the terms of the dual of Q, g's transpose after f's is the "+
					"transpose of f ∘ g, and the identity's transpose is the identity",
				Statement{
					Binders: "∀n:num. ∀u:(E → C).",
					Hypotheses: []string{
						"u ∈ free_dual_complex(R, N, Q, S', e', r').terms(n)",
					},
					Conclusion: "free_dual_map(R, N, S', e', r, g, n, free_dual_map(R, N, S, e, r', f, n, u)) = " +
						"free_dual_map(R, N, S', e', r', λn:num. λy:D. f(n)(g(n)(y)), n, u) ∧ " +
						"u = free_dual_map(R, N, S', e', r', λn:num. λy:D. y, n, u)",
				},
				Derive(func(b *Argument) {
					n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[E, C]]("u")
					inFunctions := b.Simplified(b.Assume(), Fwd(FreeDualComplexDef))
					b.Show(
						"the terms of the dual are the N-valued functions on S'(n), where both laws of the transpose hold",
						By(
							FreeDualMapCompose.Read(basedQ).At(N, P, S, e, r, Q, SPrime, ePrime, rPrime, g, f, n, u),
							FreeDualMapIdentity.Read(basedQ).At(N, n, u),
							coefficients,
							basedQ,
							based,
							chain_complex.ChainMapHom.Read(fChain).At(n),
							chain_complex.ChainMapHom.Read(gChain).At(n),
							inFunctions))
				}))
			homotopyOnDualQ := a.Have(
				"so l's transpose is a homotopy from the transpose "+
					"of g after that of f to the identity of the dual of Q",
				"cochain_homotopy(R, "+
					"    free_dual_complex(R, N, Q, S', e', r'), "+
					"    free_dual_complex(R, N, Q, S', e', r'), "+
					"    (λn:num. λx:(E → C). "+
					"        free_dual_map(R, N, S', e', r, g, n, free_dual_map(R, N, S, e, r', f, n, x))), "+
					"    (λn:num. λx:(E → C). x), "+
					"    free_dual_homotopy(R, N, S', e', r', l))",
				By(cochain_complex.CochainHomotopyCongruence, lTransposed, agreeOnQ))

			a.Show(
				"so the two transposes, with the transposes of l and k "+
					"as the homotopies, are a cochain homotopy equivalence",
				Unfold(cochain_complex.CochainHomotopyEquivalenceDef),
				By(fDual, gDual, homotopyOnDualQ, homotopyOnDualP))
		}),
})}

// FreeDualQuasiIsomorphism — the dual of a quasi-isomorphism between
// based complexes is a cochain homotopy equivalence and an isomorphism on
// cohomology in every degree.
var FreeDualQuasiIsomorphism = freeDualQuasiIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "FreeDualQuasiIsomorphism",
	Key:  "prop_8b5c5d5f68dede84",
	Reading: "The inverse of the dual is the dual of a homotopy inverse g, transposed with Q's " +
		"basis and P's coordinates; the statement names it beside the chain homotopy equivalence it " +
		"comes from. The isomorphism on cohomology needs no choice of g: it is the map of f^∨ alone.",
	Deps: []registry.EntryLike{
		BasedQuasiIsomorphismHomotopyEquivalence,
		FreeDualHomotopyEquivalence,
		FreeDualCochainComplex,
		cochain_complex.CochainHomotopyEquivalenceIsomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀P:complex_ops(A, B). " +
			"∀S:(num → set(I)). " +
			"∀e:(num → (I → A) → B). " +
			"∀r:(num → B → I → A). " +
			"∀Q:complex_ops(A, D). " +
			"∀S':(num → set(E)). " +
			"∀e':(num → (E → A) → D). " +
			"∀r':(num → D → E → A). " +
			"∀N:module_ops(A, C). " +
			"∀f:(num → B → D).",
		Hypotheses: []string{
			"based_chain_complex(R, P, S, e, r)",
			"based_chain_complex(R, Q, S', e', r')",
			"module_on(R, N)",
			"quasi_isomorphism(R, P, Q, f)",
		},
		Conclusion: "(∃g:(num → D → B). " +
			"    chain_homotopy_equivalence(R, P, Q, f, g) ∧ " +
			"    cochain_homotopy_equivalence(R, " +
			"        free_dual_complex(R, N, Q, S', e', r'), " +
			"        free_dual_complex(R, N, P, S, e, r), " +
			"        free_dual_map(R, N, S, e, r', f), " +
			"        free_dual_map(R, N, S', e', r, g))) ∧ " +
			"(∀n:num. " +
			"    module_isomorphism(R, " +
			"        cohomology_module(free_dual_complex(R, N, Q, S', e', r'), n), " +
			"        cohomology_module(free_dual_complex(R, N, P, S, e, r), n), " +
			"        cohomology_map(free_dual_complex(R, N, P, S, e, r), " +
			"            free_dual_map(R, N, S, e, r', f), " +
			"            n)))",
	},
		"BasedQuasiIsomorphismHomotopyEquivalence gives g with f and g inverse "+
			"chain homotopy equivalences; their transposes are inverse cochain homotopy "+
			"equivalences (FreeDualHomotopyEquivalence), and a cochain homotopy "+
			"equivalence of the duals, cochain complexes by FreeDualCochainComplex, is "+
			"an isomorphism on cohomology (CochainHomotopyEquivalenceIsomorphism)."),
})}

// FreeDualSplitShortExact — a short exact sequence of based complexes
// split in every degree by linear maps dualizes to a short exact sequence
// of cochain complexes, the arrows reversed.
var FreeDualSplitShortExact = freeDualSplitShortExactThm{family.Add(registry.ProofEntry{
	Name: "FreeDualSplitShortExact",
	Key:  "prop_819f1516e08deefe",
	Reading: "τ and σ are linear but need not commute with the " +
		"boundaries; only their transposes degree by degree are read.",
	Deps: []registry.EntryLike{
		free_module.HomPrecomposeIdentity,
		free_module.HomPrecomposeCompose,
		free_module.HomPrecomposeLinear,
		free_module.HomPrecomposeCongruence,
		free_module.HomPrecomposeHom,
		FreeDualCochainComplex,
		FreeDualCochainMap,
		FreeDualMapDef,
		FreeDualComplexDef,
		BasedExpandCoordinates,
		chain_complex.ShortExactComplexes,
		cohomology_long_exact.ShortExactCochainComplexes,
		chain_complex.ExactComplexesDef,
		module_homomorphism.ExactAtDef,
		module_homomorphism.ExactComposeZero,
		function_module.FunModuleDef,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀P':complex_ops(A, B). " +
			"∀P:complex_ops(A, D). " +
			"∀P'':complex_ops(A, G). " +
			"∀S₁:(num → set(I)). " +
			"∀e₁:(num → (I → A) → B). " +
			"∀r₁:(num → B → I → A). " +
			"∀S₂:(num → set(E)). " +
			"∀e₂:(num → (E → A) → D). " +
			"∀r₂:(num → D → E → A). " +
			"∀S₃:(num → set(F)). " +
			"∀e₃:(num → (F → A) → G). " +
			"∀r₃:(num → G → F → A). " +
			"∀i:(num → B → D). " +
			"∀p:(num → D → G). " +
			"∀τ:(num → G → D). " +
			"∀σ:(num → D → B).",
		Hypotheses: []string{
			"module_on(R, N)",
			"based_chain_complex(R, P', S₁, e₁, r₁)",
			"based_chain_complex(R, P, S₂, e₂, r₂)",
			"based_chain_complex(R, P'', S₃, e₃, r₃)",
			"short_exact_complexes(R, P', P, P'', i, p)",
			"∀n:num. module_homomorphism(R, complex_module(P'', n), complex_module(P, n), τ(n))",
			"∀n:num. module_homomorphism(R, complex_module(P, n), complex_module(P', n), σ(n))",
			"∀n:num. ∀z:G. z ∈ P''.terms(n) ⇒ p(n)(τ(n)(z)) = z",
			"∀n:num. ∀x:B. x ∈ P'.terms(n) ⇒ σ(n)(i(n)(x)) = x",
			"∀n:num. ∀y:D. y ∈ P.terms(n) ⇒ P.add(i(n)(σ(n)(y)), τ(n)(p(n)(y))) = y",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    free_dual_complex(R, N, P'', S₃, e₃, r₃), " +
			"    free_dual_complex(R, N, P, S₂, e₂, r₂), " +
			"    free_dual_complex(R, N, P', S₁, e₁, r₁), " +
			"    free_dual_map(R, N, S₂, e₂, r₃, p), " +
			"    free_dual_map(R, N, S₁, e₁, r₂, i))",
	},
		"The duals are cochain complexes and p^∨, i^∨ cochain maps (FreeDualCochainComplex, "+
			"FreeDualCochainMap). In each degree transpose the splitting, read in coordinates with e ∘ "+
			"r cancelled in the middle (BasedExpandCoordinates): τ^∨ ∘ p^∨ = (p ∘ τ)^∨ = id makes p^∨ "+
			"one-to-one; i^∨ ∘ σ^∨ = (σ ∘ i)^∨ = id makes i^∨ onto; i^∨ ∘ p^∨ = (p ∘ i)^∨ = 0 "+
			"(ExactComposeZero at the degreewise exactness); and w with i^∨(w) = 0 is (i σ + τ p)^∨(w) "+
			"= σ^∨(i^∨(w)) + p^∨(τ^∨(w)) = p^∨(τ^∨(w)) — exactness at the middle (HomPrecomposeCompose, "+
			"HomPrecomposeIdentity, HomPrecomposeLinear, HomPrecomposeCongruence; ExactComplexesDef, "+
			"ExactAtDef). τ^∨ and σ^∨ are free_dual_map at τ and σ, which need not be chain maps, "+
			"landing in the function modules by HomPrecomposeHom."),
})}

// FreeDualCoefficientShortExact — a short exact sequence of coefficient
// modules gives a short exact sequence of the duals of one based complex,
// composition with i and p in every degree: no splitting is asked, since
// the terms are all functions on the generators and every argument runs
// at one generator at a time. Composition with a linear map is linear in
// each degree and passes through every coboundary, the transpose of the
// boundary read in coordinates; i stays one-to-one at each generator, a
// function p kills is i of the preimages inverse_on chooses, and a
// function into the quotient is p of a preimage chosen on S(n), N.zero
// off it.
var FreeDualCoefficientShortExact = freeDualCoefficientShortExactThm{family.Add(registry.ProofEntry{
	Name: "FreeDualCoefficientShortExact",
	Key:  "prop_36c42d5581f2a85a",
	Reading: "The coefficient twin of FreeDualSplitShortExact, which varies the based " +
		"complex instead and needs a degreewise splitting. Onto in each degree needs a " +
		"preimage chosen at each generator, which inverse_on supplies, N.zero off S(n).",
	Build: family.Sections(BasedChainComplex.Statement(Statement{
		Binders: "∀N':module_ops(A, C). " +
			"∀N:module_ops(A, D). " +
			"∀N'':module_ops(A, E). " +
			"∀i:(C → D). " +
			"∀p:(D → E).",
		Hypotheses: []string{
			"short_exact_modules(R, N', N, N'', i, p)",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    free_dual_complex(R, N', P, S, e, r), " +
			"    free_dual_complex(R, N, P, S, e, r), " +
			"    free_dual_complex(R, N'', P, S, e, r), " +
			"    λn:num. λw:(I → C). λx:I. i(w(x)), " +
			"    λn:num. λw:(I → D). λx:I. p(w(x)))",
	}),
		func(ctx *Script, headline string) *GoalStackNode {
			// A function lies in fun_module exactly when its values lie in the
			// carrier and it vanishes off the generators: the definition read
			// at one function.
			member := ctx.Lemma(
				"∀zero:C. ∀c:set(C). ∀T:set(I). ∀w:(I → C). "+
					"    w ∈ fun_module(zero, c, T) ⇔ (∀x:I. w(x) ∈ c) ∧ (∀x:I. x ∉ T ⇒ w(x) = zero)",
				Chain(Simp(Fwd(function_module.FunModuleDef)), BySets()))

			// Composing with a linear map keeps a function vanishing off the
			// generators: its values stay in the carrier and N.zero goes to N'.zero.
			composed := ctx.Lemma("∀R:ring_ops(A). ∀N:module_ops(A, C). ∀N':module_ops(A, D). ∀k:(C → D). "+
				"    module_homomorphism(R, N, N', k) ⇒ "+
				"    ∀T:set(I). ∀w:(I → C). "+
				"        w ∈ fun_module(N.zero, N.carrier, T) ⇒ "+
				"        (λx:I. k(w(x))) ∈ fun_module(N'.zero, N'.carrier, T)",
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					N *Expr[ModuleOps[A, C]],
					Nʹ *Expr[ModuleOps[A, D]],
					k *Arrow[C, D],
					linear Fact,
					T, w Term,
					wIn Fact,
				) {
					pointwise := a.Have(
						"w is valued in N and vanishes off T",
						"(∀x:I. w(x) ∈ N.carrier) ∧ (∀x:I. x ∉ T ⇒ w(x) = N.zero)",
						By(wIn, member))
					values := a.Have(
						"k keeps each value in N'",
						"∀x:I. k(w(x)) ∈ N'.carrier",
						By(pointwise, module_homomorphism.HomIn.Read(linear)))
					offT := a.Have(
						"off T it sends N.zero to N'.zero",
						"∀x:I. x ∉ T ⇒ k(w(x)) = N'.zero",
						By(Normalized, pointwise, module_homomorphism.HomZero.Read(linear)))
					a.Show(
						"so k ∘ w is an N'-valued function vanishing off T",
						By(values, offT, member))
				})

			// A linear map of coefficient modules induces a cochain map of the
			// duals, composition with it in every degree.
			coefficientMap := ctx.Lemma(BasedChainComplex.Statement(Statement{
				Binders: "∀N:module_ops(A, C). ∀N':module_ops(A, D). ∀k:(C → D).",
				Hypotheses: []string{
					"module_homomorphism(R, N, N', k)",
				},
				Conclusion: "cochain_map(R, " +
					"    free_dual_complex(R, N, P, S, e, r), " +
					"    free_dual_complex(R, N', P, S, e, r), " +
					"    λn:num. λw:(I → C). λx:I. k(w(x)))",
			}),
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					P *Expr[ComplexOps[A, B]],
					S, e, r Term,
					based BasedChainComplexFact[on.R],
					N *Expr[ModuleOps[A, C]],
					Nʹ *Expr[ModuleOps[A, D]],
					k *Arrow[C, D],
					linear Fact,
				) {
					moduleN, moduleNʹ :=
						module_homomorphism.HomSource.Read(linear), module_homomorphism.HomTarget.Read(linear)
					coordinates := Read(BasedBoundaryInCoordinatesHom, based)
					degrees := a.Have(
						"in each degree composition with k is linear, from "+
							"the N-valued functions on S(n) to the N'-valued ones",
						"∀n:num. "+
							"    module_homomorphism(R, "+
							"        complex_module(free_dual_complex(R, N, P, S, e, r), n), "+
							"        complex_module(free_dual_complex(R, N', P, S, e, r), n), "+
							"        λw:(I → C). λx:I. k(w(x)))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("n")
							generators := b.Term("S(n)")
							values := b.Have(
								"a member's values lie in N",
								"∀u:(I → C). ∀x:I. u ∈ fun_module(N.zero, N.carrier, S(n)) ⇒ u(x) ∈ N.carrier",
								By(member))
							into := b.Have(
								"composing with k keeps a function vanishing off S(n)",
								Statement{
									Binders: "∀w:(I → C).",
									Hypotheses: []string{
										"w ∈ fun_module(N.zero, N.carrier, S(n))",
									},
									Conclusion: "(λx:I. k(w(x))) ∈ fun_module(N'.zero, N'.carrier, S(n))",
								},
								By(linear, composed))
							sums := b.Have(
								"composing with k carries a sum to the sum, k being additive at each generator",
								Statement{
									Binders: "∀u v:(I → C).",
									Hypotheses: []string{
										"u ∈ fun_module(N.zero, N.carrier, S(n))",
										"v ∈ fun_module(N.zero, N.carrier, S(n))",
									},
									Conclusion: "(λx:I. k(fun_add(u, v, x))) = fun_add(λx:I. k(u(x)), λx:I. k(v(x)))",
								},
								Derive(func(c *Argument) {
									c.Fix("u")
									c.Fix("v")
									members := c.Assume()
									c.Show(
										"at each x it is k(u(x) + v(x)) = k(u(x)) + k(v(x))",
										Funext(),
										Simp(Fwd(function_module.FunAddDef)),
										By(values, members, module_homomorphism.HomAdd.Read(linear)))
								}))
							multiples := b.Have(
								"composing with k carries a multiple to the multiple, k commuting with scaling at each generator",
								Statement{
									Binders: "∀c:A. ∀u:(I → C).",
									Hypotheses: []string{
										"c ∈ R.carrier",
										"u ∈ fun_module(N.zero, N.carrier, S(n))",
									},
									Conclusion: "(λx:I. k(fun_smul(N.smul, c, u, x))) = fun_smul(N'.smul, c, λx:I. k(u(x)))",
								},
								Derive(func(c *Argument) {
									c.FixAs[A]("c")
									c.Fix("u")
									given := c.Assume()
									c.Show(
										"at each x it is k(c • u(x)) = c • k(u(x))",
										Funext(),
										Simp(Fwd(function_module.FunSmulDef)),
										By(values, given, module_homomorphism.HomSmul.Read(linear)))
								}))
							source := b.Simplified(
								function_module.FunModuleOn.Read(moduleN).AsFact().At(generators),
								Fwd(function_module.FunctionModuleDef))
							target := b.Simplified(
								function_module.FunModuleOn.Read(moduleNʹ).AsFact().At(generators),
								Fwd(function_module.FunctionModuleDef))
							b.Do(Unfold(chain_complex.ComplexModuleDef))
							b.Show(
								"the degree modules are the function modules, between which composition with k is a homomorphism",
								By(module_homomorphism.ModuleHomomorphismDef, source, target, into, sums, multiples))
						}))
					squares := a.Have(
						"composition with k passes through each coboundary, the transpose of the boundary in coordinates",
						Statement{
							Binders: "∀n:num. ∀u:(I → C).",
							Hypotheses: []string{
								"u ∈ fun_module(N.zero, N.carrier, S(n))",
							},
							Conclusion: "(λx:I. " +
								"    k(hom_precompose(R, N, S(n + 1), «boundary in coordinates»(P, e, r, n), u, x))) = " +
								"hom_precompose(R, N', S(n + 1), «boundary in coordinates»(P, e, r, n), λx:I. k(u(x)))",
						},
						By(free_module.HomPrecomposeCoefficientNatural, moduleN, moduleNʹ, linear, coordinates))
					a.Show(
						"so composition with k is a cochain map",
						By(cochain_complex.CochainMapDef, degrees, squares))
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				P *Expr[ComplexOps[A, B]],
				S, e, r Term,
				based BasedChainComplexFact[on.R],
				Nʹ *Expr[ModuleOps[A, C]],
				N *Expr[ModuleOps[A, D]],
				Nʺ *Expr[ModuleOps[A, E]],
				i *Arrow[C, D],
				p *Arrow[D, E],
				sequence Fact,
			) {
				parts := a.Conjuncts(
					a.Unfolded(sequence, module_homomorphism.ShortExactModules),
					"i is linear",
					"p is linear",
					"i is one-to-one on N'",
					"the image of i is the kernel of p",
					"p maps N onto N''")
				linearI, linearP, oneToOne, exact, onto := parts[0], parts[1], parts[2], parts[3], parts[4]
				moduleNʹ, moduleN :=
					module_homomorphism.HomSource.Read(linearI), module_homomorphism.HomTarget.Read(linearI)

				dualʹ := a.Have(
					"the dual with coefficients in N' is a cochain complex",
					"cochain_complex(R, free_dual_complex(R, N', P, S, e, r))",
					By(FreeDualCochainComplex.Read(based).At(Nʹ), moduleNʹ))
				dual := a.Have(
					"so is the dual with coefficients in N",
					"cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
					By(FreeDualCochainComplex.Read(based).At(N), moduleN))
				dualʺ := a.Have(
					"and the dual with coefficients in N''",
					"cochain_complex(R, free_dual_complex(R, N'', P, S, e, r))",
					By(FreeDualCochainComplex.Read(based).At(Nʺ), module_homomorphism.HomTarget.Read(linearP)))
				inclusion := a.Have(
					"composition with i is a cochain map from the dual with coefficients in N' to the one in N",
					"cochain_map(R, "+
						"    free_dual_complex(R, N', P, S, e, r), "+
						"    free_dual_complex(R, N, P, S, e, r), "+
						"    (λn:num. λw:(I → C). λx:I. i(w(x))))",
					By(based, linearI, coefficientMap))
				projection := a.Have(
					"composition with p is a cochain map from the dual with coefficients in N to the one in N''",
					"cochain_map(R, "+
						"    free_dual_complex(R, N, P, S, e, r), "+
						"    free_dual_complex(R, N'', P, S, e, r), "+
						"    (λn:num. λw:(I → D). λx:I. p(w(x))))",
					By(based, linearP, coefficientMap))

				// Exactness of the modules, read at one element.
				imageIsKernel := a.Unfolded(exact, module_homomorphism.ExactAtDef)
				killed := a.Have(
					"p kills the image of i",
					"∀a:C. a ∈ N'.carrier ⇒ p(i(a)) = N''.zero",
					BySets(exact, module_homomorphism.ExactAtDef, group_homomorphism.GroupKernelDef))
				lifted := a.Have(
					"what p kills in N comes from N'",
					"∀y:D. y ∈ N.carrier ∧ p(y) = N''.zero ⇒ y ∈ image(i, N'.carrier)",
					Derive(func(b *Argument) {
						b.FixAs[D]("y")
						inKernel := b.Assume()
						b.Do(imageIsKernel.Rw(), Simp(Fwd(group_homomorphism.GroupKernelDef)))
						b.Show(
							"the image of i is the kernel of p, where y lies",
							BySets(inKernel))
					}))
				zeroPreimage := a.Have(
					"the chosen preimage of N.zero is N'.zero, i being one-to-one",
					"inverse_on(N'.carrier, i, N.zero) = N'.zero",
					By(
						Normalized,
						oneToOne,
						module_homomorphism.HomZero.Read(linearI),
						functions.InverseOnLeft.At(a.TermAs[Set[C]]("N'.carrier"), i, a.TermAs[C]("N'.zero")),
						group.OneIn.Read(module.AddGroupOn.Read(moduleNʹ))))

				exactness := a.Have(
					"composition with i and with p is exact in every degree, generator by generator",
					"exact_complexes(free_dual_complex(R, N', P, S, e, r), "+
						"    free_dual_complex(R, N, P, S, e, r), "+
						"    free_dual_complex(R, N'', P, S, e, r), "+
						"    (λn:num. λw:(I → C). λx:I. i(w(x))), "+
						"    (λn:num. λw:(I → D). λx:I. p(w(x))))",
					Derive(func(b *Argument) {
						b.Do(Unfold(chain_complex.ExactComplexesDef))
						b.FixAs[Nat]("n")
						oneToOneDegree := b.Have(
							"composition with i is one-to-one on the N'-valued "+
								"functions, i being one-to-one on N' at each generator",
							"injective_on(fun_module(N'.zero, N'.carrier, S(n)), λw:(I → C). λx:I. i(w(x)))",
							Simp(Fwd(functions.InjectiveOnDef)),
							Derive(func(c *Argument) {
								c.Fix("u")
								c.Fix("v")
								equal := c.Assume()
								c.Do(Funext())
								c.Show(
									"at each x, u(x) and v(x) lie in N' and have one image under i",
									By(equal, oneToOne, member, functions.InjectiveOnDef))
							}))

						imageInKernel := b.Have(
							"composition with i lands in the kernel of composition with p",
							Statement{
								Binders: "∀u:(I → C).",
								Hypotheses: []string{
									"u ∈ fun_module(N'.zero, N'.carrier, S(n))",
								},
								Conclusion: "(λx:I. i(u(x))) ∈ fun_module(N.zero, N.carrier, S(n)) ∧ " +
									"(λx:I. p(i(u(x)))) = fun_zero(N''.zero)",
							},
							Derive(func(c *Argument) {
								c.Fix("u")
								uIn := c.Assume()
								c.Do(SplitConj(
									Case(
										"composing with i keeps a function vanishing off S(n)",
										By(linearI, uIn, composed)),
									Case(
										"p(i(u(x))) is N''.zero at each generator",
										Funext(),
										Simp(Fwd(function_module.FunZeroDef)),
										By(killed, uIn, member)),
								))
							}))
						kernelInImage := b.Have(
							"what composition with p kills is i of the preimages chosen at each generator",
							Statement{
								Binders: "∀w:(I → D).",
								Hypotheses: []string{
									"w ∈ fun_module(N.zero, N.carrier, S(n))",
									"(λx:I. p(w(x))) = fun_zero(N''.zero)",
								},
								Conclusion: "∃u:(I → C). u ∈ fun_module(N'.zero, N'.carrier, S(n)) ∧ w = λx:I. i(u(x))",
							},
							Derive(func(c *Argument) {
								c.Fix("w")
								given := c.Conjuncts(
									c.Assume(),
									"w is an N-valued function vanishing off S(n)",
									"p kills every value of w")
								pointwise := c.Have(
									"w is valued in N and vanishes off S(n)",
									"(∀x:I. w(x) ∈ N.carrier) ∧ (∀x:I. x ∉ S(n) ⇒ w(x) = N.zero)",
									By(given[0], member))
								fromNʹ := c.Have(
									"each value of w comes from N'",
									"∀x:I. w(x) ∈ image(i, N'.carrier)",
									By(lifted, pointwise, given[1], function_module.FunZeroDef))
								c.Take(c.Term("λx:I. inverse_on(N'.carrier, i, w(x))"))
								inNʹ := c.Have(
									"the chosen preimages lie in N'",
									"∀x:I. inverse_on(N'.carrier, i, w(x)) ∈ N'.carrier",
									By(fromNʹ, functions.InverseOnIn))
								offS := c.Have(
									"off S(n) w is N.zero, whose chosen preimage is N'.zero",
									"∀x:I. x ∉ S(n) ⇒ inverse_on(N'.carrier, i, w(x)) = N'.zero",
									By(Normalized, zeroPreimage, pointwise))
								c.Do(SplitConj(
									Case(
										"the preimages form an N'-valued function vanishing off S(n)",
										By(inNʹ, offS, member)),
									Case(
										"i takes each chosen preimage back to the value of w",
										Funext(),
										By(fromNʹ, functions.InverseOnRight)),
								))
							}))
						exactDegree := b.Have(
							"so the image of composition with i is the kernel of composition with p",
							"exact_at(fun_zero(N''.zero), "+
								"    fun_module(N'.zero, N'.carrier, S(n)), "+
								"    fun_module(N.zero, N.carrier, S(n)), "+
								"    λw:(I → C). λx:I. i(w(x)), "+
								"    λw:(I → D). λx:I. p(w(x)))",
							Simp(Fwd(module_homomorphism.ExactAtDef), Fwd(group_homomorphism.GroupKernelDef)),
							BySets(imageInKernel, kernelInImage))

						intoNʺ := b.Have(
							"composing with p keeps a function vanishing off S(n)",
							Statement{
								Binders: "∀w:(I → D).",
								Hypotheses: []string{
									"w ∈ fun_module(N.zero, N.carrier, S(n))",
								},
								Conclusion: "(λx:I. p(w(x))) ∈ fun_module(N''.zero, N''.carrier, S(n))",
							},
							By(linearP, composed))
						preimages := b.Have(
							"an N''-valued function vanishing off S(n) is p of a preimage chosen on S(n) and N.zero off it",
							Statement{
								Binders: "∀v:(I → E).",
								Hypotheses: []string{
									"v ∈ fun_module(N''.zero, N''.carrier, S(n))",
								},
								Conclusion: "∃w:(I → D). w ∈ fun_module(N.zero, N.carrier, S(n)) ∧ v = λx:I. p(w(x))",
							},
							Derive(func(c *Argument) {
								c.Fix("v")
								vIn := c.Assume()
								pointwise := c.Have(
									"v is valued in N'' and vanishes off S(n)",
									"(∀x:I. v(x) ∈ N''.carrier) ∧ (∀x:I. x ∉ S(n) ⇒ v(x) = N''.zero)",
									By(vIn, member))
								fromN := c.Have(
									"each value of v comes from N, p being onto N''",
									"∀x:I. v(x) ∈ image(p, N.carrier)",
									By(Normalized, onto, pointwise))
								c.Take(c.Term("λx:I. COND(x ∈ S(n), inverse_on(N.carrier, p, v(x)), N.zero)"))
								inN := c.Have(
									"the chosen preimages and N.zero lie in N",
									"∀x:I. COND(x ∈ S(n), inverse_on(N.carrier, p, v(x)), N.zero) ∈ N.carrier",
									By(fromN, functions.InverseOnIn, group.OneIn.Read(module.AddGroupOn.Read(moduleN))))
								c.Do(SplitConj(
									Case(
										"the preimages form an N-valued function vanishing off S(n)",
										By(inN, member)),
									Case(
										"p takes each preimage back to v(x) on S(n), and N.zero to N''.zero = v(x) off it",
										Funext(),
										By(fromN, pointwise, functions.InverseOnRight, module_homomorphism.HomZero.Read(linearP))),
								))
							}))
						ontoDegree := b.Have(
							"so composition with p is onto the N''-valued functions",
							"image(λw:(I → D). λx:I. p(w(x)), fun_module(N.zero, N.carrier, S(n))) = "+
								"fun_module(N''.zero, N''.carrier, S(n))",
							BySets(intoNʺ, preimages))
						b.Show(
							"one-to-one, exact in the middle and onto in degree n",
							By(oneToOneDegree, exactDegree, ontoDegree))
					}))
				a.Show(
					"the three duals and the two cochain maps form a short exact sequence",
					By(
						cohomology_long_exact.ShortExactCochainComplexes,
						dualʹ,
						dual,
						dualʺ,
						inclusion,
						projection,
						exactness))
			})
		}),
})}

// ---------------------------------------------------------------------------
// The long exact sequence of a split zigzag
// ---------------------------------------------------------------------------

// SplitZigzagDualLongExact — a degreewise split short exact sequence of
// based complexes, joined to a bottom row of based complexes by three
// quasi-isomorphisms and two squares commuting up to homotopy, dualizes
// to a long exact sequence of the bottom row's cohomology with the duals
// of its two maps.
var SplitZigzagDualLongExact = splitZigzagDualLongExactThm{family.Add(registry.ProofEntry{
	Name: "SplitZigzagDualLongExact",
	Key:  "prop_32ba2d1bff97f9e1",
	Reading: "The connecting map is the top row's carried across, (c^∨)_*⁻¹ ∘ δ^top ∘ (a^∨)_*, with " +
		"coconnecting_hom's convention and no sign; the inverse is inverse_on on the cohomology of Z^∨, " +
		"a genuine inverse there since (c^∨)_* is a bijection, and off the classes the value is never " +
		"read. A strict square c ∘ p ∘ b = ψ meets the second homotopy hypothesis with the zero homotopy.",
	Deps: []registry.EntryLike{
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapCongruence,
		cohomology_long_exact.CoLongExactStart,
		FreeDualSplitShortExact,
		FreeDualQuasiIsomorphism,
		FreeDualCochainMap,
		FreeDualMapCompose,
		FreeDualHomotopy,
		FreeDualCochainComplex,
		cohomology_long_exact.CoLongExactMiddle,
		cohomology_long_exact.CoLongExactQuotient,
		cohomology_long_exact.CoLongExactSub,
		cohomology_long_exact.CoconnectingHom,
		cochain_complex.HomotopicSameCohomologyMap,
		cochain_complex.CohomologyMapHom,
		cochain_complex.CoboundariesDef,
		cochain_complex.CohomologyModuleDef,
		chain_complex.QuasiIsomorphismDef,
		chain_complex.ChainMapDef,
		module_homomorphism.ExactAtIsomorphism,
		module_homomorphism.IsomorphismInverse,
		module_homomorphism.ModuleIsomorphismDef,
		functions.InverseOnLeft,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀P' P P'':complex_ops(A, B). " +
			"∀S₁ S₂ S₃:(num → set(I)). " +
			"∀e₁ e₂ e₃:(num → (I → A) → B). " +
			"∀r₁ r₂ r₃:(num → B → I → A). " +
			"∀i p τ σ:(num → B → B). " +
			"∀X Y Z:complex_ops(A, D). " +
			"∀S₄ S₅ S₆:(num → set(E)). " +
			"∀e₄ e₅ e₆:(num → (E → A) → D). " +
			"∀r₄ r₅ r₆:(num → D → E → A). " +
			"∀a c:(num → B → D). " +
			"∀b:(num → D → B). " +
			"∀φ ψ:(num → D → D).",
		Hypotheses: []string{
			"module_on(R, N)",
			"based_chain_complex(R, P', S₁, e₁, r₁)",
			"based_chain_complex(R, P, S₂, e₂, r₂)",
			"based_chain_complex(R, P'', S₃, e₃, r₃)",
			"based_chain_complex(R, X, S₄, e₄, r₄)",
			"based_chain_complex(R, Y, S₅, e₅, r₅)",
			"based_chain_complex(R, Z, S₆, e₆, r₆)",
			"short_exact_complexes(R, P', P, P'', i, p)",
			"∀n:num. module_homomorphism(R, complex_module(P'', n), complex_module(P, n), τ(n))",
			"∀n:num. module_homomorphism(R, complex_module(P, n), complex_module(P', n), σ(n))",
			"∀n:num. ∀z:B. z ∈ P''.terms(n) ⇒ p(n)(τ(n)(z)) = z",
			"∀n:num. ∀x:B. x ∈ P'.terms(n) ⇒ σ(n)(i(n)(x)) = x",
			"∀n:num. ∀y:B. y ∈ P.terms(n) ⇒ P.add(i(n)(σ(n)(y)), τ(n)(p(n)(y))) = y",
			"quasi_isomorphism(R, P', X, a)",
			"quasi_isomorphism(R, Y, P, b)",
			"quasi_isomorphism(R, P'', Z, c)",
			"chain_map(R, X, Y, φ)",
			"chain_map(R, Y, Z, ψ)",
			"∃h:(num → B → B). chain_homotopy(R, P', P, i, λn:num. λx:B. b(n)(φ(n)(a(n)(x))), h)",
			"∃h:(num → D → D). chain_homotopy(R, Y, Z, λn:num. λy:D. c(n)(p(n)(b(n)(y))), ψ, h)",
		},
		Conclusion: "injective_on(cohomology(«dualZ», 0), cohomology_map(«dualY», «dualPsi», 0)) ∧ " +
			"(∀n:num. " +
			"    exact_at(coboundaries(«dualX», n), " +
			"        cohomology(«dualZ», n), " +
			"        cohomology(«dualY», n), " +
			"        cohomology_map(«dualY», «dualPsi», n), " +
			"        cohomology_map(«dualX», «dualPhi», n))) ∧ " +
			"(∀n:num. " +
			"    exact_at(coboundaries(«dualZ», n + 1), " +
			"        cohomology(«dualY», n), " +
			"        cohomology(«dualX», n), " +
			"        cohomology_map(«dualX», «dualPhi», n), " +
			"        λs:set(E → C). " +
			"            inverse_on(cohomology(«dualZ», n + 1), " +
			"                cohomology_map(«dualQuotient», «dualC», n + 1), " +
			"                coconnecting_hom(«dualQuotient», " +
			"                    «dualMiddle», " +
			"                    «dualProjection», " +
			"                    «dualInclusion», " +
			"                    n, " +
			"                    cohomology_map(«dualSub», «dualA», n, s))))) ∧ " +
			"(∀n:num. " +
			"    exact_at(coboundaries(«dualY», n + 1), " +
			"        cohomology(«dualX», n), " +
			"        cohomology(«dualZ», n + 1), " +
			"        λs:set(E → C). " +
			"            inverse_on(cohomology(«dualZ», n + 1), " +
			"                cohomology_map(«dualQuotient», «dualC», n + 1), " +
			"                coconnecting_hom(«dualQuotient», " +
			"                    «dualMiddle», " +
			"                    «dualProjection», " +
			"                    «dualInclusion», " +
			"                    n, " +
			"                    cohomology_map(«dualSub», «dualA», n, s))), " +
			"        cohomology_map(«dualY», «dualPsi», n + 1)))",
		Abbrev: Abbrev{
			{Name: "dualSub", Text: "free_dual_complex(R, N, P', S₁, e₁, r₁)"},
			{Name: "dualMiddle", Text: "free_dual_complex(R, N, P, S₂, e₂, r₂)"},
			{Name: "dualQuotient", Text: "free_dual_complex(R, N, P'', S₃, e₃, r₃)"},
			{Name: "dualX", Text: "free_dual_complex(R, N, X, S₄, e₄, r₄)"},
			{Name: "dualY", Text: "free_dual_complex(R, N, Y, S₅, e₅, r₅)"},
			{Name: "dualZ", Text: "free_dual_complex(R, N, Z, S₆, e₆, r₆)"},
			{Name: "dualPhi", Text: "free_dual_map(R, N, S₄, e₄, r₅, φ)"},
			{Name: "dualPsi", Text: "free_dual_map(R, N, S₅, e₅, r₆, ψ)"},
			{Name: "dualA", Text: "free_dual_map(R, N, S₁, e₁, r₄, a)"},
			{Name: "dualC", Text: "free_dual_map(R, N, S₃, e₃, r₆, c)"},
			{Name: "dualProjection", Text: "free_dual_map(R, N, S₂, e₂, r₃, p)"},
			{Name: "dualInclusion", Text: "free_dual_map(R, N, S₁, e₁, r₂, i)"},
		},
	},
		"Dualize the top row: FreeDualSplitShortExact makes 0 → P''^∨ → P^∨ → P'^∨ → 0 short exact, "+
			"with its long exact sequence (CoLongExactMiddle, CoLongExactQuotient, CoLongExactSub, "+
			"CoconnectingHom). The vertical maps (c^∨)_*: H(Z^∨) → H(P''^∨), (b^∨)_*: H(P^∨) → H(Y^∨), "+
			"(a^∨)_*: H(X^∨) → H(P'^∨) are isomorphisms (FreeDualQuasiIsomorphism). The squares commute on "+
			"cohomology: c ∘ p ∘ b ≃ ψ transposes to b^∨ p^∨ c^∨ ≃ ψ^∨, and i ≃ b ∘ φ ∘ a to a^∨ φ^∨ b^∨ ≃ "+
			"i^∨ (FreeDualCochainMap, FreeDualMapCompose, FreeDualHomotopy, HomotopicSameCohomologyMap, "+
			"CohomologyMapCompose, CohomologyMapCongruence), so ψ^∨_* = (b^∨)_* p^∨_* (c^∨)_* and φ^∨_* = "+
			"(a^∨)_*⁻¹ i^∨_* (b^∨)_*⁻¹, while δ is by definition (c^∨)_*⁻¹ ∘ δ^top ∘ (a^∨)_*; carry each "+
			"exactness across the isomorphisms (ExactAtIsomorphism, IsomorphismInverse, InverseOnLeft). "+
			"Degree 0: p^∨_* is one-to-one on H^0 (CoLongExactStart at the dual of the top row), hence so "+
			"is ψ^∨_*, the vertical maps being isomorphisms."),
})}
