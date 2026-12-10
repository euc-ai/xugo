// universal_coefficient.go — over a field, evaluating cocycles on cycles
// identifies the cohomology of the dual of a based complex with the dual of
// its homology.
//
// An N-valued k-cochain c and a k-chain x pair by ⟨c, x⟩, the linear
// extension of c from the generators read at the coordinates of x. The
// pairing is bilinear, and the coboundary is the transpose of the boundary
// under it: ⟨δc, y⟩ = ⟨c, ∂y⟩. So cocycles pair to zero with boundaries and
// coboundaries with cycles. A cochain is determined by its pairings, and
// every linear functional on the chains is the pairing with a cochain, so
// over a field a cochain pairing to zero with every cycle is a coboundary:
// it factors through the boundary. A cocycle induces a functional on
// homology; evaluation sends a cohomology class to the functional of a
// cocycle in it, so the class of a cocycle evaluates on the class of a
// cycle to their pairing, and over a field it is an isomorphism onto the
// dual of the homology.

package free_complex_duality

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The pairing of cochains with chains
// ---------------------------------------------------------------------------

// BasedCoordinatesIn — the coordinates of a member of a degree are a
// finitely supported function on that degree's generators: they lie in the
// free module, into which the coordinates are linear.
var BasedCoordinatesIn = basedCoordinatesInThm{family.Add(registry.ProofEntry{
	Name: "BasedCoordinatesIn",
	Key:  "prop_c7adafbbde517593",
	Build: BasedChainComplex.Law(Statement{
		Binders:    "∀n:num. ∀x:B.",
		Hypotheses: []string{"x ∈ P.terms(n)"},
		Conclusion: "r(n)(x) ∈ finite_supp(R.zero, R.carrier, S(n))",
	},
		func(a *Argument, based BasedChainComplexFact[on.R], n *Expr[Nat], x *Expr[B], xIn Fact) {
			a.Show(
				"the coordinates are linear into the free module on "+
					"S(n), whose members are the finitely supported functions",
				By(
					xIn,
					module_homomorphism.HomIn,
					BasedCoordinatesHom.Read(based).At(n),
					free_module.FreeModuleRecordDef))
		}),
})}

// BasedExpandIn — the expansion of a finitely supported function on a
// degree's generators is a member of that degree: the expansion is linear
// from the free module into the degree's module.
var BasedExpandIn = basedExpandInThm{family.Add(registry.ProofEntry{
	Name: "BasedExpandIn",
	Key:  "prop_675da96b8656c204",
	Build: BasedChainComplex.Law(Statement{
		Binders:    "∀n:num. ∀v:(I → A).",
		Hypotheses: []string{"v ∈ finite_supp(R.zero, R.carrier, S(n))"},
		Conclusion: "e(n)(v) ∈ P.terms(n)",
	},
		func(a *Argument, based BasedChainComplexFact[on.R], n *Expr[Nat], v *Arrow[I, A], vIn Fact) {
			a.Show(
				"the expansion is linear from the free module on S(n) into degree n",
				By(vIn, module_homomorphism.HomIn, BasedExpandHom.Read(based).At(n)))
		}),
})}

// FreeDualPairingBilinear — the pairing of the N-valued k-cochains of the
// dual with the k-chains is bilinear. For a cochain c, ⟨c, x⟩ is the linear
// extension of c after the coordinates, linear in x; for a chain x, it pairs
// c with the coordinates of x, a member of the free module, and pairing with
// a member of the free module is linear in the function.
var FreeDualPairingBilinear = freeDualPairingBilinearThm{family.Add(registry.ProofEntry{
	Name: "FreeDualPairingBilinear",
	Key:  "prop_a2c5ba01065ee456",
	Build: BasedChainComplex.Law(Statement{
		Binders:    "∀N:module_ops(A, C). ∀k:num.",
		Hypotheses: []string{"module_on(R, N)"},
		Conclusion: "bilinear_map(R, " +
			"    complex_module(free_dual_complex(R, N, P, S, e, r), k), " +
			"    complex_module(P, k), " +
			"    N, " +
			"    «pairing»(k))",
	},
		func(
			a *Argument,
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			coefficients module.ModuleFact[on.R, on.N],
		) {
			a.Show(
				"the pairing is linear in the chain for each cochain, and in the cochain for each chain",
				Simp(Fwd(module_homomorphism.BilinearMapDef)),
				SplitConjAll(
					Case(
						"for a cochain c, ⟨c, x⟩ is the linear extension of c after the coordinates, linear in x",
						Derive(func(b *Argument) {
							b.FixAs[Fun[I, C]]("c")
							values := b.Conjuncts(
								b.Unfolded(b.Assume(), function_module.FunModuleDef),
								"c takes its values in N",
								"and vanishes off S(k)")
							composite := b.Have(
								"the linear extension of c after the coordinates is a composite of two linear maps",
								"module_homomorphism(R, "+
									"    complex_module(P, k), "+
									"    N, "+
									"    free_lift(R.zero, N.add, N.zero, N.smul, c) ∘ r(k))",
								By(
									values[0],
									coefficients,
									free_module.FreeLiftHom,
									BasedCoordinatesHom.Read(based).At(k),
									module_homomorphism.HomCompose))
							b.Show(
								"and the composite is x ↦ ⟨c, x⟩",
								By(b.Simplified(composite, Fwd(functions.ComposeApply))))
						})),
					Case(
						"for a chain x, ⟨c, x⟩ pairs c with the coordinates of x, a member of the free module",
						Derive(func(b *Argument) {
							x := b.FixAs[B]("x")
							xIn := b.Assume()
							b.Show(
								"pairing with a member of the free module on S(k) is linear on the k-cochains",
								By(
									coefficients,
									xIn,
									BasedCoordinatesIn.Read(based).At(k, x),
									free_module.FreeLiftMapHom,
									FreeDualComplexModule))
						}))))
		}),
})}

// FreeDualCoboundaryPairing — the coboundary of the dual is the transpose of
// the boundary under the pairing: ⟨δc, y⟩ = ⟨c, ∂y⟩ for every (k + 1)-chain
// y. The coboundary transposes the boundary read in coordinates, so ⟨δc, y⟩
// pairs c with that boundary at the coordinates of y, where e(k + 1) undoes
// r(k + 1).
var FreeDualCoboundaryPairing = freeDualCoboundaryPairingThm{family.Add(registry.ProofEntry{
	Name: "FreeDualCoboundaryPairing",
	Key:  "prop_d4bdb835b31b4c74",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). ∀k:num. ∀c:(I → C). ∀y:B.",
		Hypotheses: []string{
			"module_on(R, N)",
			"c ∈ free_dual_complex(R, N, P, S, e, r).terms(k)",
			"y ∈ P.terms(k + 1)",
		},
		Conclusion: "«pairing»(k + 1, free_dual_complex(R, N, P, S, e, r).d(k, c), y) = " +
			"«pairing»(k, c, P.d(k + 1, y))",
	},
		func(
			a *Argument,
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			c *Arrow[I, C],
			y *Expr[B],
			coefficients module.ModuleFact[on.R, on.N],
			cIn, yIn Fact,
		) {
			next := a.TermAs[Nat]("k + 1")
			a.Show(
				"the transpose is adjoint to the boundary in coordinates, which "+
					"at the coordinates of y is the boundary of y in coordinates",
				By(
					cIn,
					yIn,
					FreeDualComplexDef,
					BasedBoundaryInCoordinatesHom.Read(based).At(k),
					BasedExpandCoordinates.Read(based).At(next, y),
					BasedCoordinatesIn.Read(based).At(next, y),
					free_module.HomPrecomposePairing.Read(coefficients).At(
						a.TermAs[Set[I]]("S(k + 1)"),
						a.TermAs[Set[I]]("S(k)"),
						a.TermAs[Fun2[Fun[I, A], I, A]]("«boundary in coordinates»(P, e, r, k)"),
						a.TermAs[Fun[I, A]]("r(k + 1)(y)"),
						c)))
		}),
})}

// FreeDualCocyclesKillBoundaries — a cocycle of the dual pairs to zero with
// every boundary: a boundary is ∂y for a (k + 1)-chain y, and ⟨c, ∂y⟩ is
// ⟨δc, y⟩, the pairing of the zero cochain with y.
var FreeDualCocyclesKillBoundaries = freeDualCocyclesKillBoundariesThm{family.Add(registry.ProofEntry{
	Name: "FreeDualCocyclesKillBoundaries",
	Key:  "prop_cfc64b7f5cd5bdff",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). ∀k:num. ∀c:(I → C). ∀b:B.",
		Hypotheses: []string{
			"module_on(R, N)",
			"c ∈ cocycles(free_dual_complex(R, N, P, S, e, r), k)",
			"b ∈ boundaries(P, k)",
		},
		Conclusion: "«pairing»(k, c, b) = N.zero",
	},
		func(
			a *Argument,
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			c *Arrow[I, C],
			b *Expr[B],
			coefficients module.ModuleFact[on.R, on.N],
			cocycle, boundary Fact,
		) {
			P := a.TermAs[ComplexOps[A, B]]("P")
			dual := a.TermAs[ComplexOps[A, Fun[I, C]]]("free_dual_complex(R, N, P, S, e, r)")
			next := a.TermAs[Nat]("k + 1")
			y, preimage := a.ObtainAs[B](
				"b is the boundary of a (k + 1)-chain y",
				"∃y:B. y ∈ P.terms(k + 1) ∧ b = P.d(k + 1, y)",
				By(boundary, chain_complex.BoundariesDef.At(P, k), set_basic.InImage))
			closed := a.Have(
				"c is a k-cochain whose coboundary is zero",
				"c ∈ free_dual_complex(R, N, P, S, e, r).terms(k) ∧ "+
					"free_dual_complex(R, N, P, S, e, r).d(k, c) = free_dual_complex(R, N, P, S, e, r).zero",
				BySets(cocycle, cochain_complex.CocyclesDef.At(dual, k)))
			slices := a.Conjuncts(
				a.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, next)),
					module_homomorphism.BilinearMapDef),
				"in degree k + 1 the pairing is linear in the chain",
				"and linear in the cochain")
			zero := a.Have(
				"the zero cochain pairs to zero with y, the pairing being linear in the cochain",
				"«pairing»(k + 1, free_dual_complex(R, N, P, S, e, r).zero, y) = N.zero",
				By(preimage, slices[1].At(y), module_homomorphism.HomZero))
			a.Show(
				"⟨c, ∂y⟩ is ⟨δc, y⟩, the pairing of the zero cochain with y",
				By(
					based,
					coefficients,
					preimage,
					closed,
					zero,
					FreeDualCoboundaryPairing.Read(based).At(N, k, c, y)))
		}),
})}

// FreeDualCoboundariesKillCycles — a coboundary of the dual pairs to zero
// with every cycle. In degree 0 the only coboundary is the zero cochain; in
// degree m + 1 a coboundary is δb for an m-cochain b, and for a cycle z,
// ⟨δb, z⟩ is ⟨b, ∂z⟩, the pairing of b with the zero chain.
var FreeDualCoboundariesKillCycles = freeDualCoboundariesKillCyclesThm{family.Add(registry.ProofEntry{
	Name: "FreeDualCoboundariesKillCycles",
	Key:  "prop_662f4ee052ac492c",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀P:complex_ops(A, B). " +
			"∀S:(num → set(I)). " +
			"∀e:(num → (I → A) → B). " +
			"∀r:(num → B → I → A). " +
			"∀N:module_ops(A, C). " +
			"∀k:num. " +
			"∀c:(I → C). " +
			"∀z:B.",
		Hypotheses: []string{
			"based_chain_complex(R, P, S, e, r)",
			"module_on(R, N)",
			"c ∈ coboundaries(free_dual_complex(R, N, P, S, e, r), k)",
			"z ∈ cycles(P, k)",
		},
		Conclusion: "«pairing»(k, c, z) = N.zero",
	}, func(ctx *Script, headline string) *GoalStackNode {
		successor := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀P:complex_ops(A, B). " +
				"∀S:(num → set(I)). " +
				"∀e:(num → (I → A) → B). " +
				"∀r:(num → B → I → A). " +
				"∀N:module_ops(A, C). " +
				"∀m:num. " +
				"∀c:(I → C). " +
				"∀z:B.",
			Hypotheses: []string{
				"based_chain_complex(R, P, S, e, r)",
				"module_on(R, N)",
				"c ∈ coboundaries(free_dual_complex(R, N, P, S, e, r), m + 1)",
				"z ∈ cycles(P, m + 1)",
			},
			Conclusion: "«pairing»(m + 1, c, z) = N.zero",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			N *Expr[ModuleOps[A, C]],
			m *Expr[Nat],
			c *Arrow[I, C],
			z *Expr[B],
			based BasedChainComplexFact[on.R],
			coefficients module.ModuleFact[on.R, on.N],
			coboundary, cycle Fact,
		) {
			complexQ := a.Have(
				"the dual is a cochain complex",
				"cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
				By(coefficients, FreeDualCochainComplex.Read(based).At(N)))
			cochain, preimage := a.ObtainAs[Fun[I, C]](
				"c is the coboundary of an m-cochain b",
				"∃b:(I → C). "+
					"    b ∈ free_dual_complex(R, N, P, S, e, r).terms(m) ∧ "+
					"    c = free_dual_complex(R, N, P, S, e, r).d(m, b)",
				By(coboundary, cochain_complex.CoboundariesSucc.Read(complexQ).At(m), set_basic.InImage))
			kernel := a.Have(
				"the cycle z lies in the kernel of the boundary out of degree m + 1",
				"z ∈ group_kernel(P.zero, P.terms(m + 1), P.d(m + 1))",
				By(cycle, chain_complex.CyclesKernel.At(P, m)))
			slices := a.Conjuncts(
				a.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, m)),
					module_homomorphism.BilinearMapDef),
				"in degree m the pairing is linear in the chain",
				"and linear in the cochain")
			zero := a.Have(
				"b pairs to zero with the zero chain, the pairing being linear in the chain",
				"«pairing»(m, b, P.zero) = N.zero",
				By(preimage, slices[0].At(cochain), module_homomorphism.HomZero))
			a.Show(
				"⟨δb, z⟩ is ⟨b, ∂z⟩, the pairing of b with the zero chain",
				By(
					Normalized,
					based,
					coefficients,
					preimage,
					a.Unfolded(kernel, group_homomorphism.GroupKernelDef),
					zero,
					FreeDualCoboundaryPairing.Read(based).At(N, m, cochain, z)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			c *Arrow[I, C],
			z *Expr[B],
			based BasedChainComplexFact[on.R],
			coefficients module.ModuleFact[on.R, on.N],
			coboundary, cycle Fact,
		) {
			dual := a.TermAs[ComplexOps[A, Fun[I, C]]]("free_dual_complex(R, N, P, S, e, r)")
			a.Cases(a.TermAs[Bool]("k = 0"))
			a.When(
				"in degree 0 the only coboundary is the zero cochain",
				func(b *Argument, degreeZero Fact) {
					isZero := b.Have(
						"c is the zero cochain",
						"c = free_dual_complex(R, N, P, S, e, r).zero",
						By(degreeZero, coboundary, cochain_complex.CoboundariesDef.At(dual, k), set_basic.InSing))
					slices := b.Conjuncts(
						b.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, k)),
							module_homomorphism.BilinearMapDef),
						"in degree k the pairing is linear in the chain",
						"and linear in the cochain")
					chain := b.Have(
						"z is a k-chain",
						"z ∈ P.terms(k)",
						BySets(cycle, chain_complex.CyclesSubsetTerms.At(P, k)))
					b.Show(
						"the zero cochain pairs to zero with the k-chain z, the pairing being linear in the cochain",
						By(isZero, chain, slices[1].At(z), module_homomorphism.HomZero))
				})
			a.Otherwise(
				"in degree m + 1 the coboundary of an m-cochain pairs to zero with the cycle",
				func(b *Argument, positive Fact) {
					m, predecessor := b.ObtainAs[Nat](
						"k is the successor of some m",
						"∃m:num. k = m + 1",
						By(positive, nat_arith.NonzeroIsSucc))
					b.Show(
						"so the degree m + 1 case applies",
						By(
							Normalized,
							based,
							coefficients,
							predecessor,
							coboundary,
							cycle,
							At(successor, R, P, S, e, r, N, m, c, z)))
				})
		})
	}),
})}

// FreeDualPairingDetermines — a cochain of the dual is determined by its
// pairings with the chains: at a generator s it is its pairing with the
// expansion of δ_s, whose coordinates are δ_s, and off the generators it
// vanishes.
var FreeDualPairingDetermines = freeDualPairingDeterminesThm{family.Add(registry.ProofEntry{
	Name: "FreeDualPairingDetermines",
	Key:  "prop_1f99526a171ee386",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). ∀k:num. ∀c d:(I → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"c ∈ free_dual_complex(R, N, P, S, e, r).terms(k)",
			"d ∈ free_dual_complex(R, N, P, S, e, r).terms(k)",
			"∀x:B. x ∈ P.terms(k) ⇒ «pairing»(k, c, x) = «pairing»(k, d, x)",
		},
		Conclusion: "c = d",
	},
		func(
			a *Argument,
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			c, d *Arrow[I, C],
			coefficients module.ModuleFact[on.R, on.N],
			cIn, dIn, agree Fact,
		) {
			ring := module.RingOn.Read(coefficients)
			generators := a.TermAs[Set[I]]("S(k)")
			cParts := a.Conjuncts(
				a.Simplified(cIn, Fwd(FreeDualComplexDef), Fwd(function_module.FunModuleDef)),
				"c takes its values in N",
				"and vanishes off S(k)")
			dParts := a.Conjuncts(
				a.Simplified(dIn, Fwd(FreeDualComplexDef), Fwd(function_module.FunModuleDef)),
				"d takes its values in N",
				"and vanishes off S(k)")
			pointwise := a.Have(
				"c and d agree at every point",
				"∀s:I. c(s) = d(s)",
				Derive(func(b *Argument) {
					s := b.FixAs[I]("s")
					b.Cases(b.TermAs[Bool]("s ∈ S(k)"))
					b.When(
						"at a generator s both are their pairings with the expansion of δ_s, whose coordinates are δ_s",
						func(f *Argument, sIn Fact) {
							delta := f.TermAs[Fun[I, A]]("delta_at(R.zero, R.one, s)")
							free := f.Have(
								"δ_s lies in the free module on S(k)",
								"delta_at(R.zero, R.one, s) ∈ finite_supp(R.zero, R.carrier, S(k))",
								By(sIn, free_module.DeltaAtIn.Read(ring).At(generators, s)))
							f.Show(
								"c(s) = ⟨c, e(k)(δ_s)⟩ = ⟨d, e(k)(δ_s)⟩ = d(s)",
								By(
									sIn,
									free,
									cParts[0],
									dParts[0],
									BasedExpandIn.Read(based).At(k, delta),
									BasedCoordinatesExpand.Read(based).At(k, delta),
									agree.At(f.TermAs[B]("e(k)(delta_at(R.zero, R.one, s))")),
									free_module.FreeLiftDelta.Read(coefficients).At(generators, c, s),
									free_module.FreeLiftDelta.Read(coefficients).At(generators, d, s)))
						})
					b.Otherwise(
						"off the generators both vanish",
						func(f *Argument, sOut Fact) {
							f.Show(
								"cochains vanish off the generators",
								By(Normalized, sOut, cParts[1].At(s), dParts[1].At(s)))
						})
				}))
			a.Show(
				"functions that agree at every point are equal",
				By(pointwise))
		}),
})}

// FreeDualPairingRepresents — every linear functional f on the k-chains is
// the pairing with a k-cochain of the dual, the one taking the value
// f(e(k)(δ_s)) at each generator s and N.zero elsewhere: the linear
// extension of that cochain and f after the expansion are linear maps out
// of the free module on S(k) that agree on its generators, so they agree at
// the coordinates of every k-chain x, where f after the expansion is f(x).
var FreeDualPairingRepresents = freeDualPairingRepresentsThm{family.Add(registry.ProofEntry{
	Name: "FreeDualPairingRepresents",
	Key:  "prop_d4a73558a6c75010",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). ∀k:num. ∀f:(B → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"module_homomorphism(R, complex_module(P, k), N, f)",
		},
		Conclusion: "«cochain» ∈ free_dual_complex(R, N, P, S, e, r).terms(k) ∧ " +
			"(∀x:B. x ∈ P.terms(k) ⇒ «pairing»(k, «cochain», x) = f(x))",
		Abbrev: Abbrev{
			{Name: "cochain", Text: "λs:I. COND(s ∈ S(k), f(e(k)(delta_at(R.zero, R.one, s))), N.zero)"},
		},
	},
		func(
			a *Argument,
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			f *Arrow[B, C],
			coefficients module.ModuleFact[on.R, on.N],
			linear Fact,
		) {
			ring := module.RingOn.Read(coefficients)
			generators := a.TermAs[Set[I]]("S(k)")
			cochain := a.TermAs[Fun[I, C]]("«cochain»")
			expansions := a.Have(
				"the expansion of each generator is a k-chain",
				"∀s:I. s ∈ S(k) ⇒ e(k)(delta_at(R.zero, R.one, s)) ∈ P.terms(k)",
				Derive(func(b *Argument) {
					s := b.FixAs[I]("s")
					sIn := b.Assume()
					b.Show(
						"δ_s lies in the free module on S(k), which the expansion carries into degree k",
						By(
							sIn,
							free_module.DeltaAtIn.Read(ring).At(generators, s),
							BasedExpandIn.Read(based).At(k, b.TermAs[Fun[I, A]]("delta_at(R.zero, R.one, s)"))))
				}))
			values := a.Have(
				"the cochain takes its values in N: f's values at the generators, N.zero elsewhere",
				"∀s:I. «cochain»(s) ∈ N.carrier",
				By(
					expansions,
					linear,
					module_homomorphism.HomIn,
					group.OneIn.Read(module.AddGroupOn.Read(coefficients))))
			a.Show(
				"the cochain vanishes off the generators, and its pairing is f",
				SplitConjAll(
					Case(
						"the values of f at the generators, extended by zero, form a k-cochain",
						Simp(Fwd(FreeDualComplexDef), Fwd(function_module.FunModuleDef)),
						By(values)),
					Case(
						"two linear maps out of the free module on S(k) that "+
							"agree on its generators agree at the coordinates of x",
						Derive(func(b *Argument) {
							x := b.FixAs[B]("x")
							xIn := b.Assume()
							lift := b.Have(
								"the linear extension of the cochain is linear on the free module on S(k)",
								"module_homomorphism(R, "+
									"    free_module_record(R, S(k)), "+
									"    N, "+
									"    free_lift(R.zero, N.add, N.zero, N.smul, «cochain»))",
								By(values, coefficients, free_module.FreeLiftHom))
							through := b.Simplified(
								b.Have(
									"f after the expansion is linear on the free module on S(k)",
									"module_homomorphism(R, free_module_record(R, S(k)), N, f ∘ e(k))",
									By(linear, BasedExpandHom.Read(based).At(k), module_homomorphism.HomCompose)),
								Fwd(functions.ComposeApply))
							onGenerators := b.Have(
								"at the generator δ_s the linear extension takes the cochain's value, f(e(k)(δ_s))",
								Statement{
									Binders:    "∀s:I.",
									Hypotheses: []string{"s ∈ S(k)"},
									Conclusion: "free_lift(R.zero, N.add, N.zero, N.smul, «cochain», delta_at(R.zero, R.one, s)) = " +
										"f(e(k)(delta_at(R.zero, R.one, s)))",
								},
								Derive(func(g *Argument) {
									s := g.FixAs[I]("s")
									sIn := g.Assume()
									g.Show(
										"the linear extension takes each generator to the value there",
										By(sIn, values, free_module.FreeLiftDelta.Read(coefficients).At(generators, cochain, s)))
								}))
							b.Show(
								"the two agree at the coordinates of x, and e(k) undoes r(k) on x",
								By(
									xIn,
									lift,
									through,
									onGenerators,
									BasedCoordinatesIn.Read(based).At(k, x),
									BasedExpandCoordinates.Read(based).At(k, x),
									free_module.FreeLiftUnique.Read(coefficients).At(
										generators,
										b.TermAs[Fun[Fun[I, A], C]]("free_lift(R.zero, N.add, N.zero, N.smul, «cochain»)"),
										b.TermAs[Fun[Fun[I, A], C]]("λv:(I → A). f(e(k)(v))"),
										b.TermAs[Fun[I, A]]("r(k)(x)"))))
						}))))
		}),
})}

// FreeDualCocycleDescends — pairing with a cocycle of the dual descends to
// a linear functional on homology, taking the class of a cycle z to ⟨c, z⟩:
// on the cycles the pairing is linear, and it kills the boundaries.
var FreeDualCocycleDescends = freeDualCocycleDescendsThm{family.Add(registry.ProofEntry{
	Name: "FreeDualCocycleDescends",
	Key:  "prop_99667af889c42a43",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). ∀k:num. ∀c:(I → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"c ∈ cocycles(free_dual_complex(R, N, P, S, e, r), k)",
		},
		Conclusion: "module_homomorphism(R, homology_module(P, k), N, induced_map(«pairing»(k, c))) ∧ " +
			"(∀z:B. " +
			"    z ∈ cycles(P, k) ⇒ " +
			"    induced_map(«pairing»(k, c), left_coset(P.add, z, boundaries(P, k))) = «pairing»(k, c, z))",
	},
		func(
			a *Argument,
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			c *Arrow[I, C],
			coefficients module.ModuleFact[on.R, on.N],
			cocycle Fact,
		) {
			R := a.TermAs[RingOps[A]]("R")
			P := a.TermAs[ComplexOps[A, B]]("P")
			dual := a.TermAs[ComplexOps[A, Fun[I, C]]]("free_dual_complex(R, N, P, S, e, r)")
			chain := BasedComplexChain.Read(based)
			cochain := a.Have(
				"c is a k-cochain",
				"c ∈ free_dual_complex(R, N, P, S, e, r).terms(k)",
				BySets(cocycle, cochain_complex.CocyclesDef.At(dual, k)))
			slices := a.Conjuncts(
				a.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, k)),
					module_homomorphism.BilinearMapDef),
				"in degree k the pairing is linear in the chain",
				"and linear in the cochain")
			onCycles := a.Have(
				"pairing with c is linear on the cycles",
				"module_homomorphism(R, restrict_module(complex_module(P, k), cycles(P, k)), N, «pairing»(k, c))",
				By(
					cochain,
					slices[0].At(c),
					chain_complex.CyclesSubmodule.Read(chain).At(k),
					module_homomorphism.HomRestrictSource))
			killed := a.Have(
				"and kills the boundaries, with which the cocycle c pairs to zero",
				"boundaries(P, k) ⊆ "+
					"group_kernel(N.zero, "+
					"    restrict_module(complex_module(P, k), cycles(P, k)).carrier, "+
					"    «pairing»(k, c))",
				Simp(
					Fwd(set_basic.SubsetDef),
					Fwd(group_homomorphism.GroupKernelDef),
					Fwd(module_record.RestrictModuleDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[B]("x")
					xIn := b.Assume()
					b.Show(
						"a boundary is a cycle, and c pairs to zero with it",
						By(
							xIn,
							coefficients,
							cocycle,
							chain_complex.BoundariesSubsetCycles.Read(chain).At(k),
							set_basic.SubsetDef,
							FreeDualCocyclesKillBoundaries.Read(based).At(N, k, c, x)))
				}))
			descends := a.Conjuncts(
				GroupPremises(
					chain_complex.BoundariesSubmoduleOfCycles.Read(chain).At(k),
					onCycles,
					killed,
					module_homomorphism.InducedMapHom.At(
						R,
						a.TermAs[ModuleOps[A, B]]("restrict_module(complex_module(P, k), cycles(P, k))"),
						N,
						a.TermAs[Set[B]]("boundaries(P, k)"),
						a.TermAs[Fun[B, C]]("«pairing»(k, c)"))),
				"pairing with c descends to the quotient of the cycles by the boundaries",
				"taking the class of a cycle z to ⟨c, z⟩")
			a.Show(
				"that quotient is the homology, and a class of the cycles is a coset under P's addition",
				By(
					descends[0],
					descends[1],
					chain_complex.HomologyModuleDef.At(P, k),
					module_record.RestrictModuleDef))
		}),
})}

// FreeDualKillingCyclesIsCoboundary — over a field, a cochain of the dual
// that pairs to zero with every cycle is a coboundary. In degree 0 every
// chain is a cycle, so the cochain pairs as the zero cochain does and is
// zero. In degree m + 1, pairing with it is a linear functional on the
// (m + 1)-chains that kills the cycles, the kernel of the boundary; over a
// field it factors through the boundary as ψ ∘ ∂, ψ is the pairing with an
// m-cochain b, and δb pairs with every (m + 1)-chain as the cochain does,
// so equals it.
var FreeDualKillingCyclesIsCoboundary = freeDualKillingCyclesIsCoboundaryThm{family.Add(registry.ProofEntry{
	Name: "FreeDualKillingCyclesIsCoboundary",
	Key:  "prop_899360ea53dc223f",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀P:complex_ops(A, B). " +
			"∀S:(num → set(I)). " +
			"∀e:(num → (I → A) → B). " +
			"∀r:(num → B → I → A). " +
			"∀N:module_ops(A, C). " +
			"∀inv:(A → A). " +
			"∀k:num. " +
			"∀c:(I → C).",
		Hypotheses: []string{
			"based_chain_complex(R, P, S, e, r)",
			"ring_subfield(R, inv, R.carrier)",
			"module_on(R, N)",
			"c ∈ free_dual_complex(R, N, P, S, e, r).terms(k)",
			"∀z:B. z ∈ cycles(P, k) ⇒ «pairing»(k, c, z) = N.zero",
		},
		Conclusion: "c ∈ coboundaries(free_dual_complex(R, N, P, S, e, r), k)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		successor := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀P:complex_ops(A, B). " +
				"∀S:(num → set(I)). " +
				"∀e:(num → (I → A) → B). " +
				"∀r:(num → B → I → A). " +
				"∀N:module_ops(A, C). " +
				"∀inv:(A → A). " +
				"∀m:num. " +
				"∀c:(I → C).",
			Hypotheses: []string{
				"based_chain_complex(R, P, S, e, r)",
				"ring_subfield(R, inv, R.carrier)",
				"module_on(R, N)",
				"c ∈ free_dual_complex(R, N, P, S, e, r).terms(m + 1)",
				"∀z:B. z ∈ cycles(P, m + 1) ⇒ «pairing»(m + 1, c, z) = N.zero",
			},
			Conclusion: "c ∈ coboundaries(free_dual_complex(R, N, P, S, e, r), m + 1)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			N *Expr[ModuleOps[A, C]],
			inv *Arrow[A, A],
			m *Expr[Nat],
			c *Arrow[I, C],
			based BasedChainComplexFact[on.R],
			field Fact,
			coefficients module.ModuleFact[on.R, on.N],
			cIn, vanish Fact,
		) {
			chain := BasedComplexChain.Read(based)
			next := a.TermAs[Nat]("m + 1")
			boundaryLinear := a.Have(
				"the boundary out of degree m + 1 is linear",
				"module_homomorphism(R, complex_module(P, m + 1), complex_module(P, m), P.d(m + 1))",
				By(chain_complex.ComplexBoundaryHom.Read(chain).At(m)))
			complexQ := a.Have(
				"the dual is a cochain complex",
				"cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
				By(coefficients, FreeDualCochainComplex.Read(based).At(N)))
			slices := a.Conjuncts(
				a.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, next)),
					module_homomorphism.BilinearMapDef),
				"in degree m + 1 the pairing is linear in the chain",
				"and linear in the cochain")
			killed := a.Have(
				"pairing with c kills the kernel of the boundary out of degree m + 1, the cycles",
				"group_kernel(complex_module(P, m).zero, complex_module(P, m + 1).carrier, P.d(m + 1)) ⊆ "+
					"group_kernel(N.zero, complex_module(P, m + 1).carrier, «pairing»(m + 1, c))",
				Simp(
					Fwd(set_basic.SubsetDef),
					Fwd(group_homomorphism.GroupKernelDef),
					Fwd(chain_complex.ComplexModuleDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[B]("x")
					inKernel := b.Assume()
					b.Show(
						"x is a cycle, with which c pairs to zero",
						By(inKernel, vanish.At(x), chain_complex.CyclesKernel.At(P, m), group_homomorphism.GroupKernelDef))
				}))
			ψ, factored := a.ObtainAs[Fun[B, C]](
				"over the field, pairing with c factors through the boundary as ψ ∘ ∂",
				"∃ψ:(B → C). "+
					"    module_homomorphism(R, complex_module(P, m), N, ψ) ∧ "+
					"    (∀x:B. x ∈ complex_module(P, m + 1).carrier ⇒ ψ(P.d(m + 1, x)) = «pairing»(m + 1, c, x))",
				By(
					field,
					killed,
					boundaryLinear,
					GroupPremises(cIn, slices[0].At(c)),
					free_module.HomFactorsThroughKernel))
			ψParts := a.Conjuncts(
				factored,
				"ψ is linear on the m-chains",
				"ψ after the boundary is the pairing with c")
			cochain, dual := a.ObtainAs[Fun[I, C]](
				"ψ is the pairing with an m-cochain b",
				"∃b:(I → C). "+
					"    b ∈ free_dual_complex(R, N, P, S, e, r).terms(m) ∧ "+
					"    (∀x:B. x ∈ P.terms(m) ⇒ «pairing»(m, b, x) = ψ(x))",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Fun[I, C]]("λs:I. COND(s ∈ S(m), ψ(e(m)(delta_at(R.zero, R.one, s))), N.zero)"))
					b.Show(
						"the values of ψ at the generators, extended by zero, form that cochain",
						By(coefficients, ψParts[0], FreeDualPairingRepresents.Read(based).At(N, m, ψ)))
				}))
			bParts := a.Conjuncts(
				dual,
				"b is an m-cochain",
				"pairing with b is ψ")
			transposed := a.Have(
				"δb pairs with every (m + 1)-chain as c does",
				Statement{
					Binders:    "∀y:B.",
					Hypotheses: []string{"y ∈ P.terms(m + 1)"},
					Conclusion: "«pairing»(m + 1, free_dual_complex(R, N, P, S, e, r).d(m, b), y) = " +
						"«pairing»(m + 1, c, y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[B]("y")
					yIn := b.Assume()
					boundary := b.TermAs[B]("P.d(m + 1, y)")
					boundaryIn := b.Have(
						"the boundary of y is an m-chain",
						"P.d(m + 1, y) ∈ P.terms(m)",
						By(
							yIn,
							module_homomorphism.HomIn.Read(boundaryLinear).AsFact().At(y),
							chain_complex.ComplexModuleDef))
					b.Show(
						"⟨δb, y⟩ = ⟨b, ∂y⟩ = ψ(∂y) = ⟨c, y⟩",
						By(
							based,
							coefficients,
							yIn,
							boundaryIn,
							bParts[0],
							bParts[1].At(boundary),
							ψParts[1].At(y),
							chain_complex.ComplexModuleDef,
							FreeDualCoboundaryPairing.Read(based).At(N, m, cochain, y)))
				}))
			equal := a.Have(
				"so δb = c, two (m + 1)-cochains with the same pairings",
				"free_dual_complex(R, N, P, S, e, r).d(m, b) = c",
				By(
					coefficients,
					transposed,
					cIn,
					bParts[0],
					cochain_complex.CochainCoboundaryIn.Read(complexQ).At(m, cochain),
					FreeDualPairingDetermines.Read(based).At(N,
						next,
						a.TermAs[Fun[I, C]]("free_dual_complex(R, N, P, S, e, r).d(m, b)"),
						c)))
			a.Show(
				"c is the coboundary of the m-cochain b",
				Simp(Fwd(cochain_complex.CoboundariesSucc.Read(complexQ)), Fwd(set_basic.InImage)),
				Derive(func(b *Argument) {
					b.Take(cochain)
					b.Show(
						"b is an m-cochain with coboundary c",
						By(equal, bParts[0]))
				}))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			N *Expr[ModuleOps[A, C]],
			inv *Arrow[A, A],
			k *Expr[Nat],
			c *Arrow[I, C],
			based BasedChainComplexFact[on.R],
			field Fact,
			coefficients module.ModuleFact[on.R, on.N],
			cIn, vanish Fact,
		) {
			dual := a.TermAs[ComplexOps[A, Fun[I, C]]]("free_dual_complex(R, N, P, S, e, r)")
			a.Cases(a.TermAs[Bool]("k = 0"))
			a.When(
				"in degree 0 every chain is a cycle, so c pairs as the zero cochain does and is zero",
				func(b *Argument, degreeZero Fact) {
					slices := b.Conjuncts(
						b.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, k)),
							module_homomorphism.BilinearMapDef),
						"in degree k the pairing is linear in the chain",
						"and linear in the cochain")
					alike := b.Have(
						"c pairs with every 0-chain, a cycle, as the zero cochain does",
						Statement{
							Binders:    "∀x:B.",
							Hypotheses: []string{"x ∈ P.terms(k)"},
							Conclusion: "«pairing»(k, c, x) = «pairing»(k, free_dual_complex(R, N, P, S, e, r).zero, x)",
						},
						Derive(func(f *Argument) {
							x := f.FixAs[B]("x")
							xIn := f.Assume()
							f.Show(
								"in degree 0 the chain x is a cycle, and the zero cochain pairs to zero",
								By(
									xIn,
									degreeZero,
									vanish.At(x),
									chain_complex.CyclesZero.At(P),
									slices[1].At(x),
									module_homomorphism.HomZero))
						}))
					zeroIn := b.Have(
						"the zero cochain is a k-cochain",
						"free_dual_complex(R, N, P, S, e, r).zero ∈ free_dual_complex(R, N, P, S, e, r).terms(k)",
						Simp(Fwd(FreeDualComplexDef), Fwd(function_module.FunModuleDef), Fwd(function_module.FunZeroDef)),
						By(group.OneIn.Read(module.AddGroupOn.Read(coefficients))))
					isZero := b.Have(
						"so c is the zero cochain",
						"c = free_dual_complex(R, N, P, S, e, r).zero",
						By(
							coefficients,
							cIn,
							alike,
							zeroIn,
							FreeDualPairingDetermines.Read(based).At(N,
								k,
								c,
								b.TermAs[Fun[I, C]]("free_dual_complex(R, N, P, S, e, r).zero"))))
					b.Show(
						"the zero cochain is the coboundary in degree 0",
						By(isZero, degreeZero, cochain_complex.CoboundariesDef.At(dual, k), set_basic.InSing))
				})
			a.Otherwise(
				"in degree m + 1 the factorization through the boundary applies",
				func(b *Argument, positive Fact) {
					m, predecessor := b.ObtainAs[Nat](
						"k is the successor of some m",
						"∃m:num. k = m + 1",
						By(positive, nat_arith.NonzeroIsSucc))
					b.Show(
						"so the degree m + 1 case applies",
						By(
							Normalized,
							based,
							field,
							coefficients,
							predecessor,
							cIn,
							vanish,
							At(successor, R, P, S, e, r, N, inv, m, c)))
				})
		})
	}),
})}

// ---------------------------------------------------------------------------
// Evaluation and the universal coefficient theorem
// ---------------------------------------------------------------------------

// FreeDualEvaluationDef — `free_dual_evaluation(R, N, P, r, k)`: evaluating
// cohomology classes of the dual in degree k on homology classes. A cocycle
// c gives the functional on homology that pairing with c induces, N.zero
// off the homology classes, and the evaluation is the map this induces on
// cohomology classes: a class s goes to the functional of a cocycle in s.
var FreeDualEvaluationDef = freeDualEvaluationDefThm{family.Define(registry.DefEntry{
	Name:  "FreeDualEvaluationDef",
	Key:   "prop_f73c3546bf6cd71",
	Const: "free_dual_evaluation",
	Type: "ring_ops(A) → " +
		"module_ops(A, C) → " +
		"complex_ops(A, B) → " +
		"(num → B → I → A) → " +
		"num → " +
		"set(I → C) → " +
		"set(B) → " +
		"C",
	Equations: []string{
		"∀R:ring_ops(A). ∀N:module_ops(A, C). ∀P:complex_ops(A, B). ∀r:(num → B → I → A). ∀k:num. " +
			"    free_dual_evaluation(R, N, P, r, k) = " +
			"    induced_map(λc:(I → C). λt:set(B). " +
			"            COND(t ∈ homology_module(P, k).carrier, induced_map(«pairing»(k, c), t), N.zero))",
	},
	Reading: "Both induced maps read a chosen member: the evaluation of a class s at a " +
		"homology class t pairs a member of s with a member of t. The choices do not matter where s " +
		"is a cohomology class, its members cocycles, and t a homology class, its members cycles; " +
		"off the homology classes the value is N.zero, so the evaluation of a class lies in hom_set.",
})}

// FreeDualUniversalCoefficient — over a field, evaluation identifies the
// cohomology of the dual of a based complex, with coefficients in a vector
// space N, with the N-valued linear functionals on its homology. The
// functional of a cocycle — the functional pairing with it induces on
// homology — is linear in the cocycle. Every functional φ on homology is
// one: φ after the projection of the cycles onto the homology extends over
// the field to the chains, the extension is the pairing with a cochain, and
// that cochain is a cocycle, its coboundary pairing with a chain y as the
// extension does with ∂y, a boundary, which φ sends to zero. The cocycles
// with zero functional are the coboundaries: such a cocycle pairs to zero
// with every cycle, and over a field it is then a coboundary, while a
// coboundary pairs to zero with every cycle. So the map the functional
// induces on cohomology, the evaluation, is an isomorphism.
var FreeDualUniversalCoefficient = freeDualUniversalCoefficientThm{family.Add(registry.ProofEntry{
	Name: "FreeDualUniversalCoefficient",
	Key:  "prop_7242cbe2e0b85cb1",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀P:complex_ops(A, B). " +
			"∀S:(num → set(I)). " +
			"∀e:(num → (I → A) → B). " +
			"∀r:(num → B → I → A). " +
			"∀N:module_ops(A, C). " +
			"∀inv:(A → A). " +
			"∀k:num.",
		Hypotheses: []string{
			"based_chain_complex(R, P, S, e, r)",
			"ring_subfield(R, inv, R.carrier)",
			"module_on(R, N)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(free_dual_complex(R, N, P, S, e, r), k), " +
			"    hom_module(R, homology_module(P, k), N), " +
			"    free_dual_evaluation(R, N, P, r, k))",
		Abbrev: Abbrev{
			{
				Name: "functional",
				Text: "λc:(I → C). λt:set(B). " +
					"    COND(t ∈ homology_module(P, k).carrier, induced_map(«pairing»(k, c), t), N.zero)",
			},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		linear := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀P:complex_ops(A, B). " +
				"∀S:(num → set(I)). " +
				"∀e:(num → (I → A) → B). " +
				"∀r:(num → B → I → A). " +
				"∀N:module_ops(A, C). " +
				"∀k:num.",
			Hypotheses: []string{
				"based_chain_complex(R, P, S, e, r)",
				"module_on(R, N)",
			},
			Conclusion: "module_homomorphism(R, " +
				"    restrict_module(complex_module(free_dual_complex(R, N, P, S, e, r), k), " +
				"        cocycles(free_dual_complex(R, N, P, S, e, r), k)), " +
				"    hom_module(R, homology_module(P, k), N), " +
				"    «functional»)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			based BasedChainComplexFact[on.R],
			coefficients module.ModuleFact[on.R, on.N],
		) {
			chain := BasedComplexChain.Read(based)
			homology := a.TermAs[ModuleOps[A, Set[B]]]("homology_module(P, k)")
			cocycleModule := a.TermAs[ModuleOps[A, Fun[I, C]]](
				"restrict_module(complex_module(free_dual_complex(R, N, P, S, e, r), k), " +
					"    cocycles(free_dual_complex(R, N, P, S, e, r), k))")
			complexQ := a.Have(
				"the dual is a cochain complex",
				"cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
				By(coefficients, FreeDualCochainComplex.Read(based).At(N)))
			cocycles := cochain_complex.CocyclesSubmodule.Read(complexQ).At(k)
			slices := a.Conjuncts(
				a.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, k)),
					module_homomorphism.BilinearMapDef),
				"in degree k the pairing is linear in the chain",
				"and linear in the cochain")
			atClass := a.Have(
				"at a homology class t the value is linear in the "+
					"cocycle: it pairs the cocycle with the member picked in t",
				Statement{
					Binders:    "∀t:set(B).",
					Hypotheses: []string{"t ∈ homology_module(P, k).carrier"},
					Conclusion: "module_homomorphism(R, " +
						"    restrict_module(complex_module(free_dual_complex(R, N, P, S, e, r), k), " +
						"        cocycles(free_dual_complex(R, N, P, S, e, r), k)), " +
						"    N, " +
						"    λc:(I → C). induced_map(«pairing»(k, c), t))",
				},
				Derive(func(b *Argument) {
					t := b.FixAs[Set[B]]("t")
					tIn := b.Assume()
					picked := b.TermAs[B]("εz:B. z ∈ t")
					class := b.Have(
						"t is a homology class",
						"t ∈ homology(P, k)",
						By(tIn, chain_complex.HomologyClassCarrier.At(P, k)))
					member := b.Have(
						"t has a member, so the choice picks one",
						"(εz:B. z ∈ t) ∈ t",
						By(HilbertDenoted, class, chain_complex.HomologyClassRepresentative.Read(chain).At(k, t)))
					chosen := b.Have(
						"the member picked in t is a cycle, so a k-chain",
						"(εz:B. z ∈ t) ∈ P.terms(k)",
						By(
							class,
							member,
							chain_complex.HomologyClassOfMember.Read(chain).At(k, t, picked),
							chain_complex.CyclesSubsetTerms.At(P, k),
							set_basic.SubsetDef))
					b.Show(
						"the value at t is the pairing with that member, linear in the cochain, on the cocycles too",
						Simp(Fwd(equivalence.InducedMapDef)),
						By(chosen, slices[1].At(picked), cocycles, module_homomorphism.HomRestrictSource))
				}))
			padded := a.Have(
				"so the functional, those values on the classes and N.zero "+
					"elsewhere, is linear into the functions on the classes",
				"module_homomorphism(R, "+
					"    restrict_module(complex_module(free_dual_complex(R, N, P, S, e, r), k), "+
					"        cocycles(free_dual_complex(R, N, P, S, e, r), k)), "+
					"    function_module(N, homology_module(P, k).carrier), "+
					"    «functional»)",
				By(
					coefficients,
					atClass,
					cochain_complex.CochainModules.Read(complexQ).At(k),
					cocycles,
					submodule.SubmoduleModuleOn,
					function_module.PaddedFamilyHom.At(
						R,
						cocycleModule,
						N,
						a.TermAs[Set[Set[B]]]("homology_module(P, k).carrier"),
						a.TermAs[Fun2[Set[B], Fun[I, C], C]]("λt:set(B). λc:(I → C). induced_map(«pairing»(k, c), t)"))))
			into := a.Have(
				"the functional of a cocycle is a linear functional on homology, N.zero off the classes",
				Statement{
					Binders:    "∀c:(I → C).",
					Hypotheses: []string{"c ∈ cocycles(free_dual_complex(R, N, P, S, e, r), k)"},
					Conclusion: "«functional»(c) ∈ hom_set(R, homology_module(P, k), N)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Fun[I, C]]("c")
					cocycle := b.Assume()
					descends := b.Conjuncts(
						GroupPremises(coefficients, cocycle, FreeDualCocycleDescends.Read(based).At(N, k, c)),
						"pairing with c induces a linear functional on homology",
						"taking the class of a cycle z to ⟨c, z⟩")
					functional := b.TermAs[Fun[Set[B], C]]("«functional»(c)")
					agrees := b.Have(
						"the functional of c is linear on homology: it agrees "+
							"there with the functional pairing with c induces",
						"module_homomorphism(R, homology_module(P, k), N, «functional»(c))",
						By(
							descends[0],
							module_homomorphism.HomCongruence.At(
								R,
								homology,
								N,
								b.TermAs[Fun[Set[B], C]]("induced_map(«pairing»(k, c))"),
								functional)))
					b.Show(
						"and it is N.zero off the homology classes",
						By(agrees, hom_module.InHomSet.At(R, homology, N, functional)))
				}))
			dualModule := a.Simplified(
				GroupPremises(
					chain_complex.HomologyModuleOn.Read(chain).At(k),
					coefficients,
					hom_module.HomSetModuleOn.At(R, homology, N)),
				Fwd(hom_module.HomModuleDef))
			a.Show(
				"a linear map into the functions on the classes whose "+
					"values are linear functionals is linear into the dual",
				Simp(Fwd(module_homomorphism.ModuleHomomorphismDef), Fwd(hom_module.HomModuleDef)),
				By(
					into,
					dualModule,
					module_record.RestrictModuleDef,
					a.Unfolded(padded, module_homomorphism.ModuleHomomorphismDef)))
		})
		realize := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀P:complex_ops(A, B). " +
				"∀S:(num → set(I)). " +
				"∀e:(num → (I → A) → B). " +
				"∀r:(num → B → I → A). " +
				"∀N:module_ops(A, C). " +
				"∀inv:(A → A). " +
				"∀k:num. " +
				"∀φ:(set(B) → C).",
			Hypotheses: []string{
				"based_chain_complex(R, P, S, e, r)",
				"ring_subfield(R, inv, R.carrier)",
				"module_on(R, N)",
				"φ ∈ hom_set(R, homology_module(P, k), N)",
			},
			Conclusion: "φ ∈ image(«functional», cocycles(free_dual_complex(R, N, P, S, e, r), k))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			N *Expr[ModuleOps[A, C]],
			inv *Arrow[A, A],
			k *Expr[Nat],
			φ *Arrow[Set[B], C],
			based BasedChainComplexFact[on.R],
			field Fact,
			coefficients module.ModuleFact[on.R, on.N],
			φIn Fact,
		) {
			chain := BasedComplexChain.Read(based)
			dual := a.TermAs[ComplexOps[A, Fun[I, C]]]("free_dual_complex(R, N, P, S, e, r)")
			cycleModule := a.TermAs[ModuleOps[A, B]]("restrict_module(complex_module(P, k), cycles(P, k))")
			boundaries := a.TermAs[Set[B]]("boundaries(P, k)")
			next := a.TermAs[Nat]("k + 1")
			complexQ := a.Have(
				"the dual is a cochain complex",
				"cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
				By(coefficients, FreeDualCochainComplex.Read(based).At(N)))
			φParts := a.Conjuncts(
				a.Unfolded(φIn, hom_module.HomSetDef),
				"φ is linear on the homology",
				"and N.zero off the homology classes")
			chains := chain_complex.ComplexModules.Read(chain).At(k)
			cyclesSub := chain_complex.CyclesSubmodule.Read(chain).At(k)
			cyclesModule := a.Have(
				"the cycles form a module",
				"module_on(R, restrict_module(complex_module(P, k), cycles(P, k)))",
				By(chains, cyclesSub, submodule.SubmoduleModuleOn))
			boundariesSub := chain_complex.BoundariesSubmoduleOfCycles.Read(chain).At(k)
			projects := a.Have(
				"the projection of the cycles onto the homology is linear",
				"module_homomorphism(R, "+
					"    restrict_module(complex_module(P, k), cycles(P, k)), "+
					"    homology_module(P, k), "+
					"    coset_map(P.add, boundaries(P, k)))",
				By(
					cyclesModule,
					boundariesSub,
					module_homomorphism.ProjectionHom.At(R, cycleModule, boundaries),
					chain_complex.HomologyModuleDef.At(P, k),
					module_record.RestrictModuleDef))
			onCycles := a.Simplified(
				a.Have(
					"so φ after the projection is a linear functional on the cycles, w ↦ φ of the class of w",
					"module_homomorphism(R, "+
						"    restrict_module(complex_module(P, k), cycles(P, k)), "+
						"    N, "+
						"    φ ∘ coset_map(P.add, boundaries(P, k)))",
					By(projects, φParts[0], module_homomorphism.HomCompose)),
				Fwd(functions.ComposeApply),
				Fwd(group.CosetMapDef))
			f, extension := a.ObtainAs[Fun[B, C]](
				"over the field it extends to a linear functional f on the k-chains",
				"∃f:(B → C). "+
					"    module_homomorphism(R, complex_module(P, k), N, f) ∧ "+
					"    (∀w:B. w ∈ cycles(P, k) ⇒ f(w) = φ(left_coset(P.add, w, boundaries(P, k))))",
				By(field, chains, cyclesSub, onCycles, free_module.SubmoduleHomExtends))
			fParts := a.Conjuncts(
				extension,
				"f is linear on the k-chains",
				"and takes a cycle to φ of its class")
			cochain, dualOf := a.ObtainAs[Fun[I, C]](
				"f is the pairing with a k-cochain c",
				"∃c:(I → C). "+
					"    c ∈ free_dual_complex(R, N, P, S, e, r).terms(k) ∧ "+
					"    (∀x:B. x ∈ P.terms(k) ⇒ «pairing»(k, c, x) = f(x))",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Fun[I, C]]("λs:I. COND(s ∈ S(k), f(e(k)(delta_at(R.zero, R.one, s))), N.zero)"))
					b.Show(
						"the values of f at the generators, extended by zero, form that cochain",
						By(coefficients, fParts[0], FreeDualPairingRepresents.Read(based).At(N, k, f)))
				}))
			cParts := a.Conjuncts(
				dualOf,
				"c is a k-cochain",
				"pairing with c is f")
			kernel := module_homomorphism.ProjectionKernel.At(R, cycleModule, boundaries)
			boundaryLinear := a.Have(
				"the boundary out of degree k + 1 is linear",
				"module_homomorphism(R, complex_module(P, k + 1), complex_module(P, k), P.d(k + 1))",
				By(chain_complex.ComplexBoundaryHom.Read(chain).At(k)))
			killsBoundaries := a.Have(
				"f kills the boundaries: the projection takes each to the zero class, which φ takes to zero",
				"∀b:B. b ∈ boundaries(P, k) ⇒ f(b) = N.zero",
				Derive(func(b *Argument) {
					x := b.FixAs[B]("b")
					xIn := b.Assume()
					inKernel := b.Have(
						"b lies in the kernel of the projection of the cycles onto the homology",
						"b ∈ "+
							"group_kernel(boundaries(P, k), "+
							"    restrict_module(complex_module(P, k), cycles(P, k)).carrier, "+
							"    coset_map(restrict_module(complex_module(P, k), cycles(P, k)).add, boundaries(P, k)))",
						By(xIn, cyclesModule, boundariesSub, kernel))
					b.Show(
						"so b is a cycle whose class is the zero class, the boundaries, and f(b) is φ there, zero",
						By(
							b.Simplified(b.Unfolded(inKernel, group_homomorphism.GroupKernelDef), Fwd(group.CosetMapDef)),
							fParts[1].At(x),
							chain_complex.HomologyClassCarrier.At(P, k),
							module_homomorphism.HomZero.Read(φParts[0])))
				}))
			slices := a.Conjuncts(
				a.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, next)),
					module_homomorphism.BilinearMapDef),
				"in degree k + 1 the pairing is linear in the chain",
				"and linear in the cochain")
			coboundaryPairs := a.Have(
				"δc pairs with every (k + 1)-chain y as the zero cochain does: ⟨δc, y⟩ = ⟨c, ∂y⟩ = f(∂y) = 0",
				Statement{
					Binders:    "∀y:B.",
					Hypotheses: []string{"y ∈ P.terms(k + 1)"},
					Conclusion: "«pairing»(k + 1, free_dual_complex(R, N, P, S, e, r).d(k, c), y) = " +
						"«pairing»(k + 1, free_dual_complex(R, N, P, S, e, r).zero, y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[B]("y")
					yIn := b.Assume()
					boundary := b.TermAs[B]("P.d(k + 1, y)")
					isBoundary := b.Have(
						"the boundary of y is a k-chain and a boundary",
						"P.d(k + 1, y) ∈ P.terms(k) ∧ P.d(k + 1, y) ∈ boundaries(P, k)",
						By(
							yIn,
							module_homomorphism.HomIn.Read(boundaryLinear).AsFact().At(y),
							chain_complex.ComplexModuleDef,
							chain_complex.BoundariesDef.At(P, k),
							set_basic.InImage))
					b.Show(
						"⟨δc, y⟩ = ⟨c, ∂y⟩ = f(∂y) = 0, and the zero cochain pairs to zero",
						By(
							based,
							coefficients,
							yIn,
							isBoundary,
							cParts[0],
							cParts[1].At(boundary),
							killsBoundaries.At(boundary),
							slices[1].At(y),
							module_homomorphism.HomZero,
							FreeDualCoboundaryPairing.Read(based).At(N, k, cochain, y)))
				}))
			zeroIn := a.Have(
				"the zero cochain is a (k + 1)-cochain",
				"free_dual_complex(R, N, P, S, e, r).zero ∈ free_dual_complex(R, N, P, S, e, r).terms(k + 1)",
				Simp(Fwd(FreeDualComplexDef), Fwd(function_module.FunModuleDef), Fwd(function_module.FunZeroDef)),
				By(group.OneIn.Read(module.AddGroupOn.Read(coefficients))))
			closed := a.Have(
				"so δc is the zero cochain",
				"free_dual_complex(R, N, P, S, e, r).d(k, c) = free_dual_complex(R, N, P, S, e, r).zero",
				By(
					coefficients,
					coboundaryPairs,
					cParts[0],
					cochain_complex.CochainCoboundaryIn.Read(complexQ).At(k, cochain),
					zeroIn,
					FreeDualPairingDetermines.Read(based).At(N,
						next,
						a.TermAs[Fun[I, C]]("free_dual_complex(R, N, P, S, e, r).d(k, c)"),
						a.TermAs[Fun[I, C]]("free_dual_complex(R, N, P, S, e, r).zero"))))
			cocycle := a.Have(
				"c is a cocycle",
				"c ∈ cocycles(free_dual_complex(R, N, P, S, e, r), k)",
				BySets(cParts[0], closed, cochain_complex.CocyclesDef.At(dual, k)))
			descends := a.Conjuncts(
				GroupPremises(coefficients, cocycle, FreeDualCocycleDescends.Read(based).At(N, k, cochain)),
				"pairing with c induces a linear functional on homology",
				"taking the class of a cycle z to ⟨c, z⟩")
			agrees := a.Have(
				"the functional of c agrees with φ at every class",
				"∀t:set(B). «functional»(c, t) = φ(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[Set[B]]("t")
					b.Cases(b.TermAs[Bool]("t ∈ homology_module(P, k).carrier"))
					b.When(
						"at the class of a cycle z both are f(z)",
						func(g *Argument, tIn Fact) {
							z, cycle := g.ObtainAs[B](
								"t has a cycle z in it",
								"∃z:B. z ∈ t ∧ z ∈ cycles(P, k)",
								By(
									tIn,
									chain_complex.HomologyClassCarrier.At(P, k),
									chain_complex.HomologyClassRepresentative.Read(chain).At(k, t)))
							zParts := g.Conjuncts(
								cycle,
								"z lies in t",
								"z is a cycle")
							classOf := g.Have(
								"t is the class of z",
								"t = left_coset(P.add, z, boundaries(P, k))",
								By(
									tIn,
									zParts[0],
									chain_complex.HomologyClassCarrier.At(P, k),
									chain_complex.HomologyClassOfMember.Read(chain).At(k, t, z)))
							zChain := g.Have(
								"z is a k-chain",
								"z ∈ P.terms(k)",
								BySets(zParts[1], chain_complex.CyclesSubsetTerms.At(P, k)))
							g.Show(
								"the functional of c reads ⟨c, z⟩ = f(z) at the class t of z, and f(z) is φ(t)",
								CalcEq(
									Leg(
										g.TermAs[C]("induced_map(«pairing»(k, c), t)"),
										"t is a homology class, where the functional of c is the value pairing with c induces",
										By(tIn)),
									Leg(
										g.TermAs[C]("«pairing»(k, c, z)"),
										"t is the class of the cycle z, where that value is ⟨c, z⟩",
										By(classOf, zParts[1], descends[1].At(z))),
									Leg(
										g.TermAs[C]("f(z)"),
										"pairing with c is f",
										By(zChain, cParts[1].At(z))),
									FinalLeg(
										"f takes the cycle z to φ of its class t",
										By(Normalized, classOf, zParts[1], fParts[1].At(z))),
								))
						})
					b.Otherwise(
						"off the homology classes both are N.zero",
						func(g *Argument, tOut Fact) {
							g.Show(
								"the functional of c and φ vanish there",
								By(tOut, φParts[1].At(t)))
						})
				}))
			a.Show(
				"φ is the functional of the cocycle c",
				Simp(Fwd(set_basic.InImage)),
				Derive(func(b *Argument) {
					b.Take(cochain)
					b.Show(
						"c is a cocycle whose functional is φ",
						By(cocycle, agrees))
				}))
		})
		kernel := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀P:complex_ops(A, B). " +
				"∀S:(num → set(I)). " +
				"∀e:(num → (I → A) → B). " +
				"∀r:(num → B → I → A). " +
				"∀N:module_ops(A, C). " +
				"∀inv:(A → A). " +
				"∀k:num.",
			Hypotheses: []string{
				"based_chain_complex(R, P, S, e, r)",
				"ring_subfield(R, inv, R.carrier)",
				"module_on(R, N)",
			},
			Conclusion: "group_kernel(hom_module(R, homology_module(P, k), N).zero, " +
				"    cocycles(free_dual_complex(R, N, P, S, e, r), k), " +
				"    «functional») = " +
				"coboundaries(free_dual_complex(R, N, P, S, e, r), k)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			N *Expr[ModuleOps[A, C]],
			inv *Arrow[A, A],
			k *Expr[Nat],
			based BasedChainComplexFact[on.R],
			field Fact,
			coefficients module.ModuleFact[on.R, on.N],
		) {
			chain := BasedComplexChain.Read(based)
			dual := a.TermAs[ComplexOps[A, Fun[I, C]]]("free_dual_complex(R, N, P, S, e, r)")
			complexQ := a.Have(
				"the dual is a cochain complex",
				"cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
				By(coefficients, FreeDualCochainComplex.Read(based).At(N)))
			a.Show(
				"a cocycle has zero functional exactly when it is a coboundary",
				Simp(
					Fwd(set_basic.Extension),
					Fwd(group_homomorphism.GroupKernelDef),
					Fwd(hom_module.HomModuleDef)),
				Derive(func(b *Argument) {
					c := b.FixAs[Fun[I, C]]("c")
					b.Iff()
					b.Forward(
						"a cocycle with zero functional pairs to zero with "+
							"every cycle, so over the field it is a coboundary",
						func(g *Argument, inKernel Fact) {
							parts := g.Conjuncts(
								inKernel,
								"c is a cocycle",
								"its functional is zero")
							descends := g.Conjuncts(
								GroupPremises(coefficients, parts[0], FreeDualCocycleDescends.Read(based).At(N, k, c)),
								"pairing with c induces a linear functional on homology",
								"taking the class of a cycle z to ⟨c, z⟩")
							vanish := g.Have(
								"c pairs to zero with every cycle",
								"∀z:B. z ∈ cycles(P, k) ⇒ «pairing»(k, c, z) = N.zero",
								Derive(func(f *Argument) {
									z := f.FixAs[B]("z")
									zCycle := f.Assume()
									own := f.Conjuncts(
										GroupPremises(zCycle, chain_complex.CycleOwnClass.Read(chain).At(k, z)),
										"the class of z is a homology class",
										"containing z")
									f.Show(
										"⟨c, z⟩ is the functional of c at the class of z, which is zero",
										CalcEq(
											Leg(
												f.TermAs[C]("induced_map(«pairing»(k, c), left_coset(P.add, z, boundaries(P, k)))"),
												"⟨c, z⟩ is the value pairing with c induces at the class of z",
												By(zCycle, descends[1].At(z))),
											Leg(
												f.TermAs[C]("«functional»(c, left_coset(P.add, z, boundaries(P, k)))"),
												"the class of z is a homology class, where the functional of c takes that value",
												By(own[0], chain_complex.HomologyClassCarrier.At(P, k))),
											FinalLeg(
												"and the functional of c is zero",
												By(parts[1], function_module.FunZeroDef)),
										))
								}))
							cochain := g.Have(
								"c is a k-cochain",
								"c ∈ free_dual_complex(R, N, P, S, e, r).terms(k)",
								BySets(parts[0], cochain_complex.CocyclesDef.At(dual, k)))
							g.Show(
								"a k-cochain pairing to zero with every cycle is a coboundary",
								By(
									based,
									field,
									coefficients,
									cochain,
									vanish,
									FreeDualKillingCyclesIsCoboundary.Read(based).At(N, inv, k, c)))
						})
					b.Backward(
						"a coboundary is a cocycle pairing to zero with every cycle, so its functional is zero",
						func(g *Argument, coboundary Fact) {
							cocycle := g.Have(
								"c is a cocycle",
								"c ∈ cocycles(free_dual_complex(R, N, P, S, e, r), k)",
								BySets(coboundary, cochain_complex.CoboundariesSubsetCocycles.Read(complexQ).At(k)))
							descends := g.Conjuncts(
								GroupPremises(coefficients, cocycle, FreeDualCocycleDescends.Read(based).At(N, k, c)),
								"pairing with c induces a linear functional on homology",
								"taking the class of a cycle z to ⟨c, z⟩")
							zeroValues := g.Have(
								"the functional of c is zero at every class",
								"∀t:set(B). «functional»(c, t) = N.zero",
								Derive(func(f *Argument) {
									t := f.FixAs[Set[B]]("t")
									f.Cases(f.TermAs[Bool]("t ∈ homology_module(P, k).carrier"))
									f.When(
										"at the class of a cycle z it is ⟨c, z⟩, zero for the coboundary c",
										func(h *Argument, tIn Fact) {
											z, cycle := h.ObtainAs[B](
												"t has a cycle z in it",
												"∃z:B. z ∈ t ∧ z ∈ cycles(P, k)",
												By(
													tIn,
													chain_complex.HomologyClassCarrier.At(P, k),
													chain_complex.HomologyClassRepresentative.Read(chain).At(k, t)))
											zParts := h.Conjuncts(
												cycle,
												"z lies in t",
												"z is a cycle")
											classOf := h.Have(
												"t is the class of z",
												"t = left_coset(P.add, z, boundaries(P, k))",
												By(
													tIn,
													zParts[0],
													chain_complex.HomologyClassCarrier.At(P, k),
													chain_complex.HomologyClassOfMember.Read(chain).At(k, t, z)))
											h.Show(
												"at the class t of z the functional of c is ⟨c, z⟩, zero for the coboundary c",
												CalcEq(
													Leg(
														h.TermAs[C]("induced_map(«pairing»(k, c), t)"),
														"t is a homology class, where the functional of c is the value pairing with c induces",
														By(tIn)),
													Leg(
														h.TermAs[C]("«pairing»(k, c, z)"),
														"t is the class of the cycle z, where that value is ⟨c, z⟩",
														By(classOf, zParts[1], descends[1].At(z))),
													FinalLeg(
														"and the coboundary c pairs to zero with the cycle z",
														By(coefficients, coboundary, zParts[1], FreeDualCoboundariesKillCycles.Read(based).At(N, k, c, z))),
												))
										})
									f.Otherwise(
										"off the homology classes it is N.zero",
										func(h *Argument, tOut Fact) {
											h.Show(
												"the functional is N.zero off the classes",
												By(tOut))
										})
								}))
							g.Show(
								"so c is a cocycle with zero functional",
								By(cocycle, zeroValues, function_module.FunZeroDef))
						})
				}))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			P *Expr[ComplexOps[A, B]],
			S *Expr[Fun2[Nat, I, Bool]],
			e *Expr[Fun2[Nat, Fun[I, A], B]],
			r *Expr[Fun3[Nat, B, I, A]],
			N *Expr[ModuleOps[A, C]],
			inv *Arrow[A, A],
			k *Expr[Nat],
			based BasedChainComplexFact[on.R],
			field Fact,
			coefficients module.ModuleFact[on.R, on.N],
		) {
			dualOfHomology := a.TermAs[ModuleOps[A, Fun[Set[B], C]]]("hom_module(R, homology_module(P, k), N)")
			functional := a.TermAs[Fun[Fun[I, C], Fun[Set[B], C]]]("«functional»")
			complexQ := a.Have(
				"the dual is a cochain complex",
				"cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
				By(coefficients, FreeDualCochainComplex.Read(based).At(N)))
			isLinear := a.Have(
				"the functional is linear on the cocycles",
				"module_homomorphism(R, "+
					"    restrict_module(complex_module(free_dual_complex(R, N, P, S, e, r), k), "+
					"        cocycles(free_dual_complex(R, N, P, S, e, r), k)), "+
					"    hom_module(R, homology_module(P, k), N), "+
					"    «functional»)",
				By(based, coefficients, At(linear, R, P, S, e, r, N, k)))
			into := a.Have(
				"so the functional of every cocycle lies in the dual of the homology",
				"image(«functional», cocycles(free_dual_complex(R, N, P, S, e, r), k)) ⊆ "+
					"hom_module(R, homology_module(P, k), N).carrier",
				By(
					module_homomorphism.HomIn.Read(isLinear),
					module_record.RestrictModuleDef,
					set_image.ImageSubsetIff))
			onto := a.Have(
				"and every functional in the dual of the homology is the functional of a cocycle",
				"hom_module(R, homology_module(P, k), N).carrier ⊆ "+
					"image(«functional», cocycles(free_dual_complex(R, N, P, S, e, r), k))",
				Simp(Fwd(set_basic.SubsetDef), Fwd(hom_module.HomModuleDef)),
				Derive(func(b *Argument) {
					φ := b.FixAs[Fun[Set[B], C]]("φ")
					φIn := b.Assume()
					b.Show(
						"φ is realized by a cocycle",
						By(based, field, coefficients, φIn, At(realize, R, P, S, e, r, N, inv, k, φ)))
				}))
			image := a.Have(
				"so the functionals of the cocycles are exactly the dual of the homology",
				"image(«functional», cocycles(free_dual_complex(R, N, P, S, e, r), k)) = "+
					"hom_module(R, homology_module(P, k), N).carrier",
				By(into, onto, set_order.SubsetAntisym))
			coboundaries := a.Have(
				"and the cocycles with zero functional are the coboundaries",
				"group_kernel(hom_module(R, homology_module(P, k), N).zero, "+
					"    cocycles(free_dual_complex(R, N, P, S, e, r), k), "+
					"    «functional») = "+
					"coboundaries(free_dual_complex(R, N, P, S, e, r), k)",
				By(based, field, coefficients, At(kernel, R, P, S, e, r, N, inv, k)))
			induced := a.Conjuncts(
				GroupPremises(
					isLinear,
					image,
					coboundaries,
					cochain_complex.CohomologyInducedIsomorphism.Read(complexQ).At(k, dualOfHomology, functional)),
				"the map the functional induces on cohomology is an isomorphism onto the dual of the homology",
				"taking the class of a cocycle to its functional")
			a.Show(
				"the evaluation is that induced map",
				Simp(Fwd(FreeDualEvaluationDef)),
				By(induced[0]))
		})
	}),
})}

// FreeDualEvaluationOfClasses — the evaluation reads the pairing at
// representatives: the class of a cocycle c evaluates on the class of a
// cycle z to ⟨c, z⟩. The evaluation pairs the cocycle ĉ it chooses in the
// class of c with z, through the functional pairing with ĉ induces on
// homology; ĉ is c plus a coboundary h, and h pairs to zero with the cycle
// z. No field is needed.
var FreeDualEvaluationOfClasses = freeDualEvaluationOfClassesThm{family.Add(registry.ProofEntry{
	Name: "FreeDualEvaluationOfClasses",
	Key:  "prop_74fb572b0f61a708",
	Build: BasedChainComplex.Law(Statement{
		Binders: "∀N:module_ops(A, C). ∀k:num. ∀c:(I → C). ∀z:B.",
		Hypotheses: []string{
			"module_on(R, N)",
			"c ∈ cocycles(free_dual_complex(R, N, P, S, e, r), k)",
			"z ∈ cycles(P, k)",
		},
		Conclusion: "free_dual_evaluation(R, N, P, r, k, «class of c», «class of z») = «pairing»(k, c, z)",
		Abbrev: Abbrev{
			{
				Name: "class of c",
				Text: "left_coset(free_dual_complex(R, N, P, S, e, r).add, " +
					"    c, " +
					"    coboundaries(free_dual_complex(R, N, P, S, e, r), k))",
			},
			{Name: "class of z", Text: "left_coset(P.add, z, boundaries(P, k))"},
		},
	},
		func(
			a *Argument,
			based BasedChainComplexFact[on.R],
			N *Expr[ModuleOps[A, C]],
			k *Expr[Nat],
			c *Arrow[I, C],
			z *Expr[B],
			coefficients module.ModuleFact[on.R, on.N],
			cocycle, cycle Fact,
		) {
			P := a.TermAs[ComplexOps[A, B]]("P")
			dual := a.TermAs[ComplexOps[A, Fun[I, C]]]("free_dual_complex(R, N, P, S, e, r)")
			coboundaries := a.TermAs[Set[Fun[I, C]]]("coboundaries(free_dual_complex(R, N, P, S, e, r), k)")
			chain := BasedComplexChain.Read(based)
			complexQ := a.Have(
				"the dual is a cochain complex",
				"cochain_complex(R, free_dual_complex(R, N, P, S, e, r))",
				By(coefficients, FreeDualCochainComplex.Read(based).At(N)))
			own := a.Conjuncts(
				GroupPremises(cocycle, cochain_complex.CocycleOwnClass.Read(complexQ).At(k, c)),
				"the class of c is a cohomology class",
				"holding c")
			ĉ, ĉIs := a.LetAs[Fun[I, C]]("ĉ", "εx:(I → C). x ∈ «class of c»")
			chosen := a.Have(
				"ĉ lies in the class of c, which holds c",
				"ĉ ∈ «class of c»",
				By(HilbertDenoted, ĉIs, own[1]))
			chosenCocycle := a.Have(
				"so ĉ is a cocycle",
				"ĉ ∈ cocycles(free_dual_complex(R, N, P, S, e, r), k)",
				By(
					own[0],
					chosen,
					cochain_complex.CohomologyClassOfMember.Read(complexQ).At(
						k, a.TermAs[Set[Fun[I, C]]]("«class of c»"), ĉ)))
			h, hIs := a.ObtainAs[Fun[I, C]](
				"ĉ is c plus a coboundary h",
				"∃h:(I → C). "+
					"    h ∈ coboundaries(free_dual_complex(R, N, P, S, e, r), k) ∧ "+
					"    ĉ = free_dual_complex(R, N, P, S, e, r).add(c, h)",
				By(
					chosen,
					group.LeftCosetDef.At(
						a.TermAs[Op[Fun[I, C]]]("free_dual_complex(R, N, P, S, e, r).add"), c, coboundaries),
					set_basic.InImage.At(
						a.TermAs[Fun[Fun[I, C], Fun[I, C]]]("λy:(I → C). free_dual_complex(R, N, P, S, e, r).add(c, y)"),
						coboundaries,
						ĉ)))
			classOfZ := a.Have(
				"the class of z is a homology class",
				"«class of z» ∈ homology_module(P, k).carrier",
				By(
					cycle,
					chain_complex.CycleOwnClass.Read(chain).At(k, z),
					chain_complex.HomologyClassCarrier.At(P, k)))
			descends := a.Conjuncts(
				GroupPremises(coefficients, chosenCocycle, FreeDualCocycleDescends.Read(based).At(N, k, ĉ)),
				"pairing with ĉ induces a linear functional on homology",
				"taking the class of a cycle to its pairing with ĉ")
			atClass := a.Simplified(descends[1], Fwd(equivalence.InducedMapDef))
			zChain := a.Have(
				"z is a k-chain",
				"z ∈ P.terms(k)",
				BySets(cycle, chain_complex.CyclesSubsetTerms.At(P, k)))
			cochains := a.Have(
				"c and h are k-cochains",
				"c ∈ free_dual_complex(R, N, P, S, e, r).terms(k) ∧ "+
					"h ∈ free_dual_complex(R, N, P, S, e, r).terms(k)",
				BySets(
					cocycle,
					hIs,
					cochain_complex.CoboundariesSubsetCocycles.Read(complexQ).At(k),
					cochain_complex.CocyclesDef.At(dual, k)))
			slices := a.Conjuncts(
				a.Unfolded(GroupPremises(coefficients, FreeDualPairingBilinear.Read(based).At(N, k)),
					module_homomorphism.BilinearMapDef),
				"in degree k the pairing is linear in the chain",
				"and linear in the cochain")
			linear := a.Have(
				"pairing with the k-chain z is linear in the cochain",
				"module_homomorphism(R, "+
					"    complex_module(free_dual_complex(R, N, P, S, e, r), k), "+
					"    N, "+
					"    λu:(I → C). «pairing»(k, u, z))",
				By(zChain, slices[1].At(z)))
			value := a.Have(
				"⟨c, z⟩ lies in N",
				"«pairing»(k, c, z) ∈ N.carrier",
				By(cochains, module_homomorphism.HomIn.Read(linear).AsFact().At(c), chain_complex.ComplexModuleDef))
			killed := a.Have(
				"the coboundary h pairs to zero with the cycle z",
				"«pairing»(k, h, z) = N.zero",
				By(
					based,
					coefficients,
					hIs,
					cycle,
					FreeDualCoboundariesKillCycles.At(a.TermAs[RingOps[A]]("R"), P,
						a.TermAs[Fun2[Nat, I, Bool]]("S"),
						a.TermAs[Fun2[Nat, Fun[I, A], B]]("e"),
						a.TermAs[Fun3[Nat, B, I, A]]("r"),
						N, k, h, z)))
			a.Show(
				"the evaluation pairs ĉ with z, and ĉ is c plus h, which pairs to zero with z",
				CalcEq(
					Leg(
						a.TermAs[C]("«pairing»(k, ĉ, z)"),
						"the class of z is a homology class, where the functional of ĉ is the pairing with ĉ at z",
						Simp(Fwd(FreeDualEvaluationDef), Fwd(equivalence.InducedMapDef), Rev(ĉIs)),
						By(classOfZ, cycle, atClass.At(z))),
					Leg(
						a.TermAs[C]("N.add(«pairing»(k, c, z), «pairing»(k, h, z))"),
						"the pairing with z is linear in the cochain, and ĉ is c plus h",
						By(
							hIs,
							cochains,
							module_homomorphism.HomAdd.Read(linear).AsFact().At(c, h),
							chain_complex.ComplexModuleDef)),
					Leg(
						a.TermAs[C]("N.add(«pairing»(k, c, z), N.zero)"),
						"h pairs to zero with z",
						Simp(Fwd(killed))),
					FinalLeg(
						"N.zero is the identity of N's addition",
						By(
							value,
							comm_monoid.RightIdentityOn.Read(module.AddMonoidOn.Read(coefficients)).AsFact().At(
								a.TermAs[C]("«pairing»(k, c, z)")))),
				))
		}),
})}
