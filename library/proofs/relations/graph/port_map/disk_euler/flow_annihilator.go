package disk_euler

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FreeModulePointwiseHom — a map between free real modules that is additive
// and homogeneous at every coordinate, and keeps the support of each vector
// of the source inside the target set, is a module homomorphism: the
// operations of a free module are the pointwise ones, and a function on a
// finite set is a vector of its free module exactly when it vanishes off the
// set.
var FreeModulePointwiseHom = freeModulePointwiseHomThm{family.Add(registry.ProofEntry{
	Name: "FreeModulePointwiseHom",
	Key:  "prop_2f5f94ff46a8a28",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀f:((A → real) → B → real).",
		Hypotheses: []string{
			"finite(T)",
			"∀u:(A → real). ∀i:B. u ∈ free_module_record(real_ring, S).carrier ∧ i ∉ T ⇒ f(u, i) = &0",
			"∀u v:(A → real). ∀i:B. f(λa:A. u(a) + v(a), i) = f(u, i) + f(v, i)",
			"∀c:real. ∀u:(A → real). ∀i:B. f(λa:A. c * u(a), i) = c * f(u, i)",
		},
		Conclusion: "module_homomorphism(real_ring, " +
			"    free_module_record(real_ring, S), " +
			"    free_module_record(real_ring, T), " +
			"    f)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		T *Expr[Set[B]],
		f *Arrow2[Fun[A, Real], B, Real],
		finite, supported, additive, homogeneous Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
		a.Do(Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)))
		a.Show(
			"both free modules are real modules, and the module laws of f are its pointwise laws",
			SplitConjAll(
				Case(
					"the free module on S is a real module",
					By(free_module.FreeModuleOn.Read(real_ring.CommRingOn).At(S))),
				Case(
					"the free module on T is a real module",
					By(free_module.FreeModuleOn.Read(real_ring.CommRingOn).At(T))),
				Case(
					"f keeps supports inside T, so it maps into the free module on T",
					Derive(func(b *Argument) {
						b.FixAs[Fun[A, Real]]("u")
						member := b.Assume()
						b.Show(
							"a function is a vector of the free module on the finite T exactly when it vanishes off T",
							BySets(
								member,
								finite,
								supported,
								free_module.FiniteFreeModuleMember.At(ring, T, b.TermAs[Fun[B, Real]]("f(u)"))))
					})),
				Case(
					"the sum of two vectors is their pointwise sum",
					Derive(func(b *Argument) {
						b.FixAs[Fun[A, Real]]("u")
						b.FixAs[Fun[A, Real]]("v")
						b.Assume()
						b.Do(Funext(), Simp(Fwd(function_module.FunAddDef)))
						b.Show(
							"f is additive at every coordinate",
							By(additive))
					})),
				Case(
					"a scalar multiple is the pointwise multiple",
					Derive(func(b *Argument) {
						b.FixAs[Real]("c")
						b.FixAs[Fun[A, Real]]("u")
						b.Assume()
						b.Do(Funext(), Simp(Fwd(function_module.FunSmulDef)))
						b.Show(
							"f is homogeneous at every coordinate",
							By(homogeneous))
					}))))
	}),
})}

// FlowAnnihilator — a weighting w of the darts that pairs to zero with every
// flow comes from a potential c on the vertices: w is c at the vertex of each
// opening in C, and across each pair off C the difference of w is the
// difference of c at the two vertices. Pairing w with the antisymmetrization
// of a dart field is linear in the field and vanishes when the vertex
// divergence of the field is zero, the antisymmetrized field being a flow
// then; so over the reals it factors through the divergence by a linear map h
// of the vertex functions, and c is h at the vertex units: the unit of an
// opening antisymmetrizes to itself and diverges to the unit of its vertex,
// and the unit of a dart off C antisymmetrizes to its difference with the
// unit of its mate.
var FlowAnnihilator = flowAnnihilatorThm{family.Add(registry.ProofEntry{
	Name: "FlowAnnihilator",
	Key:  "prop_d2e3ce7763e73e3f",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀w:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"∀y:(prod(num, num) → real). port_flow(V, σ, C, y) ⇒ Σ_{d∈port_darts(V)} w(d) * y(d) = &0",
		},
		Conclusion: "∃c:(num → real). " +
			"    (∀d:prod(num, num). d ∈ C ⇒ w(d) = c(fst(d))) ∧ " +
			"    (∀d:prod(num, num). d ∈ port_darts(V) ∖ C ⇒ w(d) - w(σ(d)) = c(fst(d)) - c(fst(σ(d))))",
		Abbrev: Abbrev{
			{Name: "antisymmetrization", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))) (u:(prod(num, num) → real)) (d:prod(num, num)). " +
				"    COND(d ∈ port_darts(V), COND(d ∈ C, u(d), u(d) - u(σ(d))), &0)"},
			{Name: "vertex divergence", Text: "λ(V:set(num)) (u:(prod(num, num) → real)) (v:num). " +
				"    COND(v ∈ V, Σ_{i<4} u((v, i)), &0)"},
			{Name: "dot functional", Text: "λ(S:set(A)) (w:(A → real)) (u:(A → real)). Σ_{d∈S} (w(d) * u(d))"},
			{Name: "coordinate unit", Text: "λd:A. λe:A. COND(e = d, real_of_num(1), real_of_num(0))"},
			{Name: "dart balance map", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))). " +
				"    «vertex divergence»(V) ∘ «antisymmetrization»(V, σ, C)"},
			{Name: "skew pairing", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))) (w:(prod(num, num) → real)). " +
				"    «dot functional»(port_darts(V), w) ∘ «antisymmetrization»(V, σ, C)"},
		},
	}, flowAnnihilatorSections),
})}

func flowAnnihilatorSections(ctx *Script, headline string) *GoalStackNode {
	difference := ctx.Lemma(
		"∀S:set(A). ∀u v:(A → real). "+
			"    free_module_record(real_ring, S).add(u, free_module_record(real_ring, S).neg(v)) = "+
			"    λi:A. u(i) - v(i)",
		func(a *Argument, S *Expr[Set[A]], u, v *Arrow[A, Real]) {
			ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
			zero := a.TermAs[Real]("&0")
			a.Do(Funext())
			i := a.FixAs[A]("i")
			pointwise := a.Have(
				"the free module adds and negates at each coordinate",
				"free_module_record(real_ring, S).add(u, free_module_record(real_ring, S).neg(v), i) = "+
					"u(i) + free_module_record(real_ring, S).neg(v, i) ∧ "+
					"free_module_record(real_ring, S).neg(v, i) = -v(i)",
				By(
					free_module.FreeModulePointwise.At(
						ring, S, u, a.TermAs[Fun[A, Real]]("free_module_record(real_ring, S).neg(v)"), zero, i),
					free_module.FreeModulePointwise.At(ring, S, v, v, zero, i),
					real_ring.RealRingDef))
			a.Show(
				"so adding the negative subtracts",
				ByArith(pointwise))
		})
	homDifference := ctx.Lemma(Statement{
		Binders: "∀S:set(A). ∀M:module_ops(real, B). ∀h:((A → real) → B). ∀u v:(A → real).",
		Hypotheses: []string{
			"module_homomorphism(real_ring, free_module_record(real_ring, S), M, h)",
			"u ∈ free_module_record(real_ring, S).carrier",
			"v ∈ free_module_record(real_ring, S).carrier",
		},
		Conclusion: "h(λi:A. u(i) - v(i)) = h(u) + -h(v)",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		M *Expr[module_record.ModuleOps[Real, B]],
		h *Arrow[Fun[A, Real], B],
		u, v *Arrow[A, Real],
		linear, uIn, vIn Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
		free := a.TermAs[module_record.ModuleOps[Real, Fun[A, Real]]]("free_module_record(real_ring, S)")
		a.Show(
			"the pointwise difference is the module sum with the negative, which h preserves",
			By(
				linear,
				uIn,
				vIn,
				At(difference, S, u, v),
				module_homomorphism.HomSub.At(ring, free, M, h, u, v)))
	})
	scalarDifference := ctx.Lemma(
		"∀u v:real. regular_module(real_ring).add(u, regular_module(real_ring).neg(v)) = u - v",
		func(a *Argument, u, v *Expr[Real]) {
			a.Show(
				"the reals act on themselves by their own operations",
				ByArith(
					module_record.RegularModuleDef.At(a.TermAs[module_record.RingOps[Real]]("real_ring")),
					real_ring.RealRingDef))
		})
	unitIn := ctx.Lemma(Statement{
		Binders: "∀S:set(A). ∀d:A.",
		Hypotheses: []string{
			"finite(S)",
			"d ∈ S",
		},
		Conclusion: "(λe:A. «coordinate unit»(d, e)) ∈ free_module_record(real_ring, S).carrier",
	}, func(a *Argument, S *Expr[Set[A]], d *Expr[A], finite, dIn Fact) {
		a.Show(
			"the unit at a point of S vanishes off S",
			BySets(
				finite,
				dIn,
				free_module.FiniteFreeModuleMember.At(
					a.TermAs[module_record.RingOps[Real]]("real_ring"),
					S,
					a.TermAs[Fun[A, Real]]("λe:A. «coordinate unit»(d, e)"))))
	})
	pairingOnUnit := ctx.Lemma(Statement{
		Binders:    "∀S:set(A). ∀w:(A → real). ∀d:A.",
		Hypotheses: []string{"d ∈ S"},
		Conclusion: "«dot functional»(S, w, λe:A. «coordinate unit»(d, e)) = w(d)",
	}, func(a *Argument, S *Expr[Set[A]], w *Arrow[A, Real], d *Expr[A], dIn Fact) {
		picks := a.Have(
			"the unit at d keeps the weight at d and nothing else",
			"∀e:A. w(e) * «coordinate unit»(d, e) = COND(e = d, w(d), &0)",
			Derive(func(b *Argument) {
				b.FixAs[A]("e")
				b.Cases(b.TermAs[Bool]("e = d"))
				b.When(
					"at d the unit is 1",
					func(c *Argument, atD Fact) {
						c.Show(
							"the weight at d survives",
							ByArith(atD))
					})
				b.Otherwise(
					"elsewhere the unit is 0",
					func(c *Argument, elsewhere Fact) {
						c.Show(
							"the weight is cancelled",
							ByArith(elsewhere))
					})
			}))
		single := a.Have(
			"so the pairing is a sum with the one summand w(d)",
			"«dot functional»(S, w, λe:A. «coordinate unit»(d, e)) = Σ_{e∈S} COND(e = d, w(d), &0)",
			By(
				picks,
				real_sum.CongruenceEverywhere.At(
					S,
					a.TermAs[Fun[A, Real]]("λe:A. w(e) * «coordinate unit»(d, e)"),
					a.TermAs[Fun[A, Real]]("λe:A. COND(e = d, w(d), &0)"))))
		a.Show(
			"d lies in S, so the sum is w(d)",
			By(dIn, single, real_sum.Delta.At(a.TermAs[Real]("w(d)"), S, d)))
	})
	pairingLinear := ctx.Lemma(Statement{
		Binders:    "∀S:set(A). ∀w:(A → real).",
		Hypotheses: []string{"finite(S)"},
		Conclusion: "module_homomorphism(real_ring, " +
			"    free_module_record(real_ring, S), " +
			"    regular_module(real_ring), " +
			"    λu:(A → real). «dot functional»(S, w, u))",
	}, func(a *Argument, S *Expr[Set[A]], w *Arrow[A, Real], finite Fact) {
		a.Do(Simp(
			Fwd(real_ring.RealRingDef),
			Fwd(module_homomorphism.ModuleHomomorphismDef),
			Fwd(module_record.RegularModuleDef)))
		a.Show(
			"both are real modules, a sum of reals is real, and a finite sum is linear in its summands",
			SplitConjAll(
				Case(
					"the free module on S is a real module",
					By(free_module.FreeModuleOn.Read(real_ring.CommRingOn).At(S), real_ring.RealRingDef)),
				Case(
					"the reals are a module over themselves",
					By(
						module.RegularModuleOn.Read(real_ring.CommRingOn),
						module_record.RegularModuleDef.At(a.TermAs[module_record.RingOps[Real]]("real_ring")),
						real_ring.RealRingDef)),
				Case(
					"every pairing is a real number",
					BySets()),
				Case(
					"the pairing of a sum is the sum of the pairings",
					Derive(func(b *Argument) {
						b.FixAs[Fun[A, Real]]("u")
						b.FixAs[Fun[A, Real]]("v")
						b.Assume()
						b.Do(Simp(Fwd(function_module.FunAddDef)))
						pointwise := b.Have(
							"the weight distributes over each pointwise sum",
							"∀d:A. w(d) * (u(d) + v(d)) = w(d) * u(d) + w(d) * v(d)",
							ByArith())
						distribute := b.Have(
							"so the pairing of the sum is the sum of the weighted terms",
							"«dot functional»(S, w, λd:A. u(d) + v(d)) = Σ_{d∈S} (w(d) * u(d) + w(d) * v(d))",
							By(
								pointwise,
								real_sum.CongruenceEverywhere.At(
									S,
									b.TermAs[Fun[A, Real]]("λd:A. w(d) * (u(d) + v(d))"),
									b.TermAs[Fun[A, Real]]("λd:A. w(d) * u(d) + w(d) * v(d)"))))
						b.Show(
							"a finite sum splits over a sum of summands",
							By(
								distribute,
								finite,
								real_sum.Add.At(
									b.TermAs[Fun[A, Real]]("λd:A. w(d) * u(d)"),
									b.TermAs[Fun[A, Real]]("λd:A. w(d) * v(d)"),
									S)))
					})),
				Case(
					"the pairing of a multiple is the multiple of the pairing",
					Derive(func(b *Argument) {
						c := b.FixAs[Real]("c")
						b.FixAs[Fun[A, Real]]("u")
						b.Assume()
						b.Do(Simp(Fwd(function_module.FunSmulDef)))
						pointwise := b.Have(
							"the scalar passes through each weight",
							"∀d:A. w(d) * (c * u(d)) = c * (w(d) * u(d))",
							ByArith())
						regroup := b.Have(
							"so the pairing of the multiple is a sum of multiples",
							"«dot functional»(S, w, λd:A. c * u(d)) = «dot functional»(S, λd:A. c, λd:A. w(d) * u(d))",
							By(
								pointwise,
								real_sum.CongruenceEverywhere.At(
									S,
									b.TermAs[Fun[A, Real]]("λd:A. w(d) * (c * u(d))"),
									b.TermAs[Fun[A, Real]]("λd:A. c * (w(d) * u(d))"))))
						b.Show(
							"and out of the finite sum",
							By(regroup, real_sum.ScalarLeft.At(c, b.TermAs[Fun[A, Real]]("λd:A. w(d) * u(d)"), S)))
					}))))
	})
	opposes := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀u:(prod(num, num) → real). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"d ∈ port_darts(V) ∖ C",
		},
		Conclusion: "«antisymmetrization»(V, σ, C, u, d) = -«antisymmetrization»(V, σ, C, u, σ(d))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		u *Arrow[dart, Real],
		d *Expr[dart],
		mapped, openings, outside Fact,
	) {
		mate := a.Have(
			"the mate of d is a dart off C, whose mate is d",
			"σ(d) ∈ port_darts(V) ∖ C ∧ σ(σ(d)) = d",
			By(mapped, openings, outside, port_map.PortMateOffOpenings.At(V, σ, C, d)))
		both := a.Have(
			"so both darts of the pair are darts off C",
			"d ∈ port_darts(V) ∧ d ∉ C ∧ σ(d) ∈ port_darts(V) ∧ σ(d) ∉ C",
			BySets(outside, mate))
		a.Show(
			"each takes its difference with the other, and the two differences are opposite",
			ByArith(both, mate))
	})
	antisymmetrizationLinear := ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀C:set(prod(num, num)).",
		Hypotheses: []string{"port_map_on(V, σ)"},
		Conclusion: "module_homomorphism(real_ring, " +
			"    free_module_record(real_ring, port_darts(V)), " +
			"    free_module_record(real_ring, port_darts(V)), " +
			"    λu:(prod(num, num) → real). λd:prod(num, num). «antisymmetrization»(V, σ, C, u, d))",
	}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart], C *Expr[Set[dart]], mapped Fact) {
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		finite := a.Have(
			"a port map has finitely many darts",
			"finite(port_darts(V))",
			By(mapped, port_map.PortMapOnDef.At(V, σ), port_map.PortDartsFinite.At(V)))
		supported := a.Have(
			"antisymmetrization vanishes off the darts",
			Statement{
				Binders: "∀u:(prod(num, num) → real). ∀i:prod(num, num).",
				Hypotheses: []string{
					"u ∈ free_module_record(real_ring, port_darts(V)).carrier",
					"i ∉ port_darts(V)",
				},
				Conclusion: "«antisymmetrization»(V, σ, C, u, i) = &0",
			},
			ByArith())
		additive := a.Have(
			"antisymmetrization is additive at each dart",
			"∀u v:(prod(num, num) → real). ∀i:prod(num, num). "+
				"    «antisymmetrization»(V, σ, C, λa:prod(num, num). u(a) + v(a), i) = "+
				"    «antisymmetrization»(V, σ, C, u, i) + «antisymmetrization»(V, σ, C, v, i)",
			ByArith())
		homogeneous := a.Have(
			"and homogeneous at each dart",
			"∀c:real. ∀u:(prod(num, num) → real). ∀i:prod(num, num). "+
				"    «antisymmetrization»(V, σ, C, λa:prod(num, num). c * u(a), i) = "+
				"    c * «antisymmetrization»(V, σ, C, u, i)",
			ByArith())
		a.Show(
			"a pointwise linear map that keeps supports is linear",
			By(
				finite,
				supported,
				additive,
				homogeneous,
				FreeModulePointwiseHom.At(
					darts,
					darts,
					a.TermAs[Fun2[Fun[dart, Real], dart, Real]](
						"λu:(prod(num, num) → real). λd:prod(num, num). «antisymmetrization»(V, σ, C, u, d)"))))
	})
	divergenceLinear := ctx.Lemma(Statement{
		Binders:    "∀V:set(num).",
		Hypotheses: []string{"finite(V)"},
		Conclusion: "module_homomorphism(real_ring, " +
			"    free_module_record(real_ring, port_darts(V)), " +
			"    free_module_record(real_ring, V), " +
			"    λu:(prod(num, num) → real). λv:num. «vertex divergence»(V, u, v))",
	}, func(a *Argument, V *Expr[Set[Nat]], finite Fact) {
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		supported := a.Have(
			"the divergence vanishes off the vertices",
			Statement{
				Binders: "∀u:(prod(num, num) → real). ∀v:num.",
				Hypotheses: []string{
					"u ∈ free_module_record(real_ring, port_darts(V)).carrier",
					"v ∉ V",
				},
				Conclusion: "«vertex divergence»(V, u, v) = &0",
			},
			ByArith())
		additive := a.Have(
			"the four-port sum of a sum is the sum of the four-port sums",
			"∀u v:(prod(num, num) → real). ∀j:num. "+
				"    «vertex divergence»(V, λa:prod(num, num). u(a) + v(a), j) = "+
				"    «vertex divergence»(V, u, j) + «vertex divergence»(V, v, j)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[dart, Real]]("u")
				b.FixAs[Fun[dart, Real]]("v")
				b.FixAs[Nat]("j")
				b.Show(
					"a finite sum splits over a sum of summands",
					ByArith(
						real_sum.Add.At(
							b.TermAs[Fun[Nat, Real]]("λi:num. u((j, i))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. v((j, i))"),
							ports),
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("4"))))
			}))
		homogeneous := a.Have(
			"the four-port sum of a multiple is the multiple of the four-port sum",
			"∀c:real. ∀u:(prod(num, num) → real). ∀j:num. "+
				"    «vertex divergence»(V, λa:prod(num, num). c * u(a), j) = c * «vertex divergence»(V, u, j)",
			Derive(func(b *Argument) {
				c := b.FixAs[Real]("c")
				b.FixAs[Fun[dart, Real]]("u")
				b.FixAs[Nat]("j")
				b.Show(
					"a scalar factors out of a finite sum",
					ByArith(real_sum.ScalarLeft.At(c, b.TermAs[Fun[Nat, Real]]("λi:num. u((j, i))"), ports)))
			}))
		a.Show(
			"a pointwise linear map that keeps supports is linear",
			By(
				finite,
				supported,
				additive,
				homogeneous,
				FreeModulePointwiseHom.At(
					a.TermAs[Set[dart]]("port_darts(V)"),
					V,
					a.TermAs[Fun2[Fun[dart, Real], Nat, Real]](
						"λu:(prod(num, num) → real). λv:num. «vertex divergence»(V, u, v)"))))
	})
	unitDivergence := ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀d:prod(num, num).",
		Hypotheses: []string{"d ∈ port_darts(V)"},
		Conclusion: "(λv:num. «vertex divergence»(V, λe:prod(num, num). «coordinate unit»(d, e), v)) = " +
			"λe:num. «coordinate unit»(fst(d), e)",
	}, func(a *Argument, V *Expr[Set[Nat]], d *Expr[dart], isDart Fact) {
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		parts := a.Have(
			"d has its vertex in V and its port below 4",
			"fst(d) ∈ V ∧ snd(d) < 4",
			By(isDart, port_map.PortDartMember.At(V, d)))
		a.Do(Funext())
		v := a.FixAs[Nat]("v")
		a.Cases(a.TermAs[Bool]("v = fst(d)"))
		a.When(
			"at the vertex of d, exactly the port of d contributes",
			func(b *Argument, atVertex Fact) {
				inV := b.Have(
					"the vertex of d lies in V",
					"v ∈ V",
					By(Normalized, atVertex, parts))
				local := b.Have(
					"at the vertex of d the unit of d is the unit of its port",
					"∀i:num. «coordinate unit»(d, (v, i)) = «coordinate unit»(snd(d), i)",
					b.ForEach(func(i *Expr[Nat]) Action {
						return By(
							Normalized,
							atVertex,
							pairs.PairEta.At(d),
							pairs.PairEq.At(v, i, b.TermAs[Nat]("fst(d)"), b.TermAs[Nat]("snd(d)")))
					}))
				sum := b.Have(
					"so the four-port sum there is the sum of a port unit",
					"Σ_{i<4} «coordinate unit»(d, (v, i)) = Σ_{i<4} «coordinate unit»(snd(d), i)",
					By(
						local,
						real_sum.CongruenceEverywhere.At(
							ports,
							b.TermAs[Fun[Nat, Real]]("λi:num. «coordinate unit»(d, (v, i))"),
							b.TermAs[Fun[Nat, Real]]("λe:num. «coordinate unit»(snd(d), e)"))))
				b.Show(
					"the port of d is below 4, so the sum is 1",
					BySets(
						inV,
						atVertex,
						parts,
						sum,
						real_sum.Delta.At(b.TermAs[Real]("&1"), ports, b.TermAs[Nat]("snd(d)"))))
			})
		a.Otherwise(
			"at any other vertex the unit of d vanishes",
			func(b *Argument, elsewhere Fact) {
				vanishes := b.Have(
					"no port of another vertex is d",
					"∀i:num. «coordinate unit»(d, (v, i)) = &0",
					b.ForEach(func(i *Expr[Nat]) Action {
						return By(elsewhere, pairs.Fst.At(v, i))
					}))
				sum := b.Have(
					"so its four-port sum is zero",
					"Σ_{i<4} «coordinate unit»(d, (v, i)) = &0",
					By(
						vanishes,
						real_sum.EqZero.At(ports, b.TermAs[Fun[Nat, Real]]("λi:num. «coordinate unit»(d, (v, i))"))))
				b.Show(
					"and so is the unit of the vertex of d there",
					By(elsewhere, sum))
			})
	})
	openingUnit := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"d ∈ C",
		},
		Conclusion: "(λf:prod(num, num). " +
			"    «antisymmetrization»(V, σ, C, λe:prod(num, num). «coordinate unit»(d, e), f)) = " +
			"λe:prod(num, num). «coordinate unit»(d, e)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		d *Expr[dart],
		mapped, openings, opening Fact,
	) {
		inDarts := a.Have(
			"the openings of C are darts",
			"C ⊆ port_darts(V)",
			BySets(openings, port_map.PortOpenDef.At(V, σ)))
		a.Do(Funext())
		f := a.FixAs[dart]("f")
		a.Cases(a.TermAs[Bool]("f ∈ port_darts(V)"))
		a.When(
			"at a dart f, by whether it is an opening of C",
			func(b *Argument, isDart Fact) {
				b.Cases(b.TermAs[Bool]("f ∈ C"))
				b.When(
					"an opening of C keeps the value of the unit",
					func(c *Argument, inC Fact) {
						c.Show(
							"the antisymmetrization is the unit itself there",
							By(isDart, inC))
					})
				b.Otherwise(
					"a dart off C is not d, and neither is its mate",
					func(c *Argument, offC Fact) {
						outside := c.Have(
							"f is a dart off C",
							"f ∈ port_darts(V) ∖ C",
							BySets(isDart, offC))
						mate := c.Have(
							"so its mate is a dart off C",
							"σ(f) ∈ port_darts(V) ∖ C ∧ σ(σ(f)) = f",
							By(mapped, openings, outside, port_map.PortMateOffOpenings.At(V, σ, C, f)))
						notD := c.Have(
							"the mate of f is not the opening d",
							"σ(f) ≠ d",
							BySets(mate, opening))
						c.Show(
							"both units vanish there",
							ByArith(isDart, offC, notD))
					})
			})
		a.Otherwise(
			"off the darts antisymmetrization is zero, and f is not the dart d",
			func(b *Argument, off Fact) {
				notD := b.Have(
					"f is not the opening d, which is a dart",
					"f ≠ d",
					BySets(opening, inDarts, off))
				b.Show(
					"both sides vanish",
					By(off, notD))
			})
	})
	pairedUnit := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"d ∈ port_darts(V) ∖ C",
		},
		Conclusion: "(λf:prod(num, num). " +
			"    «antisymmetrization»(V, σ, C, λe:prod(num, num). «coordinate unit»(d, e), f)) = " +
			"λe:prod(num, num). «coordinate unit»(d, e) - «coordinate unit»(σ(d), e)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		d *Expr[dart],
		mapped, openings, outside Fact,
	) {
		mate := a.Have(
			"the mate of d is a dart off C, whose mate is d",
			"σ(d) ∈ port_darts(V) ∖ C ∧ σ(σ(d)) = d",
			By(mapped, openings, outside, port_map.PortMateOffOpenings.At(V, σ, C, d)))
		both := a.Have(
			"both darts of the pair are darts off C",
			"d ∈ port_darts(V) ∧ d ∉ C ∧ σ(d) ∈ port_darts(V) ∧ σ(d) ∉ C",
			BySets(outside, mate))
		a.Do(Funext())
		f := a.FixAs[dart]("f")
		a.Cases(a.TermAs[Bool]("f ∈ port_darts(V)"))
		a.When(
			"at a dart f, by whether it is an opening of C",
			func(b *Argument, isDart Fact) {
				b.Cases(b.TermAs[Bool]("f ∈ C"))
				b.When(
					"an opening of C is neither d nor its mate",
					func(c *Argument, inC Fact) {
						notMate := c.Have(
							"the opening f is not the mate of d",
							"f ≠ σ(d)",
							By(Normalized, inC, both))
						c.Show(
							"both units vanish there",
							ByArith(isDart, inC, notMate))
					})
				b.Otherwise(
					"off C the antisymmetrized unit takes its difference with the unit at the mate",
					func(c *Argument, offC Fact) {
						fOutside := c.Have(
							"f is a dart off C",
							"f ∈ port_darts(V) ∖ C",
							BySets(isDart, offC))
						fMate := c.Have(
							"so its mate is a dart off C, whose mate is f",
							"σ(f) ∈ port_darts(V) ∖ C ∧ σ(σ(f)) = f",
							By(mapped, openings, fOutside, port_map.PortMateOffOpenings.At(V, σ, C, f)))
						swap := c.Have(
							"the mate of f is d exactly when f is the mate of d",
							"σ(f) = d ⇔ f = σ(d)",
							By(Normalized, mate, fMate))
						c.Show(
							"so the difference reads the unit at d less that at its mate",
							By(isDart, offC, swap))
					})
			})
		a.Otherwise(
			"off the darts everything vanishes, d and its mate being darts",
			func(b *Argument, off Fact) {
				apart := b.Have(
					"f is neither d nor its mate",
					"f ≠ d ∧ f ≠ σ(d)",
					By(Normalized, off, both))
				b.Show(
					"both sides vanish",
					ByArith(off, apart))
			})
	})
	kernelFlows := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀u:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"«dart balance map»(V, σ, C, u) = free_module_record(real_ring, V).zero",
		},
		Conclusion: "port_flow(V, σ, C, λd:prod(num, num). «antisymmetrization»(V, σ, C, u, d))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		u *Arrow[dart, Real],
		mapped, openings, balanced Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
		opposite := a.Have(
			"the antisymmetrized field changes sign across each pair off C",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
					"d ∉ C",
				},
				Conclusion: "«antisymmetrization»(V, σ, C, u, d) = -«antisymmetrization»(V, σ, C, u, σ(d))",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				off := b.Assume()
				b.Show(
					"each pair off C carries opposite values",
					BySets(off, mapped, openings, At(opposes, V, σ, C, u, d)))
			}))
		zero := a.Have(
			"the zero of the vertex module vanishes everywhere",
			"free_module_record(real_ring, V).zero = λv:num. real_of_num(0)",
			By(
				Normalized,
				free_module.FreeModuleRecordDef.At(ring, V),
				real_ring.RealRingDef,
				function_module.FunZeroDef))
		balance := a.Have(
			"its divergence is zero, so it sums to zero around each vertex",
			"∀v:num. v ∈ V ⇒ Σ_{i<4} «antisymmetrization»(V, σ, C, u, (v, i)) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("v")
				inV := b.Assume()
				b.Show(
					"read the vanishing divergence at v",
					By(inV, balanced, zero, functions.ComposeApply))
			}))
		a.Show(
			"opposite across the pairs and balanced at the vertices, it is a flow",
			By(
				opposite,
				balance,
				port_map.PortFlowDef.At(
					V,
					σ,
					C,
					a.TermAs[Fun[dart, Real]]("λd:prod(num, num). «antisymmetrization»(V, σ, C, u, d)"))))
	})
	factorization := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀w:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"∀y:(prod(num, num) → real). port_flow(V, σ, C, y) ⇒ «dot functional»(port_darts(V), w, y) = &0",
		},
		Conclusion: "∃h:((num → real) → real). " +
			"    module_homomorphism(real_ring, " +
			"        free_module_record(real_ring, V), " +
			"        regular_module(real_ring), " +
			"        h) ∧ " +
			"    (∀u:(prod(num, num) → real). " +
			"        u ∈ free_module_record(real_ring, port_darts(V)).carrier ⇒ " +
			"        h(«dart balance map»(V, σ, C, u)) = «skew pairing»(V, σ, C, w, u))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		w *Arrow[dart, Real],
		mapped, openings, orthogonal Fact,
	) {
		ring := a.TermAs[module_record.RingOps[Real]]("real_ring")
		dartModule := a.TermAs[module_record.ModuleOps[Real, Fun[dart, Real]]](
			"free_module_record(real_ring, port_darts(V))")
		antisymmetrize := a.TermAs[Fun2[Fun[dart, Real], dart, Real]](
			"λu:(prod(num, num) → real). λd:prod(num, num). «antisymmetrization»(V, σ, C, u, d)")
		finite := a.Have(
			"a port map has finitely many vertices and darts",
			"finite(V) ∧ finite(port_darts(V))",
			By(mapped, port_map.PortMapOnDef.At(V, σ), port_map.PortDartsFinite.At(V)))
		antisymmetric := a.Have(
			"antisymmetrization is linear on the dart module",
			"module_homomorphism(real_ring, "+
				"    free_module_record(real_ring, port_darts(V)), "+
				"    free_module_record(real_ring, port_darts(V)), "+
				"    λu:(prod(num, num) → real). λd:prod(num, num). «antisymmetrization»(V, σ, C, u, d))",
			By(mapped, At(antisymmetrizationLinear, V, σ, C)))
		balanceLinear := a.Have(
			"so is its vertex divergence",
			"module_homomorphism(real_ring, "+
				"    free_module_record(real_ring, port_darts(V)), "+
				"    free_module_record(real_ring, V), "+
				"    «dart balance map»(V, σ, C))",
			By(
				finite,
				antisymmetric,
				At(divergenceLinear, V),
				module_homomorphism.HomCompose.At(
					ring,
					dartModule,
					dartModule,
					a.TermAs[module_record.ModuleOps[Real, Fun[Nat, Real]]]("free_module_record(real_ring, V)"),
					antisymmetrize,
					a.TermAs[Fun2[Fun[dart, Real], Nat, Real]](
						"λu:(prod(num, num) → real). λv:num. «vertex divergence»(V, u, v)"))))
		skewLinear := a.Have(
			"and so is the pairing of w with it",
			"module_homomorphism(real_ring, "+
				"    free_module_record(real_ring, port_darts(V)), "+
				"    regular_module(real_ring), "+
				"    «skew pairing»(V, σ, C, w))",
			By(
				finite,
				antisymmetric,
				At(pairingLinear, a.TermAs[Set[dart]]("port_darts(V)"), w),
				module_homomorphism.HomCompose.At(
					ring,
					dartModule,
					dartModule,
					a.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)"),
					antisymmetrize,
					a.TermAs[Fun[Fun[dart, Real], Real]](
						"λu:(prod(num, num) → real). «dot functional»(port_darts(V), w, u)"))))
		killed := a.Have(
			"a field of zero divergence antisymmetrizes to a flow, with which w pairs to zero",
			"group_kernel(free_module_record(real_ring, V).zero, "+
				"    free_module_record(real_ring, port_darts(V)).carrier, "+
				"    «dart balance map»(V, σ, C)) ⊆ "+
				"group_kernel(regular_module(real_ring).zero, "+
				"    free_module_record(real_ring, port_darts(V)).carrier, "+
				"    «skew pairing»(V, σ, C, w))",
			Simp(Fwd(set_basic.SubsetDef), Fwd(group_homomorphism.GroupKernelDef)),
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[dart, Real]]("u")
				inKernel := b.Assume()
				flow := b.Have(
					"zero divergence makes the antisymmetrized field a flow",
					"port_flow(V, σ, C, λd:prod(num, num). «antisymmetrization»(V, σ, C, u, d))",
					By(mapped, openings, inKernel, At(kernelFlows, V, σ, C, u)))
				b.Show(
					"w pairs to zero with it",
					By(
						inKernel,
						flow,
						orthogonal,
						functions.ComposeApply,
						module_record.RegularModuleDef.At(ring),
						real_ring.RealRingDef))
			}))
		subfield := a.Have(
			"the reals are a field",
			"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
			By(real_field.RealFieldRing, field.FieldRingSubfield.Read(real_field.FieldOn)))
		a.Show(
			"over a field a linear map that vanishes on the kernel of another factors through it",
			By(subfield, killed, balanceLinear, skewLinear, free_module.HomFactorsThroughKernel))
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		w *Arrow[dart, Real],
		mapped, openings, orthogonal Fact,
	) {
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		h, factored := a.ObtainAs[Fun[Fun[Nat, Real], Real]](
			"pairing w with an antisymmetrized field factors through its divergence as a linear h",
			"∃h:((num → real) → real). "+
				"    module_homomorphism(real_ring, "+
				"        free_module_record(real_ring, V), "+
				"        regular_module(real_ring), "+
				"        h) ∧ "+
				"    (∀u:(prod(num, num) → real). "+
				"        u ∈ free_module_record(real_ring, port_darts(V)).carrier ⇒ "+
				"        h(«dart balance map»(V, σ, C, u)) = «skew pairing»(V, σ, C, w, u))",
			By(mapped, openings, orthogonal, At(factorization, V, σ, C, w)))
		linear := a.Conjuncts(
			factored,
			"h is linear on the vertex functions",
			"h after the divergence is the pairing with w")
		finite := a.Have(
			"a port map has finitely many vertices and darts",
			"finite(V) ∧ finite(port_darts(V))",
			By(mapped, port_map.PortMapOnDef.At(V, σ), port_map.PortDartsFinite.At(V)))
		a.Take(a.TermAs[Fun[Nat, Real]]("λv:num. h(λe:num. «coordinate unit»(v, e))"))
		atOpenings := a.Have(
			"at an opening of C, w is h at the unit of its vertex",
			"∀d:prod(num, num). d ∈ C ⇒ w(d) = h(λe:num. «coordinate unit»(fst(d), e))",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				opening := b.Assume()
				unit := b.TermAs[Fun[dart, Real]]("λe:prod(num, num). «coordinate unit»(d, e)")
				isDart := b.Have(
					"an opening of C is a dart",
					"d ∈ port_darts(V)",
					BySets(openings, opening, port_map.PortOpenDef.At(V, σ)))
				inModule := b.Have(
					"its unit lies in the dart module",
					"(λe:prod(num, num). «coordinate unit»(d, e)) ∈ "+
						"free_module_record(real_ring, port_darts(V)).carrier",
					By(finite, isDart, At(unitIn, darts, d)))
				fixed := b.Have(
					"the unit of an opening antisymmetrizes to itself",
					"(λf:prod(num, num). "+
						"    «antisymmetrization»(V, σ, C, λe:prod(num, num). «coordinate unit»(d, e), f)) = "+
						"λe:prod(num, num). «coordinate unit»(d, e)",
					By(mapped, openings, opening, At(openingUnit, V, σ, C, d)))
				pairing := b.Have(
					"so its pairing with w reads w(d)",
					"«skew pairing»(V, σ, C, w, λe:prod(num, num). «coordinate unit»(d, e)) = w(d)",
					By(fixed, isDart, functions.ComposeApply, At(pairingOnUnit, darts, w, d)))
				divergence := b.Have(
					"and its divergence is the unit of its vertex",
					"«dart balance map»(V, σ, C, λe:prod(num, num). «coordinate unit»(d, e)) = "+
						"λe:num. «coordinate unit»(fst(d), e)",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(fixed)),
					By(isDart, At(unitDivergence, V, d)))
				b.Show(
					"h after the divergence is the pairing",
					By(divergence, pairing, linear[1].At(unit), inModule))
			}))
		acrossPairs := a.Have(
			"across a pair off C, the difference of w is that of h at the units of the two vertices",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V) ∖ C"},
				Conclusion: "w(d) - w(σ(d)) = " +
					"h(λe:num. «coordinate unit»(fst(d), e)) - h(λe:num. «coordinate unit»(fst(σ(d)), e))",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				outside := b.Assume()
				mated := b.TermAs[dart]("σ(d)")
				unit := b.TermAs[Fun[dart, Real]]("λe:prod(num, num). «coordinate unit»(d, e)")
				mateUnit := b.TermAs[Fun[dart, Real]]("λe:prod(num, num). «coordinate unit»(σ(d), e)")
				vertexUnit := b.TermAs[Fun[Nat, Real]]("λe:num. «coordinate unit»(fst(d), e)")
				mateVertexUnit := b.TermAs[Fun[Nat, Real]]("λe:num. «coordinate unit»(fst(σ(d)), e)")
				vertexModule := b.TermAs[module_record.ModuleOps[Real, Fun[Nat, Real]]](
					"free_module_record(real_ring, V)")
				regular := b.TermAs[module_record.ModuleOps[Real, Real]]("regular_module(real_ring)")
				ends := b.Have(
					"d and its mate are darts",
					"d ∈ port_darts(V) ∧ σ(d) ∈ port_darts(V)",
					BySets(mapped, openings, outside, port_map.PortMateOffOpenings.At(V, σ, C, d)))
				units := b.Have(
					"their units lie in the dart module",
					"(λe:prod(num, num). «coordinate unit»(d, e)) ∈ "+
						"free_module_record(real_ring, port_darts(V)).carrier ∧ "+
						"(λe:prod(num, num). «coordinate unit»(σ(d), e)) ∈ "+
						"free_module_record(real_ring, port_darts(V)).carrier",
					By(finite, ends, At(unitIn, darts, d), At(unitIn, darts, mated)))
				antisymmetrized := b.Have(
					"the unit of d antisymmetrizes to its difference with the unit of the mate",
					"(λf:prod(num, num). "+
						"    «antisymmetrization»(V, σ, C, λe:prod(num, num). «coordinate unit»(d, e), f)) = "+
						"λe:prod(num, num). «coordinate unit»(d, e) - «coordinate unit»(σ(d), e)",
					By(mapped, openings, outside, At(pairedUnit, V, σ, C, d)))
				divergence := b.Have(
					"whose divergence is the difference of the units of the two vertices",
					"(λv:num. "+
						"    «vertex divergence»(V, "+
						"        λe:prod(num, num). «coordinate unit»(d, e) - «coordinate unit»(σ(d), e), "+
						"        v)) = "+
						"λj:num. «coordinate unit»(fst(d), j) - «coordinate unit»(fst(σ(d)), j)",
					By(
						finite,
						ends,
						units,
						At(divergenceLinear, V),
						At(
							homDifference,
							darts,
							vertexModule,
							b.TermAs[Fun2[Fun[dart, Real], Nat, Real]](
								"λu:(prod(num, num) → real). λv:num. «vertex divergence»(V, u, v)"),
							unit,
							mateUnit),
						At(difference, V, vertexUnit, mateVertexUnit),
						At(unitDivergence, V, d),
						At(unitDivergence, V, mated)))
				pairing := b.Have(
					"and whose pairing with w is the difference of w at d and at its mate",
					"«dot functional»(port_darts(V), "+
						"    w, "+
						"    λe:prod(num, num). «coordinate unit»(d, e) - «coordinate unit»(σ(d), e)) = "+
						"w(d) - w(σ(d))",
					By(
						finite,
						ends,
						units,
						At(pairingLinear, darts, w),
						At(
							homDifference,
							darts,
							regular,
							b.TermAs[Fun[Fun[dart, Real], Real]](
								"λu:(prod(num, num) → real). «dot functional»(port_darts(V), w, u)"),
							unit,
							mateUnit),
						At(scalarDifference, b.TermAs[Real]("w(d)"), b.TermAs[Real]("w(σ(d))")),
						At(pairingOnUnit, darts, w, d),
						At(pairingOnUnit, darts, w, mated)))
				vertices := b.Have(
					"the two vertices lie in V",
					"fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
					By(ends, port_map.PortDartMember.At(V, d), port_map.PortDartMember.At(V, mated)))
				vertexUnits := b.Have(
					"so their units lie in the vertex module",
					"(λe:num. «coordinate unit»(fst(d), e)) ∈ free_module_record(real_ring, V).carrier ∧ "+
						"(λe:num. «coordinate unit»(fst(σ(d)), e)) ∈ free_module_record(real_ring, V).carrier",
					By(
						finite,
						vertices,
						At(unitIn, V, b.TermAs[Nat]("fst(d)")),
						At(unitIn, V, b.TermAs[Nat]("fst(σ(d))"))))
				linearH := b.Have(
					"h is linear, so it takes the difference of the vertex units to the difference of its values",
					"h(λj:num. «coordinate unit»(fst(d), j) - «coordinate unit»(fst(σ(d)), j)) = "+
						"h(λe:num. «coordinate unit»(fst(d), e)) - h(λe:num. «coordinate unit»(fst(σ(d)), e))",
					By(
						linear[0],
						vertexUnits,
						At(homDifference, V, regular, h, vertexUnit, mateVertexUnit),
						At(
							scalarDifference,
							b.TermAs[Real]("h(λe:num. «coordinate unit»(fst(d), e))"),
							b.TermAs[Real]("h(λe:num. «coordinate unit»(fst(σ(d)), e))"))))
				atUnit := b.Have(
					"h after the divergence is the pairing, at the unit of d",
					"h(«dart balance map»(V, σ, C, λe:prod(num, num). «coordinate unit»(d, e))) = "+
						"«skew pairing»(V, σ, C, w, λe:prod(num, num). «coordinate unit»(d, e))",
					By(units, linear[1]))
				b.Show(
					"read through the antisymmetrized unit, its divergence and its "+
						"pairing, that is the difference of h against the difference of w",
					atUnit.Simp(Fwd(functions.ComposeApply), Fwd(antisymmetrized), Fwd(divergence), Fwd(pairing)),
					By(linearH, atUnit))
			}))
		a.Show(
			"the vertex potential v ↦ h(unit at v) gives w at "+
				"the openings and its differences across the pairs",
			By(atOpenings, acrossPairs))
	})
}
