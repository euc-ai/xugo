package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateFragmentsCongruent — changing either tempered input within its
// congruence class at every depth preserves the class of a gate fragment.
// Realize both fragments on the same two leaves and divide the desired
// gain in depth by the positive factor of that path.
var GateFragmentsCongruent = gateFragmentsCongruentThm{family.Add(registry.ProofEntry{
	Name: "GateFragmentsCongruent",
	Key:  "prop_bea030cc8d4f137f",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y Z:(D → group_ops(num)). " +
			"∀β:(D → num → num → num). " +
			"∀I J L:prod(real, real). " +
			"∀f g u v y w:(D → (num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"sector_between(I, L, J)",
			"{i:D | " +
				"    abelian_group_on(Z(i)) ∧ finite(Z(i).carrier) ∧ gate_biadditive(X(i), Y(i), Z(i), β(i))} ∈ " +
				"U",
			"probe_limit_tempered(U, K, ν, p, C, X, I, f)",
			"probe_limit_tempered(U, K, ν, p, C, X, I, u)",
			"∀d:real. probe_limit_congruent(U, K, ν, p, C, X, I, f, u, d)",
			"probe_limit_tempered(U, K, ν, p, C, Y, J, g)",
			"probe_limit_tempered(U, K, ν, p, C, Y, J, v)",
			"∀d:real. probe_limit_congruent(U, K, ν, p, C, Y, J, g, v, d)",
			"probe_limit_fragment(U, K, ν, p, C, Z, sector_hull(I, J), L, «product»(f, g), y)",
			"probe_limit_fragment(U, K, ν, p, C, Z, sector_hull(I, J), L, «product»(u, v), w)",
		},
		Conclusion: "probe_limit_congruent(U, K, ν, p, C, Z, L, y, w, h)",
		Abbrev: Abbrev{
			{Name: "product", Text: "λF:(D → (num → num) → num). " +
				"λG:(D → (num → num) → num). " +
				"λi:D. " +
				"λx:(num → num). " +
				"    β(i, F(i, x), G(i, x))"},
			{Name: "gate", Text: "term_gate(β, Z, L, term_leaf(0), term_leaf(1))"},
			{Name: "groups", Text: "λm:num. COND(m = 0, X, Y)"},
			{Name: "sectors", Text: "λm:num. COND(m = 0, I, J)"},
			{Name: "first", Text: "λm:num. COND(m = 0, f, g)"},
			{Name: "second", Text: "λm:num. COND(m = 0, u, v)"},
			{Name: "tap", Text: "λm:num. λi:D. probe_tap(K(i), «groups»(m, i), «sectors»(m), depth_site(a))"},
			{Name: "σ", Text: "term_path_factor(«sectors», «gate»)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			suppliedBelow := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀X:(D → group_ops(num)). " +
					"∀I:prod(real, real). " +
					"∀f:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_context(U, K, ν, C)",
					"probe_limit_tempered(U, K, ν, p, C, X, I, f)",
				},
				Conclusion: "∃t:real. ∀s:real. " +
					"    s ≤ t ⇒ probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I, depth_site(s)), f)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					X *Arrow[D, GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					f *Arrow2[D, Fun[Nat, Nat], Nat],
					system, contexts, tempered Fact,
				) {
					parts := a.Conjuncts(
						a.Unfolded(tempered, ProbeLimitTemperedDef),
						"the sector is nondegenerate",
						"the groups are finite abelian on a large set",
						"the value is a sector argument",
						"some depth supplies its tap")
					t, tapped := a.UnpackAs[Real](parts[3], "t")
					a.Take(t)
					s := a.FixAs[Real]("s")
					shallower := a.Assume()
					indices := a.Have(
						"the sector and group conditions hold together on a large set",
						"{i:D | fst(I) < snd(I) ∧ abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ∈ U",
						By(parts[0], parts[1]))
					a.Show(
						"every shallower tap is supplied",
						By(
							system,
							contexts,
							indices,
							shallower,
							parts[2],
							tapped,
							probe_limit.ProbeLimitTapShallower.At(
								U, K, ν, p, C, X, a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"), f, s, t)))
				})
			realize := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀X Y Z:(D → group_ops(num)). " +
					"∀β:(D → num → num → num). " +
					"∀I J L:prod(real, real). " +
					"∀f g y:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_tempered(U, K, ν, p, C, X, I, f)",
					"probe_limit_tempered(U, K, ν, p, C, Y, J, g)",
					"probe_limit_fragment(U, K, ν, p, C, Z, sector_hull(I, J), L, «product»(f, g), y)",
				},
				Conclusion: "∃r:(gate_term(D) → D → (num → num) → num). " +
					"    term_realized(U, K, ν, p, C, «groups», «sectors», «first», r, «gate») ∧ r(«gate») = y",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					X, Y, Z *Arrow[D, GroupOps[Nat]],
					β *Expr[Fun3[D, Nat, Nat, Nat]],
					I, J, L *Expr[Prod[Real, Real]],
					f, g, y *Arrow2[D, Fun[Nat, Nat], Nat],
					system, left, right, fragment Fact,
				) {
					data := a.Conjuncts(
						a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
						"the indices carry an ultrafilter",
						"the scale is unbounded",
						"the tensor functionals hold on a large set")
					a.Take(a.TermAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]](
						"λq:gate_term(D). COND(term_leaf(0) = q, f, COND(term_leaf(1) = q, g, y))"))
					a.Show(
						"the distinct leaves read f and g, and the gate reads "+
							"the given fragment, the whole index set being large",
						Simp(Fwd(TermRealizedDef), Fwd(TermSectorDef), Fwd(GateTermData.Distinct), Fwd(GateTermData.Inj)),
						ByArith(data[0], ultrafilter.UltraUniverse.At(U), left, right, fragment))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					X, Y, Z *Arrow[D, GroupOps[Nat]],
					β *Expr[Fun3[D, Nat, Nat, Nat]],
					I, J, L *Expr[Prod[Real, Real]],
					f, g, u, v, y, w *Arrow2[D, Fun[Nat, Nat], Nat],
					h *Expr[Real],
					system, contexts, between, gateLaw, tempF, tempU, alongX Fact,
					tempG, tempV, alongY, fragmentY, fragmentW Fact,
				) {
					formed := a.Have(
						"the gate joins two valid leaves with its sector between theirs",
						"term_formed(U, «groups», «sectors», {0, 1}, «gate»)",
						Derive(func(b *Argument) {
							first := b.Unfolded(tempF, ProbeLimitTemperedDef)
							second := b.Unfolded(tempG, ProbeLimitTemperedDef)
							b.Show(
								"temperedness gives both leaf conditions and the gate law supplies the root",
								Simp(Fwd(TermFormedDef), Fwd(TermGroupDef), Fwd(TermSectorDef), Fwd(set_basic.InInsert)),
								ByArith(first, second, between, gateLaw))
						}))
					r1, first := a.UnpackAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]](
						GroupPremises(
							system, tempF, tempG, fragmentY, At(realize, U, K, ν, p, C, X, Y, Z, β, I, J, L, f, g, y)),
						"r₁")
					firstValue := a.Conjuncts(
						first,
						"the first realization uses f and g",
						"its root is y")
					r2, second := a.UnpackAs[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]](
						GroupPremises(
							system, tempU, tempV, fragmentW, At(realize, U, K, ν, p, C, X, Y, Z, β, I, J, L, u, v, w)),
						"r₂")
					secondValue := a.Conjuncts(
						second,
						"the second realization uses u and v",
						"its root is w")
					_, supplyF := a.UnpackAs[Real](
						GroupPremises(system, contexts, tempF, At(suppliedBelow, U, K, ν, p, C, X, I, f)), "t₁")
					_, supplyU := a.UnpackAs[Real](
						GroupPremises(system, contexts, tempU, At(suppliedBelow, U, K, ν, p, C, X, I, u)), "t₂")
					_, supplyG := a.UnpackAs[Real](
						GroupPremises(system, contexts, tempG, At(suppliedBelow, U, K, ν, p, C, Y, J, g)), "t₃")
					_, supplyV := a.UnpackAs[Real](
						GroupPremises(system, contexts, tempV, At(suppliedBelow, U, K, ν, p, C, Y, J, v)), "t₄")
					base, baseDef := a.LetAs[Real]("a", "min(h, min(min(t₁, t₂), min(t₃, t₄)))")
					bounds := a.Have(
						"a common depth supplies all four inputs and lies below the target",
						"a ≤ h ∧ a ≤ t₁ ∧ a ≤ t₂ ∧ a ≤ t₃ ∧ a ≤ t₄",
						ByArith(baseDef))
					inputs := a.Have(
						"at each leaf both values are supplied at a and congruent at every shifted depth",
						Statement{
							Binders:    "∀b:real. ∀m:num.",
							Hypotheses: []string{"m ∈ {0, 1}"},
							Conclusion: "probe_limit_supplied(U, K, ν, p, C, «tap»(m), «first»(m)) ∧ " +
								"probe_limit_supplied(U, K, ν, p, C, «tap»(m), «second»(m)) ∧ " +
								"probe_limit_congruent(U, K, ν, p, C, «groups»(m), «sectors»(m), «first»(m), «second»(m), a + b)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Real]("b")
							b.FixAs[Nat]("m")
							b.Assume()
							depth := b.TermAs[Real]("a + b")
							b.Cases(b.TermAs[Bool]("m = 0"))
							b.When(
								"the first leaf compares f with u",
								func(c *Argument, zero Fact) {
									c.Do(ByArith(zero, bounds, supplyF.At(base), supplyU.At(base), alongX.At(depth)))
								})
							b.Otherwise(
								"the other leaf compares g with v",
								func(c *Argument, nonzero Fact) {
									c.Do(ByArith(nonzero, bounds, supplyG.At(base), supplyV.At(base), alongY.At(depth)))
								})
						}))
					path := a.Have(
						"continuity transmits a positive fraction of each nonnegative gain in depth",
						Statement{
							Binders:    "∀b:real.",
							Hypotheses: []string{"&0 ≤ b"},
							Conclusion: "probe_limit_congruent(U, " +
								"    K, " +
								"    ν, " +
								"    p, " +
								"    C, " +
								"    term_group(«groups», «gate»), " +
								"    term_sector(«sectors», «gate»), " +
								"    r₁(«gate»), " +
								"    r₂(«gate»), " +
								"    a + «σ» * b) ∧ " +
								"&0 < «σ»",
						},
						Derive(func(b *Argument) {
							gain := b.FixAs[Real]("b")
							nonnegative := b.Assume()
							b.Show(
								"apply path continuity to the two realizations",
								By(
									system,
									contexts,
									formed,
									nonnegative,
									inputs.At(gain),
									firstValue[0],
									secondValue[0],
									TermPathContinuity.At(U, K, ν, p, C,
										b.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«groups»"),
										b.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»"),
										b.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«first»"),
										b.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«second»"),
										b.TermAs[Set[Nat]]("{0, 1}"), b.TermAs[GateTerm[D]]("«gate»"), r1, r2, base, gain)))
						}))
					output := a.Simplified(path, Fwd(TermGroupDef), Fwd(TermSectorDef))
					positive := a.Have(
						"zero gain already gives positivity of the path factor",
						"&0 < «σ»",
						By(output.At(a.TermAs[Real]("&0"))))
					gain, gainDef := a.LetAs[Real]("b", "(h - a) / «σ»")
					reaches := a.Have(
						"divide the gap by that factor to reach h exactly",
						"&0 ≤ b ∧ a + «σ» * b = h",
						ByArith(bounds, positive, gainDef))
					target := a.Conjuncts(
						reaches,
						"the gain is admissible",
						"the resulting depth is h")
					a.Show(
						"the realized values at this depth are the two fragments",
						firstValue[1].RwRev(),
						secondValue[1].RwRev(),
						target[1].RwRev(),
						By(target[0], output.At(gain)))
				})
		}),
})}
