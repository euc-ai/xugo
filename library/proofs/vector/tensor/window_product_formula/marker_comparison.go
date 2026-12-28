package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowMarkerComparisonPair — even with an arbitrary set of permitted
// slopes, two marker tests can be compared in a single system at scale one.
// Only the ends of their sectors need to be retained.
var WindowMarkerComparisonPair = windowMarkerComparisonPairThm{family.Add(registry.ProofEntry{
	Name: "WindowMarkerComparisonPair",
	Key:  "prop_adac6785ae0a1869",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀T U:window_test.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_marker_test_on(K, Θ, T)",
			"window_marker_test_on(K, Θ, U)",
		},
		Conclusion: "∃Φ:set(real). " +
			"∃Ω:((complex → bool) → (num → window_system(num)) → bool). " +
			"∃E:((complex → bool) → ((num → window_system(num)) → real) → real). " +
			"    window_zero_cost(H, K, Φ, V, C) ∧ " +
			"    window_comparison(H, K, Φ, V, C, &1, Ω, E) ∧ " +
			"    window_marker_test_on(K, Φ, T) ∧ " +
			"    window_marker_test_on(K, Φ, U)",
		Abbrev: Abbrev{
			{Name: "covers", Text: "λR:window_test. λX:set(real). ∀i:num. " +
				"    fst(R.sector(i)) ∈ X ∧ " +
				"    snd(R.sector(i)) ∈ X ∧ " +
				"    fst(R.mask_type(i)) ∈ X ∧ " +
				"    snd(R.mask_type(i)) ∈ X ∧ " +
				"    fst(R.mask_across(i)) ∈ X ∧ " +
				"    snd(R.mask_across(i)) ∈ X ∧ " +
				"    fst(R.window_type(i)) ∈ X ∧ " +
				"    snd(R.window_type(i)) ∈ X ∧ " +
				"    fst(R.window_across(i)) ∈ X ∧ " +
				"    snd(R.window_across(i)) ∈ X"},
			{Name: "small", Text: "Θ ∩ (A ∪ B)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		widen := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀Θ Φ:set(real). ∀T:window_test.",
			Hypotheses: []string{"Θ ⊆ Φ", "window_test_on(K, Θ, T)"},
			Conclusion: "window_test_on(K, Φ, T)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			Θ, Φ *Expr[Set[Real]],
			T *Expr[WindowTest],
			subset, test Fact,
		) {
			allowed := a.Have(
				"Every permitted slope remains permitted",
				"∀x:real. x ∈ Θ ⇒ x ∈ Φ",
				BySets(subset))
			clauses := a.Simplified(test, Fwd(WindowTestOnDef))
			a.Show(
				"Only the conditions on sector ends use the slope set",
				Simp(Fwd(WindowTestOnDef)),
				By(allowed, clauses))
		})
		restrict := ctx.Lemma(Statement{
			Binders: "∀H:(site_tensor(complex, num → real) → real). " +
				"∀K:field_ops(complex). " +
				"∀Θ Φ:set(real). " +
				"∀V:set(set(num)). " +
				"∀C:(window_test → real).",
			Hypotheses: []string{"window_zero_cost(H, K, Θ, V, C)", "Φ ⊆ Θ"},
			Conclusion: "window_zero_cost(H, K, Φ, V, C)",
		}, func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ, Φ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			cost, subset Fact,
		) {
			served := a.Have(
				"Each test for the smaller set was served already",
				"∀T:window_test. window_test_on(K, Φ, T) ⇒ window_test_on(K, Θ, T)",
				By(subset, At(widen, K, Φ, Θ)))
			original := a.Simplified(cost, Fwd(WindowZeroCostDef))
			a.Show(
				"The same systems and cost meet the restricted requirements",
				Simp(Fwd(WindowZeroCostDef)),
				By(served, original))
		})
		endpoints := ctx.Lemma("∀f:(num → prod(real, real)). ∃A:set(real). "+
			"    countable(A) ∧ (∀i:num. fst(f(i)) ∈ A ∧ snd(f(i)) ∈ A)",
			func(a *Argument, f *Arrow[Nat, Prod[Real, Real]]) {
				a.Take(
					a.TermAs[Set[Real]]("image(λi:num. fst(f(i)), 𝕌⟨A:num⟩) ∪ image(λi:num. snd(f(i)), 𝕌⟨A:num⟩)"))
				count := a.Have(
					"The two coordinate images have countable union",
					"countable(image(λi:num. fst(f(i)), 𝕌⟨A:num⟩) ∪ image(λi:num. snd(f(i)), 𝕌⟨A:num⟩))",
					By(cardinal.NumCountable, cardinal.CountableImage, cardinal.CountableUnion))
				a.Show(
					"Each endpoint is in its coordinate image",
					BySets(count))
			})
		slopes := ctx.Lemma("∀T:window_test. ∃A:set(real). countable(A) ∧ «covers»(T, A)", func(
			a *Argument,
			T *Expr[WindowTest],
		) {
			_, variables := a.Obtain(
				"Collect the ends of the variable sectors",
				"∃A:set(real). countable(A) ∧ (∀i:num. fst(T.sector(i)) ∈ A ∧ snd(T.sector(i)) ∈ A)",
				By(At(endpoints, a.TermAs[Fun[Nat, Prod[Real, Real]]]("T.sector"))))
			_, masks := a.Obtain(
				"Collect the ends of the mask types",
				"∃B:set(real). countable(B) ∧ (∀i:num. fst(T.mask_type(i)) ∈ B ∧ snd(T.mask_type(i)) ∈ B)",
				By(At(endpoints, a.TermAs[Fun[Nat, Prod[Real, Real]]]("T.mask_type"))))
			_, innerMasks := a.Obtain(
				"Collect the ends of the mask interiors",
				"∃C:set(real). countable(C) ∧ (∀i:num. fst(T.mask_across(i)) ∈ C ∧ snd(T.mask_across(i)) ∈ C)",
				By(At(endpoints, a.TermAs[Fun[Nat, Prod[Real, Real]]]("T.mask_across"))))
			_, windows := a.Obtain(
				"Collect the ends of the window types",
				"∃D:set(real). countable(D) ∧ (∀i:num. fst(T.window_type(i)) ∈ D ∧ snd(T.window_type(i)) ∈ D)",
				By(At(endpoints, a.TermAs[Fun[Nat, Prod[Real, Real]]]("T.window_type"))))
			_, innerWindows := a.Obtain(
				"Collect the ends of the window interiors",
				"∃E:set(real). countable(E) ∧ (∀i:num. fst(T.window_across(i)) ∈ E ∧ snd(T.window_across(i)) ∈ E)",
				By(At(endpoints, a.TermAs[Fun[Nat, Prod[Real, Real]]]("T.window_across"))))

			a.Take(a.TermAs[Set[Real]]("A ∪ B ∪ C ∪ D ∪ E"))
			count := a.Have(
				"Their union is countable",
				"countable(A ∪ B ∪ C ∪ D ∪ E)",
				By(variables, masks, innerMasks, windows, innerWindows, cardinal.CountableUnion))
			a.Show(
				"The union covers every sector in the table",
				BySets(count, variables, masks, innerMasks, windows, innerWindows))
		})
		retain := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀Θ Φ A:set(real). ∀T:window_test.",
			Hypotheses: []string{"window_marker_test_on(K, Θ, T)", "«covers»(T, A)", "Θ ∩ A ⊆ Φ"},
			Conclusion: "window_marker_test_on(K, Φ, T)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			Θ, Φ, A *Expr[Set[Real]],
			T *Expr[WindowTest],
			marker, cover, subset Fact,
		) {
			allowed := a.Have(
				"The covered slopes still belong to the smaller set",
				"∀x:real. x ∈ Θ ∧ x ∈ A ⇒ x ∈ Φ",
				BySets(subset))
			conditions := a.Simplified(marker, Fwd(WindowMarkerTestOnDef), Fwd(WindowTestOnDef))
			a.Show(
				"All active endpoints are covered and the marker conditions persist",
				Simp(Fwd(WindowMarkerTestOnDef), Fwd(WindowTestOnDef)),
				By(allowed, cover, conditions))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			T, U *Expr[WindowTest],
			cost, first, second Fact,
		) {
			A, left := a.ObtainAs[Set[Real]](
				"Cover the first test",
				"∃A:set(real). countable(A) ∧ «covers»(T, A)",
				By(At(slopes, T)))
			B, right := a.ObtainAs[Set[Real]](
				"Cover the second test",
				"∃B:set(real). countable(B) ∧ «covers»(U, B)",
				By(At(slopes, U)))
			Φ := a.TermAs[Set[Real]]("«small»")
			union := a.Have(
				"The joint list of slopes is countable",
				"countable(A ∪ B)",
				By(left, right, cardinal.CountableUnion))
			inclusions := a.Have(
				"Keep the permitted part of both covers",
				"«small» ⊆ (A ∪ B) ∧ «small» ⊆ Θ ∧ Θ ∩ A ⊆ «small» ∧ Θ ∩ B ⊆ «small»",
				BySets())
			count := a.Have(
				"The retained slopes form a countable set",
				"countable(«small»)",
				By(union, inclusions, cardinal.CountableSubset.At(Φ, a.TermAs[Set[Real]]("A ∪ B"))))
			restricted := a.Have(
				"The cost restricts",
				"window_zero_cost(H, K, «small», V, C)",
				By(cost, inclusions, At(restrict, H, K, Θ, Φ, V, C)))
			leftOn := a.Have(
				"The first marker test survives",
				"window_marker_test_on(K, «small», T)",
				By(first, inclusions, left, At(retain, K, Θ, Φ, A, T)))
			rightOn := a.Have(
				"The second marker test survives",
				"window_marker_test_on(K, «small», U)",
				By(second, inclusions, right, At(retain, K, Θ, Φ, B, U)))
			systems := a.Have(
				"Comparison is available at every positive scale",
				Statement{
					Binders: "∀κ:real.",
					Hypotheses: []string{
						"&0 < κ",
					},
					Conclusion: "∃Ω:(set(complex) → set(num → window_system(num))). " +
						"∃E:(set(complex) → ((num → window_system(num)) → real) → real). " +
						"    window_comparison(H, K, «small», V, C, κ, Ω, E)",
				},
				By(cost, count, inclusions, WindowZeroCostComparison.At(H, K, Θ, Φ, V, C)))
			_, _, one := a.Obtain2(
				"Use scale one",
				"∃Ω:(set(complex) → set(num → window_system(num))). "+
					"∃E:(set(complex) → ((num → window_system(num)) → real) → real). "+
					"    window_comparison(H, K, «small», V, C, &1, Ω, E)",
				ByArith(systems.At(a.TermAs[Real]("&1"))))
			a.Show(
				"Both tests use this single comparison system",
				Witness(Φ),
				By(restricted, leftOn, rightOn, one))
		})
	}),
})}
