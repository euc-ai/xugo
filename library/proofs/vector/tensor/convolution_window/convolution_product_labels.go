package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductLabels — the truncated terms of a product context, each
// regrouped by R, restrict simultaneously to the products of the regrouped
// truncated terms of its two factors, whenever u and v change the bodies of
// the factors without moving their labels and P, Q, R regroup the changed
// bodies as they regroup the originals: the prefix and the suffix of a word
// are words of the factors, the truncated bodies are tensors on their legs
// with labels common to all words, and the juxtaposed body regroups on the
// ambient sites as the product of the two groupings.
var ProductLabels = productLabelsThm{family.Add(registry.ProofEntry{
	Name: "ProductLabels",
	Key:  "prop_42875f4302e70fa5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀ν:(rational_function(complex) → real). " +
			"∀C D:cone_context(rational_function(complex)). " +
			"∀A:set(num → real). " +
			"∀l:num. " +
			"∀u v:(site_tensor(rational_function(complex), num) → " +
			"        site_tensor(rational_function(complex), num)). " +
			"∀P Q R:(site_tensor(rational_function(complex), num → real) → " +
			"        site_tensor(rational_function(complex), num → real)).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(A)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"image(C.site, {j:num | j < C.legs}) ⊆ A",
			"image(D.site, {j:num | j < D.legs}) ⊆ A",
			"∀T:site_tensor(rational_function(complex), num). " +
				"    site_tensor_on(field_ring(K), {j:num | j < C.legs}, T) ⇒ " +
				"    site_tensor_on(field_ring(K), {j:num | j < C.legs}, u(T)) ∧ " +
				"    u(T).labels = T.labels ∧ " +
				"    P(site_group(field_ring(K), T, C.site)) = site_group(field_ring(K), u(T), C.site)",
			"∀T:site_tensor(rational_function(complex), num). " +
				"    site_tensor_on(field_ring(K), {j:num | j < D.legs}, T) ⇒ " +
				"    site_tensor_on(field_ring(K), {j:num | j < D.legs}, v(T)) ∧ " +
				"    v(T).labels = T.labels ∧ " +
				"    Q(site_group(field_ring(K), T, D.site)) = site_group(field_ring(K), v(T), D.site)",
			"∀T U:site_tensor(rational_function(complex), num). " +
				"    site_tensor_on(field_ring(K), {j:num | j < C.legs}, T) ∧ " +
				"    site_tensor_on(field_ring(K), {j:num | j < D.legs}, U) ⇒ " +
				"    R(site_group(field_ring(K), " +
				"            site_juxtapose(field_ring(K), C.legs, T, U), " +
				"            λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))) = " +
				"    site_group(field_ring(K), " +
				"        site_juxtapose(field_ring(K), C.legs, u(T), v(U)), " +
				"        λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))",
		},
		Conclusion: "mutual_simultaneous_restriction(K, " +
			"    ν, " +
			"    A, " +
			"    cone_assignments(cone_product(K, C, D)), " +
			"    λe:(num → num). R(cone_term(K, cone_truncate(K, l, cone_product(K, C, D)), e)), " +
			"    λe:(num → num). " +
			"        site_product(field_ring(K), " +
			"            P(cone_term(K, cone_truncate(K, l, C), λi:num. COND(i < C.arity, e(i), 0))), " +
			"            Q(cone_term(K, cone_truncate(K, l, D), λi:num. e(C.arity + i)))))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		ν *Arrow[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real],
		C, D *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		A *Expr[Set[Fun[Nat, Real]]],
		l *Expr[Nat],
		u, v *Arrow[SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Nat], SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Nat]],
		P, Q, R *Arrow[SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Fun[Nat, Real]], SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Fun[Nat, Real]]],
		fieldOn, integral, bounded, validLeft, validRight, sitesLeft, sitesRight, changeLeft, changeRight, changeBoth Fact,
	) {
		parts := a.Have(
			"The prefix and suffix are assignments of the two factors",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(cone_product(K, C, D))"},
				Conclusion: "((λi:num. COND(i < C.arity, e(i), 0)) ∈ cone_assignments(C)) ∧ " +
					"((λi:num. e(C.arity + i)) ∈ cone_assignments(D))",
			},
			Derive(func(a *Argument) {
				a.Fix()
				word := a.Assume()
				a.Do(By(word, At(cone_product.ConeProductAssignmentParts, K, C, D, a.Term("e"))))
			}))
		left := a.Have(
			"The first truncated body is a tensor on its legs",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(cone_product(K, C, D))"},
				Conclusion: "(site_tensor_on(field_ring(K), " +
					"        {j:num | j < C.legs}, " +
					"        site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0))))) ∧ " +
					"(site_tensor_on(field_ring(K), " +
					"        {j:num | j < D.legs}, " +
					"        site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))))",
			},
			Derive(func(a *Argument) {
				a.Fix()
				word := a.Assume()
				a.Do(By(
					validLeft,
					validRight,
					At(parts, a.Term("e")),
					word,
					At(cone_context.ConeTruncateOnLegs, K, ν, C, l, a.Term("λi:num. COND(i < C.arity, e(i), 0)")),
					At(cone_context.ConeTruncateOnLegs, K, ν, D, l, a.Term("λi:num. e(C.arity + i)"))))
			}))
		right := a.Have(
			"The second truncated body is a tensor on its legs",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(cone_product(K, C, D))"},
				Conclusion: "(site_tensor_on(field_ring(K), " +
					"        {j:num | j < C.legs}, " +
					"        u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))))) ∧ " +
					"(site_tensor_on(field_ring(K), " +
					"        {j:num | j < D.legs}, " +
					"        v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))))",
			},
			Derive(func(a *Argument) {
				a.Fix()
				word := a.Assume()
				a.Do(By(
					At(
						changeLeft, a.Term("site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))")),
					At(changeRight, a.Term("site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))")),
					At(left, a.Term("e")),
					word))
			}))
		matching := a.Have(
			"Both bodies have uniform labels after truncation",
			Statement{
				Binders: "∀d e:(num → num).",
				Hypotheses: []string{
					"d ∈ cone_assignments(cone_product(K, C, D))",
					"e ∈ cone_assignments(cone_product(K, C, D))",
				},
				Conclusion: "((λe:(num → num). " +
					"        site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0))))( " +
					"        d).labels = " +
					"    (λe:(num → num). " +
					"        site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0))))( " +
					"        e).labels) ∧ " +
					"((λe:(num → num). site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))(d).labels = " +
					"    (λe:(num → num). site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))(e).labels)",
			},
			Derive(func(a *Argument) {
				a.Fix()
				a.Fix()
				words := a.Assume()
				first := a.Have(
					"The first context gives the same labels for both prefixes",
					"C.body(λi:num. COND(i < C.arity, d(i), 0)).labels = "+
						"C.body(λi:num. COND(i < C.arity, e(i), 0)).labels",
					By(
						At(parts, a.Term("d")),
						At(parts, a.Term("e")),
						words,
						At(
							cone_context.ConeOneFormat.Read(validLeft),
							a.Term("λi:num. COND(i < C.arity, d(i), 0)"),
							a.Term("λi:num. COND(i < C.arity, e(i), 0)"))))
				second := a.Have(
					"The second context gives the same labels for both suffixes",
					"D.body(λi:num. d(C.arity + i)).labels = D.body(λi:num. e(C.arity + i)).labels",
					By(
						At(parts, a.Term("d")),
						At(parts, a.Term("e")),
						words,
						At(
							cone_context.ConeOneFormat.Read(validRight),
							a.Term("λi:num. d(C.arity + i)"),
							a.Term("λi:num. e(C.arity + i)"))))
				a.Do(Simp(Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)))
				a.Do(By(first, second))
			}))
		compatible := a.Have(
			"The two modified bodies still have uniform labels",
			Statement{
				Binders: "∀d e:(num → num).",
				Hypotheses: []string{
					"d ∈ cone_assignments(cone_product(K, C, D))",
					"e ∈ cone_assignments(cone_product(K, C, D))",
				},
				Conclusion: "((λe:(num → num). " +
					"        u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))))( " +
					"        d).labels = " +
					"    (λe:(num → num). " +
					"        u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))))( " +
					"        e).labels) ∧ " +
					"((λe:(num → num). v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))))( " +
					"        d).labels = " +
					"    (λe:(num → num). v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))))( " +
					"        e).labels)",
			},
			Derive(func(a *Argument) {
				a.Fix()
				a.Fix()
				words := a.Assume()
				a.Do(By(
					At(left, a.Term("d")),
					At(left, a.Term("e")),
					words,
					At(matching, a.Term("d"), a.Term("e")),
					At(
						changeLeft, a.Term("site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))")),
					At(
						changeLeft, a.Term("site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, d(i), 0)))")),
					At(changeRight, a.Term("site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))")),
					At(changeRight, a.Term("site_truncate(field_ring(K), l, D.body(λi:num. d(C.arity + i)))"))))
			}))
		regroup := a.Have(
			"Regroup the juxtaposed bodies on the ambient sites",
			"mutual_simultaneous_restriction(K, "+
				"    ν, "+
				"    A, "+
				"    cone_assignments(cone_product(K, C, D)), "+
				"    λe:(num → num). "+
				"        site_group(field_ring(K), "+
				"            site_juxtapose(field_ring(K), "+
				"                C.legs, "+
				"                u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))), "+
				"                v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))), "+
				"            λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs))), "+
				"    λe:(num → num). "+
				"        site_product(field_ring(K), "+
				"            site_group(field_ring(K), "+
				"                u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))), "+
				"                C.site), "+
				"            site_group(field_ring(K), "+
				"                v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))), "+
				"                D.site)))",
			By(
				fieldOn,
				bounded,
				integral,
				sitesLeft,
				sitesRight,
				right,
				compatible,
				At(
					simultaneous_restriction.GroupJuxtaposeProduct,
					K,
					ν,
					A,
					a.Term("cone_assignments(cone_product(K, C, D))"),
					a.Term(
						"λe:(num → num). u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0))))"),
					a.Term("λe:(num → num). v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))"),
					a.Term("C.site"),
					a.Term("D.site"),
					a.Term("C.legs"),
					a.Term("D.legs"))))
		identify := a.Have(
			"The modified product term is the regrouped tensor",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(cone_product(K, C, D))"},
				Conclusion: "((λe:(num → num). R(cone_term(K, cone_truncate(K, l, cone_product(K, C, D)), e)))( " +
					"        e) = " +
					"    (λe:(num → num). " +
					"        site_group(field_ring(K), " +
					"            site_juxtapose(field_ring(K), " +
					"                C.legs, " +
					"                u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))), " +
					"                v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))), " +
					"            λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs))))(e)) ∧ " +
					"((λe:(num → num). " +
					"        site_product(field_ring(K), " +
					"            P(cone_term(K, cone_truncate(K, l, C), λi:num. COND(i < C.arity, e(i), 0))), " +
					"            Q(cone_term(K, cone_truncate(K, l, D), λi:num. e(C.arity + i)))))(e) = " +
					"    (λe:(num → num). " +
					"        site_product(field_ring(K), " +
					"            site_group(field_ring(K), " +
					"                u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))), " +
					"                C.site), " +
					"            site_group(field_ring(K), " +
					"                v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))), " +
					"                D.site)))(e))",
			},
			Derive(func(a *Argument) {
				a.Fix()
				word := a.Assume()
				cut := a.Have(
					"Truncate the two bodies before juxtaposition",
					"site_truncate(field_ring(K), l, cone_product(K, C, D).body(e)) = "+
						"site_juxtapose(field_ring(K), "+
						"    C.legs, "+
						"    site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0))), "+
						"    site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))",
					By(
						fieldOn,
						word,
						validLeft,
						validRight,
						At(cone_product.ConeProductTruncatedBody, K, ν, C, D, l, a.Term("e"))))
				a.Do(Simp(
					Fwd(cone_context.ConeTermDef),
					Fwd(cone_context.ConeTruncateDef),
					Fwd(cone_context.ConeBodyDef),
					Fwd(cone_context.ConeSiteDef)))
				reduced := a.Simplified(cut, Fwd(cone_context.ConeBodyDef))
				a.Do(reduced.Rw())
				a.Do(By(
					At(left, a.Term("e")),
					word,
					At(
						changeBoth,
						a.Term("site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))"),
						a.Term("site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))")),
					At(
						changeLeft, a.Term("site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))")),
					At(changeRight, a.Term("site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))"))))
			}))
		a.Do(By(
			identify,
			regroup,
			At(
				simultaneous_restriction.SimultaneousRestrictionOnIndexSet,
				K,
				ν,
				A,
				a.Term("cone_assignments(cone_product(K, C, D))"),
				a.Term(
					"λe:(num → num). "+
						"    site_group(field_ring(K), "+
						"        site_juxtapose(field_ring(K), "+
						"            C.legs, "+
						"            u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))), "+
						"            v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))), "+
						"        λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))"),
				a.Term(
					"λe:(num → num). "+
						"    site_product(field_ring(K), "+
						"        site_group(field_ring(K), "+
						"            u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))), "+
						"            C.site), "+
						"        site_group(field_ring(K), "+
						"            v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))), "+
						"            D.site))"),
				a.Term("λe:(num → num). R(cone_term(K, cone_truncate(K, l, cone_product(K, C, D)), e))"),
				a.Term(
					"λe:(num → num). "+
						"    site_product(field_ring(K), "+
						"        P(cone_term(K, cone_truncate(K, l, C), λi:num. COND(i < C.arity, e(i), 0))), "+
						"        Q(cone_term(K, cone_truncate(K, l, D), λi:num. e(C.arity + i))))")),
			At(
				simultaneous_restriction.SimultaneousRestrictionOnIndexSet,
				K,
				ν,
				A,
				a.Term("cone_assignments(cone_product(K, C, D))"),
				a.Term(
					"λe:(num → num). "+
						"    site_product(field_ring(K), "+
						"        site_group(field_ring(K), "+
						"            u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))), "+
						"            C.site), "+
						"        site_group(field_ring(K), "+
						"            v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i)))), "+
						"            D.site))"),
				a.Term(
					"λe:(num → num). "+
						"    site_group(field_ring(K), "+
						"        site_juxtapose(field_ring(K), "+
						"            C.legs, "+
						"            u(site_truncate(field_ring(K), l, C.body(λi:num. COND(i < C.arity, e(i), 0)))), "+
						"            v(site_truncate(field_ring(K), l, D.body(λi:num. e(C.arity + i))))), "+
						"        λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs)))"),
				a.Term(
					"λe:(num → num). "+
						"    site_product(field_ring(K), "+
						"        P(cone_term(K, cone_truncate(K, l, C), λi:num. COND(i < C.arity, e(i), 0))), "+
						"        Q(cone_term(K, cone_truncate(K, l, D), λi:num. e(C.arity + i))))"),
				a.Term("λe:(num → num). R(cone_term(K, cone_truncate(K, l, cone_product(K, C, D)), e))")),
			simultaneous_restriction.MutualSimultaneousRestrictionDef))
	}),
})}
