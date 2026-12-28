package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowOriginPermutation compares two tests whose legs all lie at the origin.
// The bijection v extends the cone along the identity on assignments. Reading
// taps along w and v gives the two restrictions on the same singleton.
var WindowOriginPermutation = windowOriginPermutationThm{family.Add(registry.ProofEntry{
	Name: "WindowOriginPermutation",
	Key:  "prop_981de56d993fa943",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:window_test. ∀w v:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, window_test_body(K, C))",
			"cone_context_on(K, ν, window_test_body(K, D))",
			"C.arity = D.arity",
			"C.alphabet = D.alphabet",
			"C.sector = D.sector",
			"C.legs = D.legs",
			"C.site = λj:num. depth_site(&0)",
			"D.site = C.site",
			"∀j:num. j < D.legs ⇒ w(j) < C.legs ∧ C.tapped(w(j)) = D.tapped(j)",
			"∀j:num. j < C.legs ⇒ v(j) < D.legs ∧ D.tapped(v(j)) = C.tapped(j)",
			"injective_on({j:num | j < C.legs}, v)",
			"∀l:num. l < D.legs ⇒ ∃j:num. j < C.legs ∧ v(j) = l",
		},
		Conclusion: "window_test_body(K, D).arity = window_test_body(K, C).arity ∧ " +
			"window_test_body(K, D).legs = window_test_body(K, C).legs ∧ " +
			"«sites»(D) = «sites»(C) ∧ " +
			"cone_extension(K, ν, window_test_body(K, C), window_test_body(K, D), λj:num. j) ∧ " +
			"(∃S:set(num → real). " +
			"    finite(S) ∧ " +
			"    S ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        S, " +
			"        «assignments»(C), " +
			"        «tensor»(D), " +
			"        «sites»(D), " +
			"        «tensor»(C), " +
			"        «sites»(C))) ∧ " +
			"(∃T:set(num → real). " +
			"    finite(T) ∧ " +
			"    T ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        T, " +
			"        «assignments»(D), " +
			"        «tensor»(C), " +
			"        «sites»(C), " +
			"        «tensor»(D), " +
			"        «sites»(D)))",
		Abbrev: Abbrev{
			{Name: "origin", Text: "{depth_site(&0)}"},
			{Name: "tensor", Text: "λT:window_test. λx:(num → num). window_test_body(K, T).body(x)"},
			{Name: "sites", Text: "λT:window_test. window_test_body(K, T).site"},
			{Name: "assignments", Text: "λT:window_test. cone_assignments(window_test_body(K, T))"},
		},
	},

		func(a *Argument,
			K *Expr[FieldOps[A]], isField field.FieldFact[on.K],
			ν *Arrow[A, Real], integral Fact,
			C, D *Expr[WindowTest], source, target cone_context.ConeContextFact[on.K],
			arity, alphabet, sector, legs, originC, sameSite Fact,
			w *Arrow[Nat, Nat], readsD Fact,
			v *Arrow[Nat, Nat], readsC, injective, onto Fact,
		) {
			origin := a.TermAs[Set[Fun[Nat, Real]]]("«origin»")
			support := a.Have(
				"The singleton at the origin is a finite set of sites",
				"finite(«origin») ∧ «origin» ⊆ vec_plane",
				BySets(finite_set.FiniteSing, plane_sector.DepthSiteInPlane))
			a.Do(SplitConjAll(
				Case(
					"The tests use equally many variables",
					Simp(Fwd(window_product_formula.WindowTestBodyDef), Fwd(cone_context.ConeArityDef)),
					By(arity)),
				Case(
					"The bodies inherit the common number of legs",
					Simp(Fwd(window_product_formula.WindowTestBodyDef), Fwd(cone_context.ConeLegsDef)),
					By(legs)),
				Case(
					"Both bodies retain the given sites",
					Simp(Fwd(window_product_formula.WindowTestBodyDef), Fwd(cone_context.ConeSiteDef)),
					By(sameSite)),
				Case(
					"Permute the legs while fixing every variable",
					Derive(func(b *Argument) {
						aligned := b.Have(
							"At the origin v preserves the sites as well as the taps",
							"∀j:num. j < C.legs ⇒ v(j) < D.legs ∧ D.site(v(j)) = C.site(j) ∧ D.tapped(v(j)) = C.tapped(j)",
							By(readsC, originC, sameSite))
						b.Show(
							"The bijection of legs induces the cone extension",
							By(
								isField,
								field.RingOn.At(K),
								source,
								target,
								arity,
								alphabet,
								sector,
								injective,
								aligned,
								onto,
								WindowTestLegPermutation.At(K, ν, C, D, v)))
					})),
				Case(
					"Read the taps of D from C along w",
					Witness(origin),
					By(
						support,
						isField,
						integral,
						source,
						arity,
						alphabet,
						originC,
						sameSite,
						readsD,
						WindowOriginRestriction.At(K, ν, C, D, w))),
				Case(
					"Read the taps of C from D along v",
					Witness(origin),
					Derive(func(b *Argument) {
						originD := b.Have(
							"D also has every leg at the origin",
							"D.site = λj:num. depth_site(&0)",
							By(Normalized, sameSite, originC))
						b.Show(
							"The same singleton supports the restriction in the other direction",
							By(
								support,
								isField,
								integral,
								target,
								arity,
								alphabet,
								originD,
								sameSite,
								readsC,
								WindowOriginRestriction.At(K, ν, D, C, v)))
					})),
			))
		}),
})}
