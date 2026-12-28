package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshLimitContext realizes fresh variables in a probe limit system by
// reading each coordinate once at the origin. The same test works over
// every field in the system.
var FreshLimitContext = freshLimitContextThm{family.Add(registry.ProofEntry{
	Name: "FreshLimitContext",
	Key:  "prop_490192d2f0f45207",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀m:num. " +
			"∀Q:(num → set(num)). " +
			"∀S:(num → prod(real, real)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀j:num. j < m ⇒ finite(Q(j)) ∧ Q(j) ≠ ∅ ∧ fst(S(j)) < snd(S(j))",
		},
		Conclusion: "probe_limit_context(U, K, ν, λi:D. fresh_context(K(i), m, Q, S))",
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			m *Expr[Nat],
			Q *Arrow2[Nat, Nat, Bool],
			S *Arrow[Nat, Prod[Real, Real]],
			system, variables Fact,
		) {
			nonempty := a.Have(
				"Every active coordinate admits a letter",
				"∀j:num. j < m ⇒ Q(j) ≠ ∅",
				By(variables))
			T, test := a.UnpackAs[WindowTest](
				GroupPremises(nonempty, FreshContextWindow.At[A](m, Q, S)))
			fields := a.Conjuncts(
				test,
				"The test has m variables",
				"Their alphabets are Q",
				"Their sectors are S",
				"There is one leg per variable",
				"Each tap reads its own coordinate",
				"All sites are at the origin",
				"There are no masks",
				"There are no windows",
				"The body realizes the fresh context over each field")
			arity, alphabet, sector := fields[0], fields[1], fields[2]
			legs, tapped, site := fields[3], fields[4], fields[5]
			masks, windows, body := fields[6], fields[7], fields[8]
			valid := a.Have(
				"The coordinate test is admissible with all real slopes allowed",
				"window_test_on(complex_field_ops, 𝕌, T)",
				Unfold(window_product_formula.WindowTestOnDef),
				SplitConjAll(
					Case(
						"The alphabets are finite and nonempty and the sectors have positive length",
						Simp(Fwd(alphabet), Fwd(sector), Fwd(arity)),
						BySets(variables)),
					Case(
						"The origin lies in the plane",
						Simp(Fwd(site)),
						By(plane_sector.DepthSiteInPlane)),
					Case(
						"The coordinate taps separate assignments",
						Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
						Derive(func(b *Argument) {
							x, y := b.FixAs[Fun[Nat, Nat]](), b.FixAs[Fun[Nat, Nat]]()
							agree := b.Simplified(b.Assume(), Fwd(tapped), Fwd(arity), Fwd(legs))
							b.Show(
								"The assignments agree on the active coordinates and both extend by zero",
								BySets(
									agree,
									indexed_functions.IndexedFunctionsExtensional.At(
										b.TermAs[Set[Nat]]("{i:num | i < m}"),
										b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
										b.TermAs[Fun[Nat, Set[Nat]]]("T.alphabet"),
										x, y)))
						})),
					Case(
						"There are no masks",
						By(masks, nat_order.LessThanZeroClause)),
					Case(
						"There are no windows",
						By(windows, nat_order.LessThanZeroClause))))
			base := a.Unfolded(system, probe_limit.ProbeLimitSystemDef)
			a.Show(
				"The test gives a context on the large set carrying tensor functionals",
				Simp(Rev(body)),
				By(
					base,
					valid,
					WindowTestLimitContext.At(U, K, ν, p,
						a.TermAs[FieldOps[Complex]]("complex_field_ops"), a.TermAs[Set[Real]]("𝕌"), T)))
		}),
})}
