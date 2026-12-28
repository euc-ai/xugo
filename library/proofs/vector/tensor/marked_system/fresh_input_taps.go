package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshInputTaps supplies each fresh coordinate at depth zero, so it is
// tempered. The coordinate leg of the fresh window reads its own letter
// by the identity map on the finite group.
var FreshInputTaps = freshInputTapsThm{family.Add(registry.ProofEntry{
	Name: "FreshInputTaps",
	Key:  "prop_1c917d1d529846a",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀m:num. " +
			"∀X:(num → group_ops(num)). " +
			"∀S:(num → prod(real, real)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀j:num. j < m ⇒ abelian_group_on(X(j)) ∧ finite(X(j).carrier) ∧ fst(S(j)) < snd(S(j))",
		},
		Conclusion: "probe_limit_context(U, K, ν, «C») ∧ " +
			"(∀j:num. " +
			"    j < m ⇒ " +
			"    probe_limit_tempered(U, K, ν, p, «C», λi:D. X(j), S(j), «reading»(j)) ∧ " +
			"    probe_limit_supplied(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        «C», " +
			"        λi:D. probe_tap(K(i), X(j), S(j), depth_site(&0)), " +
			"        «reading»(j)))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λu:num. X(u).carrier"},
			{Name: "C", Text: "λi:D. fresh_context(K(i), m, «Q», S)"},
			{Name: "reading", Text: "λk:num. λi:D. λy:(num → num). y(k)"},
			{Name: "body", Text: "λi:D. window_test_body(K(i), T)"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		m *Expr[Nat],
		X *Arrow[Nat, GroupOps[Nat]],
		S *Arrow[Nat, Prod[Real, Real]],
		system, inputs Fact,
	) {
		inhabited := a.Have(
			"Each alphabet contains its group identity",
			"∀k:num. k < m ⇒ X(k).carrier ≠ ∅",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				active := b.Assume()
				b.Show(
					"The identity belongs to the underlying group",
					Simp(Rev(set_basic.MemberNotEmpty)),
					Witness(b.TermAs[Nat]("X(k).one")),
					By(inputs.At(k), active, abelian_group.GroupOn.At(X.Apply(k)), group.OneIn.At(X.Apply(k))))
			}))
		Q := a.TermAs[Fun2[Nat, Nat, Bool]]("«Q»")
		context := a.Have(
			"The inhabited finite alphabets give a fresh context",
			"probe_limit_context(U, K, ν, «C»)",
			By(system, inputs, inhabited, FreshLimitContext.At(U, K, ν, p, m, Q, S)))
		a.Do(SplitConj(
			Case(
				"The fresh context is admissible",
				By(context)),
			Case(
				"Read the active inputs at zero",
				Derive(func(a *Argument) {
					T, window := a.UnpackAs[WindowTest](
						GroupPremises(inhabited, FreshContextWindow.At[A](m, Q, S)), "T")
					data := a.Conjuncts(
						window,
						"The window has m variables",
						"The alphabets are the group carriers",
						"The sectors are the given sectors",
						"Each variable has a leg",
						"Each leg reads its own coordinate",
						"Every site is at depth zero",
						"There are no masks",
						"There are no windows",
						"The body is the fresh context over each field")
					arity, alphabet, sector := data[0], data[1], data[2]
					legs, tapped, site, body := data[3], data[4], data[5], data[8]
					j := a.FixAs[Nat]("j")
					active := a.Assume()
					leg := a.Have(
						"The leg at j reads a letter of its group",
						"probe_limit_context(U, K, ν, «body») ∧ "+
							"j < T.arity ∧ "+
							"j < T.legs ∧ "+
							"T.tapped(j) = (λx:(num → num). x(j)) ∧ "+
							"T.site(j) = depth_site(&0) ∧ "+
							"(∀u:num. u ∈ T.alphabet(j) ⇒ u ∈ X(j).carrier)",
						Simp(Fwd(body), Fwd(tapped), Fwd(alphabet), Fwd(site), Fwd(sector), Fwd(arity), Fwd(legs)),
						By(context, active, inputs.At(j)))
					identity := a.TermAs[Fun[Nat, Nat]]("λu:num. u")
					tap := a.Have(
						"The identity supplies the letter in the sector of its coordinate",
						"probe_limit_argument(U, «body», λi:D. X(j), λi:D. T.sector(j), «reading»(j)) ∧ "+
							"probe_limit_supplied(U, "+
							"    K, "+
							"    ν, "+
							"    p, "+
							"    «body», "+
							"    λi:D. probe_tap(K(i), X(j), T.sector(j), depth_site(&0)), "+
							"    «reading»(j))",
						By(system, active, inputs.At(j), leg, WindowDigitTap.At(U, K, ν, p, T, j, X.Apply(j), identity)))
					supplied := a.Simplified(tap, Fwd(body), Fwd(sector))
					base := a.Conjuncts(
						a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
						"The filter is an ultrafilter",
						"A sequence tends to infinity along it",
						"Tensor functionals exist on a large set")
					filter := a.Conjuncts(
						a.Unfolded(base[0], ultrafilter.UltraOnDef),
						"The empty set is small",
						"Large sets are closed under intersection",
						"Supersets of large sets are large",
						"The filter decides every set")
					constant := a.Have(
						"The constant family is finite abelian on a large set",
						"{i:D | abelian_group_on(X(j)) ∧ finite(X(j).carrier)} ∈ U",
						BySets(active, inputs.At(j), base[2], filter[2]))
					a.Show(
						"The supplied tap at zero witnesses tempering",
						Simp(Fwd(term_circuit.ProbeLimitTemperedDef)),
						By(active, inputs.At(j), constant, supplied))
				}))))
	}),
})}
