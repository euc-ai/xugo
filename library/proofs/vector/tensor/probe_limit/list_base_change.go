package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitListBaseChange — changing the base along an identity extension
// with mutual truncation restrictions preserves the limiting list cost.
// Intersect the validity sets for all readings before comparing the two
// costs at each index of the resulting large set.
var ProbeLimitListBaseChange = probeLimitListBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListBaseChange",
	Key:  "prop_3cf5ea2f913b378b",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀X:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"{i:D | «parallel»(i)} ∈ U",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    probe_limit_on(U, K, ν, λi:D. X(i, j), λi:D. I(i, j), λi:D. F(i, j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i, j), λi:D. f(i, j))",
		},
		Conclusion: "ultra_equal(U, «cost C», «cost E»)",
		Abbrev: Abbrev{
			{Name: "functional", Text: "λi:D. tensor_functional(K(i), ν(i), p(i))"},
			{Name: "parallel", Text: "λi:D. " +
				"    E(i).arity = C(i).arity ∧ " +
				"    E(i).legs = C(i).legs ∧ " +
				"    E(i).site = C(i).site ∧ " +
				"    cone_extension(K(i), ν(i), C(i), E(i), λj:num. j) ∧ " +
				"    (∃S:set(num → real). " +
				"        finite(S) ∧ " +
				"        S ⊆ vec_plane ∧ " +
				"        truncation_restriction(K(i), " +
				"            ν(i), " +
				"            S, " +
				"            cone_assignments(C(i)), " +
				"            λx:(num → num). E(i).body(x), " +
				"            E(i).site, " +
				"            λx:(num → num). C(i).body(x), " +
				"            C(i).site)) ∧ " +
				"    (∃T:set(num → real). " +
				"        finite(T) ∧ " +
				"        T ⊆ vec_plane ∧ " +
				"        truncation_restriction(K(i), " +
				"            ν(i), " +
				"            T, " +
				"            cone_assignments(E(i)), " +
				"            λx:(num → num). C(i).body(x), " +
				"            C(i).site, " +
				"            λx:(num → num). E(i).body(x), " +
				"            E(i).site))"},
			{Name: "probe", Text: "λj:num. λi:D. probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j))"},
			{Name: "argument", Text: "λj:num. λi:D. probe_argument(C(i), X(i, j), I(i, j), f(i, j))"},
			{Name: "valid", Text: "λi:D. ∀j:num. j < k ⇒ «probe»(j, i) ∧ «argument»(j, i)"},
			{Name: "carried", Text: "λi:D. λj:num. probe_limit_carry(C, λu:D. λv:num. v, λu:D. f(u, j), i)"},
			{Name: "cost C", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), F(i), f(i), k)"},
			{Name: "cost E", Text: "λi:D. probe_list_cost(K(i), p(i), E(i), F(i), «carried»(i), k)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			finitePairs := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀k:num. ∀P Q:(num → D → bool).",
				Hypotheses: []string{
					"ultra_on(U)",
					"∀j:num. j < k ⇒ {i:D | P(j, i)} ∈ U ∧ {i:D | Q(j, i)} ∈ U",
				},
				Conclusion: "{i:D | ∀j:num. j < k ⇒ P(j, i) ∧ Q(j, i)} ∈ U",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					k *Expr[Nat],
					P, Q *Arrow2[Nat, D, Bool],
					ultra, each Fact,
				) {
					pairs := a.Have(
						"For each position the two conditions hold together on a large set",
						"∀j:num. j < k ⇒ {i:D | P(j, i) ∧ Q(j, i)} ∈ U",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							earlier := b.Assume()
							inside := b.Have(
								"The intersection satisfies both conditions",
								"{i:D | P(j, i)} ∩ {i:D | Q(j, i)} ⊆ {i:D | P(j, i) ∧ Q(j, i)}",
								BySets())
							b.Show(
								"The intersection and its supersets are large",
								By(ultra, earlier, each.At(j), inside, ultrafilter.UltraOnDef.At(U)))
						}))
					a.Show(
						"Intersect the pairs over the finite initial segment",
						BySets(
							ultra,
							pairs,
							num_segment.FiniteBelowStrict.At(k),
							ultrafilter.UltraFiniteMeet.At(U, a.TermAs[Set[Nat]]("{j:num | j < k}"),
								a.TermAs[Fun2[Nat, D, Bool]]("λj:num. {i:D | P(j, i) ∧ Q(j, i)}"))))
				})
			equalOnIntersection := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀P Q R:(D → bool). ∀a b:(D → real).",
				Hypotheses: []string{
					"ultra_on(U)",
					"{i:D | P(i)} ∈ U",
					"{i:D | Q(i)} ∈ U",
					"{i:D | R(i)} ∈ U",
					"∀i:D. P(i) ∧ Q(i) ∧ R(i) ⇒ a(i) = b(i)",
				},
				Conclusion: "ultra_equal(U, a, b)",
			},
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					P, Q, R *Expr[Set[D]],
					a, b *Arrow[D, Real],
					ultra, first, second, third, agree Fact,
				) {
					arg.Do(Simp(Fwd(UltraEqualDef)))
					arg.FixAs[Real]("e")
					positive := arg.Assume()
					close := arg.Have(
						"Equal values differ by less than the positive tolerance",
						"∀i:D. P(i) ∧ Q(i) ∧ R(i) ⇒ |a(i) - b(i)| < e",
						ByArith(positive, agree))
					inside := arg.Have(
						"The three sets intersect inside the tolerance set",
						"{i:D | P(i)} ∩ {i:D | Q(i)} ∩ {i:D | R(i)} ⊆ {i:D | |a(i) - b(i)| < e}",
						BySets(close))
					arg.Show(
						"The tolerance set contains a large intersection",
						By(ultra, first, second, third, inside, ultrafilter.UltraOnDef.At(U)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C, E *Arrow[D, ConeContext[A]],
					X *Arrow2[D, Nat, GroupOps[Nat]],
					I *Arrow2[D, Nat, Prod[Real, Real]],
					F *Arrow2[D, Nat, ConeProbe[A]],
					f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					k *Expr[Nat],
					system, parallel, readings Fact,
				) {
					each := a.Have(
						"At each position the probe and its argument have large validity sets",
						"∀j:num. j < k ⇒ {i:D | «probe»(j, i)} ∈ U ∧ {i:D | «argument»(j, i)} ∈ U",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							earlier := b.Assume()
							groups := b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(i, j)")
							intervals := b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I(i, j)")
							b.Show(
								"Read both limit conditions at this position",
								By(
									readings.At(j),
									earlier,
									ProbeLimitOnDef.At(U, K, ν, groups, intervals, b.TermAs[Fun[D, ConeProbe[A]]]("λi:D. F(i, j)")),
									ProbeLimitArgumentDef.At(
										U, C, groups, intervals, b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. f(i, j)"))))
						}))
					systemLaws := ProbeLimitSystemDef.At(U, K, ν, p)
					valid := a.Have(
						"All readings are valid together on a large set",
						"{i:D | «valid»(i)} ∈ U",
						By(
							each,
							system,
							systemLaws,
							At(
								finitePairs,
								U,
								k,
								a.TermAs[Fun2[Nat, D, Bool]]("«probe»"),
								a.TermAs[Fun2[Nat, D, Bool]]("«argument»"))))
					sameCost := a.Have(
						"The identity extension preserves the cost at every common index",
						"∀i:D. «functional»(i) ∧ «parallel»(i) ∧ «valid»(i) ⇒ «cost C»(i) = «cost E»(i)",
						Derive(func(b *Argument) {
							b.FixAs[D]("i")
							common := b.Assume()
							b.Show(
								"The carried readings are precisely the pullbacks along the identity",
								Simp(Fwd(ProbeLimitCarryDef)),
								By(
									common,
									probe_lattice.ProbeListBaseChange.At(
										b.TermAs[FieldOps[A]]("K(i)"),
										b.TermAs[Fun[A, Real]]("ν(i)"),
										b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										b.TermAs[ConeContext[A]]("C(i)"),
										b.TermAs[ConeContext[A]]("E(i)"),
										b.TermAs[Fun[Nat, ConeProbe[A]]]("F(i)"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("f(i)"),
										b.TermAs[Fun[Nat, GroupOps[Nat]]]("X(i)"),
										b.TermAs[Fun[Nat, Prod[Real, Real]]]("I(i)"),
										k)))
						}))
					a.Show(
						"The costs agree in the limit because they coincide on the common large set",
						By(
							sameCost,
							valid,
							parallel,
							system,
							systemLaws,
							At(
								equalOnIntersection,
								U,
								a.TermAs[Set[D]]("«functional»"),
								a.TermAs[Set[D]]("«parallel»"),
								a.TermAs[Set[D]]("«valid»"),
								a.TermAs[Fun[D, Real]]("«cost C»"),
								a.TermAs[Fun[D, Real]]("«cost E»"))))
				})
		}),
})}
