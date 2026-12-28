package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermTapDeficitLower turns a bound for the deficit of equal taps into a
// lower bound on their joint cost. The terms may be different. The
// deficit and its upper bound need only be compared in the limit.
var TermTapDeficitLower = termTapDeficitLowerThm{family.Add(registry.ProofEntry{
	Name: "TermTapDeficitLower",
	Key:  "prop_80c6e2b02112a839",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a b:real. " +
			"∀k:num. " +
			"∀d:(D → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"ultra_below(U, «deficit», d)",
		},
		Conclusion: "ultra_below(U, λi:D. «total» - d(i), «cost»)",
		Abbrev: Abbrev{
			{Name: "taps", Text: "λi:D. λj:num. probe_tap(K(i), X, I, depth_site(b))"},
			{Name: "cost", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, «taps», k)"},
			{Name: "deficit", Text: "term_list_deficit(U, K, ν, p, C, Z, S, l, t, «taps», λj:num. a, k)"},
			{Name: "total", Text: "&k * ((b - a) * sector_width(I, {depth_site(&1)}) * log(&card(X.carrier)))"},
		}},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			t *Arrow[Nat, GateTerm[D]],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			a, b *Expr[Real],
			k *Expr[Nat],
			d *Arrow[D, Real],
			system, abelian, finiteGroup, sector, bound Fact,
		) {
			data := arg.Unfolded(system, probe_limit.ProbeLimitSystemDef)
			price := arg.Have(
				"Each of the readings has the same capacity on the functional indices",
				"∀i:D. tensor_functional(K(i), ν(i), p(i)) ⇒ «deficit»(i) = «total» - «cost»(i)",
				Derive(func(c *Argument) {
					i := c.FixAs[D]("i")
					functional := c.Assume()
					capacity := c.Have(
						"Evaluate a single tap at the specified floor",
						"probe_capacity(K(i), p(i), probe_tap(K(i), X, I, depth_site(b)), depth_site(a)) = "+
							"(b - a) * sector_width(I, {depth_site(&1)}) * log(&card(X.carrier))",
						By(
							functional,
							abelian,
							finiteGroup,
							sector,
							probe_lattice.ProbeDepthCapacity.At(
								K.Apply(i),
								c.TermAs[Fun[A, Real]]("ν(i)"),
								c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
								X,
								I,
								a,
								b)))
					summed := real_sum.ConstBelow.At(
						k, c.TermAs[Real]("(b - a) * sector_width(I, {depth_site(&1)}) * log(&card(X.carrier))"))
					c.Show(
						"The joint cost is subtracted once from the sum of capacities",
						Simp(Fwd(TermListDeficitDef), Fwd(capacity)),
						By(summed))
				}))
			arg.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
			e := arg.FixAs[Real]("e")
			positive := arg.Assume()
			small := arg.Have(
				"The deficit bound holds with this tolerance on a large set",
				"{i:D | «deficit»(i) < d(i) + e} ∈ U",
				By(positive, arg.Simplified(bound, Fwd(probe_limit.UltraBelowDef)).At(e)))
			cancel := arg.Have(
				"Move the cost across the inequality without changing the tolerance",
				Statement{
					Binders:    "∀i:D.",
					Hypotheses: []string{"tensor_functional(K(i), ν(i), p(i))", "«deficit»(i) < d(i) + e"},
					Conclusion: "«total» - d(i) < «cost»(i) + e",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[D]("i")
					both := c.Assume()
					c.Show(
						"Cancel the common capacity",
						ByArith(both, price.At(i)))
				}))
			within := arg.Have(
				"Intersect with the indices carrying a functional",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ {i:D | «deficit»(i) < d(i) + e} ⊆ "+
					"{i:D | «total» - d(i) < «cost»(i) + e}",
				BySets(cancel))
			arg.Show(
				"The cost comparison holds on a large set",
				By(data, small, within, ultrafilter.UltraOnDef.At(U)))
		}),
})}
