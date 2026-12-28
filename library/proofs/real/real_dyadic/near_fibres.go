package real_dyadic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// NearFibres — closeness modulo 2^h summed over fibres: let π carry the indices of Q into O. If f
// vanishes on O off a set G, g vanishes at the indices of Q that π carries off G, and each f(T)
// with T in G is within 2^-H modulo 2^h of the sum of g over the fibre of T, then, G having at most
// 2^k indices, the sum of f over O and the sum of g over Q are within 2^-n modulo 2^h once
// k + n ≤ H. The sum of g regroups by the fibres of π, both sums keep only their terms over G, and
// the errors add up (NearSum).
var NearFibres = nearFibresThm{family.Add(registry.ProofEntry{
	Name: "NearFibres",
	Key:  "prop_a65bddcf3efe14ff",
	Build: family.Theorem(Statement{
		Binders: "∀h k n H:num. ∀O G:set(C). ∀Q:set(D). ∀π:(D → C). ∀f:(C → real). ∀g:(D → real).",
		Hypotheses: []string{
			"finite(O)",
			"finite(Q)",
			"G ⊆ O",
			"card(G) ≤ 2 ^ k",
			"k + n ≤ H",
			"image(π, Q) ⊆ O",
			"∀T:C. T ∈ O ∧ T ∉ G ⇒ f(T) = &0",
			"∀S:D. S ∈ Q ∧ π(S) ∉ G ⇒ g(S) = &0",
			"∀T:C. T ∈ G ⇒ real_near(h, &1 / &2 ^ H, f(T), Σ_{S∈{S:D | S ∈ Q ∧ π(S) = T}} g(S))",
		},
		Conclusion: "real_near(h, &1 / &2 ^ n, Σ_{T∈O} f(T), Σ_{S∈Q} g(S))",
	},
		func(
			a *Argument,
			h, k, n, H *Expr[Nat],
			O, G *Expr[Set[C]],
			Q *Expr[Set[D]],
			π *Arrow[D, C],
			f *Arrow[C, Real],
			g *Arrow[D, Real],
			finiteO, finiteQ, inside, few, room, lands, vanishOff, vanishOver, near Fact,
		) {
			fibreSum := a.TermAs[Fun[C, Real]]("λT:C. Σ_{S∈{S:D | S ∈ Q ∧ π(S) = T}} g(S)")
			regrouped := a.Have(
				"the sum of g regroups by the fibres of π over O",
				"Σ_{S∈Q} g(S) = Σ_{T∈O} Σ_{S∈{S:D | S ∈ Q ∧ π(S) = T}} g(S)",
				By(finiteQ, lands, real_sum.Regroup.At(Q, π, g, O)))
			keptF := a.Have(
				"f vanishes off G, so its sum over O is its sum over G",
				"Σ_{T∈G} f(T) = Σ_{T∈O} f(T)",
				By(vanishOff, inside, real_sum.Superset.At(G, O, f)))
			empty := a.Have(
				"and the sum of g over the fibre of an index off G vanishes",
				"∀T:C. T ∈ O ∧ T ∉ G ⇒ Σ_{S∈{S:D | S ∈ Q ∧ π(S) = T}} g(S) = &0",
				Derive(func(b *Argument) {
					b.FixAs[C]("T")
					off := b.Assume()
					zeros := b.Have(
						"every term of the fibre lies over T, which is off G",
						"∀S:D. S ∈ {S:D | S ∈ Q ∧ π(S) = T} ⇒ g(S) = &0",
						BySets(vanishOver, off))
					b.Show(
						"a sum of zeros",
						By(zeros, real_sum.EqZero.At(b.TermAs[Set[D]]("{S:D | S ∈ Q ∧ π(S) = T}"), g)))
				}))
			keptG := a.Have(
				"so the fibres over G carry the whole sum of g",
				"Σ_{T∈G} Σ_{S∈{S:D | S ∈ Q ∧ π(S) = T}} g(S) = Σ_{T∈O} Σ_{S∈{S:D | S ∈ Q ∧ π(S) = T}} g(S)",
				By(empty, inside, real_sum.Superset.At(G, O, fibreSum)))
			finiteG := a.Have(
				"G is finite",
				"finite(G)",
				By(finiteO, inside, finite_set.FiniteSubset.At(G, O)))
			summed := a.Have(
				"over the at most 2^k indices of G the errors add up to at most 2^-n",
				"real_near(h, &1 / &2 ^ n, Σ_{T∈G} f(T), Σ_{T∈G} Σ_{S∈{S:D | S ∈ Q ∧ π(S) = T}} g(S))",
				By(finiteG, near, few, room, NearSum.At(h, n, k, H, G, f, fibreSum)))
			a.Show(
				"both sums are their sums over G",
				By(keptF, keptG, regrouped, summed))
		}),
})}
