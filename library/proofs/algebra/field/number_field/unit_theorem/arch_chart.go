// arch_chart.go — the archimedean places listed without repetition: a
// chart u(0), …, u(n − 1) of the places, n ≥ 1, along which a sum over the
// places is a sum over the indices, a weighted sum read through the chart's
// inverse is the weighted sum over its indices, and the weights it lists have
// a positive sum.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ArchEnumeration — the archimedean places of the host field are listed
// without repetition as u(0), …, u(n − 1) with n ≥ 1, a chart of the places,
// and a sum over the places is the sum along the list. The places are
// finitely many and not none (ArchPlacesFiniteNonempty), and a finite set
// is enumerated injectively by its first card indices.
var ArchEnumeration = archEnumerationThm{family.Add(registry.ProofEntry{
	Name: "ArchEnumeration",
	Key:  "prop_137054fc854c47ea",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃n:num. ∃u:(num → complex → complex). " +
			"    nf_arch_chart(K, n, u) ∧ " +
			"    0 < n ∧ " +
			"    injective_on({i:num | i < n}, u) ∧ " +
			"    (∀f:((complex → complex) → real). Σ_{v∈nf_arch(K)} f(v) = Σ_{i<n} f(u(i)))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		type place = Fun[Complex, Complex]
		counts := a.Conjuncts(
			GroupPremises(host, number_field_lattice.ArchPlacesFiniteNonempty.At(K)),
			"the places are finitely many",
			"there is a place",
			"K has positive degree")
		finitePlaces, nonempty := counts[0], counts[1]
		count := a.Have(
			"a finite set that is not empty has a positive count",
			"0 < card(nf_arch(K))",
			ByArith(
				nonempty,
				GroupPremises(finitePlaces, cardinality.CardEqZero.At(a.TermAs[Set[place]]("nf_arch(K)")))))
		u, listed := a.UnpackAs[Fun[Nat, place]](
			GroupPremises(finitePlaces, num_segment.FiniteEnumeration.At(a.TermAs[Set[place]]("nf_arch(K)"))),
			"u")
		parts := a.Conjuncts(
			listed,
			"the listed places are places",
			"every place is listed",
			"no place is listed twice")
		a.Take(a.Term("card(nf_arch(K))"))
		a.Take(u)
		image := a.Have(
			"the list runs exactly through the places",
			"image(u, {i:num | i < card(nf_arch(K))}) = nf_arch(K)",
			BySets(parts[0], parts[1]))
		chart := a.Have(
			"so it is a chart of the places",
			"nf_arch_chart(K, card(nf_arch(K)), u)",
			By(image, NfArchChartDef))
		sums := a.Have(
			"a sum over the places is the sum along the list",
			"∀f:((complex → complex) → real). Σ_{v∈nf_arch(K)} f(v) = Σ_{i<card(nf_arch(K))} f(u(i))",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[place, Real]]("f")
				b.Show(
					"a sum over the image of an injective list is the sum along the list",
					By(
						image,
						parts[2],
						real_sum.Image.At(b.TermAs[Set[Nat]]("{i:num | i < card(nf_arch(K))}"), u, f),
						functions.ComposeApply))
			}))
		a.Show(
			"the chart, its length and its sums",
			By(chart, count, parts[2], sums))
	}),
})}

// ArchChartWeightedSum — an archimedean chart u enumerates the places one to
// one, and a weighted sum over the places of a function read through the
// chart's inverse is the same sum over the chart's indices.
var ArchChartWeightedSum = archChartWeightedSumThm{family.Add(registry.ProofEntry{
	Name: "ArchChartWeightedSum",
	Key:  "prop_2e19596ef2a975ba",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀x:(num → real).",
		Hypotheses: []string{"nf_arch_chart(K, n, u)"},
		Conclusion: "injective_on({j:num | j < n}, u) ∧ " +
			"Σ_{v∈nf_arch(K)} &nf_mult(v) * x(inverse_on({j:num | j < n}, u, v)) = " +
			"Σ_{i<n} &nf_mult(u(i)) * x(i)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		x *Arrow[Nat, Real],
		chart Fact,
	) {
		type place = Fun[Complex, Complex]
		indices := a.TermAs[Set[Nat]]("{j:num | j < n}")
		enumerates := a.Have(
			"u enumerates the n archimedean places",
			"n = card(nf_arch(K)) ∧ image(u, {j:num | j < n}) = nf_arch(K)",
			By(chart, NfArchChartDef))
		counted := a.Have(
			"the indices below n are n in number",
			"finite({j:num | j < n}) ∧ card({j:num | j < n}) = n",
			By(num_segment.HasSizeBelowStrict, cardinality.HasSizeDef))
		injective := a.Have(
			"so u is one-to-one on them",
			"injective_on({j:num | j < n}, u)",
			By(
				enumerates,
				counted,
				cardinality.ImageImpInjectiveGen.At(indices, a.TermAs[Set[place]]("nf_arch(K)"), u)))
		termwise := a.Have(
			"read through the chart's inverse, the summand at u(i) is the indexed one",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {j:num | j < n}"},
				Conclusion: "&nf_mult(u(i)) * x(inverse_on({j:num | j < n}, u, u(i))) = &nf_mult(u(i)) * x(i)",
			},
			By(injective, functions.InverseOnLeft))
		reindexed := a.Have(
			"summing over the places is summing over the chart's indices",
			"Σ_{v∈nf_arch(K)} &nf_mult(v) * x(inverse_on({j:num | j < n}, u, v)) = "+
				"Σ_{i<n} &nf_mult(u(i)) * x(inverse_on({j:num | j < n}, u, u(i)))",
			By(
				enumerates,
				injective,
				real_sum.Image.At(
					indices,
					u,
					a.TermAs[Fun[place, Real]](
						"λv:(complex → complex). &nf_mult(v) * x(inverse_on({j:num | j < n}, u, v))")),
				functions.ComposeApply))
		a.Show(
			"so the weighted sum over the places is the indexed weighted sum",
			By(
				injective,
				termwise,
				reindexed,
				real_sum.Congruence.At(
					indices,
					a.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(u(i)) * x(inverse_on({j:num | j < n}, u, u(i)))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(u(i)) * x(i)"))))
	}),
})}

// ArchChartPositive — an archimedean chart lists at least one place, and the
// sum of the weights of the places it lists is positive: the places are
// finitely many and not none, and each weight is 1 or 2.
var ArchChartPositive = archChartPositiveThm{family.Add(registry.ProofEntry{
	Name: "ArchChartPositive",
	Key:  "prop_2288f81996d8fc8a",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex).",
		Hypotheses: []string{"nf_host(K)", "nf_arch_chart(K, n, u)"},
		Conclusion: "0 < n ∧ &0 < Σ_{j<n} &nf_mult(u(j))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		host, chart Fact,
	) {
		type place = Fun[Complex, Complex]
		places := a.Have(
			"the archimedean places are finitely many and not none",
			"finite(nf_arch(K)) ∧ nf_arch(K) ≠ ∅",
			By(host, number_field_lattice.ArchPlacesFiniteNonempty.At(K)))
		count := a.Have(
			"the chart lists n of them",
			"n = card(nf_arch(K))",
			By(chart, NfArchChartDef.At(K, n, u)))
		nonzero := a.Have(
			"so their number is not zero",
			"card(nf_arch(K)) ≠ 0",
			By(Normalized, places, cardinality.CardEqZero.At(a.TermAs[Set[place]]("nf_arch(K)"))))
		positive := a.Have(
			"so n is positive",
			"0 < n",
			ByArith(nonzero, count))
		nonempty := a.Have(
			"so there is an index below n",
			"{i:num | i < n} ≠ ∅",
			Derive(func(b *Argument) {
				zeroIn := b.Have(
					"0 is one",
					"0 ∈ {i:num | i < n}",
					BySets(positive))
				b.Show(
					"a set with a member is not empty",
					BySets(zeroIn))
			}))
		weights := a.Have(
			"each weight is 1 or 2, so positive",
			"∀i:num. i ∈ {i:num | i < n} ⇒ &0 < &nf_mult(u(i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Assume()
				b.Show(
					"the weight is at least 1",
					ByArith(number_field_lattice.NfMultBounds.At(b.TermAs[place]("u(i)"))))
			}))
		a.Show(
			"so n is positive and the sum of the weights is positive",
			By(
				positive,
				nonempty,
				weights,
				num_segment.FiniteBelowStrict.At(n),
				real_sum.PositiveAll.At(
					a.TermAs[Set[Nat]]("{i:num | i < n}"), a.TermAs[Fun[Nat, Real]]("λi:num. &nf_mult(u(i))"))))
	}),
})}
