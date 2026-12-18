// arch_chart.go — the archimedean places listed without repetition: a
// chart u(0), …, u(n − 1) of the places, n ≥ 1, along which a sum over the
// places is a sum over the indices.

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
