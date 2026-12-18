// completion_field.go — the completion carried into ℂ: complex sequences
// inject into ℂ, so the cosets of the null sequences do, and the quotient
// of the Cauchy sequences by the null sequences, a field since the null
// sequences form a maximal ideal, is carried onto a field of complex numbers.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_transport"
	"github.com/euc-ai/xugo/library/proofs/real/real_cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicSequenceCodeInjective — the chosen code of complex sequences is injective.
var AdicSequenceCodeInjective = adicSequenceCodeInjectiveThm{family.Add(registry.ProofEntry{
	Name: "AdicSequenceCodeInjective",
	Key:  "prop_cb0c044dc8ff118e",
	Build: family.Theorem("injective_on(𝕌, adic_sequence_code)",
		func(a *Argument) {
			a.Show(
				"the code is chosen among the injective ones, which exist",
				By(real_cardinality.ComplexSequencesInject, AdicSequenceCodeDef))
		}),
})}

// AdicCosetCodeInjective — on a family of nonempty sets any two of which are
// equal once they meet, the coset code is injective: it codes a chosen member
// of each set.
var AdicCosetCodeInjective = adicCosetCodeInjectiveThm{family.Add(registry.ProofEntry{
	Name: "AdicCosetCodeInjective",
	Key:  "prop_9c4609cd2926da05",
	Build: family.Theorem(Statement{
		Binders: "∀C:set(set(num → complex)).",
		Hypotheses: []string{
			"∀s:set(num → complex). s ∈ C ⇒ ∃a:(num → complex). a ∈ s",
			"∀s t:set(num → complex). ∀a:(num → complex). s ∈ C ∧ t ∈ C ∧ a ∈ s ∧ a ∈ t ⇒ s = t",
		},
		Conclusion: "injective_on(C, adic_coset_code)",
	},
		func(a *Argument, C *Expr[Set[Set[Fun[Nat, Complex]]]], h Fact) {
			parts := a.Conjuncts(
				h,
				"every set of C is nonempty",
				"two sets of C that meet are equal")
			a.Show(
				"two sets of C with one code share their chosen member",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Set[Fun[Nat, Complex]]]("x")
					y := b.FixAs[Set[Fun[Nat, Complex]]]("y")
					same := b.Conjuncts(
						b.Assume(),
						"x lies in C",
						"y lies in C",
						"x and y have one code")
					chosen := b.Have(
						"the sequence code is injective, so their chosen members are equal",
						"(εa:(num → complex). a ∈ x) = εa:(num → complex). a ∈ y",
						By(
							same[2],
							AdicSequenceCodeInjective,
							functions.InjectiveOnDef,
							set_basic.InUniv,
							AdicCosetCodeDef))
					members := b.Have(
						"each chosen member lies in its set",
						"(εa:(num → complex). a ∈ x) ∈ x ∧ (εa:(num → complex). a ∈ y) ∈ y",
						By(HilbertDenoted, parts[0].At(x), parts[0].At(y), same[0], same[1]))
					b.Show(
						"x and y meet at that member",
						By(
							parts[1].At(x, y, b.TermAs[Fun[Nat, Complex]]("εa:(num → complex). a ∈ x")),
							chosen,
							members,
							same[0],
							same[1]))
				}))
		}),
})}

// AdicCompletionFieldOn — the completion is a field: the Cauchy sequences
// modulo the maximal ideal of null sequences form a field, carried into ℂ by
// the injective coset code.
var AdicCompletionFieldOn = adicCompletionFieldOnThm{family.Add(registry.ProofEntry{
	Name: "AdicCompletionFieldOn",
	Key:  "prop_3db3af71a2b8d058",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int).",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "field_on(adic_completion(F, w))",
	},
		func(a *Argument, F field.FieldFact[on.F], w *Arrow[Complex, Int], h Fact) {
			cauchy := a.Conjuncts(
				a.Have(
					"the Cauchy sequences form a ring, and the null sequences a maximal ideal of it",
					"comm_ring_on(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w))) ∧ "+
						"maximal_ideal(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), adic_null(F, w)) ∧ "+
						"ring_ideal(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), adic_null(F, w))",
					By(F, h, AdicCauchyRing.Read(F).At(w), AdicNullMaximal.Read(F).At(w), AdicNullIdeal.Read(F).At(w))),
				"the Cauchy sequences form a ring",
				"the null sequences are a maximal ideal",
				"the null sequences are an ideal")
			quotient := a.Have(
				"the quotient by a maximal ideal is a field",
				"field_on(ideal_quotient_field(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), "+
					"        adic_null(F, w)))",
				By(
					cauchy[1],
					At(
						quotient_ring.QuotientFieldOn.Read(cauchy[0]),
						a.TermAs[Set[Fun[Nat, Complex]]]("adic_null(F, w)"))))
			code := a.Have(
				"the cosets partition the Cauchy sequences, so the coset code is injective on them",
				"injective_on(left_cosets(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)).add, "+
					"        restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)).carrier, "+
					"        adic_null(F, w)), "+
					"    adic_coset_code)",
				By(
					cauchy[0],
					cauchy[2],
					At(
						quotient_ring.IdealCosetsPartition,
						a.Term("restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w))"),
						a.TermAs[Set[Fun[Nat, Complex]]]("adic_null(F, w)")),
					AdicCosetCodeInjective.At(a.TermAs[Set[Set[Fun[Nat, Complex]]]](
						"left_cosets(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)).add, "+
							"    restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)).carrier, "+
							"    adic_null(F, w))"))))
			a.Show(
				"the quotient field, carried into ℂ by the code",
				Simp(Fwd(AdicCompletionDef)),
				By(
					code,
					At(
						ring_transport.TransportFieldOn.Read(quotient),
						a.TermAs[Fun[Set[Fun[Nat, Complex]], Complex]]("adic_coset_code")),
					quotient_ring.IdealQuotientFieldDef))
		}),
})}
