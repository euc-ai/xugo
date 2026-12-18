// host_arithmetic.go — a host is ℂ restricted to its carrier: its field, its
// field ring and its ring of integers are ℂ's operations restricted, and the
// host is the fraction field of its integers.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/registry"
)

// HostRestriction — a host is ℂ restricted to its carrier: it inverts and
// subtracts as ℂ does, and its field ring and its ring of integers are ℂ's ring
// restricted to their carriers.
var HostRestriction = hostRestrictionThm{family.Add(registry.ProofEntry{
	Name: "HostRestriction",
	Key:  "prop_e9dfcff181e2ab79",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "K = restrict_field(complex_field_ops, K.carrier) ∧ " +
			"K.inv = complex_inv ∧ " +
			"K.sub = complex_sub ∧ " +
			"field_ring(K) = restrict_ring(complex_ring, K.carrier) ∧ " +
			"nf_integers(K) = restrict_ring(complex_ring, nf_integers(K).carrier)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		carrierK := a.TermAs[Set[Complex]]("K.carrier")
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		inside := a.Have(
			"K is ℂ restricted to its carrier",
			"K = restrict_field(complex_field_ops, K.carrier)",
			By(host, NfHostDef.At(K)))
		operations := a.Have(
			"a restriction of ℂ's operations inverts and subtracts as ℂ does",
			"restrict_field(complex_field_ops, K.carrier).inv = complex_inv ∧ "+
				"restrict_field(complex_field_ops, K.carrier).sub = complex_sub",
			Simp(
				Fwd(complex_field.ComplexFieldOpsDef),
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldInvDef),
				Fwd(field.FieldSubDef)),
			Basic())
		inverts := a.Have(
			"so K inverts and subtracts as ℂ does",
			"K.inv = complex_inv ∧ K.sub = complex_sub",
			By(Normalized, inside, operations))
		ringK := a.Have(
			"the ring of K is the ring of ℂ restricted to K",
			"field_ring(K) = restrict_ring(complex_ring, K.carrier)",
			By(inside, field.RestrictFieldRing.At(C, carrierK), complex_field.ComplexFieldRing))
		integers := a.Have(
			"the integers are the ring of K restricted to them",
			"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
			By(host, IntegersSubring.At(K)))
		a.Show(
			"so the integers are ℂ's ring restricted to them, a restriction of a restriction",
			By(
				Normalized,
				inside,
				inverts,
				ringK,
				integers,
				module_record.RestrictRingTwice.At(
					a.TermAs[module_record.RingOps[Complex]]("complex_ring"),
					carrierK,
					a.TermAs[Set[Complex]]("nf_integers(K).carrier"))))
	}),
})}

// IntegersFractionField — a host is the fraction field of its integers.
var IntegersFractionField = integersFractionFieldThm{family.Add(registry.ProofEntry{
	Name: "IntegersFractionField",
	Key:  "prop_f269ba2f35dde964",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "fraction_field_carrier(field_ring(K), nf_integers(K).carrier)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		a.Show(
			"a number field is the fraction field of its ring of integers",
			By(
				host,
				IntegersSubring.At(K),
				IntegerRingProjections.At(K),
				At(ring_of_integers.RingOfIntegersFractionField.Inst[Complex](), K)))
	}),
})}
