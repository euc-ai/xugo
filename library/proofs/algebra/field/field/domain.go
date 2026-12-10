// domain.go — a field is an integral domain, and so is every subring
// of it: a nonzero factor's inverse strips that factor off a vanishing
// product.

package field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldIntegralDomain — a field on a set is an integral domain on it:
// the domain's three conditions are the field's ring, one ≠ zero, and
// the forward direction of MulEqZeroOn.
var FieldIntegralDomain = fieldIntegralDomainThm{family.Add(registry.ProofEntry{
	Name: "FieldIntegralDomain",
	Key:  "prop_b5f6e05d06354972",
	Reading: "The domain is the one on the field's own ring components and its set c: a " +
		"field on c is a domain on c as it stands, with no subring or embedding between them.",
	Build: FieldOn.Law("integral_domain_on(field_ring(F))",
		func(a *Argument, fieldOn FieldFact[on.F]) {
			a.Do(Unfold(integral_domain.IntegralDomainOn), SplitConjAll(
				Case(
					"the field's ring on c is the domain's ring",
					By(RingOn.Read(fieldOn))),
				Case(
					"one is not zero, in the field",
					By(OneNotZeroOn.Read(fieldOn))),
				Case(
					"a vanishing product of members has a vanishing factor, since a field has no zero divisors",
					By(MulEqZeroOn.Read(fieldOn))),
			))
		}),
})}

// SubringOfFieldDomain — a subring of a field is an integral domain under the field's
// operations: its one is the field's and a product of its members vanishes, in the
// field, only at a vanishing factor.
var SubringOfFieldDomain = subringOfFieldDomainThm{family.Add(registry.ProofEntry{
	Name: "SubringOfFieldDomain",
	Key:  "prop_bdf9372ea8682f72",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀S:set(A).",
		Hypotheses: []string{"subring(field_ring(L), S)"},
		Conclusion: "integral_domain_on(restrict_ring(field_ring(L), S))",
	}, func(a *Argument, L FieldFact[on.L], S *Expr[Set[A]], sub Fact) {
		ring := RingOn.Read(L)
		a.Show(
			"a ring inside L, where one is not zero and a product vanishes only at a factor",
			By(
				a.Have(
					"S is a ring under the operations of L",
					"comm_ring_on(restrict_ring(field_ring(L), S))",
					By(sub, comm_ring.SubringRingOn.Read(ring).At(S))),
				a.Have(
					"a product of members of S vanishes only at a vanishing factor",
					"∀x y:A. x ∈ S ∧ y ∈ S ∧ x * y = L.zero ⇒ x = L.zero ∨ y = L.zero",
					BySets(
						sub,
						comm_ring.SubringSubset.At(a.TermAs[RingOps[A]]("field_ring(L)"), S),
						MulEqZeroOn.Read(L))),
				OneNotZeroOn.Read(L),
				integral_domain.IntegralDomainOn))
	}),
})}
