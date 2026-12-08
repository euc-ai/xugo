// fraction_field.go — a ring homomorphism that fixes a ring fixes the
// fractions of that ring.

package ring_homomorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/registry"
)

// FixesFractionField — a ring homomorphism into a field M, out of the ring a
// subset K of M carries, that fixes every member of P fixes every member of K
// when K is the fraction field of P: a member x of K is p/q with p, q in P and
// q ≠ 0, so f(x)·q = f(x·q) = f(p) = p = x·q, and q cancels in M.
var FixesFractionField = fixesFractionFieldThm{family.Add(registry.ProofEntry{
	Name: "FixesFractionField",
	Key:  "prop_612ebe93437b43b",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K P:set(A). ∀f:(A → A). ∀x:A.",
		Hypotheses: []string{
			"K ⊆ M.carrier",
			"fraction_field_carrier(restrict_ring(field_ring(M), K), P)",
			"ring_homomorphism(restrict_ring(field_ring(M), K), field_ring(M), f)",
			"∀p:A. p ∈ P ⇒ f(p) = p",
			"x ∈ K",
		},
		Conclusion: "f(x) = x",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, P *Expr[Set[A]],
		f *Arrow[A, A],
		x *Expr[A],
		inside, fractions, hom, fixes, xIn Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(fractions, field.FractionFieldCarrierDef),
			"P lies in K",
			"every member of K is a fraction of P")
		p, q, quotient := a.Unpack2As[A, A](GroupPremises(xIn, parts[1].At(x)), "p", "q")
		data := a.Conjuncts(
			quotient,
			"p lies in P",
			"q lies in P",
			"q is not zero",
			"x·q is p")
		qInK := a.Have(
			"q lies in K",
			"q ∈ K",
			BySets(parts[0], data[1]))
		images := a.Have(
			"f fixes p and q and keeps the product x·q",
			"f(p) = p ∧ f(q) = q ∧ f(x * q) = f(x) * f(q)",
			By(data[0], data[1], xIn, qInK, fixes.At(p), fixes.At(q), MapMul.Read(hom).AsFact().At(x, q)))
		inField := a.Have(
			"x and q lie in M",
			"x ∈ M.carrier ∧ q ∈ M.carrier",
			BySets(inside, xIn, qInK))
		a.Show(
			"f(x)·q = f(p) = p = x·q, and q is not zero",
			ByArith(M, inField, xIn, MapIn.Read(hom).AsFact().At(x), data[2], data[3], images))
	}),
})}
