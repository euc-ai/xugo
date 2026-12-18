// ultrametric.go — the exponential and the logarithm on a deep ideal of the
// completion: the exponential converges to a principal unit, adds as it
// should, and the two series invert each other.

package local_norm_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// UltrametricSubstitution — on the n-th ideal of a deep n, the exponential
// series at x and at y sum to principal units a and b of depth n, the
// exponential series at x + y sums to ab and the logarithm series at a sums
// back to x; and at every principal unit a of depth n the logarithm series
// sums to some z in the n-th ideal at which the exponential series sums to
// a. The series converge on a deep ideal, the addition law is the Cauchy
// product, and the two inverse compositions are the substitutions of one
// series into the other.
var UltrametricSubstitution = ultrametricSubstitutionThm{family.Add(registry.ProofEntry{
	Name: "UltrametricSubstitution",
	Key:  "prop_97823d41a2b92f5d",
	Reading: "In a complete discretely valued field with v(p) = e, the exponential " +
		"addition law and both inverse compositions can be evaluated at depth m > e/(p−1).",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"x ∈ adic_ideal(K, P, n)",
			"y ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "(∃a b:complex. " +
			"    a ∈ adic_principal(K, P, n) ∧ " +
			"    b ∈ adic_principal(K, P, n) ∧ " +
			"    adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), x), a) ∧ " +
			"    adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), y), b) ∧ " +
			"    adic_series(adic_field(K, P), " +
			"        adic_order(K, P), " +
			"        adic_exponential(adic_field(K, P), adic_field(K, P).add(x, y)), " +
			"        adic_field(K, P).mul(a, b)) ∧ " +
			"    adic_series(adic_field(K, P), adic_order(K, P), adic_logarithm(adic_field(K, P), a), x)) ∧ " +
			"(∀a:complex. " +
			"    a ∈ adic_principal(K, P, n) ⇒ " +
			"    ∃z:complex. " +
			"        z ∈ adic_ideal(K, P, n) ∧ " +
			"        adic_series(adic_field(K, P), " +
			"            adic_order(K, P), " +
			"            adic_logarithm(adic_field(K, P), a), " +
			"            z) ∧ " +
			"        adic_series(adic_field(K, P), " +
			"            adic_order(K, P), " +
			"            adic_exponential(adic_field(K, P), z), " +
			"            a))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		x, y *Expr[Complex],
		host, deep, xIn, yIn Fact,
	) {
		arg.Do(SplitConj(
			Case(
				"the exponential series at x and at y converge, add, and the logarithm returns x",
				Derive(func(d *Argument) {
					a, aSum := d.ObtainAs[Complex](
						"the exponential series at x sums to a principal unit a",
						"∃a:complex. "+
							"    a ∈ adic_principal(K, P, n) ∧ "+
							"    adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), x), a)",
						By(host, deep, xIn, DeepExponentialConverges.At(K, P, n, x)))
					b, bSum := d.ObtainAs[Complex](
						"and at y to a principal unit b",
						"∃b:complex. "+
							"    b ∈ adic_principal(K, P, n) ∧ "+
							"    adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), y), b)",
						By(host, deep, yIn, DeepExponentialConverges.At(K, P, n, y)))
					d.Take(a)
					d.Take(b)
					d.Show(
						"the addition law, and the logarithm series at a sums to x",
						By(
							host,
							deep,
							xIn,
							yIn,
							aSum,
							bSum,
							AdicExponentialAddition.At(K, P, n, x, y, a, b),
							AdicLogarithmOfExponential.At(K, P, n, x, a)))
				})),
			Case(
				"at a principal unit the logarithm converges, and the exponential returns it",
				Derive(func(d *Argument) {
					a := d.FixAs[Complex]("a")
					unit := d.Assume()
					z, zSum := d.ObtainAs[Complex](
						"the logarithm series at a sums to some z in the n-th ideal",
						"∃z:complex. "+
							"    z ∈ adic_ideal(K, P, n) ∧ "+
							"    adic_series(adic_field(K, P), adic_order(K, P), adic_logarithm(adic_field(K, P), a), z)",
						By(host, deep, unit, DeepLogarithmConverges.At(K, P, n, a)))
					d.Take(z)
					d.Show(
						"and the exponential series at z sums to a",
						By(host, deep, unit, zSum, AdicExponentialOfLogarithm.At(K, P, n, a, z)))
				}))))
	}),
})}
