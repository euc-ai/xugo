// principal_norm.go — the norm of a principal ideal read at the archimedean
// places.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// PrincipalNormLog — the norm of the principal ideal x𝒪 of a nonzero
// algebraic integer x is the product of |u(x)| over the places, counted with
// multiplicity: in logarithms, log N(x𝒪) = Σ_u m_u log|u(x)|. Over the
// embeddings the logarithm is Σ_u log|u(x)|, and an embedding and its
// conjugate give x one absolute value.
var PrincipalNormLog = principalNormLogThm{family.Add(registry.ProofEntry{
	Name: "PrincipalNormLog",
	Key:  "prop_d214b5571dfeedaf",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ «O»",
			"x ≠ &0",
		},
		Conclusion: "log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), «O»)))) = " +
			"Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * log(|u(x)|)",
		Abbrev: Abbrev{
			{Name: "O", Text: "nf_integers(K).carrier"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, integral, nonzero Fact) {
		a.Show(
			"log N(x𝒪) is the sum of log|u(x)| over the embeddings, and so the weighted sum over the places",
			CalcEq(
				Leg(
					a.TermAs[Real]("Σ_{u∈nf_embeddings(K)} log(|u(x)|)"),
					"the logarithm of the norm of x𝒪 over the embeddings",
					By(host, integral, nonzero, number_field_places.PrincipalNormLogOverEmbeddings.At(K, x))),
				FinalLeg(
					"an embedding and its conjugate give x one absolute value",
					By(
						host,
						number_field_lattice.ArchSum.At(
							K, a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). log(|u(x)|)")),
						complex_abs.AbsConj)),
			))
	}),
})}
