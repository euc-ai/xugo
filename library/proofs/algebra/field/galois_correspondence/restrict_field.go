// restrict_field.go — being Galois and the automorphisms over a base read
// only a field's operations, so restricting the field to a set keeps them.

package galois_correspondence

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictFieldGalois — whether X is Galois over K, and the automorphisms
// of X over K, read the field's operations alone: a field restricted to any
// set gives the answers of the field itself.
var RestrictFieldGalois = restrictFieldGaloisThm{family.Add(registry.ProofEntry{
	Name: "RestrictFieldGalois",
	Key:  "prop_a28d9dcbd3cccf2",
	Build: family.Theorem(
		"∀M:field_ops(A). ∀U K X:set(A). "+
			"    (galois_over(restrict_field(M, U), K, X) ⇔ galois_over(M, K, X)) ∧ "+
			"    field_automorphisms(restrict_field(M, U), K, X) = field_automorphisms(M, K, X)",
		func(a *Argument, M *Expr[FieldOps[A]], U, K, X *Expr[Set[A]]) {
			a.Show(
				"both sides unfold to the same conditions on the operations of M",
				Simp(
					Fwd(GaloisOverDef),
					Fwd(field_extension.FiniteExtensionDef),
					Fwd(NormalOverDef),
					Fwd(SeparableOverRestrictField),
					Fwd(field.RestrictFieldRecords),
					Fwd(field_automorphism.FieldAutomorphismsDef)),
				Basic())
		}),
})}
