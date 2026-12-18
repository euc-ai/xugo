// cosets.go — membership in an additive coset of a field: y lies in x + h
// exactly when y − x lies in h.

package field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldCosetMember — in a field, y lies in the additive coset x + h of a
// subset h exactly when y − x lies in h: y = x + k forces k = y − x, and
// y = x + (y − x).
var FieldCosetMember = fieldCosetMemberThm{family.Add(registry.ProofEntry{
	Name: "FieldCosetMember",
	Key:  "prop_30b729a6b1b91e52",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀h:set(A). ∀x y:A.",
		Hypotheses: []string{
			"h ⊆ F.carrier",
			"x ∈ F.carrier",
			"y ∈ F.carrier",
		},
		Conclusion: "y ∈ left_coset(F.add, x, h) ⇔ F.sub(y, x) ∈ h",
	}, func(a *Argument, F FieldFact[on.F], h *Expr[Set[A]], within Fact, x, y *Member[A, on.F]) {
		a.Iff()
		a.Forward(
			"y = x + k with k in h, so y − x = k",
			func(b *Argument, inCoset Fact) {
				k, translate := b.ObtainAs[A](
					"y = x + k for some k in h",
					"∃k:A. k ∈ h ∧ y = F.add(x, k)",
					BySets(inCoset, group.LeftCosetDef))
				kParts := b.Conjuncts(
					translate,
					"k lies in h",
					"y = x + k")
				km := b.MemberOf[on.Any](k, b.Have(
					"k lies in F, as h does",
					"k ∈ F.carrier",
					BySets(kParts[0], within)))
				b.Show(
					"y − x = k lies in h",
					By(
						Normalized,
						kParts[0],
						b.Have(
							"y − x = k",
							"F.sub(y, x) = k",
							ByArith(F, x, km, kParts[1]))))
			})
		a.Backward(
			"y = x + (y − x)",
			func(b *Argument, difference Fact) {
				b.Do(Simp(Fwd(group.LeftCosetDef), Fwd(set_basic.InImage)))
				b.Take(b.TermAs[A]("F.sub(y, x)"))
				b.Show(
					"y = x + (y − x), with y − x in h",
					ByArith(F, x, y, difference))
			})
	}),
})}
