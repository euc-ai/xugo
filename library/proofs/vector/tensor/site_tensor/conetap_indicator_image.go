// conetap_indicator_image.go — the indicator of the image of a family of words is the indicator of
// the family read through the map.

package site_tensor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// IndicatorImage — the indicator of the words W(y), y in the image of E under e, is the indicator
// of the words W(e(x)), x in E: the two families carry the same letters at every site, and a
// choice of labels is a word of the first exactly when it is a word of the second.
var IndicatorImage = indicatorImageThm{family.Add(registry.ProofEntry{
	Name: "IndicatorImage",
	Key:  "prop_d93a151a2a306e8a",
	Build: family.Theorem(
		"∀R:ring_ops(A). ∀E:set(C). ∀e:(C → D). ∀W:(D → B → num → num). "+
			"    site_indicator(R, image(e, E), W) = site_indicator(R, E, λx:C. W(e(x)))",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			E *Expr[Set[C]],
			e *Arrow[C, D],
			W *Expr[Fun3[D, B, Nat, Nat]],
		) {
			sameWords := a.Have(
				"a choice of labels is a word over the image exactly when it is a word read through e",
				"∀z:(B → num → num). (∃y:D. y ∈ image(e, E) ∧ z = W(y)) ⇔ (∃x:C. x ∈ E ∧ z = W(e(x)))",
				BySets())
			a.Show(
				"the two indicators have the same labels and the same coefficients",
				Simp(Fwd(SiteIndicatorDef)),
				Expect(
					Congr(),
					Case(
						"at every site the two families carry the same letters",
						BySets()),
					Case(
						"a choice has coefficient one in both or in neither",
						By(sameWords))))
		}),
})}
