// maximal_localizations.go — a subring of a field is the intersection of its
// localizations at its maximal ideals.

package subring_localization

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// IntersectionOfMaximalLocalizations — a subring S of a field is the
// intersection of its localizations at its maximal ideals: an element of the
// field lies in S exactly when it lies in the localization at every maximal
// ideal. The members of S that carry g into S form an ideal of S; were it
// proper, a maximal ideal m would hold it, while g, a fraction with
// denominator off m, has a denominator in it off m.
var IntersectionOfMaximalLocalizations = intersectionOfMaximalLocalizationsThm{family.Add(registry.ProofEntry{
	Name: "IntersectionOfMaximalLocalizations",
	Key:  "prop_26ceedada1b97c8e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀g:A.",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"g ∈ L.carrier",
		},
		Conclusion: "g ∈ S ⇔ " +
			"∀m:set(A). maximal_ideal(«R», m) ⇒ g ∈ subring_localization(field_ring(L), S, m)",
		Abbrev: Abbrev{
			{Name: "denominators", Text: "S ∩ fractional_inverse(field_ring(L), S, {g})"},
		},
	},
		func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], g *Expr[A], subring, gInL Fact) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
			singleton := a.TermAs[Set[A]]("{g}")
			gm := a.MemberOf[on.L](g, gInL)
			ring := a.Have(
				"S is a commutative ring",
				"comm_ring_on(«R»)",
				By(subring, comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(S)))
			a.Iff()
			a.Forward(
				"S lies in its localization at each maximal ideal, a prime",
				func(b *Argument, inS Fact) {
					m := b.FixAs[Set[A]]("m")
					maximal := b.Assume()
					b.Show(
						"g lies in S, inside the localization at m",
						BySets(
							maximal,
							inS,
							subring,
							ring_ideal.MaximalIsPrime.Read(ring).At(m),
							LocalRingSubring.Read(L).At(S, m)))
				})
			a.Backward(
				"a member of every such localization has a denominator off each maximal ideal",
				func(b *Argument, local Fact) {
					denominators := b.TermAs[Set[A]]("«denominators»")
					ideal := b.Have(
						"the members of S carrying g into S form an ideal of S",
						"ring_ideal(«R», «denominators»)",
						BySets(
							subring,
							gInL,
							fractional_ideal.FractionalInverseSubmodule.Read(L).At(S, singleton),
							fractional_ideal.SubringSubmodule.Read(L).At(S, S),
							submodule.SubmoduleInter.At(
								b.TermAs[RingOps[A]]("«R»"),
								b.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))"),
								S,
								b.TermAs[Set[A]]("fractional_inverse(field_ring(L), S, {g})")),
							fractional_ideal.IntegralIdealFractional.Read(L).At(S, denominators)))
					oneIn := b.Have(
						"the ideal is all of S: a maximal ideal holding it would miss a denominator of g",
						"L.one ∈ «denominators»",
						Derive(func(c *Argument) {
							proper := c.SupposeNot()
							m, above := c.ObtainAs[Set[A]](
								"a maximal ideal m of S holds the ideal",
								"∃m:set(A). maximal_ideal(«R», m) ∧ «denominators» ⊆ m",
								By(proper, ideal, ring_ideal.ExistsMaximalAbove.Read(ring).At(denominators)))
							_, den, fraction := c.Obtain2As[A, A](
								"g lies in the localization at m: g · b = a with a, b in S and b off m",
								"∃a b:A. a ∈ S ∧ b ∈ S ∧ b ∉ m ∧ g * b = a",
								BySets(above, local.At(m), SubringLocalizationDef.At(fieldRing, S, m)))
							parts := c.Conjuncts(
								fraction,
								"a lies in S",
								"b lies in S",
								"b lies off m",
								"g · b = a")
							bInL := c.Have(
								"b lies in L",
								"b ∈ L.carrier",
								BySets(subring, parts[1], comm_ring.SubringSubset.At(fieldRing, S)))
							swapped := c.Have(
								"b · g = a",
								"b * g = a",
								ByArith(L, c.MemberOf[on.L](den, bInL), gm, parts[3]))
							c.Show(
								"so b carries g into S, lies in m, and lies off m",
								BySets(
									swapped,
									bInL,
									parts[0],
									parts[1],
									parts[2],
									above,
									fractional_ideal.FractionalInverseDef.At(fieldRing, S, singleton)))
						}))
					unit := b.Have(
						"1 · g = g",
						"L.one * g = g",
						ByArith(L, gm))
					b.Show(
						"so g = 1 · g lies in S",
						BySets(unit, oneIn, fractional_ideal.FractionalInverseDef.At(fieldRing, S, singleton)))
				})
		}),
})}
