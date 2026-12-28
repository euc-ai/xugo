// packed_format.go — the format of a word grouped at its
// legs' sites: finitely many packed labels at every site, and the one zero
// label at a site no leg stands on.

package index_placement

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PackedFormatFinite — a word format with finitely many labels on each of
// its m legs, and the one zero label beyond them, grouped by placing the leg
// j at the site v(j): the packed labels at any site are finitely many, and at
// a site off the legs' sites they are the one zero label. The choices at a
// site are the choices on the legs standing there, finitely many functions
// on a finite set of legs, and at a site with no leg the one zero choice,
// whose pack is the zero label.
var PackedFormatFinite = packedFormatFiniteThm{family.Add(registry.ProofEntry{
	Name: "PackedFormatFinite",
	Key:  "prop_c1929414112a4086",
	Build: family.Theorem(Statement{
		Binders: "∀L:(num → set(num → num)). ∀v:(num → B). ∀S:set(B). ∀m:num.",
		Hypotheses: []string{
			"∀j:num. j < m ⇒ finite(L(j))",
			"∀j:num. m ≤ j ⇒ L(j) = {λk:num. 0}",
			"image(v, {j:num | j < m}) ⊆ S",
		},
		Conclusion: "(∀s:B. finite(«packs»(s))) ∧ (∀s:B. s ∉ S ⇒ «packs»(s) = {λk:num. 0})",
		Abbrev: Abbrev{
			// The legs standing at a site, the choices of labels over the indices placed there and over
			// those legs alone, and the packed labels of the site.
			{Name: "legsAt", Text: "λs:B. {i:num | i < m ∧ v(i) = s}"},
			{Name: "choicesAt", Text: "λs:B. indexed_functions({i:num | v(i) = s}, λi:num. λk:num. 0, L)"},
			{Name: "legChoices", Text: "λs:B. indexed_functions(«legsAt»(s), λi:num. λk:num. 0, L)"},
			{Name: "packs", Text: "λs:B. {label_pack(y) | y | y ∈ «choicesAt»(s)}"},
		},
	}, func(
		a *Argument,
		L *Arrow[Nat, Set[Fun[Nat, Nat]]],
		v *Arrow[Nat, B],
		S *Expr[Set[B]],
		m *Expr[Nat],
		finiteLabels, zeroBeyond, sitesIn Fact,
	) {
		// A label, and a choice of one label at every index.
		type label = Fun[Nat, Nat]
		type choice = Fun[Nat, label]
		zero := a.TermAs[choice]("λi:num. λk:num. 0")
		onLegs := a.Have(
			"the choices at a site are the choices on the legs standing "+
				"there: every other index at the site carries the one zero label",
			"∀s:B. «choicesAt»(s) = «legChoices»(s)",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				among := b.Have(
					"the legs at s are among the indices at s",
					"«legsAt»(s) ⊆ {i:num | v(i) = s}",
					BySets())
				beyond := b.Have(
					"an index at s that is no leg lies at m or beyond, where the format has the zero label",
					"∀i:num. v(i) = s ∧ i ∉ «legsAt»(s) ⇒ L(i) = {λk:num. 0}",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						atSite := c.Assume()
						c.Show(
							"not a leg, so m ≤ i",
							ByArith(atSite, zeroBeyond.At(i)))
					}))
				b.Show(
					"the singleton factors beyond the legs drop",
					By(
						among,
						beyond,
						At(
							indexed_functions.IndexedFunctionsSingletonFactors.Inst(
								TypeBinder.BindA[label](), TypeBinder.BindI[Nat]()),
							b.TermAs[Set[Nat]]("«legsAt»(s)"),
							b.TermAs[Set[Nat]]("{i:num | v(i) = s}"),
							zero,
							L)))
			}))
		finiteLegs := a.Have(
			"finitely many legs stand at a site",
			"∀s:B. finite(«legsAt»(s))",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.Show(
					"a subset of the legs",
					BySets(
						At(num_segment.FiniteBelowStrict, m),
						At(
							finite_set.FiniteSubset.Inst[Nat](),
							b.TermAs[Set[Nat]]("«legsAt»(s)"),
							b.TermAs[Set[Nat]]("{j:num | j < m}"))))
			}))
		finiteChoices := a.Have(
			"so there are finitely many choices on them",
			"∀s:B. finite(«legChoices»(s))",
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				b.Show(
					"finitely many legs, finitely many labels on each",
					By(
						finiteLabels,
						finiteLegs.At(s),
						At(
							indexed_functions.IndexedFunctionsFinite.Inst(
								TypeBinder.BindA[label](), TypeBinder.BindI[Nat]()),
							b.TermAs[Set[Nat]]("«legsAt»(s)"),
							zero,
							L)))
			}))
		finitePacks := a.Have(
			"and finitely many packed labels at every site",
			"∀s:B. finite(«packs»(s))",
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				b.Show(
					"the image of the choices under the pack",
					By(
						onLegs.At(s),
						finiteChoices.At(s),
						At(
							set_image.SimpleImage.Inst(TypeBinder.BindA[choice](), TypeBinder.BindB[label]()),
							b.TermAs[Fun[choice, label]]("label_pack"),
							b.TermAs[Set[choice]]("«choicesAt»(s)")),
						At(
							finite_set.FiniteImage.Inst(TypeBinder.BindA[choice](), TypeBinder.BindB[label]()),
							b.TermAs[Fun[choice, label]]("label_pack"),
							b.TermAs[Set[choice]]("«legChoices»(s)"))))
			}))
		noLegs := a.Have(
			"no leg stands at a site off S",
			"∀s:B. s ∉ S ⇒ «legsAt»(s) = ∅",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				outside := b.Assume()
				b.Show(
					"the legs' sites lie in S",
					BySets(outside, sitesIn))
			}))
		zeroChoice := a.Have(
			"so the choices there are the one zero choice",
			"∀s:B. s ∉ S ⇒ «choicesAt»(s) = {λi:num. λk:num. 0}",
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				outside := b.Assume()
				b.Show(
					"the choices on no legs",
					By(
						outside,
						noLegs.At(s),
						onLegs.At(s),
						At(
							indexed_functions.IndexedFunctionsEmpty.Inst(
								TypeBinder.BindA[label](), TypeBinder.BindI[Nat]()),
							zero,
							L)))
			}))
		zeroPack := a.Have(
			"whose pack is the zero label",
			"∀s:B. s ∉ S ⇒ «packs»(s) = {λk:num. 0}",
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				outside := b.Assume()
				choices := b.Have(
					"the choices at s are the one zero choice",
					"«choicesAt»(s) = {λi:num. λk:num. 0}",
					By(outside, zeroChoice.At(s)))
				b.Show(
					"the pack of the zero choice is the zero label",
					choices.Rw(),
					BySets(LabelPackZero))
			}))
		a.Show(
			"finitely many packed labels everywhere, the zero label off S",
			By(finitePacks, zeroPack))
	}),
})}
