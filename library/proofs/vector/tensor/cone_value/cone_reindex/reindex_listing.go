// reindex_listing.go — the pairs of a variable with a rear point of its sector, and the pairs of a
// variable with a rear point of a larger sector, listed by one numbering: the first below their
// number N, all of them below N + M, and each listed past N lying between two pairs of its variable
// listed below N.

package cone_reindex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeExtendedPairsListing — for a finite set S of sectors holding the sector of every variable
// of C, one listing δ maps the numbers below N one-to-one onto the pairs of a variable with a rear
// point at the radius one of its sector, and the numbers below N + M one-to-one onto the extended
// pairs, of a variable with a rear point at the radius one of a sector of S its own sector lies
// within; each pair listed from N on lies on a segment between two pairs of its variable listed
// below N. The extended pairs are pairs of a variable with a rear point of one of finitely many
// sectors, so finitely many, and the pairs are among them, a sector lying within itself. A listing
// of the pairs (num_segment.FiniteListing) extends to one of the extended pairs
// (num_segment.FiniteListingFromPrefix), each numbered back by an inverse, so one-to-one
// (functions.TwoSidedInverseBijection). A rear point of a sector lies between two rear points of
// any sector within it (plane_sector.SectorRearPointsWithin), which paired with the variable are pairs.
var ConeExtendedPairsListing = coneExtendedPairsListingThm{family.Add(registry.ProofEntry{
	Name: "ConeExtendedPairsListing",
	Key:  "prop_3788ab793d973cd2",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). ∀S:set(prod(real, real)).",
		Hypotheses: []string{
			"finite(S)",
			"∀i:num. i < C.arity ⇒ C.sector(i) ∈ S",
		},
		Conclusion: "∃δ:(num → prod(num, num → real)). ∃N M:num. " +
			"    bijective_on({l:num | l < N}, «pairs»(C), δ) ∧ " +
			"    bijective_on({l:num | l < N + M}, «extended»(C, S), δ) ∧ " +
			"    (∀l:num. " +
			"        N ≤ l ∧ l < N + M ⇒ " +
			"        ∃l₁ l₂:num. ∃t:real. " +
			"            l₁ < N ∧ " +
			"            l₂ < N ∧ " +
			"            fst(δ(l₁)) = fst(δ(l)) ∧ " +
			"            fst(δ(l₂)) = fst(δ(l)) ∧ " +
			"            &0 ≤ t ∧ " +
			"            t ≤ &1 ∧ " +
			"            (∀k:num. snd(δ(l), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k)))",
		Abbrev: Abbrev{
			{Name: "rear", Text: "⋃image(λJ:prod(real, real). sector_rear_points(J, &1), S)"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		S *Expr[Set[Prod[Real, Real]]],
		finiteS, sectorsIn Fact,
	) {
		pairsSet := a.TermAs[Set[Prod[Nat, Fun[Nat, Real]]]]("«pairs»(C)")
		extendedSet := a.TermAs[Set[Prod[Nat, Fun[Nat, Real]]]]("«extended»(C, S)")
		rearOf := a.TermAs[Fun[Prod[Real, Real], Set[Fun[Nat, Real]]]](
			"λJ:prod(real, real). sector_rear_points(J, &1)")
		rearSets := a.TermAs[Set[Set[Fun[Nat, Real]]]](
			"image(λJ:prod(real, real). sector_rear_points(J, &1), S)")
		reflexive := a.Have(
			"a sector lies within itself",
			"∀I:prod(real, real). sector_within(I, I)",
			ByArith(plane_sector.SectorWithinDef))
		among := a.Have(
			"so a pair is an extended pair, its variable's sector one of S",
			"«pairs»(C) ⊆ «extended»(C, S)",
			BySets(sectorsIn, reflexive))
		rearFinite := a.Have(
			"the sectors of S have finitely many rear points at the radius one",
			"finite(«rear»)",
			By(
				finiteS,
				finite_set.FiniteUnions.At(rearSets),
				finite_set.FiniteImage.At(rearOf, S),
				set_image.ForallInImage.At(
					rearOf, S, a.TermAs[Set[Set[Fun[Nat, Real]]]]("finite")),
				plane_sector.SectorRearPointsFinite))
		cover := a.Have(
			"an extended pair is a variable with a rear point of a sector of S",
			"«extended»(C, S) ⊆ set_cross({i:num | i < C.arity}, «rear»)",
			BySets(set_product.InCrossProjections.Inst(
				TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Real]]()).At(
				a.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
				a.TermAs[Set[Fun[Nat, Real]]]("«rear»"))))
		finite := a.Have(
			"so the extended pairs are finitely many, and so are the pairs among them",
			"finite(«extended»(C, S)) ∧ finite(«pairs»(C))",
			By(
				rearFinite,
				cover,
				among,
				finite_set.FiniteProduct,
				num_segment.FiniteBelowStrict,
				finite_set.FiniteSubset))
		δ0, _, pairsListing := a.Unpack2As[Fun[Nat, Prod[Nat, Fun[Nat, Real]]], Fun[Prod[Nat, Fun[Nat, Real]], Nat]](
			GroupPremises(finite, num_segment.FiniteListing.At(pairsSet)),
			"δ₀",
			"ι₀")
		pairsParts := a.Conjuncts(
			pairsListing,
			"δ₀ lists the pairs below their number",
			"and ι₀ numbers each pair back")
		listedExtended := a.Have(
			"δ₀ lists extended pairs below the number of pairs",
			"∀i:num. i < card(«pairs»(C)) ⇒ δ₀(i) ∈ «extended»(C, S)",
			BySets(among, pairsParts[0]))
		oneToOne := a.Have(
			"and repeats none, ι₀ numbering each back",
			"injective_on({i:num | i < card(«pairs»(C))}, δ₀)",
			BySets(pairsParts[0], functions.InjectiveOnDef))
		δ, ι, extendedListing := a.Unpack2As[Fun[Nat, Prod[Nat, Fun[Nat, Real]]], Fun[Prod[Nat, Fun[Nat, Real]], Nat]](
			GroupPremises(
				finite,
				listedExtended,
				oneToOne,
				num_segment.FiniteListingFromPrefix.At(extendedSet, a.TermAs[Nat]("card(«pairs»(C))"), δ0)),
			"δ",
			"ι")
		parts := a.Conjuncts(
			extendedListing,
			"there are at least as many extended pairs as pairs",
			"δ lists the pairs first, as δ₀ does",
			"δ lists the extended pairs below their number",
			"and ι numbers each extended pair back")
		a.Take(δ)
		a.Take(a.TermAs[Nat]("card(«pairs»(C))"))
		a.Take(a.TermAs[Nat]("card(«extended»(C, S)) - card(«pairs»(C))"))
		total := a.Have(
			"N + M is the number of extended pairs",
			"card(«pairs»(C)) + (card(«extended»(C, S)) - card(«pairs»(C))) = card(«extended»(C, S))",
			ByArith(parts[0]))
		first := a.Have(
			"δ lists the pairs below N, and ι numbers each back",
			"∀l:num. l < card(«pairs»(C)) ⇒ δ(l) ∈ «pairs»(C) ∧ ι(δ(l)) = l",
			ByArith(pairsParts[0], parts[0], parts[1], parts[2]))
		back := a.Have(
			"ι numbers a pair below N, where δ lists it",
			"∀d:prod(num, num → real). d ∈ «pairs»(C) ⇒ ι(d) < card(«pairs»(C)) ∧ δ(ι(d)) = d",
			Derive(func(b *Argument) {
				d := b.FixAs[Prod[Nat, Fun[Nat, Real]]]("d")
				inPairs := b.Assume()
				place := b.TermAs[Nat]("ι₀(d)")
				b.Show(
					"d is δ at its place under ι₀, below N, which ι returns",
					By(pairsParts[1].At(d), inPairs, parts[1].At(place), first.At(place)))
			}))
		below := a.TermAs[Set[Nat]]("{l:num | l < card(«pairs»(C))}")
		pairsListed := a.Have(
			"so δ maps the numbers below N one-to-one onto the pairs, ι undoing it",
			"bijective_on({l:num | l < card(«pairs»(C))}, «pairs»(C), δ)",
			By(
				first,
				back,
				functions.TwoSidedInverseBijection.At(below, pairsSet, δ, ι),
				functions.BijectiveOnDef))
		allBelow := a.TermAs[Set[Nat]]("{l:num | l < card(«extended»(C, S))}")
		extendedListed := a.Have(
			"and the numbers below N + M one-to-one onto the extended pairs",
			"bijective_on({l:num | l < card(«extended»(C, S))}, «extended»(C, S), δ)",
			By(
				parts[2],
				parts[3],
				functions.TwoSidedInverseBijection.At(allBelow, extendedSet, δ, ι),
				functions.BijectiveOnDef))
		between := a.Have(
			"every extended pair δ lists lies between two pairs of its variable listed below N",
			Statement{
				Binders:    "∀l:num.",
				Hypotheses: []string{"l < card(«extended»(C, S))"},
				Conclusion: "∃l₁ l₂:num. ∃t:real. " +
					"    l₁ < card(«pairs»(C)) ∧ " +
					"    l₂ < card(«pairs»(C)) ∧ " +
					"    fst(δ(l₁)) = fst(δ(l)) ∧ " +
					"    fst(δ(l₂)) = fst(δ(l)) ∧ " +
					"    &0 ≤ t ∧ " +
					"    t ≤ &1 ∧ " +
					"    (∀k:num. snd(δ(l), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k))",
			},
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				below := b.Assume()
				listed := b.Have(
					"δ(l) is an extended pair",
					"fst(δ(l)) < C.arity ∧ "+
						"(∃J:prod(real, real). "+
						"    J ∈ S ∧ sector_within(C.sector(fst(δ(l))), J) ∧ snd(δ(l)) ∈ sector_rear_points(J, &1))",
					By(parts[2].At(l), below))
				extended := b.Conjuncts(
					listed,
					"its variable is one of C's",
					"its point is a rear point of a sector of S its variable's sector lies within")
				J, onJ := b.UnpackAs[Prod[Real, Real]](extended[1], "J")
				onParts := b.Conjuncts(
					onJ,
					"J is a sector of S",
					"the sector of the variable lies within J",
					"the point is a rear point of J")
				_, _, t, segment := b.Unpack3As[Fun[Nat, Real], Fun[Nat, Real], Real](
					GroupPremises(
						onParts[1],
						onParts[2],
						At(
							plane_sector.SectorRearPointsWithin,
							J,
							b.TermAs[Prod[Real, Real]]("C.sector(fst(δ(l)))"),
							b.TermAs[Real]("&1"),
							b.TermAs[Fun[Nat, Real]]("snd(δ(l))"))),
					"u",
					"w",
					"t")
				paired := b.Have(
					"paired with the variable of δ(l), the two ends u and w are pairs",
					"(fst(δ(l)), u) ∈ «pairs»(C) ∧ (fst(δ(l)), w) ∈ «pairs»(C)",
					By(extended[0], segment, pairs.Fst, pairs.Snd))
				uPair := b.TermAs[Prod[Nat, Fun[Nat, Real]]]("(fst(δ(l)), u)")
				wPair := b.TermAs[Prod[Nat, Fun[Nat, Real]]]("(fst(δ(l)), w)")
				b.Take(b.TermAs[Nat]("ι((fst(δ(l)), u))"))
				b.Take(b.TermAs[Nat]("ι((fst(δ(l)), w))"))
				b.Take(t)
				b.Show(
					"the places of the two ends under ι, below N, where δ lists them",
					By(paired, segment, back.At(uPair), back.At(wPair), pairs.Fst, pairs.Snd))
			}))
		a.Show(
			"δ lists the pairs below N and the extended pairs below N "+
				"+ M, each extended pair between two pairs of its variable",
			total.Rw(),
			By(pairsListed, extendedListed, between))
	}),
})}
