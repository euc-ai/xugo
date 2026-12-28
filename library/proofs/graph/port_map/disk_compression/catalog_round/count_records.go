package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// FullRecordCount — the full records over records of heat at most t number at most
// 2^((t + 1)·16384w) when the records number at most 2^(6w) and at most 2^(4·1000(h + 1)·2w) full
// records lie over a record of heat h, as many as the labellings of its four ports below
// 2^(1000(h + 1)·2w). Grouped by the record they lie over, a record of heat at most t, they
// number at most 2^(6w) times 2^(4·1000(t + 1)·2w) (CardFibresBound), and
// 6w + 8000(t + 1)w ≤ 16384(t + 1)w. The factor 16384 is the one by which a round widens a kit;
// any factor from 8006 on would carry this count.
var FullRecordCount = fullRecordCountThm{family.Add(registry.ProofEntry{
	Name: "FullRecordCount",
	Key:  "prop_ad3b7ba2856dc8e5",
	Reading: "Q is the set of full records, π(j) the record a full record j lies " +
		"over and θ the heat of a record, so a full record has the heat of its record.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). ∀Q:set(B). ∀π:(B → A). ∀θ:(A → num). ∀w t:num.",
		Hypotheses: []string{
			"finite(R)",
			"card(R) ≤ 2 ^ (6 * w)",
			"image(π, Q) ⊆ R",
			"∀r:A. r ∈ R ⇒ finite(«fibre»(r)) ∧ card(«fibre»(r)) ≤ 2 ^ (4 * (1000 * (θ(r) + 1) * (2 * w)))",
		},
		Conclusion: "finite(«cool») ∧ card(«cool») ≤ 2 ^ ((t + 1) * (16384 * w))",
		Abbrev: Abbrev{
			{Name: "fibre", Text: "λr:A. {j:B | j ∈ Q ∧ π(j) = r}"},
			{Name: "cool", Text: "{j:B | j ∈ Q ∧ θ(π(j)) ≤ t}"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			Q *Expr[Set[B]],
			π *Arrow[B, A],
			θ *Arrow[A, Nat],
			w, t *Expr[Nat],
			finiteR, fewR, over, fibres Fact,
		) {
			cold := a.TermAs[Set[A]]("{r:A | r ∈ R ∧ θ(r) ≤ t}")
			bound := a.TermAs[Nat]("2 ^ (4 * (1000 * (t + 1) * (2 * w)))")
			coldRecords := a.Have(
				"the records of heat at most t are among R, so at most 2^(6w) of them",
				"finite({r:A | r ∈ R ∧ θ(r) ≤ t}) ∧ card({r:A | r ∈ R ∧ θ(r) ≤ t}) ≤ 2 ^ (6 * w)",
				BySets(finiteR, fewR, cardinality.BoundedCountOfSubset.At(cold, R, a.TermAs[Nat]("2 ^ (6 * w)"))))
			coldFibres := a.Have(
				"over a record of heat at most t lie at most 2^(4·1000(t + 1)·2w) full records of heat at most t",
				Statement{
					Binders: "∀r:A.",
					Hypotheses: []string{
						"r ∈ R",
						"θ(r) ≤ t",
					},
					Conclusion: "finite({j:B | j ∈ «cool» ∧ π(j) = r}) ∧ " +
						"card({j:B | j ∈ «cool» ∧ π(j) = r}) ≤ 2 ^ (4 * (1000 * (t + 1) * (2 * w)))",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[A]("r")
					coldR := b.Assume()
					widened := b.Have(
						"the fibre over r holds at most 2^(4·1000(θ(r) + 1)·2w) full records, and θ(r) ≤ t",
						"finite(«fibre»(r)) ∧ card(«fibre»(r)) ≤ 2 ^ (4 * (1000 * (t + 1) * (2 * w)))",
						ByArith(
							fibres.At(r),
							coldR,
							nat_order.PowTwoMonotone.At(
								b.TermAs[Nat]("4 * (1000 * (θ(r) + 1) * (2 * w))"),
								b.TermAs[Nat]("4 * (1000 * (t + 1) * (2 * w))"))))
					b.Show(
						"and the full records of heat at most t over r lie in it",
						BySets(
							widened,
							cardinality.BoundedCountOfSubset.At(
								b.TermAs[Set[B]]("{j:B | j ∈ «cool» ∧ π(j) = r}"),
								b.TermAs[Set[B]]("«fibre»(r)"),
								bound)))
				}))
			lying := a.Have(
				"a full record of heat at most t lies over a record of R of heat at most t",
				"∀j:B. j ∈ «cool» ⇒ π(j) ∈ R ∧ θ(π(j)) ≤ t",
				BySets(over))
			grouped := a.Have(
				"grouped by the record they lie over, the full records of heat at most t are counted by fibres",
				"finite(«cool») ∧ "+
					"card(«cool») ≤ card({r:A | r ∈ R ∧ θ(r) ≤ t}) * 2 ^ (4 * (1000 * (t + 1) * (2 * w)))",
				By(
					coldFibres,
					lying,
					coldRecords,
					nat_sum.CardFibresBound.At(a.TermAs[Set[B]]("«cool»"), cold, π, bound)))
			a.Show(
				"2^(6w)·2^(4·1000(t + 1)·2w) is 2^(6w + 8000(t + 1)w), and 6w + 8000(t + 1)w ≤ 16384(t + 1)w",
				ByArith(
					coldRecords,
					grouped,
					nat_arith.PowAdd.At(
						a.TermAs[Nat]("2"), a.TermAs[Nat]("6 * w"), a.TermAs[Nat]("4 * (1000 * (t + 1) * (2 * w))")),
					nat_order.PowTwoMonotone.At(
						a.TermAs[Nat]("6 * w + 4 * (1000 * (t + 1) * (2 * w))"),
						a.TermAs[Nat]("(t + 1) * (16384 * w)"))))
		}),
})}

// NewRecordCount — the records of the expanded knit number at most 2^(6w) when there are at most
// 2^w descriptors, each with at most 2^(2·2w) alternatives, and the window of each alternative has
// at most 2^w vertices. The tags number at most 2^(2·2w) for each descriptor (TagCount), and over
// a tag c lie the records (c, v) with v a vertex of its window, so counting by fibres
// (CardFibresBound) the records number at most 2^w·2^(2·2w)·2^w.
var NewRecordCount = newRecordCountThm{family.Add(registry.ProofEntry{
	Name: "NewRecordCount",
	Key:  "prop_7e4166b332ed6897",
	Reading: "The tags and records are those of CatalogConfigurations: X₀ the descriptors, m(x) " +
		"the number of alternatives of x and U₁((x, i)) the vertices of the window of its alternative i.",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). ∀m:(C → num). ∀U₁:(prod(C, num) → set(num)). ∀w:num.",
		Hypotheses: []string{
			"finite(X₀)",
			"card(X₀) ≤ 2 ^ w",
			"∀x:C. x ∈ X₀ ⇒ m(x) ≤ 2 ^ (2 * (2 * w))",
			"∀c:prod(C, num). c ∈ «tags» ⇒ finite(U₁(c)) ∧ card(U₁(c)) ≤ 2 ^ w",
		},
		Conclusion: "finite(«records») ∧ card(«records») ≤ 2 ^ (6 * w)",
		Abbrev: Abbrev{
			{Name: "tags", Text: "{c:prod(C, num) | fst(c) ∈ X₀ ∧ snd(c) < m(fst(c))}"},
			{Name: "records", Text: "{r:prod(prod(C, num), num) | fst(r) ∈ «tags» ∧ snd(r) ∈ U₁(fst(r))}"},
		},
	},
		func(
			a *Argument,
			X0 *Expr[Set[C]],
			m *Arrow[C, Nat],
			U1 *Arrow[Prod[C, Nat], Set[Nat]],
			w *Expr[Nat],
			finiteX, fewX, alternatives, windows Fact,
		) {
			alternativeBound := a.TermAs[Nat]("2 ^ (2 * (2 * w))")
			windowBound := a.TermAs[Nat]("2 ^ w")
			tags := a.TermAs[Set[Prod[C, Nat]]]("«tags»")
			tagCount := a.Have(
				"the tags, at most 2^(2·2w) for each descriptor, are finitely many",
				"finite(«tags») ∧ card(«tags») ≤ card(X₀) * 2 ^ (2 * (2 * w))",
				By(finiteX, alternatives, TagCount.At(X0, m, alternativeBound)))
			recordFibres := a.Have(
				"over a tag c lie the records (c, v) with v a vertex of its window, at most 2^w of them",
				Statement{
					Binders: "∀c:prod(C, num).",
					Hypotheses: []string{
						"c ∈ «tags»",
					},
					Conclusion: "finite({r:prod(prod(C, num), num) | r ∈ «records» ∧ fst(r) = c}) ∧ " +
						"card({r:prod(prod(C, num), num) | r ∈ «records» ∧ fst(r) = c}) ≤ 2 ^ w",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Prod[C, Nat]]("c")
					inTags := b.Assume()
					b.Show(
						"a record over c is the pair of c with its second coordinate",
						BySets(
							windows.At(c),
							inTags,
							cardinality.BoundedCountOfImage.At(
								b.TermAs[Fun[Nat, Prod[Prod[C, Nat], Nat]]]("λi:num. (c, i)"),
								U1.Apply(c),
								windowBound),
							cardinality.BoundedCountOfSubset.At(
								b.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("{r:prod(prod(C, num), num) | r ∈ «records» ∧ fst(r) = c}"),
								b.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("image(λi:num. (c, i), U₁(c))"),
								windowBound),
							pairs.PairEta))
				}))
			recordCount := a.Have(
				"grouped by their tag, the records are counted by fibres",
				"finite(«records») ∧ card(«records») ≤ card(«tags») * 2 ^ w",
				By(
					recordFibres,
					tagCount,
					nat_sum.CardFibresBound.At(
						a.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("«records»"),
						tags,
						a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Prod[C, Nat]]]("λr:prod(prod(C, num), num). fst(r)"),
						windowBound)))
			a.Show(
				"2^w·2^(2·2w)·2^w is 2^(6w)",
				ByArith(
					fewX,
					tagCount,
					recordCount,
					nat_arith.PowAdd.At(a.TermAs[Nat]("2"), w, a.TermAs[Nat]("2 * (2 * w)")),
					nat_arith.PowAdd.At(a.TermAs[Nat]("2"), a.TermAs[Nat]("w + 2 * (2 * w)"), w),
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("w + 2 * (2 * w) + w"), a.TermAs[Nat]("6 * w")),
					nat_order.LessEqMulMono.At(alternativeBound, a.TermAs[Nat]("card(X₀)"), windowBound),
					nat_order.LessEqMulMono.At(
						windowBound,
						a.TermAs[Nat]("card(«tags»)"),
						a.TermAs[Nat]("2 ^ w * 2 ^ (2 * (2 * w))"))))
		}),
})}
