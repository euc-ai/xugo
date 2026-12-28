package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ExpansionSums — a sum over the expansion of a choice runs over the parts and the chosen
// windows: when j chooses an alternative of the catalog Γ for each of the finitely many parts P of
// X₀, each chosen window finite, a sum over the records of the expansion, of reals, of integers or
// of numbers, is the sum over the parts x of the sums over the vertices u of the window chosen for
// x of the summand at the record ((x, j(x)), u); so when each chosen window has at most c vertices
// for each vertex of U(x), the expansion has at most c records for each of those vertices. The
// records of the expansion correspond one-to-one to the pairs (x, u) of a part and a vertex of the
// window chosen for it, so a sum over the expansion is the sum over those pairs (Reindex), a sum
// over pairs is a double sum (Fubini), and the count is the sum of the sizes of the chosen windows.
var ExpansionSums = expansionSumsThm{family.Add(registry.ProofEntry{
	Name: "ExpansionSums",
	Key:  "prop_cc226a01631adb1e",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀U:(C → set(num)). " +
			"∀P:set(C). " +
			"∀j:(C → num).",
		Hypotheses: []string{
			"finite(P)",
			"P ⊆ X₀",
			"∀x:C. x ∈ P ⇒ finite(Γ(x).window(j(x)))",
			"j ∈ «choices»",
		},
		Conclusion: "(∀f:(prod(prod(C, num), num) → real). " +
			"    Σ_{r∈«expand»(j)} f(r) = Σ_{x∈P} Σ_{u∈Γ(x).window(j(x))} f(((x, j(x)), u))) ∧ " +
			"(∀f:(prod(prod(C, num), num) → int). " +
			"    Σ_{r∈«expand»(j)} f(r) = Σ_{x∈P} Σ_{u∈Γ(x).window(j(x))} f(((x, j(x)), u))) ∧ " +
			"(∀f:(prod(prod(C, num), num) → num). " +
			"    Σ_{r∈«expand»(j)} f(r) = Σ_{x∈P} Σ_{u∈Γ(x).window(j(x))} f(((x, j(x)), u))) ∧ " +
			"(∀c:num. " +
			"    (∀x:C. x ∈ P ⇒ card(Γ(x).window(j(x))) ≤ c * card(U(x))) ⇒ " +
			"    card(«expand»(j)) ≤ c * Σ_{x∈P} card(U(x)))",
		Abbrev: Abbrev{
			{Name: "choices", Text: "indexed_functions(P, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "expand", Text: "λj:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ P ∧ snd(fst(r)) = j(fst(fst(r)))}"},
			// The entries below are read by the proof's claims only.
			{Name: "pairs", Text: "{p:prod(C, num) | fst(p) ∈ P ∧ snd(p) ∈ Γ(fst(p)).window(j(fst(p)))}"},
			{Name: "record", Text: "λp:prod(C, num). ((fst(p), j(fst(p))), snd(p))"},
			{Name: "pair", Text: "λr:prod(prod(C, num), num). (fst(fst(r)), snd(r))"},
		},
	},
		func(
			a *Argument,
			X0 *Expr[Set[C]],
			Γ *Arrow[C, catalog_round.DiskAlternatives[B]],
			U *Arrow[C, Set[Nat]],
			P *Expr[Set[C]],
			j *Arrow[C, Nat],
			finiteP, inX, finiteNew, choice Fact,
		) {
			expansion := a.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("«expand»(j)")
			newPairs := a.TermAs[Set[Prod[C, Nat]]]("«pairs»")
			record := a.TermAs[Fun[Prod[C, Nat], Prod[Prod[C, Nat], Nat]]]("«record»")
			pair := a.TermAs[Fun[Prod[Prod[C, Nat], Nat], Prod[C, Nat]]]("«pair»")
			chosen := a.TermAs[Fun[C, Set[Nat]]]("λx:C. Γ(x).window(j(x))")
			noIndex := a.TermAs[Fun[C, Nat]]("λx:C. 0")
			indices := a.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}")
			newListed := a.Have(
				"the pairs of a part and a vertex of its chosen window",
				"«pairs» = {(x, u) | x:C, u:num | x ∈ P ∧ u ∈ Γ(x).window(j(x))}",
				BySets(pairs.Fst, pairs.Snd, pairs.PairEta))
			back := a.Have(
				"each record of the expansion is the record of its pair",
				"∀r:prod(prod(C, num), num). r ∈ «expand»(j) ⇒ «pair»(r) ∈ «pairs» ∧ «record»(«pair»(r)) = r",
				Derive(func(b *Argument) {
					r := b.FixAs[Prod[Prod[C, Nat], Nat]]("r")
					inExpansion := b.Assume()
					part := b.TermAs[C]("fst(fst(r))")
					vertex := b.TermAs[Nat]("snd(r)")
					b.Show(
						"a record over the part x at its chosen alternative is ((x, j(x)), u)",
						BySets(
							inExpansion,
							pairs.Fst.At(part, vertex),
							pairs.Snd.At(part, vertex),
							pairs.PairEta.At(r),
							pairs.PairEta.At(b.TermAs[Prod[C, Nat]]("fst(r)"))))
				}))
			forth := a.Have(
				"the record of each pair lies in the expansion, and its pair is the pair it came from",
				"∀p:prod(C, num). p ∈ «pairs» ⇒ «record»(p) ∈ «expand»(j) ∧ «pair»(«record»(p)) = p",
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[C, Nat]]("p")
					inPairs := b.Assume()
					part := b.TermAs[C]("fst(p)")
					alternative := b.TermAs[Nat]("j(fst(p))")
					window := b.TermAs[Prod[C, Nat]]("(fst(p), j(fst(p)))")
					vertex := b.TermAs[Nat]("snd(p)")
					b.Show(
						"its part is a descriptor and its alternative one of the part's",
						BySets(
							choice,
							inPairs,
							inX,
							pairs.Fst.At(window, vertex),
							pairs.Snd.At(window, vertex),
							pairs.Fst.At(part, alternative),
							pairs.Snd.At(part, alternative),
							pairs.PairEta.At(p),
							indexed_functions.IndexedFunctionsCoordinate.At(P, noIndex, indices, part, j)))
				}))
			finiteNewPairs := a.Have(
				"there are finitely many pairs of a part and a vertex of its chosen window",
				"finite(«pairs»)",
				newListed.Rw(),
				By(
					finiteP,
					finiteNew,
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[C, Nat, Prod[C, Nat]]]("λ(x:C) (u:num). (x, u)"),
						P,
						chosen)))
			a.Show(
				"sums over the expansion run over the pairs, and so does the count",
				SplitConjAll(
					Case(
						"a real sum over the expansion runs over the parts and their chosen windows",
						Derive(func(b *Argument) {
							f := b.FixAs[Fun[Prod[Prod[C, Nat], Nat], Real]]("f")
							reindexed := b.Have(
								"it runs over the pairs, each giving its record",
								"Σ_{p∈«pairs»} f(«record»(p)) = Σ_{r∈«expand»(j)} f(r)",
								Unfold(real_sum.RealSumDef),
								By(
									back,
									forth,
									monoidal.Reindex.Read(real_ring.MonoidalAdd).At(
										newPairs,
										expansion,
										b.TermAs[Fun[Prod[C, Nat], Real]]("λp:prod(C, num). f(«record»(p))"),
										f,
										record,
										pair)))
							b.Show(
								"and a sum over the pairs is a double sum",
								By(
									finiteP,
									finiteNew,
									newListed,
									reindexed,
									real_sum.Fubini.At(
										P,
										chosen,
										b.TermAs[Fun2[C, Nat, Real]]("λx:C. λu:num. f(((x, j(x)), u))"))))
						})),
					Case(
						"an integer sum over the expansion runs over the parts and their chosen windows",
						Derive(func(b *Argument) {
							f := b.FixAs[Fun[Prod[Prod[C, Nat], Nat], Int]]("f")
							summand := b.TermAs[Fun2[C, Nat, Int]]("λx:C. λu:num. f(((x, j(x)), u))")
							reindexed := b.Have(
								"it runs over the pairs, each giving its record",
								"Σ_{p∈«pairs»} f(«record»(p)) = Σ_{r∈«expand»(j)} f(r)",
								Unfold(int_sum.IntSumDef),
								By(
									back,
									forth,
									monoidal.Reindex.Read(int_ring.MonoidalAdd).At(
										newPairs,
										expansion,
										b.TermAs[Fun[Prod[C, Nat], Int]]("λp:prod(C, num). f(«record»(p))"),
										f,
										record,
										pair)))
							double := b.Have(
								"a sum over the pairs is a double sum",
								"Σ_{p∈«pairs»} f(«record»(p)) = Σ_{x∈P} Σ_{u∈Γ(x).window(j(x))} f(((x, j(x)), u))",
								Unfold(int_sum.IntSumDef),
								By(
									finiteP,
									finiteNew,
									newListed,
									monoidal.Fubini.Read(int_ring.MonoidalAdd).At(P, chosen, summand),
									pairs.PairedLambda.At(summand)))
							b.Show(
								"so the two sums agree",
								By(reindexed, double))
						})),
					Case(
						"a natural sum over the expansion runs over the parts and their chosen windows",
						Derive(func(b *Argument) {
							f := b.FixAs[Fun[Prod[Prod[C, Nat], Nat], Nat]]("f")
							summand := b.TermAs[Fun2[C, Nat, Nat]]("λx:C. λu:num. f(((x, j(x)), u))")
							reindexed := b.Have(
								"it runs over the pairs, each giving its record",
								"Σ_{p∈«pairs»} f(«record»(p)) = Σ_{r∈«expand»(j)} f(r)",
								Unfold(nat_sum.NatSumDef),
								By(
									back,
									forth,
									monoidal.Reindex.Read(nat_sum.MonoidalNatAdd).At(
										newPairs,
										expansion,
										b.TermAs[Fun[Prod[C, Nat], Nat]]("λp:prod(C, num). f(«record»(p))"),
										f,
										record,
										pair)))
							double := b.Have(
								"a sum over the pairs is a double sum",
								"Σ_{p∈«pairs»} f(«record»(p)) = Σ_{x∈P} Σ_{u∈Γ(x).window(j(x))} f(((x, j(x)), u))",
								Unfold(nat_sum.NatSumDef),
								By(
									finiteP,
									finiteNew,
									newListed,
									monoidal.Fubini.Read(nat_sum.MonoidalNatAdd).At(P, chosen, summand),
									pairs.PairedLambda.At(summand)))
							b.Show(
								"so the two sums agree",
								By(reindexed, double))
						})),
					Case(
						"with at most c vertices of a chosen window for each vertex "+
							"of U(x), the expansion has at most c records for each of them",
						Derive(func(b *Argument) {
							c := b.FixAs[Nat]("c")
							few := b.Assume()
							newCount := b.Have(
								"the records of the expansion are as many as their pairs",
								"card(«expand»(j)) = Σ_{x∈P} card(Γ(x).window(j(x)))",
								By(
									forth,
									back,
									finiteNewPairs,
									newListed,
									finiteP,
									finiteNew,
									cardinality.MutualInversesCard.At(newPairs, expansion, record, pair),
									nat_sum.CardProductDependent.At(P, chosen)))
							b.Show(
								"sum the bound over the parts",
								ByArith(
									newCount,
									finiteP,
									few,
									nat_sum.Monotone.At(
										P,
										b.TermAs[Fun[C, Nat]]("λx:C. card(Γ(x).window(j(x)))"),
										b.TermAs[Fun[C, Nat]]("λx:C. c * card(U(x))")),
									nat_sum.ScalarLeft.At(c, b.TermAs[Fun[C, Nat]]("λx:C. card(U(x))"), P)))
						}))))
		}),
})}
