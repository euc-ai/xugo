package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// KitSlabPartsCounts — the counts of a deck with its catalog: the deck has fewer than 2^w records, each of
// positive mass; the configurations of new records at one input are finitely many; and a descriptor has
// positive volume and at most 2^(factor·2w) alternatives. card(R) + 2 ≤ (card(R) + 2)^K ≤ 2^w as K is
// positive, and q is positive. The descriptors are finitely many and the windows of their alternatives
// finite, so the new records are finitely many (CatalogRecordsFinite) and so are their subsets. A window
// is nonempty and the mass of one vertex is positive; 2·2w ≤ factor·2w.
var KitSlabPartsCounts = kitSlabPartsCountsThm{family.Add(registry.ProofEntry{
	Name: "KitSlabPartsCounts",
	Key:  "prop_71376d8bdf66b1f",
	Reading: "R are the records of the deck, with heats θ. X₀ are the descriptors: " +
		"U(x) and ρ(x, u) are the window and the rows of x. Γ(x) are the alternatives of " +
		"x, and the vertex u of the window of the alternative j is the new record ((x, j), " +
		"u), with terminal «new terminal», bit «new bit» and sockets «new socket». n is " +
		"the number of terminals and ι the input. The hypotheses are what KitSlabParts' " +
		"«deck» and «catalog» give, and the conclusion is its «parts» clauses on counts.",
	Build: family.Theorem(Statement{
		Binders: "∀K α w n:num. " +
			"∀R:set(A). " +
			"∀θ:(A → num). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(num)). " +
			"∀ι:(num → num).",
		Hypotheses: []string{
			"0 < K",
			"2 ≤ α",
			"finite(R)",
			"(card(R) + 2) ^ K ≤ 2 ^ w",
			"finite(X₀)",
			"∀x:C. x ∈ X₀ ⇒ U(x) ≠ ∅ ∧ finite(U(x))",
			"∀x:C. x ∈ X₀ ⇒ Γ(x).count ≤ 2 ^ (2 * (2 * w))",
			"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
		},
		Conclusion: "(finite(R) ∧ card(R) < 2 ^ w) ∧ " +
			"(∀q:A. q ∈ R ⇒ 0 < «q»(α, K) ^ θ(q)) ∧ " +
			"finite(disk_configurations(disk_catalog_records(X₀, Γ), " +
			"        n, " +
			"        «new terminal», " +
			"        «new bit», " +
			"        «new socket», " +
			"        ι)) ∧ " +
			"(∀x:C. x ∈ X₀ ⇒ 0 < Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u)) ∧ Γ(x).count ≤ 2 ^ («factor»(K) * (2 * w)))",
	},
		func(
			a *Argument,
			K, α, w, n *Expr[Nat],
			R *Expr[Set[A]],
			θ *Arrow[A, Nat],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			ρ *Arrow2[C, Nat, A],
			Γ Term,
			ι *Arrow[Nat, Nat],
			positive, shrink, finiteR, few, finiteX, windows, alternatives, newWindows Fact,
		) {
			records := a.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("disk_catalog_records(X₀, Γ)")
			a.Show(
				"the five counts",
				SplitConjAll(
					Case(
						"the deck is finite",
						By(finiteR)),
					Case(
						"with fewer than 2^w records, card(R) + 2 being at most its Kth power",
						ByArith(positive, few, nat_order.LessEqSelfPow.At(a.TermAs[Nat]("card(R) + 2"), K))),
					Case(
						"q is positive, so every mass q^θ is",
						ByArith(shrink)),
					Case(
						"the configurations of new records are finitely many",
						Derive(func(p *Argument) {
							finiteRecords := p.Have(
								"the new records are finitely many",
								"finite(disk_catalog_records(X₀, Γ))",
								By(finiteX, newWindows, At(knit_catalog.CatalogRecordsFinite, X0, Γ)))
							subsets := p.Have(
								"a configuration of new records is a set of new records",
								"disk_configurations(disk_catalog_records(X₀, Γ), "+
									"    n, "+
									"    «new terminal», "+
									"    «new bit», "+
									"    «new socket», "+
									"    ι) ⊆ "+
									"{Q:set(prod(prod(C, num), num)) | Q ⊆ disk_catalog_records(X₀, Γ)}",
								BySets())
							p.Show(
								"and a finite set has finitely many subsets",
								By(
									finiteRecords,
									subsets,
									finite_set.FinitePowerset.At(records),
									finite_set.FiniteSubset.At(
										p.TermAs[Set[Set[Prod[Prod[C, Nat], Nat]]]](
											"disk_configurations(disk_catalog_records(X₀, Γ), n, «new terminal», «new bit», «new socket», ι)"),
										p.TermAs[Set[Set[Prod[Prod[C, Nat], Nat]]]](
											"{Q:set(prod(prod(C, num), num)) | Q ⊆ disk_catalog_records(X₀, Γ)}"))))
						})),
					Case(
						"a descriptor has positive volume and at most 2^(factor·2w) alternatives",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							inX := p.Assume()
							window := p.Have(
								"the window of x is nonempty and finite",
								"U(x) ≠ ∅ ∧ finite(U(x))",
								By(windows.At(x), inX))
							v, vertex := p.ObtainAs[Nat](
								"take a vertex v of it",
								"∃v:num. v ∈ U(x)",
								BySets(window))
							term := p.Have(
								"the mass of v is a term of the volume of the window",
								"«q»(α, K) ^ θ(ρ(x, v)) ≤ Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))",
								By(
									window,
									vertex,
									nat_sum.TermLeSum.At(
										p.TermAs[Fun[Nat, Nat]]("λu:num. «q»(α, K) ^ θ(ρ(x, u))"),
										U.Apply(x),
										v)))
							heavy := p.Have(
								"and it is positive, so the volume of the window is",
								"0 < Σ_{u∈U(x)} «q»(α, K) ^ θ(ρ(x, u))",
								ByArith(term, shrink))
							bounded := p.Have(
								"its at most 2^(2·2w) alternatives are at most 2^(factor·2w), the factor being at least 2",
								"Γ(x).count ≤ 2 ^ («factor»(K) * (2 * w))",
								ByArith(
									alternatives.At(x),
									inX,
									nat_order.PowTwoMonotone.At(
										p.TermAs[Nat]("2 * (2 * w)"),
										p.TermAs[Nat]("«factor»(K) * (2 * w)"))))
							p.Show(
								"both hold",
								By(heavy, bounded))
						}))))
		}),
})}
