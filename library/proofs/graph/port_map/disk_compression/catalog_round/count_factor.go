package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ExpandFactorBounds — at the patch width 2w the factor cost «factor» bounds what the clip reads of
// a round: a contraction of at most 36K tables bounded by 2^h, over the labels below 2^h, is at
// most 2^(«factor»·2w) in size once h ≤ «wide»·2w, and so is a piece on at most 4K positions with
// tables bounded by 2^h; and 2^(2·2w) is at most 2^(«factor»·2w). The contraction is at most
// 2^(5h·card(V)) (PortContractBound) and the piece at most 2^(15·s·h) (DiskBoundedPieceBound), and
// both exponents are at most 180K·«wide»·2w.
var ExpandFactorBounds = expandFactorBoundsThm{family.Add(registry.ProofEntry{
	Name: "ExpandFactorBounds",
	Key:  "prop_3d33136a57fb7d30",
	Reading: "«wide»(K) and «factor»(K) are the schedule's wide factor and count " +
		"factor at K. The window of an alternative has at most 36K vertices, a bound " +
		"that an old part, of at most K, meets too; the piece of an alternative " +
		"reads at most 4K positions; a descriptor has at most 2^(2·2w) alternatives.",
	Build: family.Theorem(Statement{
		Binders: "∀K w:num.",
		Conclusion: "(∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀h:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀z:(prod(num, num) → num). " +
			"    finite(V) ∧ " +
			"    card(V) ≤ 36 * K ∧ " +
			"    h ≤ «wide»(K) * (2 * w) ∧ " +
			"    (∀v:num. ∀y:(num → num). v ∈ V ⇒ |f(v, y)| ≤ 2 ^ h) ⇒ " +
			"    |port_contract(V, σ, 2 ^ h, f, z)| ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
			"(∀s u h:num. ∀F:((num → num) → int). ∀x:(num → num). " +
			"    disk_bounded_piece(s, u, h, F) ∧ s ≤ 4 * K ∧ h ≤ «wide»(K) * (2 * w) ⇒ " +
			"    |F(x)| ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
			"2 ^ (2 * (2 * w)) ≤ 2 ^ («factor»(K) * (2 * w))",
	},
		func(a *Argument, K, w *Expr[Nat]) {
			a.Show(
				"each of the three exponents is at most «factor»(K)·2w",
				SplitConjAll(
					Case(
						"a contraction of at most 36K tables is at most 2^(5h·card(V)) ≤ 2^(«factor»(K)·2w)",
						Derive(func(b *Argument) {
							V := b.FixAs[Set[Nat]]("V")
							σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
							h := b.FixAs[Nat]("h")
							f := b.FixAs[Fun2[Nat, Fun[Nat, Nat], Int]]("f")
							z := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
							given := b.Conjuncts(
								b.Assume(),
								"V is finite",
								"V has at most 36K vertices",
								"h is at most «wide»(K)·2w",
								"the tables are bounded by 2^h")
							finite, fewVertices, fits, bounded := given[0], given[1], given[2], given[3]
							exponent := b.Have(
								"5h·card(V) is at most 5·«wide»(K)·2w·36K",
								"5 * h * card(V) ≤ «factor»(K) * (2 * w)",
								ByArith(
									fewVertices,
									fits,
									nat_order.LessEqMul2.At(
										h,
										b.TermAs[Nat]("«wide»(K) * (2 * w)"),
										b.TermAs[Nat]("card(V)"),
										b.TermAs[Nat]("36 * K"))))
							b.Show(
								"so the contraction, at most 2^(5h·card(V)), is at most 2^(«factor»(K)·2w)",
								ByArith(
									finite,
									bounded,
									exponent,
									disk_value.PortContractBound.At(V, σ, h, f, z),
									nat_order.PowTwoMonotone.At(
										b.TermAs[Nat]("5 * h * card(V)"),
										b.TermAs[Nat]("«factor»(K) * (2 * w)"))))
						})),
					Case(
						"a piece on at most 4K positions is at most 2^(15·s·h) ≤ 2^(«factor»(K)·2w)",
						Derive(func(b *Argument) {
							s := b.FixAs[Nat]("s")
							u := b.FixAs[Nat]("u")
							h := b.FixAs[Nat]("h")
							F := b.FixAs[Fun[Fun[Nat, Nat], Int]]("F")
							x := b.FixAs[Fun[Nat, Nat]]("x")
							given := b.Conjuncts(
								b.Assume(),
								"F is a piece with tables bounded by 2^h",
								"it reads at most 4K positions",
								"h is at most «wide»(K)·2w")
							piece, fewPositions, fits := given[0], given[1], given[2]
							exponent := b.Have(
								"15·s·h is at most 15·4K·«wide»(K)·2w",
								"15 * s * h ≤ «factor»(K) * (2 * w)",
								ByArith(
									fewPositions,
									fits,
									nat_order.LessEqMul2.At(
										s,
										b.TermAs[Nat]("4 * K"),
										h,
										b.TermAs[Nat]("«wide»(K) * (2 * w)"))))
							b.Show(
								"so the piece, at most 2^(15·s·h), is at most 2^(«factor»(K)·2w)",
								ByArith(
									piece,
									exponent,
									disk_value.DiskBoundedPieceBound.At(s, u, h, F, x),
									nat_order.PowTwoMonotone.At(
										b.TermAs[Nat]("15 * s * h"),
										b.TermAs[Nat]("«factor»(K) * (2 * w)"))))
						})),
					Case(
						"2·2w is at most «factor»(K)·2w",
						ByArith(
							nat_order.PowTwoMonotone.At(
								a.TermAs[Nat]("2 * (2 * w)"),
								a.TermAs[Nat]("«factor»(K) * (2 * w)"))))))
		}),
})}
