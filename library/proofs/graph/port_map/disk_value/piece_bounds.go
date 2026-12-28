package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskBoundedPieceWiden — a piece with tables bounded by 2^h is a piece at every larger bound
// 2^H. The same disk carries the tables cut to 0 at any label of 2^h or more: they are bounded
// by 2^h ≤ 2^H, and contracted over the alphabet below 2^H they give the boundary values the
// tables give below 2^h (PortContractTruncate).
var DiskBoundedPieceWiden = diskBoundedPieceWidenThm{family.Add(registry.ProofEntry{
	Name: "DiskBoundedPieceWiden",
	Key:  "prop_62da66ddbaa99756",
	Build: family.Theorem(Statement{
		Binders: "∀s w h H:num. ∀F:((num → num) → int).",
		Hypotheses: []string{
			"disk_bounded_piece(s, w, h, F)",
			"h ≤ H",
		},
		Conclusion: "disk_bounded_piece(s, w, H, F)",
	},
		func(a *Argument, s, w, h, H *Expr[Nat], F *Arrow[Fun[Nat, Nat], Int], piece, wider Fact) {
			V, σ, walk, f, disk := a.Unpack4As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun2[Nat, Fun[Nat, Nat], Int]](
				a.Unfolded(piece, DiskBoundedPieceDef),
				"V",
				"σ",
				"b",
				"f")
			parts := a.Conjuncts(
				disk,
				"σ is a port map on V",
				"V has at most 3s vertices",
				"b is injective on its s positions",
				"b runs through open darts",
				"(σ, b) is a disk",
				"the tables f are bounded by 2^h",
				"F reads the disk's boundary value")
			cut := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]](
				"λv:num. λy:(num → num). COND(∀i:num. i < 4 ⇒ y(i) < 2 ^ h, f(v, y), 0)")
			values := a.Have(
				"over the alphabet below 2^H the cut tables give the boundary values f gives below 2^h",
				"∀x:(num → num). "+
					"    disk_boundary_value(V, "+
					"        σ, "+
					"        s, "+
					"        b, "+
					"        H, "+
					"        λv:num. λy:(num → num). COND(∀i:num. i < 4 ⇒ y(i) < 2 ^ h, f(v, y), 0), "+
					"        x) = "+
					"    disk_boundary_value(V, σ, s, b, h, f, x)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.Show(
						"both are contractions at the same open labels",
						Simp(Fwd(DiskBoundaryValueDef)),
						By(
							wider,
							parts[0],
							port_map.PortMapOnDef,
							PortContractTruncate.At(
								V,
								σ,
								h,
								H,
								f,
								b.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). sum({i:num | i < s ∧ b(i) = d}, x)"))))
				}))
			bounded := a.Have(
				"the cut tables are bounded by 2^h ≤ 2^H",
				"∀v:num. ∀x:(num → num). v ∈ V ⇒ |COND(∀i:num. i < 4 ⇒ x(i) < 2 ^ h, f(v, x), 0)| ≤ 2 ^ H",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					x := b.FixAs[Fun[Nat, Nat]]("x")
					vertex := b.Assume()
					b.Show(
						"a cut table reads f or 0",
						ByArith(wider, vertex, parts[5].At(v, x), nat_order.PowTwoMonotone.At(h, H)))
				}))
			a.Show(
				"the same disk with the cut tables is the piece at 2^H",
				Unfold(DiskBoundedPieceDef),
				Witness(V),
				Witness(σ),
				Witness(walk),
				Witness(cut),
				By(parts[6], values, bounded, parts[1], parts[2], parts[0], parts[3], parts[4]))
		}),
})}

// DiskBoundedPieceLocal — a piece reads only the first s letters of a word: two words that
// agree below s are below 2^w together, and the disk reads them at the same open labels
// (DiskBoundaryValueCongruence).
var DiskBoundedPieceLocal = diskBoundedPieceLocalThm{family.Add(registry.ProofEntry{
	Name: "DiskBoundedPieceLocal",
	Key:  "prop_c76bb68c2d4b63a8",
	Build: family.Theorem(Statement{
		Binders: "∀s w h:num. ∀F:((num → num) → int). ∀x y:(num → num).",
		Hypotheses: []string{
			"disk_bounded_piece(s, w, h, F)",
			"∀i:num. i < s ⇒ x(i) = y(i)",
		},
		Conclusion: "F(x) = F(y)",
	},
		func(
			a *Argument,
			s, w, h *Expr[Nat],
			F *Arrow[Fun[Nat, Nat], Int],
			x, y *Arrow[Nat, Nat],
			piece, agree Fact,
		) {
			V, σ, walk, f, disk := a.Unpack4As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun2[Nat, Fun[Nat, Nat], Int]](
				a.Unfolded(piece, DiskBoundedPieceDef),
				"V",
				"σ",
				"b",
				"f")
			reads := a.Have(
				"F reads the disk's boundary value",
				"∀z:(num → num). "+
					"    F(z) = COND(∀i:num. i < s ⇒ z(i) < 2 ^ w, disk_boundary_value(V, σ, s, b, h, f, z), 0)",
				By(disk))
			guards := a.Have(
				"x and y lie below 2^w at their first s letters together",
				"(∀i:num. i < s ⇒ x(i) < 2 ^ w) ⇔ (∀i:num. i < s ⇒ y(i) < 2 ^ w)",
				By(agree))
			values := a.Have(
				"the disk reads x and y at the same open labels",
				"disk_boundary_value(V, σ, s, b, h, f, x) = disk_boundary_value(V, σ, s, b, h, f, y)",
				By(agree, DiskBoundaryValueCongruence.At(V, σ, s, h, walk, f, f, x, y)))
			a.Show(
				"so F takes one value at both",
				By(guards, values, reads))
		}),
})}

// DiskBoundedPieceBound — a piece with tables bounded by 2^h is at most 2^(15·s·h) in size: off
// the alphabet it is 0, and on it a contraction of at most 3s tables bounded by 2^h, at most
// 2^(5h·3s) by PortContractBound.
var DiskBoundedPieceBound = diskBoundedPieceBoundThm{family.Add(registry.ProofEntry{
	Name: "DiskBoundedPieceBound",
	Key:  "prop_f62f98d8714ddf37",
	Build: family.Theorem(Statement{
		Binders:    "∀s w h:num. ∀F:((num → num) → int). ∀x:(num → num).",
		Hypotheses: []string{"disk_bounded_piece(s, w, h, F)"},
		Conclusion: "|F(x)| ≤ 2 ^ (15 * s * h)",
	},
		func(
			a *Argument,
			s, w, h *Expr[Nat],
			F *Arrow[Fun[Nat, Nat], Int],
			x *Arrow[Nat, Nat],
			piece Fact,
		) {
			V, σ, _, f, disk := a.Unpack4As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun2[Nat, Fun[Nat, Nat], Int]](
				a.Unfolded(piece, DiskBoundedPieceDef),
				"V",
				"σ",
				"b",
				"f")
			parts := a.Conjuncts(
				disk,
				"σ is a port map on V",
				"V has at most 3s vertices",
				"b is injective on its s positions",
				"b runs through open darts",
				"(σ, b) is a disk",
				"the tables f are bounded by 2^h",
				"F reads the disk's boundary value")
			value := a.Have(
				"the boundary value is a contraction of card(V) tables bounded by 2^h",
				"|disk_boundary_value(V, σ, s, b, h, f, x)| ≤ 2 ^ (5 * h * card(V))",
				Simp(Fwd(DiskBoundaryValueDef)),
				By(
					parts[0],
					parts[5],
					port_map.PortMapOnDef,
					PortContractBound.At(
						V,
						σ,
						h,
						f,
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). sum({i:num | i < s ∧ b(i) = d}, x)"))))
			a.Show(
				"card(V) ≤ 3s, and off the alphabet F is 0",
				ByArith(
					parts[1],
					value,
					parts[6].At(x),
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("5 * h * card(V)"), a.TermAs[Nat]("15 * s * h"))))
		}),
})}
