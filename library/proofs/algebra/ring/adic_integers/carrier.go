// carrier.go — the carrier of the ℓ-adic integers: the compatible residue
// sequences, read coordinate by coordinate, how a coordinate reduces to
// the ones below it, and the residues of an integer as one of them.

package adic_integers

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicIntegerMembership — A sequence represents an adic integer exactly when its entries are compatible least nonnegative residues.
var AdicIntegerMembership = adicIntegerMembershipThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerMembership",
	Key:  "prop_34030b513a770738",
	Build: family.Theorem("∀l:num. ∀a:(num → int). "+
		"    a ∈ adic_integer_ring(l).carrier ⇔ "+
		"    ∀k:num. 0 ≤ a(k) ∧ a(k) < «power»(l, k) ∧ rem(a(k + 1), «power»(l, k)) = a(k)",
		func(a *Argument) {
			a.Do(
				Simp(Fwd(AdicIntegerRingDef)),
				BySets(),
			)
		}),
})}

// AdicIntegerCoordinates — The ring operations are integer operations followed by reduction at each level.
var AdicIntegerCoordinates = adicIntegerCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerCoordinates",
	Key:  "prop_b5e49945ae66a11a",
	Build: family.Theorem("∀l k:num. ∀a b:(num → int). "+
		"    adic_integer_ring(l).zero(k) = 0 ∧ "+
		"    adic_integer_ring(l).one(k) = rem(1, «power»(l, k)) ∧ "+
		"    adic_integer_ring(l).add(a, b, k) = rem(a(k) + b(k), «power»(l, k)) ∧ "+
		"    adic_integer_ring(l).neg(a, k) = rem(-a(k), «power»(l, k)) ∧ "+
		"    adic_integer_ring(l).mul(a, b, k) = rem(a(k) * b(k), «power»(l, k)) ∧ "+
		"    adic_integer_ring(l).sub(a, b, k) = rem(a(k) - b(k), «power»(l, k))",
		func(a *Argument) {
			a.Do(
				Simp(Fwd(AdicIntegerRingDef)),
				Basic(),
			)
		}),
})}

// nonzeroAtSomeCoordinate — a sequence other than the ring's zero is nonzero at some coordinate.
var nonzeroAtSomeCoordinate = nonzeroAtSomeCoordinateThm{family.Add(registry.ProofEntry{
	Name: "nonzeroAtSomeCoordinate",
	Key:  "prop_e3644bbf79e3b75c",
	Build: family.Theorem(Statement{
		Binders:    "∀l:num. ∀a:(num → int).",
		Hypotheses: []string{"a ≠ adic_integer_ring(l).zero"},
		Conclusion: "∃k:num. a(k) ≠ 0",
	}, Chain(Simp(Fwd(AdicIntegerRingDef)), Funext(), Basic())),
})}

// AdicIntegerCompatibility — reducing any higher coordinate to a lower level gives the coordinate at that level.
var AdicIntegerCompatibility = adicIntegerCompatibilityThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerCompatibility", Key: "prop_159dbf3845abf1d1",
	Build: family.Theorem(Statement{
		Binders:    "∀l r s:num. ∀a:(num → int).",
		Hypotheses: []string{"a ∈ adic_integer_ring(l).carrier"},
		Conclusion: "rem(a(r+s), «power»(l,r)) = a(r)",
	}, func(
		b *Argument,
		l, r, s *Expr[Nat],
		a *Arrow[Nat, Int],
		member Fact,
	) {
		b.Induct(s)
		b.Base(
			"the residue at its own level is already canonical",
			By(
				member,
				At(AdicIntegerMembership, l, a),
				int_div_rem.RemOfSmall.At(b.TermAs[Int]("a(r)"), b.TermAs[Int]("«power»(l,r)")),
				nat_arith.AddZero.At(r)))
		b.Step(
			"compatibility at the next level composes with reduction to level r",
			func(d *Argument, ih Fact) {
				next := d.Have(
					"the successor level is one above r+s",
					"r+suc(s) = (r+s)+1",
					ByArith())
				oneStep := d.Have(
					"the defining compatibility reduces this coordinate to level r+s",
					"rem(a(r+s+1), «power»(l,r+s)) = a(r+s)",
					By(member, At(AdicIntegerMembership, l, a)))
				d.Show(
					"a second reduction reaches level r",
					next.Rw(),
					By(
						ih,
						oneStep,
						int_pow.PowAdd.At(d.TermAs[Int]("int_of_num(l)"), r, s),
						int_div_rem.RemRemByMultiple.At(
							d.TermAs[Int]("a(r+s+1)"), d.TermAs[Int]("«power»(l,r)"), d.TermAs[Int]("«power»(l,s)"))))
			})
	}),
})}

// adicLevelZeroVanishes — every adic integer is zero at level zero, where the modulus is one.
var adicLevelZeroVanishes = adicLevelZeroVanishesThm{family.Add(registry.ProofEntry{
	Name: "adicLevelZeroVanishes",
	Key:  "prop_dce775b4bbcbab99",
	Build: family.Theorem(Statement{
		Binders:    "∀l:num. ∀a:(num → int).",
		Hypotheses: []string{"a ∈ adic_integer_ring(l).carrier"},
		Conclusion: "a(0)=0",
	}, func(d *Argument, l *Expr[Nat], a *Arrow[Nat, Int], member Fact) {
		d.Show(
			"the reduction at the bottom level has modulus one",
			By(
				member,
				At(AdicIntegerCompatibility, l, d.TermAs[Nat]("0"), d.TermAs[Nat]("1"), a),
				int_pow.PowClauses.At(d.TermAs[Int]("int_of_num(l)")),
				int_div_rem.RemByOne.At(d.TermAs[Int]("a(0+1)"))))
	}),
})}

// nondivisibleRepresentative — an adic integer nonzero at level r takes, at every higher level, the value of a natural number the r-th power of the base does not divide.
var nondivisibleRepresentative = nondivisibleRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "nondivisibleRepresentative",
	Key:  "prop_511d32f68a29c283",
	Build: family.Theorem(Statement{
		Binders:    "∀l r s:num. ∀a:(num → int).",
		Hypotheses: []string{"a ∈ adic_integer_ring(l).carrier", "a(r) ≠ 0"},
		Conclusion: "∃u:num. a(r+s) = int_of_num(u) ∧ ¬(nat_pow(l,r) ∣ u)",
	}, func(b *Argument, l, r, s *Expr[Nat], a *Arrow[Nat, Int], member, nonzero Fact) {
		u := b.TermAs[Nat]("num_of_int(a(r+s))")
		b.Take(u)
		natural := b.Have(
			"the higher coordinate is a nonnegative integer",
			"a(r+s) = int_of_num(num_of_int(a(r+s)))",
			By(member, At(AdicIntegerMembership, l, a), int_embed.NumOfInt.At(b.TermAs[Int]("a(r+s)"))))
		b.Show(
			"its residue at level r is nonzero, so the lower modulus does not divide it",
			By(
				natural,
				member,
				nonzero,
				At(AdicIntegerCompatibility, l, r, s, a),
				int_pow.OfNumPow.At(l, r),
				int_div_rem.OfNumDividesIffRemZero.At(u, b.TermAs[Nat]("nat_pow(l,r)"))))
	}),
})}

// adicResidueBounds — the residue of an integer modulo a power of a positive base lies between zero and that power.
var adicResidueBounds = adicResidueBoundsThm{family.Add(registry.ProofEntry{
	Name: "adicResidueBounds",
	Key:  "prop_65cf3e682b8bcfb9",
	Build: family.Theorem(Statement{
		Binders:    "∀l k:num. ∀z:int.",
		Hypotheses: []string{"0 < l"},
		Conclusion: "0 ≤ rem(z, «power»(l, k)) ∧ rem(z, «power»(l, k)) < «power»(l, k)",
	}, func(a *Argument, l, k *Expr[Nat], z *Expr[Int], positive Fact) {
		modulus := a.TermAs[Int]("«power»(l, k)")
		powerPositive := a.Have(
			"every power of the positive base has positive integer image",
			"0 < «power»(l, k)",
			By(
				Normalized,
				positive,
				nat_order.PowPositive.At(l, k),
				int_pow.OfNumPow.At(l, k),
				int_embed.OfNumLt.At(a.TermAs[Nat]("0"), a.TermAs[Nat]("nat_pow(l,k)")),
				nat_order.PosIffNonzero.At(l)))
		a.Show(
			"the division bounds apply at this modulus",
			ByArith(
				powerPositive,
				int_div_rem.RemNonneg.At(z, modulus),
				int_div_rem.RemBelowDivisor.At(z, modulus)))
	}),
})}

// AdicIntegerResiduesInCarrier — the residues of one integer at all levels form an adic integer.
var AdicIntegerResiduesInCarrier = adicIntegerResiduesInCarrierThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerResiduesInCarrier",
	Key:  "prop_aee48991295ca2d1",
	Build: family.Theorem(Statement{
		Binders:    "∀l:num. ∀z:int.",
		Hypotheses: []string{"0 < l"},
		Conclusion: "(λk:num. rem(z, «power»(l, k))) ∈ adic_integer_ring(l).carrier",
	}, func(a *Argument, l *Expr[Nat], z *Expr[Int], positive Fact) {
		base := a.TermAs[Int]("int_of_num(l)")
		tower := a.Have(
			"the next level's modulus is a multiple of this level's, so its residue reduces to this one",
			"∀k:num. rem(rem(z, «power»(l, k + 1)), «power»(l, k)) = rem(z, «power»(l, k))",
			Derive(func(d *Argument) {
				k := d.FixAs[Nat]("k")
				d.Show(
					"the next modulus is this one times the base",
					By(
						int_pow.PowAdd.At(base, k, d.TermAs[Nat]("1")),
						int_div_rem.RemRemByMultiple.At(z, d.TermAs[Int]("«power»(l, k)"), d.TermAs[Int]("«power»(l, 1)"))))
			}))
		a.Show(
			"the residues lie in the required intervals and agree at successive levels",
			Simp(Fwd(AdicIntegerMembership)),
			By(positive, At(adicResidueBounds, l), tower))
	}),
})}

// adicBinaryResidues — a binary integer operation respecting reduction defines an operation on compatible residue sequences.
var adicBinaryResidues = adicBinaryResiduesThm{family.Add(registry.ProofEntry{
	Name: "adicBinaryResidues",
	Key:  "prop_7e26c34f6ba2cc9c",
	Build: family.Theorem(Statement{
		Binders: "∀l:num. ∀F:(int → int → int). ∀a b:(num → int).",
		Hypotheses: []string{
			"0 < l",
			"∀x y n:int. rem(F(x, y), n) = rem(F(rem(x, n), rem(y, n)), n)",
			"a ∈ adic_integer_ring(l).carrier",
			"b ∈ adic_integer_ring(l).carrier",
		},
		Conclusion: "(λk:num. rem(F(a(k), b(k)), «power»(l, k))) ∈ adic_integer_ring(l).carrier",
	}, func(
		arg *Argument,
		l *Expr[Nat],
		F *Arrow2[Int, Int, Int],
		a, b *Arrow[Nat, Int],
		positive, reduces, inA, inB Fact,
	) {
		bounds := GroupPremises(positive, At(adicResidueBounds, l))
		arg.Show(
			"reduction bounds each output and preserves compatibility",
			Simp(Fwd(AdicIntegerMembership)),
			SplitConjAll(
				Case(
					"every coordinate is nonnegative",
					By(bounds)),
				Case(
					"every coordinate lies below its modulus",
					By(bounds)),
				Case(
					"reducing the upper coordinate first reduces both inputs",
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						d.Show(
							"the input sequences agree with their reductions at this level",
							By(
								reduces.At(
									d.TermAs[Int]("a(k + 1)"), d.TermAs[Int]("b(k + 1)"), d.TermAs[Int]("«power»(l, k)")),
								inA,
								inB,
								int_pow.PowAdd.At(d.TermAs[Int]("int_of_num(l)"), k, d.TermAs[Nat]("1")),
								int_div_rem.RemRemByMultiple.At(
									d.TermAs[Int]("F(a(k + 1), b(k + 1))"),
									d.TermAs[Int]("«power»(l, k)"),
									d.TermAs[Int]("«power»(l, 1)")),
								At(AdicIntegerMembership, l, a),
								At(AdicIntegerMembership, l, b)))
					}))))
	}),
})}

// AdicNaturalResidue — the k-th residue of an ℓ-adic integer is the image of
// a natural number, its natural representative, which lies below ℓ^k.
var AdicNaturalResidue = adicNaturalResidueThm{family.Add(registry.ProofEntry{
	Name: "AdicNaturalResidue",
	Key:  "prop_2dba600eb76a01ef",
	Build: family.Theorem(Statement{
		Binders:    "∀l k:num. ∀a:(num → int).",
		Hypotheses: []string{"a ∈ adic_integer_ring(l).carrier"},
		Conclusion: "int_of_num(num_of_int(a(k))) = a(k) ∧ num_of_int(a(k)) < l^k",
	}, func(d *Argument, l, k *Expr[Nat], a *Arrow[Nat, Int], carrier Fact) {
		bounds := d.Have(
			"the residue is nonnegative and below the modulus",
			"0 ≤ a(k) ∧ a(k) < «power»(l, k)",
			By(carrier, At(AdicIntegerMembership, l, a)))
		d.Show(
			"take the natural representative and transport its bound",
			By(
				Normalized,
				bounds,
				At(int_embed.NumOfIntSection, d.TermAs[Int]("a(k)")),
				At(int_embed.OfNumLt, d.TermAs[Nat]("num_of_int(a(k))"), d.TermAs[Nat]("l^k")),
				At(int_pow.OfNumPow, l, k)))
	}),
})}

// AdicNaturalResidueAdd — at each level the natural representative of a sum
// of ℓ-adic integers is the sum of the representatives reduced modulo ℓ^k.
var AdicNaturalResidueAdd = adicNaturalResidueAddThm{family.Add(registry.ProofEntry{
	Name: "AdicNaturalResidueAdd",
	Key:  "prop_c66744b690974e5a",
	Build: family.Theorem(Statement{
		Binders:    "∀l k:num. ∀a b:(num → int).",
		Hypotheses: []string{"a ∈ adic_integer_ring(l).carrier", "b ∈ adic_integer_ring(l).carrier"},
		Conclusion: "num_of_int(adic_integer_ring(l).add(a, b, k)) = " +
			"rem(num_of_int(a(k)) + num_of_int(b(k)), l^k)",
	}, func(d *Argument, l, k *Expr[Nat], a, b *Arrow[Nat, Int], in Fact) {
		x, xd := d.LetAs[Nat]("x", "num_of_int(a(k))")
		y, yd := d.LetAs[Nat]("y", "num_of_int(b(k))")
		reps := d.Have(
			"the representatives recover both original coordinates",
			"int_of_num(x) = a(k) ∧ int_of_num(y) = b(k)",
			By(Normalized, in, xd, yd, At(AdicNaturalResidue, l, k, a), At(AdicNaturalResidue, l, k, b)))
		sum := d.Have(
			"addition reduces the sum of the representatives",
			"int_of_num(rem(x + y, l^k)) = adic_integer_ring(l).add(a, b, k)",
			By(
				reps,
				At(AdicIntegerCoordinates, l, k, a, b),
				At(int_pow.OfNumPow, l, k),
				At(int_embed.OfNumAdd, x, y),
				At(int_div_rem.OfNumRem, d.TermAs[Nat]("x + y"), d.TermAs[Nat]("l^k"))))
		d.Show(
			"take the natural representative of the reduced sum",
			By(xd, yd, sum, At(int_embed.OfNumRetract, d.TermAs[Nat]("rem(x + y, l^k)"))))
	}),
})}

// AdicDiagonalLimit — when each term of a sequence of ℓ-adic integers agrees
// with the next at its own level, the diagonal, the k-th residue of the k-th
// term, is an ℓ-adic integer: each diagonal residue inherits its bound from
// its term and its compatibility from the term above it.
var AdicDiagonalLimit = adicDiagonalLimitThm{family.Add(registry.ProofEntry{
	Name: "AdicDiagonalLimit",
	Key:  "prop_ea218599c5038a6f",
	Build: family.Theorem(Statement{
		Binders: "∀l:num. ∀a:(num → num → int).",
		Hypotheses: []string{
			"∀k:num. a(k) ∈ adic_integer_ring(l).carrier",
			"∀k:num. a(k + 1, k) = a(k, k)",
		},
		Conclusion: "(λk:num. a(k, k)) ∈ adic_integer_ring(l).carrier",
	}, func(arg *Argument, l *Expr[Nat], a *Expr[Fun[Nat, Fun[Nat, Int]]], given Fact) {
		rows := arg.Unfolded(given, AdicIntegerRingDef)
		arg.Show(
			"each diagonal residue inherits its bound and the preceding compatibility equation",
			Simp(Fwd(AdicIntegerRingDef)),
			BySets(rows))
	}),
})}
