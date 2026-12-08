// integer_homomorphisms.go — homomorphisms of a group into the integers:
// two with the same values agree once the second is nonnegative wherever
// the first is large.

package int_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerHomomorphismsAgree — two homomorphisms d and e of a group into the
// integers that take the same values agree, once e is nonnegative wherever d
// is at least some N. Translating by a point where e is least on {d ≥ N}
// keeps d at least N and adds e, so e is nonnegative wherever d is; then e
// is constant on the fibres of d, so e is a fixed multiple of d, and since
// the two take the same values the multiple is one.
var IntegerHomomorphismsAgree = integerHomomorphismsAgreeThm{family.Add(registry.ProofEntry{
	Name: "IntegerHomomorphismsAgree",
	Key:  "prop_1a9171e96b493b69",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀d e:(A → int). ∀N:num. ∀x:A.",
		Hypotheses: []string{
			"group_homomorphism(G, additive_group(int_ring), d)",
			"group_homomorphism(G, additive_group(int_ring), e)",
			"image(e, G.carrier) = image(d, G.carrier)",
			"∀y:A. y ∈ G.carrier ∧ int_of_num(N) ≤ d(y) ⇒ int_of_num(0) ≤ e(y)",
			"x ∈ G.carrier",
		},
		Conclusion: "e(x) = d(x)",
	}, func(
		a *Argument,
		G *Expr[group.GroupOps[A]],
		d, e *Expr[Fun[A, Int]],
		N *Expr[Nat],
		dHom, eHom, sameValues, highNonnegative Fact,
	) {
		Z := a.TermAs[group.GroupOps[Int]]("additive_group(int_ring)")
		grp := a.Have(
			"the domain is a group",
			"group_on(G)",
			By(dHom, group_homomorphism.Source.At(G, Z, d)))
		one := a.Have(
			"both degrees vanish on the identity",
			"G.one ∈ G.carrier ∧ d(G.one)=0 ∧ e(G.one)=0",
			By(
				grp,
				dHom,
				eHom,
				group.OneIn.At(G),
				group_homomorphism.MapOne.At(G, Z, d),
				group_homomorphism.MapOne.At(G, Z, e),
				module_record.AdditiveGroupDef))
		add := a.Have(
			"multiplication adds both degrees",
			Statement{
				Binders: "∀x y:A.",
				Hypotheses: []string{
					"x ∈ G.carrier",
					"y ∈ G.carrier",
				},
				Conclusion: "G.mul(x, y) ∈ G.carrier ∧ d(G.mul(x, y)) = d(x) + d(y) ∧ e(G.mul(x, y)) = e(x) + e(y)",
			},
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				H := b.Assume()
				b.Show(
					"apply both homomorphisms",
					By(
						H,
						grp,
						dHom,
						eHom,
						group.MulIn.At(G, x, y),
						group_homomorphism.MapMul.At(G, Z, d, x, y),
						group_homomorphism.MapMul.At(G, Z, e, x, y),
						module_record.AdditiveGroupDef))
			}))
		neg := a.Have(
			"inversion negates both degrees",
			"∀x:A. x ∈ G.carrier ⇒ G.inv(x) ∈ G.carrier ∧ d(G.inv(x))= -d(x) ∧ e(G.inv(x))= -e(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				H := b.Assume()
				b.Show(
					"apply both inverse laws",
					By(
						H,
						grp,
						dHom,
						eHom,
						group.InvIn.At(G, x),
						group_homomorphism.MapInv.At(G, Z, d, x),
						group_homomorphism.MapInv.At(G, Z, e, x),
						module_record.AdditiveGroupDef))
			}))
		natural := a.Have(
			"powers of a point multiply both degrees",
			Statement{
				Binders:    "∀s:A. ∀n:num.",
				Hypotheses: []string{"s ∈ G.carrier"},
				Conclusion: "∃v:A. v ∈ G.carrier ∧ d(v) = d(s) * int_of_num(n) ∧ e(v) = e(s) * int_of_num(n)",
			},
			Derive(func(b *Argument) {
				s, n := b.FixAs[A]("s"), b.FixAs[Nat]("n")
				hs := b.Assume()
				b.Induct(n)
				b.Base(
					"the identity realizes the zero multiples",
					Witness(b.TermAs[A]("G.one")),
					By(one, int_real_lift.MulRightZero))
				b.Step(
					"multiply a representative by s",
					func(j *Argument, ih Fact) {
						v, hv := j.UnpackAs[A](ih, "v")
						j.Show(
							"the two degrees increase by those of s",
							Witness(j.TermAs[A]("G.mul(v,s)")),
							Simp(Fwd(int_embed.OfNumSuc), Fwd(int_real_lift.LeftDistrib), Fwd(int_real_lift.MulRightIdentity)),
							By(Normalized, hv, hs, add.At(v, s)))
					})
			}))
		scale := a.Have(
			"integral powers of a point multiply both degrees",
			"∀s:A. ∀z:int. s ∈ G.carrier ⇒ ∃v:A. v ∈ G.carrier ∧ d(v) = d(s) * z ∧ e(v) = e(s) * z",
			Derive(func(b *Argument) {
				s, z := b.FixAs[A]("s"), b.FixAs[Int]("z")
				hs := b.Assume()
				n, sign := b.ObtainAs[Nat](
					"write the integer with a sign",
					"∃n:num. z=int_of_num(n) ∨ z= -int_of_num(n)",
					By(int_embed.Image.At(z)),
					Named("n"))
				v, hv := b.ObtainAs[A](
					"take the power of s at its magnitude",
					"∃v:A. v ∈ G.carrier ∧ d(v) = d(s) * int_of_num(n) ∧ e(v) = e(s) * int_of_num(n)",
					By(hs, natural.At(s, n)),
					Named("v"))
				b.Do(sign.SplitDisj(LeftHolds(
					"use the power",
					Given(func(j *Argument, h Fact) {
						j.Show(
							"it multiplies both degrees by z",
							Witness(v),
							By(Normalized, h, hv))
					})), RightHolds(
					"use its inverse",
					Given(func(j *Argument, h Fact) {
						j.Show(
							"the inverse multiplies both degrees by z",
							Witness(j.TermAs[A]("G.inv(v)")),
							By(Normalized, h, hv, neg.At(v), int_real_lift.MulRightNeg))
					}))))
			}))
		positivePoint := a.Assuming(
			a.TermAs[Bool]("∃s:A. s ∈ G.carrier ∧ int_of_num(0) < d(s)"),
			"with no point of positive first degree both degrees vanish",
			Given(func(b *Argument, none Fact) {
				zero := b.Have(
					"the first degree vanishes on G",
					"∀y:A. y ∈ G.carrier ⇒ d(y) = 0",
					Derive(func(c *Argument) {
						y := c.FixAs[A]("y")
						hy := c.Assume()
						inverse := c.Have(
							"the inverse of y is a point of opposite first degree",
							"G.inv(y) ∈ G.carrier ∧ d(G.inv(y)) = -d(y)",
							By(hy, neg.At(y)))
						notPositive := c.Have(
							"neither y nor its inverse has positive first degree",
							"¬(int_of_num(0) < d(y)) ∧ ¬(int_of_num(0) < d(G.inv(y)))",
							By(none, hy, inverse))
						c.Show(
							"so the first degree of y is zero",
							ByArith(inverse, notPositive))
					}))
				x := b.FixAs[A]("x")
				hx := b.Assume()
				w, hw := b.ObtainAs[A](
					"the second degree of x is a first degree",
					"∃w:A. w ∈ G.carrier ∧ d(w) = e(x)",
					BySets(hx, sameValues),
					Named("w"))
				b.Show(
					"both degrees of x are zero",
					By(hx, hw, zero.At(x), zero.At(w)))
			}))
		Q, qDef := a.LetAs[Fun[Int, Bool]](
			"Q", "λz:int. int_of_num(0) < z ∧ (∃y:A. y ∈ G.carrier ∧ d(y) = z)")
		somePositive := a.Have(
			"some positive integer is a first degree",
			"∃z:int. int_of_num(0) ≤ z ∧ Q(z)",
			Derive(func(b *Argument) {
				_, hs := b.UnpackAs[A](positivePoint, "s")
				b.Do(Witness(b.TermAs[Int]("d(s)")))
				b.Show(
					"the first degree of that point is such an integer",
					qDef.Rw(),
					By(hs, int_real_lift.LessEqOfLessThan.At(b.TermAs[Int]("int_of_num(0)"), b.TermAs[Int]("d(s)"))))
			}))
		n, least := a.ObtainAs[Int](
			"take the least positive first degree",
			"∃n:int. int_of_num(0) ≤ n ∧ Q(n) ∧ (∀z:int. int_of_num(0) ≤ z ∧ Q(z) ⇒ n ≤ z)",
			By(somePositive, int_embed.WellOrderedBelow.At(Q)),
			Named("n"))
		lst := a.Conjuncts(
			least,
			"n is nonnegative",
			"n is a positive first degree",
			"no positive first degree is below n")
		s, unit := a.ObtainAs[A](
			"choose a point of that first degree",
			"∃s:A. s ∈ G.carrier ∧ d(s) = n ∧ int_of_num(0) < n",
			By(lst[1], qDef),
			Named("s"))
		P, pDef := a.LetAs[Fun[Int, Bool]](
			"P", "λz:int. ∃x:A. x ∈ G.carrier ∧ int_of_num(N) ≤ d(x) ∧ e(x)=z")
		nonempty := a.Have(
			"e takes a nonnegative value where d is at least N",
			"∃z:int. int_of_num(0) ≤ z ∧ P(z)",
			Derive(func(b *Argument) {
				v, hv := b.ObtainAs[A](
					"a power of s has first degree at least N",
					"∃v:A. v ∈ G.carrier ∧ d(v) = d(s) * int_of_num(N) ∧ e(v) = e(s) * int_of_num(N)",
					By(unit, scale.At(s, b.TermAs[Int]("int_of_num(N)"))),
					Named("v"))
				atLeastOne := b.Have(
					"the first degree of s is at least one",
					"int_of_num(1) ≤ d(s)",
					ByArith(unit))
				high := b.Have(
					"so the multiple of N is at least N",
					"int_of_num(N) ≤ d(v)",
					ByArith(hv, atLeastOne, int_embed.EmbedNonneg.At(N)))
				b.Do(Witness(b.TermAs[Int]("e(v)")))
				b.Show(
					"the value at that power is nonnegative",
					pDef.Rw(),
					By(hv, high, highNonnegative.At(v)))
			}))
		m, minimum := a.ObtainAs[Int](
			"take the least value m of e where d is at least N",
			"∃m:int. int_of_num(0) ≤ m ∧ P(m) ∧ (∀z:int. int_of_num(0) ≤ z ∧ P(z) ⇒ m ≤ z)",
			By(nonempty, int_embed.WellOrderedBelow.At(P)),
			Named("m"))
		anchor, attain := a.ObtainAs[A](
			"choose a point attaining that minimum",
			"∃anchor:A. anchor ∈ G.carrier ∧ int_of_num(N) ≤ d(anchor) ∧ e(anchor)=m",
			By(Normalized, minimum, pDef),
			Named("anchor"))
		positive := a.Have(
			"the second degree is nonnegative wherever the first is",
			"∀x:A. x ∈ G.carrier ∧ int_of_num(0) ≤ d(x) ⇒ int_of_num(0) ≤ e(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				hx := b.Assume()
				yx := b.TermAs[A]("G.mul(anchor,x)")
				high := b.Have(
					"the translated point still has high degree",
					"G.mul(anchor,x) ∈ G.carrier ∧ int_of_num(N) ≤ d(G.mul(anchor,x))",
					By(
						Normalized,
						hx,
						attain,
						add.At(anchor, x),
						int_real_lift.LessEqSelfAddRight.At(b.TermAs[Int]("d(anchor)"), b.TermAs[Int]("d(x)")),
						int_real_lift.LessEqTrans.At(
							b.TermAs[Int]("int_of_num(N)"), b.TermAs[Int]("d(anchor)"), b.TermAs[Int]("d(anchor)+d(x)"))))
				hit := b.Have(
					"so its value of e is one of those values",
					"P(e(G.mul(anchor,x)))",
					pDef.Rw(),
					Witness(yx),
					By(high))
				b.Show(
					"minimality means the translation adds a nonnegative integer",
					By(
						high,
						highNonnegative.At(yx),
						hit,
						minimum,
						attain,
						hx,
						add.At(anchor, x),
						int_real_lift.LessEqSelfAddRight.At(m, b.TermAs[Int]("e(x)"))))
			}))
		order := a.Have(
			"on a first-degree fibre the quotient has nonnegative second degree",
			"∀u v:A. u ∈ G.carrier ∧ v ∈ G.carrier ∧ d(u)=d(v) ⇒ e(v) ≤ e(u)",
			Derive(func(b *Argument) {
				u, v := b.FixAs[A]("u"), b.FixAs[A]("v")
				hx := b.Assume()
				iv := b.TermAs[A]("G.inv(v)")
				q := b.TermAs[A]("G.mul(u,G.inv(v))")
				delta := b.Have(
					"the quotient has first degree zero",
					"G.mul(u,G.inv(v)) ∈ G.carrier ∧ d(G.mul(u,G.inv(v)))=0",
					By(Normalized, hx, neg.At(v), add.At(u, iv), int_real_lift.AddLeftInverse, int_real_lift.AddSym))
				b.Show(
					"its nonnegative second degree compares the values",
					By(
						delta,
						positive.At(q),
						hx,
						neg.At(v),
						add.At(u, iv),
						int_real_lift.LessEqRefl,
						int_real_lift.SubNonneg.At(b.TermAs[Int]("e(u)"), b.TermAs[Int]("e(v)")),
						int_real_lift.SubAddNeg))
			}))
		fibre := a.Have(
			"equal first degrees have equal second degrees",
			"∀x y:A. x ∈ G.carrier ∧ y ∈ G.carrier ∧ d(x)=d(y) ⇒ e(x)=e(y)",
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				hxy := b.Assume()
				b.Show(
					"compare the quotients in both orders",
					By(
						hxy,
						order.At(x, y),
						order.At(y, x),
						int_real_lift.LessEqAntisym.At(b.TermAs[Int]("e(x)"), b.TermAs[Int]("e(y)"))))
			}))
		cross := a.Have(
			"the two degrees are proportional",
			"∀u w:A. u ∈ G.carrier ∧ w ∈ G.carrier ⇒ e(u) * d(w) = e(w) * d(u)",
			Derive(func(b *Argument) {
				u, w := b.FixAs[A]("u"), b.FixAs[A]("w")
				huw := b.Assume()
				p, hp := b.ObtainAs[A](
					"raise u to the first degree of w",
					"∃p:A. p ∈ G.carrier ∧ d(p) = d(u) * d(w) ∧ e(p) = e(u) * d(w)",
					By(huw, scale.At(u, b.TermAs[Int]("d(w)"))),
					Named("p"))
				q, hq := b.ObtainAs[A](
					"raise w to the first degree of u",
					"∃q:A. q ∈ G.carrier ∧ d(q) = d(w) * d(u) ∧ e(q) = e(w) * d(u)",
					By(huw, scale.At(w, b.TermAs[Int]("d(u)"))),
					Named("q"))
				b.Show(
					"the two powers have one first degree, so one second degree",
					By(
						Normalized,
						hp,
						hq,
						fibre.At(p, q),
						int_real_lift.MulSym.At(b.TermAs[Int]("d(u)"), b.TermAs[Int]("d(w)"))))
			}))
		w, hw := a.ObtainAs[A](
			"n is also a second degree",
			"∃w:A. w ∈ G.carrier ∧ e(w) = n",
			BySets(unit, sameValues),
			Named("w"))
		_, hu := a.ObtainAs[A](
			"the second degree of s is a first degree",
			"∃u:A. u ∈ G.carrier ∧ d(u) = e(s)",
			BySets(unit, sameValues),
			Named("u"))
		ws := a.Have(
			"compare w and s",
			"e(w) * d(s) = e(s) * d(w)",
			By(hw, unit, cross.At(w, s)))
		sNonneg := a.Have(
			"the second degree of s is nonnegative",
			"int_of_num(0) ≤ e(s)",
			By(
				Normalized,
				unit,
				positive.At(s),
				int_real_lift.LessEqOfLessThan.At(a.TermAs[Int]("int_of_num(0)"), n)))
		product := a.Have(
			"their product is n squared, which is positive",
			"int_of_num(0) < e(s) * d(w)",
			ByArith(hw, unit, ws))
		zero := a.TermAs[Int]("int_of_num(0)")
		sPositive := a.Have(
			"the second degree of s is positive",
			"int_of_num(0) < e(s)",
			By(
				product,
				sNonneg,
				int_real_lift.LessEqSplit.At(zero, a.TermAs[Int]("e(s)")),
				int_real_lift.MulLeftZero.At(a.TermAs[Int]("d(w)")),
				int_real_lift.LessThanIrrefl.At(zero)))
		wPositive := a.Have(
			"so is the first degree of w",
			"int_of_num(0) < d(w)",
			ByArith(product, sPositive))
		sAbove := a.Have(
			"the second degree of s is at least n",
			"n ≤ e(s)",
			By(hu, sNonneg, sPositive, qDef, lst[2].At(a.TermAs[Int]("e(s)"))))
		wAbove := a.Have(
			"the first degree of w is at least n",
			"n ≤ d(w)",
			By(
				hw,
				wPositive,
				qDef,
				int_real_lift.LessEqOfLessThan.At(a.TermAs[Int]("int_of_num(0)"), a.TermAs[Int]("d(w)")),
				lst[2].At(a.TermAs[Int]("d(w)"))))
		sValue := a.Have(
			"so the second degree of s is n",
			"e(s) = n",
			ByArith(hw, unit, ws, sAbove, wAbove))
		x := a.FixAs[A]("x")
		hx := a.Assume()
		xs := a.Have(
			"compare x and s",
			"e(x) * d(s) = e(s) * d(x)",
			By(hx, unit, cross.At(x, s)))
		a.Show(
			"cancel the common nonzero factor n",
			ByArith(unit, xs, sValue))
	}),
})}
