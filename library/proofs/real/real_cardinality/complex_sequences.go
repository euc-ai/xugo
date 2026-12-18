// complex_sequences.go — the sequences of complex numbers inject into ℂ.

package real_cardinality

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexSequencesInject — the complex sequences inject into ℂ: code the real
// and imaginary parts of each term as subsets of ℕ, pack them into one subset
// of ℕ through a pairing, and read that subset as a real number.
var ComplexSequencesInject = complexSequencesInjectThm{family.Add(registry.ProofEntry{
	Name: "ComplexSequencesInject",
	Key:  "prop_10acdc411f75f3d7",
	Build: family.Theorem(Statement{
		Conclusion: "∃c:((num → complex) → complex). injective_on(𝕌, c)",
		Abbrev: Abbrev{
			{
				Name: "code",
				Text: "λa:(num → complex). " +
					"    {n:num | " +
					"        ∃j l:num. " +
					"            n = p((j, 2 * l)) ∧ l ∈ g(re(a(j))) ∨ (n = p((j, 2 * l + 1)) ∧ l ∈ g(im(a(j))))}",
			},
		},
	},
		func(a *Argument) {
			_, gInj := a.Obtain(
				"the reals inject into the subsets of ℕ",
				"∃g:(real → num → bool). injective_on(𝕌, g)",
				By(RealLePowersetNum, cardinal.CardLeDef))
			_, hInj := a.Obtain(
				"the subsets of ℕ inject into the reals",
				"∃h:((num → bool) → real). injective_on(𝕌, h)",
				By(PowersetNumLeReal, cardinal.CardLeDef))
			_, pInj := a.Obtain(
				"ℕ × ℕ injects into ℕ",
				"∃p:(prod(num, num) → num). injective_on(𝕌, p)",
				By(cardinal.PairNumBijection, cardinal.CardEqDef))
			reads := a.Have(
				"the code set of a holds p(i, 2k) exactly when k ∈ g(re "+
					"a(i)), and p(i, 2k + 1) exactly when k ∈ g(im a(i))",
				"∀a:(num → complex). ∀i k:num. "+
					"    (p((i, 2 * k)) ∈ «code»(a) ⇔ k ∈ g(re(a(i)))) ∧ "+
					"    (p((i, 2 * k + 1)) ∈ «code»(a) ⇔ k ∈ g(im(a(i))))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, complex_field.Complex]]("a")
					i := b.FixAs[Nat]("i")
					b.FixAs[Nat]("k")
					pairing := b.Have(
						"p is injective on pairs",
						"∀x y u v:num. p((x, u)) = p((y, v)) ⇒ x = y ∧ u = v",
						By(pInj, functions.InjectiveOnDef, set_basic.InUniv, pairs.PairEq))
					parity := b.Have(
						"an even index and an odd one never agree, and each determines l",
						"∀l:num. "+
							"    (2 * l = 2 * k ⇔ l = k) ∧ "+
							"    (2 * l + 1 = 2 * k + 1 ⇔ l = k) ∧ "+
							"    2 * l ≠ 2 * k + 1 ∧ "+
							"    2 * l + 1 ≠ 2 * k",
						b.ForEach(func(l *Expr[Nat]) Action {
							return ByArith()
						}))
					// An entry p(j, 2l) or p(j, 2l + 1) of the code set equal to p(i, m) has j = i,
					// and its second index is m: so it is the entry of the part that m's
					// parity names.
					entry := func(m *Expr[Nat]) func(c *Argument, member Fact) {
						return func(c *Argument, member Fact) {
							j, l, which := c.Unpack2(member, "j", "l")
							c.Show(
								"j = i, and the second index fixes the part and l = k",
								which.SplitDisj(
									LeftHolds(
										"an even entry p(j, 2l), with l ∈ g(re a(j))",
										Given(func(d *Argument, even Fact) {
											d.Show(
												"its index pair is (j, 2l)",
												By(pairing.At(i, j, m, d.Term("2 * l")), parity.At(l), even))
										})),
									RightHolds(
										"an odd entry p(j, 2l + 1), with l ∈ g(im a(j))",
										Given(func(d *Argument, odd Fact) {
											d.Show(
												"its index pair is (j, 2l + 1)",
												By(pairing.At(i, j, m, d.Term("2 * l + 1")), parity.At(l), odd))
										}))))
						}
					}
					b.Show(
						"each entry is read off by its index",
						SplitConj(
							Case(
								"the even entries code the real part",
								Derive(func(c *Argument) {
									c.Iff()
									c.Forward(
										"p(i, 2k) in the code set",
										entry(c.TermAs[Nat]("2 * k")))
									c.Backward(
										"k ∈ g(re a(i)) puts p(i, 2k) in the code set",
										func(d *Argument, coded Fact) {
											d.Show(
												"take j = i and l = k",
												By(coded))
										})
								})),
							Case(
								"the odd entries code the imaginary part",
								Derive(func(c *Argument) {
									c.Iff()
									c.Forward(
										"p(i, 2k + 1) in the code set",
										entry(c.TermAs[Nat]("2 * k + 1")))
									c.Backward(
										"k ∈ g(im a(i)) puts p(i, 2k + 1) in the code set",
										func(d *Argument, coded Fact) {
											d.Show(
												"take j = i and l = k",
												By(coded))
										})
								}))))
				}))
			a.Take(a.TermAs[Fun[Fun[Nat, complex_field.Complex], complex_field.Complex]](
				"λa:(num → complex). complex(h(«code»(a)), &0)"))
			a.Show(
				"two sequences with one code have the same terms",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, complex_field.Complex]]("x")
					y := b.FixAs[Fun[Nat, complex_field.Complex]]("y")
					same := b.Conjuncts(
						b.Assume(),
						"x is a sequence",
						"y is a sequence",
						"x and y have one code")
					sets := b.Have(
						"h is injective, so x and y have one code set",
						"«code»(x) = «code»(y)",
						By(
							b.Unfolded(hInj, functions.InjectiveOnDef),
							same[2],
							complex_field.ComplexData.Inj,
							set_basic.InUniv))
					codeY := b.TermAs[Set[Nat]]("«code»(y)")
					parts := b.Have(
						"term by term, g takes one value at the real parts and one at the imaginary parts",
						"∀i:num. g(re(x(i))) = g(re(y(i))) ∧ g(im(x(i))) = g(im(y(i)))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Show(
								"each is read off the one code set",
								Simp(Fwd(set_basic.Extension)),
								SplitConj(
									Case(
										"the real parts, at the even entries",
										c.ForEach(func(k *Expr[Nat]) Action {
											return By(DenotedAs("T", codeY), reads.At(x, i, k), reads.At(y, i, k), sets)
										})),
									Case(
										"the imaginary parts, at the odd entries",
										c.ForEach(func(k *Expr[Nat]) Action {
											return By(DenotedAs("T", codeY), reads.At(x, i, k), reads.At(y, i, k), sets)
										}))))
						}))
					gOne := b.Unfolded(gInj, functions.InjectiveOnDef)
					b.Show(
						"g is injective, so the terms agree in both parts",
						Funext(),
						b.ForEach(func(t *Expr[Nat]) Action {
							return By(parts.At(t), gOne, complex_field.ComplexData.Ext, set_basic.InUniv)
						}))
				}))
		}),
})}
