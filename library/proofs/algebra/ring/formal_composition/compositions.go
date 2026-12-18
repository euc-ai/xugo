// compositions.go — the Lagrange term read as a coefficient. Its inner sum
// runs over the compositions of n into j positive parts, and that sum is
// the n-th coefficient of the j-th convolution power of g: peeling off the
// last part of a composition is the convolution recurrence of the powers.

package formal_composition

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// LagrangeTermPowers — when g has no constant term, the Lagrange term of f
// and g at n is the n-th coefficient of Σ_{j ≤ n} f(j)·gʲ, the powers taken
// under convolution. The compositions of n into j + 1 positive parts are
// sorted by their last part i, which leaves a composition of n − i into j
// parts; so the sums over them obey the recurrence of the powers of g, the
// term i = 0 missing from it being g(0) = 0.
var LagrangeTermPowers = lagrangeTermPowersThm{family.Add(registry.ProofEntry{
	Name: "LagrangeTermPowers",
	Key:  "prop_a24595b617674098",
	Build: family.Sections(Statement{
		Binders:    "∀f g:(num → real). ∀n:num.",
		Hypotheses: []string{"g(0) = &0"},
		Conclusion: "formal_lagrange_term(f, g, n) = " +
			"Σ_{j∈{j:num | j ≤ n}} f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)",
		Abbrev: Abbrev{
			{Name: "compositions", Text: "λj:num. λn:num. " +
				"    {a:num → num | " +
				"        (∀k:num. (k < j ⇒ 0 < a(k)) ∧ (j ≤ k ⇒ a(k) = 0)) ∧ nat_sum({k:num | k < j}, a) = n}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		finitelyMany := ctx.Lemma("∀j n:num. finite(«compositions»(j, n))",
			func(a *Argument, j, n *Expr[Nat]) {
				below := a.TermAs[Set[Nat]]("{k:num | k < j}")
				bounded := a.Have(
					"the parts of a composition of n are at most n, so it maps the j places into {0, …, n}",
					"«compositions»(j, n) ⊆ "+
						"{h:num → num | "+
						"    (∀x:num. x ∈ {k:num | k < j} ⇒ h(x) ∈ {i:num | i ≤ n}) ∧ "+
						"    (∀x:num. x ∉ {k:num | k < j} ⇒ h(x) = 0)}",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						c := b.FixAs[Fun[Nat, Nat]]("c")
						inC := b.Assume()
						partsBounded := b.Have(
							"a part is at most the sum of the parts",
							"∀k:num. k < j ⇒ c(k) ≤ n",
							Derive(func(d *Argument) {
								k := d.FixAs[Nat]("k")
								place := d.Assume()
								d.Show(
									"the sum over the finitely many places below j bounds each of its terms",
									By(place, inC, num_segment.FiniteBelowStrict.At(j), nat_sum.TermLeSum.At(c, below, k)))
							}))
						b.Show(
							"and from j on the parts vanish",
							By(partsBounded, inC, nat_order.NotLessThan))
					}))
				maps := a.Have(
					"there are (n + 1)ʲ such maps",
					"finite({h:num → num | "+
						"        (∀x:num. x ∈ {k:num | k < j} ⇒ h(x) ∈ {i:num | i ≤ n}) ∧ "+
						"        (∀x:num. x ∉ {k:num | k < j} ⇒ h(x) = 0)})",
					By(
						num_segment.HasSizeBelow.At(n),
						num_segment.HasSizeBelowStrict.At(j),
						cardinality.HasSizeFunspace.At(
							below, a.TermAs[Set[Nat]]("{i:num | i ≤ n}"), j, a.TermAs[Nat]("n + 1"), a.TermAs[Nat]("0")),
						cardinality.HasSizeDef))
				a.Show(
					"a subset of a finite set is finite",
					By(maps, bounded, finite_set.FiniteSubset))
			})
		lastPart := ctx.Lemma(Statement{
			Binders:    "∀j n i:num.",
			Hypotheses: []string{"0 < i", "i ≤ n"},
			Conclusion: "{a:num → num | a ∈ «compositions»(suc(j), n) ∧ a(j) = i} = " +
				"image(λb:(num → num). λk:num. COND(k = j, i, b(k)), «compositions»(j, n - i))",
		},
			func(a *Argument, j, n, i *Expr[Nat], inRange Fact) {
				below := a.TermAs[Set[Nat]]("{k:num | k < j}")
				a.Do(Simp(Fwd(set_basic.Extension)))
				c := a.FixAs[Fun[Nat, Nat]]("c")
				a.Iff()
				a.Forward(
					"c with its last part erased is a composition of n − i, and putting i back gives c",
					func(b *Argument, ending Fact) {
						b.Do(Simp(Fwd(set_basic.InImage)))
						b.Take(b.TermAs[Fun[Nat, Nat]]("λk:num. COND(k = j, 0, c(k))"))
						restored := b.Have(
							"putting i back at j restores c, whose part at j is i",
							"c = (λk:num. COND(k = j, i, COND(k = j, 0, c(k))))",
							Funext(),
							By(ending))
						erasedSum := b.Have(
							"erasing the part at j does not touch the parts below j",
							"nat_sum({k:num | k < j}, λk:num. COND(k = j, 0, c(k))) = nat_sum({k:num | k < j}, c)",
							ByArith(nat_sum.Congruence.At(below, b.TermAs[Fun[Nat, Nat]]("λk:num. COND(k = j, 0, c(k))"), c)))
						erased := b.Have(
							"the parts below j are positive and sum to n − i, and from j on they vanish",
							"(λk:num. COND(k = j, 0, c(k))) ∈ «compositions»(j, n - i)",
							ByArith(erasedSum, ending, inRange, nat_sum.BelowClauses.At(c)))
						b.Show(
							"so c is i put after a composition of n − i",
							By(restored, erased))
					})
				a.Backward(
					"i put after a composition of n − i is a composition of n whose last part is i",
					func(b *Argument, inImage Fact) {
						d, extends := b.UnpackAs[Fun[Nat, Nat]](b.Simplified(inImage, Fwd(set_basic.InImage)), "d")
						parts := b.Conjuncts(
							extends,
							"c is d with i put at j",
							"d is a composition of n − i")
						sameBelow := b.Have(
							"below j, c is d, and so are their sums",
							"nat_sum({k:num | k < j}, c) = nat_sum({k:num | k < j}, d)",
							ByArith(parts[0], nat_sum.Congruence.At(below, c, d)))
						b.Show(
							"the parts of c sum to (n − i) + i = n, all positive below suc(j), and the last is i",
							ByArith(parts[0], sameBelow, parts[1], inRange, nat_sum.BelowClauses.At(c)))
					})
			})
		peel := ctx.Lemma("∀g:(num → real). ∀j n:num. "+
			"    Σ_{a∈«compositions»(suc(j), n)} (Π_{k<suc(j)} g(a(k))) = "+
			"    Σ_{i∈{i:num | 0 < i ∧ i ≤ n}} (Σ_{b∈«compositions»(j, n - i)} Π_{k<j} g(b(k))) * g(i)",
			func(a *Argument, g *Arrow[Nat, Real], j, n *Expr[Nat]) {
				lastInRange := a.Have(
					"the last part of a composition of n into suc(j) parts is positive and at most n",
					"∀c:(num → num). c ∈ «compositions»(suc(j), n) ⇒ 0 < c(j) ∧ c(j) ≤ n",
					Derive(func(b *Argument) {
						c := b.FixAs[Fun[Nat, Nat]]("c")
						inC := b.Assume()
						b.Show(
							"the part at j < suc(j) is positive, and at most the sum of the parts",
							ByArith(
								inC,
								num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("suc(j)")),
								nat_sum.TermLeSum.At(c, b.TermAs[Set[Nat]]("{k:num | k < suc(j)}"), j)))
					}))
				lastParts := a.Have(
					"so the last parts range over 1, …, n",
					"image(λc:(num → num). c(j), «compositions»(suc(j), n)) ⊆ {i:num | 0 < i ∧ i ≤ n}",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						inImage := b.Assume()
						c, last := b.UnpackAs[Fun[Nat, Nat]](b.Simplified(inImage, Fwd(set_basic.InImage)), "c")
						b.Show(
							"i is the last part of a composition c",
							By(lastInRange.At(c), last))
					}))
				byLastPart := a.Have(
					"sort the compositions by their last part",
					"Σ_{a∈«compositions»(suc(j), n)} (Π_{k<suc(j)} g(a(k))) = "+
						"Σ_{i∈{i:num | 0 < i ∧ i ≤ n}} Σ_{a∈{a:num → num | a ∈ «compositions»(suc(j), n) ∧ a(j) = i}} Π_{k<suc(j)} g(a(k))",
					By(
						lastParts,
						At(finitelyMany, a.TermAs[Nat]("suc(j)"), n),
						real_sum.Regroup.At(
							a.TermAs[Set[Fun[Nat, Nat]]]("«compositions»(suc(j), n)"),
							a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λa:(num → num). a(j)"),
							a.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). Π_{k<suc(j)} g(a(k))"),
							a.TermAs[Set[Nat]]("{i:num | 0 < i ∧ i ≤ n}"))))
				fibres := a.Have(
					"the compositions ending in i are those of n − i with i put after them",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {i:num | 0 < i ∧ i ≤ n}"},
						Conclusion: "Σ_{a∈{a:num → num | a ∈ «compositions»(suc(j), n) ∧ a(j) = i}} (Π_{k<suc(j)} g(a(k))) = " +
							"(Σ_{b∈«compositions»(j, n - i)} Π_{k<j} g(b(k))) * g(i)",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						inRange := b.Assume()
						extend := b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
							"λb:(num → num). λk:num. COND(k = j, i, b(k))")
						shorter := b.TermAs[Set[Fun[Nat, Nat]]]("«compositions»(j, n - i)")
						oneToOne := b.Have(
							"putting i at j is one-to-one on the compositions of n − i, which vanish at j",
							"injective_on(«compositions»(j, n - i), λb:(num → num). λk:num. COND(k = j, i, b(k)))",
							Unfold(functions.InjectiveOnDef),
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Nat]]("x")
								c.FixAs[Fun[Nat, Nat]]("y")
								both := c.Conjuncts(
									c.Assume(),
									"x is a composition of n − i",
									"so is y",
									"x and y agree once i is put at j")
								c.Do(Funext())
								c.FixAs[Nat]("k")
								c.Show(
									"away from j the two agree, and at j both vanish",
									By(both[2], both[0], both[1], nat_order.LessEqRefl))
							}))
						lastFactor := b.Have(
							"the product over a composition with i put last is the product over the rest times g(i)",
							"∀b:(num → num). Π_{k<suc(j)} g(COND(k = j, i, b(k))) = (Π_{k<j} g(b(k))) * g(i)",
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Nat]]("b")
								untouched := c.Have(
									"below j the part is b's own",
									"∀k:num. k ∈ {k:num | k < j} ⇒ g(COND(k = j, i, b(k))) = g(b(k))",
									ByArith())
								split := c.Conjuncts(
									real_product.BelowClauses.At(c.TermAs[Fun[Nat, Real]]("λk:num. g(COND(k = j, i, b(k)))")),
									"the product over no places is 1",
									"a product up to suc(k) is the product below k times the factor at k")
								c.Show(
									"split off the factor at j, where the part is i",
									By(
										split[1].At(j),
										untouched,
										real_product.Congruence.At(
											c.TermAs[Set[Nat]]("{k:num | k < j}"),
											c.TermAs[Fun[Nat, Real]]("λk:num. g(COND(k = j, i, b(k)))"),
											c.TermAs[Fun[Nat, Real]]("λk:num. g(b(k))"))))
							}))
						fibre := b.Have(
							"the compositions ending in i are the image",
							"{a:num → num | a ∈ «compositions»(suc(j), n) ∧ a(j) = i} = "+
								"image(λb:(num → num). λk:num. COND(k = j, i, b(k)), «compositions»(j, n - i))",
							By(inRange, At(lastPart, j, n, i)))
						b.Show(
							"sum over the compositions of n − i instead, and take the common factor g(i) out",
							fibre.Rw(),
							By(
								lastFactor,
								oneToOne,
								real_sum.Image.At(
									shorter, extend, b.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). Π_{k<suc(j)} g(a(k))")),
								functions.ComposeApply,
								real_sum.CongruenceEverywhere,
								real_sum.ScalarRight))
					}))
				a.Show(
					"sum the fibres over the last parts",
					By(
						fibres,
						byLastPart,
						real_sum.Congruence.At(
							a.TermAs[Set[Nat]]("{i:num | 0 < i ∧ i ≤ n}"),
							a.TermAs[Fun[Nat, Real]](
								"λi:num. Σ_{a∈{a:num → num | a ∈ «compositions»(suc(j), n) ∧ a(j) = i}} Π_{k<suc(j)} g(a(k))"),
							a.TermAs[Fun[Nat, Real]]("λi:num. (Σ_{b∈«compositions»(j, n - i)} Π_{k<j} g(b(k))) * g(i)"))))
			})
		empty := ctx.Lemma("∀g:(num → real). ∀n:num. "+
			"    Σ_{a∈«compositions»(0, n)} (Π_{k<0} g(a(k))) = COND(n = 0, &1, &0)",
			func(a *Argument, g *Arrow[Nat, Real], n *Expr[Nat]) {
				zero := a.TermAs[Fun[Nat, Nat]]("λk:num. 0")
				onlyZero := a.Have(
					"a composition into no parts is the zero sequence, and its empty product is 1",
					"∀a:(num → num). a ∈ «compositions»(0, n) ⇒ Π_{k<0} g(a(k)) = COND(a = λk:num. 0, &1, &0)",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("a")
						inC := b.Assume()
						isZero := b.Have(
							"every part from 0 on vanishes",
							"a = λk:num. 0",
							Funext(),
							By(inC, nat_order.ZeroLessEq))
						b.Show(
							"the product over no places is 1",
							By(isZero, real_product.BelowClauses.At(b.TermAs[Fun[Nat, Real]]("λk:num. g(a(k))"))))
					}))
				zeroIsOne := a.Have(
					"the zero sequence is a composition of n into no parts exactly when n = 0",
					"(λk:num. 0) ∈ «compositions»(0, n) ⇔ n = 0",
					ByArith(nat_sum.BelowClauses.At(zero)))
				a.Show(
					"so the sum counts the zero sequence once when n = 0, and nothing otherwise",
					By(
						onlyZero,
						zeroIsOne,
						real_sum.Congruence.At(
							a.TermAs[Set[Fun[Nat, Nat]]]("«compositions»(0, n)"),
							a.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). Π_{k<0} g(a(k))"),
							a.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). COND(a = λk:num. 0, &1, &0)")),
						real_sum.Delta.At(
							a.TermAs[Real]("&1"), a.TermAs[Set[Fun[Nat, Nat]]]("«compositions»(0, n)"), zero)))
			})
		powers := ctx.Lemma(Statement{
			Binders:    "∀g:(num → real). ∀j n:num.",
			Hypotheses: []string{"g(0) = &0"},
			Conclusion: "Σ_{a∈«compositions»(j, n)} (Π_{k<j} g(a(k))) = " +
				"polynomial_pow(real_add, &0, real_mul, &1, g, j, n)",
		},
			func(a *Argument, g *Arrow[Nat, Real], noConstant Fact) {
				a.Induct("j")
				a.Base(
					"into no parts: only the empty composition of 0, and g⁰ is the unit",
					func(b *Argument) {
						n := b.FixAs[Nat]("n")
						b.Show(
							"both sides are 1 at 0 and 0 elsewhere",
							By(
								At(empty, g, n),
								polynomial.PolynomialPowZero.Read(real_ring.CommRingOn).At(g),
								vec_space.BasisVectorDef))
					})
				a.Step(
					"one part more is one factor g more",
					func(b *Argument, ih Fact) {
						j := b.TermAs[Nat]("j")
						n := b.FixAs[Nat]("n")
						termwise := b.Have(
							"by induction, each fibre is a coefficient of gʲ",
							"∀i:num. "+
								"    (Σ_{b∈«compositions»(j, n - i)} Π_{k<j} g(b(k))) * g(i) = "+
								"    g(i) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								c.Show(
									"the induction hypothesis at n − i",
									ByArith(ih.At(c.TermAs[Nat]("n - i"))))
							}))
						narrower := b.Have(
							"the last parts lie among 0, …, n",
							"{i:num | 0 < i ∧ i ≤ n} ⊆ {i:num | i ≤ n}",
							BySets())
						missing := b.Have(
							"and the one term missing, at 0, vanishes with g(0)",
							Statement{
								Binders: "∀x:num.",
								Hypotheses: []string{
									"x ∈ {i:num | i ≤ n}",
									"x ∉ {i:num | 0 < i ∧ i ≤ n}",
								},
								Conclusion: "g(x) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - x) = &0",
							},
							Derive(func(c *Argument) {
								c.FixAs[Nat]("x")
								atZero := c.Assume()
								c.Show(
									"x is 0",
									ByArith(noConstant, atZero))
							}))
						fromZero := b.Have(
							"so the sum may start at 0",
							"Σ_{i∈{i:num | 0 < i ∧ i ≤ n}} g(i) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i) = "+
								"Σ_{i∈{i:num | i ≤ n}} g(i) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)",
							By(
								narrower,
								missing,
								real_sum.Superset.At(
									b.TermAs[Set[Nat]]("{i:num | 0 < i ∧ i ≤ n}"),
									b.TermAs[Set[Nat]]("{i:num | i ≤ n}"),
									b.TermAs[Fun[Nat, Real]](
										"λi:num. g(i) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)"))))
						convolution := b.Have(
							"the n-th coefficient of g·gʲ is the convolution sum",
							"polynomial_pow(real_add, &0, real_mul, &1, g, suc(j), n) = "+
								"Σ_{i∈{i:num | i ≤ n}} g(i) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)",
							By(
								num_segment.FiniteBelow.At(n),
								real_sum.RealModuleSum.At(
									b.TermAs[Fun[Nat, Real]]("λi:num. g(i) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)"),
									b.TermAs[Set[Nat]]("{i:num | i ≤ n}")),
								polynomial.PolynomialMulDef.At(
									b.TermAs[Fun2[Real, Real, Real]]("real_add"),
									b.TermAs[Real]("&0"),
									b.TermAs[Fun2[Real, Real, Real]]("real_mul"),
									g,
									b.TermAs[Fun[Nat, Real]]("polynomial_pow(real_add, &0, real_mul, &1, g, j)"),
									n),
								polynomial.PolynomialPowSuc.Read(real_ring.CommRingOn).At(j, g)))
						b.Show(
							"peel off the last part",
							By(
								termwise,
								fromZero,
								convolution,
								At(peel, g, j, n),
								real_sum.CongruenceEverywhere.At(
									b.TermAs[Set[Nat]]("{i:num | 0 < i ∧ i ≤ n}"),
									b.TermAs[Fun[Nat, Real]]("λi:num. (Σ_{b∈«compositions»(j, n - i)} Π_{k<j} g(b(k))) * g(i)"),
									b.TermAs[Fun[Nat, Real]](
										"λi:num. g(i) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n - i)"))))
					})
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			f, g *Arrow[Nat, Real],
			n *Expr[Nat],
			noConstant Fact,
		) {
			termwise := a.Have(
				"each inner sum of the Lagrange term is a coefficient of a power of g",
				"∀j:num. "+
					"    f(j) * Σ_{a∈«compositions»(j, n)} (Π_{k<j} g(a(k))) = "+
					"    f(j) * polynomial_pow(real_add, &0, real_mul, &1, g, j, n)",
				a.ForEach(func(j *Expr[Nat]) Action {
					return By(noConstant, At(powers, g, j, n))
				}))
			a.Show(
				"so the Lagrange term is the sum of f(j) times them",
				By(termwise, FormalLagrangeTermDef.At(f, g, n), real_sum.CongruenceEverywhere))
		})
	}),
})}
