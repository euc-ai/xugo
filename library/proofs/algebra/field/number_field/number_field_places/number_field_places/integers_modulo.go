// integers_modulo.go — the order of the integers of a number field modulo a
// positive integer.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegersModuloCard — the integers of a number field E modulo a positive
// integer m have m^[E:ℚ] elements: the tuples of residues 0, …, m − 1 at the
// [E:ℚ] indices of an integral basis code integers of E, the homomorphism
// carries the codes onto R, since an integer differs from the code of the
// residues of its coordinates by m times an integer, and one to one, since
// codes with one image differ by m times an integer, so their coordinates
// agree modulo m and, being residues, agree.
var IntegersModuloCard = integersModuloCardThm{family.Add(registry.ProofEntry{
	Name: "IntegersModuloCard",
	Key:  "prop_3ae85640652077bd",
	Reading: "The integers of a number field modulo a positive integer m have m^[E:ℚ] " +
		"elements. Let a homomorphism of rings carry the integers of E onto a ring, with kernel " +
		"the multiples of m among the integers: the ring has m to the degree of E elements.",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀m:num. ∀R:ring_ops(num). ∀σ:(complex → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"0 < m",
			"ring_homomorphism(nf_integers(E), R, σ)",
			"image(σ, nf_integers(E).carrier) = R.carrier",
			"∀t:complex. " +
				"    t ∈ nf_integers(E).carrier ⇒ " +
				"    (σ(t) = R.zero ⇔ (∃s:complex. s ∈ nf_integers(E).carrier ∧ t = complex_of_real(&m) * s))",
		},
		Conclusion: "card(R.carrier) = m ^ nf_degree(E)",
		Abbrev: Abbrev{
			{Name: "residues", Text: "{h:(num → int) | " +
				"    (∀i:num. i ∈ {j:num | j < nf_degree(E)} ⇒ h(i) ∈ {z:int | &0 ≤ z ∧ z ≤ &m - &1}) ∧ " +
				"    (∀i:num. i ∉ {j:num | j < nf_degree(E)} ⇒ h(i) = &0)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		fibres := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀m:num. ∀R:ring_ops(num). ∀σ:(complex → num). ∀x y:complex.",
			Hypotheses: []string{
				"nf_host(E)",
				"ring_homomorphism(nf_integers(E), R, σ)",
				"(∀t:complex. " +
					"    t ∈ nf_integers(E).carrier ⇒ " +
					"    (σ(t) = R.zero ⇔ (∃s:complex. s ∈ nf_integers(E).carrier ∧ t = complex_of_real(&m) * s)))",
				"x ∈ nf_integers(E).carrier",
				"y ∈ nf_integers(E).carrier",
			},
			Conclusion: "σ(x) = σ(y) ⇔ " +
				"(∃s:complex. s ∈ nf_integers(E).carrier ∧ x = y + complex_of_real(&m) * s)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			m *Expr[Nat],
			R *Expr[RingOps[Nat]],
			σ *Arrow[Complex, Nat],
			x, y *Expr[Complex],
			host, hom, kernel, xIn, yIn Fact,
		) {
			source := ring_homomorphism.Source.Read(hom)
			target := ring_homomorphism.Target.Read(hom)
			integers := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
			complexRing := a.TermAs[RingOps[Complex]]("complex_ring")
			a.Iff()
			a.Forward(
				"one image: σ sends x − y to zero, so x − y is m times an integer",
				func(b *Argument, same Fact) {
					differenceIn := b.Have(
						"x − y is an algebraic integer",
						"x - y ∈ nf_integers(E).carrier",
						By(
							Normalized,
							host,
							xIn,
							yIn,
							HostComplexArithmetic.At(E),
							module_record.RestrictRingDef.At(complexRing, integers),
							complex_field.ComplexRingDef,
							comm_ring.SubIn.Read(source).AsFact().At(x, y)))
					split := b.Have(
						"σ sends x − y = x + (−y) to σ(x) plus the negation of σ(y)",
						"σ(x - y) = R.add(σ(x), R.neg(σ(y)))",
						By(
							Normalized,
							host,
							xIn,
							yIn,
							complex_field.ComplexSubDef.At(x, y),
							HostComplexArithmetic.At(E),
							module_record.RestrictRingDef.At(complexRing, integers),
							complex_field.ComplexRingDef,
							comm_ring.NegIn.Read(source).AsFact().At(y),
							ring_homomorphism.MapAdd.Read(hom).AsFact().At(x, b.TermAs[Complex]("-y")),
							ring_homomorphism.MapNeg.Read(hom).AsFact().At(y)))
					zero := b.Have(
						"which is σ(x) − σ(y), zero in R",
						"σ(x - y) = R.zero",
						By(
							same,
							split,
							xIn,
							yIn,
							ring_homomorphism.MapIn.Read(hom).AsFact().At(x),
							ring_homomorphism.MapIn.Read(hom).AsFact().At(y),
							comm_ring.SubAddNegOn.Read(target).AsFact().At(σ.Apply(x), σ.Apply(y)),
							comm_ring.SubEqZeroIffOn.Read(target).AsFact().At(σ.Apply(x), σ.Apply(y))))
					s, multiple := b.ObtainAs[Complex](
						"so x − y is m times an algebraic integer s",
						"∃s:complex. s ∈ nf_integers(E).carrier ∧ x - y = complex_of_real(&m) * s",
						Named("s"),
						By(differenceIn, zero, kernel.At(b.TermAs[Complex]("x - y"))))
					b.Take(s)
					b.Show(
						"and x is y plus m·s",
						ByArith(multiple))
				})
			a.Backward(
				"x = y + m·s: σ sends m·s to zero, so x and y have one image",
				func(b *Argument, multiple Fact) {
					s, sFacts := b.UnpackAs[Complex](multiple, "s")
					parts := b.Conjuncts(
						sFacts,
						"s is an algebraic integer",
						"x is y plus m·s")
					sIn, xIs := parts[0], parts[1]
					ms := b.TermAs[Complex]("complex_of_real(&m) * s")
					msIn := b.Have(
						"m·s is an algebraic integer",
						"complex_of_real(&m) * s ∈ nf_integers(E).carrier",
						By(
							Normalized,
							host,
							sIn,
							NaturalScalarInIntegers.At(E, m),
							HostComplexArithmetic.At(E),
							comm_ring.MulIn.Read(source).AsFact().At(b.TermAs[Complex]("complex_of_real(&m)"), s)))
					msZero := b.Have(
						"σ sends m·s to zero",
						"σ(complex_of_real(&m) * s) = R.zero",
						By(msIn, sIn, kernel.At(ms)))
					sum := b.Have(
						"σ(x) is σ(y) plus σ(m·s)",
						"σ(x) = R.add(σ(y), σ(complex_of_real(&m) * s))",
						By(
							host,
							xIs,
							yIn,
							msIn,
							HostComplexArithmetic.At(E),
							ring_homomorphism.MapAdd.Read(hom).AsFact().At(y, ms)))
					b.Show(
						"and σ(y) plus zero is σ(y)",
						By(
							Normalized,
							sum,
							msZero,
							yIn,
							ring_homomorphism.MapIn.Read(hom).AsFact().At(y),
							comm_monoid.RightIdentityOn.Read(comm_ring.AddMonoidOn.Read(target)).AsFact().At(σ.Apply(y))))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			m *Expr[Nat],
			R *Expr[RingOps[Nat]],
			σ *Arrow[Complex, Nat],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"E is a number field in ℂ",
				"m is positive",
				"σ is a homomorphism of rings from the integers of E to R",
				"σ maps the integers of E onto R",
				"σ sends exactly the multiples of m to zero")
			host, positive, hom, onto, kernel := parts[0], parts[1], parts[2], parts[3], parts[4]
			degree := a.TermAs[Nat]("nf_degree(E)")
			mInt := a.TermAs[Int]("&m")

			b, basis := a.ObtainAs[Fun[Nat, Complex]](
				"take an integral basis b of E, of [E:ℚ] members",
				"∃b:(num → complex). integral_basis(field_ring(E), nf_degree(E), b)",
				Named("b"),
				By(host, HostIntegralBasis.At(E)))

			residueCount := a.Have(
				"there are m residues 0, …, m − 1",
				"finite({z:int | &0 ≤ z ∧ z ≤ &m - &1}) ∧ card({z:int | &0 ≤ z ∧ z ≤ &m - &1}) = m",
				ByArith(positive, int_embed.IntIntervalSize.At(a.TermAs[Int]("&0"), a.TermAs[Int]("&m - &1"))))
			indices := a.TermAs[Set[Nat]]("{j:num | j < nf_degree(E)}")
			residueSet := a.TermAs[Set[Int]]("{z:int | &0 ≤ z ∧ z ≤ &m - &1}")
			tupleCount := a.Have(
				"so there are m^[E:ℚ] tuples of residues at the indices of the basis",
				"finite(«residues») ∧ card(«residues») = m ^ nf_degree(E)",
				By(
					residueCount,
					num_segment.FiniteBelowStrict.At(degree),
					num_segment.CardBelowStrict.At(degree),
					cardinality.FiniteFunspace.At(indices, residueSet, a.TermAs[Int]("&0")),
					cardinality.CardFunspace.At(indices, residueSet, a.TermAs[Int]("&0"))))
			residue := a.Have(
				"a tuple of residues has its entries from 0 to m − 1 below the degree and 0 beyond",
				"∀g:(num → int). "+
					"    g ∈ «residues» ⇔ "+
					"    (∀i:num. i < nf_degree(E) ⇒ &0 ≤ g(i) ∧ g(i) ≤ &m - &1) ∧ "+
					"    (∀i:num. nf_degree(E) ≤ i ⇒ g(i) = &0)",
				BySets(nat_order.NotLessThan))
			codes := a.Have(
				"each tuple codes an algebraic integer, its combination of the basis",
				"∀h:(num → int). nf_combination(b, nf_degree(E), h) ∈ nf_integers(E).carrier",
				By(host, basis, At(IntegerCombinationIntegral, E, b)))

			reached := a.Have(
				"every element of R is the image of the code of a tuple of residues",
				Statement{
					Binders:    "∀r:num.",
					Hypotheses: []string{"r ∈ R.carrier"},
					Conclusion: "∃h:(num → int). h ∈ «residues» ∧ r = σ(nf_combination(b, nf_degree(E), h))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("r")
					rIn := c.Assume()
					x, preimage := c.ObtainAs[Complex](
						"r is the image of an algebraic integer x",
						"∃x:complex. x ∈ nf_integers(E).carrier ∧ r = σ(x)",
						Named("x"),
						BySets(onto, rIn))
					xParts := c.Conjuncts(
						preimage,
						"x is an algebraic integer",
						"r is σ(x)")
					xIn, rIs := xParts[0], xParts[1]
					expansion := c.Have(
						"x is the combination of its integral coordinates, which vanish past the degree",
						"x = nf_combination(b, nf_degree(E), nf_coordinates(E, b, x)) ∧ "+
							"(∀j:num. nf_degree(E) ≤ j ⇒ nf_coordinates(E, b, x, j) = 0)",
						By(host, basis, xIn, CoordinateExpansion.At(E, b, x)))
					division := c.Have(
						"each coordinate is its remainder modulo m, between 0 and m − 1, plus m times its quotient",
						"∀j:num. "+
							"    nf_coordinates(E, b, x, j) = "+
							"    rem(nf_coordinates(E, b, x, j), &m) + &m * div(nf_coordinates(E, b, x, j), &m) ∧ "+
							"    &0 ≤ rem(nf_coordinates(E, b, x, j), &m) ∧ "+
							"    rem(nf_coordinates(E, b, x, j), &m) ≤ &m - &1",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Show(
								"the division algorithm by m ≠ 0",
								ByArith(
									positive,
									int_div_rem.DivisionAlgorithm.At(d.TermAs[Int]("nf_coordinates(E, b, x, j)"), mInt)))
						}))
					h, hDef := c.LetAs[Fun[Nat, Int]]("h", "λj:num. rem(nf_coordinates(E, b, x, j), &m)")
					c.Take(h)
					tail := c.Have(
						"h vanishes past the degree, as the coordinates do",
						"∀i:num. nf_degree(E) ≤ i ⇒ h(i) = &0",
						By(hDef, expansion, int_div_rem.ZeroRem.At(mInt)))
					hIn := c.Have(
						"so h is a tuple of residues",
						"h ∈ «residues»",
						By(tail, division, residue.At(h)))
					decomposition := c.Have(
						"x is the code of h plus m times the code of the quotients",
						"x = "+
							"nf_combination(b, nf_degree(E), h) + "+
							"complex_of_real(&m) * "+
							"nf_combination(b, nf_degree(E), λi:num. div(nf_coordinates(E, b, x, i), &m))",
						ByArith(
							expansion,
							division,
							At(
								IntegerCombinationLinear,
								b,
								degree,
								c.TermAs[Fun[Nat, Int]]("nf_coordinates(E, b, x)"),
								h,
								c.TermAs[Fun[Nat, Int]]("λi:num. div(nf_coordinates(E, b, x, i), &m)"),
								mInt),
							real_int.OfNumBridge.At(m)))
					imageOfCode := c.Have(
						"so x and the code of h have one image, and r is that image",
						"r = σ(nf_combination(b, nf_degree(E), h))",
						By(
							rIs,
							xIn,
							decomposition,
							codes.At(h),
							codes.At(c.TermAs[Fun[Nat, Int]]("λi:num. div(nf_coordinates(E, b, x, i), &m)")),
							host,
							hom,
							kernel,
							At(fibres, E, m, R, σ, x, c.TermAs[Complex]("nf_combination(b, nf_degree(E), h)"))))
					c.Show(
						"h is the tuple sought",
						By(hIn, imageOfCode))
				}))
			image := a.Have(
				"so σ maps the codes of the tuples onto R",
				"image(λh:(num → int). σ(nf_combination(b, nf_degree(E), h)), «residues») = R.carrier",
				BySets(reached, codes, ring_homomorphism.MapIn.Read(hom)))

			separated := a.Have(
				"and σ separates the codes of distinct tuples",
				"injective_on(«residues», λh:(num → int). σ(nf_combination(b, nf_degree(E), h)))",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(c *Argument) {
					h := c.FixAs[Fun[Nat, Int]]("h")
					k := c.FixAs[Fun[Nat, Int]]("k")
					tuples := c.Conjuncts(
						c.Assume(),
						"h is a tuple of residues",
						"so is k",
						"their codes have one image")
					hIn, kIn, same := tuples[0], tuples[1], tuples[2]
					hBounds := c.Have(
						"h has its entries from 0 to m − 1 below the degree and 0 beyond",
						"(∀i:num. i < nf_degree(E) ⇒ &0 ≤ h(i) ∧ h(i) ≤ &m - &1) ∧ (∀i:num. nf_degree(E) ≤ i ⇒ h(i) = &0)",
						By(hIn, residue.At(h)))
					kBounds := c.Have(
						"and so has k",
						"(∀i:num. i < nf_degree(E) ⇒ &0 ≤ k(i) ∧ k(i) ≤ &m - &1) ∧ (∀i:num. nf_degree(E) ≤ i ⇒ k(i) = &0)",
						By(kIn, residue.At(k)))
					s, multiple := c.ObtainAs[Complex](
						"the two codes differ by m times an algebraic integer s",
						"∃s:complex. "+
							"    s ∈ nf_integers(E).carrier ∧ "+
							"    nf_combination(b, nf_degree(E), h) = "+
							"    nf_combination(b, nf_degree(E), k) + complex_of_real(&m) * s",
						Named("s"),
						By(
							same,
							codes.At(h),
							codes.At(k),
							host,
							hom,
							kernel,
							At(
								fibres,
								E,
								m,
								R,
								σ,
								c.TermAs[Complex]("nf_combination(b, nf_degree(E), h)"),
								c.TermAs[Complex]("nf_combination(b, nf_degree(E), k)"))))
					sParts := c.Conjuncts(
						multiple,
						"s is an algebraic integer",
						"the codes differ by m·s")
					sIn, differ := sParts[0], sParts[1]
					expansion := c.Have(
						"s is the combination of its integral coordinates",
						"s = nf_combination(b, nf_degree(E), nf_coordinates(E, b, s))",
						By(host, basis, sIn, CoordinateExpansion.At(E, b, s)))
					shifted := c.Have(
						"so the code of h is the code of k plus m times the coordinates of s",
						"nf_combination(b, nf_degree(E), h) = "+
							"nf_combination(b, nf_degree(E), λi:num. k(i) + &m * nf_coordinates(E, b, s, i))",
						ByArith(
							expansion,
							differ,
							At(
								IntegerCombinationLinear,
								b,
								degree,
								c.TermAs[Fun[Nat, Int]]("λi:num. k(i) + &m * nf_coordinates(E, b, s, i)"),
								k,
								c.TermAs[Fun[Nat, Int]]("nf_coordinates(E, b, s)"),
								mInt),
							real_int.OfNumBridge.At(m)))
					congruent := c.Have(
						"and the coefficients are unique: h(j) is k(j) plus m times the j-th coordinate of s",
						"∀j:num. j < nf_degree(E) ⇒ h(j) = k(j) + &m * nf_coordinates(E, b, s, j)",
						By(
							host,
							basis,
							shifted,
							At(
								IntegerCombinationUnique,
								E,
								b,
								h,
								c.TermAs[Fun[Nat, Int]]("λi:num. k(i) + &m * nf_coordinates(E, b, s, i)"))))
					agree := c.Have(
						"so h and k agree at every index",
						"∀j:num. h(j) = k(j)",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Cases(d.Term("j < nf_degree(E)"))
							d.When(
								"below the degree h(j) and k(j) are both the remainder of h(j) modulo m",
								func(e *Argument, below Fact) {
									atJ := e.Have(
										"h(j) is k(j) plus a multiple of m, both between 0 and m − 1",
										"h(j) = k(j) + &m * nf_coordinates(E, b, s, j) ∧ "+
											"&0 ≤ h(j) ∧ "+
											"h(j) ≤ &m - &1 ∧ "+
											"&0 ≤ k(j) ∧ "+
											"k(j) ≤ &m - &1",
										By(below, congruent, hBounds, kBounds))
									e.Show(
										"a remainder is unique",
										ByArith(
											positive,
											atJ,
											int_div_rem.RemUnique.At(
												e.TermAs[Int]("h(j)"),
												mInt,
												e.TermAs[Int]("nf_coordinates(E, b, s, j)"),
												e.TermAs[Int]("k(j)")),
											int_div_rem.RemOfSmall.At(e.TermAs[Int]("h(j)"), mInt)))
								})
							d.Otherwise(
								"past the degree both vanish",
								func(e *Argument, past Fact) {
									e.Show(
										"both tuples are zero there",
										ByArith(past, hBounds, kBounds))
								})
						}))
					c.Show(
						"so h = k",
						By(agree))
				}))

			a.Show(
				"so R has as many elements as there are tuples of residues, m^[E:ℚ]",
				By(
					image,
					separated,
					tupleCount,
					cardinality.CardImageInj.At(
						a.TermAs[Fun[Fun[Nat, Int], Nat]]("λh:(num → int). σ(nf_combination(b, nf_degree(E), h))"),
						a.TermAs[Set[Fun[Nat, Int]]]("«residues»"))))
		})
	}),
})}
