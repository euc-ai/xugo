package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/measure/geometry_of_numbers"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvexBody — Minkowski's theorem for a fractional ideal: when 2^[K:ℚ] times
// the covolume of I is less than the product over the places of 2r(u) at a
// real place and 2πr(u)² at a complex one, some nonzero x of I has
// |u(x)| ≤ r(u) at every place; beside it, the convex body theorem for the
// lattice MZⁿ. In the coordinates of the Minkowski embedding the places bound
// an interval of length 2r at each real place and a disc of area πr² at each
// complex one, a body of volume 2^{-t} times the product; the lattice there has
// covolume 2^{-t} times that of I, so the body holds a nonzero lattice point
// y = Mk, and the point x of I that k gives has |u(x)| read off y.
var ConvexBody = convexBodyThm{family.Add(registry.ProofEntry{
	Name: "ConvexBody",
	Key:  "prop_49b7021959e9dbc3",
	Reading: "A centrally symmetric convex body of volume greater than " +
		"2^d times the lattice covolume contains a nonzero lattice point. " +
		"In particular, embedding boxes give simultaneous size bounds.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀r:((complex → complex) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < r(u)",
			"nf_volume(K, I) * &2 ^ nf_degree(K) < " +
				"real_product(nf_arch(K), " +
				"    λu:(complex → complex). COND(nf_mult(u) = 1, &2 * r(u), &2 * π * r(u) ^ 2))",
		},
		Conclusion: "(∃x:complex. " +
			"    x ∈ I ∧ x ≠ &0 ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| ≤ r(u))) ∧ " +
			"(∀n:num. ∀M:(num → num → real). ∀B:set(num → real). " +
			"    determinant(real_ring, n, M) ≠ &0 ∧ " +
			"    B ∈ borel_sets(euclidean_topology(n)) ∧ " +
			"    convex(B) ∧ " +
			"    (∀x:(num → real). x ∈ B ⇒ (λj:num. -x(j)) ∈ B) ∧ " +
			"    extended_of_real(real_of_num(2) ^ n * |determinant(real_ring, n, M)|) < " +
			"    product_lebesgue(n, B) ⇒ " +
			"    ∃k:(num → int). ∃x:(num → real). " +
			"        x ∈ B ∧ " +
			"        x ≠ (λj:num. real_of_num(0)) ∧ " +
			"        (∀i:num. i < n ⇒ x(i) = real_sum({j:num | j < n}, λj:num. M(i, j) * real_of_int(k(j)))))",
		Abbrev: Abbrev{
			{Name: "box", Text: "{y:num → real | " +
				"    vec⟨s + 2 * t⟩(real_of_num(0), y) ∧ " +
				"    (∀i:num. i < s ⇒ |y(i)| ≤ r(p(i))) ∧ " +
				"    (∀l:num. l < t ⇒ y(s + 2 * l) ^ 2 + y(s + 2 * l + 1) ^ 2 ≤ r(p(s + l)) ^ 2)}"},
			{Name: "intervals", Text: "Π_{i<s} &2 * r(p(i))"},
			{Name: "discs", Text: "Π_{l<t} π * r(p(s + l)) ^ 2"},
			{Name: "weight", Text: "λu:(complex → complex). " +
				"    COND(nf_mult(u) = 1, &2 * r(u), &2 * π * r(u) ^ 2)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		r *Arrow[Fun[Complex, Complex], Real],
		host, invertibleI, positive, large Fact,
	) {
		a.Show(
			"a nonzero point of I in the box, and the convex body theorem",
			SplitConjAll(
				Case(
					"the box of radii r holds a nonzero point of I",
					Derive(func(b *Argument) {
						type place = Fun[Complex, Complex]
						s, t, _, M, embedded := b.Unpack4As[Nat, Nat, Fun2[Nat, Complex, Complex], Fun2[Nat, Nat, Real]](
							GroupPremises(host, invertibleI, MinkowskiEmbedding.At(K, I)), "s", "t", "p", "M")
						parts := b.Conjuncts(
							embedded,
							"[K:ℚ] = s + 2t",
							"p(0), …, p(s − 1) are places of weight 1",
							"p(s), …, p(s + t − 1) are places of weight 2",
							"every place is listed",
							"a product over the places is the product along the list",
							"2^t |det M| is the covolume of I",
							"every integer vector k gives a point of I read by the rows of M against k")
						degree, realPlaces, complexPlaces, covered, products, volume, points :=
							parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6]
						n := b.TermAs[Nat]("s + 2 * t")
						radii := b.Have(
							"the radii at the listed places are positive",
							"(∀i:num. i < s ⇒ &0 < r(p(i))) ∧ (∀l:num. l < t ⇒ &0 < r(p(s + l)))",
							By(positive, realPlaces, complexPlaces))
						body := b.Conjuncts(
							GroupPremises(
								radii,
								polar_coordinates.IntervalDiscBody.At(
									s,
									t,
									b.TermAs[Fun[Nat, Real]]("λi:num. r(p(i))"),
									b.TermAs[Fun[Nat, Real]]("λl:num. r(p(s + l))"))),
							"the box is a Borel set",
							"it is convex",
							"it is symmetric about 0",
							"its volume is the product of the lengths 2r and the areas πr²")
						below := b.TermAs[Set[Nat]]("{i:num | i < s}")
						once := b.Have(
							"at a real place the factor is 2r",
							"∀i:num. i ∈ {i:num | i < s} ⇒ «weight»(p(i)) = &2 * r(p(i))",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								member := c.Assume()
								inside := c.Have(
									"i < s",
									"i < s",
									BySets(member))
								c.Show(
									"p(i) has weight 1",
									ByArith(inside, realPlaces.At(i)))
							}))
						realFactors := b.Have(
							"so the real places give the product of the lengths",
							"Π_{i<s} «weight»(p(i)) = «intervals»",
							By(
								once,
								real_product.Congruence.At(
									below,
									b.TermAs[Fun[Nat, Real]]("λi:num. «weight»(p(i))"),
									b.TermAs[Fun[Nat, Real]]("λi:num. &2 * r(p(i))"))))
						pairs := b.TermAs[Set[Nat]]("{l:num | l < t}")
						twice := b.Have(
							"at a complex place the factor is 2 times the area πr²",
							"∀l:num. l ∈ {l:num | l < t} ⇒ «weight»(p(s + l)) = &2 * (π * r(p(s + l)) ^ 2)",
							Derive(func(c *Argument) {
								l := c.FixAs[Nat]("l")
								member := c.Assume()
								below := c.Have(
									"l < t",
									"l < t",
									BySets(member))
								c.Show(
									"p(s + l) has weight 2",
									ByArith(below, complexPlaces.At(l)))
							}))
						complexFactors := b.Have(
							"so the complex places give 2^t times the product of the areas",
							"Π_{l<t} «weight»(p(s + l)) = &2 ^ t * «discs»",
							By(
								twice,
								real_product.Congruence.At(
									pairs,
									b.TermAs[Fun[Nat, Real]]("λl:num. «weight»(p(s + l))"),
									b.TermAs[Fun[Nat, Real]]("λl:num. &2 * (π * r(p(s + l)) ^ 2)")),
								real_product.Pointwise.At(
									pairs,
									b.TermAs[Fun[Nat, Real]]("λl:num. &2"),
									b.TermAs[Fun[Nat, Real]]("λl:num. π * r(p(s + l)) ^ 2")),
								real_product.ProductConst.At(pairs, b.TermAs[Real]("&2")),
								num_segment.CardBelowStrict.At(t),
								num_segment.FiniteBelowStrict.At(t)))
						total := b.Have(
							"the product over the places is 2^t times the volume of the box",
							"Π_{u∈nf_arch(K)} «weight»(u) = «intervals» * (&2 ^ t * «discs»)",
							By(products.At(b.TermAs[Fun[place, Real]]("«weight»")), realFactors, complexFactors))
						bound := b.Have(
							"so 2^{s+2t} |det M| is less than the volume of the box",
							"&2 ^ (s + 2 * t) * |determinant(real_ring, s + 2 * t, M)| < «intervals» * «discs»",
							Derive(func(c *Argument) {
								scaled := c.Have(
									"the hypothesis on the radii, at [K:ℚ] = s + 2t",
									"nf_volume(K, I) * &2 ^ (s + 2 * t) < «intervals» * (&2 ^ t * «discs»)",
									By(large, total, degree))
								positive := c.Have(
									"2^t is positive",
									"&0 < &2 ^ t",
									By(real_pow.PowPos.At(c.TermAs[Real]("&2"), t)))
								c.LetAs[Real]("T", "&2 ^ t")
								c.LetAs[Real]("N", "&2 ^ (s + 2 * t)")
								c.LetAs[Real]("D", "|determinant(real_ring, s + 2 * t, M)|")
								c.LetAs[Real]("V", "nf_volume(K, I)")
								cleared := c.Have(
									"the covolume is 2^t |det M|",
									"T * (N * D) < T * («intervals» * «discs»)",
									ByArith(volume, scaled))
								c.Show(
									"cancel the positive factor 2^t",
									ByArith(positive, cleared))
							}))
						lattice := b.Conjuncts(
							GroupPremises(host, invertibleI, MinkowskiLattice.At(K, I)),
							"I has positive covolume",
							"the covolumes of I and of its dual multiply to 1",
							"I has an integer basis whose embedding matrices have |det| the covolume")
						nonzero := b.Have(
							"det M ≠ 0, since 2^t |det M| is the positive covolume",
							"determinant(real_ring, s + 2 * t, M) ≠ &0",
							ByArith(lattice[0], volume))
						exceeds := b.Have(
							"so 2^{s+2t} |det M| is less than the measure of the box",
							"extended_of_real(real_of_num(2) ^ (s + 2 * t) * |determinant(real_ring, s + 2 * t, M)|) < "+
								"product_lebesgue(s + 2 * t, «box»)",
							ByArith(
								body[3],
								bound,
								extended_nonneg_real.OfRealLt.At(
									b.TermAs[Real]("&2 ^ (s + 2 * t) * |determinant(real_ring, s + 2 * t, M)|"),
									b.TermAs[Real]("«intervals» * «discs»"))))
						k, _, found := b.Unpack2As[Fun[Nat, Int], Fun[Nat, Real]](
							GroupPremises(
								nonzero,
								body[0],
								body[1],
								body[2],
								exceeds,
								geometry_of_numbers.MinkowskiConvexBody.At(n, M, b.TermAs[Set[Fun[Nat, Real]]]("«box»"))),
							"k",
							"y")
						latticePoint := b.Conjuncts(
							found,
							"y lies in the box",
							"y ≠ 0",
							"y = Mk")
						inBox := b.Conjuncts(
							latticePoint[0],
							"y has s + 2t coordinates",
							"|y(i)| ≤ r(p(i)) below s",
							"y(s + 2l)² + y(s + 2l + 1)² ≤ r(p(s + l))² for l < t")
						x, point := b.UnpackAs[Complex](points.At(k), "x")
						rows := b.Conjuncts(
							point,
							"x lies in I",
							"at a real place |p(i, x)| is |row i against k|",
							"at a complex place |p(s + l, x)|² is the sum of the squares of its two rows",
							"if x = 0 every row against k is 0")
						indices := b.Conjuncts(
							b.Have(
								"the indices of the real places and of the pairs lie below s + 2t",
								"(∀i:num. i < s ⇒ i < s + 2 * t) ∧ "+
									"(∀l:num. l < t ⇒ s + 2 * l < s + 2 * t ∧ s + 2 * l + 1 < s + 2 * t)",
								ByArith()),
							"a real place's index lies below s + 2t",
							"so do the two indices of a pair")
						xNonzero := b.Have(
							"x ≠ 0, since y = Mk ≠ 0",
							"x ≠ &0",
							Derive(func(c *Argument) {
								zero := c.SupposeNot()
								c.Show(
									"else y = 0",
									By(
										latticePoint[1],
										c.Have(
											"y vanishes below s + 2t with the rows, and from s + 2t on",
											"y = (λj:num. real_of_num(0))",
											Funext(),
											Derive(func(d *Argument) {
												i := d.FixAs[Nat]("i")
												d.Cases(d.Term("i < s + 2 * t"))
												d.When(
													"below s + 2t, y(i) is row i against k, which vanishes",
													func(e *Argument, inside Fact) {
														e.Show(
															"y(i) = 0",
															By(inside, zero, latticePoint[2].At(i), rows[3]))
													})
												d.Otherwise(
													"from s + 2t on, y vanishes",
													func(e *Argument, beyond Fact) {
														e.Show(
															"y(i) = 0",
															ByArith(beyond, inBox[0], vec_space.VecDef))
													})
											}))))
							}))
						bounded := b.Have(
							"|u(x)| ≤ r(u) at every place",
							"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| ≤ r(u)",
							Derive(func(c *Argument) {
								u := c.FixAs[place]("u")
								isPlace := c.Assume()
								c.Show(
									"u is a listed place",
									GroupPremises(isPlace, covered.At(u)).SplitDisj(
										LeftHolds(
											"u = p(i) with i < s: |p(i, x)| = |y(i)| ≤ r(p(i))",
											Given(func(d *Argument, real Fact) {
												i, at := d.UnpackAs[Nat](real, "i")
												d.Show(
													"|u(x)| = |y(i)|",
													By(at, indices[0].At(i), rows[1].At(i), latticePoint[2].At(i), inBox[1].At(i)))
											})),
										RightHolds(
											"u = p(s + l) with l < t: |p(s + l, x)|² is the square sum of a disc's coordinates",
											Given(func(d *Argument, complexPlace Fact) {
												l, at := d.UnpackAs[Nat](complexPlace, "l")
												z := d.TermAs[Complex]("p(s + l, x)")
												radius := d.TermAs[Real]("r(p(s + l))")
												squares := d.Have(
													"|p(s + l, x)|² ≤ r(p(s + l))²",
													"|p(s + l, x)| ^ 2 ≤ r(p(s + l)) ^ 2",
													By(
														at,
														indices[1].At(l),
														rows[2].At(l),
														latticePoint[2].At(d.TermAs[Nat]("s + 2 * l")),
														latticePoint[2].At(d.TermAs[Nat]("s + 2 * l + 1")),
														inBox[2].At(l)))
												d.Show(
													"both sides are nonnegative, so the squares compare as the numbers do",
													ByArith(
														at,
														squares,
														radii,
														complex_abs.AbsNonneg.At(z),
														real_pow.AbsLessEqIffPowTwoLessEq.At(d.TermAs[Real]("|p(s + l, x)|"), radius)))
											}))))
							}))
						b.Take(x)
						b.Show(
							"x is such a point",
							By(rows[0], xNonzero, bounded))
					})),
				Case(
					"the convex body theorem",
					By(geometry_of_numbers.MinkowskiConvexBody))))
	}),
})}
