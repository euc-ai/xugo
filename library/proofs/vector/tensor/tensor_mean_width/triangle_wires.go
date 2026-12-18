package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// TriangleWireBound — twice the price of a bit shared by three sites is at most the sum of the three
// pairwise distances. When two sites coincide the bound is an equality of edge prices. For three
// distinct sites, TriangleDegeneration at size 2ⁿ puts the price of the diagonal of size 4ⁿ below
// that of the triangle of wires of size 2ⁿ⁺¹; read in units of log 2 this is n·2d ≤ (n + 1)·p for
// the bit price d and the perimeter p, and n grows without bound.
var TriangleWireBound = triangleWireBoundThm{family.Add(registry.ProofEntry{
	Name: "TriangleWireBound",
	Key:  "prop_625d757566f05e81",
	Reading: "The shared-bit price at three sites is at " +
		"most half the sum of the three pairwise distances.",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀M:set(B). ∀H:(site_tensor(A, B) → real). ∀x y z:B.",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"spectral_prices(R, M, H)",
			"x ∈ M",
			"y ∈ M",
			"z ∈ M",
		},
		Conclusion: "&2 * price_diversity(R, H, {x, y, z}) ≤ " +
			"price_distance(R, H, x, y) + price_distance(R, H, y, z) + price_distance(R, H, z, x)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Prices of the diagonals at sizes 2ⁿ·2ⁿ and 2·2ⁿ, read in units of log 2.
			logarithmicDimensions := ctx.Lemma(Statement{
				Binders: "∀d p:real. ∀n:num.",
				Hypotheses: []string{
					"d * log(&(2 ^ n * 2 ^ n)) / log(&2) ≤ p * log(&(2 * 2 ^ n)) / log(&2)",
				},
				Conclusion: "&n * (&2 * d) ≤ (&n + &1) * p",
			}, func(arg *Argument, d, p *Expr[Real], n *Expr[Nat], scaled Fact) {
				two := arg.TermAs[Nat]("2")
				power := arg.TermAs[Nat]("2 ^ n")
				powerPositive := arg.Have(
					"2ⁿ is positive",
					"0 < 2 ^ n",
					ByArith(nat_order.PowPositive.At(two, n)))
				logPower := arg.Have(
					"log 2ⁿ is n·log 2",
					"log(&(2 ^ n)) = &n * log(&2)",
					ByArith(real_exp_log.LogOfNatPowMul.At(two, arg.TermAs[Nat]("1"), n), real_exp_log.LogOne))
				logSquare := arg.Have(
					"log(2ⁿ·2ⁿ) is twice log 2ⁿ",
					"log(&(2 ^ n * 2 ^ n)) = log(&(2 ^ n)) + log(&(2 ^ n))",
					By(powerPositive, real_exp_log.LogOfNatMul.At(power, power)))
				logDouble := arg.Have(
					"log(2·2ⁿ) is log 2 more than log 2ⁿ",
					"log(&(2 * 2 ^ n)) = log(&2) + log(&(2 ^ n))",
					By(powerPositive, real_exp_log.LogOfNatMul.At(two, power)))
				logTwo := arg.Have(
					"log 2 is positive",
					"&0 < log(&2)",
					By(real_exp_log.LogPos.At(arg.TermAs[Real]("&2"))))
				arg.Show(
					"cancel the common scale log 2",
					ByArith(logDouble, logSquare, logPower, scaled, logTwo))
			})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					R *Expr[RingOps[A]],
					M *Expr[Set[B]],
					H *Arrow[SiteTensor[A, B], Real],
					x, y, z *Expr[B],
					fieldRing, prices, xIn, yIn, zIn Fact,
				) {
					metric := arg.Have(
						"the price distance is a metric on M",
						"metric_space(M, price_distance(R, H))",
						By(prices, spectral_prices.PriceMetric.At(R, M, H)))
					// When two sites coincide, two edges are the one remaining segment and the third has
					// length zero.
					xyDistinct := arg.Unless(
						arg.TermAs[Bool]("x = y"),
						"when x = y the edges from z are both the segment {y, z}",
						Given(func(b *Argument, same Fact) {
							sites := b.Have(
								"the three sites are y and z",
								"{x, y, z} = {y, z}",
								BySets(same))
							zeroEdge := b.Have(
								"the edge from x to y has length zero",
								"price_distance(R, H, x, y) = &0",
								By(same, xIn, yIn, At(metric_space.DistZeroIff.Read(metric), x, y)))
							b.Show(
								"twice the price of {y, z} is its two edges",
								ByArith(
									same,
									sites,
									zeroEdge,
									spectral_prices.PriceDistanceDef.At(R, H, y, z),
									spectral_prices.PriceDistanceSym.At(R, H, y, z)))
						}))
					yzDistinct := arg.Unless(
						arg.TermAs[Bool]("y = z"),
						"when y = z the edges from x are both the segment {z, x}",
						Given(func(b *Argument, same Fact) {
							sites := b.Have(
								"the three sites are z and x",
								"{x, y, z} = {z, x}",
								BySets(same))
							zeroEdge := b.Have(
								"the edge from y to z has length zero",
								"price_distance(R, H, y, z) = &0",
								By(same, yIn, zIn, At(metric_space.DistZeroIff.Read(metric), y, z)))
							b.Show(
								"twice the price of {z, x} is its two edges",
								ByArith(
									same,
									sites,
									zeroEdge,
									spectral_prices.PriceDistanceDef.At(R, H, z, x),
									spectral_prices.PriceDistanceSym.At(R, H, z, x)))
						}))
					zxDistinct := arg.Unless(
						arg.TermAs[Bool]("z = x"),
						"when z = x the edges from y are both the segment {x, y}",
						Given(func(b *Argument, same Fact) {
							sites := b.Have(
								"the three sites are x and y",
								"{x, y, z} = {x, y}",
								BySets(same))
							zeroEdge := b.Have(
								"the edge from z to x has length zero",
								"price_distance(R, H, z, x) = &0",
								By(same, zIn, xIn, At(metric_space.DistZeroIff.Read(metric), z, x)))
							b.Show(
								"twice the price of {x, y} is its two edges",
								ByArith(
									same,
									sites,
									zeroEdge,
									spectral_prices.PriceDistanceDef.At(R, H, x, y),
									spectral_prices.PriceDistanceSym.At(R, H, x, y)))
						}))
					// Three distinct sites.
					domain := arg.Have(
						"R is an integral domain, the ring of a field",
						"integral_domain_on(R)",
						By(fieldRing, field.FieldIntegralDomain))
					commutative := arg.Have(
						"in particular a commutative ring",
						"comm_ring_on(R)",
						By(domain, integral_domain.Ring.At(R)))
					oneNotZero := arg.Have(
						"in which one is not zero",
						"R.one ≠ R.zero",
						By(domain, integral_domain.OneNotZero.At(R)))
					twoInM := arg.Have(
						"M has two distinct sites",
						"∃a b:B. a ∈ M ∧ b ∈ M ∧ a ≠ b",
						Witness(x),
						Witness(y),
						By(xIn, yIn, xyDistinct))
					twoInTriangle := arg.Have(
						"and so has the triangle",
						"∃a b:B. a ∈ {x, y, z} ∧ b ∈ {x, y, z} ∧ a ≠ b",
						Witness(x),
						Witness(y),
						BySets(xyDistinct))
					finiteFirst := arg.Have(
						"the first wire's ends form a finite set",
						"finite({x, y})",
						By(finite_set.FiniteInsert.At(x, arg.TermAs[Set[B]]("{y}")), finite_set.FiniteSing.At(y)))
					finiteSecond := arg.Have(
						"so do the second's",
						"finite({y, z})",
						By(finite_set.FiniteInsert.At(y, arg.TermAs[Set[B]]("{z}")), finite_set.FiniteSing.At(z)))
					finiteThird := arg.Have(
						"and the third's",
						"finite({z, x})",
						By(finite_set.FiniteInsert.At(z, arg.TermAs[Set[B]]("{x}")), finite_set.FiniteSing.At(x)))
					finiteTriangle := arg.Have(
						"the triangle is finite",
						"finite({x, y, z})",
						By(finiteSecond, finite_set.FiniteInsert.At(x, arg.TermAs[Set[B]]("{y, z}"))))
					firstInM := arg.Have(
						"the first wire's ends lie in M",
						"{x, y} ⊆ M",
						BySets(xIn, yIn))
					secondInM := arg.Have(
						"so do the second's",
						"{y, z} ⊆ M",
						BySets(yIn, zIn))
					thirdInM := arg.Have(
						"and the third's",
						"{z, x} ⊆ M",
						BySets(zIn, xIn))
					triangleInM := arg.Have(
						"the triangle lies in M",
						"{x, y, z} ⊆ M",
						BySets(xIn, yIn, zIn))
					firstEdge := arg.Have(
						"the first wire's ends lie in the triangle",
						"{x, y} ⊆ {x, y, z}",
						BySets())
					secondEdge := arg.Have(
						"so do the second's",
						"{y, z} ⊆ {x, y, z}",
						BySets())
					thirdEdge := arg.Have(
						"and the third's",
						"{z, x} ⊆ {x, y, z}",
						BySets())
					// Compare at every size 2ⁿ, n ≥ 1.
					finiteBound := arg.Have(
						"at size 2ⁿ the diagonal and the triangle give n·2d ≤ (n + 1)·p",
						Statement{
							Binders:    "∀n:num.",
							Hypotheses: []string{"1 ≤ n"},
							Conclusion: "&n * (&2 * price_diversity(R, H, {x, y, z})) ≤ " +
								"(&n + &1) * " +
								"(price_distance(R, H, x, y) + price_distance(R, H, y, z) + price_distance(R, H, z, x))",
						},
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							b.Assume()
							triangle := b.TermAs[Set[B]]("{x, y, z}")
							size := b.TermAs[Nat]("2 ^ n")
							wireLabels := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2 * 2 ^ n)")
							diagonalLabels := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2 ^ n * 2 ^ n)")
							first := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n))")
							second := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n))")
							third := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n))")
							inner := b.TermAs[SiteTensor[A, B]](
								"site_product(R, " +
									"    site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), " +
									"    site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))")
							wires := b.TermAs[SiteTensor[A, B]](
								"site_product(R, " +
									"    site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)), " +
									"    site_product(R, " +
									"        site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), " +
									"        site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n))))")
							diagonal := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, {x, y, z}, number_labels(2 ^ n * 2 ^ n))")
							sizePositive := b.Have(
								"2ⁿ is positive",
								"0 < 2 ^ n",
								ByArith(nat_order.PowPositive.At(b.TermAs[Nat]("2"), n)))
							wireAlphabet := b.Conjuncts(
								site_tensor.NumberLabelsCard.At(b.TermAs[Nat]("2 * 2 ^ n")),
								"the wire alphabet is finite",
								"with 2·2ⁿ labels")
							wireAlphabetNonempty := b.Have(
								"so it is not empty",
								"number_labels(2 * 2 ^ n) ≠ ∅",
								ByArith(wireAlphabet[0], wireAlphabet[1], sizePositive, cardinality.CardEqZero.At(wireLabels)))
							diagonalAlphabet := b.Conjuncts(
								site_tensor.NumberLabelsCard.At(b.TermAs[Nat]("2 ^ n * 2 ^ n")),
								"the diagonal alphabet is finite",
								"with 2ⁿ·2ⁿ labels")
							diagonalAlphabetNonempty := b.Have(
								"nor is the diagonal alphabet",
								"number_labels(2 ^ n * 2 ^ n) ≠ ∅",
								ByArith(
									diagonalAlphabet[0],
									diagonalAlphabet[1],
									sizePositive,
									cardinality.CardEqZero.At(diagonalLabels)))
							firstPrice := b.Have(
								"the first wire costs its edge, in units of log 2, times log(2·2ⁿ)",
								"H(site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n))) = "+
									"price_distance(R, H, x, y) * log(&(2 * 2 ^ n)) / log(&2)",
								By(
									commutative,
									prices,
									finiteFirst,
									firstInM,
									twoInM,
									wireAlphabet[0],
									wireAlphabetNonempty,
									wireAlphabet[1],
									spectral_prices.PriceDiagonal.At(R, M, H, b.TermAs[Set[B]]("{x, y}"), wireLabels),
									spectral_prices.PriceDistanceDef.At(R, H, x, y)))
							secondPrice := b.Have(
								"so does the second",
								"H(site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n))) = "+
									"price_distance(R, H, y, z) * log(&(2 * 2 ^ n)) / log(&2)",
								By(
									commutative,
									prices,
									finiteSecond,
									secondInM,
									twoInM,
									wireAlphabet[0],
									wireAlphabetNonempty,
									wireAlphabet[1],
									spectral_prices.PriceDiagonal.At(R, M, H, b.TermAs[Set[B]]("{y, z}"), wireLabels),
									spectral_prices.PriceDistanceDef.At(R, H, y, z)))
							thirdPrice := b.Have(
								"and the third",
								"H(site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n))) = "+
									"price_distance(R, H, z, x) * log(&(2 * 2 ^ n)) / log(&2)",
								By(
									commutative,
									prices,
									finiteThird,
									thirdInM,
									twoInM,
									wireAlphabet[0],
									wireAlphabetNonempty,
									wireAlphabet[1],
									spectral_prices.PriceDiagonal.At(R, M, H, b.TermAs[Set[B]]("{z, x}"), wireLabels),
									spectral_prices.PriceDistanceDef.At(R, H, z, x)))
							firstOn := b.Have(
								"the first wire lies on the triangle",
								"site_tensor_on(R, {x, y, z}, site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)))",
								By(
									commutative,
									finiteTriangle,
									firstEdge,
									wireAlphabet[0],
									site_tensor.DiagonalOn.At(R, triangle, b.TermAs[Set[B]]("{x, y}"), wireLabels)))
							firstNonzero := b.Have(
								"and is nonzero",
								"site_nonzero(R, site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)))",
								By(
									oneNotZero,
									wireAlphabetNonempty,
									site_tensor.DiagonalNonzero.At(R, b.TermAs[Set[B]]("{x, y}"), wireLabels)))
							secondOn := b.Have(
								"the second wire lies on the triangle",
								"site_tensor_on(R, {x, y, z}, site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)))",
								By(
									commutative,
									finiteTriangle,
									secondEdge,
									wireAlphabet[0],
									site_tensor.DiagonalOn.At(R, triangle, b.TermAs[Set[B]]("{y, z}"), wireLabels)))
							secondNonzero := b.Have(
								"and is nonzero",
								"site_nonzero(R, site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)))",
								By(
									oneNotZero,
									wireAlphabetNonempty,
									site_tensor.DiagonalNonzero.At(R, b.TermAs[Set[B]]("{y, z}"), wireLabels)))
							thirdOn := b.Have(
								"the third wire lies on the triangle",
								"site_tensor_on(R, {x, y, z}, site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))",
								By(
									commutative,
									finiteTriangle,
									thirdEdge,
									wireAlphabet[0],
									site_tensor.DiagonalOn.At(R, triangle, b.TermAs[Set[B]]("{z, x}"), wireLabels)))
							thirdNonzero := b.Have(
								"and is nonzero",
								"site_nonzero(R, site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))",
								By(
									oneNotZero,
									wireAlphabetNonempty,
									site_tensor.DiagonalNonzero.At(R, b.TermAs[Set[B]]("{z, x}"), wireLabels)))
							innerOn := b.Have(
								"the product of the last two wires lies on the triangle",
								"site_tensor_on(R, "+
									"    {x, y, z}, "+
									"    site_product(R, "+
									"        site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"        site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n))))",
								By(commutative, secondOn, thirdOn, site_tensor.ProductOn.At(R, triangle, second, third)))
							innerNonzero := b.Have(
								"and is nonzero, R being a domain",
								"site_nonzero(R, "+
									"    site_product(R, "+
									"        site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"        site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n))))",
								By(
									domain,
									secondOn,
									thirdOn,
									secondNonzero,
									thirdNonzero,
									At(SiteProductNonzero, R, triangle, second, third)))
							wiresOn := b.Have(
								"so the triangle of wires lies on the triangle",
								"site_tensor_on(R, "+
									"    {x, y, z}, "+
									"    site_product(R, "+
									"        site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)), "+
									"        site_product(R, "+
									"            site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"            site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))))",
								By(commutative, firstOn, innerOn, site_tensor.ProductOn.At(R, triangle, first, inner)))
							wiresNonzero := b.Have(
								"and is nonzero",
								"site_nonzero(R, "+
									"    site_product(R, "+
									"        site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)), "+
									"        site_product(R, "+
									"            site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"            site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))))",
								By(
									domain,
									firstOn,
									innerOn,
									firstNonzero,
									innerNonzero,
									At(SiteProductNonzero, R, triangle, first, inner)))
							diagonalOn := b.Have(
								"the diagonal lies on the triangle",
								"site_tensor_on(R, {x, y, z}, site_diagonal(R, {x, y, z}, number_labels(2 ^ n * 2 ^ n)))",
								By(
									commutative,
									finiteTriangle,
									diagonalAlphabet[0],
									set_order.SubsetRefl.At(triangle),
									site_tensor.DiagonalOn.At(R, triangle, triangle, diagonalLabels)))
							diagonalNonzero := b.Have(
								"and is nonzero",
								"site_nonzero(R, site_diagonal(R, {x, y, z}, number_labels(2 ^ n * 2 ^ n)))",
								By(
									oneNotZero,
									diagonalAlphabetNonempty,
									site_tensor.DiagonalNonzero.At(R, triangle, diagonalLabels)))
							spectralOrder := b.Have(
								"every spectral point on the triangle values the diagonal at most the triangle of wires",
								Statement{
									Binders:    "∀φ:(site_tensor(A, B) → real).",
									Hypotheses: []string{"asymptotic_spectrum(R, {x, y, z}, φ)"},
									Conclusion: "φ(site_diagonal(R, {x, y, z}, number_labels(2 ^ n * 2 ^ n))) ≤ " +
										"φ(site_product(R, " +
										"        site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)), " +
										"        site_product(R, " +
										"            site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), " +
										"            site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))))",
								},
								Derive(func(c *Argument) {
									φ := c.FixAs[Fun[SiteTensor[A, B], Real]]("φ")
									spectral := c.Assume()
									c.Show(
										"the triangle degenerates to the diagonal at size 2ⁿ",
										By(
											fieldRing,
											xyDistinct,
											yzDistinct,
											zxDistinct,
											sizePositive,
											spectral,
											At(TriangleDegeneration, R, x, y, z, φ, size)))
								}))
							comparison := b.Have(
								"so the diagonal costs at most the triangle of wires",
								"H(site_diagonal(R, {x, y, z}, number_labels(2 ^ n * 2 ^ n))) ≤ "+
									"H(site_product(R, "+
									"        site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)), "+
									"        site_product(R, "+
									"            site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"            site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))))",
								By(
									commutative,
									prices,
									finiteTriangle,
									triangleInM,
									twoInTriangle,
									diagonalOn,
									wiresOn,
									diagonalNonzero,
									wiresNonzero,
									spectralOrder,
									At(PriceFromSpectralOrder, R, M, triangle, H, diagonal, wires)))
							innerPrice := b.Have(
								"prices add over the product of the last two wires",
								"H(site_product(R, "+
									"        site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"        site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))) = "+
									"H(site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n))) + "+
									"H(site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n)))",
								By(
									domain,
									prices,
									triangleInM,
									twoInM,
									secondOn,
									thirdOn,
									secondNonzero,
									thirdNonzero,
									spectral_prices.PriceProduct.At(R, M, H, triangle, second, third)))
							wiresPrice := b.Have(
								"and over the triangle of wires",
								"H(site_product(R, "+
									"        site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)), "+
									"        site_product(R, "+
									"            site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"            site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n))))) = "+
									"H(site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n))) + "+
									"H(site_product(R, "+
									"        site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"        site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n))))",
								By(
									domain,
									prices,
									triangleInM,
									twoInM,
									firstOn,
									innerOn,
									firstNonzero,
									innerNonzero,
									spectral_prices.PriceProduct.At(R, M, H, triangle, first, inner)))
							diagonalPrice := b.Have(
								"the diagonal costs the bit price, in units of log 2, times log(2ⁿ·2ⁿ)",
								"H(site_diagonal(R, {x, y, z}, number_labels(2 ^ n * 2 ^ n))) = "+
									"price_diversity(R, H, {x, y, z}) * log(&(2 ^ n * 2 ^ n)) / log(&2)",
								By(
									commutative,
									prices,
									finiteTriangle,
									triangleInM,
									twoInM,
									diagonalAlphabet[0],
									diagonalAlphabetNonempty,
									diagonalAlphabet[1],
									spectral_prices.PriceDiagonal.At(R, M, H, triangle, diagonalLabels)))
							logTwo := b.Have(
								"log 2 is positive",
								"&0 < log(&2)",
								By(real_exp_log.LogPos.At(b.TermAs[Real]("&2"))))
							perimeterPrice := b.Have(
								"the triangle of wires costs the perimeter, in units of log 2, times log(2·2ⁿ)",
								"H(site_product(R, "+
									"        site_diagonal(R, {x, y}, number_labels(2 * 2 ^ n)), "+
									"        site_product(R, "+
									"            site_diagonal(R, {y, z}, number_labels(2 * 2 ^ n)), "+
									"            site_diagonal(R, {z, x}, number_labels(2 * 2 ^ n))))) = "+
									"(price_distance(R, H, x, y) + price_distance(R, H, y, z) + price_distance(R, H, z, x)) * "+
									"log(&(2 * 2 ^ n)) / "+
									"log(&2)",
								ByArith(innerPrice, wiresPrice, firstPrice, secondPrice, thirdPrice, logTwo))
							scaled := b.Have(
								"so the comparison reads, in units of log 2,",
								"price_diversity(R, H, {x, y, z}) * log(&(2 ^ n * 2 ^ n)) / log(&2) ≤ "+
									"(price_distance(R, H, x, y) + price_distance(R, H, y, z) + price_distance(R, H, z, x)) * "+
									"log(&(2 * 2 ^ n)) / "+
									"log(&2)",
								ByArith(diagonalPrice, perimeterPrice, comparison))
							b.Show(
								"which is n·2d ≤ (n + 1)·p",
								By(
									scaled,
									At(
										logarithmicDimensions,
										b.TermAs[Real]("price_diversity(R, H, {x, y, z})"),
										b.TermAs[Real](
											"price_distance(R, H, x, y) + price_distance(R, H, y, z) + price_distance(R, H, z, x)"),
										n)))
						}))
					arg.Show(
						"as n grows the extra copy of the perimeter becomes negligible",
						By(
							finiteBound,
							At(
								ShiftedMultiplesBound,
								arg.TermAs[Real]("&2 * price_diversity(R, H, {x, y, z})"),
								arg.TermAs[Real](
									"price_distance(R, H, x, y) + price_distance(R, H, y, z) + price_distance(R, H, z, x)"))))
				})
		}),
})}
