// geom_price.go — a geometric price over a field is a tensor functional of
// the field with the trivial valuation.

package cone_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/cut_rank"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// GeomPriceFunctional — a geometric price over a field is a tensor functional of the field with the
// trivial valuation. In units of log 2 it is a spectral price on the plane, so it adds on products
// and falls under restrictions. On a set S of two or more sites a spectral point on S is two to the
// bit price over the diversity of S, which the binary diagonal shows to be the width of S; the point
// adds on direct sums, so the price is the soft maximum at the width. On one site a nonzero tensor
// and the unit restrict to each other and cost nothing, so the width of the site is zero and the
// soft maximum there is the maximum of zeros; a nonzero scalar is such a tensor.
var GeomPriceFunctional = geomPriceFunctionalThm{family.Add(registry.ProofEntry{
	Name: "GeomPriceFunctional",
	Key:  "prop_894550c31dad4ca2",
	Reading: "A geometric price over a field is a tensor " +
		"functional of the field with the trivial valuation.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀H:(site_tensor(A, num → real) → real).",
		Hypotheses: []string{
			"field_on(K)",
			"geom_price(field_ring(K), H)",
		},
		Conclusion: "tensor_functional(K, λz:A. &0, H)",
		Abbrev: Abbrev{
			{Name: "bitPrice", Text: "λT:site_tensor(A, num → real). H(T) / log(&2)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		H *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		isField, geometric Fact,
	) {
		ring := field.RingOn.Read(isField)
		domain := field.FieldIntegralDomain.Read(isField)
		parts := a.Conjuncts(
			a.Unfolded(geometric, tensor_mean_width.GeomPriceDef),
			"the ring is a field's",
			"H in units of log 2 is a spectral price on the plane",
			"H prices the binary diagonal on a finite set of the plane at its width times log 2")
		spectral, diagonalPrice := parts[1], parts[2]
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		plane := a.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
		bitPrice := a.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("«bitPrice»")
		unit := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_unit(field_ring(K))")
		two := a.TermAs[Real]("&2")
		binary := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
		origin := a.TermAs[Fun[Nat, Real]]("λk:num. &0")
		axis := a.TermAs[Fun[Nat, Real]]("λk:num. COND(k = 0, &1, &0)")

		logTwo := a.Have(
			"2 exceeds 1, so its log is positive",
			"&0 < log(&2)",
			By(real_exp_log.LogPos.At(two)))
		binaryCount := site_tensor.NumberLabelsCard.At(a.TermAs[Nat]("2"))
		binaryNonempty := a.Have(
			"there are binary labels",
			"number_labels(2) ≠ ∅",
			ByArith(binaryCount, cardinality.CardEqZero.At(binary)))
		originPlane := a.Have(
			"the origin lies in the plane",
			"(λk:num. &0) ∈ vec_plane",
			Simp(Fwd(euclidean.VecPlaneDef), Fwd(vec_space.VecDef)),
			BySets())
		padded := a.Have(
			"from the index two on the first axis point is zero",
			"∀i:num. 2 ≤ i ⇒ COND(i = 0, &1, &0) = &0",
			ByArith())
		axisPlane := a.Have(
			"so it lies in the plane",
			"(λk:num. COND(k = 0, &1, &0)) ∈ vec_plane",
			Simp(Fwd(euclidean.VecPlaneDef), Fwd(vec_space.VecDef)),
			BySets(padded))
		apart := a.Have(
			"the two points differ at the index zero",
			"(λk:num. &0) ≠ (λk:num. COND(k = 0, &1, &0))",
			Derive(func(b *Argument) {
				equal := b.SupposeNot()
				atZero := b.Have(
					"equal points agree at the index zero",
					"&0 = COND(0 = 0, &1, &0)",
					By(equal))
				b.Show(
					"but there one is zero and the other one",
					ByArith(atZero))
			}))
		planePoints := a.Have(
			"so the plane has two distinct points, which the laws of spectral prices cited below ask of it",
			"∃a b:(num → real). a ∈ vec_plane ∧ b ∈ vec_plane ∧ a ≠ b",
			Derive(func(b *Argument) {
				b.Take(origin)
				b.Take(axis)
				b.Show(
					"the origin and the first axis point",
					By(originPlane, axisPlane, apart))
			}))

		oneSite := a.Have(
			"on a single site of the plane a nonzero tensor "+
				"costs nothing: it and the unit restrict to each other",
			Statement{
				Binders: "∀s:(num → real). ∀T:site_tensor(A, num → real).",
				Hypotheses: []string{
					"s ∈ vec_plane",
					"site_tensor_on(field_ring(K), {s}, T)",
					"site_nonzero(field_ring(K), T)",
				},
				Conclusion: "H(T) = &0",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				T := b.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
				given := b.Conjuncts(
					b.Assume(),
					"s lies in the plane",
					"T is a tensor at s",
					"T is nonzero")
				site := b.TermAs[Set[Fun[Nat, Real]]]("{s}")
				count := b.TermAs[Nat]("card(indexed_functions({s}, λt:num → real. λk:num. 0, T.labels))")
				words := b.TermAs[Set[Fun[Nat, Nat]]](
					"number_labels(card(indexed_functions({s}, λt:num → real. λk:num. 0, T.labels)))")
				wordDiagonal := b.TermAs[SiteTensor[A, Fun[Nat, Real]]](
					"site_diagonal(field_ring(K), " +
						"    {s}, " +
						"    number_labels(card(indexed_functions({s}, λt:num → real. λk:num. 0, T.labels))))")
				nonempty := b.Have(
					"a single site is a nonempty set",
					"{s} ≠ ∅",
					By(set_algebra.InsertNotEmpty.At(b.TermAs[Set[Fun[Nat, Real]]]("∅"), s)))
				unitBelow := b.Have(
					"the unit is a restriction of the nonzero tensor T",
					"site_restriction(field_ring(K), {s}, site_unit(field_ring(K)), T)",
					By(nonempty, given[1], given[2], cut_rank.UnitRestrictsFromNonzero.Read(isField).At(site, T)))
				unitAbove := b.Have(
					"T restricts from the diagonal counting its words, which on one site is a restriction of the unit",
					"site_restriction(field_ring(K), {s}, T, site_unit(field_ring(K)))",
					By(
						nonempty,
						given[1],
						site_tensor.RestrictsFromWordDiagonal.Read(ring).At(site, T),
						site_tensor.NumberLabelsCard.At(count),
						finite_spectral_geometry.OneSiteDiagonalRestricts.Read(ring).At(s, words),
						site_tensor.RestrictionTrans.At(F, site, T, wordDiagonal, unit)))
				unitNonzero := b.Have(
					"so the unit is nonzero",
					"site_nonzero(field_ring(K), site_unit⟨A:A, B:num → real⟩(field_ring(K)))",
					By(unitAbove, given[2], site_tensor.RestrictionNonzero.Read(ring).At(site, T, unit)))
				inPlane := b.Have(
					"the site lies in the plane",
					"{s} ⊆ vec_plane",
					By(given[0], set_order.SingSubset.At(plane, s)))
				b.Show(
					"restricting each other, T and the unit have one price, and the unit's is zero",
					ByArith(
						planePoints,
						inPlane,
						spectral,
						unitBelow,
						unitAbove,
						given[2],
						unitNonzero,
						logTwo,
						spectral_prices.PriceMutualRestriction.Read(ring).At(plane, bitPrice, site, T, unit),
						spectral_prices.PriceUnit.Read(ring).At(plane, bitPrice)))
			}))

		scalars := a.Have(
			"a nonzero scalar is a nonzero tensor at the origin, so it costs nothing",
			"∀c:A. c ∈ K.carrier ∧ c ≠ K.zero ⇒ H(site_scalar(field_ring(K), c)) = &0",
			Derive(func(b *Argument) {
				b.FixAs[A]("c")
				given := b.Conjuncts(
					b.Assume(),
					"c lies in K",
					"c is not zero")
				zeroWord := b.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:num → real. λk:num. 0")
				oneLabel := b.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Bool]]("λs:num → real. {λk:num. 0}")
				scalar := b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scalar(field_ring(K), c)")
				choice := b.Have(
					"the scalar has one choice of labels, the zero label at every site",
					"(λs:num → real. λk:num. 0) ∈ "+
						"indexed_functions({λk:num. &0}, λs:num → real. λk:num. 0, λs:num → real. {λk:num. 0})",
					BySets(indexed_functions.IndexedFunctionsDef.Inst(
						TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindI[Fun[Nat, Real]]()).At(
						b.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0}"),
						zeroWord,
						oneLabel)))
				scalarOn := b.Have(
					"so it is a tensor at the origin, its coefficients c and zero lying in K",
					"site_tensor_on(field_ring(K), {λk:num. &0}, site_scalar(field_ring(K), c))",
					Unfold(site_tensor.SiteTensorOnDef),
					By(
						given[0],
						choice,
						comm_ring.ZeroIn.Read(ring),
						finite_set.FiniteSing.At(origin),
						finite_set.FiniteSing.At(b.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
				coefficient := b.Have(
					"its coefficient at that choice is c",
					"site_scalar⟨A:A, B:num → real⟩(field_ring(K), c).coeff(λs:num → real. λk:num. 0) = c",
					Simp(Fwd(SiteScalarDef), Fwd(site_tensor.SiteCoeffDef)),
					Basic())
				scalarNonzero := b.Have(
					"which is not zero",
					"site_nonzero(field_ring(K), site_scalar⟨A:A, B:num → real⟩(field_ring(K), c))",
					Unfold(site_tensor.SiteNonzeroDef),
					Derive(func(d *Argument) {
						d.Take(zeroWord)
						d.Show(
							"the coefficient at the zero word",
							By(given[1], coefficient))
					}))
				b.Show(
					"a nonzero tensor at one site",
					By(oneSite.At(origin, scalar), originPlane, scalarOn, scalarNonzero))
			}))

		laws := a.Have(
			"on a nonempty set S of the plane H adds on products, falls under "+
				"restrictions and is the soft maximum at the width on direct sums",
			Statement{
				Binders: "∀S:set(num → real). ∀T U:site_tensor(A, num → real).",
				Hypotheses: []string{
					"S ⊆ vec_plane",
					"S ≠ ∅",
					"site_tensor_on(field_ring(K), S, T)",
					"site_nonzero(field_ring(K), T)",
					"site_tensor_on(field_ring(K), S, U)",
					"site_nonzero(field_ring(K), U)",
				},
				Conclusion: "H(site_product(field_ring(K), T, U)) = H(T) + H(U) ∧ " +
					"(simultaneous_restriction(K, λz:A. &0, S, {0}, λe:num. T, λe:num. U) ⇒ H(T) ≤ H(U)) ∧ " +
					"H(site_direct_sum(field_ring(K), S, T, U)) = local_tensor_soft(plane_width(S), H(T), H(U))",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[Fun[Nat, Real]]]("S")
				T := b.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
				U := b.FixAs[SiteTensor[A, Fun[Nat, Real]]]("U")
				given := b.Conjuncts(
					b.Assume(),
					"S lies in the plane",
					"S is nonempty",
					"T is a tensor on S",
					"T is nonzero",
					"U is a tensor on S",
					"U is nonzero")
				inPlane, nonempty, onT, nonzeroT, onU, nonzeroU :=
					given[0], given[1], given[2], given[3], given[4], given[5]
				b.Show(
					"the three laws",
					SplitConjAll(
						Case(
							"spectral prices add on products",
							ByArith(
								planePoints,
								inPlane,
								onT,
								nonzeroT,
								onU,
								nonzeroU,
								spectral,
								logTwo,
								spectral_prices.PriceProduct.Read(domain).At(plane, bitPrice, S, T, U))),
						Case(
							"an integral restriction for the trivial valuation is "+
								"a restriction over K, under which spectral prices fall",
							Derive(func(c *Argument) {
								restricted := c.Assume()
								c.Show(
									"a restriction over K",
									ByArith(
										planePoints,
										inPlane,
										nonzeroT,
										spectral,
										logTwo,
										At(SimultaneousRestrictionOverField, K, a.TermAs[Fun[A, Real]]("λz:A. &0"), S, T, U),
										restricted,
										spectral_prices.PriceRestriction.Read(ring).At(plane, bitPrice, S, T, U)))
							})),
						Case(
							"on the direct sum H is the soft maximum at the width of S",
							Derive(func(c *Argument) {
								sum := c.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_direct_sum(field_ring(K), S, T, U)")
								sumOn := c.Have(
									"the direct sum is a nonzero tensor on S, T being a restriction of it",
									"site_tensor_on(field_ring(K), S, site_direct_sum(field_ring(K), S, T, U)) ∧ "+
										"site_nonzero(field_ring(K), site_direct_sum(field_ring(K), S, T, U))",
									By(
										onT,
										nonzeroT,
										onU,
										site_tensor.DirectSumOn.Read(ring).At(S, T, U),
										tensor_restriction.LeftSummandRestricts.Read(ring).At(S, T, U),
										site_tensor.RestrictionNonzero.Read(ring).At(S, T, sum)))
								finiteS := c.Have(
									"S is finite",
									"finite(S)",
									By(onT, site_tensor.OnFinite.At(F, S, T)))
								c.Cases(c.TermAs[Bool]("∃a b:(num → real). a ∈ S ∧ b ∈ S ∧ a ≠ b"))
								c.When(
									"S has two distinct sites: a spectral point on S is the exponential of H over the width",
									func(d *Argument, twoSites Fact) {
										φ, point := d.ObtainAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]](
											"a spectral point on S is two to the bit price over the diversity of S",
											"∃φ:(site_tensor(A, num → real) → real). "+
												"    asymptotic_spectrum(field_ring(K), S, φ) ∧ "+
												"    (∀X:site_tensor(A, num → real). "+
												"        site_tensor_on(field_ring(K), S, X) ∧ site_nonzero(field_ring(K), X) ⇒ "+
												"        φ(X) = real_rpow(&2, H(X) / log(&2) / price_diversity(field_ring(K), «bitPrice», S)))",
											By(finiteS, twoSites, inPlane, spectral, spectral_prices.SpectralPricesDef.At(F, plane, bitPrice)))
										reading := d.Conjuncts(
											point,
											"φ is a spectral point on S",
											"φ reads the bit price")
										positive := d.Have(
											"the diversity of S is positive",
											"&0 < price_diversity(field_ring(K), «bitPrice», S)",
											By(
												finiteS,
												twoSites,
												inPlane,
												spectral,
												spectral_prices.PriceDiversityPositive.Read(ring).At(plane, bitPrice, S)))
										width := d.Have(
											"the binary diagonal costs the diversity of S in bitPrice "+
												"and the width of S in units of log 2, so the two agree",
											"price_diversity(field_ring(K), «bitPrice», S) = plane_width(S)",
											ByArith(
												finiteS,
												nonempty,
												inPlane,
												planePoints,
												spectral,
												binaryCount,
												binaryNonempty,
												logTwo,
												diagonalPrice.At(S),
												spectral_prices.PriceDiagonal.Read(ring).At(plane, bitPrice, S, binary)))
										exponential := d.Have(
											"so φ is the exponential of H over the width of S",
											Statement{
												Binders: "∀X:site_tensor(A, num → real).",
												Hypotheses: []string{
													"site_tensor_on(field_ring(K), S, X)",
													"site_nonzero(field_ring(K), X)",
												},
												Conclusion: "exp(H(X) / plane_width(S)) = φ(X)",
											},
											Derive(func(e *Argument) {
												X := e.FixAs[SiteTensor[A, Fun[Nat, Real]]]("X")
												onX := e.Assume()
												power := e.TermAs[Real]("H(X) / log(&2) / price_diversity(field_ring(K), «bitPrice», S)")
												exponent := e.Have(
													"the power of 2 times log 2 is H over the width",
													"H(X) / log(&2) / price_diversity(field_ring(K), «bitPrice», S) * log(&2) = H(X) / plane_width(S)",
													ByArith(width, positive, logTwo))
												e.Show(
													"a power of 2 is the exponential of the power times log 2",
													By(onX, reading[1].At(X), exponent, real_rpow.RpowExp.At(two, power)))
											}))
										logSum := d.Have(
											"φ adds on the direct sum, so the log of the sum of "+
												"the exponentials is H at the direct sum over the width",
											"log(exp(H(T) / plane_width(S)) + exp(H(U) / plane_width(S))) = "+
												"H(site_direct_sum(field_ring(K), S, T, U)) / plane_width(S)",
											By(
												onT,
												nonzeroT,
												onU,
												nonzeroU,
												sumOn,
												reading[0],
												exponential.At(T),
												exponential.At(U),
												exponential.At(sum),
												asymptotic_spectrum.SpectralDirectSum.At(F, S, φ, T, U),
												real_exp_log.LogExp.At(
													d.TermAs[Real]("H(site_direct_sum(field_ring(K), S, T, U)) / plane_width(S)"))))
										d.Show(
											"at a positive width the soft maximum is the width times that log",
											Simp(Fwd(tensor_local_price.LocalTensorSoftDef)),
											ByArith(logSum, width, positive))
									})
								c.Otherwise(
									"S is one site: T, U, their direct sum and the binary "+
										"diagonal there cost nothing, so the width of S is zero",
									func(d *Argument, oneOnly Fact) {
										s, member := d.ObtainAs[Fun[Nat, Real]](
											"S has a site",
											"∃s:(num → real). s ∈ S",
											BySets(nonempty))
										alone := d.Have(
											"having no two distinct sites, S is that site alone",
											"S = {s}",
											BySets(oneOnly, member))
										sPlane := d.Have(
											"the site lies in the plane",
											"s ∈ vec_plane",
											BySets(member, inPlane))
										diagonal := d.TermAs[SiteTensor[A, Fun[Nat, Real]]](
											"site_diagonal(field_ring(K), S, number_labels(2))")
										diagonalOn := d.Have(
											"the binary diagonal is a nonzero tensor on S",
											"site_tensor_on(field_ring(K), S, site_diagonal(field_ring(K), S, number_labels(2))) ∧ "+
												"site_nonzero(field_ring(K), site_diagonal(field_ring(K), S, number_labels(2)))",
											By(
												finiteS,
												binaryNonempty,
												field.OneNotZeroOn.Read(isField),
												site_tensor.NumberedDiagonalOn.Read(ring).At(S, a.TermAs[Nat]("2")),
												site_tensor.DiagonalNonzero.At(F, S, binary)))
										zeros := d.Have(
											"each of them is a nonzero tensor at the one site",
											"H(T) = &0 ∧ "+
												"H(U) = &0 ∧ "+
												"H(site_direct_sum(field_ring(K), S, T, U)) = &0 ∧ "+
												"H(site_diagonal(field_ring(K), S, number_labels(2))) = &0",
											By(
												alone,
												sPlane,
												onT,
												nonzeroT,
												onU,
												nonzeroU,
												sumOn,
												diagonalOn,
												oneSite.At(s, T),
												oneSite.At(s, U),
												oneSite.At(s, sum),
												oneSite.At(s, diagonal)))
										d.Show(
											"the width of S is zero, and at width zero the soft maximum is the maximum, zero",
											Simp(Fwd(tensor_local_price.LocalTensorSoftDef)),
											ByArith(zeros, finiteS, nonempty, inPlane, logTwo, diagonalPrice.At(S)))
									})
							}))))
			}))

		a.Show(
			"K is a field, the trivial valuation is additive and "+
				"ultrametric, and H has the laws of a tensor functional",
			Unfold(TensorFunctionalDef),
			SplitConjAll(
				Case(
					"K is a field",
					By(isField)),
				Case(
					"zero is additive and ultrametric",
					ByArith()),
				Case(
					"H is zero on nonzero scalars",
					By(scalars)),
				Case(
					"the laws on a nonempty set of the plane",
					By(laws))))
	}),
})}
