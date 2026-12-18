package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ScalarExtension — every spectral point of a field on finitely many sites, at
// least two, extends along a field embedding into an algebraically closed field,
// keeping the price of every tensor whose coefficients are carried across. The
// normalized pullback along the embedding maps the compact normalized spectrum of
// the big field continuously, so its image is compact. A point outside the image
// is separated from it by two tensors, which gives a strict spectral comparison
// of their lifts over the big field, hence a restriction of large powers there.
// Over the image of the base field, which a transported spectral point prices as
// the base field does, that restriction descends to a finite extension whose
// degree large powers absorb, and the comparison of the powers is contradicted.
var ScalarExtension = scalarExtensionThm{family.Add(registry.ProofEntry{
	Name: "ScalarExtension",
	Key:  "prop_b7cec27c31ae82d9",
	Reading: "Every spectral point on fixed finite sites extends along " +
		"a field embedding into an algebraically closed field, preserving " +
		"the price of every tensor transported coefficient by coefficient.",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀F:field_ops(C). " +
			"∀i:(A → C). " +
			"∀f:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"∃F:field_ops(A). field_on(F) ∧ R = field_ring(F)",
			"finite(J)",
			"2 ≤ card(J)",
			"algebraically_closed_field_on(F)",
			"ring_homomorphism(R, field_ring(F), i)",
			"injective_on(R.carrier, i)",
			"asymptotic_spectrum(R, J, f)",
		},
		Conclusion: "∃g:(site_tensor(C, B) → real). " +
			"    asymptotic_spectrum(field_ring(F), J, g) ∧ " +
			"    (∀T:site_tensor(A, B). " +
			"        site_tensor_on(R, J, T) ⇒ " +
			"        g(site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))) = f(T))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			reflect := proveScalarReflection(ctx)
			transport := proveScalarImageTransport(ctx)
			return ctx.Theorem(headline,
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					J *Expr[Set[B]],
					F *Expr[FieldOps[C]],
					i *Arrow[A, C],
					f *Arrow[SiteTensor[A, B], Real],
					baseIsField, finiteJ, twoSites, closed, hom, injective, spectrum Fact,
				) {
					baseField, baseFieldParts := a.UnpackAs[FieldOps[A]](baseIsField, "baseField")
					base := a.Conjuncts(
						baseFieldParts,
						"the base field is a field",
						"R is its ring")
					isField, ringOfField := base[0], base[1]
					extensionField := a.Have(
						"an algebraically closed field is a field",
						"field_on(F)",
						By(closed, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(F)))
					sourceRing := ring_homomorphism.Source.Read(hom)
					targetRing := ring_homomorphism.Target.Read(hom)
					extensionRing := a.TermAs[RingOps[C]]("field_ring(F)")
					nonempty := a.Have(
						"there are at least two sites, so J is nonempty",
						"J ≠ ∅",
						ByArith(Normalized, finiteJ, twoSites, cardinality.CardEqZero.At(J)))
					p, padded := a.LetAs[Fun[SiteTensor[A, B], Real]](
						"p", "λT:site_tensor(A, B). COND(site_tensor_on(R, J, T), f(T), &0)")
					image, imageDef := a.LetAs[Set[Fun[SiteTensor[A, B], Real]]](
						"Kimg", "image(«Pull»(R, J, i), compact_spectrum(field_ring(F), J))")
					pullback := a.TermAs[Fun2[Fun[SiteTensor[C, B], Real], SiteTensor[A, B], Real]](
						"λg:(site_tensor(C, B) → real). λT:site_tensor(A, B). «Pull»(R, J, i, g, T)")
					normalizedPoint := a.Have(
						"padding f by zero gives a normalized point p",
						"p ∈ compact_spectrum(R, J)",
						By(padded, sourceRing, finiteJ, spectrum, ZeroPaddedSpectrum.At(R, J, f)))
					continuousPullback := a.Have(
						"the normalized pullback along i is continuous",
						"continuous_map(spectrum_topology(field_ring(F), J), "+
							"    spectrum_topology(R, J), "+
							"    λg:(site_tensor(C, B) → real). λT:site_tensor(A, B). «Pull»(R, J, i, g, T))",
						By(finiteJ, nonempty, hom, ScalarPullbackContinuous.At(R, extensionRing, J, i)))
					compactExtension := a.Have(
						"the normalized spectrum of the extension is compact",
						"compact_in(spectrum_topology(field_ring(F), J), compact_spectrum(field_ring(F), J))",
						By(targetRing, finiteJ, nonempty, NormalizedSpectrumSpace.At(extensionRing, J)))
					compactImage := a.Have(
						"so its image under the pullback is compact",
						"compact_in(spectrum_topology(R, J), Kimg)",
						By(
							imageDef,
							continuousPullback,
							compactExtension,
							continuous.ImageCompact.At(
								a.TermAs[Set[Set[Fun[SiteTensor[C, B], Real]]]]("spectrum_topology(field_ring(F), J)"),
								a.TermAs[Set[Set[Fun[SiteTensor[A, B], Real]]]]("spectrum_topology(R, J)"),
								pullback,
								a.TermAs[Set[Fun[SiteTensor[C, B], Real]]]("compact_spectrum(field_ring(F), J)"))))
					a.Cases(a.TermAs[Bool]("p ∈ Kimg"))
					a.When(
						"p is the pullback of a normalized point of the extension, which extends f",
						func(b *Argument, inImage Fact) {
							preimage := b.Have(
								"choose a normalized point g of the extension whose pullback is p",
								"∃g:(site_tensor(C, B) → real). "+
									"    g ∈ compact_spectrum(field_ring(F), J) ∧ p = λT:site_tensor(A, B). «Pull»(R, J, i, g, T)",
								BySets(Normalized, inImage, imageDef))
							g, gParts := b.UnpackAs[Fun[SiteTensor[C, B], Real]](preimage, "g")
							parts := b.Conjuncts(
								gParts,
								"g is a normalized point of the extension",
								"its pullback is p")
							normal, pulledBack := parts[0], parts[1]
							b.Show(
								"g extends f",
								Witness(g),
								SplitConj(
									Case(
										"a normalized point is a spectral point",
										BySets(Normalized, normal, CompactSpectrumDef.At(extensionRing, J))),
									Case(
										"at the lift of a tensor on J, g takes the value of p, which is f",
										Derive(func(c *Argument) {
											c.FixAs[SiteTensor[A, B]]("T")
											onT := c.Assume()
											c.Show(
												"p is f on the tensors on J",
												By(padded, pulledBack, onT))
										}))))
						})
					a.Otherwise(
						"a point outside the compact image would force a restriction its prices contradict",
						func(b *Argument, outside Fact) {
							T, U, separation := b.Obtain2As[SiteTensor[A, B], SiteTensor[A, B]](
								"separate p from the compact image by two tensors on J",
								"∃T U:site_tensor(A, B). "+
									"    site_tensor_on(R, J, T) ∧ "+
									"    site_tensor_on(R, J, U) ∧ "+
									"    (∀x:(site_tensor(A, B) → real). x ∈ compact_spectrum(R, J) ⇒ &0 < x(T) ∧ &0 < x(U)) ∧ "+
									"    p(U) < p(T) ∧ "+
									"    (∀x:(site_tensor(A, B) → real). x ∈ Kimg ⇒ x(T) < x(U))",
								By(
									sourceRing,
									finiteJ,
									nonempty,
									outside,
									normalizedPoint,
									compactImage,
									TensorPairSeparatesCompact.At(R, J, image, p)),
								Named("T", "U"))
							separated := b.Conjuncts(
								separation,
								"T is a tensor on J",
								"U is a tensor on J",
								"every normalized point is positive at T and at U",
								"p is larger at T than at U",
								"every point of the image is smaller at T than at U")
							onT, onU, positive, pOrder, imageOrder :=
								separated[0], separated[1], separated[2], separated[3], separated[4]
							liftT := b.TermAs[SiteTensor[C, B]]("«Lift»(i, T)")
							liftU := b.TermAs[SiteTensor[C, B]]("«Lift»(i, U)")
							liftedT := b.Have(
								"the lift of T is a tensor of the extension on J",
								"site_tensor_on(field_ring(F), J, «Lift»(i, T))",
								By(hom, onT, site_tensor.ScalarLiftOn.At(R, extensionRing, J, i, T)))
							liftedU := b.Have(
								"the lift of U is a tensor of the extension on J",
								"site_tensor_on(field_ring(F), J, «Lift»(i, U))",
								By(hom, onU, site_tensor.ScalarLiftOn.At(R, extensionRing, J, i, U)))
							extensionOrder := b.Have(
								"every normalized point of the extension is smaller at the lift of T than at the lift of U",
								Statement{
									Binders: "∀g:(site_tensor(C, B) → real).",
									Hypotheses: []string{
										"g ∈ compact_spectrum(field_ring(F), J)",
									},
									Conclusion: "g(«Lift»(i, T)) < g(«Lift»(i, U))",
								},
								Derive(func(c *Argument) {
									c.FixAs[Fun[SiteTensor[C, B], Real]]("g")
									normal := c.Assume()
									pulled := c.TermAs[Fun[SiteTensor[A, B], Real]]("λX:site_tensor(A, B). «Pull»(R, J, i, g, X)")
									inImage := c.Have(
										"the pullback of g is a point of the image",
										"(λX:site_tensor(A, B). «Pull»(R, J, i, g, X)) ∈ Kimg",
										BySets(
											Normalized,
											normal,
											imageDef,
											At(
												set_basic.InImage.Inst(
													TypeBinder.BindA[Fun[SiteTensor[C, B], Real]](),
													TypeBinder.BindB[Fun[SiteTensor[A, B], Real]]()),
												pullback,
												c.TermAs[Set[Fun[SiteTensor[C, B], Real]]]("compact_spectrum(field_ring(F), J)"),
												pulled)))
									c.Show(
										"the image order at the pullback of g reads g at the lifts",
										By(imageOrder.At(pulled), inImage, onT, onU))
								}))
							extensionIsField := b.Have(
								"the extension's ring is the ring of a field",
								"∃G:field_on(C). field_ring(F) = field_ring(G)",
								By(extensionField))
							N, threshold := b.ObtainAs[Nat](
								"by spectral comparison over the extension, large powers of the lift of T restrict to those of U",
								"∃N:num. ∀n:num. "+
									"    N ≤ n ⇒ "+
									"    site_restriction(field_ring(F), "+
									"        J, "+
									"        site_power(field_ring(F), «Lift»(i, T), n), "+
									"        site_power(field_ring(F), «Lift»(i, U), n))",
								By(
									extensionIsField,
									finiteJ,
									twoSites,
									liftedT,
									liftedU,
									extensionOrder,
									SpectralComparison.At(extensionRing, J, liftT, liftU)),
								Named("N"))
							exponent := b.TermAs[Nat]("suc(N)")
							extensionRestriction := b.Have(
								"in particular the powers at the positive exponent suc(N) restrict",
								"site_restriction(field_ring(F), "+
									"    J, "+
									"    site_power(field_ring(F), «Lift»(i, T), suc(N)), "+
									"    site_power(field_ring(F), «Lift»(i, U), suc(N)))",
								ByArith(Normalized, threshold.At(exponent)))
							fOrder := b.Have(
								"f is smaller at U than at T",
								"f(U) < f(T)",
								By(onT, onU, padded, pOrder))
							fPositive := b.Have(
								"f is positive at U",
								"&0 < f(U)",
								By(onU, padded, normalizedPoint, positive.At(p)))
							K, KDef := b.LetAs[Set[C]]("K", "image(i, R.carrier)")
							overBaseField := b.Have(
								"the hypotheses on i and f, read over the base field",
								"ring_homomorphism(field_ring(baseField), field_ring(F), i) ∧ "+
									"injective_on(field_ring(baseField).carrier, i) ∧ "+
									"asymptotic_spectrum(field_ring(baseField), J, f) ∧ "+
									"K = image(i, field_ring(baseField).carrier)",
								By(Normalized, ringOfField, hom, injective, spectrum, KDef))
							transported := b.Have(
								"f transports to a spectral point of the image subfield K of the base field",
								"subfield(F, K) ∧ "+
									"ring_homomorphism(R, restrict_ring(field_ring(F), K), i) ∧ "+
									"(∃q:(site_tensor(C, B) → real). "+
									"    asymptotic_spectrum(restrict_ring(field_ring(F), K), J, q) ∧ "+
									"    (∀T:site_tensor(A, B). site_tensor_on(R, J, T) ⇒ q(«Lift»(i, T)) = f(T)))",
								By(
									Normalized,
									isField,
									extensionField,
									ringOfField,
									overBaseField,
									At(
										ctx.AtTypeVars(transport, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
										baseField,
										F,
										J,
										i,
										f,
										K)))
							onImage := b.Conjuncts(
								transported,
								"K is a subfield of F",
								"i corestricts to K",
								"f transports to a spectral point of K")
							imageSubfield, homToImage := onImage[0], onImage[1]
							q, qParts := b.UnpackAs[Fun[SiteTensor[C, B], Real]](onImage[2], "q")
							qFacts := b.Conjuncts(
								qParts,
								"q is a spectral point of K",
								"q agrees with f on lifted tensors")
							imageSpectrum, agrees := qFacts[0], qFacts[1]
							imageRing := b.TermAs[RingOps[C]]("restrict_ring(field_ring(F), K)")
							imageComm := b.Have(
								"K is a commutative ring",
								"comm_ring_on(restrict_ring(field_ring(F), K))",
								By(extensionField, imageSubfield, field.SubfieldCommRing.At(F, K)))
							overImageT := b.Have(
								"the lift of T is a tensor over K",
								"site_tensor_on(restrict_ring(field_ring(F), K), J, «Lift»(i, T))",
								By(homToImage, onT, site_tensor.ScalarLiftOn.At(R, imageRing, J, i, T)))
							overImageU := b.Have(
								"the lift of U is a tensor over K",
								"site_tensor_on(restrict_ring(field_ring(F), K), J, «Lift»(i, U))",
								By(homToImage, onU, site_tensor.ScalarLiftOn.At(R, imageRing, J, i, U)))
							qT := b.Have(
								"q at the lift of T is f(T)",
								"q(«Lift»(i, T)) = f(T)",
								By(agrees.At(T), onT))
							qU := b.Have(
								"q at the lift of U is f(U)",
								"q(«Lift»(i, U)) = f(U)",
								By(agrees.At(U), onU))
							qOrder := b.Have(
								"so q is smaller at the lift of U than at the lift of T",
								"q(«Lift»(i, U)) < q(«Lift»(i, T))",
								By(qT, qU, fOrder))
							qPositive := b.Have(
								"and positive at the lift of U",
								"&0 < q(«Lift»(i, U))",
								By(qU, fPositive))
							powerT := b.Have(
								"the power of the lift of T is a tensor over K",
								"site_tensor_on(restrict_ring(field_ring(F), K), "+
									"    J, "+
									"    site_power(restrict_ring(field_ring(F), K), «Lift»(i, T), suc(N)))",
								By(
									imageComm,
									overImageT,
									site_tensor.PowerOn.At(imageRing, J, liftT, exponent),
									SitePowerDef.At(imageRing, liftT, exponent)))
							powerU := b.Have(
								"the power of the lift of U is a tensor over K",
								"site_tensor_on(restrict_ring(field_ring(F), K), "+
									"    J, "+
									"    site_power(restrict_ring(field_ring(F), K), «Lift»(i, U), suc(N)))",
								By(
									imageComm,
									overImageU,
									site_tensor.PowerOn.At(imageRing, J, liftU, exponent),
									SitePowerDef.At(imageRing, liftU, exponent)))
							valueT := b.Have(
								"q at the power is the power of q at the lift of T",
								"q(site_power(restrict_ring(field_ring(F), K), «Lift»(i, T), suc(N))) = q(«Lift»(i, T)) ^ suc(N)",
								By(imageComm, overImageT, imageSpectrum, SpectralPowerValue.At(imageRing, J, q, liftT, exponent)))
							valueU := b.Have(
								"q at the power is the power of q at the lift of U",
								"q(site_power(restrict_ring(field_ring(F), K), «Lift»(i, U), suc(N))) = q(«Lift»(i, U)) ^ suc(N)",
								By(imageComm, overImageU, imageSpectrum, SpectralPowerValue.At(imageRing, J, q, liftU, exponent)))
							strictPowers := b.Have(
								"a positive exponent keeps the strict order",
								"q(«Lift»(i, U)) ^ suc(N) < q(«Lift»(i, T)) ^ suc(N)",
								ByArith(
									Normalized,
									qOrder,
									qPositive,
									real_pow.PowMonoBaseStrict.At(
										b.TermAs[Real]("q(«Lift»(i, U))"),
										b.TermAs[Real]("q(«Lift»(i, T))"),
										exponent),
									peano.SucNotZero.At(N)))
							positivePower := b.Have(
								"the power of a positive value is positive",
								"&0 < q(«Lift»(i, U)) ^ suc(N)",
								By(qPositive, real_pow.PowPos.At(b.TermAs[Real]("q(«Lift»(i, U))"), exponent)))
							reversed := b.Have(
								"so q is strictly smaller at the power of the lift of U",
								"q(site_power(restrict_ring(field_ring(F), K), «Lift»(i, U), suc(N))) < "+
									"q(site_power(restrict_ring(field_ring(F), K), «Lift»(i, T), suc(N)))",
								By(valueT, valueU, strictPowers))
							positiveSource := b.Have(
								"and positive there",
								"&0 < q(site_power(restrict_ring(field_ring(F), K), «Lift»(i, U), suc(N)))",
								By(valueU, positivePower))
							restriction := b.Have(
								"the powers over K are the powers over F, which restrict",
								"site_restriction(field_ring(F), "+
									"    J, "+
									"    site_power(restrict_ring(field_ring(F), K), «Lift»(i, T), suc(N)), "+
									"    site_power(restrict_ring(field_ring(F), K), «Lift»(i, U), suc(N)))",
								By(
									extensionRestriction,
									SitePowerRestrictRing.At(extensionRing, K, liftT, exponent),
									SitePowerRestrictRing.At(extensionRing, K, liftU, exponent)))
							reflected := b.Have(
								"a restriction over the closed field reflects to q over K",
								"q(site_power(restrict_ring(field_ring(F), K), «Lift»(i, T), suc(N))) ≤ "+
									"q(site_power(restrict_ring(field_ring(F), K), «Lift»(i, U), suc(N)))",
								By(
									At(
										ctx.AtTypeVars(reflect, TypeBinder.BindA[C](), TypeBinder.BindB[B]()),
										F,
										K,
										J,
										b.TermAs[SiteTensor[C, B]]("site_power(restrict_ring(field_ring(F), K), «Lift»(i, T), suc(N))"),
										b.TermAs[SiteTensor[C, B]]("site_power(restrict_ring(field_ring(F), K), «Lift»(i, U), suc(N))"),
										q),
									closed,
									imageSubfield,
									finiteJ,
									nonempty,
									powerT,
									powerU,
									imageSpectrum,
									restriction,
									positiveSource))
							b.Show(
								"the two comparisons of the powers contradict each other",
								ByArith(Normalized, reversed, reflected))
						})
				})
		}),
})}

// proveScalarReflection states that a spectral point of a subfield K of an
// algebraically closed field respects a restriction made over the big field: the
// restriction descends to a finite extension E of K, the powers of the two tensors
// restrict over E, and the degree bound over E, which the powers absorb, compares
// the values of the spectral point.
func proveScalarReflection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_ops(A). " +
			"∀K:set(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀f:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"algebraically_closed_field_on(L)",
			"subfield(L, K)",
			"finite(J)",
			"J ≠ ∅",
			"site_tensor_on(restrict_ring(field_ring(L), K), J, T)",
			"site_tensor_on(restrict_ring(field_ring(L), K), J, U)",
			"asymptotic_spectrum(restrict_ring(field_ring(L), K), J, f)",
			"site_restriction(field_ring(L), J, T, U)",
			"&0 < f(U)",
		},
		Conclusion: "f(T) ≤ f(U)",
	},
		func(
			a *Argument,
			L *Expr[FieldOps[A]],
			K *Expr[Set[A]],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			f *Arrow[SiteTensor[A, B], Real],
			closed, subfieldK, finiteJ, nonempty, onT, onU, spectrum, restriction, positive Fact,
		) {
			isField := a.Have(
				"an algebraically closed field is a field",
				"field_on(L)",
				By(closed, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(L)))
			baseComm := a.Have(
				"the subfield K is a commutative ring",
				"comm_ring_on(restrict_ring(field_ring(L), K))",
				By(isField, subfieldK, field.SubfieldCommRing.At(L, K)))
			E, descended := a.ObtainAs[Set[A]](
				"the restriction descends to a finite extension E of K",
				"∃E:set(A). "+
					"    subfield(L, E) ∧ "+
					"    K ⊆ E ∧ "+
					"    finite_extension(L, K, E) ∧ "+
					"    site_restriction(restrict_ring(field_ring(L), E), J, T, U)",
				By(closed, subfieldK, onT, onU, restriction, FiniteRestrictionDescent.At(L, K, J, T, U)),
				Named("E"))
			extension := a.Conjuncts(
				descended,
				"E is a subfield",
				"E contains K",
				"E is a finite extension of K",
				"T restricts to U over E")
			subfieldE, containsK, finiteE, restrictionE :=
				extension[0], extension[1], extension[2], extension[3]
			extensionComm := a.Have(
				"E is a commutative ring",
				"comm_ring_on(restrict_ring(field_ring(L), E))",
				By(isField, subfieldE, field.SubfieldCommRing.At(L, E)))
			factor := a.Have(
				"one more than the degree factor is positive",
				"&0 < &(extension_degree(L, K, E) ^ card(J)) + &1",
				ByArith(Normalized))
			a.Cases(a.TermAs[Bool]("f(U) < f(T)"))
			a.When(
				"if f(T) exceeded f(U), a large power would outgrow the degree factor",
				func(b *Argument, larger Fact) {
					n, outgrows := b.ObtainAs[Nat](
						"choose n with f(T)ⁿ beyond the degree factor plus one times f(U)ⁿ",
						"∃n:num. (&(extension_degree(L, K, E) ^ card(J)) + &1) * f(U) ^ n < f(T) ^ n",
						By(
							positive,
							larger,
							factor,
							real_exp_log.PowersOutgrowConstant.At(
								b.TermAs[Real]("f(T)"),
								b.TermAs[Real]("f(U)"),
								b.TermAs[Real]("&(extension_degree(L, K, E) ^ card(J)) + &1"))),
						Named("n"))
					baseRing := b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), K)")
					extensionRing := b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), E)")
					ambientRing := b.TermAs[RingOps[A]]("field_ring(L)")
					powerOfT := b.TermAs[SiteTensor[A, B]]("site_power(restrict_ring(field_ring(L), K), T, n)")
					powerOfU := b.TermAs[SiteTensor[A, B]]("site_power(restrict_ring(field_ring(L), K), U, n)")
					powerT := b.Have(
						"Tⁿ is a tensor over K",
						"site_tensor_on(restrict_ring(field_ring(L), K), "+
							"    J, "+
							"    site_power(restrict_ring(field_ring(L), K), T, n))",
						By(baseComm, onT, site_tensor.PowerOn.At(baseRing, J, T, n), SitePowerDef.At(baseRing, T, n)))
					powerU := b.Have(
						"Uⁿ is a tensor over K",
						"site_tensor_on(restrict_ring(field_ring(L), K), "+
							"    J, "+
							"    site_power(restrict_ring(field_ring(L), K), U, n))",
						By(baseComm, onU, site_tensor.PowerOn.At(baseRing, J, U, n), SitePowerDef.At(baseRing, U, n)))
					powersOverE := b.Have(
						"over E, Tⁿ restricts to Uⁿ",
						"site_restriction(restrict_ring(field_ring(L), E), "+
							"    J, "+
							"    site_power(restrict_ring(field_ring(L), E), T, n), "+
							"    site_power(restrict_ring(field_ring(L), E), U, n))",
						By(extensionComm, finiteJ, restrictionE, PowerPreservesRestriction.At(extensionRing, J, T, U, n)))
					sameT := b.Have(
						"Tⁿ is the same over K and over E",
						"site_power(restrict_ring(field_ring(L), K), T, n) = "+
							"site_power(restrict_ring(field_ring(L), E), T, n)",
						By(
							Normalized,
							SitePowerRestrictRing.At(ambientRing, K, T, n),
							SitePowerRestrictRing.At(ambientRing, E, T, n)))
					sameU := b.Have(
						"Uⁿ is the same over K and over E",
						"site_power(restrict_ring(field_ring(L), K), U, n) = "+
							"site_power(restrict_ring(field_ring(L), E), U, n)",
						By(
							Normalized,
							SitePowerRestrictRing.At(ambientRing, K, U, n),
							SitePowerRestrictRing.At(ambientRing, E, U, n)))
					powers := b.Have(
						"so over E the powers formed over K restrict",
						"site_restriction(restrict_ring(field_ring(L), E), "+
							"    J, "+
							"    site_power(restrict_ring(field_ring(L), K), T, n), "+
							"    site_power(restrict_ring(field_ring(L), K), U, n))",
						By(powersOverE, sameT, sameU))
					M, realized := b.UnpackAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
						GroupPremises(extensionComm, powers, RestrictionMatrices.At(extensionRing, J, powerOfT, powerOfU)),
						"M")
					matrices := b.Conjuncts(
						realized,
						"the entries of M lie in E",
						"M carries the coefficients of Uⁿ to those of Tⁿ")
					entriesInE, carries := matrices[0], matrices[1]
					bound := b.Have(
						"the degree bound over the finite extension E",
						"f(site_power(restrict_ring(field_ring(L), K), T, n)) ≤ "+
							"&(extension_degree(L, K, E) ^ card(J)) * f(site_power(restrict_ring(field_ring(L), K), U, n))",
						By(
							ScalarRestrictionDegreeBound.At(L, K, E, J, powerOfT, powerOfU, f, M),
							isField,
							subfieldK,
							subfieldE,
							containsK,
							finiteE,
							nonempty,
							powerT,
							powerU,
							spectrum,
							entriesInE,
							carries))
					valueT := b.Have(
						"f at Tⁿ is f(T)ⁿ",
						"f(site_power(restrict_ring(field_ring(L), K), T, n)) = f(T) ^ n",
						By(baseComm, onT, spectrum, SpectralPowerValue.At(baseRing, J, f, T, n)))
					valueU := b.Have(
						"f at Uⁿ is f(U)ⁿ",
						"f(site_power(restrict_ring(field_ring(L), K), U, n)) = f(U) ^ n",
						By(baseComm, onU, spectrum, SpectralPowerValue.At(baseRing, J, f, U, n)))
					positivePower := b.Have(
						"f(U)ⁿ is positive",
						"&0 < f(U) ^ n",
						By(positive, real_pow.PowPos.At(b.TermAs[Real]("f(U)"), n)))
					b.Show(
						"the degree bound contradicts the choice of n",
						ByArith(Normalized, bound, valueT, valueU, positivePower, outgrows))
				})
			a.Otherwise(
				"otherwise f(T) ≤ f(U) already",
				func(b *Argument, notLarger Fact) {
					b.Show(
						"f(T) is not above f(U)",
						ByArith(Normalized, notLarger))
				})
		})
}

// proveScalarImageTransport states the transport of a spectral point of a field
// to the image of a field embedding: the image is a subfield, the embedding
// corestricts to it, and the spectral point read through the inverse of the
// embedding on its image prices each lifted tensor as the original tensor.
func proveScalarImageTransport(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀G:field_ops(C). " +
			"∀J:set(B). " +
			"∀i:(A → C). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀K:set(C).",
		Hypotheses: []string{
			"field_on(F)",
			"field_on(G)",
			"ring_homomorphism(field_ring(F), field_ring(G), i)",
			"injective_on(field_ring(F).carrier, i)",
			"asymptotic_spectrum(field_ring(F), J, f)",
			"K = image(i, field_ring(F).carrier)",
		},
		Conclusion: "subfield(G, K) ∧ " +
			"ring_homomorphism(field_ring(F), restrict_ring(field_ring(G), K), i) ∧ " +
			"(∃q:(site_tensor(C, B) → real). " +
			"    asymptotic_spectrum(restrict_ring(field_ring(G), K), J, q) ∧ " +
			"    (∀T:site_tensor(A, B). site_tensor_on(field_ring(F), J, T) ⇒ q(«Lift»(i, T)) = f(T)))",
	},
		func(
			a *Argument,
			F field.FieldFact[on.F],
			G field.FieldFact[on.G],
			J *Expr[Set[B]],
			i *Arrow[A, C],
			f *Arrow[SiteTensor[A, B], Real],
			K *Expr[Set[C]],
			hom, injective, spectrum, image Fact,
		) {
			sourceField := a.TermAs[FieldOps[A]]("F")
			targetField := a.TermAs[FieldOps[C]]("G")
			sourceRing := a.TermAs[RingOps[A]]("field_ring(F)")
			carrier := a.TermAs[Set[A]]("field_ring(F).carrier")
			inverse := a.TermAs[Fun[C, A]]("inverse_on(field_ring(F).carrier, i)")
			imageSubfield := a.Have(
				"the image of a field homomorphism is a subfield",
				"subfield(G, K)",
				By(
					Normalized,
					F,
					G,
					hom,
					image,
					ring_homomorphism.ImageSubfield.At(sourceField, targetField, i),
					field.FieldRingDef.At(sourceField)))
			imageSubring := a.Have(
				"so it is a subring of the ring of G",
				"subring(field_ring(G), K)",
				By(G, imageSubfield, field.SubfieldSubring.At(targetField, K)))
			intoImage := a.Have(
				"i maps the carrier of F into its image",
				"∀x:A. x ∈ field_ring(F).carrier ⇒ i(x) ∈ K",
				BySets(
					Normalized,
					image,
					At(set_basic.InImage.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), i, carrier)))
			corestricted := a.Have(
				"so i corestricts to a homomorphism into K",
				"ring_homomorphism(field_ring(F), restrict_ring(field_ring(G), K), i)",
				By(
					hom,
					imageSubring,
					intoImage,
					ring_homomorphism.RingHomCorestrict.At(sourceRing, a.TermAs[RingOps[C]]("field_ring(G)"), i, K)))
			sameCarrier := a.Have(
				"the ring of F has the carrier of F",
				"field_ring(F).carrier = F.carrier",
				By(field.FieldRingDef.At(sourceField)))
			wholeSubfield := a.Have(
				"the whole carrier is a subfield of F",
				"subfield(F, field_ring(F).carrier)",
				By(F, sameCarrier, field.CarrierSubfield.At(sourceField)))
			wholeRestriction := a.Have(
				"restricting the ring of F to its whole carrier changes nothing",
				"restrict_ring(field_ring(F), field_ring(F).carrier) = field_ring(F)",
				By(module_record.RestrictRingCarrier.At(sourceRing)))
			fromWhole := a.Have(
				"so i is a homomorphism from that restriction",
				"ring_homomorphism(restrict_ring(field_ring(F), field_ring(F).carrier), field_ring(G), i)",
				By(Normalized, hom, wholeRestriction))
			inverseOnImage := a.Have(
				"the inverse of a field embedding on its image is a homomorphism back",
				"ring_homomorphism(restrict_ring(field_ring(G), image(i, field_ring(F).carrier)), "+
					"    restrict_ring(field_ring(F), field_ring(F).carrier), "+
					"    inverse_on(field_ring(F).carrier, i))",
				By(
					F,
					G,
					wholeSubfield,
					fromWhole,
					ring_homomorphism.FieldEmbeddingInverse.At(sourceField, targetField, carrier, i)))
			inverseHom := a.Have(
				"so the inverse is a homomorphism from K to the ring of F",
				"ring_homomorphism(restrict_ring(field_ring(G), K), "+
					"    field_ring(F), "+
					"    inverse_on(field_ring(F).carrier, i))",
				By(Normalized, inverseOnImage, wholeRestriction, image))
			sourceComm := ring_homomorphism.Target.Read(inverseHom)
			undoes := a.Have(
				"the inverse undoes i on the carrier of F, where i is injective",
				"∀a:A. a ∈ field_ring(F).carrier ⇒ inverse_on(field_ring(F).carrier, i, i(a)) = a",
				By(
					injective,
					At(functions.InverseOnLeft.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[C]()), carrier, i)))
			a.Show(
				"read f through the inverse on K",
				SplitConjAll(
					Case(
						"the image is a subfield",
						By(imageSubfield)),
					Case(
						"i corestricts to the image",
						By(corestricted)),
					Case(
						"f pulled back along the inverse is a spectral point of K pricing lifted tensors as f",
						Witness(a.TermAs[Fun[SiteTensor[C, B], Real]](
							"λX:site_tensor(C, B). f(«Lift»(inverse_on(field_ring(F).carrier, i), X))")),
						SplitConj(
							Case(
								"the pullback along a homomorphism is a spectral point",
								By(
									inverseHom,
									spectrum,
									ScalarPullbackSpectrum.At(
										a.TermAs[RingOps[C]]("restrict_ring(field_ring(G), K)"),
										sourceRing,
										J,
										inverse,
										f))),
							Case(
								"the inverse lifts a lifted tensor back to itself",
								Derive(func(b *Argument) {
									T := b.FixAs[SiteTensor[A, B]]("T")
									onT := b.Assume()
									b.Show(
										"so the pullback takes the value of f there",
										By(onT, sourceComm, undoes, site_tensor.ScalarLiftInverse.At(sourceRing, J, i, inverse, T)))
								}))))))
		})
}
