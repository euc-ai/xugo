package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ScalarPullbackSpectrum — a spectral point of S, read on tensors of R through
// the lift of their coefficients along a ring homomorphism R → S, is a spectral
// point of R: the lift keeps tensors on the sites, the unit, restrictions,
// products and direct sums.
var ScalarPullbackSpectrum = scalarPullbackSpectrumThm{family.Add(registry.ProofEntry{
	Name: "ScalarPullbackSpectrum",
	Key:  "prop_a8c0d008aa9f8b9e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(C). ∀J:set(B). ∀i:(A → C). ∀g:(site_tensor(C, B) → real).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
			"asymptotic_spectrum(S, J, g)",
		},
		Conclusion: "asymptotic_spectrum(R, J, λT:site_tensor(A, B). g(«Lift»(i, T)))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[C]],
		J *Expr[Set[B]],
		i *Arrow[A, C],
		g *Arrow[SiteTensor[C, B], Real],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		spectrum Fact,
	) {
		liftOn := func(X *Expr[SiteTensor[A, B]]) Fact {
			return site_tensor.ScalarLiftOn.At(R,
				S,
				J,
				i,
				X)
		}
		a.Show(
			"each law of a spectrum for the pullback is the law for g at the lifted tensors",
			Simp(Fwd(asymptotic_spectrum.AsymptoticSpectrumDef)),
			SplitConjAll(
				Case(
					"it is nonnegative: the lift of a tensor on J is a tensor of S on J",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						onT := b.Assume()
						b.Show(
							"g is nonnegative at the lift",
							By(
								hom,
								spectrum,
								onT,
								liftOn(T),
								asymptotic_spectrum.SpectralNonneg.At(S, J, g, b.TermAs[SiteTensor[C, B]]("«Lift»(i, T)"))))
					})),
				Case(
					"it is one at the unit: the lift of the unit is the unit of S",
					By(
						hom,
						spectrum,
						site_tensor.ScalarLiftUnitDiagonal.At(R,
							S,
							J,
							i,
							a.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}")),
						asymptotic_spectrum.SpectralUnit.At(S, J, g))),
				Case(
					"it is monotone: the lift of a restriction is a restriction",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						restriction := b.Assume()
						b.Show(
							"g is monotone under the lifted restriction",
							By(
								hom,
								spectrum,
								restriction,
								site_tensor.ScalarLiftRestriction.At(R,
									S,
									J,
									i,
									T,
									U),
								asymptotic_spectrum.SpectralMonotone.At(
									S,
									J,
									g,
									b.TermAs[SiteTensor[C, B]]("«Lift»(i, T)"),
									b.TermAs[SiteTensor[C, B]]("«Lift»(i, U)"))))
					})),
				Case(
					"it is multiplicative: the lift of a product is the product of the lifts",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						onBoth := b.Assume()
						lifted := b.Have(
							"the lifts are tensors of S on J",
							"site_tensor_on(S, J, «Lift»(i, T)) ∧ site_tensor_on(S, J, «Lift»(i, U))",
							By(hom, onBoth, liftOn(T), liftOn(U)))
						b.Show(
							"g is multiplicative at the lifts",
							By(
								hom,
								spectrum,
								onBoth,
								lifted,
								site_tensor.ScalarLiftProductSum.At(R,
									S,
									J,
									i,
									T,
									U),
								asymptotic_spectrum.SpectralProduct.At(
									S,
									J,
									g,
									b.TermAs[SiteTensor[C, B]]("«Lift»(i, T)"),
									b.TermAs[SiteTensor[C, B]]("«Lift»(i, U)"))))
					})),
				Case(
					"it is additive: the lift of a direct sum is the direct sum of the lifts",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						onBoth := b.Assume()
						lifted := b.Have(
							"the lifts are tensors of S on J",
							"site_tensor_on(S, J, «Lift»(i, T)) ∧ site_tensor_on(S, J, «Lift»(i, U))",
							By(hom, onBoth, liftOn(T), liftOn(U)))
						b.Show(
							"g is additive at the lifts",
							By(
								hom,
								spectrum,
								onBoth,
								lifted,
								site_tensor.ScalarLiftProductSum.At(R,
									S,
									J,
									i,
									T,
									U),
								asymptotic_spectrum.SpectralDirectSum.At(
									S,
									J,
									g,
									b.TermAs[SiteTensor[C, B]]("«Lift»(i, T)"),
									b.TermAs[SiteTensor[C, B]]("«Lift»(i, U)"))))
					}))))
	}),
})}

// ScalarPullbackContinuous — for a ring homomorphism i : R → S and finitely
// many sites, at least one, the normalized pullback along i (read a point of S
// at the lifted tensor on the sites, zero elsewhere) maps the normalized spectrum
// of S continuously into the normalized spectrum of R: each coordinate of the
// pullback is evaluation at a lifted tensor.
var ScalarPullbackContinuous = scalarPullbackContinuousThm{family.Add(registry.ProofEntry{
	Name: "ScalarPullbackContinuous",
	Key:  "prop_193a86da436ffb7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(C). ∀J:set(B). ∀i:(A → C).",
		Hypotheses: []string{
			"finite(J)",
			"J ≠ ∅",
			"ring_homomorphism(R, S, i)",
		},
		Conclusion: "continuous_map(spectrum_topology(S, J), " +
			"    spectrum_topology(R, J), " +
			"    λg:(site_tensor(C, B) → real). λT:site_tensor(A, B). «Pull»(R, J, i, g, T)) ∧ " +
			"(∀g:(site_tensor(C, B) → real). " +
			"    g ∈ compact_spectrum(S, J) ⇒ " +
			"    (λT:site_tensor(A, B). «Pull»(R, J, i, g, T)) ∈ compact_spectrum(R, J))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[C]],
		J *Expr[Set[B]],
		i *Arrow[A, C],
		finiteJ, nonempty Fact,
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
	) {
		source := ring_homomorphism.Source.Read(hom)
		target := ring_homomorphism.Target.Read(hom)
		spaceOfS := NormalizedSpectrumSpace.At(S, J)
		pullback := a.TermAs[Fun2[Fun[SiteTensor[C, B], Real], SiteTensor[A, B], Real]](
			"λg:(site_tensor(C, B) → real). λT:site_tensor(A, B). «Pull»(R, J, i, g, T)")
		normalized := a.Have(
			"the pullback of a normalized point of S is a normalized point of R",
			Statement{
				Binders: "∀g:(site_tensor(C, B) → real).",
				Hypotheses: []string{
					"g ∈ compact_spectrum(S, J)",
				},
				Conclusion: "(λT:site_tensor(A, B). «Pull»(R, J, i, g, T)) ∈ compact_spectrum(R, J)",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[Fun[SiteTensor[C, B], Real]]("g")
				inSpectrum := b.Assume()
				spectrum := b.Have(
					"g is a spectral point of S",
					"asymptotic_spectrum(S, J, g)",
					BySets(Normalized, inSpectrum, CompactSpectrumDef.At(S, J)))
				pulled := b.Have(
					"its pullback along i is a spectral point of R",
					"asymptotic_spectrum(R, J, λT:site_tensor(A, B). g(«Lift»(i, T)))",
					By(hom, spectrum, ScalarPullbackSpectrum.At(R, S, J, i, g)))
				b.Show(
					"padding the pullback by zero normalizes it",
					By(
						source,
						finiteJ,
						pulled,
						ZeroPaddedSpectrum.At(R,
							J,
							b.TermAs[Fun[SiteTensor[A, B], Real]]("λT:site_tensor(A, B). g(«Lift»(i, T))"))))
			}))
		a.Show(
			"the pullback is continuous and maps the normalized spectrum of S into that of R",
			SplitConj(
				Case(
					"each coordinate of the pullback is evaluation at a lifted tensor, so it is continuous",
					Derive(func(b *Argument) {
						admissible, admissibleDef := b.LetAs[Set[SiteTensor[A, B]]](
							"admissibleTensors", "{X:site_tensor(A, B) | site_tensor_on(R, J, X)}")
						product, productDef := b.LetAs[Set[Set[Fun[SiteTensor[A, B], Real]]]](
							"coordinateProductTopology",
							"indexed_product_topology(admissibleTensors, "+
								"    λX:site_tensor(A, B). &0, "+
								"    λX:site_tensor(A, B). real_topology)")
						subspace := b.Have(
							"the spectrum topology of R is the subspace of the coordinate product",
							"spectrum_topology(R, J) = subtopology(coordinateProductTopology, compact_spectrum(R, J))",
							By(productDef, admissibleDef, SpectrumTopologyDef.At(R, J)))
						topologyOfS := b.Have(
							"the spectrum topology of S is a topology",
							"is_topology(spectrum_topology(S, J))",
							By(target, finiteJ, nonempty, spaceOfS))
						pointsOfS := b.Have(
							"its points are the normalized spectrum of S",
							"⋃spectrum_topology(S, J) = compact_spectrum(S, J)",
							By(target, finiteJ, nonempty, spaceOfS))
						realLine := b.Have(
							"the points of the real topology are all reals",
							"⋃real_topology = 𝕌",
							By(Normalized, real_topology.RealSpace))
						inProduct := b.Have(
							"the pullback of a point of S is a point of the coordinate product",
							Statement{
								Binders: "∀g:(site_tensor(C, B) → real).",
								Hypotheses: []string{
									"g ∈ ⋃spectrum_topology(S, J)",
								},
								Conclusion: "(λT:site_tensor(A, B). «Pull»(R, J, i, g, T)) ∈ " +
									"indexed_functions(admissibleTensors, " +
									"    λX:site_tensor(A, B). &0, " +
									"    λX:site_tensor(A, B). ⋃real_topology)",
							},
							realLine.Rw(),
							Derive(func(c *Argument) {
								c.FixAs[Fun[SiteTensor[C, B], Real]]("g")
								c.Assume()
								c.Show(
									"the pullback vanishes off the admissible tensors",
									Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
									BySets(Normalized, admissibleDef))
							}))
						coordinates := b.Have(
							"each coordinate of the pullback is continuous on the spectrum of S",
							Statement{
								Binders: "∀X:site_tensor(A, B).",
								Hypotheses: []string{
									"X ∈ admissibleTensors",
								},
								Conclusion: "continuous_map(spectrum_topology(S, J), " +
									"    real_topology, " +
									"    λg:(site_tensor(C, B) → real). (λT:site_tensor(A, B). «Pull»(R, J, i, g, T))(X))",
							},
							Derive(func(c *Argument) {
								X := c.FixAs[SiteTensor[A, B]]("X")
								admissibleX := c.Assume()
								onX := c.Have(
									"X is a tensor on J",
									"site_tensor_on(R, J, X)",
									BySets(Normalized, admissibleDef, admissibleX))
								liftedOn := c.Have(
									"its lift is a tensor of S on J",
									"site_tensor_on(S, J, «Lift»(i, X))",
									By(hom, onX, site_tensor.ScalarLiftOn.At(R, S, J, i, X)))
								evaluation := c.Have(
									"evaluation at the lift is continuous on the spectrum of S",
									"continuous_map(spectrum_topology(S, J), "+
										"    real_topology, "+
										"    λg:(site_tensor(C, B) → real). g(«Lift»(i, X)))",
									By(target, finiteJ, nonempty, liftedOn, spaceOfS))
								agree := c.Have(
									"on the points of S the coordinate at X is that evaluation",
									Statement{
										Binders: "∀g:(site_tensor(C, B) → real).",
										Hypotheses: []string{
											"g ∈ ⋃spectrum_topology(S, J)",
										},
										Conclusion: "g(«Lift»(i, X)) = (λT:site_tensor(A, B). «Pull»(R, J, i, g, T))(X)",
									},
									By(onX))
								c.Show(
									"a map agreeing with a continuous map on the space is continuous",
									By(
										agree,
										evaluation,
										At(
											continuous.Eq.Inst(TypeBinder.BindA[Fun[SiteTensor[C, B], Real]](), TypeBinder.BindB[Real]()),
											c.TermAs[Set[Set[Fun[SiteTensor[C, B], Real]]]]("spectrum_topology(S, J)"),
											c.TermAs[Set[Set[Real]]]("real_topology"),
											c.TermAs[Fun[Fun[SiteTensor[C, B], Real], Real]](
												"λg:(site_tensor(C, B) → real). g(«Lift»(i, X))"),
											c.TermAs[Fun[Fun[SiteTensor[C, B], Real], Real]](
												"λg:(site_tensor(C, B) → real). (λT:site_tensor(A, B). «Pull»(R, J, i, g, T))(X)"))))
							}))
						intoProduct := b.Have(
							"the pullback is continuous into the coordinate product",
							"continuous_map(spectrum_topology(S, J), "+
								"    coordinateProductTopology, "+
								"    λg:(site_tensor(C, B) → real). λT:site_tensor(A, B). «Pull»(R, J, i, g, T))",
							By(
								productDef,
								topologyOfS,
								inProduct,
								coordinates,
								At(
									product_topology.IndexedContinuousIff.Inst(
										TypeBinder.BindA[Real](),
										TypeBinder.BindB[Fun[SiteTensor[C, B], Real]](),
										TypeBinder.BindI[SiteTensor[A, B]]()),
									admissible,
									b.TermAs[Fun[SiteTensor[A, B], Real]]("λX:site_tensor(A, B). &0"),
									b.TermAs[Fun2[SiteTensor[A, B], Set[Real], Bool]]("λX:site_tensor(A, B). real_topology"),
									b.TermAs[Set[Set[Fun[SiteTensor[C, B], Real]]]]("spectrum_topology(S, J)"),
									pullback)))
						b.Show(
							"it lands in the normalized spectrum of R, so it is continuous into the subspace",
							subspace.Rw(),
							By(
								intoProduct,
								pointsOfS,
								normalized,
								At(
									continuous.IntoSubtopology.Inst(
										TypeBinder.BindA[Fun[SiteTensor[C, B], Real]](), TypeBinder.BindB[Fun[SiteTensor[A, B], Real]]()),
									b.TermAs[Set[Set[Fun[SiteTensor[C, B], Real]]]]("spectrum_topology(S, J)"),
									product,
									pullback,
									b.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("compact_spectrum(R, J)"))))
					})),
				Case(
					"the normalized spectrum of S is carried into that of R",
					By(normalized))))
	}),
})}
