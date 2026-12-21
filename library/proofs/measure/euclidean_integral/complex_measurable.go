package euclidean_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/proofs/measure/borel_function"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// ComplexMeasurableRealCompose — a Borel measurable complex function of the
// real line, composed with a real measurable function, is complex measurable:
// its real and imaginary parts are Borel functions of the line, and each
// composed with the real measurable function is real measurable.
var ComplexMeasurableRealCompose = complexMeasurableRealComposeThm{family.Add(registry.ProofEntry{
	Name: "ComplexMeasurableRealCompose",
	Key:  "prop_e2da181a1e6fef2a",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀r:(A → real). ∀f:(real → complex).",
		Hypotheses: []string{
			"real_measurable(Ω, S, r)",
			"complex_measurable(𝕌, borel_sets(real_topology), f)",
		},
		Conclusion: "complex_measurable(Ω, S, λx:A. f(r(x)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		r *Arrow[A, Real],
		f *Arrow[Real, Complex],
		measurableR, measurableF Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		parts := a.Have(
			"the real and imaginary parts of f are Borel functions of the line",
			"real_measurable(𝕌, borel_sets(real_topology), λt:real. re(f(t))) ∧ "+
				"real_measurable(𝕌, borel_sets(real_topology), λt:real. im(f(t)))",
			By(measurableF, complex_measure_integral.ComplexMeasurableDef.At(line, borel, f)))
		realPart := a.Have(
			"so the real part of f ∘ r is real measurable",
			"real_measurable(Ω, S, λx:A. re(f(r(x))))",
			By(
				measurableR,
				parts,
				borel_function.RealMeasurableCompose.At(Ω, S, r, a.TermAs[Fun[Real, Real]]("λt:real. re(f(t))"))))
		imaginaryPart := a.Have(
			"and so is its imaginary part",
			"real_measurable(Ω, S, λx:A. im(f(r(x))))",
			By(
				measurableR,
				parts,
				borel_function.RealMeasurableCompose.At(Ω, S, r, a.TermAs[Fun[Real, Real]]("λt:real. im(f(t))"))))
		a.Show(
			"a function with measurable parts is complex measurable",
			By(
				realPart,
				imaginaryPart,
				complex_measure_integral.ComplexMeasurableDef.At(Ω, S, a.TermAs[Fun[A, Complex]]("λx:A. f(r(x))"))))
	}),
})}

// ComplexMeasurableAfterMap — a complex measurable function after a measurable
// map is complex measurable: its real and imaginary parts are real measurable,
// and so is each after the map.
var ComplexMeasurableAfterMap = complexMeasurableAfterMapThm{family.Add(registry.ProofEntry{
	Name: "ComplexMeasurableAfterMap",
	Key:  "prop_51ba5e800deaa299",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀V:set(B). ∀T:set(set(B)). ∀φ:(A → B). ∀h:(B → complex).",
		Hypotheses: []string{
			"measurable_map(Ω, S, V, T, φ)",
			"complex_measurable(V, T, h)",
		},
		Conclusion: "complex_measurable(Ω, S, λx:A. h(φ(x)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		V *Expr[Set[B]],
		T *Expr[Set[Set[B]]],
		φ *Arrow[A, B],
		h *Arrow[B, Complex],
		measurableMap, measurableH Fact,
	) {
		parts := a.Have(
			"the real and imaginary parts of h are real measurable",
			"real_measurable(V, T, λy:B. re(h(y))) ∧ real_measurable(V, T, λy:B. im(h(y)))",
			By(measurableH, complex_measure_integral.ComplexMeasurableDef.At(V, T, h)))
		realPart := a.Have(
			"so the real part of h after φ is real measurable",
			"real_measurable(Ω, S, λx:A. re(h(φ(x))))",
			By(
				measurableMap,
				parts,
				measurable_function.RealMeasurableAfterMap.At(
					Ω, S, V, T, φ, a.TermAs[Fun[B, Real]]("λy:B. re(h(y))"))))
		imaginaryPart := a.Have(
			"and so is its imaginary part",
			"real_measurable(Ω, S, λx:A. im(h(φ(x))))",
			By(
				measurableMap,
				parts,
				measurable_function.RealMeasurableAfterMap.At(
					Ω, S, V, T, φ, a.TermAs[Fun[B, Real]]("λy:B. im(h(y))"))))
		a.Show(
			"a function with measurable parts is complex measurable",
			By(
				realPart,
				imaginaryPart,
				complex_measure_integral.ComplexMeasurableDef.At(Ω, S, a.TermAs[Fun[A, Complex]]("λx:A. h(φ(x))"))))
	}),
})}

// ComplexMeasurableExponentialOfReal — for a real measurable r on a
// measurable space, the complex function r and every exponential exp(r·s)
// are complex measurable: r has measurable real part and zero imaginary part,
// and t ↦ exp(t·s) is continuous on the line, so Borel, and composed with r.
var ComplexMeasurableExponentialOfReal = complexMeasurableExponentialOfRealThm{family.Add(registry.ProofEntry{
	Name: "ComplexMeasurableExponentialOfReal",
	Key:  "prop_a10e6531e11254fa",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀r:(A → real).",
		Hypotheses: []string{"sigma_algebra_on(Ω, S)", "real_measurable(Ω, S, r)"},
		Conclusion: "complex_measurable(Ω, S, λx:A. &r(x)) ∧ " +
			"(∀s:complex. complex_measurable(Ω, S, λx:A. exp(&r(x) * s)))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		r *Arrow[A, Real],
		sigma, measurableR Fact,
	) {
		zero := a.Have(
			"the zero function is real measurable",
			"real_measurable(Ω, S, λx:A. &0)",
			By(sigma, measurable_function.RealMeasurableConst.At(Ω, S, a.TermAs[Real]("&0"))))
		realPart := a.Have(
			"the real part of r as a complex function is r",
			"(λx:A. re(complex_of_real(r(x)))) = r",
			Funext(),
			a.ForEach(func(x *Expr[A]) Action { return By(complex_field.PartsOfReal) }))
		imaginaryPart := a.Have(
			"its imaginary part is zero",
			"(λx:A. im(complex_of_real(r(x)))) = λx:A. &0",
			Funext(),
			a.ForEach(func(x *Expr[A]) Action { return By(complex_field.PartsOfReal) }))
		embedded := a.Have(
			"so r is complex measurable",
			"complex_measurable(Ω, S, λx:A. &r(x))",
			By(
				Normalized,
				imaginaryPart,
				realPart,
				measurableR,
				zero,
				complex_measure_integral.ComplexMeasurableDef.At(
					Ω,
					S,
					a.TermAs[Fun[A, Complex]]("λx:A. complex_of_real(r(x))"))))
		exponential := a.Have(
			"and exp(r·s) is complex measurable for every s",
			"∀s:complex. complex_measurable(Ω, S, λx:A. exp(&r(x) * s))",
			Derive(func(b *Argument) {
				s := b.FixAs[Complex]("s")
				exponentialLine := b.TermAs[Fun[Real, Complex]]("λt:real. exp(complex_of_real(t) * s)")
				line := b.Have(
					"t ↦ exp(t·s) is continuous, so Borel, on the line",
					"complex_measurable(𝕌, borel_sets(real_topology), λt:real. exp(complex_of_real(t) * s))",
					By(
						lattice_poisson.ExpLineContinuous.At(s),
						complex_measure_integral.ComplexContinuousMeasurable.At(exponentialLine)))
				b.Show(
					"composed with r it is measurable",
					By(measurableR, line, At(ComplexMeasurableRealCompose, Ω, S, r, exponentialLine)))
			}))
		a.Show(
			"so r and its exponentials are complex measurable",
			By(embedded, exponential))
	}),
})}

// ComplexMeasurableOnEvent — cutting a complex measurable function down to a
// measurable set E, zero off E, keeps it measurable: its real and imaginary
// parts are the cuts of the parts of f, which are real measurable.
var ComplexMeasurableOnEvent = complexMeasurableOnEventThm{family.Add(registry.ProofEntry{
	Name: "ComplexMeasurableOnEvent",
	Key:  "prop_18febc5df85c3a7c",
	Build: family.Theorem(Statement{
		Binders:    "∀Ω:set(A). ∀S:set(set(A)). ∀E:set(A). ∀f:(A → complex).",
		Hypotheses: []string{"sigma_algebra_on(Ω, S)", "E ∈ S", "complex_measurable(Ω, S, f)"},
		Conclusion: "complex_measurable(Ω, S, λx:A. COND(x ∈ E, f(x), &0))",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		E *Expr[Set[A]],
		f *Arrow[A, Complex],
		sigma, measurableE, measurableF Fact,
	) {
		parts := a.Have(
			"the real and imaginary parts of f are real measurable",
			"real_measurable(Ω, S, λx:A. re(f(x))) ∧ real_measurable(Ω, S, λx:A. im(f(x)))",
			By(measurableF, complex_measure_integral.ComplexMeasurableDef.At(Ω, S, f)))
		realCut := a.Have(
			"the real part of the cut is the cut of the real part",
			"(λx:A. re(COND(x ∈ E, f(x), &0))) = λx:A. COND(x ∈ E, re(f(x)), &0)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Cases(b.Term("x ∈ E"))
				b.When(
					"on E both sides are the real part of f(x)",
					func(c *Argument, in Fact) {
						c.Show(
							"the cut is f(x) there",
							By(in))
					})
				b.Otherwise(
					"off E both sides are zero",
					func(c *Argument, out Fact) {
						c.Show(
							"the real part of zero is zero",
							By(out, complex_field.PartsOfReal.At(c.TermAs[Real]("&0"))))
					})
			}))
		imaginaryCut := a.Have(
			"the imaginary part of the cut is the cut of the imaginary part",
			"(λx:A. im(COND(x ∈ E, f(x), &0))) = λx:A. COND(x ∈ E, im(f(x)), &0)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Cases(b.Term("x ∈ E"))
				b.When(
					"on E both sides are the imaginary part of f(x)",
					func(c *Argument, in Fact) {
						c.Show(
							"the cut is f(x) there",
							By(in))
					})
				b.Otherwise(
					"off E both sides are zero",
					func(c *Argument, out Fact) {
						c.Show(
							"the imaginary part of zero is zero",
							By(out, complex_field.PartsOfReal.At(c.TermAs[Real]("&0"))))
					})
			}))
		realMeasurable := a.Have(
			"the cut of the real part is real measurable",
			"real_measurable(Ω, S, λx:A. COND(x ∈ E, re(f(x)), &0))",
			By(
				sigma,
				measurableE,
				parts,
				measurable_function.RealMeasurableOnEvent.At(Ω, S, E, a.TermAs[Fun[A, Real]]("λx:A. re(f(x))"))))
		imaginaryMeasurable := a.Have(
			"and so is the cut of the imaginary part",
			"real_measurable(Ω, S, λx:A. COND(x ∈ E, im(f(x)), &0))",
			By(
				sigma,
				measurableE,
				parts,
				measurable_function.RealMeasurableOnEvent.At(Ω, S, E, a.TermAs[Fun[A, Real]]("λx:A. im(f(x))"))))
		a.Show(
			"so the cut, with measurable parts, is complex measurable",
			By(
				imaginaryCut,
				realCut,
				imaginaryMeasurable,
				realMeasurable,
				complex_measure_integral.ComplexMeasurableDef.At(
					Ω,
					S,
					a.TermAs[Fun[A, Complex]]("λx:A. COND(x ∈ E, f(x), complex_of_real(&0))"))))
	}),
})}

// CountableCoverMeasurable — a map that agrees, on each set E(i) of a countable
// measurable cover of Ω, with a measurable map F(i) is itself measurable: the
// preimage of a measurable set t is the union over i of E(i) ∩ F(i)⁻¹(t), a
// countable union of measurable sets.
var CountableCoverMeasurable = countableCoverMeasurableThm{family.Add(registry.ProofEntry{
	Name: "CountableCoverMeasurable",
	Key:  "prop_c6f3ca98c82655ac",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀E:(num → set(A)). " +
			"∀F:(num → A → B). " +
			"∀f:(A → B).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"image(f, Ω) ⊆ V",
			"⋃image(E, 𝕌) = Ω",
			"∀i:num. E(i) ∈ S ∧ measurable_map(Ω, S, V, T, F(i))",
			"∀i:num. ∀x:A. x ∈ E(i) ⇒ F(i, x) = f(x)",
		},
		Conclusion: "measurable_map(Ω, S, V, T, f)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		V *Expr[Set[B]],
		T *Expr[Set[Set[B]]],
		E *Arrow2[Nat, A, Bool],
		F *Arrow2[Nat, A, B],
		f *Arrow[A, B],
		sigma, into, cover, pieces, agree Fact,
	) {
		preimages := a.Have(
			"f pulls every measurable set of T back to a measurable set",
			"∀t:set(B). t ∈ T ⇒ preimage_on(Ω, f, t) ∈ S",
			Derive(func(b *Argument) {
				b.FixAs[Set[B]]("t")
				measurableT := b.Assume()
				measurablePieces := b.Have(
					"each piece E(i) ∩ F(i)⁻¹(t) is measurable",
					"∀i:num. (λi:num. E(i) ∩ preimage_on(Ω, F(i), t))(i) ∈ S",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						pulledBack := c.Have(
							"F(i) pulls t back to a measurable set",
							"preimage_on(Ω, F(i), t) ∈ S",
							By(
								measurableT,
								pieces.At(i),
								measurable_space.MeasurableMapDef.At(
									Ω,
									S,
									V,
									T,
									c.TermAs[Fun[A, B]]("F(i)"))))
						c.Show(
							"and E(i) is measurable, so their intersection is",
							By(pulledBack, pieces.At(i), sigma, sigma_algebra.SigmaFiniteOperations.At(Ω, S)))
					}))
				union := b.Have(
					"so the union of the pieces is measurable",
					"⋃image(λi:num. E(i) ∩ preimage_on(Ω, F(i), t), 𝕌) ∈ S",
					By(measurablePieces, sigma, sigma_algebra.SigmaAlgebraOnDef.At(Ω, S)))
				pointwise := b.Have(
					"a point lies in f⁻¹(t) exactly when it lies in one of the pieces",
					"∀x:A. x ∈ preimage_on(Ω, f, t) ⇔ x ∈ ⋃image(λi:num. E(i) ∩ preimage_on(Ω, F(i), t), 𝕌)",
					Derive(func(c *Argument) {
						c.FixAs[A]("x")
						c.Iff()
						c.Forward(
							"a point of f⁻¹(t) lies in the piece of a cover set containing it",
							func(d *Argument, inPreimage Fact) {
								inside := d.Have(
									"x lies in Ω and f(x) in t",
									"x ∈ Ω ∧ f(x) ∈ t",
									BySets(Normalized, inPreimage))
								_, inE := d.Obtain(
									"the cover puts x in some E(i)",
									"∃i:num. x ∈ E(i)",
									BySets(Normalized, inside, cover))
								agrees := d.Have(
									"there F(i) agrees with f",
									"F(i, x) = f(x)",
									By(inE, agree))
								inPiece := d.Have(
									"so x lies in the piece at i",
									"x ∈ (λi:num. E(i) ∩ preimage_on(Ω, F(i), t))(i)",
									BySets(Normalized, agrees, inE, inside))
								d.Show(
									"hence in the union of the pieces",
									BySets(Normalized, inPiece))
							})
						c.Backward(
							"a point of one of the pieces lies in f⁻¹(t)",
							func(d *Argument, inUnion Fact) {
								_, inPiece := d.Obtain(
									"x lies in the piece at some i",
									"∃i:num. x ∈ (λi:num. E(i) ∩ preimage_on(Ω, F(i), t))(i)",
									BySets(Normalized, inUnion))
								parts := d.Have(
									"so x lies in E(i) and in Ω, and F(i) sends it into t",
									"x ∈ E(i) ∧ x ∈ Ω ∧ F(i, x) ∈ t",
									BySets(Normalized, inPiece))
								agrees := d.Have(
									"there F(i) agrees with f",
									"F(i, x) = f(x)",
									By(parts, agree))
								inside := d.Have(
									"so x lies in Ω and f(x) in t",
									"x ∈ Ω ∧ f(x) ∈ t",
									By(Normalized, agrees, parts))
								d.Show(
									"hence x lies in f⁻¹(t)",
									BySets(Normalized, inside))
							})
					}))
				equal := b.Have(
					"so f⁻¹(t) is the union of the pieces",
					"preimage_on(Ω, f, t) = ⋃image(λi:num. E(i) ∩ preimage_on(Ω, F(i), t), 𝕌)",
					By(pointwise, set_basic.Extension))
				b.Show(
					"which is measurable",
					By(equal, union))
			}))
		a.Show(
			"f maps Ω into V and pulls measurable sets back to measurable sets",
			By(preimages, into, measurable_space.MeasurableMapDef.At(Ω, S, V, T, f)))
	}),
})}

// ComplexMeasurableCoverPullback — a complex function f that agrees, on each
// set E(i) of a countable measurable cover of Ω, with g ∘ φ(i) for a complex
// measurable g and measurable maps φ(i) of Ω to itself, is complex measurable:
// on E(i) the real and imaginary parts of f are those of g read through φ(i),
// which are measurable, so by CountableCoverMeasurable each part of f is.
var ComplexMeasurableCoverPullback = complexMeasurableCoverPullbackThm{family.Add(registry.ProofEntry{
	Name: "ComplexMeasurableCoverPullback",
	Key:  "prop_12e93ce0b000b9c0",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀E:(num → set(A)). ∀φ:(num → A → A). ∀f g:(A → complex).",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"⋃image(E, 𝕌) = Ω",
			"complex_measurable(Ω, S, g)",
			"∀i:num. E(i) ∈ S ∧ measurable_map(Ω, S, Ω, S, φ(i))",
			"∀i:num. ∀x:A. x ∈ E(i) ⇒ g(φ(i, x)) = f(x)",
		},
		Conclusion: "complex_measurable(Ω, S, f)",
	}, func(
		a *Argument,
		Ω *Expr[Set[A]],
		S *Expr[Set[Set[A]]],
		E *Arrow2[Nat, A, Bool],
		φ *Arrow2[Nat, A, A],
		f, g *Arrow[A, Complex],
		sigma, cover, measurableG, pieces, agree Fact,
	) {
		line := a.TermAs[Set[Real]]("𝕌")
		borel := a.TermAs[Set[Set[Real]]]("borel_sets(real_topology)")
		cut := a.Ctx().AtTypeVars(CountableCoverMeasurable, TypeBinder.BindA[A](), TypeBinder.BindB[Real]())
		parts := a.Have(
			"the real and imaginary parts of g are real measurable",
			"real_measurable(Ω, S, λx:A. re(g(x))) ∧ real_measurable(Ω, S, λx:A. im(g(x)))",
			By(measurableG, complex_measure_integral.ComplexMeasurableDef.At(Ω, S, g)))
		realPieces := a.Have(
			"on each piece the real part of g read through φ(i) is a measurable map into the line",
			"∀i:num. "+
				"    E(i) ∈ S ∧ "+
				"    measurable_map(Ω, S, 𝕌, borel_sets(real_topology), (λi:num. λx:A. re(g(φ(i, x))))(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				pulledBack := b.Have(
					"re(g) read through the measurable φ(i) is real measurable",
					"real_measurable(Ω, S, (λi:num. λx:A. re(g(φ(i, x))))(i))",
					By(
						pieces.At(i),
						parts,
						measurable_function.RealMeasurableAfterMap.At(
							Ω,
							S,
							Ω,
							S,
							b.TermAs[Fun[A, A]]("φ(i)"),
							b.TermAs[Fun[A, Real]]("λx:A. re(g(x))"))))
				b.Show(
					"a real measurable function is a measurable map into the line",
					By(
						pieces.At(i),
						pulledBack,
						measurable_function.RealMeasurableDef.At(
							Ω,
							S,
							b.TermAs[Fun[A, Real]]("(λi:num. λx:A. re(g(φ(i, x))))(i)"))))
			}))
		realAgrees := a.Have(
			"on E(i) the real part of f is the real part of g read through φ(i)",
			"∀i:num. ∀x:A. x ∈ E(i) ⇒ (λi:num. λx:A. re(g(φ(i, x))))(i, x) = (λx:A. re(f(x)))(x)",
			By(Normalized, agree))
		realInto := a.Have(
			"the real part of f takes its values in the line",
			"image(λx:A. re(f(x)), Ω) ⊆ 𝕌",
			BySets())
		realMap := a.Have(
			"so the real part of f is a measurable map into the line",
			"measurable_map(Ω, S, 𝕌, borel_sets(real_topology), λx:A. re(f(x)))",
			By(
				realAgrees,
				realPieces,
				realInto,
				sigma,
				cover,
				At(
					cut,
					Ω,
					S,
					line,
					borel,
					E,
					a.TermAs[Fun2[Nat, A, Real]]("λi:num. λx:A. re(g(φ(i, x)))"),
					a.TermAs[Fun[A, Real]]("λx:A. re(f(x))"))))
		realMeasurable := a.Have(
			"that is, it is real measurable",
			"real_measurable(Ω, S, λx:A. re(f(x)))",
			By(
				realMap,
				measurable_function.RealMeasurableDef.At(Ω, S, a.TermAs[Fun[A, Real]]("λx:A. re(f(x))"))))
		imaginaryPieces := a.Have(
			"on each piece the imaginary part of g read through φ(i) is a measurable map into the line",
			"∀i:num. "+
				"    E(i) ∈ S ∧ "+
				"    measurable_map(Ω, S, 𝕌, borel_sets(real_topology), (λi:num. λx:A. im(g(φ(i, x))))(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				pulledBack := b.Have(
					"im(g) read through the measurable φ(i) is real measurable",
					"real_measurable(Ω, S, (λi:num. λx:A. im(g(φ(i, x))))(i))",
					By(
						pieces.At(i),
						parts,
						measurable_function.RealMeasurableAfterMap.At(
							Ω,
							S,
							Ω,
							S,
							b.TermAs[Fun[A, A]]("φ(i)"),
							b.TermAs[Fun[A, Real]]("λx:A. im(g(x))"))))
				b.Show(
					"a real measurable function is a measurable map into the line",
					By(
						pieces.At(i),
						pulledBack,
						measurable_function.RealMeasurableDef.At(
							Ω,
							S,
							b.TermAs[Fun[A, Real]]("(λi:num. λx:A. im(g(φ(i, x))))(i)"))))
			}))
		imaginaryAgrees := a.Have(
			"on E(i) the imaginary part of f is the imaginary part of g read through φ(i)",
			"∀i:num. ∀x:A. x ∈ E(i) ⇒ (λi:num. λx:A. im(g(φ(i, x))))(i, x) = (λx:A. im(f(x)))(x)",
			By(Normalized, agree))
		imaginaryInto := a.Have(
			"the imaginary part of f takes its values in the line",
			"image(λx:A. im(f(x)), Ω) ⊆ 𝕌",
			BySets())
		imaginaryMap := a.Have(
			"so the imaginary part of f is a measurable map into the line",
			"measurable_map(Ω, S, 𝕌, borel_sets(real_topology), λx:A. im(f(x)))",
			By(
				imaginaryAgrees,
				imaginaryPieces,
				imaginaryInto,
				sigma,
				cover,
				At(
					cut,
					Ω,
					S,
					line,
					borel,
					E,
					a.TermAs[Fun2[Nat, A, Real]]("λi:num. λx:A. im(g(φ(i, x)))"),
					a.TermAs[Fun[A, Real]]("λx:A. im(f(x))"))))
		imaginaryMeasurable := a.Have(
			"that is, it is real measurable",
			"real_measurable(Ω, S, λx:A. im(f(x)))",
			By(
				imaginaryMap,
				measurable_function.RealMeasurableDef.At(Ω, S, a.TermAs[Fun[A, Real]]("λx:A. im(f(x))"))))
		a.Show(
			"a function with measurable parts is complex measurable",
			By(imaginaryMeasurable, realMeasurable, complex_measure_integral.ComplexMeasurableDef.At(Ω, S, f)))
	}),
})}
