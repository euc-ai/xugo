package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/nonneg_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductFibreWeight — when every x-section of E, weighted by c ≥ 0, has the
// ν-measure of the x-section of F, the product measure of E weighted by c is
// the product measure of F: integrate the weighted section identity in x.
var ProductFibreWeight = productFibreWeightThm{family.Add(registry.ProofEntry{
	Name: "ProductFibreWeight",
	Key:  "prop_b3d51d683dfa652c",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀E F:set(prod(A,B)). " +
			"∀c:real.",
		Hypotheses: []string{
			"measure_on(Ω, S, μ)",
			"&0 ≤ c",
			"∀x:A. x ∈ Ω ⇒ extended_of_real(c) * ν(«sectionAt»(E, x)) = ν(«sectionAt»(F, x))",
		},
		Conclusion: "extended_of_real(c) * product_measure(Ω, S, μ, ν, E) = product_measure(Ω, S, μ, ν, F)",
		Abbrev: Abbrev{
			{Name: "sectionAt", Text: "λE:set(prod(A, B)). λx:A. {y:B | (x, y) ∈ E}"},
		},
	}, func(
		a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], μ *Arrow[Set[A], ExtendedNonnegReal],
		ν *Arrow[Set[B], ExtendedNonnegReal],
		E, F *Expr[Set[Prod[A, B]]], c *Expr[Real], measure, nonnegative, fibres Fact,
	) {
		f := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. ν(«sectionAt»(E, x))")
		scaled := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. extended_of_real(c) * ν(«sectionAt»(E, x))")
		g := a.TermAs[Fun[A, ExtendedNonnegReal]]("λx:A. ν(«sectionAt»(F, x))")
		a.Show(
			"integrate the weighted section identity in the first coordinate",
			Simp(Fwd(product_measure.ProductMeasureDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()))),
			By(
				measure,
				nonnegative,
				fibres,
				nonneg_integral.NonnegIntegralScale.At(Ω, S, μ, f, c),
				nonneg_integral.NonnegIntegralEqOn.At(Ω, S, μ, scaled, g)))
	}),
})}

// ProductMeasureSwap — exchanging the factors does not change the product
// measure of a product event of two σ-finite measures: carried back along
// the swap, the reversed product measure gives every rectangle s × t the mass
// μ(s)ν(t), and a measure on the product σ-algebra is fixed by its rectangles.
var ProductMeasureSwap = productMeasureSwapThm{family.Add(registry.ProofEntry{
	Name: "ProductMeasureSwap",
	Key:  "prop_c1b047c6e0258ee4",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀E:set(prod(A,B)).",
		Hypotheses: []string{
			"sigma_finite_on(Ω, S, μ)",
			"sigma_finite_on(V, T, ν)",
			"E ∈ product_sigma(Ω, S, V, T)",
		},
		Conclusion: "product_measure(Ω, S, μ, ν, E) = product_measure(V, T, ν, μ, «swapPre»(Ω, V, E))",
		Abbrev: Abbrev{
			{Name: "pairSwap", Text: "λp:prod(B, A). (snd(p), fst(p))"},
			{Name: "swapPre", Text: "λΩ:set(A). λV:set(B). λE:set(prod(A, B)). " +
				"    preimage_on(set_cross(V, Ω), «pairSwap», E)"},
		},
	}, func(
		a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], μ *Arrow[Set[A], ExtendedNonnegReal],
		V *Expr[Set[B]], T *Expr[Set[Set[B]]], ν *Arrow[Set[B], ExtendedNonnegReal],
		E *Expr[Set[Prod[A, B]]], first, second, event Fact,
	) {
		type forward = Prod[A, B]
		type reverse = Prod[B, A]
		carrier := a.TermAs[Set[forward]]("set_cross(Ω, V)")
		revCarrier := a.TermAs[Set[reverse]]("set_cross(V, Ω)")
		events := a.TermAs[Set[Set[forward]]]("product_sigma(Ω, S, V, T)")
		revEvents := a.TermAs[Set[Set[reverse]]]("product_sigma(V, T, Ω, S)")
		revMass := a.TermAs[Fun[Set[reverse], ExtendedNonnegReal]]("product_measure(V, T, ν, μ)")
		swap := a.TermAs[Fun[reverse, forward]]("«pairSwap»")
		push := a.TermAs[Fun[Set[forward], ExtendedNonnegReal]](
			"pushforward_measure(set_cross(V, Ω), product_measure(V, T, ν, μ), «pairSwap»)")
		measures := a.Have(
			"each sigma-finite factor is a measure",
			"measure_on(Ω, S, μ) ∧ measure_on(V, T, ν)",
			By(
				first,
				second,
				measure_space.SigmaFiniteDef.At(Ω, S, μ),
				measure_space.SigmaFiniteDef.At(V, T, ν)))
		sigmas := a.Have(
			"both collections are sigma algebras",
			"sigma_algebra_on(Ω, S) ∧ sigma_algebra_on(V, T)",
			By(
				measures,
				measure_space.MeasureSigmaAlgebra.At(Ω, S, μ),
				measure_space.MeasureSigmaAlgebra.At(V, T, ν)))
		pushMeasure := a.Have(
			"swapping the reverse product transports a measure",
			"measure_on(set_cross(Ω, V), "+
				"    product_sigma(Ω, S, V, T), "+
				"    pushforward_measure(set_cross(V, Ω), product_measure(V, T, ν, μ), «pairSwap»))",
			By(
				first,
				measures,
				sigmas,
				product_measure.ProductMeasureOn.At(V, T, ν, Ω, S, μ),
				measurable_space.ProductSigmaProjections.At(Ω, S, V, T),
				measurable_space.ProductSigmaSwap.At(Ω, S, V, T),
				measure_space.PushforwardMeasure.At(revCarrier, revEvents, revMass, carrier, events, swap)))
		rectangles := a.Have(
			"the transported measure gives the product mass on rectangles",
			Statement{
				Binders: "∀s:set(A). ∀t:set(B).",
				Hypotheses: []string{
					"s ∈ S",
					"t ∈ T",
				},
				Conclusion: "pushforward_measure(set_cross(V, Ω), " +
					"    product_measure(V, T, ν, μ), " +
					"    «pairSwap», " +
					"    set_cross(s, t)) = " +
					"μ(s) * ν(t)",
			},
			Derive(func(b *Argument) {
				s, t := b.FixAs[Set[A]]("s"), b.FixAs[Set[B]]("t")
				rectangle := b.Assume()
				inside := b.Have(
					"both sides lie in their factor carriers",
					"s ⊆ Ω ∧ t ⊆ V",
					BySets(
						rectangle,
						sigmas,
						sigma_algebra.SigmaAlgebraOnDef.At(Ω, S),
						sigma_algebra.SigmaAlgebraOnDef.At(V, T)))
				preimage := b.Have(
					"swapping a rectangle exchanges its sides",
					"«swapPre»(Ω, V, set_cross(s, t)) = set_cross(t, s)",
					BySets(
						inside,
						set_product.InCross.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						set_product.InCrossProjections.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]())))
				b.Show(
					"the reversed rectangle has the same product mass",
					By(
						rectangle,
						preimage,
						measures,
						measure_space.MeasureOn.At(Ω, S, μ),
						product_measure.ProductMeasureRectangle.At(V, T, ν, μ, t, s),
						extended_nonneg_real.MulComm.At(ν.Apply(t), μ.Apply(s)),
						measure_space.PushforwardMeasureDef.At(
							revCarrier, revMass, swap, b.TermAs[Set[forward]]("set_cross(s, t)"))))
			}))
		equal := a.Have(
			"the rectangle masses determine the transported measure",
			"pushforward_measure(set_cross(V, Ω), product_measure(V, T, ν, μ), «pairSwap», E) = "+
				"product_measure(Ω, S, μ, ν, E)",
			By(
				first,
				second,
				pushMeasure,
				rectangles,
				event,
				product_measure.ProductMeasureUnique.At(Ω, S, μ, V, T, ν, push, E)))
		a.Show(
			"read the transported mass as a preimage mass",
			By(equal, measure_space.PushforwardMeasureDef.At(revCarrier, revMass, swap, E)))
	}),
})}

// SwappedSection — the y-section of a product event carried back along the
// swap is the set of x with (x, y) in the event.
var SwappedSection = swappedSectionThm{family.Add(registry.ProofEntry{
	Name: "SwappedSection",
	Key:  "prop_83135b2f140906fa",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀V:set(B). ∀T:set(set(B)). ∀E:set(prod(A, B)). ∀y:B.",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"sigma_algebra_on(V, T)",
			"E ∈ product_sigma(Ω, S, V, T)",
			"y ∈ V",
		},
		Conclusion: "{x:A | (y, x) ∈ preimage_on(set_cross(V, Ω), «pairSwap», E)} = {x:A | (x, y) ∈ E}",
		Abbrev: Abbrev{
			{Name: "pairSwap", Text: "λp:prod(B, A). (snd(p), fst(p))"},
		},
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], V *Expr[Set[B]], T *Expr[Set[Set[B]]],
		E *Expr[Set[Prod[A, B]]], y *Expr[B], sigma, reverseSigma, event, inV Fact) {
		carrier := a.TermAs[Set[Prod[A, B]]]("set_cross(Ω, V)")
		events := a.TermAs[Set[Set[Prod[A, B]]]]("product_sigma(Ω, S, V, T)")
		contained := a.Have(
			"the event lies in the product carrier",
			"E ⊆ set_cross(Ω, V)",
			BySets(
				sigma,
				reverseSigma,
				event,
				measurable_space.ProductSigmaProjections.At(Ω, S, V, T),
				sigma_algebra.SigmaAlgebraOnDef.At(carrier, events)))
		a.Do(Simp(Fwd(set_basic.Extension)))
		x := a.FixAs[A]("x")
		a.Show(
			"swapping the ordered pair identifies the sections",
			BySets(
				contained,
				inV,
				set_product.InCross.At(Ω, V, x, y),
				set_product.InCross.At(V, Ω, y, x),
				pairs.Fst.At(y, x),
				pairs.Snd.At(y, x)))
	}),
})}

// ReverseSectionMeasurable — a product event has measurable sections in the
// first factor as well: the y-section is the section of the swapped event,
// an event of the reversed product.
var ReverseSectionMeasurable = reverseSectionMeasurableThm{family.Add(registry.ProofEntry{
	Name: "ReverseSectionMeasurable",
	Key:  "prop_a9d7376b101d7c5a",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). ∀S:set(set(A)). ∀V:set(B). ∀T:set(set(B)). ∀E:set(prod(A, B)). ∀y:B.",
		Hypotheses: []string{
			"sigma_algebra_on(Ω, S)",
			"sigma_algebra_on(V, T)",
			"y ∈ V",
			"E ∈ product_sigma(Ω, S, V, T)",
		},
		Conclusion: "{x:A | (x, y) ∈ E} ∈ S",
		Abbrev: Abbrev{
			{Name: "pairSwap", Text: "λp:prod(B, A). (snd(p), fst(p))"},
			{Name: "swapPre", Text: "λΩ:set(A). λV:set(B). λE:set(prod(A, B)). " +
				"    preimage_on(set_cross(V, Ω), «pairSwap», E)"},
		},
	}, func(a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], V *Expr[Set[B]], T *Expr[Set[Set[B]]],
		E *Expr[Set[Prod[A, B]]], y *Expr[B], sigma, reverseSigma, inV, event Fact) {
		preimage := a.TermAs[Set[Prod[B, A]]]("«swapPre»(Ω, V, E)")
		reverseEvent := a.Have(
			"the swapped preimage is a reverse product event",
			"«swapPre»(Ω, V, E) ∈ product_sigma(V, T, Ω, S)",
			By(
				sigma,
				reverseSigma,
				event,
				measurable_space.ProductSigmaSwap.At(Ω, S, V, T),
				measurable_space.MeasurableMapDef.At(
					a.TermAs[Set[Prod[B, A]]]("set_cross(V, Ω)"),
					a.TermAs[Set[Set[Prod[B, A]]]]("product_sigma(V, T, Ω, S)"),
					a.TermAs[Set[Prod[A, B]]]("set_cross(Ω, V)"),
					a.TermAs[Set[Set[Prod[A, B]]]]("product_sigma(Ω, S, V, T)"),
					a.TermAs[Fun[Prod[B, A], Prod[A, B]]]("«pairSwap»"))))
		inside := a.Have(
			"events in the second factor lie in its carrier",
			"T ⊆ {J:set(B) | J ⊆ V}",
			By(reverseSigma, sigma_algebra.SigmaAlgebraOnDef.At(V, T)))
		a.Show(
			"the section is a first-factor event after swapping coordinates",
			By(
				sigma,
				reverseSigma,
				inV,
				event,
				reverseEvent,
				inside,
				SwappedSection.At(Ω, S, V, T, E, y),
				product_measure.ProductSectionMeasurable.At(V, T, Ω, S, preimage, y)))
	}),
})}

// ReverseFibreWeight — the same weighted comparison through the sections in
// the first factor: when c times the μ-measure of every y-section of E is the
// μ-measure of the y-section of F, then c times the product measure of E is
// the product measure of F. Swapping the factors turns y-sections into
// x-sections of the reversed product (ProductMeasureSwap).
var ReverseFibreWeight = reverseFibreWeightThm{family.Add(registry.ProofEntry{
	Name: "ReverseFibreWeight",
	Key:  "prop_da134810b4c312af",
	Build: family.Theorem(Statement{
		Binders: "∀Ω:set(A). " +
			"∀S:set(set(A)). " +
			"∀μ:(set(A) → extended_nonneg_real). " +
			"∀V:set(B). " +
			"∀T:set(set(B)). " +
			"∀ν:(set(B) → extended_nonneg_real). " +
			"∀E F:set(prod(A,B)). " +
			"∀c:real.",
		Hypotheses: []string{
			"sigma_finite_on(Ω, S, μ)",
			"sigma_finite_on(V, T, ν)",
			"E ∈ product_sigma(Ω, S, V, T)",
			"F ∈ product_sigma(Ω, S, V, T)",
			"&0 ≤ c",
			"∀y:B. y ∈ V ⇒ extended_of_real(c) * μ({x:A | (x, y) ∈ E}) = μ({x:A | (x, y) ∈ F})",
		},
		Conclusion: "extended_of_real(c) * product_measure(Ω, S, μ, ν, E) = product_measure(Ω, S, μ, ν, F)",
		Abbrev: Abbrev{
			{Name: "pairSwap", Text: "λp:prod(B, A). (snd(p), fst(p))"},
			{Name: "swapPre", Text: "λΩ:set(A). λV:set(B). λE:set(prod(A, B)). " +
				"    preimage_on(set_cross(V, Ω), «pairSwap», E)"},
		},
	}, func(
		a *Argument, Ω *Expr[Set[A]], S *Expr[Set[Set[A]]], μ *Arrow[Set[A], ExtendedNonnegReal],
		V *Expr[Set[B]], T *Expr[Set[Set[B]]], ν *Arrow[Set[B], ExtendedNonnegReal],
		E, F *Expr[Set[Prod[A, B]]], c *Expr[Real], first, second, eventE, eventF, nonnegative, fibres Fact,
	) {
		reverseE := a.TermAs[Set[Prod[B, A]]]("«swapPre»(Ω, V, E)")
		reverseF := a.TermAs[Set[Prod[B, A]]]("«swapPre»(Ω, V, F)")
		measures := a.Have(
			"both sigma-finite factors are measures",
			"measure_on(Ω, S, μ) ∧ measure_on(V, T, ν)",
			By(
				first,
				second,
				measure_space.SigmaFiniteDef.At(Ω, S, μ),
				measure_space.SigmaFiniteDef.At(V, T, ν)))
		sigmas := a.Have(
			"both factor event collections are sigma algebras",
			"sigma_algebra_on(Ω, S) ∧ sigma_algebra_on(V, T)",
			By(
				measures,
				measure_space.MeasureSigmaAlgebra.At(Ω, S, μ),
				measure_space.MeasureSigmaAlgebra.At(V, T, ν)))
		swapped := a.Have(
			"the same section identity holds in the reversed product",
			Statement{
				Binders: "∀y:B.",
				Hypotheses: []string{
					"y ∈ V",
				},
				Conclusion: "extended_of_real(c) * μ({x:A | (y, x) ∈ «swapPre»(Ω, V, E)}) = " +
					"μ({x:A | (y, x) ∈ «swapPre»(Ω, V, F)})",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[B]("y")
				inV := b.Assume()
				b.Show(
					"swapping the product recovers the original sections",
					By(
						sigmas,
						inV,
						eventE,
						eventF,
						SwappedSection.At(Ω, S, V, T, E, y),
						SwappedSection.At(Ω, S, V, T, F, y),
						fibres.At(y)))
			}))
		a.Show(
			"integrating with the factors reversed gives the weighted mass identity",
			By(
				first,
				second,
				eventE,
				eventF,
				nonnegative,
				measures,
				swapped,
				ProductMeasureSwap.At(Ω, S, μ, V, T, ν, E),
				ProductMeasureSwap.At(Ω, S, μ, V, T, ν, F),
				ProductFibreWeight.At(V, T, ν, μ, reverseE, reverseF, c)))
	}),
})}
