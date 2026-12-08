package curve_etale_sheaves

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// DivisorsPresheaf — The divisors on the étale site of the geometric curve are a presheaf of modules over the integers under pullback along the images of closed points: the pullback of a divisor has finite support because a morphism has finite fibres on closed points.
var DivisorsPresheaf = divisorsPresheafThm{family.Add(registry.ProofEntry{
	Name: "DivisorsPresheaf",
	Key:  "prop_c3ad84f5848fd7b4",
	Reading: "The divisors are the functions of finite support among " +
		"all integer functions on the closed points; they are a presheaf " +
		"of modules because a morphism has finite fibres on closed points.",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A).",
		Conclusion: "module_site_presheaf(int_ring, " +
			"    «etaleSite», " +
			"    etale_divisors(«separableField»), " +
			"    «divisorPullback»)",
		Abbrev: Abbrev{
			// The closed points of an object.
			{Name: "divisorPoints", Text: "etale_chart_points(«separableField»)"},
		},
	},
		func(
			a *Argument,
			x Fact,
		) {
			curveX := smooth_curve.ReadGeometricCurve(a, x)
			M := curveX.Ambient
			copresheaf := a.Have(
				"closed points have images along morphisms",
				"site_copresheaf(«etaleSite», «divisorPoints», etale_point_image)",
				By(M, curve_etale_objects.DivisorPointsCopresheaf.Read(x)))
			fibres := a.Have(
				"a morphism has finite fibres on closed points",
				Statement{
					Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
						"∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"f ∈ «etaleSite».morphisms",
						"P ∈ «divisorPoints»(«etaleSite».target(f))",
					},
					Conclusion: "finite({Q:prod(set(A), set(A)) | " +
						"        Q ∈ «divisorPoints»(«etaleSite».source(f)) ∧ etale_point_image(f, Q) = P})",
				},
				Derive(func(b *Argument) {
					f := b.Fix("f")
					b.Fix("P")
					given := b.Assume()
					frame := b.Have(
						"a morphism, and a closed point of its target",
						"f ∈ «etaleSite».morphisms ∧ P ∈ «divisorPoints»(f.target)",
						BySets(given))
					b.Show(
						"the fibre over the given point is finite",
						By(
							frame,
							Read(curve_etale_objects.EtaleMorphismKeepsOrders, x).At(
								b.TermAs[Prod[Set[A], Prod[Set[A], Set[A]]]]("f.target"), f)))
				}))
			modules := a.Have(
				"the integers are a module over themselves at every closed point",
				Statement{
					Binders:    "∀W:prod(set(A), prod(set(A), set(A))). ∀Q:prod(set(A), set(A)).",
					Hypotheses: []string{"W ∈ «etaleSite».objects", "Q ∈ «divisorPoints»(W)"},
					Conclusion: "module_on(int_ring, regular_module(int_ring))",
				},
				By(module.RegularModuleOn.Read(int_real_lift.CommRingOn)))
			constant := a.Have(
				"the module at a closed point is the module at its image",
				Statement{
					Binders: "∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
						"∀Q:prod(set(A), set(A)).",
					Hypotheses: []string{
						"f ∈ «etaleSite».morphisms",
						"Q ∈ «divisorPoints»(«etaleSite».source(f))",
					},
					Conclusion: "regular_module(int_ring) = regular_module(int_ring)",
				},
				Derive(func(b *Argument) {
					b.Fix("f")
					b.Fix("Q")
					b.Assume()
					b.Show(
						"the integers at both",
						Refl())
				}))
			a.Show(
				"the divisors are the integer functions of finite support on the closed "+
					"points, a presheaf of modules as a morphism has finite fibres there",
				Simp(Fwd(EtaleDivisorsDef)),
				By(
					int_real_lift.CommRingOn,
					copresheaf,
					modules,
					constant,
					fibres,
					At(
						pointed_presheaf.FiniteCopresheafFunctionPresheaf,
						a.Term("int_ring"),
						a.Term("«etaleSite»"),
						a.Term("«divisorPoints»"),
						a.Term("etale_point_image⟨A:A⟩"),
						a.Term("λP:prod(set(A), set(A)). regular_module(int_ring)"))))
		}),
})}
