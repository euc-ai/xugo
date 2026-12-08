// chart_ideals.go — fractional ideals under extension of the constants. The
// chart over l of a fractional ideal U over a subring S is its span over the
// chart of S: scaling U scales its chart, an invertible U has an invertible
// chart, and the chart of a product is the product of the charts. Nothing here
// asks l to be algebraic over anything.

package constant_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantChartScale — the chart of a scaled set is the scaled chart:
// multiplication by an element of the field is linear over l, and a linear map
// carries the span of a set onto the span of its image.
var ConstantChartScale = constantChartScaleThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartScale",
	Key:  "prop_e685a3ef4afb946b",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l U:set(A). ∀a:A.",
		Hypotheses: []string{
			"subfield(M, l)",
			"a ∈ M.carrier",
			"U ⊆ M.carrier",
		},
		Conclusion: "«chart»(image(M.mul(a), U)) = image(M.mul(a), «chart»(U))",
	}, func(
		arg *Argument,
		M field.FieldFact[on.M],
		l, U *Expr[Set[A]],
		a *Expr[A],
		lSubfield, aIn, uIn Fact,
	) {
		ring := arg.TermAs[RingOps[A]]("field_ring(M)")
		ambient := arg.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
		linear := arg.Have(
			"multiplication by a is linear over l",
			"module_homomorphism(«scalars»(l), «ambient», «ambient», M.mul(a))",
			By(lSubfield, field_extension.MultiplicationLinear.Read(M).At(l, arg.MemberOf[on.M](a, aIn))))
		arg.Show(
			"a linear map carries the span of U onto the span of its image",
			Unfold(ConstantChartDef),
			By(
				linear,
				uIn,
				linear_independence.HomSpan.At(
					arg.TermAs[RingOps[A]]("«scalars»(l)"), ambient, ambient, arg.TermAs[Fun[A, A]]("M.mul(a)"), U),
				module_record.RegularModuleDef.At(ring),
				field.FieldRingDef.At(arg.TermAs[FieldOps[A]]("M"))))
	}),
})}

// ConstantChartInvertible — the chart over l of an invertible fractional
// ideal over S is an invertible fractional ideal over the chart of S: it is
// the span of the ideal over the larger ring, and extending the ring keeps an
// ideal invertible.
var ConstantChartInvertible = constantChartInvertibleThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartInvertible",
	Key:  "prop_41ec3d12d654a3ee",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S U:set(A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"subring(field_ring(M), S)",
			"invertible_fractional(field_ring(M), S, U)",
		},
		Conclusion: "invertible_fractional(field_ring(M), «chart»(S), «chart»(U))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		l, S, U *Expr[Set[A]],
		lSubfield, ringS, invertible Fact,
	) {
		module := a.Have(
			"U is a submodule over S",
			"submodule(«scalars»(S), «ambient», U)",
			By(
				invertible,
				fractional_ideal.InvertibleFractionalDef.At(a.TermAs[RingOps[A]]("field_ring(M)"), S, U)))
		spans := a.Have(
			"over the chart of S, U spans its own chart",
			"«span»(«chart»(S), U) = «chart»(U)",
			By(
				lSubfield,
				ringS,
				module,
				set_order.SubsetRefl.At(U),
				submodule.SpanOfSubmodule.At(
					a.TermAs[RingOps[A]]("«scalars»(S)"), a.TermAs[module_record.ModuleOps[A, A]]("«ambient»"), U),
				ConstantChartSpan.Read(M).At(l, S, U, U)))
		a.Show(
			"extending the ring of an invertible ideal keeps it invertible",
			By(
				lSubfield,
				ringS,
				invertible,
				spans,
				ConstantChartSubring.Read(M).At(l, S),
				subring_localization.ExtensionOfInvertible.Read(M).At(S, a.TermAs[Set[A]]("«chart»(S)"), U)))
	}),
})}

// ConstantChartFractionalMul — the chart over l of a product of fractional
// ideals over S is the product of their charts over the chart of S: each chart
// is a span over the larger ring, and spanning over a larger ring commutes with
// the product.
var ConstantChartFractionalMul = constantChartFractionalMulThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartFractionalMul",
	Key:  "prop_5ce1a439d525a43e",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S U V:set(A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"subring(field_ring(M), S)",
			"submodule(«scalars»(S), «ambient», U)",
			"submodule(«scalars»(S), «ambient», V)",
		},
		Conclusion: "«chart»(fractional_mul(field_ring(M), S, U, V)) = " +
			"fractional_mul(field_ring(M), «chart»(S), «chart»(U), «chart»(V))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		l, S, U, V *Expr[Set[A]],
		lSubfield, ringS, moduleU, moduleV Fact,
	) {
		scalars := a.TermAs[RingOps[A]]("«scalars»(S)")
		ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
		product := a.TermAs[Set[A]]("fractional_mul(field_ring(M), S, U, V)")
		inField := a.Have(
			"U and V lie in the field",
			"U ⊆ M.carrier ∧ V ⊆ M.carrier",
			By(
				moduleU,
				moduleV,
				submodule.SubmoduleSubset.At(scalars, ambient, U),
				submodule.SubmoduleSubset.At(scalars, ambient, V)))
		moduleProduct := a.Have(
			"their product is a submodule over S",
			"submodule(«scalars»(S), «ambient», fractional_mul(field_ring(M), S, U, V))",
			By(ringS, inField, fractional_ideal.FractionalMulSubmodule.Read(M).At(S, U, V)))
		spans := a.Have(
			"over the chart of S, U, V and their product span their charts",
			"«span»(«chart»(S), U) = «chart»(U) ∧ "+
				"«span»(«chart»(S), V) = «chart»(V) ∧ "+
				"«span»(«chart»(S), fractional_mul(field_ring(M), S, U, V)) = "+
				"«chart»(fractional_mul(field_ring(M), S, U, V))",
			By(
				lSubfield,
				ringS,
				moduleU,
				moduleV,
				moduleProduct,
				set_order.SubsetRefl.At(U),
				set_order.SubsetRefl.At(V),
				set_order.SubsetRefl.At(product),
				submodule.SpanOfSubmodule.At(scalars, ambient, U),
				submodule.SpanOfSubmodule.At(scalars, ambient, V),
				submodule.SpanOfSubmodule.At(scalars, ambient, product),
				ConstantChartSpan.Read(M).At(l, S, U, U),
				ConstantChartSpan.Read(M).At(l, S, V, V),
				ConstantChartSpan.Read(M).At(l, S, product, product)))
		a.Show(
			"spanning over the chart of S commutes with the product",
			By(
				lSubfield,
				ringS,
				inField,
				spans,
				ConstantChartSubring.Read(M).At(l, S),
				subring_localization.ExtensionOfProduct.Read(M).At(S, a.TermAs[Set[A]]("«chart»(S)"), U, V)))
	}),
})}
