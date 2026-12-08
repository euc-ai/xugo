// chart_spans.go — the chart of a subset S of the field over a subfield l,
// its span over l. It is the least submodule over l holding S, it grows with l,
// and it holds every combination of elements of l with coefficients in S. A
// multiplier carrying S into a submodule over l carries the chart of S there,
// so the products of two charts lie where the products of the two sets do: the
// chart of a subring is a subring holding l, and charting commutes with
// adjoining an element, with spans over a subring and with sums. The chart of
// a subfield K lies in the composite K(l), and is that composite when l is
// algebraic over K. Nothing here asks l to be finite or algebraic over the
// constants.

package constant_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantChartSubmodule — the chart over a subfield l of a subset of the field
// is a submodule over l holding the subset: it is the span of the subset over
// l, and the field is a module over l.
var ConstantChartSubmodule = constantChartSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartSubmodule",
	Key:  "prop_c6b42b64533cf35f",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S:set(A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"S ⊆ M.carrier",
		},
		Conclusion: "module_on(«scalars»(l), «ambient») ∧ " +
			"submodule(«scalars»(l), «ambient», «chart»(S)) ∧ " +
			"S ⊆ «chart»(S)",
	},
		func(a *Argument, M field.FieldFact[on.M], l, S *Expr[Set[A]], lSubfield, SInField Fact) {
			m := a.TermAs[FieldOps[A]]("M")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			a.Show(
				"a span over a subfield of the field",
				Unfold(ConstantChartDef),
				By(
					M,
					lSubfield,
					SInField,
					field_extension.SubfieldScalars.At(m, l),
					submodule.SpanSubmodule.At(lScalars, ambient, S),
					submodule.SubsetSpan.At(lScalars, ambient, S)))
		}),
})}

// ConstantChartLeast — the chart of T lies in every submodule over l holding T:
// it is the span of T over l, their meet.
var ConstantChartLeast = constantChartLeastThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartLeast",
	Key:  "prop_b3bee58a9422886c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀l T N:set(A).",
		Hypotheses: []string{
			"submodule(restrict_ring(R, l), regular_module(R), N)",
			"T ⊆ N",
		},
		Conclusion: "constant_chart(R, l, T) ⊆ N",
	},
		func(a *Argument, R *Expr[RingOps[A]], l, T, N *Expr[Set[A]], submoduleN, TInN Fact) {
			a.Show(
				"the chart is the span over l",
				Unfold(ConstantChartDef),
				By(
					submoduleN,
					TInN,
					submodule.SpanLeast.At(
						a.TermAs[RingOps[A]]("restrict_ring(R, l)"),
						a.TermAs[module_record.ModuleOps[A, A]]("regular_module(R)"),
						T,
						N)))
		}),
})}

// ConstantChartOfZero — the chart over l of a set of zeros is zero: the zero
// submodule over l holds the set, so it holds the chart.
var ConstantChartOfZero = constantChartOfZeroThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartOfZero",
	Key:  "prop_6ffa3fde8e0e1596",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S:set(A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"S ⊆ {M.zero}",
		},
		Conclusion: "«chart»(S) ⊆ {M.zero}",
	}, func(a *Argument, M field.FieldFact[on.M], l, S *Expr[Set[A]], lSubfield, SZero Fact) {
		m := a.TermAs[FieldOps[A]]("M")
		a.Show(
			"zero is a submodule over l holding S, so it holds the chart of S",
			By(
				M,
				lSubfield,
				SZero,
				field_extension.SubfieldScalars.At(m, l),
				submodule.ZeroSubmodule.At(
					a.TermAs[RingOps[A]]("«scalars»(l)"),
					a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")),
				ConstantChartLeast.At(a.TermAs[RingOps[A]]("field_ring(M)"), l, S, a.TermAs[Set[A]]("{M.zero}"))))
	}),
})}

// ConstantChartScalarMono — the chart over a field of constants k lies in the
// chart over any larger l: every submodule over l is one over k, so the
// submodules whose meet is the chart over l are among those whose meet is the
// chart over k.
var ConstantChartScalarMono = constantChartScalarMonoThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartScalarMono",
	Key:  "prop_e3df9c337c72e649",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀k l S:set(A).",
		Hypotheses: []string{"k ⊆ l"},
		Conclusion: "constant_chart(R, k, S) ⊆ constant_chart(R, l, S)",
	}, func(a *Argument, R *Expr[RingOps[A]], k, l, S *Expr[Set[A]], included Fact) {
		restrict := a.Have(
			"a submodule over l is a submodule over k",
			Statement{
				Binders:    "∀N:set(A).",
				Hypotheses: []string{"submodule(restrict_ring(R, l), regular_module(R), N)"},
				Conclusion: "submodule(restrict_ring(R, k), regular_module(R), N)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("N")
				overL := b.Assume()
				b.Show(
					"restrict the scalar action to k",
					By(
						included,
						submodule.SubmoduleRestrictScalars.Read(overL).At(b.TermAs[RingOps[A]]("restrict_ring(R, k)"))))
			}))
		a.Show(
			"each chart is the meet of the submodules holding S, over k a meet of more of them",
			Unfold(ConstantChartDef),
			Unfold(submodule.ModuleSpanDef),
			BySets(restrict))
	}),
})}

// ConstantChartOfChart — over a subring l holding k, the chart of the chart of
// S over k is the chart of S: a span over l absorbs a span over the smaller
// scalars k.
var ConstantChartOfChart = constantChartOfChartThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartOfChart",
	Key:  "prop_98cbe4944622312",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k l S:set(A).",
		Hypotheses: []string{
			"subring(field_ring(M), l)",
			"k ⊆ l",
			"S ⊆ M.carrier",
		},
		Conclusion: "«chart»(«chartOver»(k, S)) = «chart»(S)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, l, S *Expr[Set[A]],
		subringL, kInL, SInField Fact,
	) {
		a.Show(
			"over l the span of S and the span of its k-span agree",
			Unfold(ConstantChartDef),
			By(
				subringL,
				kInL,
				SInField,
				fractional_ideal.FieldModuleOn.Read(M).At(l),
				submodule.SpanOfSubringSpan.At(
					a.TermAs[RingOps[A]]("«scalars»(l)"),
					a.TermAs[module_record.ModuleOps[A, A]]("«ambient»"),
					a.TermAs[RingOps[A]]("«scalars»(k)"),
					S)))
	}),
})}

// ConstantChartCombination — a combination of elements of l with coefficients
// in S lies in the chart of S: each term is an element of S times a scalar from
// l, and the chart is a submodule over l holding S.
var ConstantChartCombination = constantChartCombinationThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartCombination",
	Key:  "prop_f9415a77552d3888",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S E:set(A). ∀c:(A → A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"S ⊆ M.carrier",
			"finite(E)",
			"E ⊆ l",
			"∀e:A. e ∈ E ⇒ c(e) ∈ S",
		},
		Conclusion: "module_sum(M.add, M.zero, E, λe:A. c(e) * e) ∈ «chart»(S)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			l, S, E *Expr[Set[A]],
			c *Arrow[A, A],
			lSubfield, SInField, finiteE, EInL, coefficients Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			chart := a.TermAs[Set[A]]("«chart»(S)")
			chartData := a.Conjuncts(
				GroupPremises(M, lSubfield, SInField, ConstantChartSubmodule.At(m, l, S)),
				"the field is a module over l",
				"the chart is a submodule",
				"the chart holds S")
			lModule, chartSubmodule, SInChart := chartData[0], chartData[1], chartData[2]
			terms := a.Have(
				"each c(e) * e lies in the chart",
				"∀e:A. e ∈ E ⇒ c(e) * e ∈ «chart»(S)",
				Derive(func(b *Argument) {
					e := b.FixAs[A]("e")
					inE := b.Assume()
					members := b.Have(
						"e is a scalar, and c(e) lies in the chart, both in the field",
						"e ∈ l ∧ c(e) ∈ «chart»(S) ∧ e ∈ M.carrier ∧ c(e) ∈ M.carrier",
						BySets(inE, EInL, coefficients.At(e), SInField, SInChart, lSubfield, field.SubfieldSubset.At(m, l)))
					swap := b.Have(
						"the product commutes",
						"c(e) * e = e * c(e)",
						ByArith(M, members))
					b.Show(
						"the chart is closed under scalars from l",
						swap.Rw(),
						By(
							members,
							chartSubmodule,
							submodule.SubmoduleSmul.At(lScalars, ambient, chart, e, b.TermAs[A]("c(e)"))))
				}))
			a.Show(
				"the chart is closed under finite sums",
				By(
					finiteE,
					terms,
					chartSubmodule,
					lModule,
					submodule.SubmoduleModuleSum.At(
						lScalars, ambient, chart, E, a.TermAs[Fun[A, A]]("λe:A. c(e) * e"))))
		}),
})}

// ConstantChartMultiplier — a multiplier taking X into a submodule Z over l
// takes the chart of X into Z: its preimage of Z is a submodule over l holding
// X.
var ConstantChartMultiplier = constantChartMultiplierThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartMultiplier",
	Key:  "prop_ffd9a8e5308073c4",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l X Z:set(A). ∀y u:A.",
		Hypotheses: []string{
			"subfield(M, l)",
			"submodule(«scalars»(l), «ambient», Z)",
			"y ∈ M.carrier",
			"X ⊆ M.carrier",
			"∀x:A. x ∈ X ⇒ y * x ∈ Z",
			"u ∈ «chart»(X)",
		},
		Conclusion: "y * u ∈ Z",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			l, X, Z *Expr[Set[A]],
			y, u *Expr[A],
			lSubfield, ZSubmodule, yInField, XInField, multiples, inChart Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			preimage := a.TermAs[Set[A]]("preimage_on(M.carrier, M.mul(y), Z)")
			preimageSubmodule := a.Have(
				"the preimage of Z under multiplication by y is a submodule",
				"submodule(«scalars»(l), «ambient», preimage_on(M.carrier, M.mul(y), Z))",
				By(
					M,
					lSubfield,
					yInField,
					ZSubmodule,
					field_extension.MultiplicationLinear.At(m, l, y),
					module_homomorphism.HomPreimageSubmodule.At(
						lScalars, ambient, ambient, a.TermAs[Fun[A, A]]("M.mul(y)"), Z)))
			XInPreimage := a.Have(
				"X lies in the preimage",
				"X ⊆ preimage_on(M.carrier, M.mul(y), Z)",
				BySets(XInField, multiples))
			inPreimage := a.Have(
				"the chart of X lies in the preimage",
				"«chart»(X) ⊆ preimage_on(M.carrier, M.mul(y), Z)",
				By(
					preimageSubmodule,
					XInPreimage,
					ConstantChartLeast.At(a.TermAs[RingOps[A]]("field_ring(M)"), l, X, preimage)))
			a.Show(
				"so y takes u into Z",
				BySets(inChart, inPreimage))
		}),
})}

// ConstantChartProduct — when the products of X and Y lie in a submodule Z over
// l, so do the products of their charts: each y in Y multiplies the chart of X
// into Z (ConstantChartMultiplier), so each u in the chart of X multiplies Y
// into Z, and so the chart of Y.
var ConstantChartProduct = constantChartProductThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartProduct",
	Key:  "prop_2b81a71ec2ed921a",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l X Y Z:set(A). ∀u v:A.",
		Hypotheses: []string{
			"subfield(M, l)",
			"submodule(«scalars»(l), «ambient», Z)",
			"X ⊆ M.carrier",
			"Y ⊆ M.carrier",
			"∀x y:A. x ∈ X ∧ y ∈ Y ⇒ x * y ∈ Z",
			"u ∈ «chart»(X)",
			"v ∈ «chart»(Y)",
		},
		Conclusion: "u * v ∈ Z",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			l, X, Y, Z *Expr[Set[A]],
			u, v *Expr[A],
			lSubfield, ZSubmodule, XInField, YInField, products, uInChart, vInChart Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			chartX := a.TermAs[Set[A]]("«chart»(X)")
			chartXData := a.Conjuncts(
				GroupPremises(M, lSubfield, XInField, ConstantChartSubmodule.At(m, l, X)),
				"the field is a module over l",
				"the chart of X is a submodule",
				"the chart of X holds X")
			chartInField := a.Have(
				"the chart of X lies in the field",
				"«chart»(X) ⊆ M.carrier",
				By(chartXData[1], submodule.SubmoduleSubset.At(lScalars, ambient, chartX)))
			uInField := a.Have(
				"u lies in the field",
				"u ∈ M.carrier",
				BySets(uInChart, chartInField))
			fromRight := a.Have(
				"each y of Y multiplies the chart of X into Z",
				"∀y:A. y ∈ Y ⇒ y * u ∈ Z",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					inY := b.Assume()
					yMember := b.Have(
						"y lies in the field",
						"y ∈ M.carrier",
						BySets(inY, YInField))
					multiples := b.Have(
						"y multiplies X into Z",
						"∀x:A. x ∈ X ⇒ y * x ∈ Z",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							inX := c.Assume()
							xMember := c.Have(
								"x lies in the field",
								"x ∈ M.carrier",
								BySets(inX, XInField))
							swap := c.Have(
								"the product commutes",
								"y * x = x * y",
								ByArith(M, yMember, xMember))
							c.Show(
								"the products lie in Z",
								swap.Rw(),
								By(inX, inY, products.At(x, y)))
						}))
					b.Show(
						"multiplying by y is linear, and X spans the chart",
						By(
							M,
							lSubfield,
							ZSubmodule,
							yMember,
							XInField,
							multiples,
							uInChart,
							ConstantChartMultiplier.At(m, l, X, Z, y, u)))
				}))
			multiples := a.Have(
				"u multiplies Y into Z",
				"∀y:A. y ∈ Y ⇒ u * y ∈ Z",
				Derive(func(b *Argument) {
					y := b.FixAs[A]("y")
					inY := b.Assume()
					yMember := b.Have(
						"y lies in the field",
						"y ∈ M.carrier",
						BySets(inY, YInField))
					swap := b.Have(
						"the product commutes",
						"u * y = y * u",
						ByArith(M, uInField, yMember))
					b.Show(
						"the product commutes, and y multiplies the chart of X into Z",
						swap.Rw(),
						By(inY, fromRight.At(y)))
				}))
			a.Show(
				"and u multiplies the chart of Y into Z",
				By(
					M,
					lSubfield,
					ZSubmodule,
					uInField,
					YInField,
					vInChart,
					multiples,
					ConstantChartMultiplier.At(m, l, Y, Z, u, v)))
		}),
})}

// ConstantChartOverChart — when S multiplies X into itself, the chart of X is a
// submodule over the chart of S: the products of S and X lie in the chart of X,
// a submodule over l, so the products of their charts do
// (ConstantChartProduct).
var ConstantChartOverChart = constantChartOverChartThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartOverChart",
	Key:  "prop_db6b5331a4989aa1",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S X:set(A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"S ⊆ M.carrier",
			"X ⊆ M.carrier",
			"∀s x:A. s ∈ S ∧ x ∈ X ⇒ s * x ∈ X",
		},
		Conclusion: "submodule(«scalars»(«chart»(S)), «ambient», «chart»(X))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			l, S, X *Expr[Set[A]],
			lSubfield, SInField, XInField, multiplied Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			chartScalars := a.TermAs[RingOps[A]]("«scalars»(«chart»(S))")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			chartX := a.TermAs[Set[A]]("«chart»(X)")
			overL := a.Conjuncts(
				GroupPremises(M, lSubfield, XInField, ConstantChartSubmodule.At(m, l, X)),
				"the field is a module over l",
				"the chart of X is a submodule over l",
				"it holds X")
			products := a.Have(
				"the chart of S multiplies the chart of X into itself",
				"∀u v:A. u ∈ «chart»(S) ∧ v ∈ «chart»(X) ⇒ u * v ∈ «chart»(X)",
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					v := b.FixAs[A]("v")
					members := b.Assume()
					productsOfX := b.Have(
						"products of S and X lie in the chart of X",
						"∀s x:A. s ∈ S ∧ x ∈ X ⇒ s * x ∈ «chart»(X)",
						BySets(multiplied, overL[2]))
					b.Show(
						"the product is bilinear over l",
						By(
							M,
							lSubfield,
							overL[1],
							SInField,
							XInField,
							members,
							productsOfX,
							ConstantChartProduct.Read(M).At(l, S, X, chartX, u, v)))
				}))
			a.Show(
				"a subgroup closed under the scalars",
				By(
					submodule.SubmoduleSubgroup.Read(overL[1]),
					products,
					submodule.SubmoduleDef.At(chartScalars, ambient, chartX)))
		}),
})}

// ConstantChartSubring — the chart over l of a subring S of the field is a
// subring holding l and S: S multiplies itself into itself, so its chart is a
// submodule over itself, closed under products; it holds the one of S, and so
// every element of l, a multiple of one.
var ConstantChartSubring = constantChartSubringThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartSubring",
	Key:  "prop_210b73379141f578",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S:set(A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"subring(field_ring(M), S)",
		},
		Conclusion: "subring(field_ring(M), «chart»(S)) ∧ l ⊆ «chart»(S) ∧ S ⊆ «chart»(S)",
	},
		func(a *Argument, M field.FieldFact[on.M], l, S *Expr[Set[A]], lSubfield, subringS Fact) {
			m := a.TermAs[FieldOps[A]]("M")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			lScalars := a.TermAs[RingOps[A]]("restrict_ring(field_ring(M), l)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(M))")
			chartScalars := a.TermAs[RingOps[A]]("restrict_ring(field_ring(M), «chart»(S))")
			chart := a.TermAs[Set[A]]("«chart»(S)")
			one := a.TermAs[A]("M.one")
			SInField := a.Have(
				"S lies in the field",
				"S ⊆ M.carrier",
				By(subringS, comm_ring.SubringSubset.At(fieldRing, S)))
			chartData := a.Conjuncts(
				GroupPremises(M, lSubfield, SInField, ConstantChartSubmodule.At(m, l, S)),
				"the field is a module over l",
				"the chart is a submodule",
				"the chart holds S")
			chartSubmodule, SInChart := chartData[1], chartData[2]
			overItself := a.Have(
				"S multiplies itself into itself, so its chart is a submodule over itself",
				"submodule(restrict_ring(field_ring(M), «chart»(S)), regular_module(field_ring(M)), «chart»(S))",
				By(
					lSubfield,
					SInField,
					subringS,
					comm_ring.SubringMul.Read(subringS),
					ConstantChartOverChart.Read(M).At(l, S, S)))
			products := a.Have(
				"the chart of S is closed under products",
				"∀u v:A. u ∈ «chart»(S) ∧ v ∈ «chart»(S) ⇒ u * v ∈ «chart»(S)",
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					v := b.FixAs[A]("v")
					members := b.Assume()
					b.Show(
						"a submodule over the chart of S",
						By(members, overItself, submodule.SubmoduleSmul.At(chartScalars, ambient, chart, u, v)))
				}))
			oneInChart := a.Have(
				"one lies in the chart of S",
				"M.one ∈ «chart»(S)",
				BySets(subringS, SInChart, comm_ring.SubringOne.At(fieldRing, S)))
			lInChart := a.Have(
				"l lies in the chart of S",
				"l ⊆ «chart»(S)",
				Derive(func(b *Argument) {
					b.Do(Unfold(set_basic.SubsetDef))
					x := b.FixAs[A]("x")
					inL := b.Assume()
					member := b.Have(
						"x lies in the field",
						"x ∈ M.carrier",
						BySets(inL, lSubfield, field.SubfieldSubset.At(m, l)))
					unit := b.Have(
						"x times one is x",
						"x * M.one = x",
						ByArith(M, member))
					b.Show(
						"the chart is closed under scalars from l",
						By(
							Normalized,
							unit,
							inL,
							oneInChart,
							chartSubmodule,
							submodule.SubmoduleSmul.At(lScalars, ambient, chart, x, one)))
				}))
			inFieldWithZero := a.Have(
				"it lies in the field and holds zero",
				"«chart»(S) ⊆ M.carrier ∧ M.zero ∈ «chart»(S)",
				By(
					chartSubmodule,
					submodule.SubmoduleSubset.At(lScalars, ambient, chart),
					submodule.SubmoduleZero.At(lScalars, ambient, chart)))
			sums := a.Have(
				"it is closed under sums",
				"∀x y:A. x ∈ «chart»(S) ∧ y ∈ «chart»(S) ⇒ x + y ∈ «chart»(S)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					y := b.FixAs[A]("y")
					members := b.Assume()
					b.Show(
						"a submodule over l",
						By(members, chartSubmodule, submodule.SubmoduleAdd.At(lScalars, ambient, chart, x, y)))
				}))
			negatives := a.Have(
				"and under negation",
				"∀x:A. x ∈ «chart»(S) ⇒ -x ∈ «chart»(S)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					b.Show(
						"a submodule over l",
						By(member, chartSubmodule, submodule.SubmoduleNeg.At(lScalars, ambient, chart, x)))
				}))
			subringChart := a.Have(
				"so the chart of S is a subring",
				"subring(field_ring(M), «chart»(S))",
				By(
					oneInChart,
					products,
					inFieldWithZero,
					sums,
					negatives,
					comm_ring.SubringDef.At(fieldRing, chart)))
			a.Show(
				"a subring holding l and S",
				By(subringChart, lInChart, SInChart))
		}),
})}

// ConstantChartInvariant — a ring map on the chart of a subring S that keeps l
// and S keeps the chart: the image and the preimage of the chart are subrings
// holding l and S, so submodules over l holding S, and each holds the chart.
var ConstantChartInvariant = constantChartInvariantThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartInvariant",
	Key:  "prop_e66237230e9388b0",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S:set(A). ∀f:(A → A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"subring(field_ring(M), S)",
			"ring_homomorphism(«scalars»(«chart»(S)), field_ring(M), f)",
			"image(f, l) = l",
			"image(f, S) = S",
		},
		Conclusion: "image(f, «chart»(S)) = «chart»(S)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		l, S *Expr[Set[A]],
		f *Arrow[A, A],
		lSubfield, subringS, hom, keepsL, keepsS Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
		chartRing := a.TermAs[RingOps[A]]("«scalars»(«chart»(S))")
		image := a.TermAs[Set[A]]("image(f, «chart»(S))")
		preimage := a.TermAs[Set[A]]("preimage_on(«chart»(S), f, «chart»(S))")
		chartData := a.Have(
			"the chart is a subring holding l and S",
			"subring(field_ring(M), «chart»(S)) ∧ l ⊆ «chart»(S) ∧ S ⊆ «chart»(S)",
			By(M, lSubfield, subringS, ConstantChartSubring.At(m, l, S)))
		imageRing := a.Have(
			"the image of the chart is a subring",
			"subring(field_ring(M), image(f, «chart»(S)))",
			By(hom, ring_homomorphism.ImageSubring.At(chartRing, fieldRing, f)))
		generatorsInImage := a.Have(
			"it holds the images of l and S, which are l and S",
			"l ⊆ image(f, «chart»(S)) ∧ S ⊆ image(f, «chart»(S))",
			BySets(chartData, keepsL, keepsS))
		imageModule := a.Have(
			"so it is a submodule over l",
			"submodule(«scalars»(l), «ambient», image(f, «chart»(S)))",
			By(M, imageRing, generatorsInImage, fractional_ideal.SubringSubmodule.At(m, l, image)))
		onto := a.Have(
			"it holds S, so it holds the chart",
			"«chart»(S) ⊆ image(f, «chart»(S))",
			By(imageModule, generatorsInImage, ConstantChartLeast.At(fieldRing, l, S, image)))
		preimageInChart := a.Have(
			"the preimage of the chart is a subring of the chart",
			"subring(«scalars»(«chart»(S)), preimage_on(«chart»(S), f, «chart»(S)))",
			By(
				hom,
				chartData,
				ring_homomorphism.RingMapPreimageSubring.At(
					chartRing, fieldRing, f, a.TermAs[Set[A]]("«chart»(S)"))))
		preimageInField := a.Have(
			"it lies in the chart, so in the field",
			"preimage_on(«chart»(S), f, «chart»(S)) ⊆ field_ring(M).carrier",
			BySets(chartData, comm_ring.SubringSubset.At(fieldRing, a.TermAs[Set[A]]("«chart»(S)"))))
		preimageRing := a.Have(
			"and it is a subring of the field, whose operations the chart's are",
			"subring(field_ring(M), preimage_on(«chart»(S), f, «chart»(S)))",
			By(
				preimageInChart,
				preimageInField,
				comm_ring.SubringDef.At(chartRing, preimage),
				comm_ring.SubringDef.At(fieldRing, preimage)))
		generatorsInPreimage := a.Have(
			"f maps l and S into the chart",
			"l ⊆ preimage_on(«chart»(S), f, «chart»(S)) ∧ S ⊆ preimage_on(«chart»(S), f, «chart»(S))",
			BySets(chartData, keepsL, keepsS))
		preimageModule := a.Have(
			"so the preimage is a submodule over l",
			"submodule(«scalars»(l), «ambient», preimage_on(«chart»(S), f, «chart»(S)))",
			By(M, preimageRing, generatorsInPreimage, fractional_ideal.SubringSubmodule.At(m, l, preimage)))
		into := a.Have(
			"it holds S, so it holds the chart: f maps the chart into itself",
			"«chart»(S) ⊆ preimage_on(«chart»(S), f, «chart»(S))",
			By(preimageModule, generatorsInPreimage, ConstantChartLeast.At(fieldRing, l, S, preimage)))
		a.Show(
			"the two inclusions",
			BySets(onto, into))
	}),
})}

// ConstantChartPolynomialImage — the chart of S[w] is the chart of S with w
// adjoined. The second is a subring holding l, so a submodule over l, and it
// holds S[w]; the first is a subring holding the chart of S and w.
var ConstantChartPolynomialImage = constantChartPolynomialImageThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartPolynomialImage",
	Key:  "prop_ccab509d66cf0761",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "adjoined", Text: "polynomial_image(field_ring(M), S, w)"},
		},
		Binders: "∀M:field_on(A). ∀l S:set(A). ∀w:A.",
		Hypotheses: []string{
			"subfield(M, l)",
			"subring(field_ring(M), S)",
			"w ∈ M.carrier",
		},
		Conclusion: "«chart»(«adjoined») = polynomial_image(field_ring(M), «chart»(S), w)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			l, S *Expr[Set[A]],
			w *Expr[A],
			lSubfield, subringS, wInField Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			chart := a.TermAs[Set[A]]("«chart»(S)")
			adjoined := a.TermAs[Set[A]]("«adjoined»")
			wm := a.MemberOf[on.M](w, wInField)
			chartOfAdjoined := a.TermAs[Set[A]]("«chart»(«adjoined»)")
			chartAdjoined := a.TermAs[Set[A]]("polynomial_image(field_ring(M), «chart»(S), w)")
			chartData := a.Have(
				"the chart of S is a subring holding l and S",
				"subring(field_ring(M), «chart»(S)) ∧ l ⊆ «chart»(S) ∧ S ⊆ «chart»(S)",
				By(lSubfield, subringS, ConstantChartSubring.Read(M).At(l, S)))
			adjoinedData := a.Have(
				"S[w] is a subring holding S and w",
				"subring(field_ring(M), «adjoined») ∧ S ⊆ «adjoined» ∧ w ∈ «adjoined»",
				By(subringS, algebraic_element.PolynomialImageSubring.Read(M).At(S, wm)))
			chartAdjoinedData := a.Have(
				"the chart of S with w adjoined is a subring holding the chart of S and w",
				"subring(field_ring(M), polynomial_image(field_ring(M), «chart»(S), w)) ∧ "+
					"«chart»(S) ⊆ polynomial_image(field_ring(M), «chart»(S), w) ∧ "+
					"w ∈ polynomial_image(field_ring(M), «chart»(S), w)",
				By(chartData, algebraic_element.PolynomialImageSubring.Read(M).At(chart, wm)))
			chartOfAdjoinedData := a.Have(
				"the chart of S[w] is a subring holding l and S[w]",
				"subring(field_ring(M), «chart»(«adjoined»)) ∧ "+
					"l ⊆ «chart»(«adjoined») ∧ "+
					"«adjoined» ⊆ «chart»(«adjoined»)",
				By(lSubfield, adjoinedData, ConstantChartSubring.Read(M).At(l, adjoined)))
			inChartAdjoined := a.Have(
				"l and S lie in the chart of S with w adjoined",
				"l ⊆ polynomial_image(field_ring(M), «chart»(S), w) ∧ "+
					"S ⊆ polynomial_image(field_ring(M), «chart»(S), w)",
				BySets(chartData, chartAdjoinedData))
			adjoinedInChartAdjoined := a.Have(
				"a ring holding S and w, it holds S[w]",
				"«adjoined» ⊆ polynomial_image(field_ring(M), «chart»(S), w)",
				By(
					chartAdjoinedData,
					inChartAdjoined,
					comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(chartAdjoined),
					algebraic_element.PolynomialImageLeast.Read(M).At(S, chartAdjoined, w)))
			lower := a.Have(
				"a ring holding l, it is a submodule over l holding S[w], so it holds the chart of S[w]",
				"«chart»(«adjoined») ⊆ polynomial_image(field_ring(M), «chart»(S), w)",
				By(
					chartAdjoinedData,
					inChartAdjoined,
					adjoinedInChartAdjoined,
					fractional_ideal.SubringSubmodule.Read(M).At(l, chartAdjoined),
					ConstantChartLeast.At(fieldRing, l, adjoined, chartAdjoined)))
			SInChartOfAdjoined := a.Have(
				"S lies in the chart of S[w]",
				"S ⊆ «chart»(«adjoined»)",
				BySets(adjoinedData, chartOfAdjoinedData))
			chartInChartOfAdjoined := a.Have(
				"the chart of S[w] is a submodule over l holding S, so it holds the chart of S",
				"«chart»(S) ⊆ «chart»(«adjoined»)",
				By(
					chartOfAdjoinedData,
					SInChartOfAdjoined,
					fractional_ideal.SubringSubmodule.Read(M).At(l, chartOfAdjoined),
					ConstantChartLeast.At(fieldRing, l, S, chartOfAdjoined)))
			wInChartOfAdjoined := a.Have(
				"w lies in the chart of S[w]",
				"w ∈ «chart»(«adjoined»)",
				BySets(adjoinedData, chartOfAdjoinedData))
			upper := a.Have(
				"a ring holding the chart of S and w, it holds the chart of S with w adjoined",
				"polynomial_image(field_ring(M), «chart»(S), w) ⊆ «chart»(«adjoined»)",
				By(
					chartOfAdjoinedData,
					chartInChartOfAdjoined,
					wInChartOfAdjoined,
					comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(chartOfAdjoined),
					algebraic_element.PolynomialImageLeast.Read(M).At(chart, chartOfAdjoined, w)))
			a.Show(
				"mutual inclusion",
				By(lower, upper, set_order.SubsetAntisym.At(chartOfAdjoined, chartAdjoined)))
		}),
})}

// ConstantChartSpan — the span of B over the chart of S is the chart of its
// span X over S, and that chart is a submodule over the chart of S. The chart
// of X is a submodule over the chart of S holding B (ConstantChartOverChart),
// so it holds the span of B; conversely that span is a submodule over the chart
// of S, a ring holding l and S (ConstantChartSubring), so over S, where it holds
// X, and over l, where it holds the chart of X.
var ConstantChartSpan = constantChartSpanThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartSpan",
	Key:  "prop_2f208ee98639f4ec",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S X B:set(A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"subring(field_ring(M), S)",
			"submodule(«scalars»(S), «ambient», X)",
			"B ⊆ X",
			"«span»(S, B) = X",
		},
		Conclusion: "submodule(«scalars»(«chart»(S)), «ambient», «chart»(X)) ∧ " +
			"«span»(«chart»(S), B) = «chart»(X)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			l, S, X, B *Expr[Set[A]],
			lSubfield, subringS, XSubmodule, BInX, spansX Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			SScalars := a.TermAs[RingOps[A]]("«scalars»(S)")
			chartScalars := a.TermAs[RingOps[A]]("«scalars»(«chart»(S))")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			chartS, chartX := a.TermAs[Set[A]]("«chart»(S)"), a.TermAs[Set[A]]("«chart»(X)")
			spanned := a.TermAs[Set[A]]("«span»(«chart»(S), B)")
			chartData := a.Conjuncts(
				GroupPremises(lSubfield, subringS, ConstantChartSubring.Read(M).At(l, S)),
				"the chart of S is a subring",
				"it holds l",
				"it holds S")
			subringChart, lInChart, SInChart := chartData[0], chartData[1], chartData[2]
			inField := a.Have(
				"S, X and B lie in the field",
				"S ⊆ M.carrier ∧ X ⊆ M.carrier ∧ B ⊆ M.carrier",
				BySets(
					BInX,
					subringS,
					XSubmodule,
					comm_ring.SubringSubset.Read(subringS),
					submodule.SubmoduleSubset.Read(XSubmodule)))
			overL := a.Conjuncts(
				GroupPremises(M, lSubfield, inField, ConstantChartSubmodule.At(ops, l, X)),
				"the field is a module over l",
				"the chart of X is a submodule over l",
				"it holds X")
			multiplied := a.Have(
				"S multiplies X into itself",
				"∀s x:A. s ∈ S ∧ x ∈ X ⇒ s * x ∈ X",
				Derive(func(b *Argument) {
					s := b.FixAs[A]("s")
					x := b.FixAs[A]("x")
					members := b.Assume()
					b.Show(
						"X is a submodule over S",
						By(members, XSubmodule, submodule.SubmoduleSmul.At(SScalars, ambient, X, s, x)))
				}))
			chartSubmodule := a.Have(
				"so the chart of X is a submodule over the chart of S",
				"submodule(«scalars»(«chart»(S)), «ambient», «chart»(X))",
				By(lSubfield, inField, multiplied, ConstantChartOverChart.Read(M).At(l, S, X)))
			moduleChart := a.Have(
				"the field is a module over the chart of S",
				"module_on(«scalars»(«chart»(S)), «ambient»)",
				By(subringChart, fractional_ideal.FieldModuleOn.Read(M).At(chartS)))
			spannedSubmodule := a.Have(
				"the span of B over the chart of S is a submodule",
				"submodule(«scalars»(«chart»(S)), «ambient», «span»(«chart»(S), B))",
				By(inField, submodule.SpanSubmodule.Read(moduleChart).At(B)))
			spannedOverS := a.Have(
				"so it is a submodule over S",
				"submodule(«scalars»(S), «ambient», «span»(«chart»(S), B))",
				By(SInChart, submodule.SubmoduleRestrictScalars.Read(spannedSubmodule).At(SScalars)))
			spannedOverL := a.Have(
				"and over l",
				"submodule(«scalars»(l), «ambient», «span»(«chart»(S), B))",
				By(lInChart, submodule.SubmoduleRestrictScalars.Read(spannedSubmodule).At(lScalars)))
			BInSpanned := a.Have(
				"it holds B",
				"B ⊆ «span»(«chart»(S), B)",
				By(submodule.SubsetSpan.At(chartScalars, ambient, B)))
			XInSpanned := a.Have(
				"so it holds X, the span of B over S",
				"X ⊆ «span»(«chart»(S), B)",
				spansX.RwRev(),
				By(spannedOverS, BInSpanned, submodule.SpanLeast.At(SScalars, ambient, B, spanned)))
			chartInSpanned := a.Have(
				"and the chart of X, the span of X over l",
				"«chart»(X) ⊆ «span»(«chart»(S), B)",
				By(spannedOverL, XInSpanned, ConstantChartLeast.At(fieldRing, l, X, spanned)))
			BInChart := a.Have(
				"the chart of X holds B",
				"B ⊆ «chart»(X)",
				BySets(BInX, overL[2]))
			spannedInChart := a.Have(
				"so it holds the span of B over the chart of S",
				"«span»(«chart»(S), B) ⊆ «chart»(X)",
				By(chartSubmodule, BInChart, submodule.SpanLeast.At(chartScalars, ambient, B, chartX)))
			a.Show(
				"the two inclusions give the span",
				By(chartSubmodule, spannedInChart, chartInSpanned, set_order.SubsetAntisym.At(spanned, chartX)))
		}),
})}

// ConstantChartOfSubringSpan — the chart of the span of E over a subring S is
// the span of E over the chart of S: the span over S is a submodule over S
// holding E and spanned by it, so ConstantChartSpan applies.
var ConstantChartOfSubringSpan = constantChartOfSubringSpanThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartOfSubringSpan",
	Key:  "prop_e76c0c33eb4cad24",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀l S E:set(A).",
		Hypotheses: []string{
			"subfield(M, l)",
			"subring(field_ring(M), S)",
			"E ⊆ M.carrier",
		},
		Conclusion: "«chart»(«chartOver»(S, E)) = «chartOver»(«chart»(S), E)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		l, S, E *Expr[Set[A]],
		lSubfield, subringS, EInField Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
		SScalars := a.TermAs[RingOps[A]]("«scalars»(S)")
		ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
		spanData := a.Have(
			"the span of E over S is a submodule over S holding E",
			"submodule(«scalars»(S), «ambient», «chartOver»(S, E)) ∧ E ⊆ «chartOver»(S, E)",
			By(
				M,
				subringS,
				EInField,
				fractional_ideal.FieldModuleOn.At(m, S),
				submodule.SpanSubmodule.At(SScalars, ambient, E),
				submodule.SubsetSpan.At(SScalars, ambient, E),
				ConstantChartDef.At(fieldRing, S, E)))
		a.Show(
			"over the chart of S, E spans the chart of its span over S",
			By(
				M,
				lSubfield,
				subringS,
				spanData,
				ConstantChartDef.At(fieldRing, S, E),
				ConstantChartDef.At(fieldRing, a.TermAs[Set[A]]("«chart»(S)"), E),
				ConstantChartSpan.At(m, l, S, a.TermAs[Set[A]]("«chartOver»(S, E)"), E)))
	}),
})}

// ConstantChartSum — charts commute with sums: the sum of the charts of two
// k-subspaces of the field is a submodule over l holding the sum of the
// subspaces, and the chart of that sum holds each chart.
var ConstantChartSum = constantChartSumThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartSum",
	Key:  "prop_1c154ed89bc50e6b",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "sumOfCharts", Text: "set_mul(M.add, «chart»(S), «chart»(T))"},
		},
		Binders: "∀M:field_on(A). ∀k l S T:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"subfield(M, l)",
			"submodule(«scalars»(k), «ambient», S)",
			"submodule(«scalars»(k), «ambient», T)",
		},
		Conclusion: "«chart»(set_mul(M.add, S, T)) = set_mul(M.add, «chart»(S), «chart»(T))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			k, l, S, T *Expr[Set[A]],
			kSubfield, lSubfield, SSubmodule, TSubmodule Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			sum := a.TermAs[Set[A]]("set_mul(M.add, S, T)")
			chartS, chartT := a.TermAs[Set[A]]("«chart»(S)"), a.TermAs[Set[A]]("«chart»(T)")
			chartOfSum := a.TermAs[Set[A]]("«chart»(set_mul(M.add, S, T))")
			sumOfCharts := a.TermAs[Set[A]]("«sumOfCharts»")
			kModule := a.Conjuncts(
				GroupPremises(M, kSubfield, field_extension.SubfieldScalars.At(ops, k)),
				"k is a subring",
				"the field is a module over k")[1]
			inField := a.Have(
				"S and T lie in the field",
				"S ⊆ M.carrier ∧ T ⊆ M.carrier",
				BySets(submodule.SubmoduleSubset.Read(SSubmodule), submodule.SubmoduleSubset.Read(TSubmodule)))
			chartOfS := a.Conjuncts(
				GroupPremises(M, lSubfield, inField, ConstantChartSubmodule.At(ops, l, S)),
				"the field is a module over l",
				"the chart of S is a submodule",
				"it holds S")
			chartOfT := a.Conjuncts(
				a.Have(
					"and likewise at T",
					"submodule(«scalars»(l), «ambient», «chart»(T)) ∧ T ⊆ «chart»(T)",
					By(M, lSubfield, inField, ConstantChartSubmodule.At(ops, l, T))),
				"the chart of T is a submodule",
				"it holds T")
			lModule := chartOfS[0]
			sumOfChartsSubmodule := a.Have(
				"the sum of the charts is a submodule over l",
				"submodule(«scalars»(l), «ambient», «sumOfCharts»)",
				By(chartOfS[1], chartOfT[0], submodule.SubmoduleSum.Read(lModule).At(chartS, chartT)))
			summandsInSum := a.Have(
				"it holds each chart, so it holds S and T",
				"S ⊆ «sumOfCharts» ∧ T ⊆ «sumOfCharts»",
				BySets(
					chartOfS[1],
					chartOfS[2],
					chartOfT[0],
					chartOfT[1],
					submodule.SumContainsLeft.Read(lModule).At(chartS, chartT),
					submodule.SumContainsRight.Read(lModule).At(chartS, chartT)))
			upper := a.Have(
				"so it holds S + T and the chart of S + T",
				"«chart»(set_mul(M.add, S, T)) ⊆ «sumOfCharts»",
				By(
					sumOfChartsSubmodule,
					summandsInSum,
					submodule.SumLeast.At(lScalars, ambient, S, T, sumOfCharts),
					ConstantChartLeast.At(fieldRing, l, sum, sumOfCharts)))
			summands := a.Have(
				"S + T holds S and T and lies in the field",
				"S ⊆ set_mul(M.add, S, T) ∧ T ⊆ set_mul(M.add, S, T) ∧ set_mul(M.add, S, T) ⊆ M.carrier",
				By(
					kModule,
					SSubmodule,
					TSubmodule,
					submodule.SumContainsLeft.Read(kModule).At(S, T),
					submodule.SumContainsRight.Read(kModule).At(S, T),
					submodule.SubmoduleSum.Read(kModule).At(S, T),
					submodule.SubmoduleSubset.At(a.TermAs[RingOps[A]]("«scalars»(k)"), ambient, sum)))
			chartOfSumData := a.Conjuncts(
				a.Have(
					"its chart is a submodule holding it",
					"submodule(«scalars»(l), «ambient», «chart»(set_mul(M.add, S, T))) ∧ "+
						"set_mul(M.add, S, T) ⊆ «chart»(set_mul(M.add, S, T))",
					By(M, lSubfield, summands, ConstantChartSubmodule.At(ops, l, sum))),
				"the chart of S + T is a submodule",
				"it holds S + T")
			chartOfSumSubmodule := chartOfSumData[0]
			summandsInChart := a.Have(
				"so the chart of S + T holds S and T",
				"S ⊆ «chart»(set_mul(M.add, S, T)) ∧ T ⊆ «chart»(set_mul(M.add, S, T))",
				BySets(summands, chartOfSumData[1]))
			lower := a.Have(
				"so it holds each chart, and their sum",
				"«sumOfCharts» ⊆ «chart»(set_mul(M.add, S, T))",
				By(
					chartOfSumSubmodule,
					summandsInChart,
					ConstantChartLeast.At(fieldRing, l, S, chartOfSum),
					ConstantChartLeast.At(fieldRing, l, T, chartOfSum),
					submodule.SumLeast.At(lScalars, ambient, chartS, chartT, chartOfSum)))
			a.Show(
				"the two inclusions give the equation",
				By(upper, lower, set_order.SubsetAntisym.At(chartOfSum, sumOfCharts)))
		}),
})}

// ConstantSpanInSubfield — the span of E over a subring S, taken inside a
// subfield K holding S and E, is its span in the whole field: K is a submodule
// over S holding E.
var ConstantSpanInSubfield = constantSpanInSubfieldThm{family.Add(registry.ProofEntry{
	Name: "ConstantSpanInSubfield",
	Key:  "prop_931aaaf2b3a91b26",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K S E:set(A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subring(field_ring(M), S)",
			"S ⊆ K",
			"E ⊆ K",
		},
		Conclusion: "module_span(restrict_ring(«scalars»(K), S), regular_module(«scalars»(K)), E) = " +
			"«span»(S, E)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, S, E *Expr[Set[A]],
		KSubfield, subringS, SInK, EInK Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		a.Show(
			"K is a submodule over S holding E, so the span inside K is the span in the field",
			Simp(Fwd(module_record.RestrictRingTwice), Fwd(module_record.RegularModuleRestrict)),
			By(
				M,
				KSubfield,
				subringS,
				SInK,
				EInK,
				field.SubfieldSubring.At(m, K),
				fractional_ideal.SubringSubmodule.At(m, S, K),
				fractional_ideal.FieldModuleOn.Read(M).At(S),
				linear_independence.SpanRestrict.At(
					a.TermAs[RingOps[A]]("«scalars»(S)"),
					a.TermAs[module_record.ModuleOps[A, A]]("«ambient»"),
					K,
					E)))
	}),
})}

// ConstantChartInComposite — the chart over l of a subset of K lies in the
// composite K(l): the composite is a subring holding l, so a submodule over l,
// and it holds K.
var ConstantChartInComposite = constantChartInCompositeThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartInComposite",
	Key:  "prop_739230ae340a6b1e",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K l S:set(A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, l)",
			"S ⊆ K",
		},
		Conclusion: "«chart»(S) ⊆ constant_composite(M, K, l)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, l, S *Expr[Set[A]],
		KSubfield, lSubfield, SInK Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
		compositeData := a.Have(
			"the composite is a subfield holding K and l",
			"subfield(M, constant_composite(M, K, l)) ∧ "+
				"K ⊆ constant_composite(M, K, l) ∧ "+
				"l ⊆ constant_composite(M, K, l)",
			By(M, KSubfield, lSubfield, constant_composite.ConstantCompositeSubfield.At(m, K, l)))
		overL := a.Have(
			"a subring holding l, it is a submodule over l",
			"submodule(«scalars»(l), «ambient», constant_composite(M, K, l))",
			By(
				M,
				compositeData,
				field.SubfieldSubring.At(m, composite),
				fractional_ideal.SubringSubmodule.At(m, l, composite)))
		a.Show(
			"it holds S, so it holds the chart of S",
			By(
				SInK,
				compositeData,
				overL,
				set_order.SubsetTrans.At(S, K, composite),
				ConstantChartLeast.At(a.TermAs[RingOps[A]]("field_ring(M)"), l, S, composite)))
	}),
})}

// ConstantCompositeEqChart — when every element of l is algebraic over K, the
// composite K(l) is the chart of K, the ring K[l]. The chart is a ring holding K
// and l inside the composite, whose elements are algebraic over K; for each x
// of the chart the ring K[x] is the field K(x) and lies in the chart, so the
// chart holds the inverse of x. A field holding K and l, it holds the composite.
var ConstantCompositeEqChart = constantCompositeEqChartThm{family.Add(registry.ProofEntry{
	Name: "ConstantCompositeEqChart",
	Key:  "prop_f86b4b8f330df5ef",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K l:set(A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, l)",
			"l ⊆ algebraic_elements(M, K)",
		},
		Conclusion: "constant_composite(M, K, l) = «chart»(K)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, l *Expr[Set[A]],
		KSubfield, lSubfield, algebraic Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		chart := a.TermAs[Set[A]]("«chart»(K)")
		composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
		chartRing := a.Have(
			"the chart of K is a ring holding l and K",
			"subring(field_ring(M), «chart»(K)) ∧ l ⊆ «chart»(K) ∧ K ⊆ «chart»(K)",
			By(
				KSubfield,
				lSubfield,
				field.SubfieldSubring.Read(M).At(K),
				ConstantChartSubring.Read(M).At(l, K)))
		inComposite := a.Have(
			"it lies in the composite",
			"«chart»(K) ⊆ constant_composite(M, K, l)",
			By(KSubfield, lSubfield, set_order.SubsetRefl.At(K), ConstantChartInComposite.Read(M).At(K, l, K)))
		compositeAlgebraic := a.Have(
			"whose elements are algebraic over K: those form a field holding K and l",
			"constant_composite(M, K, l) ⊆ algebraic_elements(M, K)",
			By(
				Normalized,
				KSubfield,
				algebraic,
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(K),
				constant_composite.ConstantCompositeDef.At(m, K, l),
				algebraic_element.AdjoinLeast.Read(M).At(K, l, a.TermAs[Set[A]]("algebraic_elements(M, K)"))))
		inverses := a.Have(
			"the chart holds the inverse of each of its elements",
			"∀x:A. x ∈ «chart»(K) ⇒ M.inv(x) ∈ «chart»(K)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				algebraicX := b.Have(
					"x is algebraic over K",
					"x ∈ M.carrier ∧ algebraic_over(M, K, x)",
					BySets(member, inComposite, compositeAlgebraic, algebraic_element.AlgebraicElementsDef.At(m, K)))
				inverseInRing := b.Have(
					"the inverse of x lies in the field K(x), which is the ring K[x]",
					"M.inv(x) ∈ polynomial_image(field_ring(M), K, x)",
					BySets(
						M,
						KSubfield,
						algebraicX,
						algebraic_element.AdjoinEqImage.At(m, K, x),
						algebraic_element.AdjoinElementSubfield.At(m, K, x),
						field.SubfieldInv.At(m, b.TermAs[Set[A]]("field_adjoin(M, K, {x})"), x)))
				b.Show(
					"and K[x] lies in the chart, a ring holding K and x",
					BySets(
						member,
						inverseInRing,
						chartRing,
						comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(chart),
						algebraic_element.PolynomialImageLeast.Read(M).At(K, chart, x)))
			}))
		chartField := a.Have(
			"so the chart of K is a field",
			"subfield(M, «chart»(K))",
			By(
				inverses,
				chartRing,
				comm_ring.SubringDef.At(a.TermAs[RingOps[A]]("field_ring(M)"), chart),
				field.SubfieldDef.At(m, chart)))
		a.Show(
			"a field holding K and l, it holds the composite",
			By(
				chartField,
				chartRing,
				inComposite,
				constant_composite.ConstantCompositeDef.At(m, K, l),
				algebraic_element.AdjoinLeast.Read(M).At(K, l, chart),
				set_order.SubsetAntisym.At(composite, chart)))
	}),
})}

// ConstantChartOfSpan — over any subfield l, the chart of the span of B over S
// is the span of the chart of B over the chart of S, each read inside its own
// field: B spans the chart of its span over the chart of S (ConstantChartSpan),
// the chart of B has the same span as B, and each span can be computed in the
// ambient field.
var ConstantChartOfSpan = constantChartOfSpanThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartOfSpan",
	Key:  "prop_27de2409987c5503",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K l S B:set(A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, l)",
			"subring(field_ring(M), S)",
			"S ⊆ K",
			"B ⊆ K",
		},
		Conclusion: "«spanIn»(«chart»(S), constant_composite(M, K, l), «chart»(B)) = " +
			"«chart»(«spanIn»(S, K, B))",
		Abbrev: Abbrev{
			{Name: "spanIn", Text: "λX:set(A). λV:set(A). λY:set(A). " +
				"    module_span(«scalars»(X), «vectors»(V), Y)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, l, S, B *Expr[Set[A]],
		KSubfield, lSubfield, subringS, SInK, BInK Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("M")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
		ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
		composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
		chartS, chartB := a.TermAs[Set[A]]("«chart»(S)"), a.TermAs[Set[A]]("«chart»(B)")
		SScalars, lScalars := a.TermAs[RingOps[A]]("«scalars»(S)"), a.TermAs[RingOps[A]]("«scalars»(l)")
		spanned := a.TermAs[Set[A]]("«span»(S, B)")
		compositeData := a.Have(
			"the composite contains both subfields",
			"subfield(M, constant_composite(M, K, l)) ∧ "+
				"K ⊆ constant_composite(M, K, l) ∧ "+
				"l ⊆ constant_composite(M, K, l)",
			By(M, KSubfield, lSubfield, constant_composite.ConstantCompositeSubfield.At(ops, K, l)))
		chartData := a.Have(
			"the chart of S is a subring holding l and S",
			"subring(field_ring(M), «chart»(S)) ∧ l ⊆ «chart»(S) ∧ S ⊆ «chart»(S)",
			By(M, lSubfield, subringS, ConstantChartSubring.At(ops, l, S)))
		subrings := a.Have(
			"K and the composite are subrings",
			"subring(field_ring(M), K) ∧ subring(field_ring(M), constant_composite(M, K, l))",
			By(
				M,
				KSubfield,
				compositeData,
				field.SubfieldSubring.At(ops, K),
				field.SubfieldSubring.At(ops, composite)))
		modules := a.Conjuncts(
			a.Have(
				"the field is a module over each scalar ring",
				"module_on(«scalars»(S), «ambient») ∧ module_on(«scalars»(«chart»(S)), «ambient»)",
				By(
					subringS,
					chartData,
					fractional_ideal.FieldModuleOn.Read(M).At(S),
					fractional_ideal.FieldModuleOn.Read(M).At(chartS))),
			"over S",
			"over its chart")
		KOverS := a.Have(
			"K is closed under the action of S",
			"submodule(«scalars»(S), «ambient», K)",
			By(M, subrings, SInK, fractional_ideal.SubringSubmodule.At(ops, S, K)))
		BInField := a.Have(
			"B lies in the field",
			"B ⊆ M.carrier",
			BySets(BInK, KSubfield, field.SubfieldSubset.At(ops, K)))
		spanInK := a.Have(
			"the span over S can be computed in K",
			"«spanIn»(S, K, B) = «span»(S, B)",
			By(KOverS, BInK, linear_independence.SpanRestrict.Read(modules[0]).At(K, B)))
		spanData := a.Have(
			"the span is a submodule containing B",
			"submodule(«scalars»(S), «ambient», «span»(S, B)) ∧ B ⊆ «span»(S, B)",
			By(
				BInField,
				submodule.SpanSubmodule.Read(modules[0]).At(B),
				submodule.SubsetSpan.At(SScalars, ambient, B)))
		spanOverChart := a.Have(
			"over the chart of S, B spans the chart of its span over S",
			"«span»(«chart»(S), B) = «chart»(«span»(S, B))",
			By(M, lSubfield, subringS, spanData, ConstantChartSpan.At(ops, l, S, spanned, B)))
		chartGenerators := a.Have(
			"over the chart of S, the chart of B has the span of B",
			"«span»(«chart»(S), «chart»(B)) = «span»(«chart»(S), B)",
			By(
				chartData,
				BInField,
				ConstantChartDef.At(fieldRing, l, B),
				submodule.SpanOfSubringSpan.Read(modules[1]).At(lScalars, B)))
		chartsInComposite := a.Have(
			"the charts of B and of S lie in the composite, as B and S lie in K",
			"«chart»(B) ⊆ constant_composite(M, K, l) ∧ «chart»(S) ⊆ constant_composite(M, K, l)",
			By(
				M,
				KSubfield,
				lSubfield,
				BInK,
				SInK,
				ConstantChartInComposite.At(ops, K, l, B),
				ConstantChartInComposite.At(ops, K, l, S)))
		compositeModule := a.Have(
			"the composite is a submodule over the chart of S",
			"submodule(«scalars»(«chart»(S)), «ambient», constant_composite(M, K, l))",
			By(M, subrings, chartsInComposite, fractional_ideal.SubringSubmodule.At(ops, chartS, composite)))
		spanInComposite := a.Have(
			"the span of the chart of B can be computed in the composite",
			"«spanIn»(«chart»(S), constant_composite(M, K, l), «chart»(B)) = «span»(«chart»(S), «chart»(B))",
			By(
				compositeModule,
				chartsInComposite,
				linear_independence.SpanRestrict.Read(modules[1]).At(composite, chartB)))
		a.Show(
			"compare the two spans in the ambient field",
			By(spanInComposite, chartGenerators, spanOverChart, spanInK))
	}),
})}
