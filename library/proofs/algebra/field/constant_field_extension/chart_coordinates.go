// chart_coordinates.go — the chart over a finite extension l of the
// constants, read in coordinates. Let K be a regular function field over k and
// E a k-basis of l: E is a K-basis of the composite K(l), and an element of
// K(l) lies in the chart of a k-subspace S of K exactly when its E-coordinates
// lie in S. So the chart of S is the direct sum of the lines S·e and meets K in
// S; the chart of a ring S between k and K is a ring, generated over S by E, in
// which the chart of an ideal of S is an ideal meeting S in that ideal; and
// charts commute with intersections and keep independence. First the
// k-subspaces of K the charts are taken of: a ring between k and K is one, and
// so is an ideal of such a ring.

package constant_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantSubspaceSubmodule — a k-subspace of a subfield K is a k-submodule of
// the whole field: K is one, and a submodule of a submodule is one.
var ConstantSubspaceSubmodule = constantSubspaceSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "ConstantSubspaceSubmodule",
	Key:  "prop_26b50ad1190b328c",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k S:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"subfield(M, K)",
			"k ⊆ K",
			"submodule(«scalars»(k), restrict_module(«ambient», K), S)",
		},
		Conclusion: "submodule(«scalars»(k), «ambient», K) ∧ submodule(«scalars»(k), «ambient», S)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, S *Expr[Set[A]],
			kSubfield, KSubfield, kInK, subspace Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			whole := a.Have(
				"K is a k-submodule of the field",
				"submodule(«scalars»(k), «ambient», K)",
				By(
					Normalized,
					M,
					kSubfield,
					KSubfield,
					kInK,
					field.CarrierSubfield.At(m),
					field.SubfieldSubset.At(m, K),
					module_record.RestrictModuleCarrier.At(ambient),
					field_extension.SubfieldSubmodule.At(m, k, K, a.TermAs[Set[A]]("M.carrier"))))
			a.Show(
				"a submodule of a submodule is a submodule",
				By(whole, subspace, submodule.SubmoduleTrans.At(kScalars, ambient, K, S)))
		}),
})}

// ConstantRingSubspace — a ring between k and K is a k-subspace of K: a subring
// holding k is a submodule of the field over k, and it lies in K.
var ConstantRingSubspace = constantRingSubspaceThm{family.Add(registry.ProofEntry{
	Name: "ConstantRingSubspace",
	Key:  "prop_7c7091855672f001",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k S:set(A).",
		Hypotheses: []string{
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"S ⊆ K",
		},
		Conclusion: "submodule(restrict_ring(field_ring(M), k), " +
			"    restrict_module(regular_module(field_ring(M)), K), " +
			"    S)",
	},
		func(a *Argument, M field.FieldFact[on.M], K, k, S *Expr[Set[A]], subringS, kInS, SInK Fact) {
			a.Show(
				"S is a submodule of the field over k, and it lies in K",
				By(
					M,
					subringS,
					kInS,
					SInK,
					fractional_ideal.SubringSubmodule.At(a.TermAs[FieldOps[A]]("M"), k, S),
					submodule.SubmoduleRestrict.At(
						a.TermAs[RingOps[A]]("restrict_ring(field_ring(M), k)"),
						a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(M))"),
						K,
						S)))
		}),
})}

// ConstantIdealSubspace — an ideal of a ring between k and K is a k-subspace of
// K: it holds zero and is closed under sums and under the multiples by the
// ring, which holds k.
var ConstantIdealSubspace = constantIdealSubspaceThm{family.Add(registry.ProofEntry{
	Name: "ConstantIdealSubspace",
	Key:  "prop_c8a778a813b060e9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k S I:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"subfield(M, K)",
			"k ⊆ K",
			"S ⊆ K",
			"k ⊆ S",
			"ring_ideal(«scalars»(S), I)",
		},
		Conclusion: "submodule(«scalars»(k), «vectors»(K), I)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, S, I *Expr[Set[A]],
			kSubfield, KSubfield, kInK, SInK, kInS, ideal Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
			SScalars := a.TermAs[RingOps[A]]("«scalars»(S)")
			KVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(K)")
			IInS := a.Have(
				"I lies in S",
				"I ⊆ S",
				By(ideal, ring_ideal.IdealSubset.At(SScalars, I)))
			IInK := a.Have(
				"I lies in K",
				"I ⊆ K",
				BySets(IInS, SInK))
			sums := a.Have(
				"I is closed under sums",
				"∀u v:A. u ∈ I ∧ v ∈ I ⇒ u + v ∈ I",
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					v := b.FixAs[A]("v")
					members := b.Assume()
					b.Show(
						"I is an ideal",
						By(ideal, members, ring_ideal.IdealAdd.At(SScalars, I, u, v)))
				}))
			multiples := a.Have(
				"I is closed under scalars from k",
				"∀c u:A. c ∈ k ∧ u ∈ I ⇒ c * u ∈ I",
				Derive(func(b *Argument) {
					c := b.FixAs[A]("c")
					u := b.FixAs[A]("u")
					members := b.Assume()
					cInS := b.Have(
						"c lies in S",
						"c ∈ S",
						BySets(members, kInS))
					b.Show(
						"I is an ideal of S, which holds k",
						By(ideal, members, cInS, ring_ideal.IdealMul.At(SScalars, I, c, u)))
				}))
			a.Show(
				"I holds zero and is closed under sums and under scalars from k",
				By(
					M,
					kSubfield,
					KSubfield,
					kInK,
					IInK,
					ideal,
					ring_ideal.IdealZero.At(SScalars, I),
					sums,
					multiples,
					field_extension.ExtensionModuleOn.At(m, k, K),
					submodule.SubmoduleCriterion.At(kScalars, KVectors, I)))
		}),
})}

// ConstantSpanSubspace — the span of a subset E of K over a ring S between k and
// K is a k-subspace of K: K is a submodule over S holding E, so it holds the
// span, a submodule over S and so over k.
var ConstantSpanSubspace = constantSpanSubspaceThm{family.Add(registry.ProofEntry{
	Name: "ConstantSpanSubspace",
	Key:  "prop_f05de469eb61d19f",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k S E:set(A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"S ⊆ K",
			"E ⊆ K",
		},
		Conclusion: "submodule(«scalars»(k), «vectors»(K), «chartOver»(S, E)) ∧ «chartOver»(S, E) ⊆ K",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k, S, E *Expr[Set[A]],
		KSubfield, subringS, kInS, SInK, EInK Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(M)")
		kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
		SScalars := a.TermAs[RingOps[A]]("«scalars»(S)")
		ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
		span := a.TermAs[Set[A]]("«chartOver»(S, E)")
		KOverS := a.Have(
			"K is a submodule over S, and E lies in the field",
			"submodule(«scalars»(S), «ambient», K) ∧ E ⊆ M.carrier",
			By(
				M,
				KSubfield,
				subringS,
				SInK,
				EInK,
				field.SubfieldSubring.At(m, K),
				fractional_ideal.SubringSubmodule.At(m, S, K),
				field.SubfieldSubset.At(m, K),
				set_order.SubsetTrans.At(E, K, a.TermAs[Set[A]]("M.carrier"))))
		spanOverS := a.Have(
			"the span of E over S is a submodule over S lying in K",
			"submodule(«scalars»(S), «ambient», «chartOver»(S, E)) ∧ «chartOver»(S, E) ⊆ K",
			By(
				M,
				subringS,
				EInK,
				KOverS,
				fractional_ideal.FieldModuleOn.At(m, S),
				submodule.SpanSubmodule.At(SScalars, ambient, E),
				ConstantChartDef.At(fieldRing, S, E),
				ConstantChartLeast.At(fieldRing, S, E, K)))
		a.Show(
			"restrict the scalars to k and the ambient space to K",
			By(
				kInS,
				spanOverS,
				submodule.SubmoduleRestrictScalars.At(SScalars, ambient, span, kScalars),
				submodule.SubmoduleRestrict.At(kScalars, ambient, K, span)))
	}),
})}

// ConstantChartCoordinates — the coordinate lemma: an element lies in the chart
// of S exactly when it lies in the composite and its coordinates in the basis E
// lie in S. A member of the chart is a combination of S with coefficients in l,
// and the coordinate of a·y, for a in l and y in K, is the coordinate of a,
// which lies in k, times y; conversely an element of the composite is the
// combination of E with its coordinates.
var ConstantChartCoordinates = constantChartCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartCoordinates",
	Key:  "prop_75f36f4cdb4bb2ba",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l E S:set(A). ∀x:A.",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite(E)",
			"module_basis(«scalars»(k), «vectors»(l), E)",
			"submodule(«scalars»(k), «vectors»(K), S)",
		},
		Conclusion: "x ∈ «chart»(S) ⇔ " +
			"x ∈ constant_composite(M, K, l) ∧ (∀e:A. e ∈ E ⇒ «coordinate»(x, e) ∈ S)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, E, S *Expr[Set[A]],
			x *Expr[A],
			regular, lSubfield, kInL, finiteBasis, basis, subspace Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			KScalars := a.TermAs[RingOps[A]]("«scalars»(K)")
			KVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(K)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(M))")
			composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
			compositeVectors := a.TermAs[module_record.ModuleOps[A, A]](
				"«vectors»(constant_composite(M, K, l))")
			data := a.Conjuncts(
				GroupPremises(
					M,
					regular,
					lSubfield,
					kInL,
					finiteBasis,
					basis,
					constant_composite.ConstantExtensionData.At(m, K, k, l, E)),
				"k is a subfield",
				"K is a subfield",
				"k lies in K",
				"K' is a subfield",
				"K' holds K",
				"K' holds l",
				"E lies in l",
				"K' is a K-module",
				"E is a K-basis of K'")
			kSubfield, KSubfield, kInK, compositeSubfield, KInC, lInC, EInL, compositeModule, compositeBasis :=
				data[0], data[1], data[2], data[3], data[4], data[5], data[6], data[7], data[8]
			KModule := a.Have(
				"K is a module over k",
				"module_on(«scalars»(k), «vectors»(K))",
				By(M, kSubfield, KSubfield, kInK, field_extension.ExtensionModuleOn.At(m, k, K)))
			SInK := a.Have(
				"S lies in K",
				"S ⊆ K",
				By(subspace, submodule.SubmoduleSubset.At(kScalars, KVectors, S)))
			SInField := a.Have(
				"so S lies in the field",
				"S ⊆ M.carrier",
				BySets(SInK, KSubfield, field.SubfieldSubset.At(m, K)))
			lModule := a.Conjuncts(
				GroupPremises(M, lSubfield, SInField, ConstantChartSubmodule.At(m, l, S)),
				"the field is a module over l",
				"the chart is a submodule",
				"the chart holds S")[0]
			a.Iff()
			a.Forward(
				"a member of the chart is an l-combination of S",
				func(b *Argument, inChart Fact) {
					T, _, expansion := b.Obtain2As[Set[A], Fun[A, A]](
						"write x as a finite combination of S over l",
						"∃T:set(A). ∃g:(A → A). "+
							"    finite(T) ∧ "+
							"    T ⊆ S ∧ "+
							"    (∀y:A. y ∈ T ⇒ g(y) ∈ l) ∧ "+
							"    x = module_sum(M.add, M.zero, T, λy:A. g(y) * y)",
						By(
							b.Unfolded(inChart, ConstantChartDef),
							lModule,
							SInField,
							linear_independence.SpanMembership.At(lScalars, ambient, S, x)))
					parts := b.Conjuncts(
						expansion,
						"T is finite",
						"T lies in S",
						"the scalars lie in l",
						"x is the combination")
					finiteT, TInS, scalarsInL, xSum := parts[0], parts[1], parts[2], parts[3]
					term := b.TermAs[Fun[A, A]]("λy:A. g(y) * y")
					factors := b.Have(
						"each term is a product of l and S, inside K'",
						Statement{
							Binders: "∀y:A.",
							Hypotheses: []string{
								"y ∈ T",
							},
							Conclusion: "g(y) ∈ l ∧ " +
								"y ∈ K ∧ " +
								"g(y) ∈ constant_composite(M, K, l) ∧ " +
								"y ∈ constant_composite(M, K, l)",
						},
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							inT := c.Assume()
							c.Show(
								"T lies in S, which lies in K, and the scalars lie in l",
								BySets(inT, TInS, SInK, KInC, lInC, scalarsInL.At(y)))
						}))
					termsInComposite := b.Have(
						"each term lies in K'",
						"∀y:A. y ∈ T ⇒ g(y) * y ∈ constant_composite(M, K, l)",
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							inT := c.Assume()
							c.Show(
								"K' is closed under products",
								By(
									inT,
									factors.At(y),
									compositeSubfield,
									field.SubfieldMul.At(m, composite, c.TermAs[A]("g(y)"), y)))
						}))
					xInComposite := b.Have(
						"so x lies in K'",
						"x ∈ constant_composite(M, K, l)",
						By(
							Normalized,
							xSum,
							compositeModule,
							finiteT,
							termsInComposite,
							module.ModuleSumIn.At(KScalars, compositeVectors, T, term)))
					coordinatesInS := b.Have(
						"each coordinate of x is a sum of coordinates in S",
						"∀e:A. e ∈ E ⇒ «coordinate»(x, e) ∈ S",
						Derive(func(d *Argument) {
							e := d.FixAs[A]("e")
							inE := d.Assume()
							coordinate := d.TermAs[Fun[A, A]]("λv:A. «coordinate»(v, e)")
							linear := d.Have(
								"the coordinate at e is K-linear",
								"module_homomorphism(«scalars»(K), "+
									"    «vectors»(constant_composite(M, K, l)), "+
									"    regular_module(«scalars»(K)), "+
									"    λv:A. «coordinate»(v, e))",
								By(
									compositeModule,
									finiteBasis,
									compositeBasis,
									inE,
									module_dimension.BasisCoordinateLinear.At(KScalars, compositeVectors, E, e)))
							termCoordinates := d.Have(
								"the coordinate of each term lies in S",
								"∀y:A. y ∈ T ⇒ «coordinate»(g(y) * y, e) ∈ S",
								Derive(func(f *Argument) {
									y := f.FixAs[A]("y")
									inT := f.Assume()
									inS := f.Have(
										"y lies in S",
										"y ∈ S",
										BySets(inT, TInS))
									scalar := f.TermAs[A]("g(y)")
									memberships := f.Conjuncts(
										GroupPremises(inT, factors.At(y)),
										"g(y) lies in l",
										"y lies in K",
										"g(y) lies in K'",
										"y lies in K'")
									scaled := f.Conjuncts(
										GroupPremises(
											memberships[0],
											M,
											regular,
											lSubfield,
											kInL,
											finiteBasis,
											basis,
											memberships[1],
											inE,
											constant_composite.ConstantCoordinateScale.At(m, K, k, l, E, scalar, y, e)),
										"its coordinate lies in k",
										"y moves out of the coordinate")
									f.Show(
										"a k-multiple of y lies in S",
										scaled[1].Rw(),
										By(
											scaled[0],
											inS,
											memberships[0],
											subspace,
											submodule.SubmoduleSmul.At(kScalars, KVectors, S, f.TermAs[A]("«coordinate»(g(y), e)"), y)))
								}))
							summed := d.Have(
								"the coordinate of x is the sum of the coordinates of the terms",
								"«coordinate»(x, e) = module_sum(M.add, M.zero, T, λy:A. «coordinate»(g(y) * y, e))",
								By(
									xSum,
									finiteT,
									linear,
									termsInComposite,
									module_homomorphism.HomSum.At(
										KScalars,
										compositeVectors,
										d.TermAs[module_record.ModuleOps[A, A]]("regular_module(«scalars»(K))"),
										coordinate,
										T,
										term)))
							d.Show(
								"S is closed under finite sums",
								summed.Rw(),
								By(
									finiteT,
									termCoordinates,
									subspace,
									KModule,
									submodule.SubmoduleModuleSum.At(
										kScalars, KVectors, S, T, d.TermAs[Fun[A, A]]("λy:A. «coordinate»(g(y) * y, e)"))))
						}))
					b.Show(
						"x lies in K' with its coordinates in S",
						By(xInComposite, coordinatesInS))
				})
			a.Backward(
				"an element of K' is the combination of E with its coordinates",
				func(b *Argument, membership Fact) {
					parts := b.Conjuncts(
						membership,
						"x lies in K'",
						"its coordinates lie in S")
					coordinates := parts[1]
					expansion := b.Conjuncts(
						GroupPremises(
							compositeModule,
							finiteBasis,
							compositeBasis,
							parts[0],
							module_dimension.BasisCoordinatesSpec.At(KScalars, compositeVectors, E, x)),
						"the coordinates are scalars",
						"they vanish off E",
						"x is their combination")[2]
					combination := b.Have(
						"the combination of E with the coordinates of x lies in the chart",
						"module_sum(M.add, M.zero, E, λe:A. «coordinate»(x, e) * e) ∈ «chart»(S)",
						By(
							M,
							lSubfield,
							SInField,
							finiteBasis,
							EInL,
							coordinates,
							ConstantChartCombination.At(m, l, S, E, b.TermAs[Fun[A, A]]("λe:A. «coordinate»(x, e)"))))
					b.Show(
						"a combination of E with coefficients in S lies in the chart",
						By(Normalized, expansion, combination))
				})
		}),
})}

// ConstantChartMembers — the chart of S is the direct sum of the lines S·e: its
// members are the combinations of E with coefficients in S. A member is the
// combination of E with its coordinates, which lie in S
// (ConstantChartCoordinates), and every such combination lies in the chart.
var ConstantChartMembers = constantChartMembersThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartMembers",
	Key:  "prop_743529d48a9e3acc",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l E S:set(A). ∀x:A.",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite(E)",
			"module_basis(«scalars»(k), «vectors»(l), E)",
			"submodule(«scalars»(k), «vectors»(K), S)",
		},
		Conclusion: "x ∈ «chart»(S) ⇔ " +
			"∃c:(A → A). (∀e:A. e ∈ E ⇒ c(e) ∈ S) ∧ x = module_sum(M.add, M.zero, E, λe:A. c(e) * e)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, E, S *Expr[Set[A]],
			x *Expr[A],
			regular, lSubfield, kInL, finiteBasis, basis, subspace Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			KScalars := a.TermAs[RingOps[A]]("«scalars»(K)")
			kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
			KVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(K)")
			compositeVectors := a.TermAs[module_record.ModuleOps[A, A]](
				"«vectors»(constant_composite(M, K, l))")
			data := a.Conjuncts(
				GroupPremises(
					M,
					regular,
					lSubfield,
					kInL,
					finiteBasis,
					basis,
					constant_composite.ConstantExtensionData.At(m, K, k, l, E)),
				"k is a subfield",
				"K is a subfield",
				"k lies in K",
				"K' is a subfield",
				"K' holds K",
				"K' holds l",
				"E lies in l",
				"K' is a K-module",
				"E is a K-basis of K'")
			KSubfield, EInL, compositeModule, compositeBasis := data[1], data[6], data[7], data[8]
			coordinates := ConstantChartCoordinates.At(m, K, k, l, E, S, x)
			SInField := a.Have(
				"S lies in the field",
				"S ⊆ M.carrier",
				BySets(
					subspace,
					KSubfield,
					submodule.SubmoduleSubset.At(kScalars, KVectors, S),
					field.SubfieldSubset.At(m, K)))
			a.Iff()
			a.Forward(
				"take the coordinates of x",
				func(b *Argument, inChart Fact) {
					membership := b.Conjuncts(
						b.Have(
							"x lies in K' with its coordinates in S",
							"x ∈ constant_composite(M, K, l) ∧ (∀e:A. e ∈ E ⇒ «coordinate»(x, e) ∈ S)",
							By(M, inChart, coordinates, regular, lSubfield, kInL, finiteBasis, basis, subspace)),
						"x lies in K'",
						"its coordinates lie in S")
					b.Take(b.TermAs[Fun[A, A]]("λe:A. «coordinate»(x, e)"))
					b.Show(
						"x is the combination of E with its coordinates",
						By(
							membership[1],
							membership[0],
							compositeModule,
							finiteBasis,
							compositeBasis,
							module_dimension.BasisCoordinatesSpec.At(KScalars, compositeVectors, E, x)))
				})
			a.Backward(
				"a combination of E with coefficients in S lies in the chart",
				func(b *Argument, combination Fact) {
					c, chosen := b.UnpackAs[Fun[A, A]](combination, "c")
					parts := b.Conjuncts(
						chosen,
						"the coefficients lie in S",
						"x is the combination")
					b.Show(
						"the chart holds such combinations",
						parts[1].Rw(),
						By(M, lSubfield, SInField, finiteBasis, EInL, parts[0], ConstantChartCombination.At(m, l, S, E, c)))
				})
		}),
})}

// ConstantChartContract — the chart of S lies in the composite, as every chart
// of a subset of K does (ConstantChartInComposite), and meets K in S. Take d in
// E where the coordinate c of one is not zero: an element x of K
// in the chart has the coordinate c·x at d, which lies in S, and c is a nonzero
// element of k, so x = c⁻¹·(c·x) lies in S.
var ConstantChartContract = constantChartContractThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartContract",
	Key:  "prop_e6cac5a1b94fd102",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "coordinateIn", Text: "λE:set(A). λx:A. λe:A. " +
				"    module_basis_coordinates(«scalars»(K), «vectors»(constant_composite(M, K, l)), E, x, e)"},
		},
		Binders: "∀M:field_on(A). ∀K k l S:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite_extension(M, k, l)",
			"submodule(«scalars»(k), «vectors»(K), S)",
		},
		Conclusion: "«chart»(S) ⊆ constant_composite(M, K, l) ∧ «chart»(S) ∩ K = S",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, S *Expr[Set[A]],
			regular, lSubfield, kInL, finiteExtension, subspace Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
			KScalars := a.TermAs[RingOps[A]]("«scalars»(K)")
			lVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(l)")
			KVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(K)")
			compositeVectors := a.TermAs[module_record.ModuleOps[A, A]](
				"«vectors»(constant_composite(M, K, l))")
			one := a.TermAs[A]("M.one")
			E, basisData := a.ObtainAs[Set[A]](
				"take a finite k-basis of l",
				"∃E:set(A). finite(E) ∧ module_basis(«scalars»(k), «vectors»(l), E)",
				By(
					finiteExtension,
					field_extension.FiniteExtensionDef.At(m, k, l),
					module_dimension.FiniteDimensionalDef.At(kScalars, lVectors)))
			basisParts := a.Conjuncts(
				basisData,
				"E is finite",
				"E is a k-basis of l")
			finiteBasis, basis := basisParts[0], basisParts[1]
			data := a.Conjuncts(
				GroupPremises(
					M,
					regular,
					lSubfield,
					kInL,
					finiteBasis,
					basis,
					constant_composite.ConstantExtensionData.At(m, K, k, l, E)),
				"k is a subfield",
				"K is a subfield",
				"k lies in K",
				"K' is a subfield",
				"K' holds K",
				"K' holds l",
				"E lies in l",
				"K' is a K-module",
				"E is a K-basis of K'")
			kSubfield, KSubfield, lInC, EInL, compositeModule, compositeBasis :=
				data[0], data[1], data[5], data[6], data[7], data[8]
			oneInL := a.Have(
				"one lies in l",
				"M.one ∈ l",
				By(lSubfield, field.SubfieldOne.At(m, l)))
			oneInComposite := a.Have(
				"so one lies in K'",
				"M.one ∈ constant_composite(M, K, l)",
				BySets(oneInL, lInC))
			coordinates := a.Have(
				"a member of the chart lies in K' with its coordinates in S",
				Statement{
					Binders: "∀x:A.",
					Hypotheses: []string{
						"x ∈ «chart»(S)",
					},
					Conclusion: "x ∈ constant_composite(M, K, l) ∧ (∀e:A. e ∈ E ⇒ «coordinateIn»(E, x, e) ∈ S)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inChart := b.Assume()
					b.Show(
						"a member of the chart lies in the composite, with coordinates in S",
						By(
							M,
							inChart,
							regular,
							lSubfield,
							kInL,
							finiteBasis,
							basis,
							subspace,
							ConstantChartCoordinates.At(m, K, k, l, E, S, x)))
				}))
			d, dData := a.ObtainAs[A](
				"one has a nonzero coordinate",
				"∃d:A. d ∈ E ∧ «coordinateIn»(E, M.one, d) ≠ M.zero",
				Derive(func(b *Argument) {
					allZero := b.SupposeNot()
					expansion := b.Conjuncts(
						GroupPremises(
							compositeModule,
							finiteBasis,
							compositeBasis,
							oneInComposite,
							module_dimension.BasisCoordinatesSpec.At(KScalars, compositeVectors, E, one)),
						"the coordinates are scalars",
						"they vanish off E",
						"one is their combination")[2]
					terms := b.Have(
						"every term of the expansion of one is zero",
						"∀e:A. e ∈ E ⇒ «coordinateIn»(E, M.one, e) * e = M.zero",
						Derive(func(c *Argument) {
							c.FixAs[A]("e")
							inE := c.Assume()
							member := c.Have(
								"e lies in the field",
								"e ∈ M.carrier",
								BySets(inE, EInL, lSubfield, field.SubfieldSubset.At(m, l)))
							zero := c.Have(
								"the coordinate vanishes",
								"«coordinateIn»(E, M.one, e) = M.zero",
								By(allZero, inE))
							c.Show(
								"zero times e",
								zero.Rw(),
								ByArith(M, member))
						}))
					b.Show(
						"then one would be zero",
						By(
							M,
							expansion,
							terms,
							finiteBasis,
							field.OneNotZeroOn.At(m),
							finite_sum.ModuleSumIdentity.Read(module.AddMonoidOn.Read(compositeModule)).At(
								E, b.TermAs[Fun[A, A]]("λe:A. «coordinateIn»(E, M.one, e) * e"))))
				}))
			dParts := a.Conjuncts(
				dData,
				"d lies in E",
				"the coordinate of one at d is not zero")
			dInE, dNonzero := dParts[0], dParts[1]
			SInK := a.Have(
				"S lies in K",
				"S ⊆ K",
				By(subspace, submodule.SubmoduleSubset.At(kScalars, KVectors, S)))
			inComposite := a.Have(
				"so the chart of S lies in the composite",
				"«chart»(S) ⊆ constant_composite(M, K, l)",
				By(M, KSubfield, lSubfield, SInK, ConstantChartInComposite.At(m, K, l, S)))
			sInField := a.Have(
				"so S lies in the field",
				"S ⊆ M.carrier",
				BySets(SInK, KSubfield, field.SubfieldSubset.At(m, K)))
			SInChart := a.Conjuncts(
				GroupPremises(M, lSubfield, sInField, ConstantChartSubmodule.At(m, l, S)),
				"the field is a module over l",
				"the chart is a submodule",
				"the chart holds S")[2]
			contraction := a.Have(
				"an element of K in the chart lies in S",
				"∀x:A. x ∈ «chart»(S) ∧ x ∈ K ⇒ x ∈ S",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					assumed := b.Conjuncts(
						b.Assume(),
						"x lies in the chart",
						"x lies in K")
					inChart, inK := assumed[0], assumed[1]
					scaled := b.Conjuncts(
						GroupPremises(
							M,
							regular,
							lSubfield,
							kInL,
							finiteBasis,
							basis,
							oneInL,
							inK,
							dInE,
							constant_composite.ConstantCoordinateScale.At(m, K, k, l, E, one, x, d)),
						"the coordinate of one lies in k",
						"x moves out of the coordinate")
					unit := b.TermAs[A]("«coordinateIn»(E, M.one, d)")
					inverse := b.TermAs[A]("M.inv(«coordinateIn»(E, M.one, d))")
					memberships := b.Have(
						"the coordinate, its inverse and x lie in the field, and the inverse in k",
						"«coordinateIn»(E, M.one, d) ∈ M.carrier ∧ "+
							"M.inv(«coordinateIn»(E, M.one, d)) ∈ k ∧ "+
							"M.inv(«coordinateIn»(E, M.one, d)) ∈ M.carrier ∧ "+
							"x ∈ M.carrier",
						BySets(
							scaled[0],
							inK,
							kSubfield,
							KSubfield,
							field.SubfieldSubset.At(m, k),
							field.SubfieldSubset.At(m, K),
							field.SubfieldInv.At(m, k, unit)))
					times := b.Have(
						"one times x is x",
						"M.one * x = x",
						ByArith(M, memberships))
					inS := b.Have(
						"the product of the coordinate with x is a coordinate of x, in S",
						"«coordinateIn»(E, M.one, d) * x ∈ S",
						Derive(func(c *Argument) {
							atD := c.Conjuncts(
								GroupPremises(inChart, coordinates.At(x)),
								"x lies in K'",
								"its coordinates lie in S")[1]
							c.Do(scaled[1].RwRev(), times.Rw())
							c.Show(
								"a coordinate of x",
								By(atD, dInE))
						}))
					cancel := b.Have(
						"the inverse of the coordinate cancels it",
						"M.inv(«coordinateIn»(E, M.one, d)) * «coordinateIn»(E, M.one, d) = M.one",
						By(M, memberships, dNonzero, field.MulLeftInverseOn.At(m, unit)))
					back := b.Have(
						"so x is a k-multiple of that product",
						"M.inv(«coordinateIn»(E, M.one, d)) * («coordinateIn»(E, M.one, d) * x) = x",
						ByArith(M, memberships, Scaled(x, cancel)))
					b.Show(
						"S is a k-subspace",
						By(
							back,
							inS,
							memberships,
							subspace,
							submodule.SubmoduleSmul.At(
								kScalars, KVectors, S, inverse, b.TermAs[A]("«coordinateIn»(E, M.one, d) * x"))))
				}))
			a.Show(
				"the chart lies in the composite and meets K in S",
				BySets(inComposite, contraction, SInK, SInChart))
		}),
})}

// ConstantChartRing — the chart of a ring S between k and K is a subring of the
// field holding l and S (ConstantChartSubring), and the chart of an ideal I of
// S is an ideal of it meeting S in I: S multiplies I into itself, so the chart
// of S multiplies the chart of I into itself, and the chart of I meets K in I
// (ConstantChartContract).
var ConstantChartRing = constantChartRingThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartRing",
	Key:  "prop_5b10fd756670da39",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l S:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite_extension(M, k, l)",
			"subring(field_ring(M), S)",
			"S ⊆ K",
			"k ⊆ S",
		},
		Conclusion: "subring(field_ring(M), «chart»(S)) ∧ " +
			"l ⊆ «chart»(S) ∧ " +
			"S ⊆ «chart»(S) ∧ " +
			"(∀I:set(A). " +
			"    ring_ideal(«scalars»(S), I) ⇒ " +
			"    ring_ideal(«scalars»(«chart»(S)), «chart»(I)) ∧ «chart»(I) ∩ S = I)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, S *Expr[Set[A]],
			regular, lSubfield, kInL, finiteExtension, subringS, SInK, kInS Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			lScalars := a.TermAs[RingOps[A]]("«scalars»(l)")
			SScalars := a.TermAs[RingOps[A]]("«scalars»(S)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			chartScalars := a.TermAs[RingOps[A]]("«scalars»(«chart»(S))")
			regularData := a.Conjuncts(
				a.Unfolded(regular, function_field.RegularFunctionFieldDef),
				"k is a subfield",
				"K is a subfield",
				"k lies in K",
				"k is perfect",
				"K is finitely generated over k",
				"K has a parameter over k",
				"k is algebraically closed in K")
			kSubfield, KSubfield, kInK := regularData[0], regularData[1], regularData[2]
			KInField := a.Have(
				"K lies in the field",
				"K ⊆ M.carrier",
				By(KSubfield, field.SubfieldSubset.At(m, K)))
			SInField := a.Have(
				"S lies in the field",
				"S ⊆ M.carrier",
				BySets(SInK, KInField))
			ideals := a.Have(
				"the chart of an ideal of S is an ideal contracting to it",
				Statement{
					Binders: "∀I:set(A).",
					Hypotheses: []string{
						"ring_ideal(«scalars»(S), I)",
					},
					Conclusion: "ring_ideal(«scalars»(«chart»(S)), «chart»(I)) ∧ «chart»(I) ∩ S = I",
				},
				Derive(func(b *Argument) {
					I := b.FixAs[Set[A]]("I")
					ideal := b.Assume()
					chartI := b.TermAs[Set[A]]("«chart»(I)")
					IInS := b.Have(
						"I lies in S",
						"I ⊆ S",
						By(ideal, ring_ideal.IdealSubset.At(SScalars, I)))
					IInField := b.Have(
						"I lies in the field",
						"I ⊆ M.carrier",
						BySets(IInS, SInField))
					subspaceI := b.Have(
						"I is a k-subspace of K",
						"submodule(«scalars»(k), «vectors»(K), I)",
						By(M, kSubfield, KSubfield, kInK, SInK, kInS, ideal, ConstantIdealSubspace.At(m, K, k, S, I)))
					contract := b.Conjuncts(
						b.Have(
							"the chart of I lies in the composite and meets K in I",
							"«chart»(I) ⊆ constant_composite(M, K, l) ∧ «chart»(I) ∩ K = I",
							By(
								M,
								regular,
								lSubfield,
								kInL,
								finiteExtension,
								subspaceI,
								ConstantChartContract.At(m, K, k, l, I))),
						"it lies in the composite",
						"it meets K in I")
					chartISubmodule := b.Have(
						"the chart of I is a submodule over l",
						"submodule(«scalars»(l), «ambient», «chart»(I))",
						By(M, lSubfield, IInField, ConstantChartSubmodule.At(m, l, I)))
					multiplied := b.Have(
						"S multiplies I into itself",
						"∀s y:A. s ∈ S ∧ y ∈ I ⇒ s * y ∈ I",
						Derive(func(c *Argument) {
							s := c.FixAs[A]("s")
							y := c.FixAs[A]("y")
							sy := c.Assume()
							c.Show(
								"I is an ideal of S",
								By(sy, ideal, ring_ideal.IdealMul.At(SScalars, I, s, y)))
						}))
					overChart := b.Have(
						"so its chart is a submodule over the chart of S",
						"submodule(«scalars»(«chart»(S)), «ambient», «chart»(I))",
						By(lSubfield, SInField, IInField, multiplied, ConstantChartOverChart.Read(M).At(l, S, I)))
					multiples := b.Have(
						"the chart of S multiplies the chart of I into itself",
						"∀r x:A. r ∈ «chart»(S) ∧ x ∈ «chart»(I) ⇒ r * x ∈ «chart»(I)",
						Derive(func(c *Argument) {
							r := c.FixAs[A]("r")
							x := c.FixAs[A]("x")
							members := c.Assume()
							c.Show(
								"a submodule over the chart of S",
								By(members, overChart, submodule.SubmoduleSmul.At(chartScalars, ambient, chartI, r, x)))
						}))
					chartIInChartS := b.Have(
						"the chart of I lies in the chart of S",
						"«chart»(I) ⊆ «chart»(S)",
						Unfold(ConstantChartDef),
						By(IInS, submodule.SpanMono.At(lScalars, ambient, I, S)))
					zeroInChartI := b.Have(
						"it holds zero",
						"M.zero ∈ «chart»(I)",
						By(chartISubmodule, submodule.SubmoduleZero.At(lScalars, ambient, chartI)))
					sums := b.Have(
						"it is closed under sums",
						"∀x y:A. x ∈ «chart»(I) ∧ y ∈ «chart»(I) ⇒ x + y ∈ «chart»(I)",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							y := c.FixAs[A]("y")
							members := c.Assume()
							c.Show(
								"a submodule over l",
								By(members, chartISubmodule, submodule.SubmoduleAdd.At(lScalars, ambient, chartI, x, y)))
						}))
					idealChart := b.Have(
						"the chart of I is an ideal of the chart of S",
						"ring_ideal(«scalars»(«chart»(S)), «chart»(I))",
						By(
							multiples,
							chartIInChartS,
							zeroInChartI,
							sums,
							ring_ideal.RingIdealDef.At(b.TermAs[RingOps[A]]("«scalars»(«chart»(S))"), chartI)))
					meetsS := b.Have(
						"S lies in K, so meeting S is meeting K",
						"«chart»(I) ∩ S = I",
						BySets(contract[1], SInK, IInS))
					b.Show(
						"an ideal of the chart of S, meeting S in I",
						By(idealChart, meetsS))
				}))
			a.Show(
				"the chart of S is a subring holding l and S, and the ideals",
				By(lSubfield, subringS, ConstantChartSubring.Read(M).At(l, S), ideals))
		}),
})}

// ConstantChartFinite — the chart of a ring S between k and K is generated over
// S by a k-basis E of l: E lies in the chart, and a member of the chart is a
// combination of E with coefficients in S (ConstantChartMembers).
var ConstantChartFinite = constantChartFiniteThm{family.Add(registry.ProofEntry{
	Name: "ConstantChartFinite",
	Key:  "prop_c38bff1883614c1d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l E S:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite(E)",
			"module_basis(«scalars»(k), «vectors»(l), E)",
			"subring(field_ring(M), S)",
			"S ⊆ K",
			"k ⊆ S",
		},
		Conclusion: "module_finitely_generated(«scalars»(S), «vectors»(«chart»(S)))",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, E, S *Expr[Set[A]],
			regular, lSubfield, kInL, finiteE, basis, subS, SInK, kInS Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			scalars := a.TermAs[RingOps[A]]("«scalars»(S)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			chart := a.TermAs[Set[A]]("«chart»(S)")
			spanned := a.TermAs[Set[A]]("«span»(S, E)")
			extension := a.Conjuncts(
				GroupPremises(
					M,
					regular,
					lSubfield,
					kInL,
					finiteE,
					basis,
					constant_composite.ConstantExtensionData.At(m, K, k, l, E)),
				"k is a subfield",
				"K is a subfield",
				"k lies in K",
				"the composite is a subfield",
				"it holds K",
				"it holds l",
				"E lies in l",
				"the composite is a module over K",
				"with basis E")
			kSubfield, EInL := extension[0], extension[6]
			basisDegree := a.Conjuncts(
				GroupPremises(
					kSubfield, M, lSubfield, kInL, finiteE, basis, field_extension.BasisDegree.At(m, k, l, E)),
				"l is finite over k",
				"of degree the size of E")
			ringData := a.Conjuncts(
				GroupPremises(
					M, regular, lSubfield, kInL, subS, SInK, kInS, basisDegree[0], ConstantChartRing.At(m, K, k, l, S)),
				"the chart is a subring",
				"it holds l",
				"it holds S",
				"the charts of ideals are ideals")
			subChart, lInChart, SInChart := ringData[0], ringData[1], ringData[2]
			moduleAmbient := a.Have(
				"the field is a module over S",
				"module_on(«scalars»(S), «ambient»)",
				By(subS, fractional_ideal.FieldModuleOn.Read(M).At(S)))
			inChart := a.Have(
				"E lies in the chart, and in M",
				"E ⊆ «chart»(S) ∧ E ⊆ M.carrier",
				BySets(EInL, lInChart, lSubfield, field.SubfieldSubset.At(m, l)))
			inChartParts := a.Conjuncts(
				inChart,
				"E lies in the chart",
				"E lies in M")
			spanSubmodule := a.Have(
				"the span of E over S is a submodule of the field",
				"submodule(«scalars»(S), «ambient», «span»(S, E))",
				By(moduleAmbient, inChartParts[1], submodule.SpanSubmodule.At(scalars, ambient, E)))
			chartSubmodule := a.Have(
				"the chart is a submodule over S",
				"submodule(«scalars»(S), «ambient», «chart»(S))",
				By(M, subChart, SInChart, fractional_ideal.SubringSubmodule.At(m, S, chart)))
			upper := a.Have(
				"the span lies in the chart",
				"«span»(S, E) ⊆ «chart»(S)",
				By(chartSubmodule, inChartParts[0], submodule.SpanLeast.At(scalars, ambient, E, chart)))
			subspace := a.Have(
				"S is a k-subspace of K",
				"submodule(«scalars»(k), «vectors»(K), S)",
				By(M, subS, kInS, SInK, ConstantRingSubspace.At(m, K, k, S)))
			expansions := a.Have(
				"a member of the chart is a combination of E over S",
				"∀x:A. x ∈ «chart»(S) ⇒ x ∈ «span»(S, E)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					member := b.Assume()
					_, expansion := b.ObtainAs[Fun[A, A]](
						"x is a combination of E with coefficients in S",
						"∃c:(A → A). (∀e:A. e ∈ E ⇒ c(e) ∈ S) ∧ x = module_sum(M.add, M.zero, E, λe:A. c(e) * e)",
						By(
							M,
							regular,
							lSubfield,
							kInL,
							finiteE,
							basis,
							subspace,
							member,
							ConstantChartMembers.At(m, K, k, l, E, S, x)))
					parts := b.Conjuncts(
						expansion,
						"the coefficients lie in S",
						"x is the sum")
					terms := b.Have(
						"each term lies in the span",
						"∀e:A. e ∈ E ⇒ c(e) * e ∈ «span»(S, E)",
						Derive(func(c *Argument) {
							e := c.FixAs[A]("e")
							inE := c.Assume()
							inSpan := c.Have(
								"e lies in the span",
								"e ∈ «span»(S, E)",
								BySets(inE, submodule.SubsetSpan.At(scalars, ambient, E)))
							c.Show(
								"the span is closed under scalars of S",
								By(
									spanSubmodule,
									parts[0].At(e),
									inE,
									inSpan,
									submodule.SubmoduleSmul.At(scalars, ambient, spanned, c.TermAs[A]("c(e)"), e)))
						}))
					b.Show(
						"and closed under finite sums",
						parts[1].Rw(),
						By(
							moduleAmbient,
							spanSubmodule,
							finiteE,
							terms,
							submodule.SubmoduleModuleSum.At(
								scalars, ambient, spanned, E, b.TermAs[Fun[A, A]]("λe:A. c(e) * e"))))
				}))
			lower := a.Have(
				"the chart lies in the span",
				"«chart»(S) ⊆ «span»(S, E)",
				By(expansions, set_basic.SubsetDef.At(chart, spanned)))
			same := a.Have(
				"so the span is the chart",
				"«span»(S, E) = «chart»(S)",
				By(upper, lower, set_order.SubsetAntisym.At(spanned, chart)))
			a.Show(
				"E generates the chart over S",
				Unfold(principal_ideal_domain.FinitelyGeneratedDef),
				Witness(E),
				By(
					finiteE,
					inChartParts[0],
					same,
					moduleAmbient,
					chartSubmodule,
					linear_independence.SpanRestrict.At(scalars, ambient, chart, E)))
		}),
})}

// constantChartMeetFinite — the finite case of ConstantChartMeet: over a finite
// extension l of the constants, charts commute with intersections, an element
// lying in both charts exactly when its coordinates lie in both subspaces.
var constantChartMeetFinite = constantChartMeetFiniteThm{family.Add(registry.ProofEntry{
	Name: "constantChartMeetFinite",
	Key:  "prop_38412217ab3b0d20",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l S T:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite_extension(M, k, l)",
			"submodule(«scalars»(k), «vectors»(K), S)",
			"submodule(«scalars»(k), «vectors»(K), T)",
		},
		Conclusion: "«chart»(S ∩ T) = «chart»(S) ∩ «chart»(T)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, S, T *Expr[Set[A]],
			regular, lSubfield, kInL, finiteExtension, SSubspace, TSubspace Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			kScalars := a.TermAs[RingOps[A]]("«scalars»(k)")
			lVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(l)")
			KVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(K)")
			meet := a.TermAs[Set[A]]("S ∩ T")
			E, basisData := a.ObtainAs[Set[A]](
				"take a finite k-basis of l",
				"∃E:set(A). finite(E) ∧ module_basis(«scalars»(k), «vectors»(l), E)",
				By(
					finiteExtension,
					field_extension.FiniteExtensionDef.At(m, k, l),
					module_dimension.FiniteDimensionalDef.At(kScalars, lVectors)))
			basisParts := a.Conjuncts(
				basisData,
				"E is finite",
				"E is a k-basis of l")
			finiteBasis, basis := basisParts[0], basisParts[1]
			meetSubspace := a.Have(
				"S ∩ T is a k-subspace of K",
				"submodule(«scalars»(k), «vectors»(K), S ∩ T)",
				By(SSubspace, TSubspace, submodule.SubmoduleInter.At(kScalars, KVectors, S, T)))
			pointwise := a.Have(
				"an element lies in the chart of S ∩ T exactly when it lies in both charts",
				"∀x:A. x ∈ «chart»(S ∩ T) ⇔ x ∈ «chart»(S) ∧ x ∈ «chart»(T)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					b.Show(
						"read each chart by coordinates",
						BySets(
							M,
							regular,
							lSubfield,
							kInL,
							finiteBasis,
							basis,
							SSubspace,
							TSubspace,
							meetSubspace,
							ConstantChartCoordinates.At(m, K, k, l, E, meet, x),
							ConstantChartCoordinates.At(m, K, k, l, E, S, x),
							ConstantChartCoordinates.At(m, K, k, l, E, T, x)))
				}))
			a.Show(
				"so the two sets have one set of members",
				BySets(pointwise))
		}),
})}

// constantChartIndependentFinite — the finite case of ConstantChartIndependent:
// over an extension l of the constants with a finite k-basis E, a subset of K
// independent over a k-subspace S stays independent over the chart of S, the
// E-coordinates of a relation over the chart being relations over S.
var constantChartIndependentFinite = constantChartIndependentFiniteThm{family.Add(registry.ProofEntry{
	Name: "constantChartIndependentFinite",
	Key:  "prop_6a95d2fcd90a1f33",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K k l E S T:set(A).",
		Hypotheses: []string{
			"regular_function_field(M, k, K)",
			"subfield(M, l)",
			"k ⊆ l",
			"finite(E)",
			"module_basis(«scalars»(k), «vectors»(l), E)",
			"submodule(«scalars»(k), «vectors»(K), S)",
			"T ⊆ K",
			"module_independent(«scalars»(S), «ambient», T)",
		},
		Conclusion: "module_independent(«scalars»(«chart»(S)), «ambient», T)",
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			K, k, l, E, S, T *Expr[Set[A]],
			regular, lSubfield, kInL, finiteBasis, basis, subspace, TInK, independent Fact,
		) {
			ops := a.TermAs[FieldOps[A]]("M")
			SScalars := a.TermAs[RingOps[A]]("«scalars»(S)")
			KScalars := a.TermAs[RingOps[A]]("«scalars»(K)")
			ambient := a.TermAs[module_record.ModuleOps[A, A]]("«ambient»")
			compositeVectors := a.TermAs[module_record.ModuleOps[A, A]](
				"«vectors»(constant_composite(M, K, l))")
			composite := a.TermAs[Set[A]]("constant_composite(M, K, l)")
			data := a.Conjuncts(
				GroupPremises(
					M,
					regular,
					lSubfield,
					kInL,
					finiteBasis,
					basis,
					constant_composite.ConstantExtensionData.At(ops, K, k, l, E)),
				"k is a subfield",
				"K is a subfield",
				"k lies in K",
				"K' is a subfield",
				"K' holds K",
				"K' holds l",
				"E lies in l",
				"K' is a K-module",
				"E is a K-basis of K'")
			KSubfield, compositeSubfield, KInC, EInL, compositeModule, compositeBasis :=
				data[1], data[3], data[4], data[6], data[7], data[8]
			TInField := a.Have(
				"T lies in the field",
				"T ⊆ M.carrier",
				BySets(TInK, KSubfield, field.SubfieldSubset.At(ops, K)))
			vanishing := a.Have(
				"a relation over the chart of S among the elements of T vanishes",
				Statement{
					Binders: "∀U:set(A). ∀g:(A → A).",
					Hypotheses: []string{
						"finite(U)",
						"U ⊆ T",
						"∀y:A. y ∈ U ⇒ g(y) ∈ «chart»(S)",
						"module_sum(M.add, M.zero, U, λy:A. g(y) * y) = M.zero",
					},
					Conclusion: "∀x:A. x ∈ U ⇒ g(x) = M.zero",
				},
				Derive(func(b *Argument) {
					U := b.FixAs[Set[A]]("U")
					b.FixAs[Fun[A, A]]("g")
					relation := b.Conjuncts(
						b.Assume(),
						"U is finite",
						"U lies in T",
						"the scalars lie in the chart of S",
						"the relation")
					finiteU, UInT, scalarsInChart, sumZero := relation[0], relation[1], relation[2], relation[3]
					x := b.FixAs[A]("x")
					xInU := b.Assume()
					factors := b.Have(
						"each scalar lies in the composite, its coordinates "+
							"in S, each y in K, and each term in the composite",
						Statement{
							Binders: "∀y:A.",
							Hypotheses: []string{
								"y ∈ U",
							},
							Conclusion: "(g(y) ∈ constant_composite(M, K, l) ∧ ∀e:A. e ∈ E ⇒ «coordinate»(g(y), e) ∈ S) ∧ " +
								"y ∈ K ∧ " +
								"g(y) * y ∈ constant_composite(M, K, l)",
						},
						Derive(func(c *Argument) {
							y := c.FixAs[A]("y")
							inU := c.Assume()
							read := c.Have(
								"a member of the chart lies in the composite with coordinates in S",
								"g(y) ∈ constant_composite(M, K, l) ∧ ∀e:A. e ∈ E ⇒ «coordinate»(g(y), e) ∈ S",
								By(
									M,
									regular,
									lSubfield,
									kInL,
									finiteBasis,
									basis,
									subspace,
									scalarsInChart.At(y),
									inU,
									ConstantChartCoordinates.At(ops, K, k, l, E, S, c.TermAs[A]("g(y)"))))
							yInK := c.Have(
								"y lies in K",
								"y ∈ K",
								BySets(inU, UInT, TInK))
							yInC := c.Have(
								"so it lies in the composite",
								"y ∈ constant_composite(M, K, l)",
								BySets(yInK, KInC))
							c.Show(
								"which is closed under products",
								By(
									read,
									yInK,
									yInC,
									compositeSubfield,
									field.SubfieldMul.At(ops, composite, c.TermAs[A]("g(y)"), y)))
						}))
					term := b.TermAs[Fun[A, A]]("λy:A. g(y) * y")
					coordinatesVanish := b.Have(
						"each coordinate of g(x) vanishes",
						"∀e:A. e ∈ E ⇒ «coordinate»(g(x), e) = M.zero",
						Derive(func(c *Argument) {
							e := c.FixAs[A]("e")
							inE := c.Assume()
							coordinate := c.TermAs[Fun[A, A]]("λv:A. «coordinate»(v, e)")
							linear := c.Have(
								"the coordinate at e is K-linear",
								"module_homomorphism(«scalars»(K), "+
									"    «vectors»(constant_composite(M, K, l)), "+
									"    regular_module(«scalars»(K)), "+
									"    λv:A. «coordinate»(v, e))",
								By(
									compositeModule,
									finiteBasis,
									compositeBasis,
									inE,
									module_dimension.BasisCoordinateLinear.At(KScalars, compositeVectors, E, e)))
							scaled := c.Have(
								"on each term the coordinate lies in S and factors out",
								"∀y:A. y ∈ U ⇒ «coordinate»(g(y), e) ∈ S ∧ «coordinate»(g(y) * y, e) = «coordinate»(g(y), e) * y",
								Derive(func(d *Argument) {
									y := d.FixAs[A]("y")
									yInU := d.Assume()
									parts := d.Conjuncts(
										GroupPremises(yInU, factors.At(y)),
										"g(y) lies in the composite",
										"its coordinates lie in S",
										"y lies in K",
										"the term lies in the composite")
									d.Show(
										"the coordinate of a product with a factor from K",
										By(
											M,
											parts[0],
											parts[1],
											parts[2],
											inE,
											regular,
											lSubfield,
											kInL,
											finiteBasis,
											basis,
											constant_composite.ConstantCoordinateProduct.At(ops, K, k, l, E, d.TermAs[A]("g(y)"), y, e)))
								}))
							relationCoordinates := c.Have(
								"the coordinates at e give a relation over S",
								"module_sum(M.add, M.zero, U, λy:A. «coordinate»(g(y), e) * y) = M.zero",
								Derive(func(d *Argument) {
									transported := d.Have(
										"the coordinate of the sum is the sum of the coordinates",
										"«coordinate»(module_sum(M.add, M.zero, U, λy:A. g(y) * y), e) = "+
											"module_sum(M.add, M.zero, U, λy:A. «coordinate»(g(y) * y, e))",
										By(
											finiteU,
											linear,
											factors,
											module_homomorphism.HomSum.At(
												KScalars,
												compositeVectors,
												d.TermAs[module_record.ModuleOps[A, A]]("regular_module(«scalars»(K))"),
												coordinate,
												U,
												term)))
									zero := d.Have(
										"the coordinate of zero is zero",
										"«coordinate»(M.zero, e) = M.zero",
										By(linear, module_homomorphism.HomZero.Read(linear)))
									same := d.Have(
										"the two sums agree term by term",
										"module_sum(M.add, M.zero, U, λy:A. «coordinate»(g(y) * y, e)) = "+
											"module_sum(M.add, M.zero, U, λy:A. «coordinate»(g(y), e) * y)",
										By(
											scaled,
											finite_sum.ModuleSumCongruence.At(
												d.TermAs[Op[A]]("M.add"),
												d.TermAs[A]("M.zero"),
												U,
												d.TermAs[Fun[A, A]]("λy:A. «coordinate»(g(y) * y, e)"),
												d.TermAs[Fun[A, A]]("λy:A. «coordinate»(g(y), e) * y"))))
									d.Do(same.RwRev(), transported.RwRev(), sumZero.Rw())
									d.Show(
										"the sum is zero",
										By(zero))
								}))
							c.Show(
								"T is independent over S",
								By(
									independent,
									finiteU,
									UInT,
									scaled,
									relationCoordinates,
									xInU,
									linear_independence.IndependentVanishingCombination.At(
										SScalars, ambient, T, U, c.TermAs[Fun[A, A]]("λy:A. «coordinate»(g(y), e)"), x)))
						}))
					scalar := b.TermAs[A]("g(x)")
					valueInComposite := b.Have(
						"g(x) lies in the composite",
						"g(x) ∈ constant_composite(M, K, l)",
						By(factors.At(x), xInU))
					expansion := b.Conjuncts(
						GroupPremises(
							compositeModule,
							finiteBasis,
							compositeBasis,
							valueInComposite,
							module_dimension.BasisCoordinatesSpec.At(KScalars, compositeVectors, E, scalar)),
						"the coordinates are scalars",
						"they vanish off E",
						"g(x) is their combination")[2]
					terms := b.Have(
						"every term of the expansion of g(x) is zero",
						"∀e:A. e ∈ E ⇒ «coordinate»(g(x), e) * e = M.zero",
						Derive(func(c *Argument) {
							e := c.FixAs[A]("e")
							inE := c.Assume()
							member := c.Have(
								"e lies in the field",
								"e ∈ M.carrier",
								BySets(inE, EInL, lSubfield, field.SubfieldSubset.At(ops, l)))
							c.Show(
								"zero times e",
								GroupPremises(inE, coordinatesVanish.At(e)).Rw(),
								ByArith(M, member))
						}))
					b.Show(
						"so g(x) is an empty combination",
						By(
							expansion,
							terms,
							finiteBasis,
							finite_sum.ModuleSumIdentity.Read(module.AddMonoidOn.Read(compositeModule)).At(
								E, b.TermAs[Fun[A, A]]("λe:A. «coordinate»(g(x), e) * e"))))
				}))
			a.Show(
				"T lies in the field and every relation vanishes",
				Unfold(linear_independence.ModuleIndependentDef),
				By(TInField, vanishing))
		}),
})}
