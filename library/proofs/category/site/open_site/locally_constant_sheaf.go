package open_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// LocallyConstantSheaf — locally constant functions with values in a module form
// a sheaf. The empty open has only its zero section, and on a nonempty connected
// open the constant-section map is a module isomorphism.
var LocallyConstantSheaf = locallyConstantSheafThm{family.Add(registry.ProofEntry{
	Name: "LocallyConstantSheaf",
	Key:  "prop_ab69787767a8c97",
	Reading: "Over a disconnected open a section may take different values on different " +
		"components. Functions are padded with zero off their domain, so the empty open has a " +
		"single section. Evaluation at a point of a nonempty open recovers the assigned constant.",
	Build: family.Sections(Statement{
		Binders:    "∀R:ring_ops(B). ∀T:set(set(A)). ∀N:module_ops(B, D).",
		Hypotheses: []string{"is_topology(T)", "comm_ring_on(R)", "module_on(R, N)"},
		Conclusion: "module_site_sheaf(R, " +
			"    open_site(T), " +
			"    open_site_coverage(T), " +
			"    locally_constant_sheaf(T, N), " +
			"    «restrict») ∧ " +
			"locally_constant_sheaf(T, N, ∅).carrier = {λx:A. N.zero} ∧ " +
			"(∀U:set(A). " +
			"    U ∈ T ∧ ¬(U = ∅) ∧ connected_in(T, U) ⇒ " +
			"    module_isomorphism(R, " +
			"        N, " +
			"        locally_constant_sheaf(T, N, U), " +
			"        λc:D. λx:A. COND(x ∈ U, c, N.zero)))",
		Abbrev: Abbrev{
			{Name: "products", Text: "λU:set(A). indexed_product_module(U, λx:A. N)"},
			{Name: "constantSection", Text: "λU:set(A). λc:D. λx:A. COND(x ∈ U, c, N.zero)"},
			{Name: "pointPush", Text: "λf:morphism_triple(set(A), bool). λx:A. x"},
			{Name: "pointPullback", Text: "copresheaf_pullback(open_site(T), " +
				"    λU:set(A). U, " +
				"    «pointPush», " +
				"    λx:A. N)"},
			{Name: "topRestriction", Text: "λU V:set(A). λs:(A → D). λx:A. COND(x ∈ V, s(x), N.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		sections := ctx.Lemma("∀T:set(set(A)). ∀N:module_ops(B, D). ∀U:set(A). ∀s:(A → D). "+
			"    s ∈ locally_constant_sheaf(T, N, U).carrier ⇔ "+
			"    s ∈ «products»(U).carrier ∧ locally_constant_on(T, U, s)",
			func(a *Argument, T *Expr[Set[Set[A]]], N *Expr[ModuleOps[B, D]], U *Expr[Set[A]], s *Arrow[A, D]) {
				a.Show(
					"a section is a locally constant member of the product",
					Simp(Fwd(LocallyConstantSheafDef)),
					BySets())
			})
		productValues := ctx.Lemma("∀N:module_ops(B, D). ∀U:set(A). ∀s:(A → D). "+
			"    s ∈ «products»(U).carrier ⇔ (∀x:A. x ∈ U ⇒ s(x) ∈ N.carrier) ∧ (∀x:A. x ∉ U ⇒ s(x) = N.zero)",
			func(a *Argument, N *Expr[ModuleOps[B, D]], U *Expr[Set[A]], s *Arrow[A, D]) {
				a.Show(
					"the product has values in N on U and is zero elsewhere",
					Simp(
						Fwd(function_module.IndexedProductModuleDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets())
			})
		empty := ctx.Lemma("∀T:set(set(A)). ∀N:module_ops(B, D). "+
			"    locally_constant_sheaf(T, N, ∅).carrier = {λx:A. N.zero}",
			func(a *Argument, T *Expr[Set[Set[A]]], N *Expr[ModuleOps[B, D]]) {
				a.Do(Simp(
					Fwd(sections),
					Fwd(productValues),
					Fwd(set_basic.NotInEmpty),
					Fwd(set_basic.Extension),
					Fwd(set_basic.InSing),
					Fwd(connected.LocallyConstantOnDef)), Basic())
				a.FixAs[Fun[A, D]]("s")
				a.Iff()
				a.Forward(
					"a section over the empty open is everywhere zero",
					func(b *Argument, values Fact) {
						b.Show(
							"its values determine the section",
							Funext(),
							By(values))
					})
				a.Backward(
					"the zero function has the required values",
					func(b *Argument, zero Fact) {
						b.Show(
							"evaluate the zero function",
							zero.Rw(),
							Basic())
					})
			})
		openPreimage := ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀U:set(A). ∀s:(A → D). ∀P:(D → bool).",
			Hypotheses: []string{"is_topology(T)", "locally_constant_on(T, U, s)"},
			Conclusion: "{x:A | x ∈ U ∧ P(s(x))} ∈ T",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			U *Expr[Set[A]],
			s *Arrow[A, D],
			P *Arrow[D, Bool],
			topology, locallyConstant Fact,
		) {
			neighborhoods := a.Have(
				"a constant neighborhood stays in the preimage",
				"∀x:A. x ∈ {y:A | y ∈ U ∧ P(s(y))} ⇒ ∃V:set(A). V ∈ T ∧ V ⊆ {y:A | y ∈ U ∧ P(s(y))} ∧ x ∈ V",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					inPreimage := b.Assume()
					V, constant := b.ObtainAs[Set[A]](
						"a neighborhood where the section has value s(x)",
						"∃V:set(A). V ∈ T ∧ x ∈ V ∧ V ⊆ U ∧ (∀y:A. y ∈ V ⇒ s(y) = s(x))",
						BySets(inPreimage, locallyConstant, connected.LocallyConstantOnDef.At(T, U, s)))
					b.Take(V)
					b.Show(
						"the neighborhood lies in the same preimage",
						BySets(inPreimage, constant))
				}))
			a.Show(
				"each point of the preimage is interior",
				By(
					neighborhoods,
					topological_space.OpenPointwise.Read(topology).At(
						a.TermAs[Set[A]]("{x:A | x ∈ U ∧ P(s(x))}"))))
		})
		constantOnConnected := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀U:set(A). ∀s:(A → D). ∀x y:A.",
			Hypotheses: []string{
				"is_topology(T)",
				"connected_in(T, U)",
				"locally_constant_on(T, U, s)",
				"x ∈ U",
				"y ∈ U",
			},
			Conclusion: "s(y) = s(x)",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			U *Expr[Set[A]],
			s *Arrow[A, D],
			x, y *Expr[A],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the topology",
				"connectedness",
				"local constancy",
				"the base point",
				"the point to compare")
			topology, connectedness, locallyConstant := parts[0], parts[1], parts[2]
			equalValue := a.TermAs[Set[A]]("{u:A | u ∈ U ∧ s(u) = s(x)}")
			otherValues := a.TermAs[Set[A]]("{u:A | u ∈ U ∧ s(u) ≠ s(x)}")
			fiberOpen := a.Have(
				"the level set at s(x) is open",
				"{u:A | u ∈ U ∧ s(u) = s(x)} ∈ T",
				By(topology, locallyConstant, At(openPreimage, T, U, s, a.TermAs[Fun[D, Bool]]("λd:D. d = s(x)"))))
			restOpen := a.Have(
				"the remaining level sets together are open",
				"{u:A | u ∈ U ∧ s(u) ≠ s(x)} ∈ T",
				By(topology, locallyConstant, At(openPreimage, T, U, s, a.TermAs[Fun[D, Bool]]("λd:D. d ≠ s(x)"))))
			separation := a.Have(
				"the two opens partition U and the level set contains x",
				"U ⊆ {u:A | u ∈ U ∧ s(u) = s(x)} ∪ {u:A | u ∈ U ∧ s(u) ≠ s(x)} ∧ "+
					"U ∩ {u:A | u ∈ U ∧ s(u) = s(x)} ∩ {u:A | u ∈ U ∧ s(u) ≠ s(x)} = ∅ ∧ "+
					"U ∩ {u:A | u ∈ U ∧ s(u) = s(x)} ≠ ∅",
				BySets(parts[3]))
			connectedParts := a.Conjuncts(
				a.Unfolded(connectedness, connected.ConnectedInDef),
				"U is in the space",
				"any two open sets covering U and meeting it meet each other on U")
			noOtherValues := a.Have(
				"connectedness excludes other values",
				"U ∩ {u:A | u ∈ U ∧ s(u) ≠ s(x)} = ∅",
				By(restOpen, fiberOpen, separation, connectedParts[1].At(equalValue, otherValues)))
			a.Show(
				"y is in the level set of x",
				BySets(noOtherValues, parts[4]))
		})
		jointNeighborhoods := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀U V:set(A). ∀f g h:(A → D).",
			Hypotheses: []string{
				"is_topology(T)", "U ∈ T", "U ⊆ V",
				"locally_constant_on(T, V, f)", "locally_constant_on(T, V, g)",
				"∀x y:A. x ∈ U ∧ y ∈ U ∧ f(y) = f(x) ∧ g(y) = g(x) ⇒ h(y) = h(x)",
			},
			Conclusion: "locally_constant_on(T, U, h)",
		}, func(a *Argument, T *Expr[Set[Set[A]]], U, V *Expr[Set[A]], f, g, h *Arrow[A, D], given Fact) {
			parts := a.Conjuncts(
				given,
				"the topology",
				"U is open",
				"U lies in V",
				"f is locally constant",
				"g is locally constant",
				"the values of f and g determine h on U")
			a.Do(Simp(Fwd(connected.LocallyConstantOnDef)))
			a.FixAs[A]("x")
			atX := a.Assume()
			W, nearF := a.ObtainAs[Set[A]](
				"a constant neighborhood for f",
				"∃W:set(A). W ∈ T ∧ x ∈ W ∧ W ⊆ V ∧ (∀y:A. y ∈ W ⇒ f(y) = f(x))",
				BySets(atX, parts[2], parts[3], connected.LocallyConstantOnDef.At(T, V, f)))
			Z, nearG := a.ObtainAs[Set[A]](
				"a constant neighborhood for g",
				"∃Z:set(A). Z ∈ T ∧ x ∈ Z ∧ Z ⊆ V ∧ (∀y:A. y ∈ Z ⇒ g(y) = g(x))",
				BySets(atX, parts[2], parts[4], connected.LocallyConstantOnDef.At(T, V, g)))
			joint := a.Have(
				"the neighborhoods have open intersection",
				"W ∩ Z ∈ T",
				By(nearF, nearG, At(topological_space.InterOpen.Read(parts[0]), W, Z)))
			a.Take(a.TermAs[Set[A]]("U ∩ (W ∩ Z)"))
			a.Show(
				"their intersection with U is a constant neighborhood for h",
				SplitConjAll(
					Case(
						"the intersection with U is open",
						By(parts[1], joint, At(topological_space.InterOpen.Read(parts[0]), U, a.TermAs[Set[A]]("W ∩ Z")))),
					Case(
						"the intersection still contains x",
						BySets(atX, nearF, nearG)),
					Case(
						"the intersection lies inside U",
						BySets()),
					Case(
						"on the intersection both inputs retain their values",
						BySets(atX, nearF, nearG, parts[5]))))
		})
		paddedConstant := ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀U:set(A). ∀c z:D.",
			Hypotheses: []string{"U ∈ T"},
			Conclusion: "locally_constant_on(T, U, λx:A. COND(x ∈ U, c, z))",
		}, func(a *Argument, T *Expr[Set[Set[A]]], U *Expr[Set[A]], c, z *Expr[D], open Fact) {
			a.Do(Simp(Fwd(connected.LocallyConstantOnDef)))
			a.FixAs[A]("x")
			inU := a.Assume()
			a.Take(U)
			a.Show(
				"U itself is the constant neighborhood",
				BySets(open, inU))
		})
		submodules := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(B). ∀T:set(set(A)). ∀N:module_ops(B, D). ∀U:set(A).",
			Hypotheses: []string{"is_topology(T)", "comm_ring_on(R)", "module_on(R, N)", "U ∈ T"},
			Conclusion: "submodule(R, «products»(U), locally_constant_sheaf(T, N, U).carrier)",
		}, func(
			a *Argument,
			R *Expr[RingOps[B]],
			T *Expr[Set[Set[A]]],
			N *Expr[ModuleOps[B, D]],
			U *Expr[Set[A]],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the topology",
				"the scalar ring",
				"the coefficient module",
				"the open set")
			ambient := a.Have(
				"the functions on U form a product module",
				"module_on(R, «products»(U))",
				By(
					parts[1],
					parts[2],
					function_module.IndexedProductModule.At(R, U, a.TermAs[Fun[A, ModuleOps[B, D]]]("λx:A. N"))))
			within := a.Have(
				"locally constant sections belong to the product",
				"locally_constant_sheaf(T, N, U).carrier ⊆ «products»(U).carrier",
				BySets())
			zeroInProduct := a.Have(
				"the product contains its zero",
				"«products»(U).zero ∈ «products»(U).carrier",
				By(group.OneIn.Read(module.AddGroupOn.Read(ambient))))
			coefficientZero := a.TermAs[D]("N.zero")
			zero := a.Have(
				"the zero function is a locally constant section",
				"«products»(U).zero ∈ locally_constant_sheaf(T, N, U).carrier",
				Simp(Fwd(sections), Fwd(function_module.IndexedProductModuleDef), Fwd(module_record.ModZeroDef)),
				SplitConj(
					Case(
						"the zero function belongs to the product",
						By(zeroInProduct)),
					Case(
						"the padded zero is constant on U",
						By(parts[3], At(paddedConstant, T, U, coefficientZero, coefficientZero)))))
			sum := a.Have(
				"sums of locally constant sections are locally constant",
				Statement{
					Binders: "∀f g:(A → D).",
					Hypotheses: []string{
						"f ∈ locally_constant_sheaf(T, N, U).carrier",
						"g ∈ locally_constant_sheaf(T, N, U).carrier",
					},
					Conclusion: "«products»(U).add(f, g) ∈ locally_constant_sheaf(T, N, U).carrier",
				},
				Derive(func(b *Argument) {
					f, g := b.FixAs[Fun[A, D]]("f"), b.FixAs[Fun[A, D]]("g")
					summands := b.Assume()
					b.Show(
						"the pointwise sum is a section",
						Simp(Fwd(sections)),
						SplitConj(
							Case(
								"the sum belongs to the product",
								BySets(summands, At(group.MulIn.Read(module.AddGroupOn.Read(ambient)), f, g))),
							Case(
								"the sum is constant on a common neighborhood",
								BySets(
									parts[0],
									parts[3],
									summands,
									At(jointNeighborhoods, T, U, U, f, g,
										b.TermAs[Fun[A, D]]("λx:A. COND(x ∈ U, N.add(f(x), g(x)), N.zero)"))))))
				}))
			scaled := a.Have(
				"scalar multiples of locally constant sections are locally constant",
				Statement{
					Binders:    "∀c:B. ∀f:(A → D).",
					Hypotheses: []string{"c ∈ R.carrier", "f ∈ locally_constant_sheaf(T, N, U).carrier"},
					Conclusion: "«products»(U).smul(c, f) ∈ locally_constant_sheaf(T, N, U).carrier",
				},
				Derive(func(b *Argument) {
					c, f := b.FixAs[B]("c"), b.FixAs[Fun[A, D]]("f")
					scalarAndSection := b.Assume()
					b.Show(
						"the pointwise multiple is a section",
						Simp(Fwd(sections)),
						SplitConj(
							Case(
								"the multiple belongs to the product",
								BySets(scalarAndSection, At(module.SmulIn.Read(ambient), c, f))),
							Case(
								"the multiple is constant wherever f is",
								BySets(
									parts[0],
									parts[3],
									scalarAndSection,
									At(jointNeighborhoods, T, U, U, f, f,
										b.TermAs[Fun[A, D]]("λx:A. COND(x ∈ U, N.smul(c, f(x)), N.zero)"))))))
				}))
			a.Show(
				"the locally constant sections form a submodule",
				By(
					within,
					zero,
					sum,
					scaled,
					submodule.SubmoduleCriterion.Read(ambient).At(
						a.TermAs[Set[Fun[A, D]]]("locally_constant_sheaf(T, N, U).carrier"))))
		})
		constantIsomorphism := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(B). ∀T:set(set(A)). ∀N:module_ops(B, D). ∀U:set(A).",
			Hypotheses: []string{
				"is_topology(T)",
				"comm_ring_on(R)",
				"module_on(R, N)",
				"U ∈ T",
				"U ≠ ∅",
				"connected_in(T, U)",
			},
			Conclusion: "module_isomorphism(R, N, locally_constant_sheaf(T, N, U), «constantSection»(U))",
		}, func(
			a *Argument,
			R *Expr[RingOps[B]],
			T *Expr[Set[Set[A]]],
			N *Expr[ModuleOps[B, D]],
			U *Expr[Set[A]],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the topology",
				"the scalar ring",
				"the coefficient module",
				"U is open",
				"U has a point",
				"U is connected")
			identity := a.Have(
				"the identity on N is linear",
				"module_homomorphism(R, N, N, λc:D. c)",
				By(parts[2], module_homomorphism.HomIdentity.At(R, N), functions.IdentityApply))
			intoProduct := a.Have(
				"taking the identity at every point defines a linear map into the product",
				"module_homomorphism(R, N, «products»(U), «constantSection»(U))",
				BySets(
					parts[2],
					identity,
					function_module.IndexedFamilyHom.At(R, N, U, U,
						a.TermAs[Fun[A, ModuleOps[B, D]]]("λx:A. N"), a.TermAs[Fun2[A, D, D]]("λx:A. λc:D. c"))))
			constantSubmodule := a.Have(
				"the target carrier is a submodule",
				"submodule(R, «products»(U), locally_constant_sheaf(T, N, U).carrier)",
				By(given, At(submodules, R, T, N, U)))
			intoSections := a.Have(
				"the padded constant functions are locally constant sections",
				"∀c:D. c ∈ N.carrier ⇒ «constantSection»(U, c) ∈ locally_constant_sheaf(T, N, U).carrier",
				Derive(func(b *Argument) {
					c := b.FixAs[D]("c")
					coefficient := b.Assume()
					b.Show(
						"the constant section has the required values",
						Simp(Fwd(sections), Fwd(productValues)),
						SplitConj(
							Case(
								"all coordinates satisfy the product condition",
								BySets(coefficient)),
							Case(
								"U is a neighborhood of constancy",
								By(parts[3], At(paddedConstant, T, U, c, b.TermAs[D]("N.zero"))))))
				}))
			linear := a.Have(
				"the constant-section map is linear",
				"module_homomorphism(R, N, locally_constant_sheaf(T, N, U), «constantSection»(U))",
				Derive(func(b *Argument) {
					carrier := b.TermAs[Set[Fun[A, D]]]("{s:(A → D) | " +
						"    s ∈ indexed_functions(U, λx:A. N.zero, λx:A. N.carrier) ∧ locally_constant_on(T, U, s)}")
					b.Show(
						"corestrict the product map to the locally constant sections",
						Simp(Fwd(LocallyConstantSheafDef)),
						constantSubmodule.Simp(
							Fwd(LocallyConstantSheafDef),
							Fwd(module_record.RestrictModuleDef),
							Fwd(module_record.ModCarrierDef)),
						intoSections.Simp(
							Fwd(LocallyConstantSheafDef),
							Fwd(module_record.RestrictModuleDef),
							Fwd(module_record.ModCarrierDef)),
						By(
							intoSections,
							constantSubmodule,
							intoProduct,
							module_homomorphism.HomCorestrict.At(R, N, b.TermAs[ModuleOps[B, Fun[A, D]]]("«products»(U)"),
								b.TermAs[Fun2[D, A, D]]("«constantSection»(U)"), carrier)))
				}))
			x, atX := a.ObtainAs[A](
				"a point of the nonempty open U",
				"∃x:A. x ∈ U",
				BySets(parts[4]))
			a.Show(
				"the constant-section map is a module isomorphism",
				Simp(Fwd(module_homomorphism.ModuleIsomorphismDef)),
				SplitConjAll(
					Case(
						"the map is linear",
						By(linear)),
					Case(
						"evaluation at x recovers the assigned constant",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(b *Argument) {
							b.FixAs[D]("c")
							b.FixAs[D]("d")
							sameSection := b.Assume()
							b.Show(
								"equal sections have equal values at x",
								BySets(atX, sameSection))
						})),
					Case(
						"every locally constant section is a padded constant",
						Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
						Derive(func(b *Argument) {
							s := b.FixAs[Fun[A, D]]("s")
							b.Iff()
							b.Backward(
								"an image point is a constant section",
								func(c *Argument, inImage Fact) {
									d, represented := c.UnpackAs[D](inImage, "d")
									c.Show(
										"the representative defines a section",
										By(represented, intoSections.At(d)))
								})
							b.Forward(
								"the value at x represents a section on connected U",
								func(c *Argument, section Fact) {
									c.Take(c.TermAs[D]("s(x)"))
									c.Show(
										"the padded value at x equals the section",
										SplitConj(
											Case(
												"the functions agree on U by connectedness and vanish off U",
												Funext(),
												Derive(func(d *Argument) {
													y := d.FixAs[A]("y")
													d.Show(
														"the pointwise equality",
														BySets(
															parts[0],
															parts[5],
															atX,
															section,
															At(constantOnConnected, T, U, s, x, y),
															At(productValues, N, U, s)))
												})),
											Case(
												"the value at x belongs to N",
												BySets(atX, section, At(productValues, N, U, s)))))
								})
						}))))
		})
		points := ctx.Lemma("∀T:set(set(A)). site_copresheaf(open_site(T), λU:set(A). U, «pointPush»)",
			func(a *Argument, T *Expr[Set[Set[A]]]) {
				a.Show(
					"an inclusion pushes a point to the same point",
					Simp(Fwd(site_points.SiteCopresheafDef)),
					SplitConjAll(
						Case(
							"the inclusion preorder gives the category of opens",
							Simp(Fwd(OpenSiteDef)),
							By(order.SubsetPreorder, preorder_category.PreorderCategory)),
						Case(
							"the point lies in the target because it lies in the source",
							BySets()),
						Case(
							"the identity fixes the point",
							Basic()),
						Case(
							"composing inclusions keeps the point",
							Basic())))
			})
		pullback := ctx.Lemma("∀T:set(set(A)). ∀N:module_ops(B, D). «pointPullback» = «restrict»",
			func(a *Argument, T *Expr[Set[Set[A]]], N *Expr[ModuleOps[B, D]]) {
				a.Show(
					"pullback keeps each value in the source and pads by zero",
					Funext(),
					StripQuant(),
					Simp(Fwd(pointed_presheaf.CopresheafPullbackDef)),
					Basic())
			})
		productPresheaf := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(B). ∀T:set(set(A)). ∀N:module_ops(B, D).",
			Hypotheses: []string{"comm_ring_on(R)", "module_on(R, N)"},
			Conclusion: "module_site_presheaf(R, open_site(T), «products», «restrict»)",
		}, func(
			a *Argument,
			R *Expr[RingOps[B]],
			T *Expr[Set[Set[A]]],
			N *Expr[ModuleOps[B, D]],
			coefficients Fact,
		) {
			products := a.Have(
				"functions on the point sets form a module presheaf",
				"module_site_presheaf(R, open_site(T), «products», «pointPullback»)",
				By(
					coefficients,
					At(points, T),
					pointed_presheaf.CopresheafFunctionPresheaf.At(
						R,
						a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
						a.TermAs[Fun2[Set[A], A, Bool]]("λU:set(A). U"),
						a.TermAs[Fun2[inclusion, A, A]]("«pointPush»"),
						a.TermAs[Fun[A, ModuleOps[B, D]]]("λx:A. N"))))
			a.Show(
				"its restrictions are the padded restrictions",
				By(products, At(pullback, T, N)))
		})
		functionSheaf := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(B). ∀T:set(set(A)). ∀N:module_ops(B, D).",
			Hypotheses: []string{"is_topology(T)", "comm_ring_on(R)", "module_on(R, N)"},
			Conclusion: "sheaf(T, λU:set(A). «products»(U).carrier, «topRestriction»)",
		}, func(
			a *Argument,
			R *Expr[RingOps[B]],
			T *Expr[Set[Set[A]]],
			N *Expr[ModuleOps[B, D]],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the topology",
				"the scalar ring",
				"the coefficient module")
			a.Show(
				"padded functions form a sheaf on the topology",
				Simp(Fwd(presheaf.Sheaf)),
				SplitConjAll(
					Case(
						"the module presheaf induces a presheaf of sets on the topology",
						Derive(func(b *Argument) {
							C := b.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)")
							carriers := b.TermAs[Fun2[Set[A], Fun[A, D], Bool]]("λU:set(A). «products»(U).carrier")
							restriction := b.TermAs[Fun2[inclusion, Fun[A, D], Fun[A, D]]]("«restrict»")
							setPresheaf := b.Have(
								"the product carriers are a presheaf of sets on the site",
								"site_presheaf(open_site(T), λU:set(A). «products»(U).carrier, «restrict»)",
								By(
									parts[1],
									parts[2],
									At(productPresheaf, R, T, N),
									site.ModulePresheafSets.At(
										R, C, b.TermAs[Fun[Set[A], ModuleOps[B, Fun[A, D]]]]("«products»"), restriction)))
							b.Show(
								"restriction along the inclusion is restriction on the topology",
								By(parts[0], setPresheaf, OpenSitePresheaf.At(T, carriers, restriction)))
						})),
					Case(
						"sections agreeing on the cover have equal point values",
						Derive(func(b *Argument) {
							U := b.FixAs[Set[A]]("U")
							b.FixAs[Set[Set[A]]]("V")
							s, t := b.FixAs[Fun[A, D]]("s"), b.FixAs[Fun[A, D]]("t")
							data := b.Conjuncts(
								b.Assume(),
								"U is open",
								"the cover consists of opens",
								"the cover has union U",
								"s is a section",
								"t is a section",
								"s and t agree on the cover")
							b.Do(Funext())
							b.FixAs[A]("x")
							b.Cases(b.Term("x ∈ U"))
							b.When(
								"a point in U belongs to some member of the cover",
								func(c *Argument, inU Fact) {
									W, member := c.ObtainAs[Set[A]](
										"a covering open containing x",
										"∃W:set(A). W ∈ V ∧ x ∈ W",
										BySets(data[2], inU))
									c.Show(
										"the equal restrictions have equal values at x",
										BySets(member, data[5].At(W)))
								})
							b.Otherwise(
								"outside U both sections vanish",
								func(c *Argument, outside Fact) {
									c.Show(
										"the two padding values are equal",
										BySets(outside, data[3], data[4], At(productValues, N, U, s), At(productValues, N, U, t)))
								})
						})),
					Case(
						"a compatible family gives a function on the union",
						Derive(func(b *Argument) {
							b.FixAs[Set[A]]("U")
							b.FixAs[Set[Set[A]]]("V")
							b.FixAs[Fun2[Set[A], A, D]]("g")
							data := b.Conjuncts(
								b.Assume(),
								"U is open",
								"the cover consists of opens",
								"the cover has union U",
								"every local function is a section",
								"the local sections agree on overlaps")
							covered := b.Have(
								"every point belongs to a covering open",
								"∀x:A. x ∈ U ⇒ ∃W:set(A). W ∈ V ∧ x ∈ W",
								BySets(data[2]))
							_, chosen := b.ObtainAs[Fun[A, Set[A]]](
								"choose a covering open w(x) for each point x",
								"∃w:(A → set(A)). ∀x:A. x ∈ U ⇒ w(x) ∈ V ∧ x ∈ w(x)",
								By(covered))
							s, padded := b.LetAs[Fun[A, D]]("s", "λx:A. COND(x ∈ U, g(w(x), x), N.zero)")
							b.Take(s)
							b.Show(
								"the glued function is a section and recovers every local section",
								SplitConj(
									Case(
										"the chosen value is in the coefficient module at each point of U",
										Derive(func(c *Argument) {
											values := c.Have(
												"the selected section has a value in N at x",
												"∀x:A. x ∈ U ⇒ g(w(x), x) ∈ N.carrier",
												Derive(func(d *Argument) {
													x := d.FixAs[A]("x")
													inU := d.Assume()
													W := d.TermAs[Set[A]]("w(x)")
													d.Show(
														"evaluate the local section at x",
														BySets(inU, chosen.At(x), data[3].At(W), At(productValues, N, W, d.TermAs[Fun[A, D]]("g(w(x))"))))
												}))
											c.Show(
												"the function has the correct values and padding",
												padded.Rw(),
												Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
												BySets(values))
										})),
									Case(
										"each local section agrees with the glued function on its open",
										Derive(func(c *Argument) {
											W := c.FixAs[Set[A]]("W")
											member := c.Assume()
											c.Do(padded.Rw(), Funext())
											x := c.FixAs[A]("x")
											inUnion := c.Have(
												"the covering open lies in the union",
												"W ⊆ U",
												BySets(data[2], member))
											c.Cases(c.Term("x ∈ W"))
											c.When(
												"inside W the chosen section agrees with the section on W",
												func(d *Argument, inW Fact) {
													selected := d.Have(
														"the chosen open contains x and is in the cover",
														"x ∈ U ∧ w(x) ∈ V ∧ x ∈ w(x)",
														BySets(inUnion, inW, chosen.At(x)))
													d.Show(
														"compatibility gives the same value at x",
														BySets(member, inW, selected, data[4].At(W, d.TermAs[Set[A]]("w(x)"))))
												})
											c.Otherwise(
												"outside W both sides use the padding value",
												func(d *Argument, outside Fact) {
													d.Show(
														"both sections take the zero value off W",
														BySets(outside, member, data[3].At(W), At(productValues, N, W, d.TermAs[Fun[A, D]]("g(W)"))))
												})
										}))))
						}))))
		})
		restrictions := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀N:module_ops(B, D). ∀f:morphism_triple(set(A), bool). ∀s:(A → D).",
			Hypotheses: []string{
				"is_topology(T)", "f ∈ open_site(T).morphisms",
				"s ∈ locally_constant_sheaf(T, N, open_site(T).target(f)).carrier",
			},
			Conclusion: "«restrict»(f, s) ∈ locally_constant_sheaf(T, N, open_site(T).source(f)).carrier",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			N *Expr[ModuleOps[B, D]],
			f *Expr[inclusion],
			s *Arrow[A, D],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the topology",
				"the inclusion f",
				"the section over the target")
			from, to := a.TermAs[Set[A]]("f.target"), a.TermAs[Set[A]]("f.source")
			ends := OpenSiteParts.At(T)
			sourceSection := At(sections, T, N, from, s)
			a.Show(
				"local constancy is preserved by restriction to an open subset",
				Simp(Fwd(sections), Fwd(productValues)),
				SplitConj(
					Case(
						"the restricted function has values in N and the required padding",
						BySets(parts[2], parts[1], ends, sourceSection, At(productValues, N, from, s))),
					Case(
						"a constant neighborhood restricts to one in the smaller open",
						BySets(
							parts[0],
							parts[1],
							parts[2],
							ends,
							sourceSection,
							At(jointNeighborhoods, T, to, from, s, s, a.TermAs[Fun[A, D]]("«restrict»(f, s)"))))))
		})
		coveredPoint := ctx.Lemma(Statement{
			Binders:    "∀T:set(set(A)). ∀U:set(A). ∀S:set(morphism_triple(set(A), bool)). ∀x:A.",
			Hypotheses: []string{"S ∈ open_site_coverage(T, U)", "x ∈ U"},
			Conclusion: "∃f:morphism_triple(set(A), bool). f ∈ S ∧ x ∈ f.source ∧ f.source ∈ T ∧ f.source ⊆ U",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			U *Expr[Set[A]],
			S *Expr[Set[inclusion]],
			x *Expr[A],
			cover, point Fact,
		) {
			a.Show(
				"a covered point lies in one of the source opens",
				cover.Simp(Fwd(OpenSiteCoverageDef)),
				BySets(point, cover))
		})
		localMembership := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). " +
				"∀N:module_ops(B, D). " +
				"∀U:set(A). " +
				"∀S:set(morphism_triple(set(A), bool)). " +
				"∀s:(A → D).",
			Hypotheses: []string{
				"S ∈ open_site_coverage(T, U)",
				"s ∈ «products»(U).carrier",
				"∀f:morphism_triple(set(A), bool). " +
					"    f ∈ S ⇒ «restrict»(f, s) ∈ locally_constant_sheaf(T, N, open_site(T).source(f)).carrier",
			},
			Conclusion: "s ∈ locally_constant_sheaf(T, N, U).carrier",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			N *Expr[ModuleOps[B, D]],
			U *Expr[Set[A]],
			S *Expr[Set[inclusion]],
			s *Arrow[A, D],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the covering family",
				"the section over U",
				"its restrictions are locally constant")
			a.Show(
				"a section locally constant on a cover is locally constant on U",
				Simp(Fwd(sections)),
				SplitConj(
					Case(
						"the underlying function already belongs to the product",
						By(parts[1])),
					Case(
						"each point inherits a constant neighborhood from a covering open",
						Simp(Fwd(connected.LocallyConstantOnDef)),
						Derive(func(b *Argument) {
							x := b.FixAs[A]("x")
							inU := b.Assume()
							f, member := b.ObtainAs[MorphismTriple[Set[A], Bool]](
								"an open of the cover containing x",
								"∃f:morphism_triple(set(A), bool). f ∈ S ∧ x ∈ f.source ∧ f.source ∈ T ∧ f.source ⊆ U",
								By(inU, parts[0], At(coveredPoint, T, U, S, x)))
							source := b.TermAs[Set[A]]("f.source")
							restriction := b.TermAs[Fun[A, D]]("«restrict»(f, s)")
							constant := b.Have(
								"the restricted section is locally constant",
								"locally_constant_on(T, f.source, «restrict»(f, s))",
								By(member, parts[2].At(f), At(sections, T, N, source, restriction)))
							V, neighborhood := b.ObtainAs[Set[A]](
								"a neighborhood on which the restriction is constant",
								"∃V:set(A). "+
									"    V ∈ T ∧ x ∈ V ∧ V ⊆ f.source ∧ (∀y:A. y ∈ V ⇒ «restrict»(f, s, y) = «restrict»(f, s, x))",
								By(member, constant, connected.LocallyConstantOnDef.At(T, source, restriction)))
							b.Take(V)
							b.Show(
								"on that neighborhood the original section has the same values",
								BySets(neighborhood, member))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[B]],
			T *Expr[Set[Set[A]]],
			N *Expr[ModuleOps[B, D]],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"the topology",
				"the scalar ring",
				"the coefficient module")
			a.Show(
				"the locally constant sheaf and its sections over the empty and connected opens",
				SplitConjAll(
					Case(
						"local constancy defines a subsheaf of the sheaf of all functions",
						Derive(func(b *Argument) {
							C := b.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)")
							J := b.TermAs[Fun2[Set[A], Set[inclusion], Bool]]("open_site_coverage(T)")
							F := b.TermAs[Fun[Set[A], ModuleOps[B, Fun[A, D]]]]("«products»")
							res := b.TermAs[Fun2[inclusion, Fun[A, D], Fun[A, D]]]("«restrict»")
							carriers := b.TermAs[Fun2[Set[A], Fun[A, D], Bool]]("λU:set(A). «products»(U).carrier")
							locallyConstant := b.TermAs[Fun2[Set[A], Fun[A, D], Bool]](
								"λU:set(A). locally_constant_sheaf(T, N, U).carrier")
							underlyingSheaf := b.Have(
								"the product carriers are a sheaf on the open site",
								"site_sheaf(open_site(T), open_site_coverage(T), λU:set(A). «products»(U).carrier, «restrict»)",
								By(parts[0], parts[1], parts[2], At(functionSheaf, R, T, N), OpenSiteSheaf.At(T, carriers, res)))
							ambient := b.Have(
								"the sheaf of all functions is a sheaf of modules",
								"module_site_sheaf(R, open_site(T), open_site_coverage(T), «products», «restrict»)",
								By(
									parts[1],
									parts[2],
									underlyingSheaf,
									At(productPresheaf, R, T, N),
									site.ModuleSiteSheafDef.At(R, C, J, F, res)))
							submodulesOnSite := b.Have(
								"over each object locally constant sections form a submodule",
								Statement{
									Binders: "∀U:set(A).",
									Hypotheses: []string{
										"U ∈ open_site(T).objects",
									},
									Conclusion: "submodule(R, «products»(U), locally_constant_sheaf(T, N, U).carrier)",
								},
								By(parts[0], parts[1], parts[2], OpenSiteParts.At(T), At(submodules, R, T, N)))
							stable := b.Have(
								"restriction of a locally constant section remains locally constant",
								Statement{
									Binders: "∀f:morphism_triple(set(A), bool). ∀s:(A → D).",
									Hypotheses: []string{
										"f ∈ open_site(T).morphisms",
										"s ∈ locally_constant_sheaf(T, N, open_site(T).target(f)).carrier",
									},
									Conclusion: "«restrict»(f, s) ∈ locally_constant_sheaf(T, N, open_site(T).source(f)).carrier",
								},
								By(parts[0], At(restrictions, T, N)))
							coverage := b.Have(
								"open covers form a coverage",
								"coverage(open_site(T), open_site_coverage(T))",
								By(parts[0], OpenSiteCoverage.At[A, D](T)))
							subSheaf := b.Have(
								"the locally constant submodules therefore form a sheaf",
								"module_site_sheaf(R, "+
									"    open_site(T), "+
									"    open_site_coverage(T), "+
									"    λU:set(A). restrict_module(«products»(U), locally_constant_sheaf(T, N, U).carrier), "+
									"    «restrict»)",
								By(
									coverage,
									ambient,
									submodulesOnSite,
									stable,
									At(localMembership, T, N),
									site.SheafOfSubmodules.At(R, C, J, F, res, locallyConstant)))
							definition := b.Have(
								"these restricted modules are the sections in the definition",
								"(λU:set(A). restrict_module(«products»(U), locally_constant_sheaf(T, N, U).carrier)) = "+
									"locally_constant_sheaf(T, N)",
								Funext(),
								StripQuant(),
								Simp(
									Fwd(LocallyConstantSheafDef),
									Fwd(module_record.RestrictModuleDef),
									Fwd(module_record.ModCarrierDef)),
								Basic())
							b.Show(
								"the locally constant sections form a sheaf of modules",
								By(definition, subSheaf))
						})),
					Case(
						"the empty open has just its zero section",
						By(At(empty, T, N))),
					Case(
						"on nonempty connected opens the constant section map is an isomorphism",
						Cite(constantIsomorphism))))
		})
	}),
})}
