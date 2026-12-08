// conjugate_sum.go — the sum of the conjugates under a finite group of
// automorphisms of C fixing K. Each automorphism is K-linear; the sum of the
// conjugates is fixed by every automorphism, it is not the zero map
// (Dedekind), and it carries an element integral over a principal ideal
// domain inside K to one.

package field_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// AutomorphismLinear — an automorphism of M fixing K is K-linear: it keeps sums
// and products on M, and multiplying by a scalar of K multiplies the image by
// that same scalar.
var AutomorphismLinear = automorphismLinearThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismLinear",
	Key:  "prop_6bacca50050d295a",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(L), K)"},
			{Name: "vectors", Text: "restrict_module(regular_module(field_ring(L)), M)"},
		},
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀g:permutation(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"g ∈ field_automorphisms(L, K, M)",
		},
		Conclusion: "module_homomorphism(«scalars», «vectors», «vectors», permutation_map(g))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			g *Expr[symmetric_group.Permutation[A]],
			subK, subM, KInM, inG Fact,
		) {
			scalars := a.TermAs[module_record.RingOps[A]]("«scalars»")
			vectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»")
			gMap := a.TermAs[Fun[A, A]]("permutation_map(g)")
			laws := a.Conjuncts(
				a.Unfolded(inG, FieldAutomorphismsDef),
				"g permutes M",
				"g keeps sums",
				"g keeps products",
				"g fixes K")
			sums, products, fixes := laws[1], laws[2], laws[3]
			into := a.Have(
				"g maps M into M",
				"∀u:A. u ∈ M ⇒ permutation_map(g, u) ∈ M",
				By(inG, AutomorphismMapsInto.Inst[A]().At(a.TermAs[FieldOps[A]]("L"), K, M, g)))
			scaled := a.Have(
				"g takes a scalar of K out of a product",
				"∀c u:A. c ∈ K ∧ u ∈ M ⇒ permutation_map(g, c * u) = c * permutation_map(g, u)",
				Derive(func(b *Argument) {
					c := b.FixAs[A]("c")
					u := b.FixAs[A]("u")
					members := b.Assume()
					inM := b.Have(
						"c lies in M",
						"c ∈ M",
						BySets(members, KInM))
					b.Show(
						"g keeps the product and fixes c",
						By(Normalized, members, inM, fixes.At(c), products.At(c, u)))
				}))
			a.Show(
				"g meets the conditions of a linear map",
				By(
					field_extension.ExtensionModuleOn.Read(L).At(K, M),
					subK,
					subM,
					KInM,
					into,
					sums,
					scaled,
					module_homomorphism.ModuleHomomorphismDef.At(scalars, vectors, vectors, gMap)))
		}),
})}

// PermutationSumTranslate — a finite sum indexed by a set H of permutations
// is unchanged when each index q is replaced by p q, provided left
// translation by p keeps H inside itself. Permutations cancel on the left,
// so the translation is one-to-one on H, hence onto the finite set H, and
// a sum over the image of a one-to-one map is the sum of the composite.
var PermutationSumTranslate = permutationSumTranslateThm{family.Add(registry.ProofEntry{
	Name: "PermutationSumTranslate",
	Key:  "prop_d5bb80822fc46ca4",
	Build: comm_monoid.CommMonoidOn.Law(Statement{
		Binders: "∀H:set(permutation(D)). ∀p:permutation(D). ∀u:(permutation(D) → A).",
		Hypotheses: []string{
			"finite(H)",
			"∀q:permutation(D). q ∈ H ⇒ p * q ∈ H",
			"∀q:permutation(D). q ∈ H ⇒ u(q) ∈ c",
		},
		Conclusion: "module_sum(op, e, H, λq:permutation(D). u(p * q)) = module_sum(op, e, H, u)",
	},
		func(
			a *Argument,
			monoid comm_monoid.CommMonoidFact[on.C],
			H *Expr[Set[Permutation[D]]],
			p *Expr[Permutation[D]],
			u *Arrow[Permutation[D], A],
			finite, closed, values Fact,
		) {
			translation := a.TermAs[Fun[Permutation[D], Permutation[D]]]("λq:permutation(D). p * q")
			injective := a.Have(
				"permutations cancel on the left, so translation by p is one-to-one",
				"injective_on(H, λq:permutation(D). p * q)",
				By(
					functions.InjectiveOnDef.At(H, translation),
					group.LeftCancel.Read(symmetric_group.SymmetricGroup)))
			a.Show(
				"the translated sum is the sum of u over the image of the translation, which is H",
				CalcEq(
					Leg(
						a.TermAs[A]("module_sum(op, e, image(λq:permutation(D). p * q, H), u)"),
						"summing over the image of a one-to-one map is summing the composite",
						By(
							finite,
							injective,
							closed,
							values,
							finite_sum.ModuleSumImage.Read(monoid).At(H, translation, u))),
					FinalLeg(
						"an injective self-map of the finite set H is onto H",
						By(Normalized, finite, closed, injective, cardinality.InjectiveImpImage.At(H, translation)))))
		}),
})}

// GaloisTraceFixed — the sum of the conjugates of b is fixed by every
// automorphism h: h carries the sum to the sum of the h(g(b)), and multiplying
// by h is a one-to-one self-map of the finite group, so onto it.
var GaloisTraceFixed = galoisTraceFixedThm{family.Add(registry.ProofEntry{
	Name: "GaloisTraceFixed",
	Key:  "prop_bb0c83672c4c0a2f",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "trace", Text: "λb:A. " +
				"    module_sum(L.add, " +
				"        L.zero, " +
				"        field_automorphisms(L, K, M), " +
				"        λg:permutation(A). permutation_map(g, b))"},
			{Name: "scalars", Text: "restrict_ring(field_ring(L), K)"},
			{Name: "vectors", Text: "restrict_module(regular_module(field_ring(L)), M)"},
		},
		Binders: "∀L:field_on(A). ∀K M:set(A). ∀h:permutation(A). ∀b:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, M)",
			"K ⊆ M",
			"finite(field_automorphisms(L, K, M))",
			"h ∈ field_automorphisms(L, K, M)",
			"b ∈ M",
		},
		Conclusion: "permutation_map(h, «trace»(b)) = «trace»(b)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M *Expr[Set[A]],
			h *Expr[symmetric_group.Permutation[A]],
			b *Expr[A],
			subK, subM, KInM, finiteG, hIn, bIn Fact,
		) {
			l := a.TermAs[FieldOps[A]]("L")
			scalars := a.TermAs[module_record.RingOps[A]]("«scalars»")
			vectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»")
			permutations := a.TermAs[group.GroupOps[symmetric_group.Permutation[A]]]("permutation_group")
			G := a.TermAs[Set[symmetric_group.Permutation[A]]]("field_automorphisms(L, K, M)")
			hMap := a.TermAs[Fun[A, A]]("permutation_map(h)")
			evaluate := a.TermAs[Fun[symmetric_group.Permutation[A], A]](
				"λg:permutation(A). permutation_map(g, b)")
			moduleM := a.Have(
				"M is a module over K",
				"module_on(«scalars», «vectors»)",
				By(L, subK, subM, KInM, field_extension.ExtensionModuleOn.Read(L).At(K, M)))
			conjugates := a.Have(
				"each conjugate of b lies in M",
				"∀g:permutation(A). g ∈ field_automorphisms(L, K, M) ⇒ permutation_map(g, b) ∈ M",
				Derive(func(c *Argument) {
					g := c.FixAs[symmetric_group.Permutation[A]]("g")
					gIn := c.Assume()
					c.Show(
						"g maps M into itself",
						By(gIn, bIn, AutomorphismMapsInto.At(l, K, M, g, b)))
				}))
			linearH := a.Have(
				"h is linear over K",
				"module_homomorphism(«scalars», «vectors», «vectors», permutation_map(h))",
				By(L, subK, subM, KInM, hIn, AutomorphismLinear.At(l, K, M, h)))
			mapped := a.Have(
				"h carries the sum of the conjugates to the sum of their images",
				"permutation_map(h, «trace»(b)) = "+
					"module_sum(L.add, "+
					"    L.zero, "+
					"    field_automorphisms(L, K, M), "+
					"    λg:permutation(A). permutation_map(h, permutation_map(g, b)))",
				By(
					finiteG,
					conjugates,
					linearH,
					module_homomorphism.HomSum.At(scalars, vectors, vectors, hMap, G, evaluate)))
			subgroup := a.Conjuncts(
				AutomorphismsSubgroup.Read(L).At(K, M),
				"the automorphisms are a subgroup",
				"inside the symmetric group of M")[0]
			products := a.Have(
				"multiplying by h keeps the group",
				Statement{
					Binders:    "∀g:permutation(A).",
					Hypotheses: []string{"g ∈ field_automorphisms(L, K, M)"},
					Conclusion: "permutation_compose(h, g) ∈ field_automorphisms(L, K, M)",
				},
				Derive(func(c *Argument) {
					g := c.FixAs[symmetric_group.Permutation[A]]("g")
					gIn := c.Assume()
					c.Show(
						"a subgroup is closed under products",
						By(hIn, gIn, subgroup, group.SubgroupMul.At(permutations, G, h, g)))
				}))
			compose := a.Have(
				"the composite moves b by g and then by h",
				"∀g:permutation(A). "+
					"    permutation_map(h, permutation_map(g, b)) = permutation_map(permutation_compose(h, g), b)",
				a.ForEach(func(g *Expr[symmetric_group.Permutation[A]]) Action {
					return By(symmetric_group.MapCompose.At(h, g, b))
				}))
			a.Show(
				"the sum of the h(g(b)) is the sum over the group "+
					"translated by h, which is the sum of the conjugates",
				mapped.Rw(),
				Simp(Fwd(compose)),
				By(
					finiteG,
					products,
					conjugates,
					PermutationSumTranslate.Read(module.AddMonoidOn.Read(moduleM)).At(G, h, evaluate)))
		}),
})}

// GaloisTraceNonzero — the sum of the automorphisms is not the zero map: they
// are independent (Dedekind), and the identity lies among them with coefficient
// one.
var GaloisTraceNonzero = galoisTraceNonzeroThm{family.Add(registry.ProofEntry{
	Name: "GaloisTraceNonzero",
	Key:  "prop_fa4e0b95f7254b7e",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "trace", Text: "λb:A. " +
				"    module_sum(L.add, " +
				"        L.zero, " +
				"        field_automorphisms(L, K, M), " +
				"        λg:permutation(A). permutation_map(g, b))"},
		},
		Binders: "∀L:field_on(A). ∀K M:set(A).",
		Hypotheses: []string{
			"subfield(L, M)",
			"finite(field_automorphisms(L, K, M))",
		},
		Conclusion: "∃b:A. b ∈ M ∧ «trace»(b) ≠ L.zero",
	},
		func(a *Argument, L field.FieldFact[on.L], K, M *Expr[Set[A]], subM, finiteG Fact) {
			l := a.TermAs[FieldOps[A]]("L")
			permutations := a.TermAs[group.GroupOps[symmetric_group.Permutation[A]]]("permutation_group")
			G := a.TermAs[Set[symmetric_group.Permutation[A]]]("field_automorphisms(L, K, M)")
			add := a.TermAs[Op[A]]("L.add")
			zero := a.TermAs[A]("L.zero")
			unit := a.TermAs[Fun[symmetric_group.Permutation[A], A]]("λq:permutation(A). L.one")
			identity := a.TermAs[symmetric_group.Permutation[A]]("permutation_identity")
			vanishes := a.SupposeNot()
			everywhere := a.Have(
				"then the sum of the conjugates vanishes on M",
				"∀b:A. b ∈ M ⇒ «trace»(b) = L.zero",
				By(vanishes))
			coefficient := a.Have(
				"so does the combination of the automorphisms with coefficient one",
				Statement{
					Binders:    "∀b:A.",
					Hypotheses: []string{"b ∈ M"},
					Conclusion: "module_sum(L.add, " +
						"    L.zero, " +
						"    field_automorphisms(L, K, M), " +
						"    λr:permutation(A). (λq:permutation(A). L.one)(r) * permutation_map(r, b)) = " +
						"L.zero",
				},
				Derive(func(c *Argument) {
					b := c.FixAs[A]("b")
					bIn := c.Assume()
					unitTimes := c.TermAs[Fun[symmetric_group.Permutation[A], A]](
						"λr:permutation(A). (λq:permutation(A). L.one)(r) * permutation_map(r, b)")
					evaluate := c.TermAs[Fun[symmetric_group.Permutation[A], A]](
						"λg:permutation(A). permutation_map(g, b)")
					each := c.Have(
						"one fixes each conjugate of b",
						Statement{
							Binders:    "∀r:permutation(A).",
							Hypotheses: []string{"r ∈ field_automorphisms(L, K, M)"},
							Conclusion: "L.one * permutation_map(r, b) = permutation_map(r, b)",
						},
						Derive(func(d *Argument) {
							r := d.FixAs[symmetric_group.Permutation[A]]("r")
							rIn := d.Assume()
							inM := d.Have(
								"the conjugate lies in M",
								"permutation_map(r, b) ∈ M",
								By(rIn, bIn, AutomorphismMapsInto.At(l, K, M, r, b)))
							inField := d.Have(
								"so it lies in L",
								"permutation_map(r, b) ∈ L.carrier",
								BySets(inM, subM, field.SubfieldSubset.At(l, M)))
							d.Show(
								"one is the identity of L",
								ByArith(L, inField))
						}))
					c.Show(
						"the combination is the sum of the conjugates",
						By(each, bIn, everywhere, finite_sum.ModuleSumCongruence.At(add, zero, G, unitTimes, evaluate)))
				}))
			subgroup := a.Conjuncts(
				AutomorphismsSubgroup.Read(L).At(K, M),
				"the automorphisms are a subgroup",
				"inside the symmetric group of M")[0]
			identityIn := a.Have(
				"the identity is an automorphism",
				"permutation_identity ∈ field_automorphisms(L, K, M)",
				By(subgroup, group.SubgroupOne.At(permutations, G)))
			a.Show(
				"the coefficient one of the identity would vanish",
				By(
					L,
					subM,
					finiteG,
					coefficient,
					identityIn,
					comm_ring.OneIn.Read(field.RingOn.Read(L)),
					field.OneNotZeroOn.Read(L),
					set_order.SubsetRefl.At(G),
					Dedekind.Read(L).At(K, M, G, unit, identity)))
		}),
})}

// GaloisTraceIntegral — the sum of the conjugates of an integral element is
// integral: a monic relation over S ⊆ K has its coefficients fixed by the
// group, so each conjugate is a root of the same relation, and a finite sum of
// integral elements is integral.
var GaloisTraceIntegral = galoisTraceIntegralThm{family.Add(registry.ProofEntry{
	Name: "GaloisTraceIntegral",
	Key:  "prop_fd7e1d997f116154",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "trace", Text: "λb:A. " +
				"    module_sum(L.add, " +
				"        L.zero, " +
				"        field_automorphisms(L, K, M), " +
				"        λg:permutation(A). permutation_map(g, b))"},
			{Name: "ring", Text: "restrict_ring(field_ring(L), S)"},
		},
		Binders: "∀L:field_on(A). ∀K M S:set(A). ∀b:A.",
		Hypotheses: []string{
			"subfield(L, M)",
			"K ⊆ M",
			"finite(field_automorphisms(L, K, M))",
			"subring(field_ring(L), S)",
			"S ⊆ K",
			"b ∈ M",
			"integral_over(«ring», b)",
		},
		Conclusion: "integral_over(«ring», «trace»(b))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			K, M, S *Expr[Set[A]],
			b *Expr[A],
			subM, KInM, finiteG, subS, SInK, bIn, integral Fact,
		) {
			l := a.TermAs[FieldOps[A]]("L")
			G := a.TermAs[Set[symmetric_group.Permutation[A]]]("field_automorphisms(L, K, M)")
			zero := a.TermAs[A]("L.zero")
			evaluate := a.TermAs[Fun[symmetric_group.Permutation[A], A]](
				"λg:permutation(A). permutation_map(g, b)")
			p, relation := a.UnpackAs[Fun[Nat, A]](a.Unfolded(integral, integral_element.IntegralOverDef), "p")
			parts := a.Conjuncts(
				relation,
				"p is over S",
				"p is monic",
				"of positive degree",
				"b is a root of p")
			overK := a.Have(
				"p is over K",
				"polynomial_over(K, p)",
				By(SInK, parts[0], polynomial.PolynomialOverMono.At(zero, S, K, p)))
			conjugates := a.Have(
				"each conjugate of b is a root of p, so integral over S",
				Statement{
					Binders:    "∀g:permutation(A).",
					Hypotheses: []string{"g ∈ field_automorphisms(L, K, M)"},
					Conclusion: "permutation_map(g, b) ∈ L.carrier ∧ integral_over(«ring», permutation_map(g, b))",
				},
				Derive(func(c *Argument) {
					g := c.FixAs[symmetric_group.Permutation[A]]("g")
					gIn := c.Assume()
					root := c.Have(
						"g fixes K, so it sends the root b of p to a root of p",
						"polynomial_eval(p, permutation_map(g, b)) = L.zero",
						By(L, subM, KInM, gIn, overK, bIn, parts[3], AutomorphismPermutesRoots.At(l, K, M, p, g, b)))
					inField := c.Have(
						"the conjugate lies in M, and so in L",
						"permutation_map(g, b) ∈ L.carrier",
						BySets(gIn, bIn, AutomorphismMapsInto.At(l, K, M, g, b), subM, field.SubfieldSubset.At(l, M)))
					integralConjugate := c.Have(
						"the same monic relation holds at the conjugate",
						"integral_over(«ring», permutation_map(g, b))",
						Simp(Fwd(integral_element.IntegralOverDef)),
						Witness(p),
						By(parts[0], parts[1], parts[2], root))
					c.Show(
						"it lies in L and is integral",
						By(inField, integralConjugate))
				}))
			a.Show(
				"a finite sum of integral elements is integral",
				By(L, subS, finiteG, conjugates, integral_element.IntegralModuleSum.At(l, S, G, evaluate)))
		}),
})}
