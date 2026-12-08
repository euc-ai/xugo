package polynomial_encoding

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ParametricSpanProduct — a product of ideals of a subring S of a field,
// each spanned by the values of finitely many polynomials at the parameters,
// is spanned by the values of finitely many polynomials: by induction along
// the list of factors, the product of two spans is spanned by the products
// of their generators (IndexedIdealProduct), and the value of a product of
// polynomials is the product of their values.
var ParametricSpanProduct = parametricSpanProductThm{family.Add(registry.ProofEntry{
	Name: "ParametricSpanProduct",
	Key:  "prop_64c959634ccfc196",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀S:set(A). " +
			"∀I:set(num). " +
			"∀K:set(num → A). " +
			"∀U:(B → set(C)). " +
			"∀H:(B → C → (num → num) → A). " +
			"∀N:((num → A) → B → set(A)). " +
			"∀l:list(B).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀θ:(num → A). ∀i:num. θ ∈ K ∧ i ∈ I ⇒ θ(i) ∈ S",
			"∀b:B. " +
				"    list_member(b, l) ⇒ " +
				"    finite(U(b)) ∧ (∀z:C. z ∈ U(b) ⇒ H(b, z) ∈ polynomial_algebra(«chart», I))",
			"∀θ:(num → A). ∀b:B. θ ∈ K ∧ list_member(b, l) ⇒ N(θ, b) = «generated»(θ, b)",
		},
		Conclusion: "∃Z:set((num → num) → A). " +
			"    finite(Z) ∧ " +
			"    Z ⊆ polynomial_algebra(«chart», I) ∧ " +
			"    (∀θ:(num → A). θ ∈ K ⇒ «idealProduct»(θ, l) = «spanned»(θ, Z))",
		Abbrev: Abbrev{
			// The subring S as a ring, and the polynomials over it in the variables I.
			{Name: "chart", Text: "restrict_ring(field_ring(L), S)"},
			{Name: "parameterRing", Text: "polynomial_algebra_ring(«chart», I)"},
			// The ideal spanned by the values at θ of a set of polynomials, the ideal at the label b,
			// and the product of the ideals along a list of labels.
			{Name: "spanned", Text: "λθ:(num → A). λZ:set((num → num) → A). " +
				"    ideal_span(«chart», image(λp:((num → num) → A). polynomial_value(«chart», p, θ), Z))"},
			{Name: "generated", Text: "λθ:(num → A). λb:B. " +
				"    ideal_span(«chart», image(λz:C. polynomial_value(«chart», H(b, z), θ), U(b)))"},
			{Name: "idealProduct", Text: "λθ:(num → A). λw:list(B). " +
				"    list_fold(λb:B. λY:set(A). fractional_mul(field_ring(L), S, Y, N(θ, b)), w, S)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		I *Expr[Set[Nat]],
		K *Expr[Set[Fun[Nat, A]]],
		U *Expr[Fun[B, Set[C]]],
		H *Expr[Fun[B, Fun[C, Fun[Fun[Nat, Nat], A]]]],
		N *Expr[Fun[Fun[Nat, A], Fun[B, Set[A]]]],
		ambient Fact,
	) {
		type env = Fun[Nat, A]
		type poly = Fun[Fun[Nat, Nat], A]
		given := a.Conjuncts(
			ambient,
			"S is a subring of the field",
			"the parameters of K take values in S at the variables")
		subring, parameters := given[0], given[1]
		chart := a.TermAs[RingOps[A]]("«chart»")
		P := a.TermAs[RingOps[poly]]("«parameterRing»")
		identity := a.TermAs[Fun[A, A]]("λa:A. a")
		ring := a.Have(
			"S is a commutative ring with L's operations",
			"comm_ring_on(«chart») ∧ «chart».carrier = S ∧ «chart».one = L.one ∧ «chart».mul = L.mul",
			By(
				subring,
				comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(S),
				module_record.RestrictRingDef,
				module_record.RingCarrierDef,
				module_record.RingOneDef,
				module_record.RingMulDef,
				field.FieldRingDef))
		lawful := a.Have(
			"the polynomials over S in I form a commutative ring",
			"comm_ring_on(«parameterRing»)",
			By(ring, polynomial_algebra.PolynomialAlgebraCommRingOn.At(chart, I)))
		carrier := a.Have(
			"whose members are those polynomials",
			"«parameterRing».carrier = polynomial_algebra(«chart», I)",
			Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
			Basic())
		evaluation := a.Have(
			"evaluation at parameters of K is a ring map into S",
			Statement{
				Binders: "∀θ:(num → A).",
				Hypotheses: []string{
					"θ ∈ K",
				},
				Conclusion: "ring_homomorphism(«parameterRing», " +
					"    «chart», " +
					"    polynomial_algebra_eval(«chart», «chart», λa:A. a, θ))",
			},
			Derive(func(b *Argument) {
				theta := b.FixAs[env]("θ")
				in := b.Assume()
				b.Show(
					"the identity is a ring map, and θ takes values in S at the variables",
					By(
						in,
						parameters,
						ring,
						ring_homomorphism.RingHomIdentity.At(chart),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalHom.At(chart, chart, identity, theta, I)))
			}))
		a.Induct("l")
		a.Base(
			"the empty product is S, spanned by the value one of the polynomial one",
			func(b *Argument) {
				b.Assume()
				one := b.Have(
					"S is spanned by its one",
					"ideal_span(«chart», {«chart».one}) = S",
					BySets(
						ring,
						ring_ideal.IdealOneIff.At(chart, b.TermAs[Set[A]]("ideal_span(«chart», {«chart».one})")),
						ring_ideal.SpanIdeal.At(chart, b.TermAs[Set[A]]("{«chart».one}")),
						ring_ideal.SpanContains.At(chart, b.TermAs[Set[A]]("{«chart».one}")),
						comm_ring.OneIn.At(chart)))
				b.Take(b.TermAs[Set[poly]]("{«parameterRing».one}"))
				unit := b.Have(
					"the polynomial one is a polynomial",
					"finite({«parameterRing».one}) ∧ {«parameterRing».one} ⊆ polynomial_algebra(«chart», I)",
					BySets(
						lawful,
						finite_set.FiniteSing.At(b.TermAs[poly]("«parameterRing».one")),
						comm_ring.OneIn.At(P)))
				values := b.Have(
					"at every parameter of K the value of one is one",
					"∀θ:(num → A). θ ∈ K ⇒ «idealProduct»(θ, nil) = «spanned»(θ, {«parameterRing».one})",
					Derive(func(c *Argument) {
						theta := c.FixAs[env]("θ")
						in := c.Assume()
						ev := c.Have(
							"evaluation at θ is a ring map",
							"ring_homomorphism(«parameterRing», "+
								"    «chart», "+
								"    polynomial_algebra_eval(«chart», «chart», λa:A. a, θ))",
							By(in, evaluation.At(theta)))
						valueOne := c.Have(
							"so it sends one to one",
							"polynomial_value(«chart», «parameterRing».one, θ) = «chart».one",
							By(ev, PolynomialValueDef, ring_homomorphism.MapOne.Read(ev)))
						single := c.Have(
							"the values of {one} are {one}",
							"image(λp:((num → num) → A). polynomial_value(«chart», p, θ), {«parameterRing».one}) = "+
								"{«chart».one}",
							BySets(valueOne))
						c.Show(
							"the empty product is S",
							By(single, one, list.ListFoldDef))
					}))
				b.Show(
					"this polynomial",
					By(unit, values))
			})
		a.Step(
			"multiply the product along t by the ideal at h: its generators multiply",
			func(b *Argument, ih Fact) {
				b.StepArgs("h", "t")
				given := b.Conjuncts(
					b.Assume(),
					"the generators at each label of cons(h, t) are finitely many polynomials",
					"the ideal at each label of cons(h, t) is spanned by their values")
				tail := b.Have(
					"so along t",
					"(∀b:B. "+
						"    list_member(b, t) ⇒ "+
						"    finite(U(b)) ∧ (∀z:C. z ∈ U(b) ⇒ H(b, z) ∈ polynomial_algebra(«chart», I))) ∧ "+
						"(∀θ:(num → A). ∀b:B. θ ∈ K ∧ list_member(b, t) ⇒ N(θ, b) = «generated»(θ, b))",
					By(given[0], given[1], list.ListMemberDef))
				head := b.Conjuncts(
					b.Have(
						"and at h",
						"finite(U(h)) ∧ "+
							"(∀z:C. z ∈ U(h) ⇒ H(h, z) ∈ polynomial_algebra(«chart», I)) ∧ "+
							"(∀θ:(num → A). θ ∈ K ⇒ N(θ, h) = «generated»(θ, h))",
						By(given[0], given[1], list.ListMemberDef)),
					"there are finitely many generators at h",
					"they are polynomials",
					"they span the ideal at h")
				Z, spanned := b.ObtainAs[Set[poly]](
					"by induction the product along t is spanned by the values of finitely many polynomials Z",
					"∃Z:set((num → num) → A). "+
						"    finite(Z) ∧ "+
						"    Z ⊆ polynomial_algebra(«chart», I) ∧ "+
						"    (∀θ:(num → A). θ ∈ K ⇒ «idealProduct»(θ, t) = «spanned»(θ, Z))",
					By(tail, ih),
					Named("Z"))
				tailParts := b.Conjuncts(
					spanned,
					"Z is finite",
					"Z consists of polynomials",
					"Z spans the product along t")
				gens := b.TermAs[Set[C]]("U(h)")
				cross := b.TermAs[Set[Prod[poly, C]]]("set_cross(Z, U(h))")
				multiply := b.TermAs[Fun[Prod[poly, C], poly]](
					"λr:prod((num → num) → A, C). «parameterRing».mul(fst(r), H(h, snd(r)))")
				terms := b.Have(
					"a polynomial of Z times a generator at h is a polynomial",
					Statement{
						Binders: "∀r:prod((num → num) → A, C).",
						Hypotheses: []string{
							"r ∈ set_cross(Z, U(h))",
						},
						Conclusion: "fst(r) ∈ polynomial_algebra(«chart», I) ∧ " +
							"H(h, snd(r)) ∈ polynomial_algebra(«chart», I) ∧ " +
							"«parameterRing».mul(fst(r), H(h, snd(r))) ∈ polynomial_algebra(«chart», I)",
					},
					Derive(func(c *Argument) {
						r := c.FixAs[Prod[poly, C]]("r")
						in := c.Assume()
						factors := c.Have(
							"both factors are polynomials",
							"fst(r) ∈ polynomial_algebra(«chart», I) ∧ H(h, snd(r)) ∈ polynomial_algebra(«chart», I)",
							BySets(in, tailParts[1], head[1], set_product.InCrossProjections.At(Z, gens, r)))
						c.Show(
							"so is their product",
							By(
								factors,
								lawful,
								carrier,
								comm_ring.MulIn.At(P, c.TermAs[poly]("fst(r)"), c.TermAs[poly]("H(h, snd(r))"))))
					}))
				products := b.TermAs[Set[poly]](
					"image(λr:prod((num → num) → A, C). «parameterRing».mul(fst(r), H(h, snd(r))), set_cross(Z, U(h)))")
				finiteProducts := b.Have(
					"there are finitely many such products",
					"finite(image(λr:prod((num → num) → A, C). «parameterRing».mul(fst(r), H(h, snd(r))), "+
						"        set_cross(Z, U(h))))",
					By(
						tailParts[0],
						head[0],
						finite_set.FiniteProduct.At(Z, gens),
						finite_set.FiniteImage.At(multiply, cross)))
				inside := b.Have(
					"and they are polynomials",
					"image(λr:prod((num → num) → A, C). «parameterRing».mul(fst(r), H(h, snd(r))), "+
						"    set_cross(Z, U(h))) ⊆ "+
						"polynomial_algebra(«chart», I)",
					BySets(terms))
				spans := b.Have(
					"their values span the product along cons(h, t)",
					Statement{
						Binders: "∀θ:(num → A).",
						Hypotheses: []string{
							"θ ∈ K",
						},
						Conclusion: "«idealProduct»(θ, cons(h, t)) = " +
							"«spanned»(θ, " +
							"    image(λr:prod((num → num) → A, C). «parameterRing».mul(fst(r), H(h, snd(r))), " +
							"        set_cross(Z, U(h))))",
					},
					Derive(func(c *Argument) {
						theta := c.FixAs[env]("θ")
						in := c.Assume()
						ev := c.Have(
							"evaluation at θ is a ring map",
							"ring_homomorphism(«parameterRing», "+
								"    «chart», "+
								"    polynomial_algebra_eval(«chart», «chart», λa:A. a, θ))",
							By(in, evaluation.At(theta)))
						valuesInS := c.Have(
							"the values at θ of the polynomials of Z and of the generators at h lie in S",
							"image(λp:((num → num) → A). polynomial_value(«chart», p, θ), Z) ⊆ S ∧ "+
								"image(λz:C. polynomial_value(«chart», H(h, z), θ), U(h)) ⊆ S",
							BySets(
								ev,
								ring,
								lawful,
								carrier,
								tailParts[1],
								head[1],
								PolynomialValueDef,
								ring_homomorphism.MapIn.Read(ev)))
						generated := c.Have(
							"the product of the two spans is spanned by the products of their generators",
							"fractional_mul(field_ring(L), S, «spanned»(θ, Z), «generated»(θ, h)) = "+
								"ideal_span(«chart», "+
								"    image(λr:prod((num → num) → A, C). "+
								"            polynomial_value(«chart», fst(r), θ) * polynomial_value(«chart», H(h, snd(r)), θ), "+
								"        set_cross(Z, U(h))))",
							By(
								subring,
								valuesInS,
								fractional_ideal.IndexedIdealProduct.Read(L).At(
									S,
									Z,
									gens,
									c.TermAs[Fun[poly, A]]("λp:((num → num) → A). polynomial_value(«chart», p, θ)"),
									c.TermAs[Fun[C, A]]("λz:C. polynomial_value(«chart», H(h, z), θ)"))))
						pointwise := c.Have(
							"evaluation is multiplicative",
							Statement{
								Binders: "∀r:prod((num → num) → A, C).",
								Hypotheses: []string{
									"r ∈ set_cross(Z, U(h))",
								},
								Conclusion: "polynomial_value(«chart», «parameterRing».mul(fst(r), H(h, snd(r))), θ) = " +
									"polynomial_value(«chart», fst(r), θ) * polynomial_value(«chart», H(h, snd(r)), θ)",
							},
							Derive(func(d *Argument) {
								r := d.FixAs[Prod[poly, C]]("r")
								inCross := d.Assume()
								d.Show(
									"the value of a product is the product of the values",
									By(
										inCross,
										ev,
										terms.At(r),
										lawful,
										carrier,
										ring,
										PolynomialValueDef,
										At(
											ring_homomorphism.MapMul,
											P,
											chart,
											d.TermAs[Fun[poly, A]]("polynomial_algebra_eval(«chart», «chart», λa:A. a, θ)"),
											d.TermAs[poly]("fst(r)"),
											d.TermAs[poly]("H(h, snd(r))"))))
							}))
						same := c.Have(
							"so the products of the values are the values of the products",
							"image(λr:prod((num → num) → A, C). "+
								"        polynomial_value(«chart», fst(r), θ) * polynomial_value(«chart», H(h, snd(r)), θ), "+
								"    set_cross(Z, U(h))) = "+
								"image(λp:((num → num) → A). polynomial_value(«chart», p, θ), "+
								"    image(λr:prod((num → num) → A, C). «parameterRing».mul(fst(r), H(h, snd(r))), "+
								"        set_cross(Z, U(h))))",
							BySets(pointwise))
						c.Show(
							"the product along cons(h, t) is the product along t times the ideal at h",
							By(in, list.ListFoldDef, tailParts[2].At(theta), head[2].At(theta), generated, same))
					}))
				b.Take(products)
				b.Show(
					"these products",
					By(finiteProducts, inside, spans))
			})
	}),
})}
