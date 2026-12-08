// endomorphism.go — the endomorphisms of an abelian group as a ring: the
// homomorphisms of G into itself, added, negated and subtracted pointwise
// in G and multiplied by composition, with the identity of the carrier as
// one; and a power in that ring is an iterate of the map on the carrier.

package ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// EndomorphismRingDef — `endomorphism_ring(G)`, the ring of endomorphisms
// of G. Its members are the homomorphisms of G into itself that send every
// point off G.carrier to G.one: two maps are equal only when they agree at
// every point, so each endomorphism is one member, fixed by its values on
// the carrier. They are added, negated and subtracted pointwise in G and
// multiplied by composition; zero is the constant map to G.one, and one is
// the identity on the carrier.
var EndomorphismRingDef = endomorphismRingDefThm{family.Define(registry.DefEntry{
	Name:  "EndomorphismRingDef",
	Key:   "prop_22ed466440849e3",
	Const: "endomorphism_ring",
	Type:  "group_ops(A) → ring_ops(A → A)",
	Equations: []string{
		"∀G:group_ops(A). " +
			"    endomorphism_ring(G) = " +
			"    mk_ring(λf:(A → A). λg:(A → A). λx:A. G.mul(f(x), g(x)), " +
			"        λx:A. G.one, " +
			"        λf:(A → A). λx:A. G.inv(f(x)), " +
			"        λf:(A → A). λg:(A → A). f ∘ g, " +
			"        λx:A. COND(x ∈ G.carrier, x, G.one), " +
			"        λf:(A → A). λg:(A → A). λx:A. G.mul(f(x), G.inv(g(x))), " +
			"        {f:(A → A) | group_homomorphism(G, G, f) ∧ (∀x:A. x ∉ G.carrier ⇒ f(x) = G.one)})",
	},
})}

// EndomorphismRingOn — the endomorphisms of an abelian group form a ring.
// Every value of a member lies in G.carrier — on the carrier because it is
// a homomorphism's, off it because it is G.one — so each axiom is G's law
// at the values. The pointwise product of two members and the pointwise
// inverse of one are homomorphisms because G is abelian, and so is a
// composite of two; one is the identity on the carrier, which a member's
// values never leave, and a member sends the points off the carrier where
// one sends them, to G.one.
var EndomorphismRingOn = endomorphismRingOnThm{family.Add(registry.ProofEntry{
	Name: "EndomorphismRingOn",
	Key:  "prop_a52cf2583a68661d",
	Build: abelian_group.AbelianGroupOn.Law(Statement{
		Conclusion: "ring_on(endomorphism_ring(G))",
		Abbrev: Abbrev{
			{Name: "endomorphisms", Text: "{f:(A → A) | " +
				"    group_homomorphism(G, G, f) ∧ (∀x:A. x ∉ G.carrier ⇒ f(x) = G.one)}"},
		},
	},
		func(a *Argument, abelian abelian_group.AbelianGroupFact[on.G]) {
			grp := abelian_group.GroupOn.Read(abelian)
			monoid := abelian_group.MonoidOn.Read(abelian)
			oneIn := group.OneIn.Read(grp)
			inEndomorphisms := a.Have(
				"a member is a homomorphism of G into itself that is G.one off the carrier",
				"∀f:(A → A). "+
					"    f ∈ «endomorphisms» ⇔ group_homomorphism(G, G, f) ∧ (∀x:A. x ∉ G.carrier ⇒ f(x) = G.one)",
				BySets())
			values := a.Have(
				"a member's values lie in G.carrier: on the carrier a homomorphism's, off it G.one",
				"∀f:(A → A). ∀x:A. f ∈ «endomorphisms» ⇒ f(x) ∈ G.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, A]]("f")
					b.FixAs[A]("x")
					member := b.Assume()
					parts := b.Conjuncts(
						b.Have(
							"f is a homomorphism that is G.one off the carrier",
							"group_homomorphism(G, G, f) ∧ (∀y:A. y ∉ G.carrier ⇒ f(y) = G.one)",
							By(inEndomorphisms, member)),
						"a homomorphism of G into itself",
						"that is G.one off the carrier")
					b.Cases(b.TermAs[Bool]("x ∈ G.carrier"))
					b.When(
						"on the carrier a homomorphism stays in it",
						func(c *Argument, onCarrier Fact) {
							c.Show(
								"a homomorphism maps the carrier into itself",
								By(parts[0], onCarrier, group_homomorphism.MapIn))
						})
					b.Otherwise(
						"off the carrier the value is G.one",
						func(c *Argument, offCarrier Fact) {
							c.Show(
								"G.one lies in the carrier",
								By(parts[1], offCarrier, oneIn))
						})
				}))
			// The additive group: the constant map to G.one, the pointwise
			// product and the pointwise inverse are members.
			zeroIn := a.Have(
				"the constant map to G.one is a member",
				"(λx:A. G.one) ∈ «endomorphisms»",
				Simp(Fwd(inEndomorphisms), Fwd(group_homomorphism.GroupHomomorphism)),
				By(grp, oneIn, group.LeftIdentityOn.Read(grp)))
			sumIn := a.Have(
				"the pointwise product of two members is a member, G being abelian",
				"∀f g:(A → A). f ∈ «endomorphisms» ∧ g ∈ «endomorphisms» ⇒ (λx:A. f(x) * g(x)) ∈ «endomorphisms»",
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, A]]("f")
					b.FixAs[Fun[A, A]]("g")
					members := b.Assume()
					parts := b.Conjuncts(
						b.Have(
							"f and g are homomorphisms that are G.one off the carrier",
							"group_homomorphism(G, G, f) ∧ "+
								"(∀y:A. y ∉ G.carrier ⇒ f(y) = G.one) ∧ "+
								"group_homomorphism(G, G, g) ∧ "+
								"(∀y:A. y ∉ G.carrier ⇒ g(y) = G.one)",
							By(inEndomorphisms, members)),
						"f is a homomorphism",
						"that is G.one off the carrier",
						"g is a homomorphism",
						"that is G.one off the carrier")
					homF, homG := parts[0], parts[2]
					preserves := b.Have(
						"the pointwise product keeps products: the factors interchange",
						"∀x y:A. x ∈ G.carrier ∧ y ∈ G.carrier ⇒ f(x * y) * g(x * y) = f(x) * g(x) * (f(y) * g(y))",
						Derive(func(c *Argument) {
							c.FixAs[A]("x")
							c.FixAs[A]("y")
							points := c.Assume()
							c.Show(
								"f(x·y)·g(x·y) is f(x)·f(y)·(g(x)·g(y)), whose middle factors interchange",
								Simp(Fwd(group_homomorphism.MapMul.Read(homF)), Fwd(group_homomorphism.MapMul.Read(homG))),
								By(points, homF, homG, comm_monoid.InterchangeOn.Read(monoid), group_homomorphism.MapIn))
						}))
					hom := b.Have(
						"the pointwise product is a homomorphism",
						"group_homomorphism(G, G, λx:A. f(x) * g(x))",
						Simp(Fwd(group_homomorphism.GroupHomomorphism)),
						By(grp, preserves, homF, homG, group.MulIn.Read(grp), group_homomorphism.MapIn))
					offCarrier := b.Have(
						"off the carrier it is G.one · G.one, which is G.one",
						"∀x:A. x ∉ G.carrier ⇒ f(x) * g(x) = G.one",
						Derive(func(c *Argument) {
							c.FixAs[A]("x")
							off := c.Assume()
							c.Show(
								"f and g send x to G.one",
								Simp(Fwd(parts[1]), Fwd(parts[3]), Fwd(off)),
								By(group.LeftIdentityOn.Read(grp), oneIn))
						}))
					b.Show(
						"a homomorphism that is G.one off the carrier is a member",
						By(inEndomorphisms, hom, offCarrier))
				}))
			negIn := a.Have(
				"the pointwise inverse of a member is a member, G being abelian",
				"∀f:(A → A). f ∈ «endomorphisms» ⇒ (λx:A. G.inv(f(x))) ∈ «endomorphisms»",
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, A]]("f")
					member := b.Assume()
					parts := b.Conjuncts(
						b.Have(
							"f is a homomorphism that is G.one off the carrier",
							"group_homomorphism(G, G, f) ∧ (∀y:A. y ∉ G.carrier ⇒ f(y) = G.one)",
							By(inEndomorphisms, member)),
						"a homomorphism of G into itself",
						"that is G.one off the carrier")
					hom := parts[0]
					preserves := b.Have(
						"the pointwise inverse keeps products: the inverse of a product is the product of the inverses",
						"∀x y:A. x ∈ G.carrier ∧ y ∈ G.carrier ⇒ G.inv(f(x * y)) = G.inv(f(x)) * G.inv(f(y))",
						Derive(func(c *Argument) {
							c.FixAs[A]("x")
							c.FixAs[A]("y")
							points := c.Assume()
							c.Show(
								"G.inv(f(x)·f(y)) is G.inv(f(x))·G.inv(f(y)) in an abelian group",
								Simp(Fwd(group_homomorphism.MapMul.Read(hom))),
								By(points, hom, abelian_group.NegAddOn.Read(abelian), group_homomorphism.MapIn))
						}))
					inverseHom := b.Have(
						"the pointwise inverse is a homomorphism",
						"group_homomorphism(G, G, λx:A. G.inv(f(x)))",
						Simp(Fwd(group_homomorphism.GroupHomomorphism)),
						By(grp, preserves, hom, group.InvIn.Read(grp), group_homomorphism.MapIn))
					offCarrier := b.Have(
						"off the carrier it is G.inv(G.one), which is G.one",
						"∀x:A. x ∉ G.carrier ⇒ G.inv(f(x)) = G.one",
						Derive(func(c *Argument) {
							c.FixAs[A]("x")
							off := c.Assume()
							c.Show(
								"f sends x to G.one",
								Simp(Fwd(parts[1]), Fwd(off)),
								By(group.InvOneOn.Read(grp)))
						}))
					b.Show(
						"a homomorphism that is G.one off the carrier is a member",
						By(inEndomorphisms, inverseHom, offCarrier))
				}))
			// The product: one and composites are members.
			oneIsMember := a.Have(
				"the identity on the carrier is a member",
				"(λx:A. COND(x ∈ G.carrier, x, G.one)) ∈ «endomorphisms»",
				Derive(func(b *Argument) {
					preserves := b.Have(
						"on the carrier it is the identity, which keeps products",
						Statement{
							Binders: "∀x y:A.",
							Hypotheses: []string{
								"x ∈ G.carrier",
								"y ∈ G.carrier",
							},
							Conclusion: "COND(x * y ∈ G.carrier, x * y, G.one) = " +
								"COND(x ∈ G.carrier, x, G.one) * COND(y ∈ G.carrier, y, G.one)",
						},
						Derive(func(c *Argument) {
							c.FixAs[A]("x")
							c.FixAs[A]("y")
							points := c.Assume()
							c.Show(
								"x, y and x·y lie in the carrier",
								By(points, group.MulIn.Read(grp)))
						}))
					b.Show(
						"a homomorphism that is G.one off the carrier",
						Simp(Fwd(inEndomorphisms), Fwd(group_homomorphism.GroupHomomorphism)),
						By(grp, preserves))
				}))
			compositeIn := a.Have(
				"the composite of two members is a member",
				"∀f g:(A → A). f ∈ «endomorphisms» ∧ g ∈ «endomorphisms» ⇒ (λx:A. f(g(x))) ∈ «endomorphisms»",
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, A]]("f")
					b.FixAs[Fun[A, A]]("g")
					members := b.Assume()
					parts := b.Conjuncts(
						b.Have(
							"f and g are homomorphisms that are G.one off the carrier",
							"group_homomorphism(G, G, f) ∧ "+
								"(∀y:A. y ∉ G.carrier ⇒ f(y) = G.one) ∧ "+
								"group_homomorphism(G, G, g) ∧ "+
								"(∀y:A. y ∉ G.carrier ⇒ g(y) = G.one)",
							By(inEndomorphisms, members)),
						"f is a homomorphism",
						"that is G.one off the carrier",
						"g is a homomorphism",
						"that is G.one off the carrier")
					composite := b.Have(
						"a composite of homomorphisms is one",
						"group_homomorphism(G, G, f ∘ g)",
						By(parts[0], parts[2], group_homomorphism.ComposeHom))
					b.Show(
						"a homomorphism that sends the points off the carrier to f(G.one) = G.one",
						Simp(Rev(functions.ComposeApply), Fwd(inEndomorphisms)),
						By(composite, parts[0], parts[3], group_homomorphism.MapOne, functions.ComposeApply))
				}))
			a.Do(
				Unfold(RingOn),
				Unfold(EndomorphismRingDef),
				Simp(Fwd(module_record.AdditiveGroupDef), Fwd(functions.ComposeApply)),
				SplitConjAll(
					Case(
						"the pointwise product makes the members an abelian group",
						Simp(Fwd(abelian_group.AbelianGroupOn), Fwd(group.GroupOn)),
						SplitConjAll(
							Case(
								"the constant map to G.one is a member",
								By(zeroIn)),
							Case(
								"the pointwise product of two members is one",
								By(sumIn)),
							Case(
								"the pointwise inverse of a member is one",
								By(negIn)),
							Case(
								"the pointwise product associates, at every point a product of values",
								Derive(func(b *Argument) {
									b.FixAs[Fun[A, A]]("f")
									b.FixAs[Fun[A, A]]("g")
									b.FixAs[Fun[A, A]]("h")
									members := b.Assume()
									b.Do(Funext())
									b.FixAs[A]("x")
									b.Show(
										"G's product associates at the three values",
										By(members, values, group.AssocOn.Read(grp)))
								})),
							Case(
								"the constant map to G.one is the identity, at every point",
								Derive(func(b *Argument) {
									b.FixAs[Fun[A, A]]("f")
									member := b.Assume()
									b.Do(Funext())
									b.FixAs[A]("x")
									b.Show(
										"G.one is the identity at the value",
										By(member, values, group.LeftIdentityOn.Read(grp)))
								})),
							Case(
								"the pointwise inverse cancels, at every point",
								Derive(func(b *Argument) {
									b.FixAs[Fun[A, A]]("f")
									member := b.Assume()
									b.Do(Funext())
									b.FixAs[A]("x")
									b.Show(
										"the inverse of the value cancels it",
										By(member, values, group.LeftInverseOn.Read(grp)))
								})),
							Case(
								"the pointwise product commutes, at every point",
								Derive(func(b *Argument) {
									b.FixAs[Fun[A, A]]("f")
									b.FixAs[Fun[A, A]]("g")
									members := b.Assume()
									b.Do(Funext())
									b.FixAs[A]("x")
									b.Show(
										"G's product commutes at the two values",
										By(members, values, abelian_group.CommOn.Read(abelian)))
								})),
						)),
					Case(
						"one is a member",
						By(oneIsMember)),
					Case(
						"a composite of members is one",
						By(compositeIn)),
					Case(
						"composition associates: both sides send x to f(g(h(x)))",
						Basic()),
					Case(
						"one composed after a member is the member: its values lie in the carrier",
						Derive(func(b *Argument) {
							b.FixAs[Fun[A, A]]("f")
							member := b.Assume()
							b.Do(Funext())
							b.FixAs[A]("x")
							b.Show(
								"the value lies in the carrier, where one is the identity",
								By(member, values))
						})),
					Case(
						"one composed before a member is the member: both send the points off the carrier to G.one",
						Derive(func(b *Argument) {
							b.FixAs[Fun[A, A]]("f")
							member := b.Assume()
							parts := b.Conjuncts(
								b.Have(
									"f is a homomorphism that is G.one off the carrier",
									"group_homomorphism(G, G, f) ∧ (∀y:A. y ∉ G.carrier ⇒ f(y) = G.one)",
									By(inEndomorphisms, member)),
								"a homomorphism of G into itself",
								"that is G.one off the carrier")
							b.Do(Funext())
							b.FixAs[A]("x")
							b.Cases(b.TermAs[Bool]("x ∈ G.carrier"))
							b.When(
								"on the carrier one is the identity",
								func(c *Argument, onCarrier Fact) {
									c.Show(
										"f(x) is f(x)",
										By(onCarrier))
								})
							b.Otherwise(
								"off the carrier one sends x to G.one, which f keeps",
								func(c *Argument, offCarrier Fact) {
									c.Show(
										"f(G.one) is G.one, and so is f(x)",
										By(offCarrier, parts[1], group_homomorphism.MapOne.Read(parts[0])))
								})
						})),
					Case(
						"composition distributes over the pointwise product: a member keeps products of values",
						Derive(func(b *Argument) {
							b.FixAs[Fun[A, A]]("f")
							b.FixAs[Fun[A, A]]("g")
							b.FixAs[Fun[A, A]]("h")
							members := b.Assume()
							b.Do(Funext())
							b.FixAs[A]("x")
							b.Show(
								"f keeps the product of the values of g and h",
								By(members, inEndomorphisms, values, group_homomorphism.MapMul))
						})),
					Case(
						"composition distributes from the right: both sides send x to f(h(x)) · g(h(x))",
						Basic()),
				))
		}),
})}

// EndomorphismPowIterate — a power in the ring of endomorphisms is an
// iterate on the carrier: the zeroth power is one, the identity there, and
// each further power is f composed with the one before.
var EndomorphismPowIterate = endomorphismPowIterateThm{family.Add(registry.ProofEntry{
	Name: "EndomorphismPowIterate",
	Key:  "prop_5b39224be74bce26",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → A). ∀n:num. ∀x:A.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "monoid_pow(endomorphism_ring(G).mul, endomorphism_ring(G).one, f, n)(x) = " +
			"function_iterate(f, n, x)",
	},
		func(a *Argument, G *Expr[GroupOps[A]], f *Arrow[A, A], n *Expr[Nat], x *Expr[A], onCarrier Fact) {
			composite := a.Have(
				"the product of two members is their composite",
				"∀g h:(A → A). ∀y:A. endomorphism_ring(G).mul(g, h)(y) = g(h(y))",
				Unfold(EndomorphismRingDef),
				Simp(Fwd(functions.ComposeApply)),
				Basic())
			unit := a.Have(
				"one is the identity on the carrier",
				"∀y:A. y ∈ G.carrier ⇒ endomorphism_ring(G).one(y) = y",
				Unfold(EndomorphismRingDef),
				Derive(func(b *Argument) {
					b.FixAs[A]("y")
					onCarrier := b.Assume()
					b.Show(
						"on the carrier one sends y to y",
						By(onCarrier))
				}))
			a.Induct(n)
			a.Base(
				"the zeroth power is one, the identity at x",
				Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(nat_arith.FunctionIterateZero)),
				By(unit, onCarrier))
			a.Step(
				"one more power composes f once more",
				func(b *Argument, ih Fact) {
					b.Show(
						"fⁿ⁺¹ is f composed with fⁿ, which is f applied once more",
						By(composite, ih, comm_monoid.MonoidPowDef, nat_arith.FunctionIterateSuc))
				})
		}),
})}
