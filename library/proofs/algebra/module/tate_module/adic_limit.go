package tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicLimitCarrier — a point of the inverse limit of a tower of groups, each
// read as a module over the integers, is a sequence whose j-th term lies in the
// j-th group and is the image under the bond of the next term: the limit and
// its carrier unfolded over the full index set.
var AdicLimitCarrier = adicLimitCarrierThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitCarrier",
	Key:  "prop_608c858978c5231c",
	Build: family.Theorem(
		"∀G:(num → group_ops(A)). ∀f:(num → A → A). ∀s:(num → A). "+
			"    s ∈ adic_limit_module(λj:num. group_integer_module(G(j)), f).carrier ⇔ "+
			"    (∀j:num. s(j) ∈ G(j).carrier) ∧ (∀j:num. s(j) = f(j, s(j + 1)))",
		func(a *Argument, G *Arrow[Nat, GroupOps[A]], f *Arrow2[Nat, A, A], s *Arrow[Nat, A]) {
			a.Show(
				"read the inverse limit over the full index set",
				Simp(
					Fwd(adic_integers.AdicLimitModuleDef),
					Fwd(module_record.ModCarrierDef),
					Fwd(derived_limit.InverseLimitDef),
					Fwd(indexed_functions.IndexedFunctionsDef),
					Fwd(GroupIntegerModuleDef)),
				BySets())
		}),
})}

// AdicLimitMapInto — a map that carries each group of one tower into the
// matching group of another and turns the bonds of the first into those of the
// second carries the inverse limit into the inverse limit, applied coordinate
// by coordinate.
var AdicLimitMapInto = adicLimitMapIntoThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitMapInto",
	Key:  "prop_2f9366c785029aee",
	Build: family.Theorem(Statement{
		Binders: "∀G:(num → group_ops(A)). " +
			"∀f:(num → A → A). " +
			"∀H:(num → group_ops(B)). " +
			"∀g:(num → B → B). " +
			"∀ψ:(A → B). " +
			"∀s:(num → A).",
		Hypotheses: []string{
			"∀j:num. ∀x:A. x ∈ G(j).carrier ⇒ ψ(x) ∈ H(j).carrier",
			"∀j:num. ∀x:A. x ∈ G(j + 1).carrier ⇒ ψ(f(j, x)) = g(j, ψ(x))",
			"s ∈ adic_limit_module(λj:num. group_integer_module(G(j)), f).carrier",
		},
		Conclusion: "tate_module_map(ψ, s) ∈ " +
			"adic_limit_module(λj:num. group_integer_module(H(j)), g).carrier",
	}, func(
		a *Argument,
		G *Arrow[Nat, GroupOps[A]],
		f *Arrow2[Nat, A, A],
		H *Arrow[Nat, GroupOps[B]],
		g *Arrow2[Nat, B, B],
		ψ *Arrow[A, B],
		s *Arrow[Nat, A],
		into, commutes, sIn Fact,
	) {
		coordinates := a.Have(
			"s is a compatible sequence of points of the levels",
			"(∀j:num. s(j) ∈ G(j).carrier) ∧ (∀j:num. s(j) = f(j, s(j + 1)))",
			By(sIn, AdicLimitCarrier.At(G, f, s)))
		a.Show(
			"ψ keeps each coordinate in its level and carries the bonds of G to those of H",
			Simp(Fwd(AdicLimitCarrier), Fwd(TateModuleMapDef)),
			BySets(into, commutes, coordinates))
	}),
})}

// AdicLimitModuleOn — the inverse limit of a tower of abelian groups whose j-th
// group is killed by ℓ^j is a module over the ℓ-adic integers: read as modules
// over the integers the groups form a tower, on whose j-th term the integer ℓ^j
// acts as zero.
var AdicLimitModuleOn = adicLimitModuleOnThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitModuleOn",
	Key:  "prop_60db92a685dc03e",
	Build: family.Theorem(Statement{
		Binders: "∀G:(num → group_ops(A)). ∀f:(num → A → A). ∀l:num.",
		Hypotheses: []string{
			"0 < l",
			"∀j:num. abelian_group_on(G(j))",
			"∀j:num. group_homomorphism(G(j + 1), G(j), f(j))",
			"∀j:num. G(j).carrier ⊆ group_torsion(G(j), l ^ j)",
		},
		Conclusion: "module_on(adic_integer_ring(l), " +
			"    adic_limit_module(λj:num. group_integer_module(G(j)), f))",
	}, func(
		a *Argument,
		G *Arrow[Nat, GroupOps[A]],
		f *Arrow2[Nat, A, A],
		l *Expr[Nat],
		positive, abelian, bonds, torsion Fact,
	) {
		modules := a.TermAs[Fun[Nat, module_record.ModuleOps[Int, A]]]("λj:num. group_integer_module(G(j))")
		tower := a.Have(
			"the groups, read as modules over the integers, form a tower",
			"tower(int_ring, λj:num. group_integer_module(G(j)), f)",
			Unfold(derived_limit.TowerDef),
			By(abelian, bonds, GroupIntegerModuleOn, GroupIntegerModuleHom))
		killed := a.Have(
			"the integer ℓ^j acts as zero on the j-th group",
			Statement{
				Binders:    "∀j:num. ∀x:A.",
				Hypotheses: []string{"x ∈ group_integer_module(G(j)).carrier"},
				Conclusion: "group_integer_module(G(j)).smul(int_pow(&l, j), x) = group_integer_module(G(j)).zero",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[A]("x")
				xIn := b.Assume()
				level := G.Apply(j)
				b.Show(
					"ℓ^j acts as the ℓ^j-th power, which kills the ℓ^j-torsion",
					Simp(
						Fwd(GroupIntegerModuleDef),
						Fwd(module_record.ModSmulDef),
						Fwd(module_record.ModZeroDef),
						Rev(int_pow.OfNumPow),
						Fwd(int_embed.OfNumRetract),
						Fwd(int_embed.EmbedNonneg)),
					BySets(
						torsion.At(j),
						xIn,
						abelian_torsion.GroupTorsionDef.At(level, b.TermAs[Nat]("l ^ j")),
						GroupIntegerModuleDef.At(level)))
			}))
		a.Show(
			"so the limit is a module over the ℓ-adic integers",
			By(positive, tower, killed, adic_integers.AdicIntegerLimit.At(l, modules, f)))
	}),
})}

// AdicLimitIsomorphism — a map that is a group isomorphism of each group of a
// tower of abelian groups onto the matching group of a second tower, whose
// j-th group ℓ^j kills, and that turns the bonds of the first tower into those
// of the second, induces, coordinate by coordinate, an isomorphism of the two
// inverse limits as modules over the ℓ-adic integers. The second tower is then
// one of abelian groups too, and ℓ^j kills the j-th group of the first.
var AdicLimitIsomorphism = adicLimitIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitIsomorphism",
	Key:  "prop_599eae175ed46b9c",
	Build: family.Sections(Statement{
		Binders: "∀G:(num → group_ops(A)). " +
			"∀f:(num → A → A). " +
			"∀H:(num → group_ops(B)). " +
			"∀g:(num → B → B). " +
			"∀ψ:(A → B). " +
			"∀l:num.",
		Hypotheses: []string{
			"0 < l",
			"∀j:num. abelian_group_on(G(j))",
			"∀j:num. group_homomorphism(G(j + 1), G(j), f(j))",
			"∀j:num. group_isomorphism(G(j), H(j), ψ)",
			"∀j:num. ∀x:A. x ∈ G(j + 1).carrier ⇒ ψ(f(j, x)) = g(j, ψ(x))",
			"∀j:num. H(j).carrier ⊆ group_torsion(H(j), l ^ j)",
		},
		Conclusion: "module_isomorphism(adic_integer_ring(l), «source», «target», tate_module_map(ψ))",
		Abbrev: Abbrev{
			{Name: "source", Text: "adic_limit_module(λj:num. group_integer_module(G(j)), f)"},
			{Name: "target", Text: "adic_limit_module(λj:num. group_integer_module(H(j)), g)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		transport := ctx.Lemma(Statement{
			Binders: "∀G:(num → group_ops(A)). " +
				"∀f:(num → A → A). " +
				"∀H:(num → group_ops(B)). " +
				"∀g:(num → B → B). " +
				"∀ψ:(A → B).",
			Hypotheses: []string{
				"∀j:num. abelian_group_on(G(j))",
				"∀j:num. group_homomorphism(G(j + 1), G(j), f(j))",
				"∀j:num. group_isomorphism(G(j), H(j), ψ)",
				"∀j:num. ∀x:A. x ∈ G(j + 1).carrier ⇒ ψ(f(j, x)) = g(j, ψ(x))",
			},
			Conclusion: "(∀j:num. abelian_group_on(H(j))) ∧ (∀j:num. group_homomorphism(H(j + 1), H(j), g(j)))",
		}, func(
			a *Argument,
			G *Arrow[Nat, GroupOps[A]],
			f *Arrow2[Nat, A, A],
			H *Arrow[Nat, GroupOps[B]],
			g *Arrow2[Nat, B, B],
			ψ *Arrow[A, B],
			abelian, bonds, iso, commutes Fact,
		) {
			hom := a.Have(
				"ψ is a homomorphism at every level",
				"∀j:num. group_homomorphism(G(j), H(j), ψ)",
				By(iso, group_homomorphism.IsomorphismHomomorphism))
			abelianH := a.Have(
				"each group of the second tower is abelian",
				"∀j:num. abelian_group_on(H(j))",
				a.ForEach(func(j *Expr[Nat]) Action {
					return By(
						abelian.At(j),
						hom.At(j),
						iso.At(j),
						group_homomorphism.IsomorphismSurjective.At(G.Apply(j), H.Apply(j), ψ),
						group_homomorphism.ImageAbelianGroupOn.At(G.Apply(j), H.Apply(j), ψ),
						At(group_homomorphism.MapMul, G.Apply(j), H.Apply(j), ψ),
						group_homomorphism.MapOne.At(G.Apply(j), H.Apply(j), ψ),
						At(group_homomorphism.MapInv, G.Apply(j), H.Apply(j), ψ))
				}))
			bondsH := a.Have(
				"each bond of the second tower is a homomorphism, since each point is the image of one under ψ",
				"∀j:num. group_homomorphism(H(j + 1), H(j), g(j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					next := b.TermAs[Nat]("j + 1")
					bond := b.TermAs[Fun[A, A]]("f(j)")
					onto := b.Have(
						"ψ maps the group above onto the group above",
						"image(ψ, G(j + 1).carrier) = H(j + 1).carrier",
						By(iso.At(next), group_homomorphism.IsomorphismSurjective.At(G.Apply(next), H.Apply(next), ψ)))
					b.Do(Simp(Fwd(group_homomorphism.GroupHomomorphism)), SplitConjAll(
						Case(
							"the group above is a group",
							By(abelianH.At(next), abelian_group.GroupOn)),
						Case(
							"the group below is a group",
							By(abelianH.At(j), abelian_group.GroupOn)),
						Case(
							"the bond carries ψ(x) to ψ(f(j, x)), a point of the group below",
							onto.RwRev(),
							Simp(Fwd(set_image.ForallInImage)),
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								xIn := c.Assume()
								c.Show(
									"f(j) and ψ keep the point in its group",
									By(
										xIn,
										commutes.At(j, x),
										bonds.At(j),
										hom.At(j),
										group_homomorphism.MapIn.At(G.Apply(next), G.Apply(j), bond, x),
										group_homomorphism.MapIn.At(G.Apply(j), H.Apply(j), ψ, f.Apply(j, x))))
							})),
						Case(
							"the bond is multiplicative on images, since f(j) and ψ are",
							onto.RwRev(),
							Simp(Fwd(set_image.ForallInImagePair)),
							Derive(func(c *Argument) {
								x, y := c.FixAs[A]("x"), c.FixAs[A]("y")
								both := c.Assume()
								xy := c.TermAs[A]("G(j + 1).mul(x, y)")
								c.Show(
									"move the product through ψ, the bond and ψ again",
									CalcEq(
										Leg(
											c.TermAs[B]("g(j, ψ(G(j + 1).mul(x, y)))"),
											"ψ is multiplicative on the group above",
											By(both, hom.At(next), group_homomorphism.MapMul.At(G.Apply(next), H.Apply(next), ψ, x, y))),
										Leg(
											c.TermAs[B]("ψ(f(j, G(j + 1).mul(x, y)))"),
											"the bond commutes with ψ at the product",
											By(
												both,
												abelian.At(next),
												commutes.At(j, xy),
												abelian_group.GroupOn.At(G.Apply(next)),
												group.MulIn.At(G.Apply(next), x, y))),
										Leg(
											c.TermAs[B]("ψ(G(j).mul(f(j, x), f(j, y)))"),
											"the bond is multiplicative",
											By(both, bonds.At(j), group_homomorphism.MapMul.At(G.Apply(next), G.Apply(j), bond, x, y))),
										Leg(
											c.TermAs[B]("H(j).mul(ψ(f(j, x)), ψ(f(j, y)))"),
											"ψ is multiplicative on the group below",
											By(
												both,
												bonds.At(j),
												hom.At(j),
												group_homomorphism.MapIn.At(G.Apply(next), G.Apply(j), bond, x),
												group_homomorphism.MapIn.At(G.Apply(next), G.Apply(j), bond, y),
												group_homomorphism.MapMul.At(G.Apply(j), H.Apply(j), ψ, f.Apply(j, x), f.Apply(j, y)))),
										FinalLeg(
											"the bond commutes with ψ at x and at y",
											By(both, commutes.At(j, x), commutes.At(j, y)))))
							}))))
				}))
			a.Show(
				"the second tower is one of abelian groups and homomorphisms",
				By(abelianH, bondsH))
		})
		bijective := ctx.Lemma(Statement{
			Binders: "∀G:(num → group_ops(A)). " +
				"∀f:(num → A → A). " +
				"∀H:(num → group_ops(B)). " +
				"∀g:(num → B → B). " +
				"∀ψ:(A → B).",
			Hypotheses: []string{
				"∀j:num. group_homomorphism(G(j + 1), G(j), f(j))",
				"∀j:num. group_isomorphism(G(j), H(j), ψ)",
				"∀j:num. ∀x:A. x ∈ G(j + 1).carrier ⇒ ψ(f(j, x)) = g(j, ψ(x))",
			},
			Conclusion: "injective_on(«source».carrier, tate_module_map(ψ)) ∧ " +
				"image(tate_module_map(ψ), «source».carrier) = «target».carrier",
		}, func(
			a *Argument,
			G *Arrow[Nat, GroupOps[A]],
			f *Arrow2[Nat, A, A],
			H *Arrow[Nat, GroupOps[B]],
			g *Arrow2[Nat, B, B],
			ψ *Arrow[A, B],
			bonds, iso, commutes Fact,
		) {
			into := a.Have(
				"ψ maps each group into the matching group",
				"∀j:num. ∀x:A. x ∈ G(j).carrier ⇒ ψ(x) ∈ H(j).carrier",
				By(iso, group_homomorphism.IsomorphismHomomorphism, group_homomorphism.MapIn))
			lift := a.Have(
				"each compatible sequence of H lifts through ψ",
				Statement{
					Binders:    "∀u:(num → B).",
					Hypotheses: []string{"u ∈ «target».carrier"},
					Conclusion: "∃s:(num → A). s ∈ «source».carrier ∧ tate_module_map(ψ, s) = u",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, B]]("u")
					uIn := b.Assume()
					coordinates := b.Have(
						"u is a compatible sequence of points of the groups of H",
						"(∀j:num. u(j) ∈ H(j).carrier) ∧ (∀j:num. u(j) = g(j, u(j + 1)))",
						By(uIn, AdicLimitCarrier.At(H, g, u)))
					v, vDef := b.LetAs[Fun[Nat, A]]("v", "λj:num. inverse_on(G(j).carrier, ψ, u(j))")
					lifts := b.Have(
						"each coordinate lifts to its own group",
						"∀j:num. v(j) ∈ G(j).carrier ∧ ψ(v(j)) = u(j)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							carrier := c.TermAs[Set[A]]("G(j).carrier")
							uj := c.TermAs[B]("u(j)")
							c.Show(
								"u(j) lies in the image of G(j), and inverse_on picks a preimage there",
								By(
									vDef,
									coordinates,
									iso.At(j),
									group_homomorphism.IsomorphismSurjective.At(G.Apply(j), H.Apply(j), ψ),
									functions.InverseOnRight.At(carrier, ψ, uj),
									functions.InverseOnIn.At(carrier, ψ, uj)))
						}))
					compatible := b.Have(
						"the lifts are compatible, as ψ is injective on each group",
						"∀j:num. v(j) = f(j, v(j + 1))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							next := c.TermAs[Nat]("j + 1")
							above := c.TermAs[A]("v(j + 1)")
							c.Show(
								"f(j, v(j + 1)) lies in G(j) and has the same image u(j) as v(j)",
								By(
									lifts.At(j),
									lifts.At(next),
									coordinates,
									commutes.At(j, above),
									bonds.At(j),
									iso.At(j),
									group_homomorphism.MapIn.At(G.Apply(next), G.Apply(j), c.TermAs[Fun[A, A]]("f(j)"), above),
									group_homomorphism.IsomorphismInjective.At(G.Apply(j), H.Apply(j), ψ),
									functions.InjectiveOnDef.At(c.TermAs[Set[A]]("G(j).carrier"), ψ)))
						}))
					b.Take(v)
					b.Do(SplitConj(Case(
						"the lift is a compatible sequence",
						By(lifts, compatible, AdicLimitCarrier.At(G, f, v))), Case(
						"the lift maps to u",
						Funext(),
						Simp(Fwd(TateModuleMapDef)),
						By(lifts))))
				}))
			a.Do(SplitConj(Case(
				"two compatible sequences with the same image agree coordinate by coordinate",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, A]]("x")
					y := b.FixAs[Fun[Nat, A]]("y")
					given := b.Assume()
					each := b.Have(
						"ψ separates the coordinates",
						"∀j:num. x(j) = y(j)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Show(
								"x(j) and y(j) lie in G(j) and have the same image under ψ",
								By(
									given,
									AdicLimitCarrier.At(G, f, x),
									AdicLimitCarrier.At(G, f, y),
									iso.At(j),
									group_homomorphism.IsomorphismInjective.At(G.Apply(j), H.Apply(j), ψ),
									functions.InjectiveOnDef.At(c.TermAs[Set[A]]("G(j).carrier"), ψ),
									TateModuleMapDef.At(ψ, x, j),
									TateModuleMapDef.At(ψ, y, j)))
						}))
					b.Show(
						"sequences that agree at every coordinate are equal",
						By(Normalized, each))
				})), Case(
				"the image is all of the second limit: into it by AdicLimitMapInto, onto it by the lifts",
				BySets(lift, into, commutes, At(AdicLimitMapInto, G, f, H, g, ψ)))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			G *Arrow[Nat, GroupOps[A]],
			f *Arrow2[Nat, A, A],
			H *Arrow[Nat, GroupOps[B]],
			g *Arrow2[Nat, B, B],
			ψ *Arrow[A, B],
			l *Expr[Nat],
			positive, abelian, bonds, iso, commutes, killed Fact,
		) {
			tower := a.Conjuncts(
				GroupPremises(abelian, bonds, iso, commutes, At(transport, G, f, H, g, ψ)),
				"the groups of the second tower are abelian",
				"its bonds are homomorphisms")
			abelianH, bondsH := tower[0], tower[1]
			killedG := a.Have(
				"ℓ^j kills the j-th group of the first tower, as ψ is injective there",
				"∀j:num. G(j).carrier ⊆ group_torsion(G(j), l ^ j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					Gj, Hj := G.Apply(j), H.Apply(j)
					n := b.TermAs[Nat]("l ^ j")
					power := b.Have(
						"the ℓ^j-th power of a point of G(j) is the unit",
						"∀x:A. x ∈ G(j).carrier ⇒ monoid_pow(G(j).mul, G(j).one, x, l ^ j) = G(j).one",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							xIn := c.Assume()
							c.Show(
								"ψ sends the power and the unit both to the unit of H(j)",
								BySets(
									xIn,
									abelian.At(j),
									iso.At(j),
									killed.At(j),
									group_homomorphism.IsomorphismHomomorphism.At(Gj, Hj, ψ),
									group_homomorphism.IsomorphismInjective.At(Gj, Hj, ψ),
									group_homomorphism.MapIn.At(Gj, Hj, ψ, x),
									group_homomorphism.MapPow.At(Gj, Hj, ψ, x, n),
									group_homomorphism.MapOne.At(Gj, Hj, ψ),
									abelian_torsion.GroupTorsionDef.At(Hj, n),
									abelian_group.GroupOn.At(Gj),
									group.PowIn.At(Gj, x, n),
									group.OneIn.At(Gj),
									functions.InjectiveOnDef.At(c.TermAs[Set[A]]("G(j).carrier"), ψ)))
						}))
					b.Show(
						"so G(j) lies in its ℓ^j-torsion",
						BySets(power, abelian_torsion.GroupTorsionDef.At(Gj, n)))
				}))
			modules := a.Have(
				"both limits are modules over the ℓ-adic integers",
				"module_on(adic_integer_ring(l), «source») ∧ module_on(adic_integer_ring(l), «target»)",
				By(
					positive,
					abelian,
					abelianH,
					bonds,
					bondsH,
					killedG,
					killed,
					AdicLimitModuleOn.At(G, f, l),
					AdicLimitModuleOn.At(H, g, l)))
			levels := a.Have(
				"ψ is linear over the integers at every level",
				"∀j:num. module_homomorphism(int_ring, group_integer_module(G(j)), group_integer_module(H(j)), ψ)",
				By(abelian, abelianH, iso, group_homomorphism.IsomorphismHomomorphism, GroupIntegerModuleHom))
			additive := a.Have(
				"ψ preserves the sum of two compatible sequences, coordinate by coordinate",
				Statement{
					Binders:    "∀s u:(num → A).",
					Hypotheses: []string{"s ∈ «source».carrier", "u ∈ «source».carrier"},
					Conclusion: "tate_module_map(ψ, «source».add(s, u)) = " +
						"«target».add(tate_module_map(ψ, s), tate_module_map(ψ, u))",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[Fun[Nat, A]]("s")
					u := b.FixAs[Fun[Nat, A]]("u")
					members := b.Assume()
					b.Show(
						"the sum is the coordinatewise product, which ψ preserves",
						Funext(),
						Simp(
							Fwd(TateModuleMapDef),
							Fwd(adic_integers.AdicLimitModuleDef),
							Fwd(derived_limit.SequenceModuleDef),
							Fwd(module_record.ModAddDef),
							Fwd(GroupIntegerModuleDef)),
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Show(
								"ψ preserves the product of the two coordinates in G(j)",
								By(
									members,
									AdicLimitCarrier.At(G, f, s),
									AdicLimitCarrier.At(G, f, u),
									iso.At(j),
									group_homomorphism.IsomorphismHomomorphism.At(G.Apply(j), H.Apply(j), ψ),
									group_homomorphism.MapMul.At(
										G.Apply(j),
										H.Apply(j),
										ψ,
										c.TermAs[A]("s(j)"),
										c.TermAs[A]("u(j)"))))
						}))
				}))
			scalar := a.Have(
				"ψ preserves the action of an ℓ-adic integer, coordinate by coordinate",
				Statement{
					Binders:    "∀c:(num → int). ∀s:(num → A).",
					Hypotheses: []string{"c ∈ adic_integer_ring(l).carrier", "s ∈ «source».carrier"},
					Conclusion: "tate_module_map(ψ, «source».smul(c, s)) = «target».smul(c, tate_module_map(ψ, s))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Int]]("c")
					s := b.FixAs[Fun[Nat, A]]("s")
					members := b.Assume()
					b.Show(
						"the residue c(j) acts on the j-th coordinate, and ψ is linear over the integers there",
						Funext(),
						Simp(Fwd(TateModuleMapDef), Fwd(adic_integers.AdicLimitModuleDef), Fwd(module_record.ModSmulDef)),
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							guards := d.Have(
								"the residue is an integer and the coordinate lies in G(j)",
								"c(j) ∈ 𝕌 ∧ s(j) ∈ G(j).carrier",
								BySets(members, AdicLimitCarrier.At(G, f, s)))
							d.Show(
								"ψ commutes with the action of the integer c(j)",
								By(
									guards,
									levels.At(j),
									module_homomorphism.HomSmul.At(
										d.TermAs[module_record.RingOps[Int]]("int_ring"),
										d.TermAs[module_record.ModuleOps[Int, A]]("group_integer_module(G(j))"),
										d.TermAs[module_record.ModuleOps[Int, B]]("group_integer_module(H(j))"),
										ψ,
										d.TermAs[Int]("c(j)"),
										d.TermAs[A]("s(j)"))))
						}))
				}))
			onto := a.Conjuncts(
				GroupPremises(bonds, iso, commutes, At(bijective, G, f, H, g, ψ)),
				"the induced map is one-to-one",
				"and onto the second limit")
			into := a.Have(
				"ψ maps each group into the matching group",
				"∀j:num. ∀x:A. x ∈ G(j).carrier ⇒ ψ(x) ∈ H(j).carrier",
				By(iso, group_homomorphism.IsomorphismHomomorphism, group_homomorphism.MapIn))
			a.Show(
				"a bijective linear map is an isomorphism",
				By(
					modules,
					additive,
					scalar,
					into,
					commutes,
					onto[0],
					onto[1],
					At(AdicLimitMapInto, G, f, H, g, ψ),
					module_homomorphism.ModuleIsomorphismDef,
					module_homomorphism.ModuleHomomorphismDef))
		})
	}),
})}
