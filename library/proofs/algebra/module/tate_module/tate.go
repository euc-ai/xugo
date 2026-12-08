// tate.go — the Tate module as a module over the ℓ-adic integers: its members
// (TateModuleMembership), its module structure and the linear map a homomorphism induces (TateModuleOn).

package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// TateModuleMembership — a sequence lies in the Tate module exactly when each
// of its terms lies in the torsion of its level and is the ℓ-th power of the
// next term: the carrier of the inverse limit, read off the definitions, for
// any group and any ℓ.
var TateModuleMembership = tateModuleMembershipThm{family.Add(registry.ProofEntry{
	Name: "TateModuleMembership",
	Key:  "prop_1ef024ec14b9c697",
	Build: family.Theorem("∀G:group_ops(A). ∀l:num. ∀s:(num → A). "+
		"    s ∈ tate_module(G, l).carrier ⇔ "+
		"    (∀k:num. s(k) ∈ group_torsion(G, l ^ k)) ∧ "+
		"    (∀k:num. s(k) = monoid_pow(G.mul, G.one, s(k + 1), l))",
		func(a *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], s *Arrow[Nat, A]) {
			_, vDef := a.LetAs[Fun[Nat, module_record.ModuleOps[Int, A]]](
				"V", "λk:num. restrict_module(group_integer_module(G), group_torsion(G, l ^ k))")
			_, pDef := a.LetAs[Fun2[Nat, A, A]]("p", "λk:num. λx:A. monoid_pow(G.mul, G.one, x, l)")
			levels := a.Have(
				"the k-th level of the tower is carried by the l^k-torsion",
				"∀k:num. V(k).carrier = group_torsion(G, l ^ k)",
				StripQuant(),
				Simp(
					Fwd(vDef),
					Fwd(GroupIntegerModuleDef),
					Fwd(module_record.RestrictModuleDef),
					Fwd(module_record.ModCarrierDef)),
				Basic())
			limit := a.Have(
				"the Tate module is the adic limit of the torsion tower",
				"tate_module(G, l) = adic_limit_module(V, p)",
				By(vDef, pDef, TateModuleDef.At(G, l)))
			a.Show(
				"the inverse limit consists of the compatible sequences of torsion points",
				Simp(
					Fwd(limit),
					Fwd(adic_integers.AdicLimitModuleDef),
					Fwd(module_record.ModCarrierDef),
					Fwd(derived_limit.InverseLimitDef),
					Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(levels, pDef))
		}),
})}

// TateModuleOn — The Tate module of an abelian group is a module over the ℓ-adic integers on the compatible sequences of ℓ^k-torsion points, and a homomorphism of abelian groups induces a linear map of Tate modules.
var TateModuleOn = tateModuleOnThm{family.Add(registry.ProofEntry{
	Name: "TateModuleOn",
	Key:  "prop_3f28ec1085c1c3e4",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"0 < l",
		},
		Conclusion: "module_on(adic_integer_ring(l), tate_module(G, l)) ∧ " +
			"tate_module(G, l).carrier = " +
			"{s:(num → A) | " +
			"    (∀k:num. s(k) ∈ group_torsion(G, l ^ k)) ∧ " +
			"    (∀k:num. s(k) = monoid_pow(G.mul, G.one, s(k + 1), l))} ∧ " +
			"(∀H:group_ops(B). ∀ψ:(A → B). " +
			"    abelian_group_on(H) ∧ group_homomorphism(G, H, ψ) ⇒ " +
			"    module_homomorphism(adic_integer_ring(l), " +
			"        tate_module(G, l), " +
			"        tate_module(H, l), " +
			"        tate_module_map(ψ)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			powers := ctx.Lemma(Statement{
				Binders:    "∀G:group_ops(A). ∀n:num.",
				Hypotheses: []string{"abelian_group_on(G)"},
				Conclusion: "module_homomorphism( " +
					"    int_ring,group_integer_module(G),group_integer_module(G),λx:A. monoid_pow(G.mul,G.one,x,n)) ∧ " +
					"submodule(int_ring,group_integer_module(G),group_torsion(G,n))",
			}, func(
				a *Argument,
				G *Expr[GroupOps[A]],
				n *Expr[Nat],
				abelian abelian_group.AbelianGroupFact[on.G],
			) {
				U := a.TermAs[module_record.ModuleOps[Int, A]]("group_integer_module(G)")
				Z := a.TermAs[module_record.RingOps[Int]]("int_ring")
				carrier := a.TermAs[Set[Int]]("int_ring.carrier")
				coefficient := a.TermAs[Int]("int_of_num(n)")
				scaling := a.Have(
					"scaling by n is an integer-linear endomorphism",
					"module_homomorphism( "+
						"    int_ring,group_integer_module(G),group_integer_module(G),group_integer_module(G).smul( "+
						"        int_of_num(n)))",
					By(
						abelian,
						At(GroupIntegerModuleOn, G),
						module_homomorphism.ScalingLinearOverSubring.At(Z, carrier, carrier, U, coefficient),
						module_record.RestrictRingCarrier.At(Z),
						comm_ring.CarrierSubring.Read(int_real_lift.CommRingOn),
						set_order.SubsetRefl.At(carrier),
						int_real_lift.IntegerRingCarrierUniversal.At(coefficient)))
				powerHom := a.Have(
					"the natural scalar acts by the ordinary power, so the power map is linear",
					"module_homomorphism( "+
						"    int_ring,group_integer_module(G),group_integer_module(G),λx:A. monoid_pow(G.mul,G.one,x,n))",
					By(GroupIntegerModuleNaturalPower, scaling))
				kernel := a.Have(
					"the n-torsion is the kernel of this endomorphism",
					"group_torsion(G,n) = "+
						"group_kernel( "+
						"    group_integer_module(G).zero,group_integer_module(G).carrier,λx:A. monoid_pow(G.mul,G.one,x,n))",
					Simp(Fwd(GroupIntegerModuleDef), Fwd(module_record.ModCarrierDef), Fwd(module_record.ModZeroDef)),
					By(abelian_torsion.GroupTorsionKernel.At(G, n)))
				a.Show(
					"its kernel is a submodule",
					By(powerHom, module_homomorphism.KernelSubmodule.Read(powerHom), kernel))
			})
			structure := ctx.Lemma(Statement{
				Binders:    "∀G:group_ops(A). ∀l:num.",
				Hypotheses: []string{"abelian_group_on(G)", "0 < l"},
				Conclusion: "module_on(adic_integer_ring(l),tate_module(G,l))",
			}, func(a *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
				hypotheses := a.Conjuncts(
					given,
					"G is abelian",
					"l is positive")
				abelian, positive := hypotheses[0], hypotheses[1]
				Z := a.TermAs[module_record.RingOps[Int]]("int_ring")
				U := a.TermAs[module_record.ModuleOps[Int, A]]("group_integer_module(G)")
				V, vDef := a.LetAs[Fun[Nat, module_record.ModuleOps[Int, A]]](
					"V", "λk:num. restrict_module(group_integer_module(G),group_torsion(G,l ^ k))")
				p, pDef := a.LetAs[Fun2[Nat, A, A]]("p", "λk:num. λx:A. monoid_pow(G.mul,G.one,x,l)")
				levelOps := a.Have(
					"the restricted module has the torsion carrier and the original scalar action",
					"∀k:num. "+
						"    V(k).carrier = group_torsion(G,l ^ k) ∧ "+
						"    V(k).smul = group_integer_module(G).smul ∧ "+
						"    V(k).zero = G.one",
					StripQuant(),
					Simp(
						Fwd(vDef),
						Fwd(GroupIntegerModuleDef),
						Fwd(module_record.RestrictModuleDef),
						Fwd(module_record.ModSmulDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(module_record.ModZeroDef)),
					Basic())
				levels := a.Have(
					"each torsion subgroup is an integer module",
					"∀k:num. module_on(int_ring,V(k))",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						b.Show(
							"restrict the group module to the kernel of its power map",
							By(
								Normalized,
								abelian,
								vDef,
								At(GroupIntegerModuleOn, G),
								At(powers, G, b.TermAs[Nat]("l ^ k")),
								submodule.SubmoduleModuleOn.At(Z, U, b.TermAs[Set[A]]("group_torsion(G,l ^ k)"))))
					}))
				transitions := a.Have(
					"taking the l-th power is linear between successive levels",
					"∀k:num. module_homomorphism(int_ring,V(k + 1),V(k),p(k))",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						order := b.TermAs[Nat]("l ^ k")
						nextOrder := b.TermAs[Nat]("l ^ (k + 1)")
						torsion := b.TermAs[Set[A]]("group_torsion(G,l ^ k)")
						restricted := b.Have(
							"restrict the power endomorphism to the next torsion group",
							"module_homomorphism(int_ring,V(k + 1),group_integer_module(G),p(k))",
							By(
								abelian,
								pDef,
								vDef,
								At(powers, G, l),
								At(powers, G, nextOrder),
								module_homomorphism.HomRestrictSource.At(
									Z,
									U,
									U,
									b.TermAs[Fun[A, A]]("λx:A. monoid_pow(G.mul,G.one,x,l)"),
									b.TermAs[Set[A]]("group_torsion(G,l ^ (k + 1))"))))
						landing := b.Have(
							"the l-th power of a point at the next level belongs to this one",
							"∀x:A. x ∈ V(k + 1).carrier ⇒ p(k,x) ∈ group_torsion(G,l ^ k)",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								inside := c.Assume()
								annihilated := c.Have(
									"the next exponent kills x",
									"x ∈ G.carrier ∧ monoid_pow(G.mul,G.one,x,l ^ (k + 1)) = G.one",
									BySets(
										At(levelOps, c.TermAs[Nat]("k + 1")),
										inside,
										abelian_torsion.GroupTorsionDef.At(G, nextOrder)))
								exponent := c.Have(
									"the next exponent is l times this exponent",
									"l ^ (k + 1) = l * l ^ k",
									By(nat_arith.PowAdd.At(l, k, c.TermAs[Nat]("1")), nat_arith.PowOne, nat_arith.MulSym))
								monoid := abelian_group.MonoidOn.Read(abelian)
								c.Show(
									"the iterated power has the next exponent",
									BySets(
										pDef,
										exponent,
										annihilated,
										abelian_torsion.GroupTorsionDef.At(G, order),
										At(comm_monoid.PowPowOn.Read(monoid), x, l, order),
										At(comm_monoid.PowIn.Read(monoid), x, l)))
							}))
						b.Show(
							"corestrict to the torsion subgroup containing the image",
							By(
								Normalized,
								abelian,
								landing,
								vDef,
								restricted,
								At(powers, G, order),
								module_homomorphism.HomCorestrict.At(
									Z, b.TermAs[module_record.ModuleOps[Int, A]]("V(k + 1)"), U, b.TermAs[Fun[A, A]]("p(k)"), torsion)))
					}))
				tower := a.Have(
					"the levels and power maps form a tower",
					"tower(int_ring,V,p)",
					By(levels, transitions, derived_limit.TowerDef.At(Z, V, p)))
				annihilation := a.Have(
					"the k-th power of l annihilates the k-th level",
					"∀k:num. ∀x:A. x ∈ V(k).carrier ⇒ V(k).smul(int_pow(int_of_num(l),k),x) = V(k).zero",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						x := b.FixAs[A]("x")
						inside := b.Assume()
						order := b.TermAs[Nat]("l ^ k")
						b.Show(
							"integer scaling at this natural exponent is precisely the defining power",
							BySets(
								abelian,
								inside,
								At(levelOps, k),
								abelian_torsion.GroupTorsionDef.At(G, order),
								At(GroupIntegerModuleNaturalPower, G, x, order),
								int_pow.OfNumPow.At(l, k)))
					}))
				limit := a.Have(
					"the Tate module is the adic limit of this tower",
					"tate_module(G,l) = adic_limit_module(V,p)",
					By(vDef, pDef, TateModuleDef.At(G, l)))
				a.Show(
					"the annihilated tower has an adic module as its limit",
					By(Normalized, limit, positive, tower, annihilation, adic_integers.AdicIntegerLimit.At(l, V, p)))
			})
			signedMap := ctx.Lemma(Statement{
				Binders:    "∀G:group_ops(A). ∀H:group_ops(B). ∀f:(A → B). ∀z:int. ∀x:A.",
				Hypotheses: []string{"group_homomorphism(G,H,f)", "x ∈ G.carrier"},
				Conclusion: "f(group_integer_module(G).smul(z,x)) = group_integer_module(H).smul(z,f(x))",
			}, func(
				a *Argument,
				G *Expr[GroupOps[A]],
				H *Expr[GroupOps[B]],
				f *Arrow[A, B],
				z *Expr[Int],
				x *Expr[A],
				given Fact,
			) {
				parts := a.Conjuncts(
					given,
					"f is a homomorphism",
					"x belongs to the group")
				a.Cases(a.Term("int_of_num(0) ≤ z"))
				a.When(
					"a nonnegative exponent is a natural power",
					func(b *Argument, sign Fact) {
						b.Do(Simp(Fwd(GroupIntegerModuleDef), Fwd(module_record.ModSmulDef)))
						b.Show(
							"the homomorphism preserves this power",
							By(
								sign,
								parts[0],
								parts[1],
								group_homomorphism.MapPow.At(G, H, f, x, b.TermAs[Nat]("num_of_int(z)"))))
					})
				a.Otherwise(
					"a negative exponent also requires inversion",
					func(b *Argument, sign Fact) {
						n := b.TermAs[Nat]("num_of_int(-z)")
						b.Do(Simp(Fwd(GroupIntegerModuleDef), Fwd(module_record.ModSmulDef)))
						b.Show(
							"the homomorphism preserves both the natural power and its inverse",
							By(
								sign,
								parts[0],
								parts[1],
								group_homomorphism.MapPow.At(G, H, f, x, n),
								group_homomorphism.MapInv.At(G, H, f, b.TermAs[A]("monoid_pow(G.mul,G.one,x,num_of_int(-z))")),
								group.PowIn.At(G, x, n),
								group_homomorphism.Source.At(G, H, f)))
					})
			})
			return ctx.Theorem(headline, func(a *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
				source := a.Have(
					"the Tate module of G is an adic module",
					"module_on(adic_integer_ring(l),tate_module(G,l))",
					By(given, At(structure, G, l)))
				a.Do(SplitConjAll(Case(
					"the source is an adic module",
					By(source)), Case(
					"its carrier consists of compatible sequences",
					BySets(TateModuleMembership)), Case(
					"a group homomorphism acts linearly on the limit",
					Derive(func(b *Argument) {
						H := b.FixAs[GroupOps[B]]("H")
						psi := b.FixAs[Fun[A, B]]("ψ")
						targetGiven := b.Assume()
						elements := b.Have(
							"a source coordinate lies in G, is killed by its level exponent, and comes from the next one",
							Statement{
								Binders: "∀s:(num → A).",
								Hypotheses: []string{
									"s ∈ tate_module(G, l).carrier",
								},
								Conclusion: "∀k:num. " +
									"    s(k) ∈ G.carrier ∧ " +
									"    monoid_pow(G.mul, G.one, s(k), l ^ k) = G.one ∧ " +
									"    s(k) = monoid_pow(G.mul, G.one, s(k + 1), l)",
							},
							Derive(func(c *Argument) {
								s := c.FixAs[Fun[Nat, A]]("s")
								inside := c.Assume()
								c.FixAs[Nat]("k")
								c.Show(
									"unfold torsion at the chosen coordinate",
									BySets(
										inside,
										TateModuleMembership.At(G, l, s),
										abelian_torsion.GroupTorsionDef.At(G, c.TermAs[Nat]("l ^ k"))))
							}))
						carries := b.Have(
							"applying the group homomorphism gives a target sequence",
							"∀s:(num → A). s ∈ tate_module(G,l).carrier ⇒ tate_module_map(ψ,s) ∈ tate_module(H,l).carrier",
							Derive(func(c *Argument) {
								s := c.FixAs[Fun[Nat, A]]("s")
								inside := c.Assume()
								coords := c.Have(
									"powers and the identity commute with the homomorphism at every level",
									"∀k:num. ψ(s(k)) ∈ group_torsion(H,l ^ k) ∧ ψ(s(k)) = monoid_pow(H.mul,H.one,ψ(s(k + 1)),l)",
									Derive(func(d *Argument) {
										k := d.FixAs[Nat]("k")
										next := d.TermAs[Nat]("k + 1")
										order := d.TermAs[Nat]("l ^ k")
										d.Show(
											"ψ keeps the torsion of each level and commutes with the ℓ-th power",
											BySets(
												At(elements, s, k),
												At(elements, s, next),
												inside,
												targetGiven,
												TateModuleMembership.At(G, l, s),
												At(abelian_torsion.HomomorphismKeepsTorsion, G, H, psi, order, d.TermAs[A]("s(k)")),
												group_homomorphism.MapPow.At(G, H, psi, d.TermAs[A]("s(k + 1)"), l)))
									}))
								c.Show(
									"these are the carrier conditions for the target",
									BySets(
										coords,
										TateModuleMembership.At(H, l, c.TermAs[Fun[Nat, B]]("tate_module_map(ψ,s)")),
										At(TateModuleMapDef, psi, s)))
							}))
						adds := b.Have(
							"the map preserves the coordinatewise sum",
							Statement{
								Binders: "∀u v:(num → A).",
								Hypotheses: []string{
									"u ∈ tate_module(G, l).carrier",
									"v ∈ tate_module(G, l).carrier",
								},
								Conclusion: "tate_module_map(ψ, tate_module(G, l).add(u, v)) = " +
									"tate_module(H, l).add(tate_module_map(ψ, u), tate_module_map(ψ, v))",
							},
							Derive(func(c *Argument) {
								u := c.FixAs[Fun[Nat, A]]("u")
								v := c.FixAs[Fun[Nat, A]]("v")
								inside := c.Assume()
								c.Do(Funext())
								k := c.FixAs[Nat]("k")
								c.Do(Simp(Fwd(TateModuleMapDef), Fwd(TateModuleCoordinates)))
								c.Show(
									"at each coordinate addition is the original group product",
									By(
										At(elements, u, k),
										At(elements, v, k),
										targetGiven,
										inside,
										group_homomorphism.MapMul.At(G, H, psi, c.TermAs[A]("u(k)"), c.TermAs[A]("v(k)"))))
							}))
						scales := b.Have(
							"the map preserves the action of an adic scalar",
							Statement{
								Binders: "∀a:(num → int). ∀u:(num → A).",
								Hypotheses: []string{
									"a ∈ adic_integer_ring(l).carrier",
									"u ∈ tate_module(G, l).carrier",
								},
								Conclusion: "tate_module_map(ψ, tate_module(G, l).smul(a, u)) = " +
									"tate_module(H, l).smul(a, tate_module_map(ψ, u))",
							},
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Int]]("a")
								u := c.FixAs[Fun[Nat, A]]("u")
								inside := c.Assume()
								c.Do(Funext())
								k := c.FixAs[Nat]("k")
								c.Do(Simp(Fwd(TateModuleMapDef), Fwd(TateModuleCoordinates)))
								c.Show(
									"at each coordinate the residue acts by a signed power",
									By(
										At(elements, u, k),
										targetGiven,
										inside,
										At(signedMap, G, H, psi, c.TermAs[Int]("a(k)"), c.TermAs[A]("u(k)"))))
							}))
						b.Show(
							"the coordinate map preserves the carrier, addition and scalar multiplication",
							By(
								carries,
								adds,
								scales,
								source,
								given,
								targetGiven,
								At(ctx.AtTypeVars(structure, TypeBinder.BindA[B]()), H, l),
								module_homomorphism.ModuleHomomorphismDef.At(
									b.TermAs[module_record.RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)"),
									b.TermAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("tate_module(G,l)"),
									b.TermAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, B]]]("tate_module(H,l)"),
									b.TermAs[Fun[Fun[Nat, A], Fun[Nat, B]]]("tate_module_map(ψ)"))))
					}))))
			})
		}),
	Reading: "The group is abelian so that the powers are homomorphisms and " +
		"the torsion a subgroup. ℓ is any positive number: at ℓ = 1 the module is " +
		"the zero module over the zero ring. An endomorphism of G is the case H = G.",
})}
