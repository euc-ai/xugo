// Integer powers give the scalar action on an abelian group: a natural number
// acts by its power, the group so read has the group itself as its additive
// group, the powers make an abelian group a module over the integers, and a
// homomorphism of groups is linear for them. A module over the integers
// identified with the integer module of an abelian group G is then read in
// G: a map onto its n-torsion is one onto the n-torsion of G
// (IntegerModuleTorsionIsomorphism), and a cokernel of multiplication by n
// is G modulo its n-th powers (IntegerModuleCokernelIsomorphism).

package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupIntegerModuleNaturalPower — a natural number acts on a group read as a
// module over the integers by the ordinary power: the action of a nonnegative
// integer is the power at the natural number it is, and a natural number read
// as an integer is nonnegative and reads back as itself.
var GroupIntegerModuleNaturalPower = groupIntegerModuleNaturalPowerThm{family.Add(registry.ProofEntry{
	Name: "GroupIntegerModuleNaturalPower",
	Key:  "prop_15acd1e01dd11d",
	Build: family.Theorem(
		"∀G:group_ops(A). ∀x:A. ∀n:num. "+
			"    group_integer_module(G).smul(int_of_num(n), x) = monoid_pow(G.mul, G.one, x, n)",
		func(a *Argument, G *Expr[GroupOps[A]], x *Expr[A], n *Expr[Nat]) {
			a.Show(
				"the scalar n is nonnegative, so it acts by the power at n",
				Simp(Fwd(GroupIntegerModuleDef), Fwd(module_record.ModSmulDef)),
				By(int_embed.EmbedNonneg, int_embed.OfNumRetract))
		}),
})}

// GroupIntegerModuleAdditiveGroup — the additive group of a group read as a
// module over the integers is the group itself: the module's sum, zero,
// negation and carrier are the group's product, unit, inverse and carrier,
// and a group is the record of its four fields.
var GroupIntegerModuleAdditiveGroup = groupIntegerModuleAdditiveGroupThm{family.Add(registry.ProofEntry{
	Name: "GroupIntegerModuleAdditiveGroup",
	Key:  "prop_7df4be8b125e6d1c",
	Build: family.Theorem(
		"∀G:group_ops(A). module_additive_group(group_integer_module(G)) = G",
		func(a *Argument, G *Expr[GroupOps[A]]) {
			a.Show(
				"both records have the product, unit, inverse and carrier of G",
				By(GroupIntegerModuleDef, module_record.ModuleAdditiveGroupDef, group.GroupOpsData.Ext))
		}),
})}

// GroupIntegerModuleOn — the integer powers of an abelian group give a module
// over the integers. Exponents add by cancellation and multiply by iteration.
var GroupIntegerModuleOn = groupIntegerModuleOnThm{family.Add(registry.ProofEntry{
	Name: "GroupIntegerModuleOn",
	Key:  "prop_46bf24b5651b7bc2",
	Build: family.Sections("∀G:abelian_group_on(A). module_on(int_ring, group_integer_module(G))", func(
		ctx *Script,
		headline string,
	) *GoalStackNode {
		signed := ctx.Lemma(Statement{
			Binders: "∀G:abelian_group_on(A). ∀x:A.", Hypotheses: []string{"x ∈ G.carrier"},
			Conclusion: "group_integer_module(G).smul(int_of_num(0),x) = G.one ∧ " +
				"(∀z:int. group_integer_module(G).smul(z,x) ∈ G.carrier) ∧ " +
				"(∀c d:int. " +
				"    group_integer_module(G).smul(c+d,x) = " +
				"    G.mul(group_integer_module(G).smul(c,x),group_integer_module(G).smul(d,x)))",
		}, func(a *Argument, abelian abelian_group.AbelianGroupFact[on.G], x *Member[A, on.G]) {
			grp := abelian_group.GroupOn.Read(abelian)
			monoid := abelian_group.MonoidOn.Read(abelian)
			inverse := a.TermAs[A]("G.inv(x)")
			inInverse := a.Have(
				"the inverse belongs to the group",
				"G.inv(x) ∈ G.carrier",
				By(group.InvIn.Read(grp).At(x)))
			im := a.MemberOf[on.G](inverse, inInverse)
			cancels := group.LeftInverseOn.Read(grp).At(x)
			inversePower := a.Have(
				"powers of the inverse are inverses of powers",
				"∀n:num. monoid_pow(G.mul,G.one,G.inv(x),n) = G.inv(monoid_pow(G.mul,G.one,x,n))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					pi := b.TermAs[A]("monoid_pow(G.mul,G.one,G.inv(x),n)")
					px := b.TermAs[A]("monoid_pow(G.mul,G.one,x,n)")
					b.Show(
						"the product of the two powers is the identity",
						By(
							cancels,
							group.PowIn.Read(grp).AsFact().At(inverse, n),
							inInverse,
							group.PowIn.Read(grp).At(x, n),
							comm_monoid.PowInverseOn.Read(monoid).At(im, x, n),
							group.InvUniqueOn.Read(grp).AsFact().At(pi, px)))
				}))
			a.Show(
				"replace each power of the inverse by the inverse of the power",
				Simp(Fwd(GroupIntegerModuleDef)),
				Simp(Rev(inversePower)),
				By(cancels, signed_power.SignedPowerLaws.Read(monoid).At(im, x)))
		})
		opposite := ctx.Lemma(Statement{
			Binders:    "∀G:abelian_group_on(A). ∀z:int. ∀x:A.",
			Hypotheses: []string{"x ∈ G.carrier"},
			Conclusion: "group_integer_module(G).smul(-z,x) = G.inv(group_integer_module(G).smul(z,x))",
		}, func(
			a *Argument,
			abelian abelian_group.AbelianGroupFact[on.G],
			z *Expr[Int],
			x *Member[A, on.G],
		) {
			G := a.TermAs[GroupOps[A]]("G")
			minus, plus :=
				a.TermAs[A]("group_integer_module(G).smul(-z,x)"), a.TermAs[A]("group_integer_module(G).smul(z,x)")
			a.Show(
				"add the opposite exponent to obtain zero",
				By(
					x,
					abelian,
					At(signed, G, x),
					int_ring.AddLeftInverse.At(z),
					group.InvUniqueOn.Read(abelian_group.GroupOn.Read(abelian)).AsFact().At(minus, plus)))
		})
		naturalMultiple := ctx.Lemma(Statement{
			Binders:    "∀G:group_ops(A). ∀f:(int → A). ∀d:int. ∀n:num.",
			Hypotheses: []string{"f(int_of_num(0)) = G.one", "∀a b:int. f(a+b) = G.mul(f(a),f(b))"},
			Conclusion: "f(int_of_num(n)*d) = monoid_pow(G.mul,G.one,f(d),n)",
		}, func(
			a *Argument,
			G *Expr[GroupOps[A]],
			f *Arrow[Int, A],
			d *Expr[Int],
			n *Expr[Nat],
			given Fact,
		) {
			laws := a.Conjuncts(
				given,
				"zero maps to the identity",
				"sums map to products")
			a.Induct(n)
			a.Base(
				"zero copies give the identity",
				Simp(Fwd(int_ring.MulLeftZero), Fwd(comm_monoid.MonoidPowDef)),
				By(laws[0]))
			a.Step(
				"one more summand gives one more factor",
				func(b *Argument, ih Fact) {
					next := b.Have(
						"the successor multiple adds one copy of d",
						"int_of_num(suc(n))*d = d + int_of_num(n)*d",
						Simp(Fwd(int_embed.OfNumSuc), Fwd(int_ring.RightDistrib), Fwd(int_ring.MulLeftIdentity)),
						By(int_ring.AddSym))
					b.Show(
						"apply additivity and induction",
						next.Rw(),
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						By(laws[1].At(d, b.TermAs[Int]("int_of_num(n)*d")), ih))
				})
		})
		return ctx.Theorem(headline, func(a *Argument, abelian abelian_group.AbelianGroupFact[on.G]) {
			grp := abelian_group.GroupOn.Read(abelian)
			monoid := abelian_group.MonoidOn.Read(abelian)
			G := a.TermAs[GroupOps[A]]("G")
			a.Do(Unfold(module.ModuleOn), SplitConjAll(
				Case(
					"the integers form a commutative ring",
					By(int_ring.CommRingOn)),
				Case(
					"the group of vectors is G",
					By(grp, GroupIntegerModuleAdditiveGroup)),
				Case(
					"vector addition commutes",
					By(abelian_group.CommOn.Read(abelian))),
				Case(
					"integer powers remain in the group",
					Derive(func(b *Argument) {
						b.FixAs[Int]("z")
						x := b.FixAs[A]("x")
						mem := b.Assume()
						b.Show(
							"signed powers belong to the carrier",
							By(mem, abelian, At(signed, G, x), GroupIntegerModuleDef.At(G)))
					})),
				Case(
					"each signed power preserves group products",
					Derive(func(b *Argument) {
						b.FixAs[Int]("z")
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						given := b.Assume()
						members := b.Have(
							"both factors belong to G",
							"x ∈ G.carrier ∧ y ∈ G.carrier",
							By(given, GroupIntegerModuleDef.At(G)))
						b.Cases(b.TermAs[Bool]("0 ≤ z"))
						b.When(
							"natural powers distribute",
							func(c *Argument, pos Fact) {
								c.Show(
									"use commutativity",
									By(
										pos,
										members,
										comm_monoid.MulPowOn.Read(monoid).AsFact().At(x, y, c.TermAs[Nat]("num_of_int(z)"))))
							})
						b.Otherwise(
							"taking inverses also preserves products",
							func(c *Argument, neg Fact) {
								n := c.TermAs[Nat]("num_of_int(-z)")
								px, py :=
									c.TermAs[A]("monoid_pow(G.mul,G.one,x,num_of_int(-z))"),
									c.TermAs[A]("monoid_pow(G.mul,G.one,y,num_of_int(-z))")
								c.Show(
									"invert the product of the two powers",
									By(
										neg,
										members,
										comm_monoid.MulPowOn.Read(monoid).AsFact().At(x, y, n),
										group.PowIn.Read(grp).AsFact().At(x, n),
										group.PowIn.Read(grp).AsFact().At(y, n),
										abelian_group.NegAddOn.Read(abelian).AsFact().At(px, py)))
							})
					})),
				Case(
					"sums of scalars add the exponents",
					Derive(func(b *Argument) {
						b.FixAs[Int]("c")
						b.FixAs[Int]("d")
						x := b.FixAs[A]("x")
						given := b.Assume()
						b.Show(
							"use the signed exponent law",
							By(given, abelian, At(signed, G, x), GroupIntegerModuleDef.At(G), int_ring.IntRingDef))
					})),
				Case(
					"products of scalars iterate the action",
					Derive(func(b *Argument) {
						c, d, x := b.FixAs[Int]("c"), b.FixAs[Int]("d"), b.FixAs[A]("x")
						given := b.Assume()
						xIn := b.Have(
							"the vector lies in G",
							"x ∈ G.carrier",
							By(given, GroupIntegerModuleDef.At(G)))
						f := b.TermAs[Fun[Int, A]]("λz:int. group_integer_module(G).smul(z,x)")
						multiples := b.Have(
							"natural multiples act by natural powers",
							"∀n:num. "+
								"    group_integer_module(G).smul(int_of_num(n)*d,x) = "+
								"    monoid_pow(G.mul,G.one,group_integer_module(G).smul(d,x),n)",
							b.ForEach(func(n *Expr[Nat]) Action {
								return By(xIn, abelian, At(signed, G, x), At(naturalMultiple, G, f, d, n))
							}))
						b.Cases(b.TermAs[Bool]("0 ≤ c"))
						b.When(
							"a nonnegative multiplier is a natural number",
							func(h *Argument, pos Fact) {
								identity := h.Have(
									"the natural magnitude recovers c",
									"int_of_num(num_of_int(c))*d=c*d",
									Congr(),
									By(pos, int_embed.NumOfIntSection.At(c)))
								h.Show(
									"take that many copies",
									By(
										pos,
										identity,
										multiples.At(h.TermAs[Nat]("num_of_int(c)")),
										GroupIntegerModuleDef.At(G),
										int_ring.IntRingDef))
							})
						b.Otherwise(
							"a negative multiplier negates its natural magnitude",
							func(h *Argument, neg Fact) {
								magnitude := h.Have(
									"the opposite is nonnegative",
									"0 ≤ -c",
									ByArith(neg))
								identity := h.Have(
									"the negative magnitude times d is the opposite product",
									"int_of_num(num_of_int(-c))*d= -(c*d)",
									By(
										Normalized,
										magnitude,
										int_embed.NumOfIntSection.At(h.TermAs[Int]("-c")),
										int_ring.MulLeftNeg.At(c, d)))
								h.Show(
									"invert the power at the opposite product",
									By(
										neg,
										identity,
										multiples.At(h.TermAs[Nat]("num_of_int(-c)")),
										abelian,
										xIn,
										At(opposite, G, h.TermAs[Int]("-(c*d)"), x),
										int_ring.NegNeg.At(h.TermAs[Int]("c*d")),
										GroupIntegerModuleDef.At(G),
										int_ring.IntRingDef))
							})
					})),
				Case(
					"the first power is the vector",
					Simp(
						Fwd(GroupIntegerModuleDef),
						Fwd(int_ring.IntRingDef),
						Fwd(int_ring.ZeroLessEqOne),
						Fwd(int_embed.OfNumRetract)),
					By(group.PowOne.Read(grp))),
			))
		})
	}),
})}

// IntegerModuleIsomorphismGroups — a module isomorphism onto the integer
// module of a group is a group isomorphism of the additive group onto the
// group itself: it is one of the additive groups (IsomorphismAdditiveGroups),
// and the additive group of the integer module of a group is the group
// (GroupIntegerModuleAdditiveGroup).
var IntegerModuleIsomorphismGroups = integerModuleIsomorphismGroupsThm{family.Add(registry.ProofEntry{
	Name: "IntegerModuleIsomorphismGroups",
	Key:  "prop_65989951a6124144",
	Build: family.Theorem(Statement{
		Binders: "∀M:module_ops(int, A). ∀G:group_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"module_isomorphism(int_ring, M, group_integer_module(G), f)",
		},
		Conclusion: "group_isomorphism(module_additive_group(M), G, f)",
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Int, A]],
		G *Expr[GroupOps[B]],
		f *Expr[Fun[A, B]],
		isomorphism Fact,
	) {
		a.Show(
			"an isomorphism of modules is one of the additive groups, G being that of its integer module",
			By(
				Normalized,
				isomorphism,
				GroupIntegerModuleAdditiveGroup.At(G),
				module_homomorphism.IsomorphismAdditiveGroups.At(
					a.TermAs[module_record.RingOps[Int]]("int_ring"),
					M,
					a.TermAs[ModuleOps[Int, B]]("group_integer_module(G)"),
					f)))
	}),
})}

// GroupIntegerModuleHom — a group homomorphism between abelian groups is
// integer-linear because it preserves powers and inverses.
var GroupIntegerModuleHom = groupIntegerModuleHomThm{family.Add(registry.ProofEntry{
	Name: "GroupIntegerModuleHom",
	Key:  "prop_847302dcc4695d41",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀H:group_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"abelian_group_on(G)", "abelian_group_on(H)", "group_homomorphism(G,H,f)"},
		Conclusion: "module_homomorphism(int_ring,group_integer_module(G),group_integer_module(H),f)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		H *Expr[GroupOps[B]],
		f *Arrow[A, B],
		source abelian_group.AbelianGroupFact[on.G],
		target abelian_group.AbelianGroupFact[on.H],
		hom group_homomorphism.GroupHomomorphismFact[on.G, on.H],
	) {
		a.Do(Unfold(module_homomorphism.ModuleHomomorphismDef), SplitConjAll(
			Case(
				"the source is an integer module",
				By(source, GroupIntegerModuleOn.At(G))),
			Case(
				"the target is an integer module",
				By(target, GroupIntegerModuleOn.At(H))),
			Case(
				"the map preserves membership",
				By(group_homomorphism.MapIn.Read(hom))),
			Case(
				"the map preserves vector addition",
				By(group_homomorphism.MapMul.Read(hom))),
			Case(
				"the map preserves each integer power",
				Derive(func(b *Argument) {
					b.FixAs[Int]("z")
					x := b.FixAs[A]("x")
					given := b.Assume()
					xIn := b.Have(
						"x lies in the source",
						"x ∈ G.carrier",
						By(given, GroupIntegerModuleDef.At(G)))
					b.Cases(b.TermAs[Bool]("0 ≤ z"))
					b.When(
						"natural powers commute with the map",
						func(c *Argument, pos Fact) {
							c.Show(
								"apply preservation of powers",
								By(pos, hom, xIn, group_homomorphism.MapPow.At(G, H, f, x, c.TermAs[Nat]("num_of_int(z)"))))
						})
					b.Otherwise(
						"the negative power is the inverse of a natural power",
						func(c *Argument, neg Fact) {
							n := c.TermAs[Nat]("num_of_int(-z)")
							px := c.TermAs[A]("monoid_pow(G.mul,G.one,x,num_of_int(-z))")
							c.Show(
								"preserve the inverse and the power",
								By(
									neg,
									hom,
									source,
									xIn,
									abelian_group.GroupOn.At(G),
									group.PowIn.At(G, x, n),
									group_homomorphism.MapInv.At(G, H, f, px),
									group_homomorphism.MapPow.At(G, H, f, x, n)))
						})
				})),
		))
	}),
})}

// IntegerModuleTorsionIsomorphism — an integer module map ι one-to-one onto
// the n-torsion of M, followed by an isomorphism Φ of M with the integer
// module of a group G, is an isomorphism of additive groups onto the
// n-torsion of G. The
// composite is a homomorphism with trivial kernel, so an isomorphism onto its
// image; and Φ carries the n-torsion of M onto that of G, n times a member
// going to the n-th power of its image.
var IntegerModuleTorsionIsomorphism = integerModuleTorsionIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "IntegerModuleTorsionIsomorphism",
	Key:  "prop_986197c424f944f3",
	Build: family.Theorem(Statement{
		Binders: "∀M':module_ops(int, E). " +
			"∀M:module_ops(int, B). " +
			"∀G:group_ops(C). " +
			"∀ι:(E → B). " +
			"∀Φ:(B → C). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_homomorphism(int_ring, M', M, ι)",
			"injective_on(M'.carrier, ι)",
			"image(ι, M'.carrier) = {x:B | x ∈ M.carrier ∧ M.smul(int_of_num(n), x) = M.zero}",
			"module_isomorphism(int_ring, M, group_integer_module(G), Φ)",
		},
		Conclusion: "group_isomorphism(module_additive_group(M'), " +
			"    restrict_group(G, group_torsion(G, n)), " +
			"    Φ ∘ ι)",
	}, func(
		a *Argument,
		Mprime *Expr[ModuleOps[Int, E]],
		M *Expr[ModuleOps[Int, B]],
		G *Expr[GroupOps[C]],
		ι *Arrow[E, B],
		Φ *Arrow[B, C],
		n *Expr[Nat],
		linear, oneToOne, torsionImage, isomorphism Fact,
	) {
		phi := a.Conjuncts(
			a.Unfolded(isomorphism, module_homomorphism.ModuleIsomorphismDef),
			"Φ is linear",
			"one-to-one",
			"and onto G")
		toPower := a.Have(
			"Φ carries n times a member of M to the n-th power of its image",
			"∀x:B. x ∈ M.carrier ⇒ Φ(M.smul(int_of_num(n), x)) = monoid_pow(G.mul, G.one, Φ(x), n)",
			By(
				module_homomorphism.HomSmul.Read(phi[0]),
				int_ring.IntegerRingCarrierUniversal,
				GroupIntegerModuleNaturalPower))
		additivePrime := a.TermAs[GroupOps[E]]("module_additive_group(M')")
		additive := a.TermAs[GroupOps[B]]("module_additive_group(M)")
		composite := a.TermAs[Fun[E, C]]("Φ ∘ ι")
		carrierPrime := a.TermAs[Set[E]]("M'.carrier")
		hom := a.Have(
			"Φ after ι is a homomorphism of the additive group of M' into G",
			"group_homomorphism(module_additive_group(M'), G, Φ ∘ ι)",
			By(
				isomorphism,
				module_homomorphism.HomGroup.Read(linear),
				IntegerModuleIsomorphismGroups.At(M, G, Φ),
				group_homomorphism.IsomorphismHomomorphism.At(additive, G, Φ),
				group_homomorphism.ComposeHom.At(additivePrime, additive, ι, G, Φ)))
		injective := a.Have(
			"it is one-to-one, ι and Φ being so",
			"injective_on(M'.carrier, Φ ∘ ι)",
			By(
				phi[1],
				oneToOne,
				module_homomorphism.HomIn.Read(linear),
				functions.InjectiveOnCompose.At(Φ, ι, carrierPrime, a.TermAs[Set[B]]("M.carrier"))))
		kernel := a.Have(
			"so its kernel is trivial, as it carries zero to one",
			Statement{
				Binders: "∀x:E.",
				Hypotheses: []string{
					"x ∈ module_additive_group(M').carrier",
					"(Φ ∘ ι)(x) = G.one",
				},
				Conclusion: "x = module_additive_group(M').one",
			},
			By(
				injective,
				hom,
				group_homomorphism.MapOne.At(additivePrime, G, composite),
				group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(linear))),
				functions.InjectiveOnDef.At(carrierPrime, composite),
				module_record.ModuleAdditiveGroupFields.At(Mprime)))
		basics := a.Have(
			"Φ takes zero to the unit and M into G, and M holds zero and n times each of its members",
			"Φ(M.zero) = G.one ∧ "+
				"(∀z:B. z ∈ M.carrier ⇒ Φ(z) ∈ G.carrier ∧ M.smul(int_of_num(n), z) ∈ M.carrier) ∧ "+
				"M.zero ∈ M.carrier",
			By(
				module_homomorphism.HomZero.Read(phi[0]),
				module_homomorphism.HomIn.Read(phi[0]),
				GroupIntegerModuleDef,
				module.SmulIn,
				module_homomorphism.HomSource.Read(phi[0]),
				int_ring.IntegerRingCarrierUniversal,
				group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(phi[0]))),
				module_record.ModuleAdditiveGroupFields))
		torsionM := a.TermAs[Set[B]]("{x:B | x ∈ M.carrier ∧ M.smul(int_of_num(n), x) = M.zero}")
		pointwise := a.Have(
			"Φ carries the n-torsion of M onto that of G",
			"∀y:C. "+
				"    y ∈ image(Φ, {x:B | x ∈ M.carrier ∧ M.smul(int_of_num(n), x) = M.zero}) ⇔ "+
				"    y ∈ group_torsion(G, n)",
			Derive(func(b *Argument) {
				y := b.FixAs[C]("y")
				b.Iff()
				b.Forward(
					"Φ of a member n kills has n-th power Φ(0), which is one",
					func(c *Argument, inImage Fact) {
						x, xFacts := c.UnpackAs[B](c.Simplified(inImage, Fwd(set_basic.InImage)), "x")
						c.Show(
							"so it lies in the n-torsion of G",
							Simp(Fwd(abelian_torsion.GroupTorsionDef)),
							By(Normalized, xFacts, toPower.At(x), basics))
					})
				b.Backward(
					"a member of G that n kills is Φ of a member z of M, which n kills, Φ being one-to-one",
					func(c *Argument, inTorsion Fact) {
						killedY := c.Simplified(inTorsion, Fwd(abelian_torsion.GroupTorsionDef))
						z, zFacts := c.ObtainAs[B](
							"y is Φ of a member z of M",
							"∃z:B. z ∈ M.carrier ∧ Φ(z) = y",
							By(Normalized, phi[2], killedY, set_basic.InImage.At(Φ, c.TermAs[Set[B]]("M.carrier"), y)))
						killedZ := c.Have(
							"n kills z, its n-th power under Φ being one",
							"M.smul(int_of_num(n), z) = M.zero",
							By(
								zFacts,
								killedY,
								basics,
								toPower.At(z),
								phi[1],
								functions.InjectiveOnDef.At(c.TermAs[Set[B]]("M.carrier"), Φ)))
						c.Show(
							"so y is Φ of a member of the n-torsion of M",
							By(killedZ, zFacts, set_basic.InImage.At(Φ, torsionM, y)))
					})
			}))
		image := a.Have(
			"so Φ after ι maps M' onto the n-torsion of G",
			"image(Φ ∘ ι, M'.carrier) = group_torsion(G, n)",
			Simp(Fwd(set_image.ImageCompose)),
			torsionImage.Rw(),
			By(pointwise, set_basic.Extension))
		a.Show(
			"a homomorphism with trivial kernel is an isomorphism onto its image",
			image.RwRev(),
			By(
				kernel,
				hom,
				group_homomorphism.IsomorphismOntoImage.At(additivePrime, G, composite),
				module_record.ModuleAdditiveGroupFields.At(Mprime)))
	}),
})}

// IntegerModuleCokernelIsomorphism — a linear map δ of M onto N whose kernel
// is n·M, with an isomorphism Φ of M onto the integer module of a group G,
// identifies N with G modulo its n-th powers, δ(x) going to the coset of
// Φ(x). G is abelian, the additive group of its integer module, which is a
// module as the target of Φ. Taking Φ modulo n-th powers is linear and onto,
// and it has the kernel
// of δ, Φ carrying n·M onto the n-th powers; two linear maps onto with one
// kernel factor through each other
// (module_homomorphism.CommonKernelIsomorphism).
var IntegerModuleCokernelIsomorphism = integerModuleCokernelIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "IntegerModuleCokernelIsomorphism",
	Key:  "prop_851bce540b24e1bf",
	Build: family.Theorem(Statement{
		Binders: "∀M:module_ops(int, B). " +
			"∀N:module_ops(int, E). " +
			"∀G:group_ops(C). " +
			"∀δ:(B → E). " +
			"∀Φ:(B → C). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_homomorphism(int_ring, M, N, δ)",
			"image(δ, M.carrier) = N.carrier",
			"∀x:B. x ∈ M.carrier ⇒ (δ(x) = N.zero ⇔ (∃ρ:B. ρ ∈ M.carrier ∧ x = M.smul(int_of_num(n), ρ)))",
			"module_isomorphism(int_ring, M, group_integer_module(G), Φ)",
		},
		Conclusion: "∃ψ:(E → set(C)). " +
			"    module_isomorphism(int_ring, N, group_integer_module(quotient_group(G, «powers»)), ψ) ∧ " +
			"    (∀x:B. x ∈ M.carrier ⇒ ψ(δ(x)) = left_coset(G.mul, Φ(x), «powers»))",
		Abbrev: Abbrev{
			{Name: "powers", Text: "image(λy:C. monoid_pow(G.mul, G.one, y, n), G.carrier)"},
		},
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Int, B]],
		N *Expr[ModuleOps[Int, E]],
		G *Expr[GroupOps[C]],
		δ *Arrow[B, E],
		Φ *Arrow[B, C],
		n *Expr[Nat],
		linear, onto, kernel, isomorphism Fact,
	) {
		phi := a.Conjuncts(
			a.Unfolded(isomorphism, module_homomorphism.ModuleIsomorphismDef),
			"Φ is linear",
			"one-to-one",
			"and onto G")
		abelian := a.Have(
			"G is abelian, the additive group of its integer module, a module as the target of Φ",
			"abelian_group_on(G)",
			By(
				Normalized,
				module.AddAbelianGroupOn.Read(module_homomorphism.HomTarget.Read(phi[0])),
				GroupIntegerModuleAdditiveGroup.At(G)))
		toPower := a.Have(
			"Φ carries n times a member of M to the n-th power of its image, a member of G",
			Statement{
				Binders: "∀x:B.",
				Hypotheses: []string{
					"x ∈ M.carrier",
				},
				Conclusion: "Φ(x) ∈ G.carrier ∧ Φ(M.smul(int_of_num(n), x)) = monoid_pow(G.mul, G.one, Φ(x), n)",
			},
			By(
				module_homomorphism.HomIn.Read(phi[0]),
				module_homomorphism.HomSmul.Read(phi[0]),
				GroupIntegerModuleDef,
				int_ring.IntegerRingCarrierUniversal,
				GroupIntegerModuleNaturalPower))
		powers := a.TermAs[Set[C]]("«powers»")
		power := a.TermAs[Fun[C, C]]("λy:C. monoid_pow(G.mul, G.one, y, n)")
		powersSubgroup := a.Have(
			"the n-th powers are a subgroup of G",
			"subgroup(G, «powers»)",
			By(
				group_homomorphism.PowerHomomorphism.Read(abelian).At(n),
				group_homomorphism.ImageSubgroup.At(G, G, power)))
		projection := a.Conjuncts(
			a.Have(
				"taking cosets of the n-th powers is linear and onto",
				"module_homomorphism(int_ring, "+
					"    group_integer_module(G), "+
					"    group_integer_module(quotient_group(G, «powers»)), "+
					"    coset_map(G.mul, «powers»)) ∧ "+
					"image(coset_map(G.mul, «powers»), G.carrier) = quotient_group(G, «powers»).carrier",
				By(
					abelian,
					powersSubgroup,
					abelian_group.SubgroupNormal.Read(abelian).At(powers),
					quotient_group.QuotientAbelianGroupOn.Read(abelian).At(powers),
					quotient_group.QuotientProjectionOn.Read(abelian_group.GroupOn.Read(abelian)).At(powers),
					GroupIntegerModuleHom)),
			"taking cosets is linear",
			"and onto")
		classLinear := a.Have(
			"so is the coset of Φ",
			"module_homomorphism(int_ring, "+
				"    M, "+
				"    group_integer_module(quotient_group(G, «powers»)), "+
				"    coset_map(G.mul, «powers») ∘ Φ)",
			By(phi[0], projection[0], module_homomorphism.HomCompose))
		classOnto := a.Have(
			"which is onto the cosets",
			"image(coset_map(G.mul, «powers») ∘ Φ, M.carrier) = "+
				"group_integer_module(quotient_group(G, «powers»)).carrier",
			By(phi[2], projection[1], set_image.ImageCompose, GroupIntegerModuleDef))
		kernelReading := a.Have(
			"δ kills a member of M exactly when Φ of it is an n-th power",
			"∀x:B. x ∈ M.carrier ⇒ (δ(x) = N.zero ⇔ Φ(x) ∈ «powers»)",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				xIn := b.Assume()
				b.Iff()
				b.Forward(
					"a member δ kills is n times some ρ, and Φ of it is Φ(ρ)ⁿ",
					func(c *Argument, killed Fact) {
						ρ, multiple := c.ObtainAs[B](
							"x is n times some ρ in M",
							"∃ρ:B. ρ ∈ M.carrier ∧ x = M.smul(int_of_num(n), ρ)",
							By(xIn, killed, kernel.At(x)))
						c.Show(
							"so Φ(x) is the n-th power of Φ(ρ)",
							By(
								multiple,
								toPower.At(ρ),
								set_basic.InImage.At(power, c.TermAs[Set[C]]("G.carrier"), c.TermAs[C]("Φ(x)"))))
					})
				b.Backward(
					"if Φ(x) is the n-th power of Φ(ρ), then x is n times ρ, Φ being one-to-one",
					func(c *Argument, isPower Fact) {
						y, rootFacts := c.UnpackAs[C](c.Simplified(isPower, Fwd(set_basic.InImage)), "y")
						ρ, preimage := c.ObtainAs[B](
							"the root y is Φ of some ρ in M",
							"∃ρ:B. ρ ∈ M.carrier ∧ Φ(ρ) = y",
							By(Normalized, rootFacts, phi[2], set_basic.InImage.At(Φ, c.TermAs[Set[B]]("M.carrier"), y)))
						same := c.Have(
							"Φ being one-to-one, x is n times ρ",
							"x = M.smul(int_of_num(n), ρ)",
							By(
								xIn,
								rootFacts,
								preimage,
								toPower.At(ρ),
								module.SmulIn,
								module_homomorphism.HomSource.Read(phi[0]),
								int_ring.IntegerRingCarrierUniversal,
								phi[1],
								functions.InjectiveOnDef.At(c.TermAs[Set[B]]("M.carrier"), Φ)))
						c.Show(
							"so δ kills x",
							By(xIn, same, preimage, kernel.At(x)))
					})
			}))
		cosetReading := a.Have(
			"the coset of Φ of a member of M is trivial exactly when Φ of it is an n-th power",
			"∀x:B. x ∈ M.carrier ⇒ ((coset_map(G.mul, «powers») ∘ Φ)(x) = «powers» ⇔ Φ(x) ∈ «powers»)",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				xIn := b.Assume()
				b.Show(
					"a coset of a subgroup is the subgroup exactly when its representative lies in it",
					By(
						xIn,
						toPower.At(x),
						powersSubgroup,
						abelian_group.GroupOn.Read(abelian),
						quotient_group.LeftCosetIsSubgroupIffIn.At(G, b.TermAs[C]("Φ(x)"), powers),
						functions.ComposeApply,
						group.CosetMapDef))
			}))
		cosetsZero := a.Have(
			"the zero of the cosets is the n-th powers",
			"group_integer_module(quotient_group(G, «powers»)).zero = «powers»",
			Simp(Fwd(GroupIntegerModuleDef), Fwd(quotient_group.QuotientGroupDef)),
			Refl())
		cosets := a.TermAs[ModuleOps[Int, Set[C]]]("group_integer_module(quotient_group(G, «powers»))")
		classMap := a.TermAs[Fun[B, Set[C]]]("coset_map(G.mul, «powers») ∘ Φ")
		kernels := a.Have(
			"δ and the coset of Φ have one kernel",
			"group_kernel(N.zero, M.carrier, δ) = "+
				"group_kernel(group_integer_module(quotient_group(G, «powers»)).zero, "+
				"    M.carrier, "+
				"    coset_map(G.mul, «powers») ∘ Φ)",
			Derive(func(b *Argument) {
				pointwise := b.Have(
					"a member of M lies in the one kernel exactly when it lies in the other",
					"∀x:B. "+
						"    x ∈ group_kernel(N.zero, M.carrier, δ) ⇔ "+
						"    x ∈ "+
						"    group_kernel(group_integer_module(quotient_group(G, «powers»)).zero, "+
						"        M.carrier, "+
						"        coset_map(G.mul, «powers») ∘ Φ)",
					By(
						kernelReading,
						cosetReading,
						cosetsZero,
						// Read at two codomains, δ's and the cosets': a bare cite would take only one.
						group_homomorphism.InKernel.Inst(TypeBinder.BindB[E](), TypeBinder.BindA[B]()),
						group_homomorphism.InKernel.Inst(TypeBinder.BindB[Set[C]](), TypeBinder.BindA[B]())))
				b.Show(
					"set extensionality identifies the kernels",
					By(pointwise, set_basic.Extension))
			}))
		ψ, factors := a.UnpackAs[Fun[E, Set[C]]](
			GroupPremises(
				linear,
				classLinear,
				onto,
				classOnto,
				kernels,
				module_homomorphism.CommonKernelIsomorphism.At(
					a.TermAs[module_record.RingOps[Int]]("int_ring"), M, N, cosets, δ, classMap)),
			"ψ")
		parts := a.Conjuncts(
			factors,
			"ψ is an isomorphism of N onto the cosets",
			"ψ takes δ(x) to the coset of Φ(x)")
		a.Take(ψ)
		a.Show(
			"ψ is the isomorphism",
			By(parts[0], parts[1], functions.ComposeApply, group.CosetMapDef))
	}),
})}
