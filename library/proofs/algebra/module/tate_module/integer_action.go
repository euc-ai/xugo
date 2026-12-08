// Integer powers give the scalar action on an abelian group: a natural number
// acts by its power, the powers make an abelian group a module over the
// integers, a homomorphism of groups is linear for them, and a module over the
// integers that embeds in the n-torsion of a group is killed by n.

package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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
					int_real_lift.AddLeftInverse.At(z),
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
				Simp(Fwd(int_real_lift.MulLeftZero), Fwd(comm_monoid.MonoidPowDef)),
				By(laws[0]))
			a.Step(
				"one more summand gives one more factor",
				func(b *Argument, ih Fact) {
					next := b.Have(
						"the successor multiple adds one copy of d",
						"int_of_num(suc(n))*d = d + int_of_num(n)*d",
						Simp(Fwd(int_embed.OfNumSuc), Fwd(int_real_lift.RightDistrib), Fwd(int_real_lift.MulLeftIdentity)),
						By(int_real_lift.AddSym))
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
			additive := a.Have(
				"the additive group has the group laws of G",
				"group_on(module_additive_group(group_integer_module(G)))",
				Simp(Fwd(group.GroupOn), Fwd(module_record.ModuleAdditiveGroupDef), Fwd(GroupIntegerModuleDef)),
				By(grp, group.GroupOn.At(G)))
			a.Do(Unfold(module.ModuleOn), SplitConjAll(
				Case(
					"the integers form a commutative ring",
					By(int_real_lift.CommRingOn)),
				Case(
					"the group of vectors is G",
					By(additive)),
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
							By(given, abelian, At(signed, G, x), GroupIntegerModuleDef.At(G), int_real_lift.IntRingDef))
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
										int_real_lift.IntRingDef))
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
										int_real_lift.MulLeftNeg.At(c, d)))
								h.Show(
									"invert the power at the opposite product",
									By(
										neg,
										identity,
										multiples.At(h.TermAs[Nat]("num_of_int(-c)")),
										abelian,
										xIn,
										At(opposite, G, h.TermAs[Int]("-(c*d)"), x),
										int_real_lift.NegNeg.At(h.TermAs[Int]("c*d")),
										GroupIntegerModuleDef.At(G),
										int_real_lift.IntRingDef))
							})
					})),
				Case(
					"the first power is the vector",
					Simp(
						Fwd(GroupIntegerModuleDef),
						Fwd(int_real_lift.IntRingDef),
						Fwd(int_real_lift.ZeroLessEqOne),
						Fwd(int_embed.OfNumRetract)),
					By(group.PowOne.Read(grp))),
			))
		})
	}),
})}

// IntegerModuleIsomorphismGroups — a module isomorphism onto the integer
// module of a group is a group isomorphism of the additive group onto the
// group itself: it is one of the additive groups (IsomorphismAdditiveGroups),
// and the additive group of the integer module of a group is the group.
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
		additive := a.Have(
			"the additive group of the integer module of G is G",
			"module_additive_group(group_integer_module(G)) = G",
			Simp(Fwd(GroupIntegerModuleDef), Fwd(module_record.ModuleAdditiveGroupDef)),
			By(group.GroupOpsData.Ext))
		a.Show(
			"an isomorphism of modules is one of their additive groups",
			By(
				Normalized,
				isomorphism,
				additive,
				At(
					module_homomorphism.IsomorphismAdditiveGroups,
					a.Term("int_ring"),
					M,
					a.Term("group_integer_module(G)"),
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
				By(source, At(GroupIntegerModuleOn, G))),
			Case(
				"the target is an integer module",
				By(target, At(GroupIntegerModuleOn, H))),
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

// TorsionEmbeddingAnnihilates — a module over the integers whose additive
// group embeds in the n-torsion of a group is killed by n: the embedding
// carries n·x to the n-th power of the image of x, which is the unit, as it
// carries zero to the unit, and an embedding is one-to-one.
var TorsionEmbeddingAnnihilates = torsionEmbeddingAnnihilatesThm{family.Add(registry.ProofEntry{
	Name: "TorsionEmbeddingAnnihilates",
	Key:  "prop_ffff15ebb0c5c56d",
	Build: family.Theorem(Statement{
		Binders: "∀X:module_ops(int, B). ∀G:group_ops(C). ∀f:(B → C). ∀n:num. ∀x:B.",
		Hypotheses: []string{
			"module_on(int_ring, X)",
			"group_homomorphism(module_additive_group(X), restrict_group(G, group_torsion(G, n)), f)",
			"injective_on(X.carrier, f)",
			"x ∈ X.carrier",
		},
		Conclusion: "int_of_num(n) • x = X.zero",
	}, func(
		a *Argument,
		X *Expr[module_record.ModuleOps[Int, B]],
		G *Expr[GroupOps[C]],
		f *Arrow[B, C],
		n *Expr[Nat],
		x *Expr[B],
		moduleX, hom, injective, member Fact,
	) {
		torsion := a.TermAs[Set[C]]("group_torsion(G, n)")
		scalar := a.TermAs[Int]("int_of_num(n)")
		killed := a.Have(
			"f(x) lies in the n-torsion of G",
			"monoid_pow(G.mul, G.one, f(x), n) = G.one",
			BySets(member, At(group_homomorphism.MapIn.Read(hom), x), abelian_torsion.GroupTorsionDef.At(G, n)))
		images := a.Have(
			"f carries n·x to f(x)ⁿ, the unit, which is also the image of zero",
			"f(int_of_num(n) • x) = f(X.zero)",
			By(
				moduleX,
				member,
				killed,
				int_lattice.IntSmulToPower.At(
					X, a.TermAs[GroupOps[C]]("restrict_group(G, group_torsion(G, n))"), f, x, n),
				group_homomorphism.MapOne.Read(hom),
				group.RestrictGroupDef.At(G, torsion),
				module_record.ModuleAdditiveGroupFields.At(X)))
		a.Show(
			"f is one-to-one on X, and n·x and zero both lie in X",
			By(
				images,
				member,
				At(
					a.Unfolded(injective, functions.InjectiveOnDef),
					a.TermAs[B]("int_of_num(n) • x"),
					a.TermAs[B]("X.zero")),
				At(module.SmulIn.Read(moduleX), scalar, x),
				int_real_lift.IntegerRingCarrierUniversal.At(scalar),
				group.OneIn.Read(module.AddGroupOn.Read(moduleX)),
				module_record.ModuleAdditiveGroupFields.At(X)))
	}),
})}

// AdditiveMapIntegerLinear — a homomorphism from the additive group of a
// module over the integers to an abelian group G is a module homomorphism
// into G read as a module over the integers: a multiple by a natural number
// is a power of the image (IntSmulToPower), and a multiple by a negative
// integer is the negative of a multiple by a natural one, carried to an
// inverse.
var AdditiveMapIntegerLinear = additiveMapIntegerLinearThm{family.Add(registry.ProofEntry{
	Name: "AdditiveMapIntegerLinear",
	Key:  "prop_3475572934bf73a5",
	Build: family.Theorem(Statement{
		Binders: "∀X:module_ops(int, B). ∀G:group_ops(C). ∀f:(B → C).",
		Hypotheses: []string{
			"module_on(int_ring, X)",
			"abelian_group_on(G)",
			"group_homomorphism(module_additive_group(X), G, f)",
		},
		Conclusion: "module_homomorphism(int_ring, X, group_integer_module(G), f)",
	}, func(
		a *Argument,
		X *Expr[module_record.ModuleOps[Int, B]],
		G *Expr[group.GroupOps[C]],
		f *Arrow[B, C],
		moduleX, abelian, additive Fact,
	) {
		fields := module_record.ModuleAdditiveGroupFields.At(X)
		target := a.Have(
			"the integer powers make G a module over the integers",
			"module_on(int_ring, group_integer_module(G))",
			By(abelian, GroupIntegerModuleOn.At(G)))
		powers := a.Have(
			"f carries a multiple by a natural number to the power of the image",
			"∀u:B. ∀n:num. u ∈ X.carrier ⇒ f(X.smul(&n, u)) = monoid_pow(G.mul, G.one, f(u), n)",
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				n := b.FixAs[Nat]("n")
				inX := b.Assume()
				b.Show(
					"an integer multiple is an iterated sum",
					By(moduleX, additive, inX, int_lattice.IntSmulToPower.At(X, G, f, u, n)))
			}))
		scalars := a.Have(
			"f carries an integer multiple to the integer power of the image",
			"∀z:int. ∀u:B. u ∈ X.carrier ⇒ f(X.smul(z, u)) = group_integer_module(G).smul(z, f(u))",
			Derive(func(b *Argument) {
				z := b.FixAs[Int]("z")
				u := b.FixAs[B]("u")
				inX := b.Assume()
				b.Cases(b.Term("&0 ≤ z"))
				b.When(
					"a natural multiple is the power",
					func(c *Argument, nonnegative Fact) {
						c.Show(
							"z is the natural number it rounds to",
							By(
								nonnegative,
								inX,
								powers.At(u, c.TermAs[Nat]("num_of_int(z)")),
								int_embed.NumOfIntSection.At(z),
								GroupIntegerModuleDef))
					})
				b.Otherwise(
					"a negative multiple is the negative of the multiple by -z",
					func(c *Argument, negative Fact) {
						opposite := c.TermAs[Int]("-z")
						multiple := c.TermAs[B]("X.smul(-z, u)")
						twice := c.Have(
							"negating -z gives z back",
							"-(-z) = z",
							ByArith())
						positive := c.Have(
							"-z is not negative",
							"&0 ≤ -z",
							ByArith(negative))
						negated := c.Have(
							"the multiple by z negates the multiple by -z",
							"X.smul(z, u) = X.neg(X.smul(-z, u))",
							By(
								Normalized,
								inX,
								moduleX,
								twice,
								module.NegSmul.Read(moduleX).AsFact().At(opposite, u),
								set_basic.InUniv.At(opposite)))
						c.Show(
							"which f carries to the inverse of the power at -z",
							By(
								negative,
								negated,
								positive,
								inX,
								fields,
								module.SmulIn.Read(moduleX).AsFact().At(opposite, u),
								group_homomorphism.MapInv.Read(additive).AsFact().At(multiple),
								powers.At(u, c.TermAs[Nat]("num_of_int(-z)")),
								int_embed.NumOfIntSection.At(opposite),
								GroupIntegerModuleDef,
								set_basic.InUniv.At(opposite)))
					})
			}))
		a.Show(
			"f is additive, maps into G, and commutes with integer multiples",
			By(
				moduleX,
				target,
				fields,
				scalars,
				group_homomorphism.MapIn.Read(additive),
				group_homomorphism.MapMul.Read(additive),
				GroupIntegerModuleDef,
				module_homomorphism.ModuleHomomorphismDef.At(
					a.TermAs[module_record.RingOps[Int]]("int_ring"),
					X,
					a.TermAs[module_record.ModuleOps[Int, C]]("group_integer_module(G)"),
					f)))
	}),
})}
