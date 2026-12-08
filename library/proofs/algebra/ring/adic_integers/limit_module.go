// limit_module.go — the inverse limit of a tower of abelian groups whose
// k-th term ℓ^k annihilates, as a module over the ℓ-adic integers: a
// residue sequence acts coordinate by coordinate.

package adic_integers

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerModuleRemainderAction — in an integer module, reducing an integer
// scalar modulo an annihilator of x leaves its action on x unchanged.
var IntegerModuleRemainderAction = integerModuleRemainderActionThm{family.Add(registry.ProofEntry{
	Name: "IntegerModuleRemainderAction", Key: "prop_91f70b53028ce3b5",
	Build: family.Theorem(Statement{
		Binders:    "∀M:module_ops(int,B). ∀z n:int. ∀x:B.",
		Hypotheses: []string{"module_on(int_ring,M)", "x∈M.carrier", "M.smul(n,x)=M.zero"},
		Conclusion: "M.smul(z,x)=M.smul(rem(z,n),x)",
	}, func(
		d *Argument,
		M *Expr[module_record.ModuleOps[Int, B]],
		z, n *Expr[Int],
		x *Expr[B],
		moduleOn, member, kills Fact,
	) {
		R := d.TermAs[module_record.RingOps[Int]]("int_ring")
		q := d.TermAs[Int]("div(z,n)")
		r := d.TermAs[Int]("rem(z,n)")
		multiple := d.Have(
			"the multiple of the annihilator acts as zero",
			"M.smul(div(z,n)*n,x)=M.zero",
			By(
				int_real_lift.IntegerRingCarrierUniversal,
				moduleOn,
				member,
				kills,
				module.SmulMul.At(R, M, q, n, x),
				module.SmulZero.At(R, M, q),
				int_real_lift.IntRingDef))
		division := d.Have(
			"division splits the action into a zero term and the remainder",
			"M.smul(z,x)=M.add(M.zero,M.smul(rem(z,n),x))",
			By(
				int_real_lift.IntegerRingCarrierUniversal,
				multiple,
				moduleOn,
				member,
				module.SmulAddRight.At(R, M, d.TermAs[Int]("div(z,n)*n"), r, x),
				int_div_rem.DivisionIdentity.At(z, n),
				int_real_lift.IntRingDef))
		d.Show(
			"adding zero to the remainder action leaves it unchanged",
			By(
				int_real_lift.IntegerRingCarrierUniversal,
				division,
				moduleOn,
				member,
				module.SmulIn.At(R, M, r, x),
				module.AddGroupOn.At(R, M),
				group.LeftIdentityOn.At(
					d.TermAs[group.GroupOps[B]]("module_additive_group(M)"), d.TermAs[B]("M.smul(rem(z,n),x)")),
				module_record.ModuleAdditiveGroupFields.At(M)))
	}),
})}

// adicLimitScalarClosure — the coordinate action preserves compatibility because the annihilator kills the change in representatives.
var adicLimitScalarClosure = adicLimitScalarClosureThm{family.Add(registry.ProofEntry{
	Name: "adicLimitScalarClosure", Key: "prop_83e66d0b1a15e7bc",
	Build: family.Theorem(Statement{
		Binders: "∀l:num. ∀M:(num → module_ops(int,B)). ∀f:(num → B → B). ∀a:(num → int). ∀s:(num → B).",
		Hypotheses: []string{
			"tower(int_ring,M,f)",
			"∀k:num. ∀x:B. x∈M(k).carrier ⇒ M(k).smul(«power»(l,k),x)=M(k).zero",
			"a∈adic_integer_ring(l).carrier",
			"s∈adic_limit_module(M,f).carrier",
		},
		Conclusion: "adic_limit_module(M,f).smul(a,s)∈adic_limit_module(M,f).carrier",
	}, func(
		d *Argument,
		l *Expr[Nat],
		M *Arrow[Nat, module_record.ModuleOps[Int, B]],
		f *Arrow2[Nat, B, B],
		a *Arrow[Nat, Int],
		s *Arrow[Nat, B],
		tower, kills, inA, inS Fact,
	) {
		R := d.TermAs[module_record.RingOps[Int]]("int_ring")
		system := d.Have(
			"the factors are modules and the transitions are linear",
			"(∀k:num. module_on(int_ring,M(k))) ∧ (∀k:num. module_homomorphism(int_ring,M(k+1),M(k),f(k)))",
			By(tower, derived_limit.TowerDef.At(R, M, f)))
		terms := d.Simplified(inS, Fwd(derived_limit.InverseLimitMembership))
		d.Show(
			"the scaled sequence stays in its factors and agrees under transition",
			Simp(Fwd(derived_limit.InverseLimitMembership)),
			SplitConj(
				Case(
					"scalar multiplication stays in the target module",
					Derive(func(e *Argument) {
						k := e.FixAs[Nat]("k")
						e.Show(
							"use closure in the factor",
							By(
								system,
								terms,
								int_real_lift.IntegerRingCarrierUniversal,
								module.SmulIn.At(R, M.Apply(k), a.Apply(k), s.Apply(k))))
					})),
				Case(
					"the consecutive actions agree modulo the lower power",
					Derive(func(e *Argument) {
						k := e.FixAs[Nat]("k")
						upper := e.TermAs[Int]("a(k+1)")
						reaches := e.Have(
							"linearity carries the upper scalar to the lower vector",
							"f(k,M(k+1).smul(a(k+1),s(k+1)))=M(k).smul(a(k+1),s(k))",
							By(
								system,
								terms,
								int_real_lift.IntegerRingCarrierUniversal,
								module_homomorphism.HomSmul.At(
									R,
									M.Apply(e.TermAs[Nat]("k+1")),
									M.Apply(k),
									e.TermAs[Fun[B, B]]("f(k)"),
									upper,
									s.Apply(e.TermAs[Nat]("k+1")))))
						e.Show(
							"the upper scalar reduces to the lower scalar and the power annihilates this vector",
							By(
								reaches,
								system,
								terms,
								kills,
								inA,
								At(AdicIntegerMembership, l, a),
								IntegerModuleRemainderAction.At(M.Apply(k), upper, e.TermAs[Int]("«power»(l,k)"), s.Apply(k))))
					}))))
	}),
})}

// adicLimitScalarLaws — distribution, associativity and identity of scalar multiplication follow at each coordinate after reducing the integer representatives.
var adicLimitScalarLaws = adicLimitScalarLawsThm{family.Add(registry.ProofEntry{
	Name: "adicLimitScalarLaws", Key: "prop_7339a8d04cfffb4f",
	Build: family.Theorem(Statement{
		Binders: "∀l:num. ∀M:(num → module_ops(int,B)). ∀f:(num → B → B).",
		Hypotheses: []string{
			"tower(int_ring,M,f)",
			"∀k:num. ∀x:B. x∈M(k).carrier ⇒ M(k).smul(«power»(l,k),x)=M(k).zero",
		},
		Conclusion: "(∀a:(num → int). ∀s t:(num → B). " +
			"    s∈adic_limit_module(M,f).carrier ∧ t∈adic_limit_module(M,f).carrier ⇒ " +
			"    adic_limit_module(M,f).smul(a,adic_limit_module(M,f).add(s,t)) = " +
			"    adic_limit_module(M,f).add( " +
			"        adic_limit_module(M,f).smul(a,s),adic_limit_module(M,f).smul(a,t))) ∧ " +
			"(∀a b:(num → int). ∀s:(num → B). " +
			"    s∈adic_limit_module(M,f).carrier ⇒ " +
			"    adic_limit_module(M,f).smul(adic_integer_ring(l).add(a,b),s) = " +
			"    adic_limit_module(M,f).add( " +
			"        adic_limit_module(M,f).smul(a,s),adic_limit_module(M,f).smul(b,s))) ∧ " +
			"(∀a b:(num → int). ∀s:(num → B). " +
			"    s∈adic_limit_module(M,f).carrier ⇒ " +
			"    adic_limit_module(M,f).smul(adic_integer_ring(l).mul(a,b),s) = " +
			"    adic_limit_module(M,f).smul(a,adic_limit_module(M,f).smul(b,s))) ∧ " +
			"(∀s:(num → B). " +
			"    s∈adic_limit_module(M,f).carrier ⇒ adic_limit_module(M,f).smul(adic_integer_ring(l).one,s)=s)",
	}, func(
		e *Argument,
		l *Expr[Nat],
		M *Arrow[Nat, module_record.ModuleOps[Int, B]],
		f *Arrow2[Nat, B, B],
		tower, kills Fact,
	) {
		R := e.TermAs[module_record.RingOps[Int]]("int_ring")
		factors := e.Have(
			"every factor is a module over the integers",
			"∀k:num. module_on(int_ring,M(k))",
			By(tower, derived_limit.TowerDef.At(R, M, f)))
		e.Do(Simp(Fwd(derived_limit.InverseLimitMembership)))
		e.Show(
			"each law holds coordinatewise, in the factor, once the residues replace the scalars",
			SplitConjAll(
				Case(
					"a scalar distributes over a sum of vectors",
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Int]]("a")
						d.FixAs[Fun[Nat, B]]("s")
						d.FixAs[Fun[Nat, B]]("t")
						members := d.Assume()
						d.Do(Funext())
						k := d.FixAs[Nat]("k")
						d.Show(
							"the scalar's residue distributes over the two coordinates in the factor",
							By(
								factors,
								members,
								int_real_lift.IntegerRingCarrierUniversal,
								module.SmulAddLeft.At(
									R, M.Apply(k), d.TermAs[Int]("a(k)"), d.TermAs[B]("s(k)"), d.TermAs[B]("t(k)"))))
					})),
				Case(
					"the residue of a sum acts as the sum of the actions",
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Int]]("a")
						d.FixAs[Fun[Nat, Int]]("b")
						d.FixAs[Fun[Nat, B]]("s")
						member := d.Assume()
						d.Do(Funext())
						k := d.FixAs[Nat]("k")
						d.Show(
							"the integer sum distributes, and the power kills its difference from the residue",
							By(
								factors,
								member,
								kills,
								int_real_lift.IntegerRingCarrierUniversal,
								int_real_lift.IntRingDef,
								module.SmulAddRight.At(
									R, M.Apply(k), d.TermAs[Int]("a(k)"), d.TermAs[Int]("b(k)"), d.TermAs[B]("s(k)")),
								IntegerModuleRemainderAction.At(
									M.Apply(k), d.TermAs[Int]("a(k)+b(k)"), d.TermAs[Int]("«power»(l,k)"), d.TermAs[B]("s(k)"))))
					})),
				Case(
					"the residue of a product acts by successive scaling",
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Int]]("a")
						d.FixAs[Fun[Nat, Int]]("b")
						d.FixAs[Fun[Nat, B]]("s")
						member := d.Assume()
						d.Do(Funext())
						k := d.FixAs[Nat]("k")
						d.Show(
							"the integer product acts successively, and the power kills its difference from the residue",
							By(
								factors,
								member,
								kills,
								int_real_lift.IntegerRingCarrierUniversal,
								int_real_lift.IntRingDef,
								module.SmulMul.At(R, M.Apply(k), d.TermAs[Int]("a(k)"), d.TermAs[Int]("b(k)"), d.TermAs[B]("s(k)")),
								IntegerModuleRemainderAction.At(
									M.Apply(k), d.TermAs[Int]("a(k)*b(k)"), d.TermAs[Int]("«power»(l,k)"), d.TermAs[B]("s(k)"))))
					})),
				Case(
					"the residues of one fix every vector",
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, B]]("s")
						member := d.Assume()
						d.Do(Funext())
						k := d.FixAs[Nat]("k")
						d.Show(
							"one fixes the coordinate, and the power kills its difference from the residue",
							By(
								factors,
								member,
								kills,
								int_real_lift.IntRingDef,
								module.SmulOne.At(R, M.Apply(k), d.TermAs[B]("s(k)")),
								IntegerModuleRemainderAction.At(
									M.Apply(k), d.TermAs[Int]("1"), d.TermAs[Int]("«power»(l,k)"), d.TermAs[B]("s(k)"))))
					}))))
	}),
})}

// AdicIntegerLimit — The inverse limit of a tower of abelian groups whose k-th term ℓ^k annihilates is a module over the ℓ-adic integers.
var AdicIntegerLimit = adicIntegerLimitThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegerLimit",
	Key:  "prop_f8e13e23c22da03b",
	Build: family.Theorem(Statement{
		Binders: "∀l:num. ∀M:(num → module_ops(int, B)). ∀f:(num → B → B).",
		Hypotheses: []string{
			"0 < l",
			"tower(int_ring, M, f)",
			"∀k:num. ∀x:B. x ∈ M(k).carrier ⇒ M(k).smul(«power»(l, k), x) = M(k).zero",
		},
		Conclusion: "subgroup(module_additive_group(sequence_module(M)), inverse_limit(M, f)) ∧ " +
			"module_on(adic_integer_ring(l), adic_limit_module(M, f))",
	}, func(
		d *Argument,
		l *Expr[Nat],
		M *Arrow[Nat, module_record.ModuleOps[Int, B]],
		f *Arrow2[Nat, B, B],
		positive, tower, kills Fact,
	) {
		additive := GroupPremises(
			tower,
			derived_limit.InverseLimitAdditiveGroup.At(d.TermAs[module_record.RingOps[Int]]("int_ring"), M, f))
		laws := GroupPremises(tower, kills, adicLimitScalarLaws.At(l, M, f))
		d.Show(
			"the compatible sequences form a subgroup on which the residue sequences act",
			SplitConj(
				Case(
					"the compatible sequences form an additive subgroup of the product",
					By(additive)),
				Case(
					"the record satisfies the module axioms over the adic integers",
					Simp(Fwd(module.ModuleOn)),
					SplitConjAll(
						Case(
							"the adic integers form a commutative ring",
							By(positive, At(AdicIntegerCommRing, l))),
						Case(
							"the vectors form the product's additive group restricted to the inverse limit",
							Derive(func(b *Argument) {
								restricted := b.Simplified(
									additive,
									Fwd(group.RestrictGroupDef),
									Fwd(module_record.ModuleAdditiveGroupDef))
								b.Show(
									"both records pack the product's addition, zero and negation with the inverse limit",
									Simp(Fwd(module_record.ModuleAdditiveGroupDef)),
									By(restricted))
							})),
						Case(
							"addition commutes on the inverse limit",
							By(additive)),
						Case(
							"scaling keeps a sequence compatible",
							By(tower, kills, At(adicLimitScalarClosure, l, M, f))),
						Case(
							"a scalar distributes over a sum of vectors",
							By(laws)),
						Case(
							"a sum of scalars acts as the sum of the actions",
							By(laws)),
						Case(
							"a product of scalars acts by successive scaling",
							By(laws)),
						Case(
							"the ring's one fixes every vector",
							By(laws))))))
	}),
	Reading: "The tower is one of ℤ-modules, that is of abelian groups; the hypothesis on " +
		"ℓ^k is what lets a residue act. At ℓ = 1 every term is zero and the ring is the zero " +
		"ring. The ring laws of the ℓ-adic integers used here hold for every ℓ ≥ 1, so ℓ is " +
		"not asked to be prime. At k = 0 the hypothesis makes the bottom module zero, which " +
		"is what lets the one of the ring, whose residue there is 0, act as the identity.",
})}

// AdicLimitLevelwiseIsomorphism — isomorphisms ν(j) of the levels of two
// towers of abelian groups that turn the bonds of the first tower into those
// of the second induce, coordinate by coordinate, an isomorphism of the two
// inverse limits as modules over the ℓ-adic integers, once ℓ^j kills the j-th
// level of the first tower. It then kills the j-th level of the second too,
// pulled back along the inverse of ν(j).
var AdicLimitLevelwiseIsomorphism = adicLimitLevelwiseIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "AdicLimitLevelwiseIsomorphism",
	Key:  "prop_e67615906976f0f4",
	Build: family.Theorem(Statement{
		Binders: "∀X:(num → module_ops(int, B)). " +
			"∀Y:(num → module_ops(int, C)). " +
			"∀f:(num → B → B). " +
			"∀g:(num → C → C). " +
			"∀ν:(num → B → C). " +
			"∀l:num.",
		Hypotheses: []string{
			"0 < l",
			"tower(int_ring, X, f)",
			"tower(int_ring, Y, g)",
			"∀j:num. ∀x:B. x ∈ X(j).carrier ⇒ X(j).smul(«power»(l, j), x) = X(j).zero",
			"∀j:num. module_isomorphism(int_ring, X(j), Y(j), ν(j))",
			"∀j:num. ∀x:B. x ∈ X(j + 1).carrier ⇒ ν(j, f(j, x)) = g(j, ν(j + 1, x))",
		},
		Conclusion: "module_isomorphism(adic_integer_ring(l), " +
			"    adic_limit_module(X, f), " +
			"    adic_limit_module(Y, g), " +
			"    «levelwise»)",
		Abbrev: Abbrev{
			{Name: "levelwise", Text: "λs:(num → B). λj:num. ν(j, s(j))"},
		},
	}, func(
		a *Argument,
		X *Arrow[Nat, module_record.ModuleOps[Int, B]],
		Y *Arrow[Nat, module_record.ModuleOps[Int, C]],
		f *Arrow2[Nat, B, B],
		g *Arrow2[Nat, C, C],
		ν *Arrow2[Nat, B, C],
		l *Expr[Nat],
		positive, towerX, towerY, killsX, iso, commutes Fact,
	) {
		R := a.TermAs[module_record.RingOps[Int]]("int_ring")
		levels := a.Have(
			"each ν(j) is a homomorphism of X(j) one to one onto Y(j)",
			"∀j:num. "+
				"    module_homomorphism(int_ring, X(j), Y(j), ν(j)) ∧ "+
				"    injective_on(X(j).carrier, ν(j)) ∧ "+
				"    image(ν(j), X(j).carrier) = Y(j).carrier",
			By(iso, module_homomorphism.ModuleIsomorphismDef))
		into := a.Have(
			"ν(j) maps X(j) into Y(j)",
			"∀j:num. ∀x:B. x ∈ X(j).carrier ⇒ ν(j, x) ∈ Y(j).carrier",
			By(levels, module_homomorphism.HomIn))
		killsY := a.Have(
			"ℓ^j kills Y(j) too, pulled back along the inverse of ν(j)",
			"∀j:num. ∀y:C. y ∈ Y(j).carrier ⇒ Y(j).smul(«power»(l, j), y) = Y(j).zero",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				y := b.FixAs[C]("y")
				yIn := b.Assume()
				Xj, Yj := X.Apply(j), Y.Apply(j)
				νj := b.TermAs[Fun[B, C]]("ν(j)")
				back := b.TermAs[Fun[C, B]]("inverse_on(X(j).carrier, ν(j))")
				b.Show(
					"the inverse of ν(j) is one to one, and ℓ^j kills its target X(j)",
					By(
						yIn,
						iso.At(j),
						killsX.At(j),
						module_homomorphism.IsomorphismInverse.At(R, Xj, Yj, νj),
						module_homomorphism.ModuleIsomorphismDef,
						int_real_lift.IntegerRingCarrierUniversal,
						module_homomorphism.AnnihilationPullback.At(R, Yj, Xj, back, b.TermAs[Int]("«power»(l, j)"), y)))
			}))
		modules := a.Have(
			"both limits are modules over the ℓ-adic integers",
			"module_on(adic_integer_ring(l), adic_limit_module(X, f)) ∧ "+
				"module_on(adic_integer_ring(l), adic_limit_module(Y, g))",
			By(
				positive,
				towerX,
				towerY,
				killsX,
				killsY,
				AdicIntegerLimit.At(l, X, f),
				AdicIntegerLimit.At(l, Y, g)))
		additive := a.Have(
			"ν preserves sums, coordinate by coordinate",
			Statement{
				Binders:    "∀s t:(num → B).",
				Hypotheses: []string{"s ∈ inverse_limit(X, f)", "t ∈ inverse_limit(X, f)"},
				Conclusion: "«levelwise»(adic_limit_module(X, f).add(s, t)) = " +
					"adic_limit_module(Y, g).add(«levelwise»(s), «levelwise»(t))",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, B]]("s")
				t := b.FixAs[Fun[Nat, B]]("t")
				members := b.Assume()
				b.Show(
					"at each level ν(j) preserves the sum of the two coordinates",
					Funext(),
					Simp(Fwd(AdicLimitModuleDef), Fwd(derived_limit.SequenceModuleDef), Fwd(module_record.ModAddDef)),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"ν(j) is additive on X(j)",
							By(
								members,
								derived_limit.InverseLimitMembership.At(X, f, s),
								derived_limit.InverseLimitMembership.At(X, f, t),
								levels.At(j),
								module_homomorphism.HomAdd.At(
									R,
									X.Apply(j),
									Y.Apply(j),
									c.TermAs[Fun[B, C]]("ν(j)"),
									c.TermAs[B]("s(j)"),
									c.TermAs[B]("t(j)"))))
					}))
			}))
		scalar := a.Have(
			"ν preserves the action of an ℓ-adic integer, coordinate by coordinate",
			Statement{
				Binders:    "∀c:(num → int). ∀s:(num → B).",
				Hypotheses: []string{"c ∈ adic_integer_ring(l).carrier", "s ∈ inverse_limit(X, f)"},
				Conclusion: "«levelwise»(adic_limit_module(X, f).smul(c, s)) = " +
					"adic_limit_module(Y, g).smul(c, «levelwise»(s))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Int]]("c")
				s := b.FixAs[Fun[Nat, B]]("s")
				members := b.Assume()
				b.Show(
					"the residue c(j) acts on the j-th coordinate, and ν(j) is linear over the integers there",
					Funext(),
					Simp(Fwd(AdicLimitModuleDef), Fwd(module_record.ModSmulDef)),
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						guards := d.Have(
							"the residue is an integer and the coordinate lies in X(j)",
							"c(j) ∈ 𝕌 ∧ s(j) ∈ X(j).carrier",
							BySets(members, derived_limit.InverseLimitMembership.At(X, f, s)))
						d.Show(
							"ν(j) commutes with the action of the integer c(j)",
							By(
								guards,
								levels.At(j),
								module_homomorphism.HomSmul.At(
									R,
									X.Apply(j),
									Y.Apply(j),
									d.TermAs[Fun[B, C]]("ν(j)"),
									d.TermAs[Int]("c(j)"),
									d.TermAs[B]("s(j)"))))
					}))
			}))
		oneToOne := a.Have(
			"two compatible sequences with the same image agree coordinate by coordinate",
			"injective_on(inverse_limit(X, f), «levelwise»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, B]]("s")
				t := b.FixAs[Fun[Nat, B]]("t")
				given := b.Assume()
				each := b.Have(
					"ν(j) separates the coordinates",
					"∀j:num. s(j) = t(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"s(j) and t(j) lie in X(j) and have the same image under ν(j)",
							By(
								given,
								derived_limit.InverseLimitMembership.At(X, f, s),
								derived_limit.InverseLimitMembership.At(X, f, t),
								levels.At(j),
								functions.InjectiveOnDef.At(c.TermAs[Set[B]]("X(j).carrier"), c.TermAs[Fun[B, C]]("ν(j)"))))
					}))
				b.Show(
					"sequences that agree at every coordinate are equal",
					By(each))
			}))
		lift := a.Have(
			"each compatible sequence of Y lifts through ν",
			Statement{
				Binders:    "∀u:(num → C).",
				Hypotheses: []string{"u ∈ inverse_limit(Y, g)"},
				Conclusion: "∃s:(num → B). s ∈ inverse_limit(X, f) ∧ «levelwise»(s) = u",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, C]]("u")
				uIn := b.Assume()
				coordinates := b.Have(
					"u is a compatible sequence of points of the levels of Y",
					"(∀j:num. u(j) ∈ Y(j).carrier) ∧ (∀j:num. u(j) = g(j, u(j + 1)))",
					By(uIn, derived_limit.InverseLimitMembership.At(Y, g, u)))
				v, vDef := b.LetAs[Fun[Nat, B]]("v", "λj:num. inverse_on(X(j).carrier, ν(j), u(j))")
				lifts := b.Have(
					"each coordinate lifts to its own level",
					"∀j:num. v(j) ∈ X(j).carrier ∧ ν(j, v(j)) = u(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						carrier := c.TermAs[Set[B]]("X(j).carrier")
						νj := c.TermAs[Fun[B, C]]("ν(j)")
						uj := c.TermAs[C]("u(j)")
						c.Show(
							"u(j) lies in the image of X(j), and inverse_on picks a preimage there",
							By(
								vDef,
								coordinates,
								levels.At(j),
								functions.InverseOnRight.At(carrier, νj, uj),
								functions.InverseOnIn.At(carrier, νj, uj)))
					}))
				compatible := b.Have(
					"the lifts are compatible, as ν(j) is one to one on X(j)",
					"∀j:num. v(j) = f(j, v(j + 1))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						next := c.TermAs[Nat]("j + 1")
						above := c.TermAs[B]("v(j + 1)")
						c.Show(
							"f(j, v(j + 1)) lies in X(j) and has the same image u(j) as v(j)",
							By(
								lifts.At(j),
								lifts.At(next),
								coordinates,
								commutes.At(j, above),
								towerX,
								derived_limit.TowerDef.At(R, X, f),
								levels.At(j),
								module_homomorphism.HomIn.At(R, X.Apply(next), X.Apply(j), c.TermAs[Fun[B, B]]("f(j)"), above),
								functions.InjectiveOnDef.At(c.TermAs[Set[B]]("X(j).carrier"), c.TermAs[Fun[B, C]]("ν(j)"))))
					}))
				b.Take(v)
				b.Show(
					"the lift is a compatible sequence mapping to u",
					SplitConj(
						Case(
							"the lift is a compatible sequence",
							By(lifts, compatible, derived_limit.InverseLimitMembership.At(X, f, v))),
						Case(
							"the lift maps to u",
							Funext(),
							By(lifts))))
			}))
		onto := a.Have(
			"the image is all of the second limit: into it level by level, onto it by the lifts",
			"image(«levelwise», inverse_limit(X, f)) = inverse_limit(Y, g)",
			BySets(lift, into, commutes, At(derived_limit.InverseLimitMapInto, X, Y, f, g, ν)))
		a.Show(
			"a bijective linear map is an isomorphism",
			By(
				modules,
				additive,
				scalar,
				into,
				commutes,
				oneToOne,
				onto,
				At(derived_limit.InverseLimitMapInto, X, Y, f, g, ν),
				module_homomorphism.ModuleIsomorphismDef,
				module_homomorphism.ModuleHomomorphismDef))
	}),
})}
