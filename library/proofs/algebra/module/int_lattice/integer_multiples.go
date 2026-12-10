// integer_multiples.go — a module over the integers: the multiple by n + 1
// adds one more copy of the vector, so a natural multiple is a sum of copies
// and a constant summed over a finite set is the multiple by its size; a
// homomorphism of the additive group into a group carries the multiple by n
// to the n-th power, so a homomorphism between the additive groups of two
// modules is linear, and every additive subgroup is a submodule.

package int_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// IntSmulSuc — over the integers the multiple of a vector by n + 1 is the
// vector plus its multiple by n: the scalar n + 1 is 1 + n, and a sum of
// scalars distributes over the vector.
var IntSmulSuc = intSmulSucThm{family.Add(registry.ProofEntry{
	Name: "IntSmulSuc",
	Key:  "prop_5d1683023645ed3c",
	Build: family.Theorem(Statement{
		Binders:    "∀M:module_ops(int, B). ∀x:B. ∀n:num.",
		Hypotheses: []string{"module_on(int_ring, M)", "x ∈ M.carrier"},
		Conclusion: "M.smul(int_of_num(suc(n)), x) = M.add(x, M.smul(int_of_num(n), x))",
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Int, B]],
		moduleFact Fact,
		x *Expr[B],
		inModule Fact,
		n *Expr[Nat],
	) {
		scalar := a.TermAs[Int]("int_of_num(n)")
		one := a.TermAs[Int]("1")
		a.Show(
			"(1 + n)·x is x + n·x",
			BySets(
				inModule,
				At(module.SmulAddRight.Read(moduleFact), scalar, one, x),
				At(module.SmulOne.Read(moduleFact), x),
				At(module.AddComm.Read(moduleFact), a.TermAs[B]("M.smul(int_of_num(n), x)"), x),
				At(module.SmulIn.Read(moduleFact), scalar, x),
				int_embed.OfNumSuc.At(n)))
	}),
})}

// ConstantSumCardinalityMultiple — summing one vector of an integer module
// over a finite index set gives the vector times the number of indices: by
// induction on the index set, the empty sum and the zero multiple are both
// zero, and a fresh index adds one more copy of the vector.
var ConstantSumCardinalityMultiple = constantSumCardinalityMultipleThm{family.Add(registry.ProofEntry{
	Name: "ConstantSumCardinalityMultiple",
	Key:  "prop_476ec3af7ebb56ed",
	Build: family.Theorem(Statement{
		Binders:    "∀M:module_ops(int, B). ∀x:B. ∀s:set(D).",
		Hypotheses: []string{"module_on(int_ring, M)", "x ∈ M.carrier", "finite(s)"},
		Conclusion: "module_sum(M.add, M.zero, s, λu:D. x) = M.smul(int_of_num(card(s)), x)",
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Int, B]],
		moduleFact Fact,
		x *Expr[B],
		inModule Fact,
		s *Expr[Set[D]],
		finiteS Fact,
	) {
		a.Show(
			"one copy per element gives the cardinality multiple",
			ByInduction(finite_set.FiniteInductFresh, finiteS,
				Case(
					"the empty sum and the zero multiple are zero",
					Simp(Fwd(finite_sum.ModuleSumEmpty), Fwd(cardinality.CardClauses)),
					By(module.ZeroSmul.Read(moduleFact), inModule, int_ring.IntRingDef, module_record.RingZeroDef)),
				Case(
					"adjoining a fresh index adds one copy of the vector",
					Derive(func(b *Argument) {
						y := b.FixAs[D]("y")
						t := b.FixAs[Set[D]]("t")
						induction := b.Assume()
						b.Show(
							"sum insertion agrees with cardinality insertion, the successor multiple adding one copy",
							By(
								moduleFact,
								inModule,
								induction,
								IntSmulSuc.At(M, x, b.TermAs[Nat]("card(t)")),
								At(
									finite_sum.ModuleSumInsert.Read(module.AddMonoidOn.Read(moduleFact)),
									t,
									y,
									b.TermAs[Fun[D, B]]("λu:D. x")),
								cardinality.InsertCountsOneMore.At(t, y)))
					}))))
	}),
})}

// NaturalScalarIteratedSum — in an integer module, a natural number m acting
// on x is the sum of m copies of x: both are the sum of x over the m indices
// below m.
var NaturalScalarIteratedSum = naturalScalarIteratedSumThm{family.Add(registry.ProofEntry{
	Name: "NaturalScalarIteratedSum",
	Key:  "prop_16031009f5ccea49",
	Build: family.Theorem(Statement{
		Binders:    "∀M:module_ops(int, B). ∀x:B. ∀m:num.",
		Hypotheses: []string{"module_on(int_ring, M)", "x ∈ M.carrier"},
		Conclusion: "M.smul(int_of_num(m), x) = monoid_pow(M.add, M.zero, x, m)",
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Int, B]],
		x *Expr[B],
		m *Expr[Nat],
		given Fact,
	) {
		indices := a.TermAs[Set[Nat]]("{j:num | j < m}")
		ring := a.TermAs[RingOps[Int]]("int_ring")
		size := a.Have(
			"the initial segment contains m indices",
			"finite({j:num | j < m}) ∧ card({j:num | j < m}) = m",
			By(num_segment.HasSizeBelowStrict.At(m), cardinality.HasSizeDef.At(indices, m)))
		monoid := a.Have(
			"module addition is a commutative monoid",
			"comm_monoid_on(M.carrier, M.add, M.zero)",
			By(given, module.AddMonoidOn.At(ring, M)))
		scalar := a.Have(
			"summing a constant vector gives its cardinality multiple",
			"module_sum(M.add, M.zero, {j:num | j < m}, λj:num. x) = "+
				"M.smul(int_of_num(card({j:num | j < m})), x)",
			By(given, size, ConstantSumCardinalityMultiple.At(M, x, indices)))
		power := a.Have(
			"the same sum is the additive power of the vector",
			"module_sum(M.add, M.zero, {j:num | j < m}, λj:num. x) = "+
				"monoid_pow(M.add, M.zero, x, card({j:num | j < m}))",
			By(
				given,
				size,
				monoid,
				finite_sum.ModuleSumConstant.At(
					a.TermAs[Set[B]]("M.carrier"), a.TermAs[Op[B]]("M.add"), a.TermAs[B]("M.zero"), indices, x)))
		a.Show(
			"both count m copies of the vector",
			By(scalar, power, size))
	}),
})}

// IntSmulToPower — a homomorphism from the additive group of a module over
// the integers into a group carries the multiple of a vector by n to the
// n-th power of its image: the multiple is the sum of n copies of the vector
// (NaturalScalarIteratedSum), its n-th power in the additive group, and a
// homomorphism carries powers to powers.
var IntSmulToPower = intSmulToPowerThm{family.Add(registry.ProofEntry{
	Name: "IntSmulToPower",
	Key:  "prop_dd3795bb1b16a2b7",
	Build: family.Theorem(Statement{
		Binders: "∀M:module_ops(int, B). ∀G:group_ops(C). ∀f:(B → C). ∀x:B. ∀n:num.",
		Hypotheses: []string{
			"module_on(int_ring, M)",
			"group_homomorphism(module_additive_group(M), G, f)",
			"x ∈ M.carrier",
		},
		Conclusion: "f(M.smul(int_of_num(n), x)) = monoid_pow(G.mul, G.one, f(x), n)",
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Int, B]],
		moduleFact Fact,
		G *Expr[group.GroupOps[C]],
		f *Expr[Fun[B, C]],
		hom Fact,
		x *Expr[B],
		inModule Fact,
		n *Expr[Nat],
	) {
		a.Show(
			"the multiple by n is the n-th power of x in the additive group, carried to the n-th power of f(x)",
			By(
				moduleFact,
				inModule,
				hom,
				module_record.ModuleAdditiveGroupFields.At(M),
				NaturalScalarIteratedSum.At(M, x, n),
				group_homomorphism.MapPow.At(a.TermAs[group.GroupOps[B]]("module_additive_group(M)"), G, f, x, n)))
	}),
})}

// IntegerLinearFromAdditive — a homomorphism between the additive groups of
// two modules over the integers is linear: a natural multiple is a power in
// the additive group, which the homomorphism carries to the same multiple of
// the image, and a negative scalar is minus a natural one, which passes
// through the homomorphism as negation does.
var IntegerLinearFromAdditive = integerLinearFromAdditiveThm{family.Add(registry.ProofEntry{
	Name: "IntegerLinearFromAdditive",
	Key:  "prop_42b462c495c218ac",
	Build: family.Theorem(Statement{
		Binders: "∀M:module_ops(int, B). ∀N:module_ops(int, C). ∀f:(B → C).",
		Hypotheses: []string{
			"module_on(int_ring, M)",
			"module_on(int_ring, N)",
			"group_homomorphism(module_additive_group(M), module_additive_group(N), f)",
		},
		Conclusion: "module_homomorphism(int_ring, M, N, f)",
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Int, B]],
		N *Expr[ModuleOps[Int, C]],
		f *Arrow[B, C],
		moduleM, moduleN, hom Fact,
	) {
		a.Do(Unfold(module_homomorphism.ModuleHomomorphismDef), SplitConj(
			Case(
				"both are integer modules, and f maps vectors to vectors and preserves sums",
				By(
					moduleM,
					moduleN,
					group_homomorphism.MapIn.Read(hom),
					group_homomorphism.MapMul.Read(hom),
					module_record.ModuleAdditiveGroupFields)),
			Case(
				"f commutes with every integer scalar",
				Derive(func(b *Argument) {
					c, u := b.FixAs[Int]("c"), b.FixAs[B]("u")
					member := b.Assume()
					n, sign := b.ObtainAs[Nat](
						"the scalar is a natural number n or its negative",
						"∃n:num. c = int_of_num(n) ∨ c = -int_of_num(n)",
						By(int_construction.Image.At(c)),
						Named("n"))
					scalar := b.TermAs[Int]("int_of_num(n)")
					image := b.TermAs[C]("f(u)")
					natural := b.Have(
						"n·u goes to the n-th power of f(u) in the additive group of N, which is n·f(u)",
						"f(int_of_num(n) • u) = int_of_num(n) • f(u)",
						By(
							moduleM,
							moduleN,
							member,
							IntSmulToPower.At(M, b.TermAs[group.GroupOps[C]]("module_additive_group(N)"), f, u, n),
							NaturalScalarIteratedSum.At(N, image, n),
							At(group_homomorphism.MapIn.Read(hom), u),
							module_record.ModuleAdditiveGroupFields.At(N)))
					b.Do(sign.SplitDisj(
						LeftHolds(
							"at c = n this is the natural case",
							Given(func(d *Argument, plus Fact) {
								d.Show(
									"f(c·u) = c·f(u)",
									By(Normalized, plus, natural))
							})),
						RightHolds(
							"at c = −n the scalar comes out as a negation on both sides, and f carries negatives to negatives",
							Given(func(d *Argument, minus Fact) {
								d.Show(
									"f(−n·u) = −f(n·u) = −(n·f(u)) = −n·f(u)",
									By(
										Normalized,
										minus,
										natural,
										member,
										At(module.NegSmul.Read(moduleM), scalar, u),
										At(module.NegSmul.Read(moduleN), scalar, image),
										At(group_homomorphism.MapInv.Read(hom), d.TermAs[B]("int_of_num(n) • u")),
										At(module.SmulIn.Read(moduleM), scalar, u),
										At(group_homomorphism.MapIn.Read(hom), u),
										module_record.ModuleAdditiveGroupFields.At(M),
										module_record.ModuleAdditiveGroupFields.At(N),
										int_ring.IntegerRingCarrierUniversal.At(scalar)))
							}))))
				})),
		))
	}),
})}

// IntSubgroupSubmodule — over the integers every additive subgroup of a
// module is a submodule: the multiple of a member by n is a sum of n copies
// of it, by induction on n, and the multiple by −n is the negative of that.
var IntSubgroupSubmodule = intSubgroupSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "IntSubgroupSubmodule",
	Key:  "prop_6055a3d5dd12b2aa",
	Build: family.Theorem(Statement{
		Binders:    "∀M:module_ops(int, B). ∀N:set(B).",
		Hypotheses: []string{"module_on(int_ring, M)", "subgroup(module_additive_group(M), N)"},
		Conclusion: "submodule(int_ring, M, N)",
	}, func(a *Argument, M *Expr[ModuleOps[Int, B]], moduleFact Fact, N *Expr[Set[B]], subgroup Fact) {
		additive := a.TermAs[group.GroupOps[B]]("module_additive_group(M)")
		fields := a.Have(
			"the additive group adds and negates the vectors",
			"module_additive_group(M).carrier = M.carrier ∧ "+
				"module_additive_group(M).one = M.zero ∧ "+
				"module_additive_group(M).mul = M.add ∧ "+
				"module_additive_group(M).inv = M.neg",
			Simp(Fwd(module_record.ModuleAdditiveGroupDef)),
			Basic())
		inside := a.Have(
			"the subgroup lies among the vectors",
			"∀u:B. u ∈ N ⇒ u ∈ M.carrier",
			BySets(subgroup, group.SubgroupSubset.At(additive, N)))
		onN := a.Have(
			"N is a group under the addition of the vectors",
			"group_on(restrict_group(module_additive_group(M), N))",
			By(subgroup, group.SubgroupGroupOn.Read(module.AddGroupOn.Read(moduleFact)).At(N)))
		natural := a.Have(
			"every natural multiple of a member is a sum of copies of it, a power in the group N",
			"∀n:num. ∀u:B. u ∈ N ⇒ M.smul(int_of_num(n), u) ∈ N",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				u := b.FixAs[B]("u")
				member := b.Assume()
				b.Show(
					"the multiple by n is the n-th power of u in N",
					By(
						Normalized,
						member,
						inside.At(u),
						fields,
						moduleFact,
						group.RestrictGroupDef,
						NaturalScalarIteratedSum.At(M, u, n),
						group.PowIn.Read(onN).AsFact().At(u, n)))
			}))
		all := a.Have(
			"every integer multiple of a member lies in N",
			"∀z:int. ∀u:B. u ∈ N ⇒ M.smul(z, u) ∈ N",
			Derive(func(b *Argument) {
				z, u := b.FixAs[Int]("z"), b.FixAs[B]("u")
				member := b.Assume()
				b.Cases(b.TermAs[Bool]("int_of_num(0) ≤ z"))
				b.When(
					"a nonnegative scalar is a natural number",
					func(c *Argument, nonnegative Fact) {
						n, choice := c.ObtainAs[Nat](
							"write it as a natural number",
							"∃n:num. z = int_of_num(n)",
							By(nonnegative, int_embed.OfNumExists.At(z)))
						c.Show(
							"its multiple is a natural multiple",
							By(Normalized, member, choice, natural.At(n, u)))
					})
				b.Otherwise(
					"a negative scalar is the negative of a natural number",
					func(c *Argument, negative Fact) {
						n, choice := c.ObtainAs[Nat](
							"write its negative as a natural number",
							"∃n:num. -z = int_of_num(n)",
							ByArith(negative, int_embed.OfNumExists.At(c.TermAs[Int]("-z"))))
						scalar := c.TermAs[Int]("int_of_num(n)")
						multiple := c.TermAs[B]("M.smul(int_of_num(n), u)")
						equality := c.Have(
							"the scalar is minus that natural number",
							"z = -int_of_num(n)",
							ByArith(choice))
						c.Show(
							"its multiple is the negative of a natural multiple",
							BySets(
								member,
								inside,
								equality,
								fields,
								subgroup,
								natural.At(n, u),
								int_ring.IntRingDef,
								At(module.NegSmul.Read(moduleFact), scalar, u),
								group.SubgroupInv.At(additive, N, multiple)))
					})
			}))
		a.Show(
			"a subgroup closed under the integer multiples is a submodule",
			By(subgroup, all, submodule.SubmoduleDef.At(a.TermAs[RingOps[Int]]("int_ring"), M, N)))
	}),
})}
