// degree_zero_submodule.go — the integer combinations of degree zero on a
// set of points: they form a submodule, the difference of two points is one,
// each is a sum of multiples of the differences from a base point, and a
// submodule holding enough differences and relations holds them all.

package int_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// DegreeZeroCombinationsSubmodule — the integer combinations of degree zero
// on T form a submodule of the free module on T. The degree of a sum of
// combinations is the sum of their degrees (int_sum.IntDegreeAdditive), so zero, its
// own double, has degree zero, and the combinations of degree zero hold the
// sums and the negatives of their members; over the integers such a subgroup
// is a submodule (IntSubgroupSubmodule).
var DegreeZeroCombinationsSubmodule = degreeZeroCombinationsSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "DegreeZeroCombinationsSubmodule",
	Key:  "prop_9c0813d16105cc55",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(A).",
		Conclusion: "submodule(int_ring, free_module_record(int_ring, T), «degreeZero»)",
		Abbrev: Abbrev{
			// The integer combinations of degree zero on T.
			{Name: "degreeZero", Text: "{D:(A → int) | " +
				"    D ∈ free_module_record(int_ring, T).carrier ∧ int_degree(D) = 0}"},
		},
	}, func(a *Argument, T *Expr[Set[A]]) {
		ring := a.TermAs[RingOps[Int]]("int_ring")
		V, vDef := a.LetAs[ModuleOps[Int, Fun[A, Int]]]("V", "free_module_record(int_ring, T)")
		Z, zDef := a.LetAs[Set[Fun[A, Int]]]("Z", "{D:(A → int) | D ∈ V.carrier ∧ int_degree(D) = 0}")
		additiveGroup := a.TermAs[GroupOps[Fun[A, Int]]]("module_additive_group(V)")
		zero := a.TermAs[Fun[A, Int]]("V.zero")
		inZ := a.Have(
			"a combination of degree zero is a combination whose degree is zero",
			"∀D:(A → int). D ∈ Z ⇔ D ∈ V.carrier ∧ int_degree(D) = 0",
			Simp(Fwd(zDef)),
			BySets())
		free := a.Have(
			"the integer combinations on T form a module over the integers",
			"module_on(int_ring, V)",
			By(Normalized, vDef, int_ring.CommRingOn, free_module.FreeModuleOn.At(ring, T)))
		additive := module.AddGroupOn.Read(free)
		fields := module_record.ModuleAdditiveGroupFields.At(V)
		pointwise := a.Have(
			"the free module adds coefficient by coefficient",
			"∀D E:(A → int). V.add(D, E) = (λx:A. D(x) + E(x))",
			Simp(
				Fwd(vDef),
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(function_module.FunAddDef),
				Fwd(int_ring.IntRingDef)),
			Basic())
		finitelySupported := a.Have(
			"a combination has finitely many nonzero coefficients",
			"∀D:(A → int). D ∈ V.carrier ⇒ finite(fun_support(int_of_num(0), D))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, Int]]("D")
				member := b.Assume()
				b.Show(
					"the free module on T holds the finitely supported functions",
					By(member, vDef, free_module.FreeModuleRecordDef, function_module.FiniteSuppMember))
			}))
		degrees := a.Have(
			"the degree of a sum of combinations is the sum of their degrees",
			Statement{
				Binders: "∀D E:(A → int).",
				Hypotheses: []string{
					"D ∈ V.carrier",
					"E ∈ V.carrier",
				},
				Conclusion: "int_degree(V.add(D, E)) = int_degree(D) + int_degree(E)",
			},
			Derive(func(b *Argument) {
				D, E := b.FixAs[Fun[A, Int]]("D"), b.FixAs[Fun[A, Int]]("E")
				members := b.Assume()
				b.Show(
					"the free module adds coefficient by coefficient",
					By(
						Normalized,
						members,
						finitelySupported.At(D),
						finitelySupported.At(E),
						pointwise.At(D, E),
						int_sum.IntDegreeAdditive.At(D, E)))
			}))
		zeroIn := a.Have(
			"zero is a combination that added to itself is unchanged",
			"V.zero ∈ V.carrier ∧ V.add(V.zero, V.zero) = V.zero",
			By(fields, additive, group.OneIn.At(additiveGroup), group.LeftIdentityOn.At(additiveGroup, zero)))
		zeroDegree := a.Have(
			"so zero, its own double, has degree zero",
			"int_degree(V.zero) = 0",
			ByArith(zeroIn, degrees.At(zero, zero)))
		sums := a.Have(
			"a sum of combinations of degree zero has degree zero",
			"∀D E:(A → int). D ∈ Z ∧ E ∈ Z ⇒ V.add(D, E) ∈ Z",
			Derive(func(b *Argument) {
				D, E := b.FixAs[Fun[A, Int]]("D"), b.FixAs[Fun[A, Int]]("E")
				given := b.Assume()
				sum := b.TermAs[Fun[A, Int]]("V.add(D, E)")
				inV := b.Have(
					"the sum is a combination",
					"V.add(D, E) ∈ V.carrier",
					By(given, inZ.At(D), inZ.At(E), fields, additive, group.MulIn.At(additiveGroup, D, E)))
				b.Show(
					"whose degree is the sum of two zeros",
					ByArith(given, inZ.At(D), inZ.At(E), inZ.At(sum), inV, degrees.At(D, E)))
			}))
		negatives := a.Have(
			"the negative of a combination of degree zero has degree zero",
			"∀D:(A → int). D ∈ Z ⇒ V.neg(D) ∈ Z",
			Derive(func(b *Argument) {
				D := b.FixAs[Fun[A, Int]]("D")
				given := b.Assume()
				negative := b.TermAs[Fun[A, Int]]("V.neg(D)")
				opposite := b.Have(
					"a combination and its negative cancel",
					"V.neg(D) ∈ V.carrier ∧ V.add(V.neg(D), D) = V.zero",
					By(
						fields,
						additive,
						given,
						inZ.At(D),
						group.InvIn.At(additiveGroup, D),
						group.LeftInverseOn.At(additiveGroup, D)))
				b.Show(
					"its degree is minus the degree of D",
					ByArith(given, inZ.At(D), inZ.At(negative), opposite, zeroDegree, degrees.At(negative, D)))
			}))
		subgroup := a.Have(
			"so they form a subgroup of the combinations under addition",
			"subgroup(module_additive_group(V), Z)",
			BySets(inZ, fields, zeroIn, zeroDegree, sums, negatives, group.SubgroupDef.At(additiveGroup, Z)))
		a.Show(
			"over the integers a subgroup is a submodule",
			By(vDef, zDef, free, subgroup, IntSubgroupSubmodule.At(V, Z)))
	}),
})}

// PointDifferenceDegreeZero — the difference δ_p − δ_b of the generators at
// two points of T is an integer combination of degree zero on T: it lies in
// the free module, and it is 1 at p, −1 at b and zero elsewhere, so its
// coefficients sum to zero, or it vanishes where b = p.
var PointDifferenceDegreeZero = pointDifferenceDegreeZeroThm{family.Add(registry.ProofEntry{
	Name: "PointDifferenceDegreeZero",
	Key:  "prop_63e0dd987ed91cd3",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(A). ∀b p:A.",
		Hypotheses: []string{"b ∈ T", "p ∈ T"},
		Conclusion: "«difference»(p) ∈ free_module_record(int_ring, T).carrier ∧ " +
			"int_degree(«difference»(p)) = 0",
	}, func(a *Argument, T *Expr[Set[A]], b, p *Expr[A], base, point Fact) {
		ring := a.TermAs[RingOps[Int]]("int_ring")
		free := a.Have(
			"the integer combinations on T form a module over the integers",
			"module_on(int_ring, free_module_record(int_ring, T))",
			By(int_ring.CommRingOn, free_module.FreeModuleOn.At(ring, T)))
		additive := module.AddGroupOn.Read(free)
		generators := a.Have(
			"the generators at p and b lie in the free module",
			"delta_at(int_ring.zero, int_ring.one, p) ∈ free_module_record(int_ring, T).carrier ∧ "+
				"delta_at(int_ring.zero, int_ring.one, b) ∈ free_module_record(int_ring, T).carrier",
			By(
				base,
				point,
				free_module.FreeModuleRecordDef,
				free_module.DeltaAtIn.Read(int_ring.CommRingOn).At(T, p),
				free_module.DeltaAtIn.Read(int_ring.CommRingOn).At(T, b)))
		member := a.Have(
			"so does their difference",
			"«difference»(p) ∈ free_module_record(int_ring, T).carrier",
			By(
				generators,
				module_record.ModuleAdditiveGroupFields,
				group.InvIn.Read(additive).AsFact().At(
					a.TermAs[Fun[A, Int]]("delta_at(int_ring.zero, int_ring.one, b)")),
				group.MulIn.Read(additive).AsFact().At(
					a.TermAs[Fun[A, Int]]("delta_at(int_ring.zero, int_ring.one, p)"),
					a.TermAs[Fun[A, Int]](
						"free_module_record(int_ring, T).neg(delta_at(int_ring.zero, int_ring.one, b))"))))
		_, fDef := a.LetAs[Fun[A, Int]]("F", "«difference»(p)")
		values := a.Have(
			"read at a point y, F is 1 at p less 1 at b",
			"∀y:A. "+
				"    F(y) = COND(y = p, int_of_num(1), int_of_num(0)) + -COND(y = b, int_of_num(1), int_of_num(0))",
			Simp(
				Fwd(fDef),
				Fwd(free_module.FreeModulePointwise),
				Fwd(free_module.DeltaAtDef),
				Fwd(int_ring.IntRingDef)),
			Basic())
		degree := a.Have(
			"the coefficients of F sum to zero",
			"int_degree(F) = 0",
			Derive(func(c *Argument) {
				c.Cases(c.TermAs[Bool]("b = p"))
				c.When(
					"where b = p the two generators cancel and F is zero",
					func(d *Argument, same Fact) {
						vanishes := d.Have(
							"F vanishes everywhere",
							"∀y:A. F(y) = int_of_num(0)",
							d.ForEach(func(y *Expr[A]) Action { return ByArith(same, values.At(y)) }))
						empty := d.Have(
							"so its support is empty",
							"fun_support(int_of_num(0), F) = ∅",
							BySets(vanishes))
						d.Show(
							"and its degree is the sum over no point",
							By(empty, int_sum.IntDegreeDef, int_sum.IntSumClauses))
					})
				c.Otherwise(
					"otherwise F is 1 at p, −1 at b and zero elsewhere",
					func(d *Argument, apart Fact) {
						atPoints := d.Have(
							"F is 1 at p and −1 at b",
							"F(p) = int_of_num(1) ∧ F(b) = -int_of_num(1)",
							ByArith(apart, values.At(p), values.At(b)))
						elsewhere := d.Have(
							"and zero at every other point",
							"∀y:A. y ≠ p ∧ y ≠ b ⇒ F(y) = int_of_num(0)",
							Derive(func(e *Argument) {
								y := e.FixAs[A]("y")
								other := e.Assume()
								e.Show(
									"neither generator sits at y",
									ByArith(other, values.At(y)))
							}))
						nonzero := d.Have(
							"so F does not vanish at p or at b",
							"F(p) ≠ int_of_num(0) ∧ F(b) ≠ int_of_num(0)",
							ByArith(atPoints))
						support := d.Have(
							"and its support is {p, b}",
							"fun_support(int_of_num(0), F) = {p, b}",
							BySets(elsewhere, nonzero))
						sum := d.Have(
							"the degree is the sum of the two values",
							"int_degree(F) = F(p) + F(b)",
							By(
								apart,
								support,
								int_sum.IntDegreeDef,
								int_sum.IntSumClauses,
								finite_set.FiniteRules,
								int_ring.AddRightIdentity,
								set_basic.InSing,
								set_basic.NotInEmpty))
						d.Show(
							"which is 1 − 1",
							ByArith(sum, atPoints))
					})
			}))
		a.Show(
			"a combination of degree zero",
			By(fDef, member, degree))
	}),
})}

// degreeZeroExpansion — an integer combination D of the points of T whose
// coefficients sum to zero is the sum of its coefficients times the
// differences δ_q − δ_b from any base point b: D is the sum of its
// coefficients times the generators, and the same coefficients times the
// one generator at b sum to (Σ D)·δ_b, which is zero. The generator at b
// need not lie in the free module on T, so the sums are taken in the free
// module on all of A, whose operations are the same.
var degreeZeroExpansion = degreeZeroExpansionThm{family.Add(registry.ProofEntry{
	Name: "degreeZeroExpansion",
	Key:  "prop_b3b2a230daccf0a2",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(A). ∀b:A. ∀D:(A → int).",
		Hypotheses: []string{
			"D ∈ free_module_record(int_ring, T).carrier",
			"int_degree(D) = 0",
		},
		Conclusion: "module_sum(free_module_record(int_ring, T).add, " +
			"    free_module_record(int_ring, T).zero, " +
			"    fun_support(int_of_num(0), D), " +
			"    λq:A. free_module_record(int_ring, T).smul(D(q), «difference»(q))) = " +
			"D",
	}, func(a *Argument, T *Expr[Set[A]], b *Expr[A], D *Arrow[A, Int], member, degree Fact) {
		ring := a.TermAs[RingOps[Int]]("int_ring")
		everything := a.TermAs[Set[A]]("𝕌")
		G := a.TermAs[ModuleOps[Int, Fun[A, Int]]]("free_module_record(int_ring, 𝕌)")
		support := a.TermAs[Set[A]]("fun_support(int_of_num(0), D)")
		baseNegative := a.TermAs[Fun[A, Int]](
			"free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b))")
		whole := a.Have(
			"the free module on all of A is a module over the integers",
			"module_on(int_ring, free_module_record(int_ring, 𝕌⟨A:A⟩))",
			By(int_ring.CommRingOn, free_module.FreeModuleOn.At(ring, everything)))
		generators := a.Have(
			"it holds the generator at every point",
			"∀x:A. delta_at(int_ring.zero, int_ring.one, x) ∈ free_module_record(int_ring, 𝕌).carrier",
			a.ForEach(func(x *Expr[A]) Action {
				return By(
					set_basic.InUniv.At(x),
					free_module.FreeModuleRecordDef,
					free_module.DeltaAtIn.Read(int_ring.CommRingOn).At(everything, x))
			}))
		inWhole := a.Have(
			"and D, whose support lies in T",
			"D ∈ free_module_record(int_ring, 𝕌).carrier",
			BySets(member, free_module.FreeModuleRecordDef, function_module.FiniteSuppMember))
		finite := a.Have(
			"the support of D is finite",
			"finite(fun_support(int_of_num(0), D))",
			By(member, free_module.FreeModuleRecordDef, function_module.FiniteSuppMember))
		negativeIn := a.Have(
			"the negative of the generator at b lies in it",
			"free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b)) ∈ "+
				"free_module_record(int_ring, 𝕌).carrier",
			By(
				generators.At(b),
				module_record.ModuleAdditiveGroupFields,
				group.InvIn.Read(module.AddGroupOn.Read(whole))))
		expansion := a.Have(
			"D is the sum of its coefficients times the generators",
			"module_sum(free_module_record(int_ring, 𝕌).add, "+
				"    free_module_record(int_ring, 𝕌).zero, "+
				"    fun_support(int_of_num(0), D), "+
				"    λq:A. "+
				"        free_module_record(int_ring, 𝕌).smul(D(q), delta_at(int_ring.zero, int_ring.one, q))) = "+
				"D",
			By(
				member,
				free_module.FreeModuleRecordDef,
				free_module.FreeModuleExpand.Read(int_ring.CommRingOn).At(T, D)))
		termwise := a.Have(
			"each term splits into the term at the generator "+
				"and the term at the negative of the generator at b",
			"∀q:A. "+
				"    free_module_record(int_ring, 𝕌).smul(D(q), "+
				"        free_module_record(int_ring, 𝕌).add(delta_at(int_ring.zero, int_ring.one, q), "+
				"            free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b)))) = "+
				"    free_module_record(int_ring, 𝕌).add( "+
				"        free_module_record(int_ring, 𝕌).smul(D(q), delta_at(int_ring.zero, int_ring.one, q)), "+
				"        free_module_record(int_ring, 𝕌).smul(D(q), "+
				"            free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b))))",
			Derive(func(c *Argument) {
				q := c.FixAs[A]("q")
				generator := c.TermAs[Fun[A, Int]]("delta_at(int_ring.zero, int_ring.one, q)")
				c.Show(
					"scaling distributes over the sum",
					By(
						whole,
						generators.At(q),
						negativeIn,
						int_ring.IntegerRingCarrierUniversal.At(D.Apply(q)),
						module.SmulAddLeft.At(ring, G, D.Apply(q), generator, baseNegative)))
			}))
		termsIn := a.Have(
			"both kinds of term lie in it",
			"∀q:A. "+
				"    free_module_record(int_ring, 𝕌).smul(D(q), delta_at(int_ring.zero, int_ring.one, q)) ∈ "+
				"    free_module_record(int_ring, 𝕌).carrier ∧ "+
				"    free_module_record(int_ring, 𝕌).smul(D(q), "+
				"        free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b))) ∈ "+
				"    free_module_record(int_ring, 𝕌).carrier",
			Derive(func(c *Argument) {
				q := c.FixAs[A]("q")
				generator := c.TermAs[Fun[A, Int]]("delta_at(int_ring.zero, int_ring.one, q)")
				c.Show(
					"a multiple of a member is a member",
					By(
						whole,
						generators.At(q),
						negativeIn,
						int_ring.IntegerRingCarrierUniversal.At(D.Apply(q)),
						module.SmulIn.At(ring, G, D.Apply(q), generator),
						module.SmulIn.At(ring, G, D.Apply(q), baseNegative)))
			}))
		atGenerators := a.TermAs[Fun[A, Fun[A, Int]]](
			"λq:A. free_module_record(int_ring, 𝕌).smul(D(q), delta_at(int_ring.zero, int_ring.one, q))")
		atBase := a.TermAs[Fun[A, Fun[A, Int]]](
			"λq:A. " +
				"    free_module_record(int_ring, 𝕌).smul(D(q), " +
				"        free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b)))")
		split := a.Have(
			"so the sum splits into the sum at the generators "+
				"and the sum at the negative of the generator at b",
			"module_sum(free_module_record(int_ring, 𝕌).add, "+
				"    free_module_record(int_ring, 𝕌).zero, "+
				"    fun_support(int_of_num(0), D), "+
				"    λq:A. "+
				"        free_module_record(int_ring, 𝕌).smul(D(q), "+
				"            free_module_record(int_ring, 𝕌).add(delta_at(int_ring.zero, int_ring.one, q), "+
				"                free_module_record(int_ring, 𝕌).neg( "+
				"                    delta_at(int_ring.zero, int_ring.one, b))))) = "+
				"free_module_record(int_ring, 𝕌).add(module_sum(free_module_record(int_ring, 𝕌).add, "+
				"        free_module_record(int_ring, 𝕌).zero, "+
				"        fun_support(int_of_num(0), D), "+
				"        λq:A. "+
				"            free_module_record(int_ring, 𝕌).smul(D(q), "+
				"                delta_at(int_ring.zero, int_ring.one, q))), "+
				"    module_sum(free_module_record(int_ring, 𝕌).add, "+
				"        free_module_record(int_ring, 𝕌).zero, "+
				"        fun_support(int_of_num(0), D), "+
				"        λq:A. "+
				"            free_module_record(int_ring, 𝕌).smul(D(q), "+
				"                free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b)))))",
			Simp(Fwd(termwise)),
			By(
				whole,
				finite,
				termsIn,
				free_module.FreeModuleRecordDef,
				finite_sum.ModuleSumAdd.Read(module.AddMonoidOn.Read(whole)).At(
					support, atGenerators, atBase)))
		vanishes := a.Have(
			"the sum at b is (Σ D)·(−δ_b), and the coefficients of D sum to zero",
			"module_sum(free_module_record(int_ring, 𝕌).add, "+
				"    free_module_record(int_ring, 𝕌).zero, "+
				"    fun_support(int_of_num(0), D), "+
				"    λq:A. "+
				"        free_module_record(int_ring, 𝕌).smul(D(q), "+
				"            free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b)))) = "+
				"free_module_record(int_ring, 𝕌).zero",
			By(
				finite,
				degree,
				negativeIn,
				whole,
				int_ring.IntegerRingCarrierUniversal,
				int_sum.IntDegreeDef,
				int_sum.IntModuleSum.At(D, support),
				module.ZeroSmul.At(ring, G, baseNegative),
				module.ModuleSumSmulRight.At(ring, G, support, D, baseNegative)))
		a.Show(
			"the free module on T has these operations, and D plus zero is D",
			By(
				split,
				expansion,
				vanishes,
				inWhole,
				free_module.FreeModuleRecordDef,
				comm_monoid.RightIdentityOn.Read(module.AddMonoidOn.Read(whole)).AsFact().At(D)))
	}),
})}

// exceptionalDifference — under a submodule N of the free module on T that
// holds the difference δ_q − δ_b at every ordinary point q, outside E, the
// difference at a point p lies in N once N holds l times it and a relation
// W of degree zero whose coefficient at p is −(l·k + 1) and which vanishes
// at the other points of E. Expanded in the differences, W is W(p) times the
// difference at p plus the sum V of the terms at the other points of its
// support, which are ordinary; so W(p) times the difference at p is W − V,
// in N, and adding k times l times the difference gives −1 times it.
var exceptionalDifference = exceptionalDifferenceThm{family.Add(registry.ProofEntry{
	Name: "exceptionalDifference",
	Key:  "prop_86093a8fec738232",
	Build: family.Theorem(Statement{
		Binders: "∀T E:set(A). ∀b:A. ∀N:set(A → int). ∀l:num. ∀p:A. ∀k:num. ∀W:(A → int).",
		Hypotheses: []string{
			"submodule(int_ring, free_module_record(int_ring, T), N)",
			"∀q:A. q ∈ T ∧ q ∉ E ⇒ «difference»(q) ∈ N",
			"free_module_record(int_ring, T).smul(int_of_num(l), «difference»(p)) ∈ N",
			"W ∈ N",
			"int_degree(W) = 0",
			"W(p) = -int_of_num(l * k + 1)",
			"∀q:A. q ∈ E ∧ q ≠ p ⇒ W(q) = 0",
		},
		Conclusion: "«difference»(p) ∈ N",
	}, func(
		a *Argument,
		T, E *Expr[Set[A]],
		b *Expr[A],
		N *Expr[Set[Fun[A, Int]]],
		l *Expr[Nat],
		p *Expr[A],
		k *Expr[Nat],
		W *Arrow[A, Int],
		sub, ordinary, multiple, inN, degree, coefficient, vanishing Fact,
	) {
		ring := a.TermAs[RingOps[Int]]("int_ring")
		everything := a.TermAs[Set[A]]("𝕌")
		F := a.TermAs[ModuleOps[Int, Fun[A, Int]]]("free_module_record(int_ring, T)")
		G := a.TermAs[ModuleOps[Int, Fun[A, Int]]]("free_module_record(int_ring, 𝕌)")
		support := a.TermAs[Set[A]]("fun_support(int_of_num(0), W)")
		member := a.Have(
			"W lies in the free module on T",
			"W ∈ free_module_record(int_ring, T).carrier",
			BySets(inN, sub, submodule.SubmoduleSubset.At(ring, F, N)))
		nonzero := a.Have(
			"its coefficient at p, −(l·k + 1), is not zero",
			"W(p) ≠ 0",
			ByArith(coefficient))
		atP := a.Have(
			"so p lies in its support",
			"p ∈ fun_support(int_of_num(0), W)",
			BySets(nonzero))
		supported := a.Have(
			"its support is finite and lies in T",
			"finite(fun_support(int_of_num(0), W)) ∧ fun_support(int_of_num(0), W) ⊆ T",
			By(member, free_module.FreeModuleRecordDef, function_module.FiniteSuppMember))
		others := a.Have(
			"the other points of its support are ordinary, W vanishing at the other points of E",
			"∀q:A. q ∈ delete(fun_support(int_of_num(0), W), p) ⇒ q ∈ T ∧ q ∉ E",
			BySets(vanishing, supported))
		terms := a.Have(
			"so the terms at those points lie in N",
			Statement{
				Binders: "∀q:A.",
				Hypotheses: []string{
					"q ∈ delete(fun_support(int_of_num(0), W), p)",
				},
				Conclusion: "free_module_record(int_ring, T).smul(W(q), «difference»(q)) ∈ N",
			},
			Derive(func(c *Argument) {
				q := c.FixAs[A]("q")
				other := c.Assume()
				c.Show(
					"N holds the difference at an ordinary point and its integer multiples",
					By(
						other,
						others.At(q),
						ordinary.At(q),
						sub,
						int_ring.IntegerRingCarrierUniversal.At(W.Apply(q)),
						submodule.SubmoduleSmul.At(ring, F, N, W.Apply(q), c.TermAs[Fun[A, Int]]("«difference»(q)"))))
			}))
		rest := a.TermAs[Set[A]]("delete(fun_support(int_of_num(0), W), p)")
		scaled := a.TermAs[Fun[A, Fun[A, Int]]](
			"λq:A. free_module_record(int_ring, T).smul(W(q), «difference»(q))")
		whole := a.Have(
			"the free module on all of A, where the generator at b lies, is a module over the integers",
			"module_on(int_ring, free_module_record(int_ring, 𝕌⟨A:A⟩))",
			By(int_ring.CommRingOn, free_module.FreeModuleOn.At(ring, everything)))
		wholeTerms := a.Have(
			"each term of the expansion of W lies in it",
			"∀q:A. "+
				"    free_module_record(int_ring, 𝕌).smul(W(q), "+
				"        free_module_record(int_ring, 𝕌).add(delta_at(int_ring.zero, int_ring.one, q), "+
				"            free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b)))) ∈ "+
				"    free_module_record(int_ring, 𝕌).carrier",
			Derive(func(c *Argument) {
				q := c.FixAs[A]("q")
				generator := c.TermAs[Fun[A, Int]]("delta_at(int_ring.zero, int_ring.one, q)")
				base := c.TermAs[Fun[A, Int]]("delta_at(int_ring.zero, int_ring.one, b)")
				negative := c.TermAs[Fun[A, Int]](
					"free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b))")
				difference := c.TermAs[Fun[A, Int]](
					"free_module_record(int_ring, 𝕌).add(delta_at(int_ring.zero, int_ring.one, q), " +
						"    free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b)))")
				c.Show(
					"the generators, their negatives, sums and multiples lie in it",
					By(
						whole,
						set_basic.InUniv.At(q),
						set_basic.InUniv.At(b),
						free_module.FreeModuleRecordDef,
						free_module.DeltaAtIn.Read(int_ring.CommRingOn).At(everything, q),
						free_module.DeltaAtIn.Read(int_ring.CommRingOn).At(everything, b),
						module_record.ModuleAdditiveGroupFields,
						group.InvIn.Read(module.AddGroupOn.Read(whole)).AsFact().At(base),
						group.MulIn.Read(module.AddGroupOn.Read(whole)).AsFact().At(generator, negative),
						int_ring.IntegerRingCarrierUniversal.At(W.Apply(q)),
						module.SmulIn.At(ring, G, W.Apply(q), difference)))
			}))
		inWhole := a.TermAs[Fun[A, Fun[A, Int]]](
			"λq:A. " +
				"    free_module_record(int_ring, 𝕌).smul(W(q), " +
				"        free_module_record(int_ring, 𝕌).add(delta_at(int_ring.zero, int_ring.one, q), " +
				"            free_module_record(int_ring, 𝕌).neg(delta_at(int_ring.zero, int_ring.one, b))))")
		split := a.Have(
			"W is W(p) times the difference at p plus the terms at the other points of its support",
			"free_module_record(int_ring, T).add( "+
				"    free_module_record(int_ring, T).smul(W(p), «difference»(p)), "+
				"    module_sum(free_module_record(int_ring, T).add, "+
				"        free_module_record(int_ring, T).zero, "+
				"        delete(fun_support(int_of_num(0), W), p), "+
				"        λq:A. free_module_record(int_ring, T).smul(W(q), «difference»(q)))) = "+
				"W",
			By(
				member,
				degree,
				degreeZeroExpansion.At(T, b, W),
				whole,
				wholeTerms,
				atP,
				free_module.FreeModuleRecordDef,
				function_module.FiniteSuppMember,
				finite_sum.ModuleSumDelete.Read(module.AddMonoidOn.Read(whole)).At(support, p, inWhole)))
		freeModule := a.Have(
			"the free module on T is a module over the integers",
			"module_on(int_ring, free_module_record(int_ring, T))",
			By(int_ring.CommRingOn, free_module.FreeModuleOn.At(ring, T)))
		finiteRest := a.Have(
			"the other points of the support are finitely many",
			"finite(delete(fun_support(int_of_num(0), W), p))",
			By(supported, finite_set.FiniteDelete.At(support, p)))
		restIn := a.Have(
			"so their sum lies in N",
			"module_sum(free_module_record(int_ring, T).add, "+
				"    free_module_record(int_ring, T).zero, "+
				"    delete(fun_support(int_of_num(0), W), p), "+
				"    λq:A. free_module_record(int_ring, T).smul(W(q), «difference»(q))) ∈ "+
				"N",
			By(freeModule, sub, finiteRest, terms, submodule.SubmoduleModuleSum.At(ring, F, N, rest, scaled)))
		V, _ := a.LetAs[Fun[A, Int]](
			"V",
			"module_sum(free_module_record(int_ring, T).add, "+
				"    free_module_record(int_ring, T).zero, "+
				"    delete(fun_support(int_of_num(0), W), p), "+
				"    λq:A. free_module_record(int_ring, T).smul(W(q), «difference»(q)))")
		identity := a.Have(
			"read at each point, the difference at p is V − W − k·(l·(δ_p − δ_b)), W(p) being −(l·k + 1)",
			"«difference»(p) = "+
				"free_module_record(int_ring, T).add( "+
				"    free_module_record(int_ring, T).add(V, free_module_record(int_ring, T).neg(W)), "+
				"    free_module_record(int_ring, T).neg(free_module_record(int_ring, T).smul(int_of_num(k), "+
				"            free_module_record(int_ring, T).smul(int_of_num(l), «difference»(p)))))",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[A]("x")
				atX := c.Have(
					"the split read at x",
					"W(p) * "+
						"(delta_at(int_of_num(0), int_of_num(1), p, x) + "+
						"    -delta_at(int_of_num(0), int_of_num(1), b, x)) + "+
						"V(x) = "+
						"W(x)",
					By(
						Normalized,
						c.Simplified(
							split,
							Fwd(free_module.FreeModuleRecordDef),
							Fwd(function_module.FunAddDef),
							Fwd(function_module.FunNegDef),
							Fwd(function_module.FunSmulDef))))
				c.Show(
					"the coefficients −(l·k + 1) and k·l add to −1",
					Simp(
						Fwd(free_module.FreeModuleRecordDef),
						Fwd(function_module.FunAddDef),
						Fwd(function_module.FunNegDef),
						Fwd(function_module.FunSmulDef)),
					ByArith(
						atX,
						Scaled(
							c.TermAs[Int](
								"delta_at(int_of_num(0), int_of_num(1), p, x) + -delta_at(int_of_num(0), int_of_num(1), b, x)"),
							coefficient)))
			}))
		smaller := a.TermAs[Fun[A, Int]](
			"free_module_record(int_ring, T).add(V, free_module_record(int_ring, T).neg(W))")
		multiples := a.TermAs[Fun[A, Int]](
			"free_module_record(int_ring, T).smul(int_of_num(k), " +
				"    free_module_record(int_ring, T).smul(int_of_num(l), «difference»(p)))")
		a.Show(
			"V, W and l times the difference at p lie in N",
			By(
				identity,
				restIn,
				inN,
				multiple,
				sub,
				int_ring.IntegerRingCarrierUniversal,
				submodule.SubmoduleSub.At(ring, F, N, V, W),
				submodule.SubmoduleSmul.At(
					ring,
					F,
					N,
					a.TermAs[Int]("int_of_num(k)"),
					a.TermAs[Fun[A, Int]]("free_module_record(int_ring, T).smul(int_of_num(l), «difference»(p))")),
				submodule.SubmoduleSub.At(ring, F, N, smaller, multiples)))
	}),
})}

// DegreeZeroSubmodule — a submodule N of the free module on T over the
// integers holds every combination of degree zero once it holds the
// difference δ_p − δ_b from a base point b at every ordinary point p, outside
// an exceptional set E, and at each exceptional point p it holds l times
// that difference and a relation of degree zero whose coefficient at p is
// −(l·k + 1) and which vanishes at the other exceptional points. The
// relations put the difference at each exceptional point in N, so N holds
// the difference at every point of T; a combination of degree zero is the
// sum of its coefficients times the differences, each in N.
var DegreeZeroSubmodule = degreeZeroSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "DegreeZeroSubmodule",
	Key:  "prop_42935c9bf07a42e6",
	Build: family.Theorem(Statement{
		Binders: "∀T E:set(A). ∀b:A. ∀N:set(A → int). ∀l:num. ∀D:(A → int).",
		Hypotheses: []string{
			"submodule(int_ring, free_module_record(int_ring, T), N)",
			"∀p:A. p ∈ T ∧ p ∉ E ⇒ «difference»(p) ∈ N",
			"∀p:A. " +
				"    p ∈ E ⇒ " +
				"    free_module_record(int_ring, T).smul(int_of_num(l), «difference»(p)) ∈ N ∧ " +
				"    (∃k:num. ∃W:(A → int). " +
				"        W ∈ N ∧ " +
				"        int_degree(W) = 0 ∧ " +
				"        W(p) = -int_of_num(l * k + 1) ∧ " +
				"        (∀q:A. q ∈ E ∧ q ≠ p ⇒ W(q) = 0))",
			"D ∈ free_module_record(int_ring, T).carrier",
			"int_degree(D) = 0",
		},
		Conclusion: "D ∈ N",
	}, func(
		a *Argument,
		T, E *Expr[Set[A]],
		b *Expr[A],
		N *Expr[Set[Fun[A, Int]]],
		l *Expr[Nat],
		D *Arrow[A, Int],
		sub, ordinary, exceptional, member, degree Fact,
	) {
		ring := a.TermAs[RingOps[Int]]("int_ring")
		F := a.TermAs[ModuleOps[Int, Fun[A, Int]]]("free_module_record(int_ring, T)")
		differences := a.Have(
			"N holds the difference at every point of T",
			"∀p:A. p ∈ T ⇒ «difference»(p) ∈ N",
			Derive(func(c *Argument) {
				p := c.FixAs[A]("p")
				inT := c.Assume()
				c.Cases(c.TermAs[Bool]("p ∈ E"))
				c.When(
					"at an exceptional point, by its two relations",
					func(d *Argument, inE Fact) {
						relations := d.Conjuncts(
							GroupPremises(inE, exceptional.At(p)),
							"l times the difference at p lies in N",
							"and a relation of degree zero with coefficient −(l·k + 1) at p")
						k, W, relation := d.Unpack2As[Nat, Fun[A, Int]](relations[1], "k", "W")
						d.Show(
							"the relation puts the difference at p in N",
							By(sub, ordinary, relations[0], relation, exceptionalDifference.At(T, E, b, N, l, p, k, W)))
					})
				c.Otherwise(
					"at an ordinary point it is given",
					func(d *Argument, notE Fact) {
						d.Show(
							"the given difference",
							By(inT, notE, ordinary.At(p)))
					})
			}))
		support := a.TermAs[Set[A]]("fun_support(int_of_num(0), D)")
		supported := a.Have(
			"the support of D is finite and lies in T",
			"finite(fun_support(int_of_num(0), D)) ∧ fun_support(int_of_num(0), D) ⊆ T",
			By(member, free_module.FreeModuleRecordDef, function_module.FiniteSuppMember))
		terms := a.Have(
			"so N holds each term of D's expansion in the differences",
			Statement{
				Binders: "∀q:A.",
				Hypotheses: []string{
					"q ∈ fun_support(int_of_num(0), D)",
				},
				Conclusion: "free_module_record(int_ring, T).smul(D(q), «difference»(q)) ∈ N",
			},
			Derive(func(c *Argument) {
				q := c.FixAs[A]("q")
				inSupport := c.Assume()
				inT := c.Have(
					"q lies in T",
					"q ∈ T",
					BySets(inSupport, supported))
				c.Show(
					"an integer multiple of the difference at a point of T",
					By(
						inT,
						differences.At(q),
						sub,
						int_ring.IntegerRingCarrierUniversal.At(D.Apply(q)),
						submodule.SubmoduleSmul.At(ring, F, N, D.Apply(q), c.TermAs[Fun[A, Int]]("«difference»(q)"))))
			}))
		freeModule := a.Have(
			"the free module on T is a module over the integers",
			"module_on(int_ring, free_module_record(int_ring, T))",
			By(int_ring.CommRingOn, free_module.FreeModuleOn.At(ring, T)))
		a.Show(
			"D is the sum of these terms",
			By(
				member,
				degree,
				degreeZeroExpansion.At(T, b, D),
				freeModule,
				sub,
				supported,
				terms,
				submodule.SubmoduleModuleSum.At(
					ring,
					F,
					N,
					support,
					a.TermAs[Fun[A, Fun[A, Int]]](
						"λq:A. free_module_record(int_ring, T).smul(D(q), «difference»(q))"))))
	}),
})}
