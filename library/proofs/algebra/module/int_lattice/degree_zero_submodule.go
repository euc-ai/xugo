// degree_zero_submodule.go — the integer combinations of degree zero on a
// set of points: each is a sum of multiples of the differences from a base
// point, and a submodule holding enough differences and relations holds
// them all.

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
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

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
			By(int_real_lift.CommRingOn, free_module.FreeModuleOn.At(ring, everything)))
		generators := a.Have(
			"it holds the generator at every point",
			"∀x:A. delta_at(int_ring.zero, int_ring.one, x) ∈ free_module_record(int_ring, 𝕌).carrier",
			a.ForEach(func(x *Expr[A]) Action {
				return By(
					set_basic.InUniv.At(x),
					free_module.FreeModuleRecordDef,
					free_module.DeltaAtIn.Read(int_real_lift.CommRingOn).At(everything, x))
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
				free_module.FreeModuleExpand.Read(int_real_lift.CommRingOn).At(T, D)))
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
						int_real_lift.IntegerRingCarrierUniversal.At(D.Apply(q)),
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
						int_real_lift.IntegerRingCarrierUniversal.At(D.Apply(q)),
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
				int_real_lift.IntegerRingCarrierUniversal,
				int_sum.IntDegreeDef,
				int_sum.IntSumDef,
				finite_sum.ModuleSumIteratedOp.Read(int_real_lift.AddMonoid).At(support, D),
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
						int_real_lift.IntegerRingCarrierUniversal.At(W.Apply(q)),
						submodule.SubmoduleSmul.At(ring, F, N, W.Apply(q), c.TermAs[Fun[A, Int]]("«difference»(q)"))))
			}))
		rest := a.TermAs[Set[A]]("delete(fun_support(int_of_num(0), W), p)")
		scaled := a.TermAs[Fun[A, Fun[A, Int]]](
			"λq:A. free_module_record(int_ring, T).smul(W(q), «difference»(q))")
		whole := a.Have(
			"the free module on all of A, where the generator at b lies, is a module over the integers",
			"module_on(int_ring, free_module_record(int_ring, 𝕌⟨A:A⟩))",
			By(int_real_lift.CommRingOn, free_module.FreeModuleOn.At(ring, everything)))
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
						free_module.DeltaAtIn.Read(int_real_lift.CommRingOn).At(everything, q),
						free_module.DeltaAtIn.Read(int_real_lift.CommRingOn).At(everything, b),
						module_record.ModuleAdditiveGroupFields,
						group.InvIn.Read(module.AddGroupOn.Read(whole)).AsFact().At(base),
						group.MulIn.Read(module.AddGroupOn.Read(whole)).AsFact().At(generator, negative),
						int_real_lift.IntegerRingCarrierUniversal.At(W.Apply(q)),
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
			By(int_real_lift.CommRingOn, free_module.FreeModuleOn.At(ring, T)))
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
				int_real_lift.IntegerRingCarrierUniversal,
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
						int_real_lift.IntegerRingCarrierUniversal.At(D.Apply(q)),
						submodule.SubmoduleSmul.At(ring, F, N, D.Apply(q), c.TermAs[Fun[A, Int]]("«difference»(q)"))))
			}))
		freeModule := a.Have(
			"the free module on T is a module over the integers",
			"module_on(int_ring, free_module_record(int_ring, T))",
			By(int_real_lift.CommRingOn, free_module.FreeModuleOn.At(ring, T)))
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
