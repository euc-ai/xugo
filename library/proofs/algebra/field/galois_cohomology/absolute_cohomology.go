// absolute_cohomology.go — the cochains of the Galois group of the separable
// closure that are seen at a finite Galois level: they form a cochain complex,
// and its cohomology vanishes in a degree when every finite level's does. At a
// level L the quotient by the automorphisms fixing L acts on the part of the
// module fixed above L, and a cochain seen at L is inflated from that quotient.

package galois_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/inflation_restriction"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// LevelQuotientModule — at a finite Galois level L, the quotient of the Galois
// group of the separable closure by the automorphisms fixing L acts on the part
// of a module fixed above L, which sits in the module linearly; the projection
// onto the quotient is a homomorphism onto it, and the group acts on the fixed
// part through it. The automorphisms fixing L are a normal subgroup, and this is
// group_cohomology's quotient by a normal subgroup acting on its invariants.
var LevelQuotientModule = levelQuotientModuleThm{family.Add(registry.ProofEntry{
	Name: "LevelQuotientModule",
	Key:  "prop_a46ecb1aaec5a886",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"subfield(M, L)",
			"K ⊆ L",
			"galois_over(M, K, L)",
			"group_module(R, «G», N, act)",
		},
		Conclusion: "group_module(R, «quotient», «fixedPart», coset_action(act)) ∧ " +
			"group_homomorphism(«G», «quotient», coset_map(«G».mul, «H»)) ∧ " +
			"image(coset_map(«G».mul, «H»), «G».carrier) = «quotient».carrier ∧ " +
			"module_homomorphism(R, «fixedPart», N, λx:B. x) ∧ " +
			"(∀g:permutation(A). ∀x:B. " +
			"    g ∈ «G».carrier ∧ x ∈ «fixedPart».carrier ⇒ " +
			"    act(g, x) = coset_action(act, coset_map(«G».mul, «H», g), x))",
		Abbrev: Abbrev{
			{Name: "H", Text: "field_automorphisms(M, L, separable_closure(M, K))"},
			{Name: "quotient", Text: "quotient_group(«G», «H»)"},
			{Name: "fixedPart", Text: "restrict_module(N, " +
				"    group_invariants(restrict_group(«G», «H»), N.carrier, act))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, L *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		given Fact,
	) {
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		H := a.TermAs[Set[Permutation[A]]]("«H»")
		X := a.TermAs[Set[B]]("N.carrier")
		hypotheses := a.Conjuncts(
			given,
			"M is algebraically closed",
			"K is a subfield",
			"L is a subfield",
			"L contains K",
			"L is Galois over K",
			"the Galois group acts on N")
		acts := hypotheses[5]
		normal := a.Conjuncts(
			GroupPremises(
				hypotheses[0],
				hypotheses[1],
				hypotheses[2],
				hypotheses[3],
				hypotheses[4],
				separable_closure.FiniteLevelQuotient.Read(M).At(K, L)),
			"H is normal",
			"the quotient is Gal(L/K)",
			"cosets are read on L")[0]
		groupOn := a.Have(
			"the Galois group of S over K is a group",
			"group_on(«G»)",
			By(field_automorphism.GaloisGroupOn.Read(M).At(K, S)))
		subgroup := a.Have(
			"H is a subgroup",
			"subgroup(«G», «H»)",
			By(normal, group.NormalSubgroupSubgroup.At(G, H)))
		quotientModule := a.Have(
			"the quotient acts on the invariants of H",
			"group_module(R, «quotient», «fixedPart», coset_action(act))",
			By(acts, normal, group_module.QuotientInvariantsModule.At(R, G, N, act, H)))
		projection := a.Have(
			"the projection onto the quotient is a homomorphism onto it",
			"group_homomorphism(«G», «quotient», coset_map(«G».mul, «H»)) ∧ "+
				"image(coset_map(«G».mul, «H»), «G».carrier) = «quotient».carrier",
			By(normal, quotient_group.QuotientProjectionOn.Read(groupOn).At(H)))
		records := a.Have(
			"the fixed part has the operations of N on the invariants",
			"«fixedPart».carrier = group_invariants(restrict_group(«G», «H»), N.carrier, act) ∧ "+
				"«fixedPart».add = N.add ∧ "+
				"«fixedPart».smul = N.smul",
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModSmulDef)),
			Basic())
		invariants := a.Have(
			"an invariant is a member of N fixed by every automorphism in H",
			"∀x:B. "+
				"    x ∈ group_invariants(restrict_group(«G», «H»), N.carrier, act) ⇔ "+
				"    x ∈ N.carrier ∧ (∀h:permutation(A). h ∈ «H» ⇒ act(h, x) = x)",
			Simp(Fwd(group_module.GroupInvariantsDef), Fwd(group.RestrictGroupDef), Fwd(group.GroupCarrierDef)),
			BySets())
		inclusion := a.Have(
			"the fixed part lies in N with its operations",
			"module_homomorphism(R, «fixedPart», N, λx:B. x)",
			Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
			By(
				group_module.GroupModuleModule.Read(quotientModule),
				group_module.GroupModuleModule.Read(acts),
				records,
				invariants))
		action := group_module.GroupModuleAction.Read(acts)
		through := a.Have(
			"an automorphism acts on the fixed part as its coset does",
			Statement{
				Binders:    "∀g:permutation(A). ∀x:B.",
				Hypotheses: []string{"g ∈ «G».carrier", "x ∈ «fixedPart».carrier"},
				Conclusion: "act(g, x) = coset_action(act, coset_map(«G».mul, «H», g), x)",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[Permutation[A]]("g")
				x := b.FixAs[B]("x")
				b.Show(
					"a coset acts on an invariant of H through any representative",
					By(
						b.Assume(),
						action,
						subgroup,
						module_record.RestrictModuleFields,
						group_module.CosetActionOnRepresentative.At(G, X, act, H, g, x)))
			}))
		a.Show(
			"the quotient acts on the fixed part, through which the Galois group acts",
			By(quotientModule, projection, inclusion, through))
	}),
})}

// seenAtLevelFactors — a cochain seen at a finite Galois level L takes its
// values in the part of the module fixed above L and depends only on the
// cosets of its arguments modulo the automorphisms fixing L.
var seenAtLevelFactors = seenAtLevelFactorsThm{family.Add(registry.ProofEntry{
	Name: "seenAtLevelFactors",
	Key:  "prop_30baa0150b2d2501",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L:set(A). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num. " +
			"∀c:((num → permutation(A)) → B).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"subfield(M, L)",
			"K ⊆ L",
			"galois_over(M, K, L)",
			"c ∈ fun_module(N.zero, N.carrier, group_tuples(«G», n))",
			"seen_at_level(M, K, L, act, n, c)",
		},
		Conclusion: "c ∈ fun_module(«fixedPart».zero, «fixedPart».carrier, group_tuples(«G», n)) ∧ " +
			"(∀t u:(num → permutation(A)). " +
			"    t ∈ group_tuples(«G», n) ∧ " +
			"    u ∈ group_tuples(«G», n) ∧ " +
			"    (∀j:num. coset_map(«G».mul, «H», t(j)) = coset_map(«G».mul, «H», u(j))) ⇒ " +
			"    c(t) = c(u))",
		Abbrev: Abbrev{
			{Name: "H", Text: "field_automorphisms(M, L, separable_closure(M, K))"},
			{Name: "fixedPart", Text: "restrict_module(N, " +
				"    group_invariants(restrict_group(«G», «H»), N.carrier, act))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, L *Expr[Set[A]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		n *Expr[Nat],
		c *Expr[Fun[Fun[Nat, Permutation[A]], B]],
		given Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		ambient := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		hypotheses := a.Conjuncts(
			given,
			"M is algebraically closed",
			"K is a subfield",
			"L is a subfield",
			"L contains K",
			"L is Galois over K",
			"c is a cochain with values in N",
			"c is seen at L")
		cochain, seen := hypotheses[5], hypotheses[6]
		cosets := a.Conjuncts(
			GroupPremises(
				M,
				hypotheses[0],
				hypotheses[1],
				hypotheses[2],
				hypotheses[3],
				hypotheses[4],
				At(separable_closure.FiniteLevelQuotient, ambient, K, L)),
			"H is normal",
			"the quotient is Gal(L/K)",
			"cosets are read on L")
		level := a.Conjuncts(
			a.Unfolded(seen, SeenAtLevelDef),
			"c depends only on restrictions to L",
			"the values of c are fixed above L")
		values := a.Have(
			"c takes values in N and is zero off the tuples",
			"(∀t:(num → permutation(A)). c(t) ∈ N.carrier) ∧ "+
				"(∀t:(num → permutation(A)). t ∉ group_tuples(«G», n) ⇒ c(t) = N.zero)",
			BySets(a.Unfolded(cochain, function_module.FunModuleDef)))
		invariants := a.Have(
			"an invariant is a member of N fixed by every automorphism in H",
			"∀x:B. "+
				"    x ∈ group_invariants(restrict_group(«G», «H»), N.carrier, act) ⇔ "+
				"    x ∈ N.carrier ∧ (∀h:permutation(A). h ∈ «H» ⇒ act(h, x) = x)",
			Simp(Fwd(group_module.GroupInvariantsDef), Fwd(group.RestrictGroupDef), Fwd(group.GroupCarrierDef)),
			BySets())
		fixedValues := a.Have(
			"c takes its values in the fixed part",
			"c ∈ fun_module(«fixedPart».zero, «fixedPart».carrier, group_tuples(«G», n))",
			Simp(Fwd(function_module.FunModuleDef)),
			BySets(values, invariants, level[1]))
		groupOn := a.Have(
			"the Galois group of S over K is a group",
			"group_on(«G»)",
			By(field_automorphism.GaloisGroupOn.Read(M).At(K, S)))
		components := a.Have(
			"every coordinate of a tuple lies in the Galois group",
			"∀t:(num → permutation(A)). ∀j:num. t ∈ group_tuples(«G», n) ⇒ t(j) ∈ «G».carrier",
			Derive(func(b *Argument) {
				b.FixAs[Tuple]("t")
				j := b.FixAs[Nat]("j")
				inTuples := b.Assume()
				b.Show(
					"the active coordinates lie in the group and the others are its identity",
					BySets(
						inTuples,
						group_cohomology.GroupTuplesDef.At(G, n),
						group.OneIn.Read(groupOn),
						nat_order.NotLessThan.At(j, n)))
			}))
		factors := a.Have(
			"c depends only on the cosets of its arguments",
			Statement{
				Binders: "∀t u:(num → permutation(A)).",
				Hypotheses: []string{
					"t ∈ group_tuples(«G», n)",
					"u ∈ group_tuples(«G», n)",
					"∀j:num. coset_map(«G».mul, «H», t(j)) = coset_map(«G».mul, «H», u(j))",
				},
				Conclusion: "c(t) = c(u)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Tuple]("t")
				u := b.FixAs[Tuple]("u")
				data := b.Assume()
				agree := b.Have(
					"t and u agree on L in every coordinate",
					"∀j:num. ∀x:A. x ∈ L ⇒ permutation_map(t(j), x) = permutation_map(u(j), x)",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						e.FixAs[A]("x")
						inL := e.Assume()
						tj := e.TermAs[Permutation[A]]("t(j)")
						uj := e.TermAs[Permutation[A]]("u(j)")
						members := e.Have(
							"both coordinates lie in the Galois group",
							"t(j) ∈ «G».carrier ∧ u(j) ∈ «G».carrier",
							By(data, components.At(t, j), components.At(u, j)))
						sameCoset := e.Have(
							"the two coordinates lie in one coset",
							"left_coset(«G».mul, t(j), «H») = left_coset(«G».mul, u(j), «H»)",
							By(data, group.CosetMapDef))
						e.Show(
							"one coset means agreement on L",
							By(members, sameCoset, inL, cosets[2].At(tj, uj)))
					}))
				b.Show(
					"c depends only on restrictions to L",
					By(data, agree, level[0]))
			}))
		a.Show(
			"c is a cochain with values in the fixed part that factors through the cosets",
			By(fixedValues, factors))
	}),
})}

// inflationSeenAtLevel — a cochain inflated from the quotient by the
// automorphisms fixing a finite Galois level L, with values in the part fixed
// above L, is seen at L.
var inflationSeenAtLevel = inflationSeenAtLevelThm{family.Add(registry.ProofEntry{
	Name: "inflationSeenAtLevel",
	Key:  "prop_7917fea0473359f9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num. " +
			"∀e:((num → set(permutation(A))) → B).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"subfield(M, L)",
			"K ⊆ L",
			"galois_over(M, K, L)",
			"group_module(R, «G», N, act)",
			"e ∈ fun_module(«fixedPart».zero, «fixedPart».carrier, group_tuples(quotient_group(«G», «H»), n))",
		},
		Conclusion: "seen_at_level(M, " +
			"    K, " +
			"    L, " +
			"    act, " +
			"    n, " +
			"    group_cochain_pullback(«G», «fixedPart», coset_map(«G».mul, «H»), n, e))",
		Abbrev: Abbrev{
			{Name: "H", Text: "field_automorphisms(M, L, separable_closure(M, K))"},
			{Name: "fixedPart", Text: "restrict_module(N, " +
				"    group_invariants(restrict_group(«G», «H»), N.carrier, act))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, L *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		n *Expr[Nat],
		e *Expr[Fun[Fun[Nat, Set[Permutation[A]]], B]],
		given Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		ambient := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		hypotheses := a.Conjuncts(
			given,
			"M is algebraically closed",
			"K is a subfield",
			"L is a subfield",
			"L contains K",
			"L is Galois over K",
			"the Galois group acts on N",
			"e is a cochain of the quotient with values in the fixed part")
		levelData := GroupPremises(
			M, hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4])
		cochain := hypotheses[6]
		cosets := a.Conjuncts(
			GroupPremises(levelData, At(separable_closure.FiniteLevelQuotient, ambient, K, L)),
			"H is normal",
			"the quotient is Gal(L/K)",
			"cosets are read on L")
		quotientModule := a.Conjuncts(
			GroupPremises(levelData, hypotheses[5], At(LevelQuotientModule, ambient, K, L, R, N, act)),
			"the quotient acts on the fixed part",
			"the projection is a homomorphism",
			"the projection is onto",
			"the fixed part lies in N",
			"the Galois group acts through the quotient")[0]
		fixedModule := a.Have(
			"the fixed part is a module",
			"module_on(R, «fixedPart»)",
			By(quotientModule, group_module.GroupModuleDef))
		zeroIn := a.Have(
			"the zero of the fixed part lies in it",
			"«fixedPart».zero ∈ «fixedPart».carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(fixedModule))))
		values := a.Have(
			"e takes values in the fixed part",
			"∀s:(num → set(permutation(A))). e(s) ∈ «fixedPart».carrier",
			BySets(a.Unfolded(cochain, function_module.FunModuleDef)))
		pulledValues := a.Have(
			"the inflation of e takes values in the fixed part",
			"∀t:(num → permutation(A)). "+
				"    group_cochain_pullback(«G», «fixedPart», coset_map(«G».mul, «H»), n, e, t) ∈ "+
				"    «fixedPart».carrier",
			Derive(func(b *Argument) {
				b.FixAs[Tuple]("t")
				b.Do(Simp(Fwd(group_cohomology.GroupCochainPullbackDef)))
				b.Cases(b.Term("t ∈ group_tuples(«G», n)"))
				b.When(
					"on a tuple the inflation reads e",
					func(c *Argument, inTuples Fact) {
						c.Show(
							"e takes values in the fixed part",
							By(inTuples, values))
					})
				b.Otherwise(
					"off the tuples the inflation is zero",
					func(c *Argument, off Fact) {
						c.Show(
							"zero lies in the fixed part",
							By(off, zeroIn))
					})
			}))
		records := a.Have(
			"the fixed part has the invariants of H as its carrier",
			"«fixedPart».carrier = group_invariants(restrict_group(«G», «H»), N.carrier, act)",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		invariants := a.Have(
			"an invariant is a member of N fixed by every automorphism in H",
			"∀x:B. "+
				"    x ∈ group_invariants(restrict_group(«G», «H»), N.carrier, act) ⇔ "+
				"    x ∈ N.carrier ∧ (∀h:permutation(A). h ∈ «H» ⇒ act(h, x) = x)",
			Simp(Fwd(group_module.GroupInvariantsDef), Fwd(group.RestrictGroupDef), Fwd(group.GroupCarrierDef)),
			BySets())
		groupOn := a.Have(
			"the Galois group of S over K is a group",
			"group_on(«G»)",
			By(field_automorphism.GaloisGroupOn.Read(M).At(K, S)))
		components := a.Have(
			"every coordinate of a tuple lies in the Galois group",
			"∀t:(num → permutation(A)). ∀j:num. t ∈ group_tuples(«G», n) ⇒ t(j) ∈ «G».carrier",
			Derive(func(b *Argument) {
				b.FixAs[Tuple]("t")
				j := b.FixAs[Nat]("j")
				inTuples := b.Assume()
				b.Show(
					"the active coordinates lie in the group and the others are its identity",
					BySets(
						inTuples,
						group_cohomology.GroupTuplesDef.At(G, n),
						group.OneIn.Read(groupOn),
						nat_order.NotLessThan.At(j, n)))
			}))
		a.Show(
			"the inflation depends only on restrictions to L, and its values are fixed above L",
			Simp(Fwd(SeenAtLevelDef)),
			SplitConjAll(
				Case(
					"tuples that agree on L have the same cosets",
					Derive(func(b *Argument) {
						t := b.FixAs[Tuple]("t")
						u := b.FixAs[Tuple]("u")
						data := b.Assume()
						sameCosets := b.Have(
							"the coordinates of t and u lie in the same cosets",
							"(λj:num. coset_map(«G».mul, «H», t(j))) = (λj:num. coset_map(«G».mul, «H», u(j)))",
							Derive(func(c *Argument) {
								c.Do(Funext())
								j := c.FixAs[Nat]("j")
								tj := c.TermAs[Permutation[A]]("t(j)")
								uj := c.TermAs[Permutation[A]]("u(j)")
								members := c.Have(
									"both coordinates lie in the Galois group",
									"t(j) ∈ «G».carrier ∧ u(j) ∈ «G».carrier",
									By(data, components.At(t, j), components.At(u, j)))
								c.Show(
									"agreement on L means one coset",
									Simp(Fwd(group.CosetMapDef)),
									By(members, data, cosets[2].At(tj, uj)))
							}))
						b.Show(
							"the inflation reads e at the same cosets",
							Simp(Fwd(group_cohomology.GroupCochainPullbackDef)),
							By(data, sameCosets))
					})),
				Case(
					"the values of the inflation lie in the fixed part",
					Derive(func(b *Argument) {
						t := b.FixAs[Tuple]("t")
						b.FixAs[Permutation[A]]("p")
						inH := b.Assume()
						b.Show(
							"a member of the fixed part is fixed by every automorphism in H",
							By(inH, pulledValues.At(t), records, invariants))
					}))))
	}),
})}

// seenAtLevelMonotone — a cochain seen at a level is seen at every larger
// level.
var seenAtLevelMonotone = seenAtLevelMonotoneThm{family.Add(registry.ProofEntry{
	Name: "seenAtLevelMonotone",
	Key:  "prop_4a0fe93db7614212",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L P:set(A). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num. " +
			"∀c:((num → permutation(A)) → B).",
		Hypotheses: []string{
			"L ⊆ P",
			"seen_at_level(M, K, L, act, n, c)",
		},
		Conclusion: "seen_at_level(M, K, P, act, n, c)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, L, P *Expr[Set[A]],
		act *Arrow2[Permutation[A], B, B],
		n *Expr[Nat],
		c *Expr[Fun[Fun[Nat, Permutation[A]], B]],
		given Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		hypotheses := a.Conjuncts(
			given,
			"P contains L",
			"c is seen at L")
		within, seen := hypotheses[0], hypotheses[1]
		level := a.Conjuncts(
			a.Unfolded(seen, SeenAtLevelDef),
			"c depends only on restrictions to L",
			"the values of c are fixed above L")
		fewer := a.Have(
			"an automorphism fixing P fixes L",
			"field_automorphisms(M, P, separable_closure(M, K)) ⊆ "+
				"field_automorphisms(M, L, separable_closure(M, K))",
			By(within, field_automorphism.AutomorphismsAntitone.Read(M).At(L, P, S)))
		a.Show(
			"agreement on P is agreement on L, and the automorphisms fixing P fix L",
			Simp(Fwd(SeenAtLevelDef)),
			SplitConjAll(
				Case(
					"tuples that agree on P agree on L",
					Derive(func(b *Argument) {
						b.FixAs[Tuple]("t")
						b.FixAs[Tuple]("u")
						data := b.Assume()
						agree := b.Have(
							"t and u agree on L in every coordinate",
							"∀j:num. ∀x:A. x ∈ L ⇒ permutation_map(t(j), x) = permutation_map(u(j), x)",
							BySets(data, within))
						b.Show(
							"c depends only on restrictions to L",
							By(data, agree, level[0]))
					})),
				Case(
					"the automorphisms fixing P fix the values",
					BySets(fewer, level[1]))))
	}),
})}

// seenAtLevelLinear — at a level P containing K the zero cochain is seen,
// and sums and scalar multiples of cochains seen at P are seen there: the
// automorphisms fixing P act linearly.
var seenAtLevelLinear = seenAtLevelLinearThm{family.Add(registry.ProofEntry{
	Name: "seenAtLevelLinear",
	Key:  "prop_dc122a813377b9ee",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K P:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num.",
		Hypotheses: []string{
			"K ⊆ P",
			"group_module(R, «G», N, act)",
		},
		Conclusion: "seen_at_level(M, K, P, act, n, fun_zero(N.zero)) ∧ " +
			"(∀u v:((num → permutation(A)) → B). " +
			"    (∀t:(num → permutation(A)). u(t) ∈ N.carrier ∧ v(t) ∈ N.carrier) ∧ " +
			"    seen_at_level(M, K, P, act, n, u) ∧ " +
			"    seen_at_level(M, K, P, act, n, v) ⇒ " +
			"    seen_at_level(M, K, P, act, n, fun_add(N.add, u, v))) ∧ " +
			"(∀k:C. ∀u:((num → permutation(A)) → B). " +
			"    k ∈ R.carrier ∧ " +
			"    (∀t:(num → permutation(A)). u(t) ∈ N.carrier) ∧ " +
			"    seen_at_level(M, K, P, act, n, u) ⇒ " +
			"    seen_at_level(M, K, P, act, n, fun_smul(N.smul, k, u)))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, P *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		n *Expr[Nat],
		given Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		type Cochain = Fun[Fun[Nat, Permutation[A]], B]
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		hypotheses := a.Conjuncts(
			given,
			"P contains K",
			"the Galois group acts on N")
		within, acts := hypotheses[0], hypotheses[1]
		linear := a.Have(
			"every automorphism fixing P acts linearly on N",
			Statement{
				Binders: "∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ field_automorphisms(M, P, separable_closure(M, K))",
				},
				Conclusion: "module_homomorphism(R, N, N, act(p))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Permutation[A]]("p")
				inH := b.Assume()
				inG := b.Have(
					"p is an automorphism of S over K",
					"p ∈ «G».carrier",
					BySets(inH, within, field_automorphism.AutomorphismsAntitone.Read(M).At(K, P, S)))
				b.Show(
					"the Galois group acts by linear maps",
					By(inG, acts, group_module.GroupModuleDef.At(R, G, N, act)))
			}))
		zero := a.Have(
			"the zero cochain is seen at P",
			"seen_at_level(M, K, P, act, n, fun_zero(N.zero))",
			Simp(Fwd(SeenAtLevelDef), Fwd(function_module.FunZeroDef)),
			SplitConjAll(
				Case(
					"a constant depends on nothing",
					Basic()),
				Case(
					"an automorphism fixing P fixes zero",
					Derive(func(b *Argument) {
						b.FixAs[Tuple]("t")
						p := b.FixAs[Permutation[A]]("p")
						inH := b.Assume()
						lin := b.Have(
							"p acts linearly",
							"module_homomorphism(R, N, N, act(p))",
							By(inH, linear.At(p)))
						b.Show(
							"a linear map fixes zero",
							By(module_homomorphism.HomZero.Read(lin)))
					}))))
		sum := a.Have(
			"a sum of cochains seen at P is seen at P",
			Statement{
				Binders: "∀u v:((num → permutation(A)) → B).",
				Hypotheses: []string{
					"∀t:(num → permutation(A)). u(t) ∈ N.carrier ∧ v(t) ∈ N.carrier",
					"seen_at_level(M, K, P, act, n, u)",
					"seen_at_level(M, K, P, act, n, v)",
				},
				Conclusion: "seen_at_level(M, K, P, act, n, fun_add(N.add, u, v))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Cochain]("u")
				b.FixAs[Cochain]("v")
				data := b.Conjuncts(
					b.Assume(),
					"u and v take values in N",
					"u is seen at P",
					"v is seen at P")
				seenU := b.Conjuncts(
					b.Unfolded(data[1], SeenAtLevelDef),
					"u depends only on restrictions to P",
					"the values of u are fixed above P")
				seenV := b.Conjuncts(
					b.Unfolded(data[2], SeenAtLevelDef),
					"v depends only on restrictions to P",
					"the values of v are fixed above P")
				b.Show(
					"the sum depends only on restrictions to P, and its values are fixed above P",
					Simp(Fwd(SeenAtLevelDef), Fwd(function_module.FunAddDef)),
					SplitConjAll(
						Case(
							"both summands depend only on restrictions to P",
							By(seenU[0], seenV[0])),
						Case(
							"an automorphism fixing P fixes both summands and is additive",
							Derive(func(c *Argument) {
								t := c.FixAs[Tuple]("t")
								p := c.FixAs[Permutation[A]]("p")
								inH := c.Assume()
								lin := c.Have(
									"p acts linearly",
									"module_homomorphism(R, N, N, act(p))",
									By(inH, linear.At(p)))
								c.Show(
									"act(p) adds, and fixes both values",
									By(
										inH,
										data[0].At(t),
										seenU[1].At(t, p),
										seenV[1].At(t, p),
										module_homomorphism.HomAdd.Read(lin).AsFact().At(
											c.TermAs[B]("u(t)"),
											c.TermAs[B]("v(t)"))))
							}))))
			}))
		multiple := a.Have(
			"a scalar multiple of a cochain seen at P is seen at P",
			Statement{
				Binders: "∀k:C. ∀u:((num → permutation(A)) → B).",
				Hypotheses: []string{
					"k ∈ R.carrier",
					"∀t:(num → permutation(A)). u(t) ∈ N.carrier",
					"seen_at_level(M, K, P, act, n, u)",
				},
				Conclusion: "seen_at_level(M, K, P, act, n, fun_smul(N.smul, k, u))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[C]("k")
				b.FixAs[Cochain]("u")
				data := b.Conjuncts(
					b.Assume(),
					"k is a scalar",
					"u takes values in N",
					"u is seen at P")
				seenU := b.Conjuncts(
					b.Unfolded(data[2], SeenAtLevelDef),
					"u depends only on restrictions to P",
					"the values of u are fixed above P")
				b.Show(
					"the multiple depends only on restrictions to P, and its values are fixed above P",
					Simp(Fwd(SeenAtLevelDef), Fwd(function_module.FunSmulDef)),
					SplitConjAll(
						Case(
							"u depends only on restrictions to P",
							By(seenU[0])),
						Case(
							"an automorphism fixing P fixes u and is linear",
							Derive(func(c *Argument) {
								t := c.FixAs[Tuple]("t")
								p := c.FixAs[Permutation[A]]("p")
								inH := c.Assume()
								lin := c.Have(
									"p acts linearly",
									"module_homomorphism(R, N, N, act(p))",
									By(inH, linear.At(p)))
								c.Show(
									"act(p) commutes with the scalar, and fixes the value",
									By(
										inH,
										data[0],
										data[1].At(t),
										seenU[1].At(t, p),
										module_homomorphism.HomSmul.Read(lin).AsFact().At(k, c.TermAs[B]("u(t)"))))
							}))))
			}))
		a.Show(
			"zero, sums and multiples are seen at P",
			By(zero, sum, multiple))
	}),
})}

// galoisCochainsSubmodule — in each degree the cochains seen at a finite
// Galois level are a submodule of the group cochains of the Galois group of
// the separable closure: the zero cochain is seen at any level, and two
// cochains are seen together at a level containing both of theirs.
var galoisCochainsSubmodule = galoisCochainsSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "galoisCochainsSubmodule",
	Key:  "prop_74fab59355ad79d5",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module(R, «G», N, act)",
		},
		Conclusion: "submodule(R, complex_module(«cochains», n), galois_cochains(M, K, N, act, n))",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, «G», N, act)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		closed, subK, acts Fact,
	) {
		type Cochain = Fun[Fun[Nat, Permutation[A]], B]
		ambient := a.TermAs[FieldOps[A]]("M")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		complex := a.Have(
			"the cochains of the Galois group form a complex",
			"cochain_complex(R, «cochains»)",
			By(acts, group_cohomology.GroupCochainComplex.At(R, G, N, act)))
		membership := a.Have(
			"a cochain seen at a finite level is a group cochain seen at some finite Galois extension of K",
			"∀n:num. ∀c:((num → permutation(A)) → B). "+
				"    c ∈ galois_cochains(M, K, N, act, n) ⇔ "+
				"    c ∈ «cochains».terms(n) ∧ "+
				"    (∃L:set(A). "+
				"        subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, n, c))",
			Simp(
				Fwd(GaloisCochainsDef),
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexTermsDef)),
			BySets())
		values := a.Have(
			"a group cochain takes its values in N",
			Statement{
				Binders: "∀n:num. ∀c:((num → permutation(A)) → B).",
				Hypotheses: []string{
					"c ∈ «cochains».terms(n)",
				},
				Conclusion: "∀t:(num → permutation(A)). c(t) ∈ N.carrier",
			},
			Simp(
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexTermsDef),
				Fwd(function_module.FunModuleDef)),
			BySets())
		envelopes := a.Have(
			"a finite subset of the separable closure lies in a finite Galois extension of K",
			Statement{
				Binders: "∀X:set(A).",
				Hypotheses: []string{
					"finite(X)",
					"X ⊆ separable_closure(M, K)",
				},
				Conclusion: "∃P:set(A). subfield(M, P) ∧ K ⊆ P ∧ X ⊆ P ∧ galois_over(M, K, P)",
			},
			By(M, closed, subK, At(separable_closure.SeparableClosureUnion, ambient, K)))
		someLevel := a.Have(
			"K has a finite Galois extension inside M",
			"∃P:set(A). subfield(M, P) ∧ K ⊆ P ∧ galois_over(M, K, P)",
			BySets(finite_set.FiniteRules, envelopes.At(a.TermAs[Set[A]]("∅"))))
		a.Show(
			"in each degree the cochains seen at a finite level are a submodule of the group cochains",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				degreeModule := b.TermAs[ModuleOps[C, Cochain]]("complex_module(«cochains», n)")
				seenCochains := b.TermAs[Set[Cochain]]("galois_cochains(M, K, N, act, n)")
				moduleOn := b.Have(
					"the group cochains of degree n are a module",
					"module_on(R, complex_module(«cochains», n))",
					By(cochain_complex.CochainModules.Read(complex).At(n)))
				degree := b.Have(
					"the module of cochains of degree n has the pointwise operations",
					"complex_module(«cochains», n).carrier = «cochains».terms(n) ∧ "+
						"complex_module(«cochains», n).zero = fun_zero(N.zero) ∧ "+
						"complex_module(«cochains», n).add = fun_add(N.add) ∧ "+
						"complex_module(«cochains», n).smul = fun_smul(N.smul)",
					Simp(
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(module_record.ModZeroDef),
						Fwd(module_record.ModAddDef),
						Fwd(module_record.ModSmulDef),
						Fwd(group_cohomology.GroupCochainComplexDef),
						Fwd(chain_complex.ComplexZeroDef),
						Fwd(chain_complex.ComplexAddDef),
						Fwd(chain_complex.ComplexSmulDef)),
					Basic())
				additive := b.Have(
					"the cochains of degree n are an additive group",
					"group_on(module_additive_group(complex_module(«cochains», n)))",
					By(module.AddGroupOn.Read(moduleOn)))
				within := b.Have(
					"the cochains seen at a finite level are group cochains",
					"galois_cochains(M, K, N, act, n) ⊆ complex_module(«cochains», n).carrier",
					BySets(membership))
				zero := b.Have(
					"the zero cochain is seen at a finite level",
					"fun_zero(N.zero) ∈ galois_cochains(M, K, N, act, n)",
					Derive(func(c *Argument) {
						P, level := c.UnpackAs[Set[A]](someLevel, "P")
						parts := c.Conjuncts(
							level,
							"P is a subfield",
							"P contains K",
							"P is Galois over K")
						seen := c.Conjuncts(
							GroupPremises(M, parts[1], acts, At(seenAtLevelLinear, ambient, K, P, R, N, act, n)),
							"zero is seen at P",
							"sums are seen at P",
							"multiples are seen at P")
						cochain := c.Have(
							"the zero cochain is a group cochain",
							"fun_zero(N.zero) ∈ «cochains».terms(n)",
							By(degree, group.OneIn.Read(additive), module_record.ModuleAdditiveGroupDef))
						c.Show(
							"zero is a group cochain seen at P",
							By(cochain, level, seen[0], membership.At(n, c.TermAs[Cochain]("fun_zero(N.zero)"))))
					}))
				sums := b.Have(
					"a sum of cochains seen at finite levels is seen at a finite level",
					Statement{
						Binders: "∀u v:((num → permutation(A)) → B).",
						Hypotheses: []string{
							"u ∈ galois_cochains(M, K, N, act, n)",
							"v ∈ galois_cochains(M, K, N, act, n)",
						},
						Conclusion: "fun_add(N.add, u, v) ∈ galois_cochains(M, K, N, act, n)",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Cochain]("u")
						v := c.FixAs[Cochain]("v")
						members := c.Conjuncts(
							c.Assume(),
							"u is seen at a finite level",
							"v is seen at a finite level")
						dataU := c.Conjuncts(
							c.Have(
								"u is a group cochain seen at some finite Galois extension of K",
								"u ∈ «cochains».terms(n) ∧ "+
									"(∃L:set(A). subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, n, u))",
								By(members[0], membership.At(n, u))),
							"u is a group cochain",
							"u is seen at some finite Galois extension")
						dataV := c.Conjuncts(
							c.Have(
								"v is a group cochain seen at some finite Galois extension of K",
								"v ∈ «cochains».terms(n) ∧ "+
									"(∃L:set(A). subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, n, v))",
								By(members[1], membership.At(n, v))),
							"v is a group cochain",
							"v is seen at some finite Galois extension")
						E, levelU := c.UnpackAs[Set[A]](dataU[1], "E")
						F, levelV := c.UnpackAs[Set[A]](dataV[1], "F")
						P, common := c.ObtainAs[Set[A]](
							"take a finite Galois extension P of K containing E and F",
							"∃P:set(A). subfield(M, P) ∧ K ⊆ P ∧ galois_over(M, K, P) ∧ E ⊆ P ∧ F ⊆ P",
							By(M, closed, subK, levelU, levelV, At(separable_closure.FiniteLevelsDirected, ambient, K, E, F)),
							Named("P"))
						parts := c.Conjuncts(
							common,
							"P is a subfield",
							"P contains K",
							"P is Galois over K",
							"P contains E",
							"P contains F")
						seenU := c.Have(
							"u is seen at P",
							"seen_at_level(M, K, P, act, n, u)",
							By(M, parts[3], levelU, At(seenAtLevelMonotone, ambient, K, E, P, act, n, u)))
						seenV := c.Have(
							"v is seen at P",
							"seen_at_level(M, K, P, act, n, v)",
							By(M, parts[4], levelV, At(seenAtLevelMonotone, ambient, K, F, P, act, n, v)))
						seen := c.Conjuncts(
							GroupPremises(M, parts[1], acts, At(seenAtLevelLinear, ambient, K, P, R, N, act, n)),
							"zero is seen at P",
							"sums are seen at P",
							"multiples are seen at P")
						sumSeen := c.Have(
							"u + v is seen at P",
							"seen_at_level(M, K, P, act, n, fun_add(N.add, u, v))",
							By(dataU[0], dataV[0], values.At(n, u), values.At(n, v), seenU, seenV, seen[1]))
						sumCochain := c.Have(
							"u + v is a group cochain",
							"fun_add(N.add, u, v) ∈ «cochains».terms(n)",
							By(
								degree,
								dataU[0],
								dataV[0],
								module_record.ModuleAdditiveGroupDef,
								group.MulIn.Read(additive).AsFact().At(u, v)))
						c.Show(
							"u + v is a group cochain seen at P",
							By(
								sumCochain,
								parts[0],
								parts[1],
								parts[2],
								sumSeen,
								membership.At(n, c.TermAs[Cochain]("fun_add(N.add, u, v)"))))
					}))
				multiples := b.Have(
					"a multiple of a cochain seen at a finite level is seen there",
					Statement{
						Binders:    "∀k:C. ∀u:((num → permutation(A)) → B).",
						Hypotheses: []string{"k ∈ R.carrier", "u ∈ galois_cochains(M, K, N, act, n)"},
						Conclusion: "fun_smul(N.smul, k, u) ∈ galois_cochains(M, K, N, act, n)",
					},
					Derive(func(c *Argument) {
						k := c.FixAs[C]("k")
						u := c.FixAs[Cochain]("u")
						members := c.Conjuncts(
							c.Assume(),
							"k is a scalar",
							"u is seen at a finite level")
						dataU := c.Conjuncts(
							c.Have(
								"u is a group cochain seen at some finite Galois extension of K",
								"u ∈ «cochains».terms(n) ∧ "+
									"(∃L:set(A). subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, n, u))",
								By(members[1], membership.At(n, u))),
							"u is a group cochain",
							"u is seen at some finite Galois extension")
						P, levelU := c.UnpackAs[Set[A]](dataU[1], "P")
						parts := c.Conjuncts(
							levelU,
							"P is a subfield",
							"P contains K",
							"P is Galois over K",
							"u is seen at P")
						seen := c.Conjuncts(
							GroupPremises(M, parts[1], acts, At(seenAtLevelLinear, ambient, K, P, R, N, act, n)),
							"zero is seen at P",
							"sums are seen at P",
							"multiples are seen at P")
						multipleSeen := c.Have(
							"k u is seen at P",
							"seen_at_level(M, K, P, act, n, fun_smul(N.smul, k, u))",
							By(members[0], dataU[0], values.At(n, u), parts[3], seen[2]))
						multipleCochain := c.Have(
							"k u is a group cochain",
							"fun_smul(N.smul, k, u) ∈ «cochains».terms(n)",
							By(degree, members[0], dataU[0], moduleOn, module.SmulIn.At(R, degreeModule, k, u)))
						c.Show(
							"k u is a group cochain seen at P",
							By(
								multipleCochain,
								parts[0],
								parts[1],
								parts[2],
								multipleSeen,
								membership.At(n, c.TermAs[Cochain]("fun_smul(N.smul, k, u)"))))
					}))
				b.Show(
					"the cochains seen at a finite level satisfy the criterion for a submodule",
					By(
						degree,
						moduleOn,
						within,
						zero,
						sums,
						multiples,
						submodule.SubmoduleCriterion.At(R, degreeModule, seenCochains)))
			}))
	}),
})}

// GaloisCochainComplex — for a module of the Galois group of the separable
// closure of K inside an algebraically closed field, the cochains seen at a
// finite Galois level form a cochain complex: a submodule of the group
// cochains in each degree, kept by the coboundary.
var GaloisCochainComplex = galoisCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "GaloisCochainComplex",
	Key:  "prop_59509183bf1bcc04",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module(R, «G», N, act)",
		},
		Conclusion: "cochain_complex(R, galois_cochain_complex(R, M, K, N, act))",
		Abbrev: Abbrev{
			{Name: "H", Text: "λL:set(A). field_automorphisms(M, L, separable_closure(M, K))"},
			{Name: "fixedPart", Text: "λL:set(A). " +
				"    restrict_module(N, group_invariants(restrict_group(«G», «H»(L)), N.carrier, act))"},
			{Name: "levelCochains", Text: "λL:set(A). " +
				"    group_cochain_complex(R, quotient_group(«G», «H»(L)), «fixedPart»(L), coset_action(act))"},
			{Name: "inflation", Text: "λL:set(A). λk:num. " +
				"    group_cochain_pullback(«G», «fixedPart»(L), coset_map(«G».mul, «H»(L)), k)"},
			{Name: "cochains", Text: "group_cochain_complex(R, «G», N, act)"},
			{Name: "galois", Text: "galois_cochain_complex(R, M, K, N, act)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		given Fact,
	) {
		type Cochain = Fun[Fun[Nat, Permutation[A]], B]
		type LevelCochain = Fun[Fun[Nat, Set[Permutation[A]]], B]
		ambient := a.TermAs[FieldOps[A]]("M")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		Q := a.TermAs[chain_complex.ComplexOps[C, Cochain]]("«cochains»")
		cosetAct := a.TermAs[Fun2[Set[Permutation[A]], B, B]]("coset_action(act)")
		hypotheses := a.Conjuncts(
			given,
			"M is algebraically closed",
			"K is a subfield",
			"the Galois group acts on N")
		closed, subK, acts := hypotheses[0], hypotheses[1], hypotheses[2]
		complex := a.Have(
			"the cochains of the Galois group form a complex",
			"cochain_complex(R, «cochains»)",
			By(acts, group_cohomology.GroupCochainComplex.At(R, G, N, act)))
		records := a.Conjuncts(
			a.Have(
				"the Galois cochain complex has the operations and coboundary of the group cochains",
				"«galois».add = «cochains».add ∧ "+
					"«galois».zero = «cochains».zero ∧ "+
					"«galois».neg = «cochains».neg ∧ "+
					"«galois».smul = «cochains».smul ∧ "+
					"«galois».d = «cochains».d ∧ "+
					"«galois».terms = (λn:num. galois_cochains(M, K, N, act, n))",
				Simp(
					Fwd(GaloisCochainComplexDef),
					Fwd(chain_complex.ComplexAddDef),
					Fwd(chain_complex.ComplexZeroDef),
					Fwd(chain_complex.ComplexNegDef),
					Fwd(chain_complex.ComplexSmulDef),
					Fwd(chain_complex.ComplexDifferentialDef),
					Fwd(chain_complex.ComplexTermsDef)),
				Basic()),
			"the same addition",
			"the same zero",
			"the same negation",
			"the same scalar multiplication",
			"the same coboundary",
			"the terms are the cochains seen at a finite level")
		membership := a.Have(
			"a cochain seen at a finite level is a group cochain seen at some finite Galois extension of K",
			"∀n:num. ∀c:((num → permutation(A)) → B). "+
				"    c ∈ galois_cochains(M, K, N, act, n) ⇔ "+
				"    c ∈ «cochains».terms(n) ∧ "+
				"    (∃L:set(A). "+
				"        subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, n, c))",
			Simp(
				Fwd(GaloisCochainsDef),
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexTermsDef)),
			BySets())
		submodules := a.Have(
			"in each degree the cochains seen at a finite level are a submodule of the group cochains",
			"∀n:num. submodule(R, complex_module(«cochains», n), galois_cochains(M, K, N, act, n))",
			By(M, closed, subK, acts, At(galoisCochainsSubmodule, ambient, K, R, N, act)))
		degrees := a.Have(
			"each degree of the Galois cochain complex is the module "+
				"of group cochains cut down to those seen at a finite level",
			"∀n:num. "+
				"    complex_module(«galois», n) = "+
				"    restrict_module(complex_module(«cochains», n), galois_cochains(M, K, N, act, n))",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModZeroDef),
				Fwd(module_record.ModNegDef),
				Fwd(module_record.ModSmulDef),
				Fwd(records[0]),
				Fwd(records[1]),
				Fwd(records[2]),
				Fwd(records[3]),
				Fwd(records[5])),
			Basic())
		into := a.Have(
			"the coboundary keeps the cochains seen at a finite level",
			Statement{
				Binders: "∀n:num. ∀c:((num → permutation(A)) → B).",
				Hypotheses: []string{
					"c ∈ galois_cochains(M, K, N, act, n)",
				},
				Conclusion: "«cochains».d(n)(c) ∈ galois_cochains(M, K, N, act, n + 1)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				c := b.FixAs[Cochain]("c")
				member := b.Assume()
				data := b.Conjuncts(
					b.Have(
						"c is a group cochain seen at some finite Galois extension of K",
						"c ∈ «cochains».terms(n) ∧ "+
							"(∃L:set(A). subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, n, c))",
						By(member, membership.At(n, c))),
					"c is a group cochain",
					"c is seen at some finite Galois extension")
				L, level := b.UnpackAs[Set[A]](data[1], "L")
				parts := b.Conjuncts(
					level,
					"L is a subfield",
					"L contains K",
					"L is Galois over K",
					"c is seen at L")
				levelData := GroupPremises(M, closed, subK, parts[0], parts[1], parts[2])
				quotient := b.TermAs[GroupOps[Set[Permutation[A]]]]("quotient_group(«G», «H»(L))")
				fixedPart := b.TermAs[ModuleOps[C, B]]("«fixedPart»(L)")
				projection := b.TermAs[Fun[Permutation[A], Set[Permutation[A]]]]("coset_map(«G».mul, «H»(L))")
				P := b.TermAs[chain_complex.ComplexOps[C, LevelCochain]]("«levelCochains»(L)")
				inflate := b.TermAs[Fun2[Nat, LevelCochain, Cochain]]("«inflation»(L)")
				onLevel := b.Conjuncts(
					GroupPremises(levelData, acts, At(LevelQuotientModule, ambient, K, L, R, N, act)),
					"the quotient acts on the part fixed above L",
					"the projection is a homomorphism",
					"the projection is onto",
					"the fixed part lies in N",
					"the Galois group acts through the quotient")
				quotientActs, projectionHom, projectionOnto, inclusion, through :=
					onLevel[0], onLevel[1], onLevel[2], onLevel[3], onLevel[4]
				cochain := b.Have(
					"c is a cochain with values in N",
					"c ∈ fun_module(N.zero, N.carrier, group_tuples(«G», n))",
					By(data[0], group_cohomology.GroupCochainComplexDef, chain_complex.ComplexTermsDef))
				factors := b.Conjuncts(
					GroupPremises(levelData, cochain, parts[3], At(seenAtLevelFactors, ambient, K, L, N, act, n, c)),
					"c takes values in the fixed part",
					"c depends only on the cosets of its arguments")
				fixedModule := b.Have(
					"the fixed part is a module",
					"module_on(R, «fixedPart»(L))",
					By(quotientActs, group_module.GroupModuleDef))
				fixedZero := b.Have(
					"the zero of the fixed part lies in it",
					"«fixedPart»(L).zero ∈ «fixedPart»(L).carrier",
					By(group.OneIn.Read(module.AddGroupOn.Read(fixedModule))))
				d, descended := b.ObtainAs[LevelCochain](
					"c is inflated from a cochain d of the quotient",
					"∃d:((num → set(permutation(A))) → B). "+
						"    d ∈ "+
						"    fun_module(«fixedPart»(L).zero, "+
						"        «fixedPart»(L).carrier, "+
						"        group_tuples(quotient_group(«G», «H»(L)), n)) ∧ "+
						"    «inflation»(L, n, d) = c",
					By(
						projectionHom,
						projectionOnto,
						fixedZero,
						factors[0],
						factors[1],
						At(inflation_restriction.FactoringCochainDescends, G, quotient, fixedPart, projection, n, c)),
					Named("d"))
				levelComplex := b.Have(
					"the cochains of the quotient form a complex",
					"cochain_complex(R, «levelCochains»(L))",
					By(quotientActs, group_cohomology.GroupCochainComplex.At(R, quotient, fixedPart, cosetAct)))
				padding := b.Have(
					"the fixed part has N's zero, so inflation pads off the tuples as N does",
					"«inflation»(L) = (λk:num. group_cochain_pullback(«G», N, coset_map(«G».mul, «H»(L)), k))",
					Funext(),
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef)),
					Basic())
				inflation := b.Have(
					"inflation from the quotient is a cochain map",
					"cochain_map(R, «levelCochains»(L), «cochains», «inflation»(L))",
					padding.Rw(),
					By(
						acts,
						quotientActs,
						projectionHom,
						inclusion,
						through,
						inflation_restriction.InflationCochainMap.At(
							R, G, N, act, quotient, fixedPart, cosetAct, projection)))
				levelTerm := b.Have(
					"d is a cochain of the quotient",
					"d ∈ «levelCochains»(L).terms(n)",
					Simp(Fwd(group_cohomology.GroupCochainComplexDef), Fwd(chain_complex.ComplexTermsDef)),
					By(descended))
				square := b.Have(
					"the coboundary of c is the inflation of the coboundary of d",
					"«inflation»(L, n + 1, «levelCochains»(L).d(n)(d)) = «cochains».d(n)(c)",
					By(descended, levelTerm, inflation, cochain_complex.CochainMapSquare.At(R, P, Q, inflate, n, d)))
				boundary := b.TermAs[LevelCochain]("«levelCochains»(L).d(n)(d)")
				boundaryTerm := b.Have(
					"the coboundary of d is a cochain of the quotient",
					"«levelCochains»(L).d(n)(d) ∈ "+
						"fun_module(«fixedPart»(L).zero, "+
						"    «fixedPart»(L).carrier, "+
						"    group_tuples(quotient_group(«G», «H»(L)), n + 1))",
					By(
						group_cohomology.GroupCochainComplexDef,
						chain_complex.ComplexTermsDef,
						levelTerm,
						cochain_complex.CochainCoboundaryIn.Read(levelComplex).AsFact().At(n, d)))
				seenNext := b.Have(
					"the coboundary of c is seen at L",
					"seen_at_level(M, K, L, act, n + 1, «cochains».d(n)(c))",
					By(
						levelData,
						acts,
						boundaryTerm,
						square,
						At(inflationSeenAtLevel, ambient, K, L, R, N, act, b.TermAs[Nat]("n + 1"), boundary)))
				cochainNext := b.Have(
					"the coboundary of c is a group cochain",
					"«cochains».d(n)(c) ∈ «cochains».terms(n + 1)",
					By(data[0], cochain_complex.CochainCoboundaryIn.Read(complex).AsFact().At(n, c)))
				b.Show(
					"the coboundary of c is a group cochain seen at L",
					By(
						cochainNext,
						parts[0],
						parts[1],
						parts[2],
						seenNext,
						membership.At(b.TermAs[Nat]("n + 1"), b.TermAs[Cochain]("«cochains».d(n)(c)"))))
			}))
		a.Show(
			"each degree is a module, the coboundary is linear between them, and it squares to zero",
			Simp(Fwd(cochain_complex.CochainComplex)),
			SplitConjAll(
				Case(
					"a submodule of a module is a module",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						b.Show(
							"the cochains seen at a finite level are a submodule of the module of group cochains",
							By(
								degrees.At(n),
								submodules.At(n),
								cochain_complex.CochainModules.Read(complex).At(n),
								submodule.SubmoduleModuleOn.At(
									R,
									b.TermAs[ModuleOps[C, Cochain]]("complex_module(«cochains», n)"),
									b.TermAs[Set[Cochain]]("galois_cochains(M, K, N, act, n)"))))
					})),
				Case(
					"the coboundary restricts to a linear map between the submodules",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						next := b.TermAs[Nat]("n + 1")
						b.Show(
							"restrict the linear coboundary of the group cochains",
							By(
								records[4],
								degrees.At(n),
								degrees.At(next),
								submodules.At(n),
								submodules.At(next),
								into.At(n),
								cochain_complex.CochainCoboundaryHom.Read(complex).At(n),
								module_homomorphism.HomRestrict.At(
									R,
									b.TermAs[ModuleOps[C, Cochain]]("complex_module(«cochains», n)"),
									b.TermAs[ModuleOps[C, Cochain]]("complex_module(«cochains», n + 1)"),
									b.TermAs[Fun[Cochain, Cochain]]("«cochains».d(n)"),
									b.TermAs[Set[Cochain]]("galois_cochains(M, K, N, act, n)"),
									b.TermAs[Set[Cochain]]("galois_cochains(M, K, N, act, n + 1)"))))
					})),
				Case(
					"the coboundary of the group cochains squares to zero",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						u := b.FixAs[Cochain]("u")
						inTerm := b.Assume()
						cochain := b.Have(
							"u is a group cochain",
							"u ∈ «cochains».terms(n)",
							By(inTerm, records[5], membership.At(n, u)))
						b.Show(
							"the group coboundary squares to zero",
							By(records[1], records[4], cochain, cochain_complex.CochainCoboundaryTwice.Read(complex).At(n, u)))
					}))))
	}),
})}

// GaloisCohomologyVanishesFromLevels — for a module of the Galois group of
// the separable closure of K inside an algebraically closed field, if the
// part fixed above every finite Galois level L has no cohomology in a
// positive degree for the quotient by the automorphisms fixing L, then the
// Galois cohomology vanishes in that degree.
var GaloisCohomologyVanishesFromLevels = galoisCohomologyVanishesFromLevelsThm{family.Add(registry.ProofEntry{
	Name: "GaloisCohomologyVanishesFromLevels",
	Key:  "prop_c2cb862d71eab09d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module(R, «G», N, act)",
			"0 < n",
			"∀L:set(A). " +
				"    subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ⇒ " +
				"    cocycles(«levelCochains»(L), n) = coboundaries(«levelCochains»(L), n)",
		},
		Conclusion: "cocycles(«galois», n) = coboundaries(«galois», n)",
		Abbrev: Abbrev{
			{Name: "H", Text: "λL:set(A). field_automorphisms(M, L, separable_closure(M, K))"},
			{Name: "fixedPart", Text: "λL:set(A). " +
				"    restrict_module(N, group_invariants(restrict_group(«G», «H»(L)), N.carrier, act))"},
			{Name: "levelCochains", Text: "λL:set(A). " +
				"    group_cochain_complex(R, quotient_group(«G», «H»(L)), «fixedPart»(L), coset_action(act))"},
			{Name: "inflation", Text: "λL:set(A). λk:num. " +
				"    group_cochain_pullback(«G», «fixedPart»(L), coset_map(«G».mul, «H»(L)), k)"},
			{Name: "cochains", Text: "group_cochain_complex(R, «G», N, act)"},
			{Name: "galois", Text: "galois_cochain_complex(R, M, K, N, act)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		n *Expr[Nat],
		given Fact,
	) {
		type Cochain = Fun[Fun[Nat, Permutation[A]], B]
		type LevelCochain = Fun[Fun[Nat, Set[Permutation[A]]], B]
		ambient := a.TermAs[FieldOps[A]]("M")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		Q := a.TermAs[chain_complex.ComplexOps[C, Cochain]]("«cochains»")
		galoisComplex := a.TermAs[chain_complex.ComplexOps[C, Cochain]]("«galois»")
		cosetAct := a.TermAs[Fun2[Set[Permutation[A]], B, B]]("coset_action(act)")
		hypotheses := a.Conjuncts(
			given,
			"M is algebraically closed",
			"K is a subfield",
			"the Galois group acts on N",
			"the degree is positive",
			"no finite level has cohomology in degree n")
		closed, subK, acts, positive, levels :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		m, successor := a.ObtainAs[Nat](
			"write the degree as a successor",
			"∃m:num. n = m + 1",
			ByArith(positive, nat_arith.NonzeroIsSucc.At(n)),
			Named("m"))
		next := a.TermAs[Nat]("m + 1")
		complexGalois := a.Have(
			"the cochains seen at a finite level form a complex",
			"cochain_complex(R, «galois»)",
			By(M, closed, subK, acts, At(GaloisCochainComplex, ambient, K, R, N, act)))
		records := a.Conjuncts(
			a.Have(
				"the Galois cochain complex has the coboundary of the group cochains",
				"«galois».d = «cochains».d ∧ «galois».terms = (λk:num. galois_cochains(M, K, N, act, k))",
				Simp(
					Fwd(GaloisCochainComplexDef),
					Fwd(chain_complex.ComplexDifferentialDef),
					Fwd(chain_complex.ComplexTermsDef)),
				Basic()),
			"the same coboundary",
			"the terms are the cochains seen at a finite level")
		membership := a.Have(
			"a cochain seen at a finite level is a group cochain seen at some finite Galois extension of K",
			"∀k:num. ∀c:((num → permutation(A)) → B). "+
				"    c ∈ galois_cochains(M, K, N, act, k) ⇔ "+
				"    c ∈ «cochains».terms(k) ∧ "+
				"    (∃L:set(A). "+
				"        subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, k, c))",
			Simp(
				Fwd(GaloisCochainsDef),
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexTermsDef)),
			BySets())
		vanishing := a.Have(
			"no finite level has cohomology in degree m + 1",
			Statement{
				Binders: "∀L:set(A).",
				Hypotheses: []string{
					"subfield(M, L)",
					"K ⊆ L",
					"galois_over(M, K, L)",
				},
				Conclusion: "cocycles(«levelCochains»(L), m + 1) = coboundaries(«levelCochains»(L), m + 1)",
			},
			By(successor, levels))
		toBoundary := a.Have(
			"every cocycle seen at a finite level is the coboundary of a cochain seen at a finite level",
			Statement{
				Binders: "∀c:((num → permutation(A)) → B).",
				Hypotheses: []string{
					"c ∈ cocycles(«galois», m + 1)",
				},
				Conclusion: "c ∈ coboundaries(«galois», m + 1)",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Cochain]("c")
				cocycle := b.Assume()
				cycle := b.Conjuncts(
					b.Have(
						"c is seen at a finite level and has zero coboundary",
						"c ∈ galois_cochains(M, K, N, act, m + 1) ∧ «cochains».d(m + 1)(c) = «cochains».zero",
						BySets(cocycle, cochain_complex.CocyclesDef.At(galoisComplex, next))),
					"c is seen at a finite level",
					"c is a cocycle")
				data := b.Conjuncts(
					b.Have(
						"c is a group cochain seen at some finite Galois extension of K",
						"c ∈ «cochains».terms(m + 1) ∧ "+
							"(∃L:set(A). "+
							"    subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, m + 1, c))",
						By(cycle[0], membership.At(next, c))),
					"c is a group cochain",
					"c is seen at some finite Galois extension")
				L, level := b.UnpackAs[Set[A]](data[1], "L")
				parts := b.Conjuncts(
					level,
					"L is a subfield",
					"L contains K",
					"L is Galois over K",
					"c is seen at L")
				levelData := GroupPremises(M, closed, subK, parts[0], parts[1], parts[2])
				quotient := b.TermAs[GroupOps[Set[Permutation[A]]]]("quotient_group(«G», «H»(L))")
				fixedPart := b.TermAs[ModuleOps[C, B]]("«fixedPart»(L)")
				projection := b.TermAs[Fun[Permutation[A], Set[Permutation[A]]]]("coset_map(«G».mul, «H»(L))")
				P := b.TermAs[chain_complex.ComplexOps[C, LevelCochain]]("«levelCochains»(L)")
				inflate := b.TermAs[Fun2[Nat, LevelCochain, Cochain]]("«inflation»(L)")
				onLevel := b.Conjuncts(
					GroupPremises(levelData, acts, At(LevelQuotientModule, ambient, K, L, R, N, act)),
					"the quotient acts on the part fixed above L",
					"the projection is a homomorphism",
					"the projection is onto",
					"the fixed part lies in N",
					"the Galois group acts through the quotient")
				quotientActs, projectionHom, projectionOnto, inclusion, through :=
					onLevel[0], onLevel[1], onLevel[2], onLevel[3], onLevel[4]
				cochain := b.Have(
					"c is a cochain with values in N",
					"c ∈ fun_module(N.zero, N.carrier, group_tuples(«G», m + 1))",
					By(data[0], group_cohomology.GroupCochainComplexDef, chain_complex.ComplexTermsDef))
				factors := b.Conjuncts(
					GroupPremises(levelData, cochain, parts[3], At(seenAtLevelFactors, ambient, K, L, N, act, next, c)),
					"c takes values in the fixed part",
					"c depends only on the cosets of its arguments")
				levelVanishing := b.Have(
					"L has no cohomology in degree m + 1",
					"cocycles(«levelCochains»(L), m + 1) = coboundaries(«levelCochains»(L), m + 1)",
					By(parts[0], parts[1], parts[2], vanishing.At(L)))
				e, primitive := b.ObtainAs[LevelCochain](
					"c is the coboundary of a cochain inflated from the quotient",
					"∃e:((num → set(permutation(A))) → B). "+
						"    e ∈ «levelCochains»(L).terms(m) ∧ «cochains».d(m)(«inflation»(L, m, e)) = c",
					By(
						acts,
						quotientActs,
						projectionHom,
						projectionOnto,
						inclusion,
						through,
						levelVanishing,
						factors[0],
						cycle[1],
						factors[1],
						At(
							inflation_restriction.FactoringCocycleBounds,
							R,
							G,
							N,
							act,
							quotient,
							fixedPart,
							cosetAct,
							projection,
							m,
							c)),
					Named("e"))
				padding := b.Have(
					"the fixed part has N's zero, so inflation pads off the tuples as N does",
					"«inflation»(L) = (λk:num. group_cochain_pullback(«G», N, coset_map(«G».mul, «H»(L)), k))",
					Funext(),
					Simp(Fwd(group_cohomology.GroupCochainPullbackDef)),
					Basic())
				inflation := b.Have(
					"inflation from the quotient is a cochain map",
					"cochain_map(R, «levelCochains»(L), «cochains», «inflation»(L))",
					padding.Rw(),
					By(
						acts,
						quotientActs,
						projectionHom,
						inclusion,
						through,
						inflation_restriction.InflationCochainMap.At(
							R, G, N, act, quotient, fixedPart, cosetAct, projection)))
				linear := b.Have(
					"inflation in degree m is linear",
					"module_homomorphism(R, "+
						"    complex_module(«levelCochains»(L), m), "+
						"    complex_module(«cochains», m), "+
						"    «inflation»(L, m))",
					By(inflation, cochain_complex.CochainMapHom.At(R, P, Q, inflate, m)))
				pulledTerm := b.Have(
					"the inflation of e is a group cochain",
					"«inflation»(L, m, e) ∈ «cochains».terms(m)",
					By(
						primitive,
						chain_complex.ComplexModuleDef,
						module_record.ModCarrierDef,
						module_homomorphism.HomIn.Read(linear).AsFact().At(e)))
				primitiveValues := b.Have(
					"e is a cochain of the quotient with values in the fixed part",
					"e ∈ "+
						"fun_module(«fixedPart»(L).zero, "+
						"    «fixedPart»(L).carrier, "+
						"    group_tuples(quotient_group(«G», «H»(L)), m))",
					By(primitive, group_cohomology.GroupCochainComplexDef, chain_complex.ComplexTermsDef))
				pulledSeen := b.Have(
					"the inflation of e is seen at L",
					"seen_at_level(M, K, L, act, m, «inflation»(L, m, e))",
					By(levelData, acts, primitiveValues, At(inflationSeenAtLevel, ambient, K, L, R, N, act, m, e)))
				pulled := b.TermAs[Cochain]("«inflation»(L, m, e)")
				pulledGalois := b.Have(
					"the inflation of e is seen at a finite level",
					"«inflation»(L, m, e) ∈ galois_cochains(M, K, N, act, m)",
					By(pulledTerm, parts[0], parts[1], parts[2], pulledSeen, membership.At(m, pulled)))
				b.Show(
					"c is the coboundary of a cochain seen at a finite level",
					By(
						primitive,
						pulledGalois,
						records[0],
						records[1],
						cochain_complex.CoboundariesSucc.Read(complexGalois).At(m),
						set_basic.InImage.At(
							b.TermAs[Fun[Cochain, Cochain]]("«galois».d(m)"),
							b.TermAs[Set[Cochain]]("«galois».terms(m)"),
							c)))
			}))
		a.Do(successor.Rw())
		a.Show(
			"the cocycles seen at a finite level are the coboundaries",
			BySets(toBoundary, cochain_complex.CoboundariesSubsetCocycles.Read(complexGalois).At(next)))
	}),
})}
