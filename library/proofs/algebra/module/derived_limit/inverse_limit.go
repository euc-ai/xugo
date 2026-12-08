// inverse_limit.go — the sequence module of a tower, read coordinatewise,
// and the inverse limit inside it: the compatible sequences, an abelian
// subgroup of the product's additive group.

package derived_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SequenceModuleCoordinates — the zero, addition, negation and scalar multiplication of a sequence module are coordinatewise.
var SequenceModuleCoordinates = sequenceModuleCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "SequenceModuleCoordinates", Key: "prop_70941324621302da",
	Build: family.Theorem(Statement{
		Binders: "∀M:(num → module_ops(A,B)). ∀k:num. ∀s t:(num → B). ∀c:A.",
		Conclusion: "sequence_module(M).zero(k)=M(k).zero ∧ " +
			"sequence_module(M).add(s,t,k)=M(k).add(s(k),t(k)) ∧ " +
			"sequence_module(M).neg(s,k)=M(k).neg(s(k)) ∧ " +
			"sequence_module(M).smul(c,s,k)=M(k).smul(c,s(k))",
	}, func(d *Argument) {
		d.Show(
			"read the sequence operations at the given coordinate",
			Simp(Fwd(SequenceModuleDef), Fwd(towerZeroDef)),
			Basic())
	}),
})}

// SequenceModuleMembership — a sequence belongs to the sequence module exactly when each coordinate belongs to its factor.
var SequenceModuleMembership = sequenceModuleMembershipThm{family.Add(registry.ProofEntry{
	Name: "SequenceModuleMembership", Key: "prop_b8d2c62457bb471e",
	Build: family.Theorem("∀M:(num → module_ops(A,B)). ∀s:(num → B). "+
		"    s∈sequence_module(M).carrier ⇔ ∀k:num. s(k)∈M(k).carrier",
		func(d *Argument) {
			d.Show(
				"every natural index is active",
				Simp(Fwd(SequenceModuleDef), Fwd(indexed_functions.IndexedFunctionsDef), Fwd(set_basic.InUniv)),
				BySets())
		}),
})}

// SequenceModuleAdditiveGroup — the vectors of a sequence module form a group once the vectors of every factor do: the group laws hold coordinate by coordinate.
var SequenceModuleAdditiveGroup = sequenceModuleAdditiveGroupThm{family.Add(registry.ProofEntry{
	Name: "SequenceModuleAdditiveGroup",
	Key:  "prop_efc0cfe3ad6a3187",
	Build: family.Theorem(Statement{
		Binders:    "∀M:(num → module_ops(A,B)).",
		Hypotheses: []string{"∀k:num. group_on(module_additive_group(M(k)))"},
		Conclusion: "group_on(module_additive_group(sequence_module(M)))",
	}, func(d *Argument, M *Arrow[Nat, module_record.ModuleOps[A, B]], groups Fact) {
		laws := d.Simplified(groups, Fwd(group.GroupOn))
		d.Show(
			"the group laws are the corresponding coordinate laws",
			Simp(
				Fwd(group.GroupOn),
				Fwd(towerZeroDef),
				Fwd(indexed_functions.IndexedFunctionsDef),
				Fwd(set_basic.InUniv)),
			StripQuant(),
			SplitConjAll(
				Case(
					"the zero sequence belongs to the carrier",
					BySets(laws)),
				Case(
					"adding the zero sequence fixes each coordinate",
					BySets(laws)),
				Case(
					"adding the inverse gives zero",
					BySets(laws)),
				Case(
					"negatives stay in the carrier",
					BySets(laws)),
				Case(
					"sums stay in the carrier",
					BySets(laws)),
				Case(
					"associativity holds at each coordinate",
					BySets(laws))))
	}),
})}

// InverseLimitMembership — a sequence lies in the inverse limit exactly when each coordinate belongs to its factor and the transition from the level above carries the next coordinate to it.
var InverseLimitMembership = inverseLimitMembershipThm{family.Add(registry.ProofEntry{
	Name: "InverseLimitMembership", Key: "prop_9eb2de1c4ef08d74",
	Build: family.Theorem("∀M:(num → module_ops(A,B)). ∀f:(num → B → B). ∀s:(num → B). "+
		"    s∈inverse_limit(M,f) ⇔ (∀k:num. s(k)∈M(k).carrier) ∧ (∀k:num. s(k)=f(k,s(k+1)))",
		func(d *Argument) {
			d.Show(
				"read the full indexed product and its compatibility condition",
				Simp(Fwd(InverseLimitDef), Fwd(indexed_functions.IndexedFunctionsDef), Fwd(set_basic.InUniv)),
				BySets())
		}),
})}

// InverseLimitMapInto — a levelwise map that carries each module of one tower
// into the matching module of another and turns the bonds of the first into
// those of the second carries the inverse limit of the first into that of the
// second, coordinate by coordinate.
var InverseLimitMapInto = inverseLimitMapIntoThm{family.Add(registry.ProofEntry{
	Name: "InverseLimitMapInto",
	Key:  "prop_b750f44f80717fb8",
	Build: family.Theorem(Statement{
		Binders: "∀X:(num → module_ops(A, B)). " +
			"∀Y:(num → module_ops(A, C)). " +
			"∀f:(num → B → B). " +
			"∀g:(num → C → C). " +
			"∀ν:(num → B → C). " +
			"∀s:(num → B).",
		Hypotheses: []string{
			"∀j:num. ∀x:B. x ∈ X(j).carrier ⇒ ν(j, x) ∈ Y(j).carrier",
			"∀j:num. ∀x:B. x ∈ X(j + 1).carrier ⇒ ν(j, f(j, x)) = g(j, ν(j + 1, x))",
			"s ∈ inverse_limit(X, f)",
		},
		Conclusion: "(λj:num. ν(j, s(j))) ∈ inverse_limit(Y, g)",
	}, func(
		a *Argument,
		X *Arrow[Nat, module_record.ModuleOps[A, B]],
		Y *Arrow[Nat, module_record.ModuleOps[A, C]],
		f *Arrow2[Nat, B, B],
		g *Arrow2[Nat, C, C],
		ν *Arrow2[Nat, B, C],
		s *Arrow[Nat, B],
		into, commutes, sIn Fact,
	) {
		coordinates := a.Have(
			"s is a compatible sequence of points of the levels",
			"(∀j:num. s(j) ∈ X(j).carrier) ∧ (∀j:num. s(j) = f(j, s(j + 1)))",
			By(sIn, InverseLimitMembership.At(X, f, s)))
		a.Show(
			"ν keeps each coordinate in its level and carries the bonds of X to those of Y",
			Simp(Fwd(InverseLimitMembership)),
			BySets(into, commutes, coordinates))
	}),
})}

// InverseLimitAdditiveGroup — compatible sequences form an abelian subgroup of the product of the additive groups.
var InverseLimitAdditiveGroup = inverseLimitAdditiveGroupThm{family.Add(registry.ProofEntry{
	Name: "InverseLimitAdditiveGroup", Key: "prop_c5262beb7d230b7f",
	Build: family.Sections(Statement{
		Binders:    "∀R:ring_ops(A). ∀M:(num → module_ops(A,B)). ∀f:(num → B → B).",
		Hypotheses: []string{"tower(R,M,f)"},
		Conclusion: "subgroup(module_additive_group(sequence_module(M)),inverse_limit(M,f)) ∧ " +
			"group_on(restrict_group(module_additive_group(sequence_module(M)),inverse_limit(M,f))) ∧ " +
			"(∀s t:(num → B). " +
			"    s∈inverse_limit(M,f) ∧ t∈inverse_limit(M,f) ⇒ " +
			"    sequence_module(M).add(s,t)=sequence_module(M).add(t,s))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		addition := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀M:module_ops(A,B).",
			Hypotheses: []string{"module_on(R,M)"},
			Conclusion: "«additiveLaws»(M)",
		}, func(
			d *Argument,
			R *Expr[module_record.RingOps[A]],
			M *Expr[module_record.ModuleOps[A, B]],
			given Fact,
		) {
			d.Show(
				"the additive group of a module is abelian: its laws, read in the module's own operations",
				By(
					given,
					module.AddAbelianGroupOn.At(R, M),
					abelian_group.AbelianGroupOn.At(d.TermAs[group.GroupOps[B]]("module_additive_group(M)")),
					group.GroupOn.At(d.TermAs[group.GroupOps[B]]("module_additive_group(M)")),
					module_record.ModuleAdditiveGroupFields.At(M)))
		})
		return ctx.Theorem(headline, func(
			d *Argument,
			R *Expr[module_record.RingOps[A]],
			M *Arrow[Nat, module_record.ModuleOps[A, B]],
			f *Arrow2[Nat, B, B],
			tower Fact,
		) {
			modules := d.Have(
				"the factors are modules and transitions are homomorphisms",
				"(∀k:num. module_on(R,M(k))) ∧ (∀k:num. module_homomorphism(R,M(k+1),M(k),f(k)))",
				By(tower, At(TowerDef, R, M, f)))
			laws := d.Have(
				"the factor operations satisfy the additive group laws",
				"∀k:num. «additiveLaws»(M(k))",
				By(modules, At(addition, R)))
			contained := d.Have(
				"compatible sequences are product elements",
				"inverse_limit(M,f) ⊆ sequence_module(M).carrier",
				BySets(At(InverseLimitMembership, M, f), At(SequenceModuleMembership, M)))
			zero := d.Have(
				"the tower zero is compatible",
				"sequence_module(M).zero∈inverse_limit(M,f)",
				Simp(Fwd(InverseLimitMembership), Fwd(SequenceModuleCoordinates)),
				SplitConj(
					Case(
						"the coordinate zero belongs to its module",
						By(laws)),
					Case(
						"each transition preserves zero",
						Derive(func(e *Argument) {
							e.FixAs[Nat]("k")
							e.Show(
								"the transition is a module homomorphism",
								By(modules, At(module_homomorphism.HomZero, R, e.Term("M(k+1)"), e.Term("M(k)"), e.Term("f(k)"))))
						}))))
			negative := d.Have(
				"the negative of a compatible sequence is compatible",
				"∀s:(num → B). s ∈ inverse_limit(M, f) ⇒ sequence_module(M).neg(s) ∈ inverse_limit(M, f)",
				Derive(func(e *Argument) {
					s := e.FixAs[Fun[Nat, B]]("s")
					member := e.Assume()
					read := GroupPremises(member, At(InverseLimitMembership, M, f, s))
					e.Show(
						"coordinatewise negation stays in the factors and commutes with transitions",
						Simp(Fwd(InverseLimitMembership)),
						SplitConj(
							Case(
								"the factors are closed under negatives",
								By(laws, read)),
							Case(
								"the transition preserves the negative",
								Derive(func(h *Argument) {
									h.FixAs[Nat]("k")
									h.Show(
										"use the transition and the original compatibility",
										By(
											Normalized,
											modules,
											read,
											At(
												module_homomorphism.HomNeg, R, h.Term("M(k+1)"), h.Term("M(k)"), h.Term("f(k)"), h.Term("s(k+1)"))))
								}))))
				}))
			sum := d.Have(
				"the sum of compatible sequences is compatible",
				Statement{
					Binders:    "∀s t:(num → B).",
					Hypotheses: []string{"s∈inverse_limit(M,f)", "t∈inverse_limit(M,f)"},
					Conclusion: "sequence_module(M).add(s,t)∈inverse_limit(M,f)",
				},
				Derive(func(e *Argument) {
					s := e.FixAs[Fun[Nat, B]]("s")
					t := e.FixAs[Fun[Nat, B]]("t")
					both := e.Assume()
					read := GroupPremises(
						both, At(InverseLimitMembership, M, f, s), At(InverseLimitMembership, M, f, t))
					e.Show(
						"coordinatewise addition stays in the factors and commutes with transitions",
						Simp(Fwd(InverseLimitMembership)),
						SplitConj(
							Case(
								"the factors are closed under sums",
								By(laws, read)),
							Case(
								"the transition preserves the sum",
								Derive(func(h *Argument) {
									h.FixAs[Nat]("k")
									h.Show(
										"apply additivity to the two compatible coordinates",
										By(
											Normalized,
											modules,
											read,
											At(
												module_homomorphism.HomAdd,
												R,
												h.Term("M(k+1)"),
												h.Term("M(k)"),
												h.Term("f(k)"),
												h.Term("s(k+1)"),
												h.Term("t(k+1)"))))
								}))))
				}))
			G := d.Term("module_additive_group(sequence_module(M))")
			S := d.Term("inverse_limit(M,f)")
			subgroup := d.Have(
				"the four closure conditions define a subgroup",
				"subgroup(module_additive_group(sequence_module(M)),inverse_limit(M,f))",
				By(
					contained,
					zero,
					sum,
					negative,
					At(group.SubgroupDef, G, S),
					At(module_record.ModuleAdditiveGroupFields, d.Term("sequence_module(M)"))))
			restricted := d.Have(
				"restriction to the subgroup gives its group laws",
				"group_on(restrict_group(module_additive_group(sequence_module(M)),inverse_limit(M,f)))",
				By(
					modules,
					module.AddGroupOn,
					subgroup,
					SequenceModuleAdditiveGroup.At(M),
					At(group.SubgroupGroupOn, G, S)))
			commutes := d.Have(
				"addition commutes at every coordinate of the inverse limit",
				Statement{
					Binders:    "∀s t:(num → B).",
					Hypotheses: []string{"s∈inverse_limit(M,f)", "t∈inverse_limit(M,f)"},
					Conclusion: "sequence_module(M).add(s,t)=sequence_module(M).add(t,s)",
				},
				Derive(func(e *Argument) {
					s := e.FixAs[Fun[Nat, B]]("s")
					t := e.FixAs[Fun[Nat, B]]("t")
					both := e.Assume()
					e.Do(Funext())
					e.FixAs[Nat]("k")
					e.Show(
						"addition commutes in the factor at this coordinate",
						By(both, laws, At(InverseLimitMembership, M, f, s), At(InverseLimitMembership, M, f, t)))
				}))
			d.Show(
				"the compatible sequences form the stated abelian subgroup",
				By(subgroup, restricted, commutes))
		})
	}),
})}
