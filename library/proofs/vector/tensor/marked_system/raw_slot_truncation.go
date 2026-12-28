package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotTruncation separates the degree-j lift after applying a homomorphism
// that kills all higher degrees. The remaining sum includes the degree-j
// remainder as well as both tags of every lower degree.
var RawSlotTruncation = rawSlotTruncationThm{family.Add(registry.ProofEntry{
	Name: "RawSlotTruncation",
	Key:  "prop_a3c19c5e51f043d",
	Build: family.Theorem(Statement{
		Binders: "∀L j:num. ∀Q Y:group_ops(num). ∀τ:(num → num). ∀f:(prod(num, num) → num).",
		Hypotheses: []string{
			"j < L",
			"abelian_group_on(Q)",
			"abelian_group_on(Y)",
			"group_homomorphism(Q, Y, τ)",
			"∀v:prod(num, num). v ∈ slot_positions(L) ⇒ f(v) ∈ Q.carrier ∧ (j < fst(v) ⇒ «mapped»(v) = Y.one)",
		},
		Conclusion: "«tail» ∈ Y.carrier ∧ " +
			"τ(module_sum(Q.mul, Q.one, slot_positions(L), f)) = Y.mul(«mapped»((j, 0)), «tail»)",
		Abbrev: Abbrev{
			{Name: "prefix", Text: "{v:prod(num, num) | v ∈ slot_positions(L) ∧ fst(v) ≤ j}"},
			{Name: "mapped", Text: "λv:prod(num, num). τ(f(v))"},
			{Name: "rest", Text: "delete(«prefix», (j, 0))"},
			{Name: "tail", Text: "module_sum(Y.mul, Y.one, «rest», «mapped»)"},
		},
	},
		func(
			a *Argument,
			L, j *Expr[Nat],
			Q, Y *Expr[GroupOps[Nat]],
			τ *Arrow[Nat, Nat],
			f *Arrow[Prod[Nat, Nat], Nat],
			below, groupQ, groupY, hom, values Fact,
		) {
			type slot = Prod[Nat, Nat]
			slots := a.TermAs[Set[slot]]("slot_positions(L)")
			prefix := a.TermAs[Set[slot]]("«prefix»")
			lift := a.TermAs[slot]("(j, 0)")
			mapped := a.TermAs[Fun[slot, Nat]]("«mapped»")
			sumY := abelian_group.MonoidOn.Read(groupY)

			finite := a.Have(
				"The two tagged intervals form a finite set",
				"finite(slot_positions(L))",
				By(RawSlotRouting.At(L)))
			inY := a.Have(
				"The homomorphism sends each slot value into Y",
				"∀v:prod(num, num). v ∈ slot_positions(L) ⇒ «mapped»(v) ∈ Y.carrier",
				By(values, group_homomorphism.MapIn.Read(hom)))
			inside := a.Have(
				"Cutting at degree j selects a subset of the slots",
				"«prefix» ⊆ slot_positions(L)",
				BySets())
			finitePrefix := a.Have(
				"The prefix is finite",
				"finite(«prefix»)",
				By(finite, inside, finite_set.FiniteSubset.At(prefix, slots)))
			liftIn := a.Have(
				"The degree-j lift exists since j is below L",
				"(j, 0) ∈ «prefix»",
				Simp(Fwd(SlotPositionsDef)),
				BySets(below, pairs.Fst.At(j, a.TermAs[Nat]("0")), nat_order.LessEqRefl))
			vanish := a.Have(
				"Every slot outside the prefix has degree above j and maps to the identity",
				"∀v:prod(num, num). v ∈ slot_positions(L) ∧ v ∉ «prefix» ⇒ «mapped»(v) = Y.one",
				BySets(values, nat_order.NotLessEq))

			a.Show(
				"Separate the degree-j lift from the other surviving slots",
				SplitConj(
					Case(
						"The sum over the remaining slots belongs to Y",
						BySets(
							finitePrefix,
							inY,
							finite_set.FiniteDeleteImp.At(prefix, lift),
							finite_sum.ModuleSumIn.Read(sumY).At(a.TermAs[Set[slot]]("«rest»"), mapped))),
					Case(
						"Compute the image of the full sum",
						CalcEq(
							Leg(
								a.TermAs[Nat]("module_sum(Y.mul, Y.one, slot_positions(L), «mapped»)"),
								"Apply τ to each summand",
								ByModuleSum(
									abelian_group.MonoidOn.Read(groupQ),
									group_homomorphism.MapOne.Read(hom),
									group_homomorphism.MapMul.Read(hom),
									finite,
									values)),
							Leg(
								a.TermAs[Nat]("module_sum(Y.mul, Y.one, «prefix», «mapped»)"),
								"Discard the terms above degree j",
								By(finite, inside, inY, vanish, finite_sum.ModuleSumSupport.Read(sumY).At(slots, prefix, mapped))),
							FinalLeg(
								"Remove only the lift, keeping the remainder at degree j",
								BySets(
									finitePrefix,
									liftIn,
									inY,
									finite_sum.ModuleSumDelete.Read(sumY).At(prefix, lift, mapped)))))))
		}),
})}

// RawSlotReadback compares two slot sums with equal corrections below and at degree j.
// Right cancellation recovers equality of the two lift images, and injectivity on R
// identifies the labels they encode.
var RawSlotReadback = rawSlotReadbackThm{family.Add(registry.ProofEntry{
	Name: "RawSlotReadback",
	Key:  "prop_11756895ab777856",
	Build: family.Theorem(Statement{
		Binders: "∀L j:num. " +
			"∀Q Y:group_ops(num). " +
			"∀τ:(num → num). " +
			"∀f g:(prod(num, num) → num). " +
			"∀R:set(num). " +
			"∀ι:(num → num). " +
			"∀a b:num.",
		Hypotheses: []string{
			"j < L",
			"abelian_group_on(Q)",
			"abelian_group_on(Y)",
			"group_homomorphism(Q, Y, τ)",
			"∀v:prod(num, num). v ∈ slot_positions(L) ⇒ f(v) ∈ Q.carrier ∧ (j < fst(v) ⇒ τ(f(v)) = Y.one)",
			"∀v:prod(num, num). v ∈ slot_positions(L) ⇒ g(v) ∈ Q.carrier ∧ (j < fst(v) ⇒ τ(g(v)) = Y.one)",
			"injective_on(R, ι)",
			"a ∈ R",
			"b ∈ R",
			"τ(f((j, 0))) = ι(a)",
			"τ(g((j, 0))) = ι(b)",
			"«correctionF» = «correctionG»",
		},
		Conclusion: "«totalF» = «totalG» ⇔ a = b",
		Abbrev: Abbrev{
			{Name: "prefix", Text: "{v:prod(num, num) | v ∈ slot_positions(L) ∧ fst(v) ≤ j}"},
			{Name: "rest", Text: "delete(«prefix», (j, 0))"},
			{Name: "correctionF", Text: "module_sum(Y.mul, Y.one, «rest», λv:prod(num, num). τ(f(v)))"},
			{Name: "totalF", Text: "τ(module_sum(Q.mul, Q.one, slot_positions(L), f))"},
			{Name: "correctionG", Text: "module_sum(Y.mul, Y.one, «rest», λv:prod(num, num). τ(g(v)))"},
			{Name: "totalG", Text: "τ(module_sum(Q.mul, Q.one, slot_positions(L), g))"},
		},
	},
		func(
			arg *Argument,
			L, j *Expr[Nat],
			Q, Y *Expr[GroupOps[Nat]],
			τ *Arrow[Nat, Nat],
			f, g *Arrow[Prod[Nat, Nat], Nat],
			R *Expr[Set[Nat]],
			ι *Arrow[Nat, Nat],
			a, b *Expr[Nat],
			below, groupQ, groupY, hom, valuesF, valuesG Fact,
			injective, aIn, bIn, liftF, liftG, sameCorrection Fact,
		) {
			lift := arg.TermAs[Prod[Nat, Nat]]("(j, 0)")
			present := arg.Have(
				"The degree-j lift is a slot since j lies below L",
				"(j, 0) ∈ slot_positions(L)",
				Simp(Fwd(SlotPositionsDef)),
				BySets(below))
			images := arg.Have(
				"The degree-j lifts map into Y",
				"ι(a) ∈ Y.carrier ∧ ι(b) ∈ Y.carrier",
				BySets(
					group_homomorphism.MapIn.Read(hom),
					present,
					valuesF.At(lift),
					valuesG.At(lift),
					liftF,
					liftG))

			first := arg.Have(
				"Separate the first lift and retain the correction in Y",
				"«correctionF» ∈ Y.carrier ∧ «totalF» = Y.mul(ι(a), «correctionF»)",
				By(below, groupQ, groupY, hom, valuesF, liftF, RawSlotTruncation.At(L, j, Q, Y, τ, f)))
			second := arg.Have(
				"Use the same correction after separating the second lift",
				"«totalG» = Y.mul(ι(b), «correctionF»)",
				By(
					below,
					groupQ,
					groupY,
					hom,
					valuesG,
					liftG,
					sameCorrection,
					RawSlotTruncation.At(L, j, Q, Y, τ, g)))

			cancel := group.RightCancelOn.Read(abelian_group.GroupOn.Read(groupY))
			equalImages := arg.Have(
				"Cancel the common correction on the right",
				"«totalF» = «totalG» ⇔ ι(a) = ι(b)",
				By(
					first,
					second,
					images,
					cancel.AsFact().At(
						arg.TermAs[Nat]("«correctionF»"), arg.TermAs[Nat]("ι(a)"), arg.TermAs[Nat]("ι(b)"))))
			arg.Show(
				"Injectivity on R recovers equality of the labels",
				By(equalImages, injective, aIn, bIn, functions.InjectiveOnAlt.At(R, ι)))
		}),
})}
