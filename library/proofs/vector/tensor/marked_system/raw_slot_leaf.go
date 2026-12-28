package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotLeaf realizes the two maps on one finite abelian group.
// The sum uses all tagged coordinates. The vector records the images
// of the lifts under π and leaves the remainders free.
var RawSlotLeaf = rawSlotLeafThm{family.Add(registry.ProofEntry{
	Name: "RawSlotLeaf",
	Key:  "prop_da4c8a4d9b1bdaff",
	Build: family.Theorem(Statement{
		Binders: "∀L:num. " +
			"∀Q:group_ops(num). " +
			"∀A:(num → group_ops(num)). " +
			"∀F:field_ops(num). " +
			"∀π:(num → num → num). " +
			"∀V:group_ops(num). " +
			"∀ψ:(num → num → num).",
		Hypotheses: []string{
			"abelian_group_on(Q)",
			"∀i:num. " +
				"    i ≤ L ⇒ " +
				"    abelian_group_on(A(i)) ∧ finite(A(i).carrier) ∧ group_homomorphism(A(i), Q, λz:num. z)",
			"∀m:num. m < L ⇒ group_homomorphism(A(m), «additive», π(m))",
			"vector_coding(F, L, V, ψ)",
		},
		Conclusion: "∃X:group_ops(num). ∃u:(prod(num, num) → num → num). ∃σ φ:(num → num). " +
			"    abelian_group_on(X) ∧ " +
			"    finite(X.carrier) ∧ " +
			"    (∀w:prod(num, num). " +
			"        w ∈ slot_positions(L) ⇒ " +
			"        group_homomorphism(X, A(fst(w)), u(w)) ∧ group_homomorphism(X, Q, u(w))) ∧ " +
			"    group_homomorphism(X, Q, σ) ∧ " +
			"    (∀x:num. " +
			"        x ∈ X.carrier ⇒ " +
			"        σ(x) = module_sum(Q.mul, Q.one, slot_positions(L), λw:prod(num, num). u(w, x))) ∧ " +
			"    group_homomorphism(X, V, φ) ∧ " +
			"    (∀x i:num. x ∈ X.carrier ∧ i < L ⇒ ψ(φ(x), i) = π(i, u((i, 0), x))) ∧ " +
			"    raw_slot_coding(L, A, X, λx:num. λi:num. u((i, 0), x), λx:num. λi:num. u((i, 1), x))",
		Abbrev: Abbrev{
			{Name: "coordinate", Text: "λw:prod(num, num). λx:num. " +
				"    COND(snd(w) = 0, U(x, fst(w)), R(x, fst(w)))"},
			{Name: "projected", Text: "λi x:num. π(i, U(x, i))"},
			{Name: "additive", Text: "additive_group(field_ring(F))"},
		},
	},
		func(
			a *Argument,
			L *Expr[Nat],
			Q *Expr[GroupOps[Nat]],
			A *Arrow[Nat, GroupOps[Nat]],
			F *Expr[FieldOps[Nat]],
			π *Arrow[Nat, Fun[Nat, Nat]],
			V *Expr[GroupOps[Nat]],
			ψ *Arrow2[Nat, Nat, Nat],
			ambient, factors, projections, vectors Fact,
		) {
			X, _, _, coding := a.Obtain3As[GroupOps[Nat], Op[Nat], Op[Nat]](
				"Choose a code for the independent lifts and remainders",
				"∃X:group_ops(num). ∃U R:(num → num → num). raw_slot_coding(L, A, X, U, R)",
				By(factors, RawSlotCodingExists.At(L, A)))
			parts := a.Conjuncts(
				a.Unfolded(coding, RawSlotCodingDef),
				"The coding group is abelian",
				"The coding group is finite",
				"Each factor is finite and abelian",
				"The lift coordinates are homomorphisms",
				"The remainder coordinates are homomorphisms",
				"Each admissible pair of lists has a unique code")
			lifts, remainders := parts[3], parts[4]
			tagged := a.Have(
				"Every slot maps to its factor and to Q",
				Statement{
					Binders:    "∀w:prod(num, num).",
					Hypotheses: []string{"w ∈ slot_positions(L)"},
					Conclusion: "group_homomorphism(X, A(fst(w)), «coordinate»(w)) ∧ " +
						"group_homomorphism(X, Q, «coordinate»(w))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Nat, Nat]]("w")
					active := b.Assume()
					i := b.TermAs[Nat]("fst(w)")
					position := b.Unfolded(active, SlotPositionsDef)
					bounds := b.Have(
						"Only a remainder can occur at the final index",
						"fst(w) ≤ L ∧ (snd(w) = 0 ⇒ fst(w) < L)",
						BySets(position, pairs.Fst, pairs.Snd, nat_order.LessEqOfLessThan, nat_arith.OneNotZero))
					projection := b.Have(
						"The tag selects a lift or a remainder in the same factor",
						"group_homomorphism(X, A(fst(w)), «coordinate»(w))",
						By(bounds, lifts.At(i), remainders.At(i)))
					id := b.TermAs[Fun[Nat, Nat]]("λz:num. z")
					b.Show(
						"The inclusion into Q preserves the coordinate value",
						By(
							bounds,
							factors.At(i),
							group_homomorphism.ComposeHom.Read(projection).At(Q, id),
							functions.ComposeApply.At(id, b.TermAs[Fun[Nat, Nat]]("«coordinate»(w)"))))
				}))
			maps := a.Have(
				"Each projected lift is additive",
				"∀i:num. i < L ⇒ group_homomorphism(X, «additive», «projected»(i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inside := b.Assume()
					lift := b.TermAs[Fun[Nat, Nat]]("λx:num. U(x, i)")
					b.Show(
						"Compose the lift coordinate with its projection to the field",
						By(
							Normalized,
							inside,
							lifts.At(i),
							projections.At(i),
							group_homomorphism.ComposeHom.At(
								X, A.Apply(i), lift, b.TermAs[GroupOps[Nat]]("«additive»"), π.Apply(i)),
							functions.ComposeApply.At(π.Apply(i), lift)))
				}))
			source := abelian_group.GroupOn.Read(parts[0])
			φ, vector := a.ObtainAs[Fun[Nat, Nat]](
				"Assemble the projected lifts into one map to the vector code",
				"∃φ:(num → num). "+
					"    group_homomorphism(X, V, φ) ∧ "+
					"    (∀x i:num. x ∈ X.carrier ∧ i < L ⇒ ψ(φ(x), i) = «projected»(i, x))",
				By(source, vectors, maps, VectorCodingMap.At(F, L, X, V, ψ, a.TermAs[Op[Nat]]("«projected»"))))
			u := a.TermAs[Fun2[Prod[Nat, Nat], Nat, Nat]]("«coordinate»")
			a.Take(X)
			a.Take(u)
			a.Take(a.TermAs[Fun[Nat, Nat]](
				"λx:num. module_sum(Q.mul, Q.one, slot_positions(L), λw:prod(num, num). «coordinate»(w, x))"))
			a.Take(φ)
			a.Show(
				"The tags recover both lists and the finite sum of the slot maps is a homomorphism into Q",
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(nat_arith.OneNotZero)),
				By(
					source,
					parts[1],
					tagged,
					vector,
					coding,
					ambient,
					RawSlotRouting.At(L),
					module_homomorphism.FiniteSumHom.At(X, Q, a.TermAs[Set[Prod[Nat, Nat]]]("slot_positions(L)"), u)))
		}),
})}
