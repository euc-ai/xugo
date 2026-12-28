package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotFibers identifies the fibers of the total and the degree-j label
// on each level set of the correction. The slot laws give the comparison
// at every index in a single large set of contexts.
var RawSlotFibers = rawSlotFibersThm{family.Add(registry.ProofEntry{
	Name: "RawSlotFibers",
	Key:  "prop_426296d209e005c7",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀C:(D → cone_context(A)). " +
			"∀L j:num. " +
			"∀h z:real. " +
			"∀Q Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f:(prod(num, num) → D → (num → num) → num). " +
			"∀τ:(num → num). " +
			"∀R:group_ops(num). " +
			"∀ι:(num → num). " +
			"∀x c:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"abelian_group_on(Q)",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"fst(I) < snd(I)",
			"group_homomorphism(Q, Y, τ)",
			"j < L",
			"abelian_group_on(R)",
			"finite(R.carrier)",
			"injective_on(R.carrier, ι)",
			"«values» ∈ U",
		},
		Conclusion: "«fibers» ∈ U",
		Abbrev: Abbrev{
			{Name: "rest", Text: "delete({v:prod(num, num) | v ∈ slot_positions(L) ∧ fst(v) ≤ j}, (j, 0))"},
			{Name: "correction", Text: "λi:D. λu:(num → num). " +
				"    module_sum(Y.mul, Y.one, «rest», λv:prod(num, num). τ(f(v, i, u)))"},
			{Name: "slotLaws", Text: "λi:D. ∀u:(num → num). " +
				"    u ∈ cone_assignments(C(i)) ⇒ " +
				"    x(i, u) = τ(module_sum(Q.mul, Q.one, slot_positions(L), λv:prod(num, num). f(v, i, u))) ∧ " +
				"    c(i, u) ∈ R.carrier ∧ " +
				"    τ(f((j, 0), i, u)) = ι(c(i, u)) ∧ " +
				"    (∀v:prod(num, num). " +
				"        v ∈ slot_positions(L) ⇒ f(v, i, u) ∈ Q.carrier ∧ (j < fst(v) ⇒ τ(f(v, i, u)) = Y.one))"},
			{Name: "values", Text: "{i:D | «slotLaws»(i)}"},
			{Name: "fibers", Text: "{i:D | " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(Y) ∧ " +
				"    finite(Y.carrier) ∧ " +
				"    abelian_group_on(R) ∧ " +
				"    finite(R.carrier) ∧ " +
				"    depth_site(h - &j / &L * z) ∈ vec_plane ∧ " +
				"    (∀a b:(num → num). " +
				"        a ∈ cone_assignments(C(i)) ∧ " +
				"        b ∈ cone_assignments(C(i)) ∧ " +
				"        «correction»(i, a) = «correction»(i, b) ⇒ " +
				"        (x(i, a) = x(i, b) ⇔ c(i, a) = c(i, b)))}"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			C *Arrow[D, ConeContext[A]],
			L, j *Expr[Nat],
			h, z *Expr[Real],
			Q, Y *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			f *Expr[Fun3[Prod[Nat, Nat], D, Fun[Nat, Nat], Nat]],
			τ *Arrow[Nat, Nat],
			R *Expr[GroupOps[Nat]],
			ι *Arrow[Nat, Nat],
			x, c *Arrow2[D, Fun[Nat, Nat], Nat],
			ultra, groupQ, groupY, finiteY, interval, hom, below, groupR, finiteR, injective, large Fact,
		) {
			readback := arg.Have(
				"At an index satisfying the slot laws, a common correction lets the total distinguish the labels",
				Statement{
					Binders: "∀i:D. ∀a b:(num → num).",
					Hypotheses: []string{
						"«slotLaws»(i)",
						"a ∈ cone_assignments(C(i))",
						"b ∈ cone_assignments(C(i))",
						"«correction»(i, a) = «correction»(i, b)",
					},
					Conclusion: "x(i, a) = x(i, b) ⇔ c(i, a) = c(i, b)",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					a, b := d.FixAs[Fun[Nat, Nat]]("a"), d.FixAs[Fun[Nat, Nat]]("b")
					pair := d.Conjuncts(
						d.Assume(),
						"Slot laws for all assignments",
						"First assignment",
						"Second assignment",
						"Equal corrections")
					laws := pair[0]
					first := d.TermAs[Fun[Prod[Nat, Nat], Nat]]("λv:prod(num, num). f(v, i, a)")
					second := d.TermAs[Fun[Prod[Nat, Nat], Nat]]("λv:prod(num, num). f(v, i, b)")
					labels := d.TermAs[Set[Nat]]("R.carrier")
					d.Show(
						"Apply slot readback to the two assignments at this index",
						By(
							below,
							groupQ,
							groupY,
							hom,
							injective,
							laws.At(a),
							laws.At(b),
							pair[1],
							pair[2],
							pair[3],
							RawSlotReadback.At(L, j, Q, Y, τ, first, second, labels, ι, c.Apply(i, a), c.Apply(i, b))))
				}))
			inside := arg.Have(
				"The marked depth lies in the plane and the comparison holds on every correction fiber",
				"«values» ⊆ «fibers»",
				BySets(
					groupR,
					groupY,
					finiteR,
					finiteY,
					interval,
					readback,
					plane_sector.DepthSiteInPlane.At(arg.TermAs[Real]("h - &j / &L * z"))))
			arg.Show(
				"Upward closure gives the fiber comparison on a large set",
				By(ultra, large, inside, ultrafilter.UltraOnDef.At(U)))
		}),
})}
