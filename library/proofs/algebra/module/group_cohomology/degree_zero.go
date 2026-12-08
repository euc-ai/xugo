package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupTuplesZero — The only tuple of length zero is the constant identity sequence.
var GroupTuplesZero = groupTuplesZeroThm{family.Add(registry.ProofEntry{
	Name: "GroupTuplesZero",
	Key:  "prop_6bfc67906fa84932",
	Build: family.Theorem("∀G:group_ops(C). group_tuples(G, 0) = {λj:num. G.one}",
		func(a *Argument, G *Expr[GroupOps[C]]) {
			a.Show(
				"every position of a tuple of length zero is an identity",
				Simp(Fwd(GroupTuplesDef), Fwd(set_basic.Extension)),
				StripQuant(),
				Simp(Fwd(nat_order.LessThanZeroClause), Fwd(nat_order.ZeroLessEq), Fwd(set_basic.InSing)),
				BySets())
		}),
})}

// GroupTupleOne — a member g of G, prepended to the empty tuple, is a
// tuple of length one.
var GroupTupleOne = groupTupleOneThm{family.Add(registry.ProofEntry{
	Name: "GroupTupleOne",
	Key:  "prop_d22c780e92a32b15",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(C). ∀g:C.",
		Hypotheses: []string{"g ∈ G.carrier"},
		Conclusion: "«oneTuple»(g) ∈ group_tuples(G, 1)",
	}, func(a *Argument, G *Expr[GroupOps[C]], g *Expr[C], inGroup Fact) {
		empty := a.TermAs[Fun[Nat, C]]("λj:num. G.one")
		a.Show(
			"the empty tuple is the one tuple of length zero, and g is prepended to it",
			ByArith(
				inGroup,
				GroupTuplesZero.At(G),
				set_basic.InSing.At(empty, empty),
				GroupTuplePrepend.At(G, a.TermAs[Nat]("0"), g, empty)))
	}),
})}

// GroupCoboundaryZeroAt — The coboundary at a one-tuple is the first element's action on the
// value at the empty tuple minus that value.
var GroupCoboundaryZeroAt = groupCoboundaryZeroAtThm{family.Add(registry.ProofEntry{
	Name: "GroupCoboundaryZeroAt",
	Key:  "prop_3e64f3a4c25aa57d",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀c:((num → C) → B). " +
			"∀t:(num → C).",
		Hypotheses: []string{
			"module_on(R, M)",
			"c(«emptyTuple») ∈ M.carrier",
			"t ∈ group_tuples(G, 1)",
		},
		Conclusion: "group_coboundary(R, G, M, act, 0, c, t) = " +
			"act(t(0), c(«emptyTuple»)) + -c(«emptyTuple»)",
		Abbrev: Abbrev{
			{Name: "emptyTuple", Text: "λj:num. G.one"},
			{Name: "faceTerms", Text: "λi:num. " +
				"    alternating_sign(R.one, R.neg, i + 1) • c(group_tuple_face(G, 0, i, t))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		face := ctx.Lemma(
			"∀G:group_ops(C). ∀t:(num → C). group_tuple_face(G, 0, 0, t) = «emptyTuple»",
			func(a *Argument, G *Expr[GroupOps[C]], t *Arrow[Nat, C]) {
				a.Show(
					"the only face drops the first entry and pads with identities",
					Simp(Fwd(GroupTupleFaceDef), Fwd(nat_order.LessThanZeroClause)),
					TrivialNormalized())
			})
		return ctx.Theorem(headline,
			func(
				a *Argument,
				R *Expr[RingOps[A]],
				G *Expr[GroupOps[C]],
				M *Expr[ModuleOps[A, B]],
				act *Arrow2[C, B, B],
				c *Arrow[Fun[Nat, C], B],
				t *Arrow[Nat, C],
				h Fact,
			) {
				parts := a.Conjuncts(
					h,
					"M is a module over R",
					"the empty tuple's value is in M",
					"t is a one-tuple")
				mod, valueIn, tuple := parts[0], parts[1], parts[2]
				sign := a.Have(
					"the sign at the first face is minus one",
					"alternating_sign(R.one, R.neg, 0 + 1) = R.neg(R.one)",
					Simp(Rev(nat_arith.Add1), Fwd(group.AlternatingSignDef)),
					Basic())
				m := a.TermAs[B]("c(«emptyTuple»)")
				minusIn := a.Have(
					"the negative of the empty tuple's value is in M",
					"M.neg(c(«emptyTuple»)) ∈ M.carrier",
					By(valueIn, At(group.InvIn.Read(module.AddGroupOn.Read(mod)), m)))
				term := a.Have(
					"the sole face term is the negative of the empty tuple's value",
					"alternating_sign(R.one, R.neg, 0 + 1) • c(group_tuple_face(G, 0, 0, t)) = M.neg(c(«emptyTuple»))",
					Simp(Fwd(face), Fwd(sign)),
					By(valueIn, At(module.NegOneSmul.Read(mod), m)))
				zero := a.TermAs[Nat]("0")
				singleton := a.TermAs[Set[Nat]]("{0}")
				sum := a.Have(
					"the sum over the singleton is its one signed term",
					"module_sum(M.add, M.zero, {0}, «faceTerms») = M.neg(c(«emptyTuple»))",
					By(
						term,
						minusIn,
						At(
							finite_sum.ModuleSumSingle.Read(module.AddMonoidOn.Read(mod)),
							singleton,
							zero,
							a.TermAs[Fun[Nat, B]]("«faceTerms»")),
						set_basic.InSing.At(zero, zero),
						set_order.SubsetRefl.At(singleton)))
				pastFirst := a.Have(
					"every position of the tail is past the first",
					"∀j:num. 1 ≤ j + 1",
					ByArith())
				tail := a.Have(
					"the tail of a one-tuple is the empty tuple",
					"tuple_drop(1, t) = «emptyTuple»",
					Funext(),
					StripQuant(),
					Simp(Fwd(carrier.TupleDropDef)),
					BySets(tuple, pastFirst, GroupTuplesDef.At(G, a.TermAs[Nat]("1"))))
				a.Show(
					"the first element acts on the empty tail's value, and the face term subtracts it",
					Simp(
						Fwd(GroupCoboundaryDef),
						Fwd(nat_arith.AddLeftZeroClause),
						Fwd(num_segment.BelowClauses),
						Fwd(sum)),
					By(Normalized, tuple, tail))
			})
	}),
})}
