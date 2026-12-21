package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PortBoundaryCongruence — two walks that agree at the indices below n visit
// the same darts there: their boundaries are the images of one set under maps
// agreeing on it.
var PortBoundaryCongruence = portBoundaryCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryCongruence",
	Key:  "prop_9ac195e883d03e9c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ b(i) = c(i)",
		},
		Conclusion: "port_boundary(n, b) = port_boundary(n, c)",
	},
		func(a *Argument, n *Expr[Nat], b, c *Arrow[Nat, Prod[Nat, Nat]], agree Fact) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			onIndices := a.Have(
				"the walks agree on the indices below n",
				"∀i:num. i ∈ {i:num | i < n} ⇒ b(i) = c(i)",
				BySets(agree))
			a.Show(
				"maps agreeing on a set have the same image of it",
				By(
					Normalized,
					onIndices,
					set_image.ImageCongruence.At(b, c, indices),
					port_map.PortBoundaryDef.At(n, b),
					port_map.PortBoundaryDef.At(n, c)))
		}),
})}

// PortDiskCongruence — a walk agreeing below n with an injective boundary walk
// of a disk is again an injective boundary walk of the disk, with the same
// boundary: it visits the same darts in the same order, so a pair of flows
// reads the same boundary values along both.
var PortDiskCongruence = portDiskCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortDiskCongruence",
	Key:  "prop_e9431c43a1036bb7",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ b(i) = c(i)",
			"injective_on({i:num | i < n}, b)",
			"port_disk(V, σ, n, b)",
		},
		Conclusion: "port_boundary(n, b) = port_boundary(n, c) ∧ " +
			"injective_on({i:num | i < n}, c) ∧ " +
			"port_disk(V, σ, n, c)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n *Expr[Nat],
			b, c *Arrow[Nat, Prod[Nat, Nat]],
			agree, injective, disk Fact,
		) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			sameBoundary := a.Have(
				"the two walks visit the same darts",
				"port_boundary(n, b) = port_boundary(n, c)",
				By(agree, At(PortBoundaryCongruence, n, b, c)))
			injectiveC := a.Have(
				"c is injective below n, as b is and they agree there",
				"injective_on({i:num | i < n}, c)",
				Derive(func(sub *Argument) {
					separates := sub.Have(
						"equal values of c below n come from equal indices",
						"∀x y:num. x ∈ {i:num | i < n} ∧ y ∈ {i:num | i < n} ∧ c(x) = c(y) ⇒ x = y",
						Derive(func(inner *Argument) {
							x := inner.FixAs[Nat]("x")
							y := inner.FixAs[Nat]("y")
							equal := inner.Assume()
							below := inner.Have(
								"both indices lie below n",
								"x < n ∧ y < n",
								BySets(equal))
							inner.Show(
								"b takes the same values there, and b is injective",
								By(below, equal, agree.At(x), agree.At(y), injective, functions.InjectiveOnDef.At(indices, b)))
						}))
					sub.Show(
						"so c is injective below n",
						By(separates, functions.InjectiveOnDef.At(indices, c)))
				}))
			diskIdentity := a.Unfolded(disk, port_map.PortDiskDef)
			areaIdentity := a.Have(
				"for two flows on the boundary, the total is the area along c",
				Statement{
					Binders: "∀x y:(prod(num, num) → real).",
					Hypotheses: []string{
						"port_flow(V, σ, port_boundary(n, c), x)",
						"port_flow(V, σ, port_boundary(n, c), y)",
					},
					Conclusion: "port_total(V, x, y) = port_area(n, λi:num. x(c(i)), λi:num. y(c(i)))",
				},
				Derive(func(sub *Argument) {
					x := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("x")
					y := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("y")
					flows := sub.Assume()
					flowsB := sub.Have(
						"x and y are flows on the boundary of b",
						"port_flow(V, σ, port_boundary(n, b), x) ∧ port_flow(V, σ, port_boundary(n, b), y)",
						By(Normalized, sameBoundary, flows))
					values := sub.Have(
						"they read the same boundary values along b and along c",
						"∀i:num. i < n ⇒ x(b(i)) = x(c(i)) ∧ y(b(i)) = y(c(i))",
						By(Normalized, agree))
					sub.Show(
						"the disk identity along b gives the total",
						By(
							diskIdentity.At(x, y),
							flowsB,
							values,
							port_map.PortAreaCongruence.At(
								n,
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(c(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(c(i))"))))
				}))
			diskC := a.Have(
				"so c bounds the disk",
				"port_disk(V, σ, n, c)",
				By(areaIdentity, port_map.PortDiskDef.At(V, σ, n, c)))
			a.Show(
				"the walks share the boundary, and c is injective and bounds the disk",
				By(sameBoundary, injectiveC, diskC))
		}),
})}

// PortBoundaryLabels — an injective walk reads a word x onto the darts: the
// labels summed at the dart of index i are x(i) alone, and a dart off the
// boundary carries none.
var PortBoundaryLabels = portBoundaryLabelsThm{family.Add(registry.ProofEntry{
	Name: "PortBoundaryLabels",
	Key:  "prop_2fabe3f8ecadccd4",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀b:(num → prod(num, num)). ∀x:(num → num).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)",
		},
		Conclusion: "(∀i:num. i < n ⇒ sum({j:num | j < n ∧ b(j) = b(i)}, x) = x(i)) ∧ " +
			"(∀d:prod(num, num). d ∉ port_boundary(n, b) ⇒ sum({j:num | j < n ∧ b(j) = d}, x) = 0)",
	},
		func(a *Argument, n *Expr[Nat], b *Arrow[Nat, Prod[Nat, Nat]], x *Arrow[Nat, Nat], injective Fact) {
			separates := a.Unfolded(injective, functions.InjectiveOnDef)
			a.Show(
				"an injective walk visits each of its darts at one index and no other dart",
				SplitConj(
					Case(
						"the dart of index i is visited at i alone",
						Derive(func(sub *Argument) {
							i := sub.FixAs[Nat]("i")
							below := sub.Assume()
							only := sub.Have(
								"only the index i visits b(i)",
								"{j:num | j < n ∧ b(j) = b(i)} = {i}",
								BySets(below, separates, set_basic.Extension))
							sub.Show(
								"a sum over one index is its term",
								ByArith(only, nat_sum.Clauses, finite_set.FiniteRules, set_basic.NotInEmpty.At(i)))
						})),
					Case(
						"a dart off the boundary is visited at no index",
						Derive(func(sub *Argument) {
							d := sub.FixAs[Prod[Nat, Nat]]("d")
							off := sub.Assume()
							unvisited := sub.Have(
								"no index below n visits d",
								"¬∃i:num. i < n ∧ b(i) = d",
								By(Normalized, off, port_map.PortBoundaryMember.At(n, b, d)))
							none := sub.Have(
								"so no index labels it",
								"{j:num | j < n ∧ b(j) = d} = ∅",
								BySets(unvisited))
							sub.Show(
								"the empty sum is zero",
								By(none, nat_sum.Clauses))
						}))))
		}),
})}
