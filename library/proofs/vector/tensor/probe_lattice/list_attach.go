// list_attach.go — a finite list of readings attached to a context: the
// arity and the congruence of the attachment; a list attached after another
// is the joined list attached at once, its joint cost the sum of the two,
// and it costs at least the seeds of the other; the joint cost of a list of
// one reading is the cost of the reading; the attachment extends the
// context along the identity, and each reading of the list occurs in it;
// lists of values that agree on the assignments read on the variables of
// the context attach alike; a restriction between two bases on the same
// variables carries to the contexts with one list attached; a list of
// tap probes attached to a context whose body at each assignment is a word
// gives a context whose body at each assignment is again a word, in a format
// that is finite and holds its letters where the base's does; and the
// attachment keeps the alphabets and the sectors of the variables of the
// context, so its assignments, read on those variables, are assignments of
// the context.

package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeListAttachArity — a context with readings attached has at least the
// variables of the context: each attachment adds the variables of its probe
// but the first.
var ProbeListAttachArity = probeListAttachArityThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachArity",
	Key:  "prop_1b9c2f85e7b49326",
	Build: family.Theorem(
		"∀K:field_ops(A). "+
			"∀C:cone_context(A). "+
			"∀F:(num → cone_probe(A)). "+
			"∀f:(num → (num → num) → num). "+
			"∀n:num. "+
			"    C.arity ≤ probe_list_attach(K, C, F, f, n).arity",
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			F *Arrow[Nat, ConeProbe[A]],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			n *Expr[Nat],
		) {
			a.Induct(n)
			a.Base(
				"with no reading attached the context is C",
				ByArith(ProbeListAttachDef))
			a.Step(
				"the next attachment adds the variables of its probe but the first",
				func(b *Argument, before Fact) {
					b.Show(
						"so the arity of the next part is that of the part before or more",
						Simp(Fwd(ProbeListAttachDef), Fwd(cone_probe.ProbeAttachDef), Fwd(cone_context.ConeArityDef)),
						ByArith(before))
				})
		}),
})}

// ProbeListAttachCongruence — two lists of readings that agree below n, with
// their values, attach alike: attaching n readings reads only the first n, by
// induction on the readings attached.
var ProbeListAttachCongruence = probeListAttachCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachCongruence",
	Key:  "prop_775ebc12eba927f0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀F G:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ G(i) = F(i) ∧ g(i) = f(i)",
		},
		Conclusion: "probe_list_attach(K, C, G, g, n) = probe_list_attach(K, C, F, f, n)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		F, G *Arrow[Nat, ConeProbe[A]],
		f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		n *Expr[Nat],
		agree Fact,
	) {
		initial := a.Have(
			"every initial part of the two lists attaches alike",
			"∀m:num. m ≤ n ⇒ probe_list_attach(K, C, G, g, m) = probe_list_attach(K, C, F, f, m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Induct(m)
				b.Base(
					"with nothing attached both are C",
					By(ProbeListAttachDef))
				b.Step(
					"the next readings agree and are attached to the same part",
					func(c *Argument, before Fact) {
						inside := c.Assume()
						same := c.Have(
							"the parts before agree, and so do the next readings and their values",
							"probe_list_attach(K, C, G, g, m) = probe_list_attach(K, C, F, f, m) ∧ G(m) = F(m) ∧ g(m) = f(m)",
							ByArith(agree, inside, before))
						c.Show(
							"so the next parts agree",
							By(same, ProbeListAttachDef))
					})
			}))
		a.Show(
			"the whole lists are initial parts of themselves",
			ByArith(initial))
	}),
})}

// ProbeListAttachAppend — attaching the list F of n readings followed by the
// list G at once is attaching G to the context with F attached, the values of
// G read on the variables of the context: the reading n + k of the joined
// list is G(k), and its value, read through the variables of the context
// with F attached and then through those of the context, is read through
// those of the context alone (ProbeListAttachArity,
// cone_context.ConeAssignmentPullTwice).
var ProbeListAttachAppend = probeListAttachAppendThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachAppend",
	Key:  "prop_eb5d2d9740379dab",
	Reading: "The list is the readings of F followed by those of G; each value " +
		"of G is read on the variables of the context, wherever the list is attached.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀F G:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀n k:num.",
		Conclusion: "probe_list_attach(K, C, «joined», «joinedValues», n + k) = " +
			"probe_list_attach(K, probe_list_attach(K, C, F, f, n), G, «laterValues», k)",
		Abbrev: Abbrev{
			{Name: "joined", Text: "λi:num. COND(i < n, F(i), G(i - n))"},
			{Name: "joinedValues", Text: "λi:num. COND(i < n, f(i), g(i - n))"},
			{Name: "laterValues", Text: "λi:num. λx:(num → num). " +
				"    g(i, cone_assignment_pull(C.arity, λi:num. i, x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		F, G *Arrow[Nat, ConeProbe[A]],
		f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		n, k *Expr[Nat],
	) {
		throughBoth := a.Have(
			"an assignment read on the variables of the context with F attached "+
				"and then on those of C, which that context keeps, is read on those of C",
			"∀x:(num → num). "+
				"    cone_assignment_pull(C.arity, "+
				"        λi:num. i, "+
				"        cone_assignment_pull(probe_list_attach(K, C, F, f, n).arity, λi:num. i, x)) = "+
				"    cone_assignment_pull(C.arity, λi:num. i, x)",
			a.ForEach(func(x *Expr[Fun[Nat, Nat]]) Action {
				return By(
					ProbeListAttachArity.At(K, C, F, f, n),
					cone_context.ConeAssignmentPullTwice.At(
						a.TermAs[Nat]("C.arity"),
						a.TermAs[Nat]("probe_list_attach(K, C, F, f, n).arity"),
						x))
			}))
		a.Induct(k)
		a.Base(
			"with no reading of G attached, the joined list attaches as F, with which it agrees below n",
			Simp(Fwd(ProbeListAttachDef)),
			Simp(Fwd(nat_arith.AddZero)),
			By(ProbeListAttachCongruence))
		a.Step(
			"the reading n + k of the joined list is G(k), attached to the same part",
			func(b *Argument, before Fact) {
				position := b.Have(
					"n + k lies past the readings of F, at k among those of G",
					"¬(n + k < n) ∧ n + k - n = k",
					ByArith())
				b.Show(
					"both sides attach G(k) to the same part at the same value",
					Simp(Fwd(nat_arith.AddSuc), Fwd(ProbeListAttachDef)),
					before.Rw(),
					Simp(Fwd(cone_context.ConeAssignmentPullDef)),
					By(b.Unfolded(throughBoth, cone_context.ConeAssignmentPullDef), position))
			})
	}),
})}

// ProbeListCostAppend — the joint cost of a list followed by another is the
// joint cost of the first plus that of the second in the context with the
// first attached: the attachment is one (ProbeListAttachAppend), and the
// seeds of the joined list are those of the first and then those of the
// second (real_sum.BelowSplit).
var ProbeListCostAppend = probeListCostAppendThm{family.Add(registry.ProofEntry{
	Name: "ProbeListCostAppend",
	Key:  "prop_83b20b9c8b249185",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F G:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀n k:num.",
		Conclusion: "probe_list_cost(K, p, C, «joined», «joinedValues», n + k) = " +
			"probe_list_cost(K, p, C, F, f, n) + " +
			"probe_list_cost(K, p, probe_list_attach(K, C, F, f, n), G, «laterValues», k)",
		Abbrev: Abbrev{
			{Name: "joined", Text: "λi:num. COND(i < n, F(i), G(i - n))"},
			{Name: "joinedValues", Text: "λi:num. COND(i < n, f(i), g(i - n))"},
			{Name: "laterValues", Text: "λi:num. λx:(num → num). " +
				"    g(i, cone_assignment_pull(C.arity, λi:num. i, x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		F, G *Arrow[Nat, ConeProbe[A]],
		f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		n, k *Expr[Nat],
	) {
		firstSeeds := a.Have(
			"below n the joined list is F",
			"Σ_{i<n} probe_seed_value(K, p, «joined»(i)) = Σ_{i<n} probe_seed_value(K, p, F(i))",
			By(Normalized, real_sum.Congruence))
		shifted := a.Have(
			"past n it is G",
			"∀i:num. «joined»(n + i) = G(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				position := b.Have(
					"n + i lies past n, at i",
					"¬(n + i < n) ∧ n + i - n = i",
					ByArith())
				b.Show(
					"so the reading there is G(i)",
					By(Normalized, position))
			}))
		laterSeeds := a.Have(
			"so the seeds of the joined list past n are those of G",
			"Σ_{i<k} probe_seed_value(K, p, «joined»(n + i)) = Σ_{i<k} probe_seed_value(K, p, G(i))",
			By(shifted, real_sum.CongruenceEverywhere))
		a.Show(
			"the cone values telescope and the seeds split at n",
			Simp(Fwd(ProbeListCostDef)),
			ByArith(
				firstSeeds,
				laterSeeds,
				At(
					real_sum.BelowSplit, n, k, a.TermAs[Fun[Nat, Real]]("λi:num. probe_seed_value(K, p, «joined»(i))")),
				At(ProbeListAttachAppend, K, C, F, G, f, g, n, k)))
	}),
})}

// ProbeListCostOne — the joint cost of a list of one reading is the cost of
// the reading. The list attaches its probe at the value read on the
// variables of the context, which on an assignment of the context is the
// value itself (cone_context.ConeAssignmentPullIdentity), so the probe costs
// the same at the two values (ProbeCostCongruence); and the seeds of the
// list sum to the one seed (real_sum.ConstBelow).
var ProbeListCostOne = probeListCostOneThm{family.Add(registry.ProofEntry{
	Name: "ProbeListCostOne",
	Key:  "prop_854f8d833f0a1b5a",
	Reading: "The joint cost of a list of one reading is the cost of the reading. The list is " +
		"the constant list of the probe F at the value f, read at its one index 0. A list attaches " +
		"each value read on the variables of the context, so it attaches F at a value that agrees " +
		"with f on the assignments of the context and may differ off them; the hypotheses are " +
		"those under which a cost depends on its value through those assignments alone.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_list_cost(K, p, C, λj:num. F, λj:num. f, 1) = probe_cost(K, p, C, F, f)",
		Abbrev: Abbrev{
			{Name: "oldValue", Text: "λx:(num → num). f(«old»(x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		functional, context, probe, argument Fact,
	) {
		oldValue := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("«oldValue»")
		one := a.Have(
			"one is the successor of zero, on which the list definitions recurse",
			"1 = suc(0)",
			ByArith())
		attached := a.Have(
			"the list of one reading attached is the reading attached at the value read on the variables of C",
			"probe_list_attach(K, C, λj:num. F, λj:num. f, 1) = probe_attach(K, C, F, «oldValue»)",
			By(one, ProbeListAttachDef))
		sameValue := a.Have(
			"on an assignment of C the value read on the variables of C is the value",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ «oldValue»(x) = f(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				assigned := b.Assume()
				b.Show(
					"an assignment pulled along the identity is itself",
					By(
						assigned,
						cone_context.ConeAssignmentPullIdentity.At(C, x),
						cone_context.ConeAssignmentPullDef.At(
							b.TermAs[Nat]("C.arity"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. i"),
							x)))
			}))
		sameCost := a.Have(
			"so the reading costs the same at the two values",
			"probe_cost(K, p, C, F, «oldValue») = probe_cost(K, p, C, F, f)",
			By(
				functional,
				context,
				probe,
				argument,
				sameValue,
				cone_probe.ProbeCostCongruence.At(K, ν, p, X, I, C, F, f, oldValue)))
		a.Show(
			"both costs are the cone value of the attached context less that of C and the one seed",
			ByArith(
				attached,
				sameCost,
				real_sum.ConstBelow.At(a.TermAs[Nat]("1"), a.TermAs[Real]("probe_seed_value(K, p, F)")),
				ProbeListCostDef.At(
					K,
					p,
					C,
					a.TermAs[Fun[Nat, ConeProbe[A]]]("λj:num. F"),
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. f"),
					a.TermAs[Nat]("1")),
				cone_probe.ProbeCostDef.At(K, p, C, F, oldValue)))
	}),
})}

// ProbeListAttachAfter — a list H attached to a context after a list G has
// the cone value at least that of H attached alone plus the seed values of
// G: put H first and G after it (ProbeListCostOrder), so the joint cost of H
// alone is at most that of both, and split the joint costs of the two orders
// at the end of their first list (ProbeListCostAppend).
var ProbeListAttachAfter = probeListAttachAfterThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachAfter",
	Key:  "prop_ad80a90337d972e3",
	Reading: "The readings of G cost nothing below their seeds in any order: attached " +
		"before H they add at least their seed values to the cone value H reaches alone.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀G H:(num → cone_probe(A)). " +
			"∀g h:(num → (num → num) → num). " +
			"∀X Y:(num → group_ops(num)). " +
			"∀I J:(num → prod(real, real)). " +
			"∀n k:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀i:num. i < n ⇒ probe_on(K, ν, X(i), I(i), G(i)) ∧ probe_argument(C, X(i), I(i), g(i))",
			"∀i:num. i < k ⇒ probe_on(K, ν, Y(i), J(i), H(i)) ∧ probe_argument(C, Y(i), J(i), h(i))",
		},
		Conclusion: "cone_value(K, p, probe_list_attach(K, C, H, h, k)) + " +
			"Σ_{i<n} probe_seed_value(K, p, G(i)) ≤ " +
			"cone_value(K, p, probe_list_attach(K, probe_list_attach(K, C, G, g, n), H, «laterValues», k))",
		Abbrev: Abbrev{
			{Name: "laterValues", Text: "λi:num. λx:(num → num). " +
				"    h(i, cone_assignment_pull(C.arity, λi:num. i, x))"},
			// H and then G, with their values, groups and sectors.
			{Name: "H then G", Text: "λi:num. COND(i < k, H(i), G(i - k))"},
			{Name: "h then g", Text: "λi:num. COND(i < k, h(i), g(i - k))"},
			{Name: "Y then X", Text: "λi:num. COND(i < k, Y(i), X(i - k))"},
			{Name: "J then I", Text: "λi:num. COND(i < k, J(i), I(i - k))"},
			// The rotation that reads H then G in the order G then H.
			{Name: "rotation", Text: "λi:num. COND(i < n, k + i, i - n)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		G, H *Arrow[Nat, ConeProbe[A]],
		g, h *Arrow2[Nat, Fun[Nat, Nat], Nat],
		X, Y *Arrow[Nat, GroupOps[Nat]],
		I, J *Arrow[Nat, Prod[Real, Real]],
		n, k *Expr[Nat],
		functional, context, earlier, later Fact,
	) {
		hThenG := a.TermAs[Fun[Nat, ConeProbe[A]]]("«H then G»")
		hThenGValues := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«h then g»")
		attached := a.TermAs[ConeContext[A]]("probe_list_attach(K, C, G, g, n)")
		probes := a.Have(
			"each reading of H and then G is a probe on a value of C",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < n + k"},
				Conclusion: "probe_on(K, ν, «Y then X»(i), «J then I»(i), «H then G»(i)) ∧ " +
					"probe_argument(C, «Y then X»(i), «J then I»(i), «h then g»(i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inside := b.Assume()
				b.Cases(b.TermAs[Bool]("i < k"))
				b.When(
					"a reading of H",
					func(c *Argument, early Fact) {
						c.Show(
							"is one by hypothesis",
							By(later.At(i), early))
					})
				b.Otherwise(
					"a reading of G, at i - k",
					func(c *Argument, late Fact) {
						within := c.Have(
							"which lies below n",
							"i - k < n",
							ByArith(late, inside))
						c.Show(
							"is one by hypothesis",
							By(earlier.At(c.TermAs[Nat]("i - k")), late, within))
					})
			}))
		rotating := a.Have(
			"the rotation maps the n + k positions one-to-one into themselves",
			"(∀i:num. i < n + k ⇒ «rotation»(i) < n + k) ∧ injective_on({i:num | i < n + k}, «rotation»)",
			ByArith(functions.InjectiveOnDef))
		rotated := a.Have(
			"read through the rotation, H then G is G followed by H then G",
			"(λi:num. «H then G»(«rotation»(i))) = (λi:num. COND(i < n, G(i), «H then G»(i - n))) ∧ "+
				"(λi:num. «h then g»(«rotation»(i))) = (λi:num. COND(i < n, g(i), «h then g»(i - n)))",
			Derive(func(b *Argument) {
				position := b.Have(
					"below n the rotation lands past the k readings of H",
					"∀i:num. i < n ⇒ ¬(k + i < k) ∧ k + i - k = i",
					ByArith())
				b.Show(
					"position by position",
					SplitConj(
						Case(
							"for the readings",
							Funext(),
							By(position)),
						Case(
							"for their values",
							Funext(),
							By(position))))
			}))
		initialPart := a.Have(
			"k is at most n + k",
			"k ≤ n + k",
			ByArith())
		order := a.Have(
			"rotating H then G keeps its joint cost, and the cost of H alone is at most that of both",
			"probe_list_cost(K, "+
				"    p, "+
				"    C, "+
				"    λi:num. COND(i < n, G(i), «H then G»(i - n)), "+
				"    λi:num. COND(i < n, g(i), «h then g»(i - n)), "+
				"    n + k) = "+
				"probe_list_cost(K, p, C, «H then G», «h then g», n + k) ∧ "+
				"probe_list_cost(K, p, C, «H then G», «h then g», k) ≤ "+
				"probe_list_cost(K, p, C, «H then G», «h then g», n + k)",
			By(
				functional,
				context,
				probes,
				rotating,
				rotated,
				initialPart,
				At(
					ProbeListCostOrder,
					K,
					ν,
					p,
					C,
					hThenG,
					hThenGValues,
					a.TermAs[Fun[Nat, GroupOps[Nat]]]("«Y then X»"),
					a.TermAs[Fun[Nat, Prod[Real, Real]]]("«J then I»"),
					a.TermAs[Nat]("n + k"),
					a.TermAs[Fun[Nat, Nat]]("«rotation»"),
					k)))
		empty := a.Have(
			"an empty list costs nothing",
			"∀D:cone_context(A). ∀P:(num → cone_probe(A)). ∀q:(num → (num → num) → num). "+
				"    probe_list_cost(K, p, D, P, q, 0) = &0",
			Simp(Fwd(ProbeListCostDef), Fwd(ProbeListAttachDef), Fwd(real_sum.BelowClauses)),
			ByArith())
		both := a.Have(
			"G followed by H then G costs G and then H then G after it",
			"probe_list_cost(K, "+
				"    p, "+
				"    C, "+
				"    λi:num. COND(i < n, G(i), «H then G»(i - n)), "+
				"    λi:num. COND(i < n, g(i), «h then g»(i - n)), "+
				"    n + k) = "+
				"probe_list_cost(K, p, C, G, g, n) + "+
				"probe_list_cost(K, "+
				"    p, "+
				"    probe_list_attach(K, C, G, g, n), "+
				"    «H then G», "+
				"    λi:num. "+
				"        COND(i < k, "+
				"            λx:(num → num). h(i, cone_assignment_pull(C.arity, λi:num. i, x)), "+
				"            λx:(num → num). g(i - k, cone_assignment_pull(C.arity, λi:num. i, x))), "+
				"    k)",
			Derive(func(b *Argument) {
				read := b.Have(
					"a value of H then G read on the variables of C is the value of H or of G so read",
					"(λi:num. λx:(num → num). «h then g»(i, cone_assignment_pull(C.arity, λi:num. i, x))) = "+
						"(λi:num. "+
						"    COND(i < k, "+
						"        λx:(num → num). h(i, cone_assignment_pull(C.arity, λi:num. i, x)), "+
						"        λx:(num → num). g(i - k, cone_assignment_pull(C.arity, λi:num. i, x))))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < k"))
						c.When(
							"for a reading of H",
							func(d *Argument, early Fact) {
								d.Show(
									"its value",
									By(early))
							})
						c.Otherwise(
							"for a reading of G",
							func(d *Argument, late Fact) {
								d.Show(
									"its value",
									By(late))
							})
					}))
				split := b.Simplified(At(ProbeListCostAppend, K, p, C, G, hThenG, g, hThenGValues, n, k), Fwd(read))
				b.Show(
					"the cost splits at n",
					By(split))
			}))
		alone := a.Have(
			"H then G, cut after H, costs H alone",
			"probe_list_cost(K, p, C, «H then G», «h then g», k) = probe_list_cost(K, p, C, H, h, k)",
			ByArith(
				empty,
				a.Simplified(
					At(ProbeListCostAppend, K, p, C, H, G, h, g, k, a.TermAs[Nat]("0")),
					Fwd(nat_arith.AddZero))))
		after := a.Have(
			"and after G, cut after H, it costs H after G",
			"probe_list_cost(K, "+
				"    p, "+
				"    probe_list_attach(K, C, G, g, n), "+
				"    «H then G», "+
				"    λi:num. "+
				"        COND(i < k, "+
				"            λx:(num → num). h(i, cone_assignment_pull(C.arity, λi:num. i, x)), "+
				"            λx:(num → num). g(i - k, cone_assignment_pull(C.arity, λi:num. i, x))), "+
				"    k) = "+
				"probe_list_cost(K, p, probe_list_attach(K, C, G, g, n), H, «laterValues», k)",
			ByArith(
				empty,
				a.Simplified(
					At(
						ProbeListCostAppend,
						K,
						p,
						attached,
						H,
						G,
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«laterValues»"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]](
							"λi:num. λx:(num → num). g(i, cone_assignment_pull(C.arity, λi:num. i, x))"),
						k,
						a.TermAs[Nat]("0")),
					Fwd(nat_arith.AddZero))))
		a.Show(
			"so the joint cost of H alone is at most that of G and of H after it, which is the bound",
			ByArith(
				order,
				both,
				alone,
				after,
				At(ProbeListCostDef, K, p, C, H, h, k),
				At(ProbeListCostDef, K, p, C, G, g, n),
				At(
					ProbeListCostDef,
					K,
					p,
					attached,
					H,
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«laterValues»"),
					k)))
	}),
})}

// ProbeListAttachExtension — attaching the first k readings of a list to a
// context gives an extension of the context along the identity, by induction
// on the readings attached: the next value, read at the old part, is an
// admissible argument of the context reached (ProbeArgumentExtension), which
// its attachment extends (ProbeAttachExtension), and extensions compose.
var ProbeListAttachExtension = probeListAttachExtensionThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachExtension",
	Key:  "prop_c698df752f936ce3",
	Reading: "Attaching a finite list of readings to a context gives an extension of " +
		"the context along the identity, each value read on the variables of the context.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
		},
		Conclusion: "cone_extension(K, ν, C, probe_list_attach(K, C, F, f, k), λi:num. i)",
		Abbrev: Abbrev{
			{Name: "carried", Text: "λn:num. λx:(num → num). " +
				"    f(n, cone_assignment_pull(C.arity, λi:num. i, x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		C *Expr[ConeContext[A]],
		context Fact,
		F *Arrow[Nat, ConeProbe[A]],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		X *Arrow[Nat, GroupOps[Nat]],
		I *Arrow[Nat, Prod[Real, Real]],
		k *Expr[Nat],
		readings Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		initial := a.Have(
			"every initial part of the list attached extends C",
			"∀n:num. n ≤ k ⇒ cone_extension(K, ν, C, probe_list_attach(K, C, F, f, n), λi:num. i)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Induct(n)
				b.Base(
					"with no reading attached the context is itself, which it extends",
					By(Normalized, context, isField, ProbeListAttachDef, cone_context.ConeExtensionSelf))
				b.Step(
					"the next reading attached extends the part before it, and so C",
					func(c *Argument, before Fact) {
						inside := c.Assume()
						reached := c.Have(
							"the part before extends C, and the next reading is a probe on a value of C",
							"cone_extension(K, ν, C, probe_list_attach(K, C, F, f, n), λi:num. i) ∧ "+
								"probe_on(K, ν, X(n), I(n), F(n)) ∧ "+
								"probe_argument(C, X(n), I(n), f(n))",
							ByArith(readings, inside, before))
						parts := c.Conjuncts(
							reached,
							"the part before",
							"the probe",
							"the argument")
						extended, probe, argument := parts[0], parts[1], parts[2]
						carried := c.Have(
							"read at the old part, the value is an admissible argument of the part before",
							"probe_argument(probe_list_attach(K, C, F, f, n), X(n), I(n), «carried»(n))",
							By(argument, extended, cone_probe.ProbeArgumentExtension))
						attached := c.Have(
							"its attachment extends the part before",
							"cone_extension(K, "+
								"    ν, "+
								"    probe_list_attach(K, C, F, f, n), "+
								"    probe_attach(K, probe_list_attach(K, C, F, f, n), F(n), «carried»(n)), "+
								"    λi:num. i)",
							By(
								valuation,
								carried,
								extended,
								probe,
								cone_probe.ProbeAttachExtension,
								cone_context.ConeExtensionDef))
						next := c.Have(
							"which is the next part",
							"probe_list_attach(K, C, F, f, suc(n)) = "+
								"probe_attach(K, probe_list_attach(K, C, F, f, n), F(n), «carried»(n))",
							Simp(Fwd(ProbeListAttachDef), Fwd(cone_context.ConeAssignmentPullDef)),
							Refl())
						c.Show(
							"so the next part extends C, along the identity twice",
							By(
								next,
								extended,
								attached,
								isField,
								cone_context.ConeExtensionCompose.At(
									K,
									ν,
									C,
									c.TermAs[ConeContext[A]]("probe_list_attach(K, C, F, f, n)"),
									c.TermAs[ConeContext[A]](
										"probe_attach(K, probe_list_attach(K, C, F, f, n), F(n), «carried»(n))"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. i"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
					})
			}))
		a.Show(
			"the whole list is an initial part of itself",
			ByArith(initial))
	}),
})}

// ProbeListAttachOccurs — the reading k of a list of n attached to a context
// occurs in the attachment of the whole list, at its value read on the
// variables of the context, and that value is admissible there. The reading
// occurs in its own attachment (ProbeAttachExtension); each later attachment
// extends the part reached, so the occurrence persists (ProbeOccurrencePull),
// by induction on the parts; a value of the variables of the context reads
// the same through every part, whose variables include those of the context
// (ProbeListAttachArity); and it is admissible in every part, which extends
// the context (ProbeArgumentExtension).
var ProbeListAttachOccurs = probeListAttachOccursThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachOccurs",
	Key:  "prop_5c8a72a5c4fe7ade",
	Reading: "Each reading of a finite list attached to a context occurs in " +
		"the attachment of the whole list, on its value read on the variables " +
		"of the context, and that value is an admissible argument there.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀n k:num.",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"∀i:num. i < n ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
			"k < n",
		},
		Conclusion: "probe_occurs(K, probe_list_attach(K, C, F, f, n), F(k), «carried»(k)) ∧ " +
			"probe_argument(probe_list_attach(K, C, F, f, n), X(k), I(k), «carried»(k))",
		Abbrev: Abbrev{
			{Name: "carried", Text: "λq:num. λx:(num → num). " +
				"    f(q, cone_assignment_pull(C.arity, λi:num. i, x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		C *Expr[ConeContext[A]],
		context Fact,
		F *Arrow[Nat, ConeProbe[A]],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		X *Arrow[Nat, GroupOps[Nat]],
		I *Arrow[Nat, Prod[Real, Real]],
		n *Expr[Nat],
		readings Fact,
		k *Expr[Nat],
		inList Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		parts := a.Have(
			"every initial part of the list attached extends C",
			"∀m:num. m ≤ n ⇒ cone_extension(K, ν, C, probe_list_attach(K, C, F, f, m), λi:num. i)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				within := b.Assume()
				earlier := b.Have(
					"the readings before m are probes on admissible values of C",
					"∀i:num. i < m ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
					ByArith(readings, within))
				b.Show(
					"so their attachment extends C",
					By(valuation, context, earlier, At(ProbeListAttachExtension, K, ν, C, F, f, X, I, m)))
			}))
		through := a.Have(
			"a value of the variables of C reads the same through every initial part",
			"∀m q:num. "+
				"    (λx:(num → num). "+
				"        «carried»(q, "+
				"            cone_assignment_pull(probe_list_attach(K, C, F, f, m).arity, λi:num. i, x))) = "+
				"    «carried»(q)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.FixAs[Nat]("q")
				pulls := b.Have(
					"the part m keeps the variables of C, so read through the part they are read directly",
					"∀x:(num → num). "+
						"    cone_assignment_pull(C.arity, "+
						"        λi:num. i, "+
						"        cone_assignment_pull(probe_list_attach(K, C, F, f, m).arity, λi:num. i, x)) = "+
						"    cone_assignment_pull(C.arity, λi:num. i, x)",
					b.ForEach(func(x *Expr[Fun[Nat, Nat]]) Action {
						return By(
							ProbeListAttachArity.At(K, C, F, f, m),
							cone_context.ConeAssignmentPullTwice.At(
								b.TermAs[Nat]("C.arity"),
								b.TermAs[Nat]("probe_list_attach(K, C, F, f, m).arity"),
								x))
					}))
				b.Show(
					"and so the value reads the same",
					By(pulls))
			}))
		occurs := a.Have(
			"the reading k occurs in every part from its own attachment on",
			"∀m:num. k < m ∧ m ≤ n ⇒ probe_occurs(K, probe_list_attach(K, C, F, f, m), F(k), «carried»(k))",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Induct(m)
				b.Base(
					"no reading is attached in the empty part",
					ByArith())
				b.Step(
					"the next attachment holds the reading k, as its own reading or carried from the part before",
					func(c *Argument, before Fact) {
						inside := c.Assume()
						bound := c.Have(
							"the part before is a part of the list",
							"m ≤ n",
							ByArith(inside))
						reached := c.Have(
							"the part before extends C, and the next reading is a probe on an admissible value of C",
							"cone_extension(K, ν, C, probe_list_attach(K, C, F, f, m), λi:num. i) ∧ "+
								"probe_on(K, ν, X(m), I(m), F(m)) ∧ "+
								"probe_argument(C, X(m), I(m), f(m))",
							ByArith(readings, parts, inside))
						carried := c.Have(
							"read at the old part, the next value is admissible in the part before",
							"probe_argument(probe_list_attach(K, C, F, f, m), X(m), I(m), «carried»(m))",
							By(reached, cone_probe.ProbeArgumentExtension))
						attached := c.Have(
							"its attachment extends the part before, and the next reading occurs in it",
							"cone_extension(K, "+
								"    ν, "+
								"    probe_list_attach(K, C, F, f, m), "+
								"    probe_attach(K, probe_list_attach(K, C, F, f, m), F(m), «carried»(m)), "+
								"    λi:num. i) ∧ "+
								"probe_occurs(K, "+
								"    probe_attach(K, probe_list_attach(K, C, F, f, m), F(m), «carried»(m)), "+
								"    F(m), "+
								"    λx:(num → num). "+
								"        «carried»(m, cone_assignment_pull(probe_list_attach(K, C, F, f, m).arity, λi:num. i, x)))",
							By(valuation, reached, carried, cone_probe.ProbeAttachExtension, cone_context.ConeExtensionDef))
						next := c.Have(
							"which is the next part",
							"probe_list_attach(K, C, F, f, suc(m)) = "+
								"probe_attach(K, probe_list_attach(K, C, F, f, m), F(m), «carried»(m))",
							Simp(Fwd(ProbeListAttachDef), Fwd(cone_context.ConeAssignmentPullDef)),
							Refl())
						c.Cases(c.TermAs[Bool]("k = m"))
						c.When(
							"the reading k is the one attached",
							func(d *Argument, same Fact) {
								d.Show(
									"so it occurs in its own attachment, its value read through the part before",
									next.Rw(),
									By(same, attached, through.At(m, m)))
							})
						c.Otherwise(
							"the reading k was attached before",
							func(d *Argument, other Fact) {
								earlier := d.Have(
									"so k < m",
									"k < m",
									ByArith(other, inside))
								held := d.Have(
									"the reading k occurs in the part before, a probe on an admissible value of C",
									"probe_occurs(K, probe_list_attach(K, C, F, f, m), F(k), «carried»(k)) ∧ "+
										"probe_on(K, ν, X(k), I(k), F(k)) ∧ "+
										"probe_argument(C, X(k), I(k), f(k))",
									By(before, earlier, bound, readings.At(k), inList))
								admissible := d.Have(
									"read at the old part, its value is admissible in the part before",
									"probe_argument(probe_list_attach(K, C, F, f, m), X(k), I(k), «carried»(k))",
									By(held, reached, cone_probe.ProbeArgumentExtension))
								d.Show(
									"so it occurs in the extension, its value read through the part before",
									next.Rw(),
									By(
										held,
										attached,
										admissible,
										through.At(m, k),
										isField,
										At(
											ProbeOccurrencePull,
											K,
											ν,
											d.TermAs[GroupOps[Nat]]("X(k)"),
											d.TermAs[Prod[Real, Real]]("I(k)"),
											d.TermAs[ConeContext[A]]("probe_list_attach(K, C, F, f, m)"),
											d.TermAs[ConeProbe[A]]("F(k)"),
											d.TermAs[Fun[Fun[Nat, Nat], Nat]]("«carried»(k)"),
											d.TermAs[ConeContext[A]]("probe_attach(K, probe_list_attach(K, C, F, f, m), F(m), «carried»(m))"),
											d.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
							})
					})
			}))
		whole := a.Have(
			"the reading k is admissible in C, and the whole list extends C",
			"probe_argument(C, X(k), I(k), f(k)) ∧ "+
				"cone_extension(K, ν, C, probe_list_attach(K, C, F, f, n), λi:num. i)",
			ByArith(readings, parts, inList))
		a.Show(
			"the reading k occurs in the whole attachment, on an admissible value",
			SplitConj(
				Case(
					"it occurs there",
					ByArith(occurs, inList)),
				Case(
					"its value is admissible there",
					By(whole, cone_probe.ProbeArgumentExtension))))
	}),
})}

// ProbeListAttachReadsOld — attaching a list of readings reads each value at
// the old part of the assignment, its pull along the identity to the variables
// of the context; two lists of values that agree at the old part of every
// assignment attach alike. By induction on the readings attached: the next
// value is read at the old part, where the two agree.
var ProbeListAttachReadsOld = probeListAttachReadsOldThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachReadsOld",
	Key:  "prop_c081336a398ab184",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀k:num.",
		Hypotheses: []string{
			"∀i:num. ∀x:(num → num). i < k ⇒ g(i, «old»(x)) = f(i, «old»(x))",
		},
		Conclusion: "probe_list_attach(K, C, F, g, k) = probe_list_attach(K, C, F, f, k)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		F *Arrow[Nat, ConeProbe[A]],
		f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
	) {
		k := a.Binder("k")
		a.Induct(k)
		a.Base(
			"with nothing attached both are C",
			func(b *Argument) {
				b.Assume()
				b.Show(
					"by the definition of the attachment",
					By(ProbeListAttachDef))
			})
		a.Step(
			"the next reading is attached to the same context at the same value",
			func(b *Argument, before Fact) {
				agree := b.Assume()
				kN := b.TermAs[Nat]("k")
				below := b.Have(
					"the values below k agree at the cut assignments",
					"∀i:num. ∀x:(num → num). i < k ⇒ g(i, «old»(x)) = f(i, «old»(x))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						x := c.FixAs[Fun[Nat, Nat]]("x")
						inside := c.Assume()
						c.Show(
							"each lies below suc(k) too",
							ByArith(inside, agree.At(i, x)))
					}))
				same := b.Have(
					"so the lists before attach alike",
					"probe_list_attach(K, C, F, g, k) = probe_list_attach(K, C, F, f, k)",
					By(below, before))
				value := b.Have(
					"and the value k is read alike at the cut assignments",
					"(λx:(num → num). g(k, «old»(x))) = (λx:(num → num). f(k, «old»(x)))",
					Derive(func(c *Argument) {
						c.Do(Funext())
						x := c.FixAs[Fun[Nat, Nat]]("x")
						c.Show(
							"by the agreement at k",
							ByArith(agree.At(kN, x)))
					}))
				b.Show(
					"the next attachment is the same reading at the same value on the same context",
					Simp(Fwd(ProbeListAttachDef)),
					same.Rw(),
					value.Rw(),
					Basic())
			})
	}),
})}

// ProbeListAttachBaseRestriction — the bodies of a context C restrict through
// truncations to those of a context D on the same variables; then, with one
// list of readings attached to each, the two attachments have the same
// variables and the bodies of the attachment to C restrict to those of the
// attachment to D. By induction on the readings attached: with none attached
// the attachments are the bases; the next reading is attached to two contexts
// (ProbeListAttachExtension) on the same variables, with the restriction
// between them, and the reading's value, read at the old part, is an argument
// of the attachment to C, carried along the identity
// (cone_probe.ProbeArgumentExtension), so one more reading keeps the variables
// the same (cone_probe.ProbeAttachSameVariables) and the restriction
// (cone_probe.ProbeAttachBaseRestriction).
var ProbeListAttachBaseRestriction = probeListAttachBaseRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachBaseRestriction",
	Key:  "prop_546e7384a42325fe",
	Reading: "The readings are probes with admissible arguments on C, each value " +
		"read on the variables of its base; D shares those variables, so the same list " +
		"attaches to D. The restriction between the attachments is over the assignments " +
		"of the attachment to C, which the attachment to D shares, on sites of the plane.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀S:set(num → real). " +
			"∀k:num.",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_same_variables(C, D)",
			"S ⊆ vec_plane",
			"truncation_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    cone_assignments(C), " +
				"    λx:(num → num). D.body(x), " +
				"    D.site, " +
				"    λx:(num → num). C.body(x), " +
				"    C.site)",
			"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
		},
		Conclusion: "cone_same_variables(«listC», «listD») ∧ " +
			"(∃T:set(num → real). " +
			"    T ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        T, " +
			"        cone_assignments(«listC»), " +
			"        λx:(num → num). «listD».body(x), " +
			"        «listD».site, " +
			"        λx:(num → num). «listC».body(x), " +
			"        «listC».site))",
		Abbrev: Abbrev{
			// The two attachments of the list; the value of the reading k, read at the old
			// part of an assignment; and the reading k attached to each attachment.
			{Name: "listC", Text: "probe_list_attach(K, C, F, f, k)"},
			{Name: "listD", Text: "probe_list_attach(K, D, F, f, k)"},
			{Name: "oldValue", Text: "λx:(num → num). f(k, «old»(x))"},
			{Name: "nextC", Text: "probe_attach(K, «listC», F(k), «oldValue»)"},
			{Name: "nextD", Text: "probe_attach(K, «listD», F(k), «oldValue»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		C, D *Expr[ConeContext[A]],
		F *Arrow[Nat, ConeProbe[A]],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		X *Arrow[Nat, GroupOps[Nat]],
		I *Arrow[Nat, Prod[Real, Real]],
		S *Expr[Set[Fun[Nat, Real]]],
		contextC, contextD, same, planeS, base Fact,
	) {
		k := a.Binder("k")
		a.Induct(k)
		a.Base(
			"with no reading attached the attachments are the bases, "+
				"which have the same variables and restrict on the given sites",
			func(b *Argument) {
				b.Assume()
				b.Do(Simp(Fwd(ProbeListAttachDef)))
				b.Do(SplitConjAll(
					Case(
						"the bases have the same variables",
						By(same)),
					Case(
						"the bodies of C restrict to those of D on the given sites",
						Witness(S),
						By(planeS, base))))
			})
		a.Step(
			"one more reading, attached to the two attachments of the list before it",
			func(b *Argument, before Fact) {
				probes := b.Assume()
				shared := b.Conjuncts(
					b.Unfolded(same, cone_context.ConeSameVariablesDef),
					"D has the arity of C",
					"and, at each variable of C, the alphabet and the sector of C")
				arity := shared[0]
				kN := b.TermAs[Nat]("k")
				listC := b.TermAs[ConeContext[A]]("«listC»")
				listD := b.TermAs[ConeContext[A]]("«listD»")
				groupK := b.TermAs[GroupOps[Nat]]("X(k)")
				sectorK := b.TermAs[Prod[Real, Real]]("I(k)")
				readingK := b.TermAs[ConeProbe[A]]("F(k)")
				oldValue := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«oldValue»")
				probesBelow := b.Have(
					"the readings below k are probes with admissible arguments on C",
					"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(C, X(i), I(i), f(i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"each lies below suc(k) too",
							ByArith(below, probes.At(i)))
					}))
				listBefore := b.Conjuncts(
					b.Have(
						"so by induction the attachments of the list before have the same "+
							"variables, and their bodies restrict on some sites of the plane",
						"cone_same_variables(«listC», «listD») ∧ "+
							"(∃T:set(num → real). "+
							"    T ⊆ vec_plane ∧ "+
							"    truncation_restriction(K, "+
							"        ν, "+
							"        T, "+
							"        cone_assignments(«listC»), "+
							"        λx:(num → num). «listD».body(x), "+
							"        «listD».site, "+
							"        λx:(num → num). «listC».body(x), "+
							"        «listC».site))",
						By(probesBelow, before)),
					"the attachments of the list before have the same variables",
					"and the bodies of the attachment to C restrict to "+
						"those of the attachment to D on some sites of the plane")
				sameBefore := listBefore[0]
				R, onR := b.UnpackAs[Set[Fun[Nat, Real]]](listBefore[1], "R")
				restricted := b.Conjuncts(
					onR,
					"the sites R lie in the plane",
					"and the bodies restrict there")
				probeK := b.Conjuncts(
					b.Have(
						"the reading k is a probe with an admissible argument on C",
						"probe_on(K, ν, X(k), I(k), F(k)) ∧ probe_argument(C, X(k), I(k), f(k))",
						ByArith(probes.At(kN))),
					"the probe",
					"its argument")
				probesOnD := b.Have(
					"the readings below k have admissible arguments on D, which has the variables of C",
					"∀i:num. i < k ⇒ probe_on(K, ν, X(i), I(i), F(i)) ∧ probe_argument(D, X(i), I(i), f(i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"by the same variables",
							By(
								below,
								probesBelow.At(i),
								same,
								cone_probe.ProbeArgumentSameVariables.At(
									C, D, X.Apply(i), I.Apply(i), c.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)"))))
					}))
				extendsC := b.Have(
					"the attachment of the list before extends C along the identity",
					"cone_extension(K, ν, C, «listC», λi:num. i)",
					By(valuation, contextC, probesBelow, ProbeListAttachExtension.At(K, ν, C, F, f, X, I, kN)))
				contextListC := b.Have(
					"so it is a context",
					"cone_context_on(K, ν, «listC»)",
					By(extendsC, cone_context.ConeExtensionDef))
				contextListD := b.Have(
					"and so is the attachment to D",
					"cone_context_on(K, ν, «listD»)",
					By(
						valuation,
						contextD,
						probesOnD,
						ProbeListAttachExtension.At(K, ν, D, F, f, X, I, kN),
						cone_context.ConeExtensionDef))
				argumentK := b.Have(
					"the value of the reading k, read at the old part, "+
						"is an admissible argument of the attachment to C",
					"probe_argument(«listC», X(k), I(k), «oldValue»)",
					By(
						extendsC,
						probeK[1],
						cone_probe.ProbeArgumentExtension.At(
							K,
							ν,
							C,
							listC,
							b.TermAs[Fun[Nat, Nat]]("λi:num. i"),
							groupK,
							sectorK,
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(k)"))))
				restrictsNext := b.Have(
					"attaching the reading k to both keeps the restriction, on some sites of the plane",
					"∃T:set(num → real). "+
						"    T ⊆ vec_plane ∧ "+
						"    truncation_restriction(K, "+
						"        ν, "+
						"        T, "+
						"        cone_assignments(«nextC»), "+
						"        λx:(num → num). «nextD».body(x), "+
						"        «nextD».site, "+
						"        λx:(num → num). «nextC».body(x), "+
						"        «nextC».site)",
					By(
						valuation,
						contextListC,
						contextListD,
						sameBefore,
						probeK[0],
						argumentK,
						restricted[0],
						restricted[1],
						cone_probe.ProbeAttachBaseRestriction.At(
							K, ν, groupK, sectorK, listC, listD, readingK, oldValue, R)))
				sameNext := b.Have(
					"and the two attachments of the reading have the same variables",
					"cone_same_variables(«nextC», «nextD»)",
					By(sameBefore, cone_probe.ProbeAttachSameVariables.At(K, listC, listD, readingK, oldValue)))
				unfoldC := b.Have(
					"the list of suc(k) readings attached to C is the reading k attached to the list before",
					"probe_list_attach(K, C, F, f, suc(k)) = «nextC»",
					By(ProbeListAttachDef))
				unfoldD := b.Have(
					"and likewise for D, the value read at the old part cut at the arity of C",
					"probe_list_attach(K, D, F, f, suc(k)) = «nextD»",
					arity.RwRev(),
					By(ProbeListAttachDef))
				b.Show(
					"the two attachments of the reading k are the two lists at suc(k)",
					unfoldC.Rw(),
					unfoldD.Rw(),
					By(sameNext, restrictsNext))
			})
	}),
})}

// ProbeTapListBody — the first k taps of a list, the tap j on the group X(j)
// across the sector I(j) at the site a(j) of the value g(j), attached to a
// context whose body at each assignment is the word of its letters on its
// legs: the attachment has the variables of the context, and so its
// assignments (cone_context.ConeAssignmentsSameVariables), has k more legs,
// the leg C.legs + j at the site a(j), and its body at an assignment is the
// word carrying the base's letters on the first legs and then the label of
// each tapped value, among the labels of its group. By induction on k: one
// more tap attaches the tap's context (cone_probe.ProbeAttachData), which has
// the port for its one variable and so adds none, and whose body is the word
// of the port's label (cone_probe.ProbeTapData), after the word before it
// (tensor_family.SiteJuxtaposeWords); the joined choices are those of the
// word with one more tap (the section blockAppended).
var ProbeTapListBody = probeTapListBodyThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapListBody",
	Key:  "prop_55a3a1b3c24d956e",
	Reading: "The base's letters vanish off its legs and its labels there are the " +
		"one zero label, as a word's do; the taps read their values on the " +
		"assignments of the base, which the attachment shares. Nothing is assumed of " +
		"the groups, the sectors or the sites: the statement is about the record alone.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀L:(num → set(num → num)). " +
			"∀w:((num → num) → num → num → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀a:(num → num → real). " +
			"∀g:(num → (num → num) → num). " +
			"∀k:num.",
		Hypotheses: []string{
			"field_on(K)",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ C.body(x) = site_word(field_ring(K), L, w(x))",
			"∀j:num. C.legs ≤ j ⇒ L(j) = {λm:num. 0}",
			"∀x:(num → num). ∀j:num. x ∈ cone_assignments(C) ∧ C.legs ≤ j ⇒ w(x, j) = λm:num. 0",
		},
		Conclusion: "cone_same_variables(C, «taps») ∧ " +
			"«taps».legs = C.legs + k ∧ " +
			"(∀j:num. j < C.legs + k ⇒ «taps».site(j) = COND(j < C.legs, C.site(j), a(j - C.legs))) ∧ " +
			"(∀x:(num → num). " +
			"    x ∈ cone_assignments(C) ⇒ " +
			"    «taps».body(x) = site_word(field_ring(K), «labelsAt»(k), «lettersAt»(k, x)))",
		Abbrev: Abbrev{
			// The list of taps attached; the labels and the letters of the word with n taps.
			{Name: "taps", Text: "probe_list_attach(K, C, λj:num. probe_tap(K, X(j), I(j), a(j)), g, k)"},
			{Name: "labelsAt", Text: "λn:num. λj:num. " +
				"    COND(j < C.legs, " +
				"        L(j), " +
				"        COND(j < C.legs + n, {number_label(c) | c | c ∈ X(j - C.legs).carrier}, {λm:num. 0}))"},
			{Name: "lettersAt", Text: "λn:num. λx:(num → num). λj:num. " +
				"    COND(j < C.legs, w(x, j), COND(j < C.legs + n, number_label(g(j - C.legs, x)), λm:num. 0))"},
			// The tap k, its value read at the old part of an assignment, and the list with
			// the tap attached.
			{Name: "tapk", Text: "probe_tap(K, X(k), I(k), a(k))"},
			{Name: "oldValue", Text: "λx:(num → num). g(k, «old»(x))"},
			{Name: "next", Text: "probe_attach(K, «taps», «tapk», «oldValue»)"},
			// An assignment of the list with the tap attached, read on the variables of the
			// list before, and the assignment of the tap it reads: the tap's value at the port.
			{Name: "listOld", Text: "λx:(num → num). cone_assignment_pull(«taps».arity, λi:num. i, x)"},
			{Name: "tapAssignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, «oldValue»(«listOld»(x)), x(«taps».arity + i - 1))"},
			// The labels of the tap's one leg, and the letters of its word at an assignment:
			// the label of the tapped value on that leg.
			{Name: "tapLabels", Text: "λj:num. " +
				"    COND(j < 1, {number_label(c) | c | c ∈ X(k).carrier}, {λm:num. 0})"},
			{Name: "tapLetters", Text: "λx:(num → num). λj:num. COND(j < 1, number_label(g(k, x)), λm:num. 0)"},
			// The labels of the groups of the taps, and the letters of the tapped values at an assignment.
			{Name: "groupLabels", Text: "λj:num. {number_label(c) | c | c ∈ X(j).carrier}"},
			{Name: "tappedLetters", Text: "λx:(num → num). λj:num. number_label(g(j, x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A sequence of choices on l legs followed by n blocks, each block one choice,
		// and the one choice z beyond: with one more block placed after the first l + n
		// places, it is the sequence with n + 1 blocks.
		blockAppended := ctx.Lemma(Statement{
			Binders: "∀L c:(num → B). ∀z:B. ∀l n:num.",
			Conclusion: "(λj:num. COND(j < l + n, «blocks»(n, j), COND(j - (l + n) < 1, c(n), z))) = " +
				"«blocks»(suc(n))",
			Abbrev: Abbrev{
				{Name: "blocks", Text: "λn:num. λj:num. COND(j < l, L(j), COND(j < l + n, c(j - l), z))"},
			},
		}, func(
			a *Argument,
			L, c *Arrow[Nat, B],
			z *Expr[B],
			l, n *Expr[Nat],
		) {
			a.Show(
				"place by place",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j < l"))
					b.When(
						"on the first l places both read L",
						func(d *Argument, first Fact) {
							d.Show(
								"such a place is below l + n too: the left side reads "+
									"the sequence with n blocks there, and both read L(j)",
								ByArith(first))
						})
					b.Otherwise(
						"beyond them",
						func(d *Argument, beyondL Fact) {
							d.Cases(d.TermAs[Bool]("j < l + n"))
							d.When(
								"on the places of the first n blocks both read that block",
								func(e *Argument, inBlocks Fact) {
									e.Show(
										"such a place is below l + suc(n) too, and both sides read the block c(j - l)",
										ByArith(beyondL, inBlocks))
								})
							d.Otherwise(
								"on the place of the block n, or beyond every block",
								func(e *Argument, beyondBlocks Fact) {
									e.Cases(e.TermAs[Bool]("j < l + suc(n)"))
									e.When(
										"the place of the block n reads c(n) on both sides",
										func(f *Argument, last Fact) {
											f.Show(
												"the place is l + n",
												ByArith(beyondL, beyondBlocks, last))
										})
									e.Otherwise(
										"beyond every block both read z",
										func(f *Argument, beyondAll Fact) {
											f.Show(
												"from l + suc(n) on the left side is past its appended "+
													"block and the right side past its suc(n) blocks",
												ByArith(beyondL, beyondBlocks, beyondAll))
										})
								})
						})
				}))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			C *Expr[ConeContext[A]],
			L *Arrow[Nat, Set[Fun[Nat, Nat]]],
			w *Arrow2[Fun[Nat, Nat], Nat, Fun[Nat, Nat]],
			X *Arrow[Nat, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			a *Arrow2[Nat, Nat, Real],
			g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			word, labelsOff, lettersOff Fact,
		) {
			k := arg.Binder("k")
			arg.Induct(k)
			arg.Base(
				"with no tap attached the attachment is C, whose word carries "+
					"its letters on its legs and the zero label beyond them",
				func(b *Argument) {
					labels := b.Have(
						"with no tap the labels are those of C, the zero label beyond its legs",
						"«labelsAt»(0) = L",
						Derive(func(c *Argument) {
							// Leg by leg, and at a leg j label by label: the two sets of
							// labels of the leg hold the same labels p.
							c.Do(Funext())
							j := c.FixAs[Nat]("j")
							c.FixAs[Fun[Nat, Nat]]("p")
							c.Cases(c.TermAs[Bool]("j < C.legs"))
							c.When(
								"on a leg of C both read L",
								func(d *Argument, below Fact) {
									d.Show(
										"the labels with no tap are L(j) there, so the label p lies in both sets or in neither",
										By(below))
								})
							c.Otherwise(
								"beyond the legs both are the zero label",
								func(d *Argument, beyond Fact) {
									d.Show(
										"by the labels of C beyond its legs",
										ByArith(beyond, labelsOff.At(j)))
								})
						}))
					letters := b.Have(
						"and the letters at an assignment are those of C, zero beyond its legs",
						"∀x:(num → num). x ∈ cone_assignments(C) ⇒ «lettersAt»(0, x) = w(x)",
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Nat]]("x")
							inside := c.Assume()
							// Leg by leg, and at a leg j place by place: the two letters
							// of the leg, each a label, agree at every place p.
							c.Do(Funext())
							j := c.FixAs[Nat]("j")
							c.FixAs[Nat]("p")
							c.Cases(c.TermAs[Bool]("j < C.legs"))
							c.When(
								"on a leg of C both read the letter of C",
								func(d *Argument, below Fact) {
									d.Show(
										"the letter with no tap is w(x, j) there, read at the place p on both sides",
										By(below))
								})
							c.Otherwise(
								"beyond the legs both are zero",
								func(d *Argument, beyond Fact) {
									d.Show(
										"by the letters of C beyond its legs",
										ByArith(beyond, inside, lettersOff.At(x, j)))
								})
						}))
					b.Show(
						"the attachment of no tap is C: its own variables, its "+
							"legs at their sites, and for body the word with no tap",
						Simp(Fwd(ProbeListAttachDef), Fwd(cone_context.ConeSameVariablesDef)),
						ByArith(word, labels, letters))
				})
			arg.Step(
				"one more tap, attached to the list before it",
				func(b *Argument, before Fact) {
					taps := b.TermAs[ConeContext[A]]("«taps»")
					tapk := b.TermAs[ConeProbe[A]]("«tapk»")
					oldValue := b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«oldValue»")
					unfold := b.Have(
						"the list with suc(k) taps is the tap k attached to the list before",
						"probe_list_attach(K, C, λj:num. probe_tap(K, X(j), I(j), a(j)), g, suc(k)) = «next»",
						By(ProbeListAttachDef))
					listBefore := b.Conjuncts(
						before,
						"the list before has the variables of C",
						"it has k more legs",
						"the leg C.legs + j at the site a(j)",
						"and its body at an assignment is the word with k taps")
					legsBefore, sitesBefore, bodyBefore := listBefore[1], listBefore[2], listBefore[3]
					shared := b.Conjuncts(
						b.Unfolded(listBefore[0], cone_context.ConeSameVariablesDef),
						"the list before has the arity of C",
						"and, at each variable of C, the alphabet and the sector of C")
					arityBefore, variablesBefore := shared[0], shared[1]
					tap := b.Conjuncts(
						cone_probe.ProbeTapData.At(
							K,
							b.TermAs[GroupOps[Nat]]("X(k)"),
							b.TermAs[Prod[Real, Real]]("I(k)"),
							b.TermAs[Fun[Nat, Real]]("a(k)")),
						"the tap k has one variable, the port",
						"with the carrier of its group for alphabet",
						"and its port sector for sector",
						"it has one leg",
						"at its site",
						"its body at an assignment is the word of the label of the port's letter")
					tapArity, tapLegs, tapSite, tapBody := tap[0], tap[3], tap[4], tap[5]
					data := cone_probe.AttachClauses(b, cone_probe.ProbeAttachData.At(K, taps, tapk, oldValue))
					arity := b.Have(
						"the attachment keeps the arity of C, the tap's one variable being its port",
						"«next».arity = C.arity",
						ByArith(data.Arity, arityBefore, tapArity))
					variables := b.Have(
						"and its alphabets and sectors below it",
						"∀i:num. i < C.arity ⇒ «next».alphabet(i) = C.alphabet(i) ∧ «next».sector(i) = C.sector(i)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"below the arity the attachment reads the list before, which reads C",
								By(below, arityBefore, data.Alphabet.At(i), data.Sector.At(i), variablesBefore.At(i)))
						}))
					sameNext := b.Have(
						"so the list with the tap attached has the variables of C",
						"cone_same_variables(C, «next»)",
						Simp(Fwd(cone_context.ConeSameVariablesDef)),
						By(arity, variables))
					legs := b.Have(
						"it has suc(k) more legs than C",
						"«next».legs = C.legs + suc(k)",
						ByArith(data.Legs, legsBefore, tapLegs))
					sites := b.Have(
						"each leg below C.legs at C's site, each tap's leg at its site",
						"∀j:num. j < C.legs + suc(k) ⇒ «next».site(j) = COND(j < C.legs, C.site(j), a(j - C.legs))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Cases(c.TermAs[Bool]("j < C.legs + k"))
							c.When(
								"a leg of the list before, at its site",
								func(d *Argument, inList Fact) {
									d.Show(
										"the attachment reads the list's site there",
										ByArith(inList, legsBefore, data.Site.At(j), sitesBefore.At(j)))
								})
							c.Otherwise(
								"the last leg, the tap's, at a(k)",
								func(d *Argument, beyond Fact) {
									d.Show(
										"the attachment reads the tap's site there, which is a(k) = a(j - C.legs)",
										ByArith(beyond, below, legsBefore, data.Site.At(j), tapSite.At(d.TermAs[Nat]("j - «taps».legs"))))
								})
						}))
					body := b.Have(
						"and at an assignment of C its body is the word with suc(k) taps",
						Statement{
							Binders:    "∀x:(num → num).",
							Hypotheses: []string{"x ∈ cone_assignments(C)"},
							Conclusion: "«next».body(x) = site_word(field_ring(K), «labelsAt»(suc(k)), «lettersAt»(suc(k), x))",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Nat]]("x")
							inside := c.Assume()
							oldC := c.Have(
								"an assignment of C read on the variables of C is itself",
								"«old»(x) = x",
								By(inside, cone_context.ConeAssignmentPullIdentity.At(C, x)))
							oldList := c.Have(
								"and so read on the variables of the list before, which are C's",
								"«listOld»(x) = x",
								By(arityBefore, oldC))
							listWord := c.Have(
								"the list before has the word with k taps for body at x",
								"«taps».body(x) = site_word(field_ring(K), «labelsAt»(k), «lettersAt»(k, x))",
								By(inside, bodyBefore.At(x)))
							tapWord := c.Have(
								"the tap's body at the assignment it reads is the word of the label of g(k, x)",
								"«tapk».context.body(«tapAssignment»(x)) = site_word(field_ring(K), «tapLabels», «tapLetters»(x))",
								By(oldC, oldList, tapBody.At(c.TermAs[Fun[Nat, Nat]]("«tapAssignment»(x)"))))
							vanish := c.Have(
								"the letters of the word with k taps vanish from the leg C.legs + k on",
								"∀j:num. C.legs + k ≤ j ⇒ «lettersAt»(k, x, j) = λm:num. 0",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("j")
									beyond := d.Assume()
									d.Show(
										"both conditions of the letter fail there",
										ByArith(beyond))
								}))
							juxtaposed := c.Have(
								"the word with k taps beside the tap's word is the word of the two choices joined",
								"site_juxtapose(field_ring(K), "+
									"    C.legs + k, "+
									"    site_word(field_ring(K), «labelsAt»(k), «lettersAt»(k, x)), "+
									"    site_word(field_ring(K), «tapLabels», «tapLetters»(x))) = "+
									"site_word(field_ring(K), "+
									"    λj:num. COND(j < C.legs + k, «labelsAt»(k, j), «tapLabels»(j - (C.legs + k))), "+
									"    λj:num. COND(j < C.legs + k, «lettersAt»(k, x, j), «tapLetters»(x, j - (C.legs + k))))",
								By(
									vanish,
									tensor_family.SiteJuxtaposeWords.Read(field.RingOn.Read(isField)).At(
										c.TermAs[Nat]("C.legs + k"),
										c.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«labelsAt»(k)"),
										c.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«tapLabels»"),
										c.TermAs[Fun2[Nat, Nat, Nat]]("«lettersAt»(k, x)"),
										c.TermAs[Fun2[Nat, Nat, Nat]]("«tapLetters»(x)"))))
							labels := c.Have(
								"the joined labels are those of the word with suc(k) taps",
								"(λj:num. COND(j < C.legs + k, «labelsAt»(k, j), «tapLabels»(j - (C.legs + k)))) = "+
									"«labelsAt»(suc(k))",
								By(At(
									ctx.AtTypeVars(blockAppended, TypeBinder.BindB[Set[Fun[Nat, Nat]]]()),
									L,
									c.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«groupLabels»"),
									c.TermAs[Set[Fun[Nat, Nat]]]("{λm:num. 0}"),
									c.TermAs[Nat]("C.legs"),
									c.TermAs[Nat]("k"))))
							letters := c.Have(
								"and the joined letters those of the word with suc(k) taps at x",
								"(λj:num. COND(j < C.legs + k, «lettersAt»(k, x, j), «tapLetters»(x, j - (C.legs + k)))) = "+
									"«lettersAt»(suc(k), x)",
								By(At(
									ctx.AtTypeVars(blockAppended, TypeBinder.BindB[Fun[Nat, Nat]]()),
									c.TermAs[Fun[Nat, Fun[Nat, Nat]]]("w(x)"),
									c.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«tappedLetters»(x)"),
									c.TermAs[Fun[Nat, Nat]]("λm:num. 0"),
									c.TermAs[Nat]("C.legs"),
									c.TermAs[Nat]("k"))))
							sideBySide := c.Have(
								"the attachment's body at x is the word with k taps beside the tap's word",
								"«next».body(x) = "+
									"site_juxtapose(field_ring(K), "+
									"    C.legs + k, "+
									"    site_word(field_ring(K), «labelsAt»(k), «lettersAt»(k, x)), "+
									"    site_word(field_ring(K), «tapLabels», «tapLetters»(x)))",
								By(data.Body.At(x), oldList, legsBefore, listWord, tapWord))
							c.Show(
								"which is the word with suc(k) taps",
								By(sideBySide, juxtaposed, labels, letters))
						}))
					b.Show(
						"so the list with suc(k) taps, which is this attachment, "+
							"has the variables of C and the legs, sites and body stated",
						unfold.Rw(),
						By(sameNext, legs, sites, body))
				})
		})
	}),
})}

// ProbeTapListFormat — the format of the word a context carries once k taps
// are attached to it (ProbeTapListBody): the labels of the base on the legs
// of the base, then the labels of the group of each tap, and the zero label
// beyond. It is finite on each of its legs where the base's format is finite
// on the legs of the base and the groups of the taps are finite, an image of
// a finite carrier being finite; and at an assignment it holds every letter
// of the word where the base's format holds the base's letters and the
// tapped values lie in their groups.
var ProbeTapListFormat = probeTapListFormatThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapListFormat",
	Key:  "prop_bc2e3509d21d8bd0",
	Reading: "The format and the letters are those of ProbeTapListBody, read on the legs of " +
		"the context and the first k groups alone: nothing is asked of the field or of the body.",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). " +
			"∀L:(num → set(num → num)). " +
			"∀w:((num → num) → num → num → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀g:(num → (num → num) → num). " +
			"∀k:num.",
		Hypotheses: []string{
			"∀j:num. j < C.legs ⇒ finite(L(j))",
			"∀j:num. j < k ⇒ finite(X(j).carrier)",
			"∀x:(num → num). ∀j:num. x ∈ cone_assignments(C) ⇒ w(x, j) ∈ L(j)",
			"∀x:(num → num). ∀j:num. x ∈ cone_assignments(C) ∧ j < k ⇒ g(j, x) ∈ X(j).carrier",
		},
		Conclusion: "(∀j:num. j < C.legs + k ⇒ finite(«labelsAt»(k, j))) ∧ " +
			"(∀j:num. C.legs + k ≤ j ⇒ «labelsAt»(k, j) = {λm:num. 0}) ∧ " +
			"(∀x:(num → num). ∀j:num. x ∈ cone_assignments(C) ⇒ «lettersAt»(k, x, j) ∈ «labelsAt»(k, j))",
		Abbrev: Abbrev{
			// The labels and the letters of the word with n taps.
			{Name: "labelsAt", Text: "λn:num. λj:num. " +
				"    COND(j < C.legs, " +
				"        L(j), " +
				"        COND(j < C.legs + n, {number_label(c) | c | c ∈ X(j - C.legs).carrier}, {λm:num. 0}))"},
			{Name: "lettersAt", Text: "λn:num. λx:(num → num). λj:num. " +
				"    COND(j < C.legs, w(x, j), COND(j < C.legs + n, number_label(g(j - C.legs, x)), λm:num. 0))"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		L *Arrow[Nat, Set[Fun[Nat, Nat]]],
		w *Arrow2[Fun[Nat, Nat], Nat, Fun[Nat, Nat]],
		X *Arrow[Nat, GroupOps[Nat]],
		g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		k *Expr[Nat],
		finiteBase, finiteGroups, lettersBase, values Fact,
	) {
		// An assignment, and a label: each a function on the numbers.
		type assignment = Fun[Nat, Nat]
		type label = Fun[Nat, Nat]

		a.Do(SplitConjAll(
			Case(
				"the format is finite on every leg",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inLegs := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"on a leg of the base the labels of the base, finitely many",
						func(c *Argument, base Fact) {
							c.Show(
								"the format reads the base's labels there",
								By(base, finiteBase.At(j)))
						})
					b.Otherwise(
						"on the leg of a tap the labels of its finite group",
						func(c *Argument, beyondBase Fact) {
							tap := c.Have(
								"the tap is one of the first k",
								"j - C.legs < k",
								ByArith(beyondBase, inLegs))
							c.Show(
								"the image of the group's carrier",
								By(
									beyondBase,
									inLegs,
									tap,
									finiteGroups.At(c.TermAs[Nat]("j - C.legs")),
									At(set_image.SimpleImage.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[label]()),
										c.TermAs[Fun[Nat, label]]("number_label"),
										c.TermAs[Set[Nat]]("X(j - C.legs).carrier")),
									At(finite_set.FiniteImage.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[label]()),
										c.TermAs[Fun[Nat, label]]("number_label"),
										c.TermAs[Set[Nat]]("X(j - C.legs).carrier"))))
						})
				})),
			Case(
				"beyond its legs it is the one zero label",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					beyond := b.Assume()
					b.Show(
						"both conditions of the leg fail there",
						ByArith(beyond))
				})),
			Case(
				"at an assignment every letter of the word lies in the format",
				Derive(func(b *Argument) {
					x := b.FixAs[assignment]("x")
					j := b.FixAs[Nat]("j")
					inside := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"on a leg of the base the letter is the base's, in the base's format",
						func(c *Argument, base Fact) {
							letter := c.Have(
								"the letter there",
								"«lettersAt»(k, x, j) = w(x, j)",
								ByArith(base))
							format := c.Have(
								"and the format there",
								"«labelsAt»(k, j) = L(j)",
								ByArith(base))
							c.Show(
								"the base's format holds the base's letter",
								letter.Rw(),
								format.Rw(),
								By(inside, lettersBase.At(x, j)))
						})
					b.Otherwise(
						"beyond the legs of the base",
						func(c *Argument, beyondBase Fact) {
							c.Cases(c.TermAs[Bool]("j < C.legs + k"))
							c.When(
								"on the leg of a tap the letter is the label of the tapped value, in its group",
								func(d *Argument, inTaps Fact) {
									tap := d.Have(
										"the tap is one of the first k",
										"j - C.legs < k",
										ByArith(beyondBase, inTaps))
									inGroup := d.Have(
										"the value tapped at x on that leg lies in the leg's group",
										"g(j - C.legs, x) ∈ X(j - C.legs).carrier",
										By(inside, tap, values.At(x, d.TermAs[Nat]("j - C.legs"))))
									letter := d.Have(
										"the letter there",
										"«lettersAt»(k, x, j) = number_label(g(j - C.legs, x))",
										ByArith(beyondBase, inTaps))
									format := d.Have(
										"and the format there",
										"«labelsAt»(k, j) = {number_label(c) | c | c ∈ X(j - C.legs).carrier}",
										ByArith(beyondBase, inTaps))
									d.Show(
										"the label of an element of the group",
										letter.Rw(),
										format.Rw(),
										BySets(inGroup))
								})
							c.Otherwise(
								"beyond every leg the letter is the zero label, the one label of the format there",
								func(d *Argument, beyondAll Fact) {
									letter := d.Have(
										"the letter there",
										"«lettersAt»(k, x, j) = λm:num. 0",
										ByArith(beyondBase, beyondAll))
									format := d.Have(
										"and the format there",
										"«labelsAt»(k, j) = {λm:num. 0}",
										ByArith(beyondBase, beyondAll))
									d.Show(
										"the zero label is the one label of the format",
										letter.Rw(),
										format.Rw(),
										BySets())
								})
						})
				}))))
	}),
})}

// ProbeListAttachOldVariables — attaching readings keeps the old variables as
// they are: at each variable of the context the attachment has the alphabet
// and the sector of the context, and so an assignment of the attachment, read
// on the variables of the context, is an assignment of the context. Nothing
// is asked of the context, of the readings or of their values. By induction
// on the readings attached: the next attachment has the alphabets and the
// sectors of the part before below the arity of that part
// (cone_probe.ProbeAttachData), which holds the variables of the context
// (ProbeListAttachArity).
var ProbeListAttachOldVariables = probeListAttachOldVariablesThm{family.Add(registry.ProofEntry{
	Name: "ProbeListAttachOldVariables",
	Key:  "prop_1f6174a1e92a5db7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀n:num.",
		Conclusion: "(∀i:num. " +
			"    i < C.arity ⇒ " +
			"    probe_list_attach(K, C, F, f, n).alphabet(i) = C.alphabet(i) ∧ " +
			"    probe_list_attach(K, C, F, f, n).sector(i) = C.sector(i)) ∧ " +
			"(∀x:(num → num). " +
			"    x ∈ cone_assignments(probe_list_attach(K, C, F, f, n)) ⇒ " +
			"    cone_assignment_pull(C.arity, λi:num. i, x) ∈ cone_assignments(C))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		F *Arrow[Nat, ConeProbe[A]],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		n *Expr[Nat],
	) {
		kept := a.Have(
			"every initial part of the list attached has the "+
				"alphabets and the sectors of C at the variables of C",
			Statement{
				Binders:    "∀m i:num.",
				Hypotheses: []string{"i < C.arity"},
				Conclusion: "probe_list_attach(K, C, F, f, m).alphabet(i) = C.alphabet(i) ∧ " +
					"probe_list_attach(K, C, F, f, m).sector(i) = C.sector(i)",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Induct(m)
				b.Base(
					"with no reading attached the context is C",
					By(Normalized, ProbeListAttachDef))
				b.Step(
					"the next attachment reads the part before at the variables of C",
					func(c *Argument, before Fact) {
						next := c.Have(
							"the next part is the reading m attached to the part before",
							"probe_list_attach(K, C, F, f, suc(m)) = "+
								"probe_attach(K, probe_list_attach(K, C, F, f, m), F(m), λx:(num → num). f(m, «old»(x)))",
							By(ProbeListAttachDef))
						data := cone_probe.AttachClauses(
							c,
							cone_probe.ProbeAttachData.At(
								K,
								c.TermAs[ConeContext[A]]("probe_list_attach(K, C, F, f, m)"),
								c.TermAs[ConeProbe[A]]("F(m)"),
								c.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). f(m, «old»(x))")))
						i := c.FixAs[Nat]("i")
						variable := c.Assume()
						within := c.Have(
							"a variable of C is a variable of the part before",
							"i < probe_list_attach(K, C, F, f, m).arity",
							ByArith(variable, ProbeListAttachArity.At(K, C, F, f, m)))
						c.Show(
							"where the attachment has the alphabet and the sector of the part before, those of C",
							next.Rw(),
							By(within, variable, data.Alphabet.At(i), data.Sector.At(i), before.At(i)))
					})
			}))
		a.Show(
			"the list attached keeps the old variables, and its assignments read on them are those of C",
			SplitConj(
				Case(
					"it has the alphabets and the sectors of C at the variables of C",
					By(kept.At(n))),
				Case(
					"so an assignment of it, read on the variables of C, is an assignment of C",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("x")
						assigned := b.Assume()
						choice := b.Simplified(assigned, Fwd(cone_context.ConeAssignmentsDef))
						letters := b.Have(
							"x reads at each variable of C a letter of the alphabet of C",
							"∀i:num. i < C.arity ⇒ x(i) ∈ C.alphabet(i)",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								variable := c.Assume()
								within := c.Have(
									"a variable of C is a variable of the attachment",
									"i < probe_list_attach(K, C, F, f, n).arity",
									ByArith(variable, ProbeListAttachArity.At(K, C, F, f, n)))
								c.Show(
									"where x reads a letter of the alphabet of the attachment, that of C",
									ByIndex(choice, within, variable, kept.At(n, i)))
							}))
						b.Show(
							"so read on the variables of C it takes those letters there and 0 elsewhere",
							Simp(
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(cone_context.ConeAssignmentPullDef),
								Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(Normalized, letters))
					}))))
	}),
})}
