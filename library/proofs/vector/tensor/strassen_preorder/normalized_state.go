// normalized_state.go — a normalized state on the whole carrier, by
// compactness: the normalized states on the finite parts of the carrier
// form a shrinking family of closed sets meeting a compact coordinate box.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// NormalizedState — when r holds at zero, adds, absorbs no copies of u, and
// puts every x of the carrier between 0 and K(x) copies of u, there is a
// state p for r with p(u) = 1. For each finite part S of the carrier, the
// states additive and monotone on S with p(u) = 1 form a closed set that
// meets the compact box 0 ≤ p ≤ K (a normalized state on S ∪ {0, u}); the
// sets shrink as S grows, so by compactness one p in the box lies in all
// of them, and it is additive and monotone on every pair of the carrier.
var NormalizedState = normalizedStateThm{family.Add(registry.ProofEntry{
	Name: "NormalizedState",
	Key:  "prop_7e67c50b0ca6efd",
	Build: family.Sections(Statement{
		Binders: "∀M:set(A). ∀a:(A → A → A). ∀z u:A. ∀r:(A → A → bool). ∀K:(A → num).",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"u ∈ M",
			"z ∈ M",
			"r(z, z)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ M ∧ y₁ ∈ M ∧ x₂ ∈ M ∧ y₂ ∈ M ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ r(a(x₁, x₂), a(y₁, y₂))",
			"∀h:A. ∀k:num. h ∈ M ∧ 0 < k ⇒ ¬r(a(monoid_pow(a, z, u, k), h), h)",
			"∀x:A. x ∈ M ⇒ r(z, x) ∧ r(x, monoid_pow(a, z, u, K(x))) ∧ r(x, x)",
			"∀x:A. x ∉ M ⇒ K(x) = 0",
		},
		Conclusion: "∃p:(A → real). p ∈ strassen_states(M, a, z, r) ∧ p(u) = &1",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "statesOn", Text: "λS:set(A). λR:(A → A → bool). " +
				"    {f:(A → real) | f(z) = &0} ∩ " +
				"    {f:(A → real) | ∀x:A. x ∈ (𝕌 ∖ M) ⇒ f(x) = &0} ∩ " +
				"    {f:(A → real) | ∀x:A. x ∈ M ⇒ &0 ≤ f(x)} ∩ " +
				"    {f:(A → real) | " +
				"        ∀p:prod(A, A). " +
				"            p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ a(fst(p), snd(p)) ∈ S} ⇒ " +
				"            f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))} ∩ " +
				"    {f:(A → real) | " +
				"        ∀p:prod(A, A). " +
				"            p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ R(fst(p), snd(p))} ⇒ " +
				"            f(fst(p)) ≤ f(snd(p))}"},
			{Name: "stage", Text: "λS:set(A). " +
				"    {f:(A → real) | f(z) = &0} ∩ " +
				"    {f:(A → real) | ∀x:A. x ∈ (𝕌 ∖ M) ⇒ f(x) = &0} ∩ " +
				"    {f:(A → real) | ∀x:A. x ∈ M ⇒ &0 ≤ f(x)} ∩ " +
				"    {f:(A → real) | " +
				"        ∀p:prod(A, A). " +
				"            p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ a(fst(p), snd(p)) ∈ S} ⇒ " +
				"            f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))} ∩ " +
				"    {f:(A → real) | " +
				"        ∀p:prod(A, A). " +
				"            p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ r(fst(p), snd(p))} ⇒ " +
				"            f(fst(p)) ≤ f(snd(p))} ∩ " +
				"    {f:(A → real) | f(u) = &1}"},
			{Name: "box", Text: "{f:(A → real) | ∀x:A. &0 ≤ f(x) ∧ f(x) ≤ real_of_num(K(x))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		comparisons := closedComparisonSets(ctx)
		coordinate := closedCoordinateConditions(ctx, comparisons)
		return ctx.Theorem(headline, func(
			arg *Argument,
			M *Expr[Set[A]],
			a *Arrow2[A, A, A],
			z, u *Expr[A],
			r *Arrow2[A, A, Bool],
			K *Arrow[A, Nat],
			monoid, uIn, zIn, reflexiveZero, additive, unabsorbed, bounds, boundsOff Fact,
		) {
			zeroFunction := arg.TermAs[Fun[A, Real]]("λx:A. real_of_num(0)")
			product := arg.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(λx:A. real_of_num(0))")
			box := arg.TermAs[Set[Fun[A, Real]]]("«box»")
			normalized := arg.TermAs[Set[Fun[A, Real]]]("{f:(A → real) | f(u) = &1}")
			topology := arg.Have(
				"the product of real lines is a topology",
				"is_topology(«productSpace»(λx:A. real_of_num(0)))",
				By(product_topology.IndexedProductTopology.At(
					arg.TermAs[Set[A]]("𝕌"),
					zeroFunction,
					arg.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. real_topology"))))
			boxCompact := arg.Have(
				"the box 0 ≤ f ≤ K is compact",
				"compact_in(«productSpace»(λx:A. real_of_num(0)), «box»)",
				By(At(
					real_topology.CoordinateBoxCompact,
					zeroFunction,
					arg.TermAs[Fun[A, Real]]("λx:A. real_of_num(K(x))"),
					zeroFunction)))
			unitClosed := arg.Have(
				"f(u) = 1 is a closed condition",
				"closed_in(«productSpace»(λx:A. real_of_num(0)), {f:(A → real) | f(u) = &1})",
				By(At(coordinate, zeroFunction, u, u, u, arg.TermAs[Real]("&1"))))
			finiteStages := arg.Have(
				"for each finite part S of M, the stage of S is closed and meets the box",
				Statement{
					Binders:    "∀S:set(A).",
					Hypotheses: []string{"finite(S) ∧ S ⊆ M"},
					Conclusion: "closed_in(«productSpace»(λx:A. real_of_num(0)), «stage»(S)) ∧ «box» ∩ «stage»(S) ≠ ∅",
				},
				Derive(func(b *Argument) {
					S := b.FixAs[Set[A]]("S")
					given := b.Conjuncts(
						b.Assume(),
						"S is finite",
						"S lies in M")
					states := b.TermAs[Set[Fun[A, Real]]]("«statesOn»(S, r)")
					statesClosed := b.Have(
						"the states on S are closed",
						"closed_in(«productSpace»(λx:A. real_of_num(0)), «statesOn»(S, r))",
						By(StatesClosed.At(zeroFunction, M, S, a, z, r)))
					closedStage := b.Have(
						"so is the stage of S",
						"closed_in(«productSpace»(λx:A. real_of_num(0)), «stage»(S))",
						By(statesClosed, unitClosed, At(topological_space.InterClosed.Read(topology), states, normalized)))
					T := b.TermAs[Set[A]]("insert(u, insert(z, S))")
					tFinite := b.Have(
						"S with 0 and u added is finite",
						"finite(insert(u, insert(z, S)))",
						By(
							given[0],
							finite_set.FiniteInsert.At(z, S),
							finite_set.FiniteInsert.At(u, b.TermAs[Set[A]]("insert(z, S)"))))
					tSets := b.Have(
						"it lies in M and holds 0 and u",
						"insert(u, insert(z, S)) ⊆ M ∧ u ∈ insert(u, insert(z, S)) ∧ z ∈ insert(u, insert(z, S))",
						BySets(given[1], uIn, zIn))
					tBounds := b.Have(
						"its points lie between 0 and K copies of u",
						"∀x:A. x ∈ insert(u, insert(z, S)) ⇒ r(z, x) ∧ r(x, monoid_pow(a, z, u, K(x))) ∧ r(x, x)",
						BySets(tSets, bounds))
					_, finiteState := b.ObtainAs[Fun[A, Real]](
						"a normalized state f on S ∪ {0, u}",
						"∃f:(A → real). "+
							"    f(z) = &0 ∧ "+
							"    f(u) = &1 ∧ "+
							"    (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ real_of_num(K(x))) ∧ "+
							"    (∀x y:A. "+
							"        x ∈ insert(u, insert(z, S)) ∧ "+
							"        y ∈ insert(u, insert(z, S)) ∧ "+
							"        a(x, y) ∈ insert(u, insert(z, S)) ⇒ "+
							"        f(a(x, y)) = f(x) + f(y)) ∧ "+
							"    (∀x y:A. x ∈ insert(u, insert(z, S)) ∧ y ∈ insert(u, insert(z, S)) ∧ r(x, y) ⇒ f(x) ≤ f(y))",
						Named("f"),
						By(
							monoid,
							uIn,
							tFinite,
							tSets,
							reflexiveZero,
							additive,
							unabsorbed,
							tBounds,
							FiniteNormalizedState.At(M, a, z, u, T, r, K)))
					fParts := b.Conjuncts(
						finiteState,
						"f(0) = 0",
						"f(u) = 1",
						"0 ≤ f ≤ K",
						"f is additive on S ∪ {0, u}",
						"f is monotone on S ∪ {0, u}")
					offM := b.Have(
						"f vanishes off M, where K vanishes",
						"∀x:A. x ∈ (𝕌 ∖ M) ⇒ f(x) = &0",
						Derive(func(c *Argument) {
							x := c.FixAs[A]("x")
							outside := c.Have(
								"x is not in M",
								"x ∉ M",
								BySets(c.Assume()))
							c.Show(
								"0 ≤ f(x) ≤ K(x) = 0",
								ByArith(outside, boundsOff.At(x), fParts[2].At(x)))
						}))
					additiveOnS := b.Have(
						"f adds over the pairs of S whose sum lies in S",
						Statement{
							Binders:    "∀p:prod(A, A).",
							Hypotheses: []string{"p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ a(fst(p), snd(p)) ∈ S}"},
							Conclusion: "f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Prod[A, A]]("p")
							inT := c.Have(
								"the pair and its sum lie in S ∪ {0, u}",
								"fst(p) ∈ insert(u, insert(z, S)) ∧ "+
									"snd(p) ∈ insert(u, insert(z, S)) ∧ "+
									"a(fst(p), snd(p)) ∈ insert(u, insert(z, S))",
								BySets(c.Assume()))
							c.Show(
								"f is additive there",
								By(inT, fParts[3].At(c.TermAs[A]("fst(p)"), c.TermAs[A]("snd(p)"))))
						}))
					monotoneOnS := b.Have(
						"f is monotone over the pairs of S compared by r",
						Statement{
							Binders:    "∀p:prod(A, A).",
							Hypotheses: []string{"p ∈ {p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ r(fst(p), snd(p))}"},
							Conclusion: "f(fst(p)) ≤ f(snd(p))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Prod[A, A]]("p")
							inT := c.Have(
								"the pair lies in S ∪ {0, u} and is compared by r",
								"fst(p) ∈ insert(u, insert(z, S)) ∧ snd(p) ∈ insert(u, insert(z, S)) ∧ r(fst(p), snd(p))",
								BySets(c.Assume()))
							c.Show(
								"f is monotone there",
								By(inT, fParts[4].At(c.TermAs[A]("fst(p)"), c.TermAs[A]("snd(p)"))))
						}))
					inBoth := b.Have(
						"f lies in the box and in the stage of S",
						"f ∈ «box» ∩ «stage»(S)",
						BySets(fParts[0], fParts[1], fParts[2], offM, additiveOnS, monotoneOnS))
					b.Show(
						"the stage is closed and meets the box at f",
						SplitConj(
							Case(
								"the stage is closed",
								By(closedStage)),
							Case(
								"f is a common point",
								By(inBoth, set_basic.MemberNotEmpty.At(b.TermAs[Set[Fun[A, Real]]]("«box» ∩ «stage»(S)"))))))
				}))
			shrinking := arg.Have(
				"the stages shrink as S grows",
				"∀S U:set(A). S ⊆ U ⇒ «stage»(U) ⊆ «stage»(S)",
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("S")
					b.FixAs[Set[A]]("U")
					inside := b.Assume()
					pairsInside := b.Have(
						"the pairs of S are pairs of U",
						"{p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ a(fst(p), snd(p)) ∈ S} ⊆ "+
							"{p:prod(A, A) | fst(p) ∈ U ∧ snd(p) ∈ U ∧ a(fst(p), snd(p)) ∈ U} ∧ "+
							"{p:prod(A, A) | fst(p) ∈ S ∧ snd(p) ∈ S ∧ r(fst(p), snd(p))} ⊆ "+
							"{p:prod(A, A) | fst(p) ∈ U ∧ snd(p) ∈ U ∧ r(fst(p), snd(p))}",
						BySets(inside))
					b.Show(
						"so the conditions on U imply those on S",
						BySets(pairsInside))
				}))
			p, common := arg.ObtainAs[Fun[A, Real]](
				"by compactness one p in the box lies in every finite stage",
				"∃p:(A → real). p ∈ «box» ∧ (∀S:set(A). finite(S) ∧ S ⊆ M ⇒ p ∈ «stage»(S))",
				Named("p"),
				By(
					boxCompact,
					finiteStages,
					shrinking,
					At(
						compact.CompactMeetsFiniteSubsetFamily,
						product,
						box,
						M,
						arg.TermAs[Fun[Set[A], Set[Fun[A, Real]]]]("λS:set(A). «stage»(S)"))))
			pParts := arg.Conjuncts(
				common,
				"p lies in the box",
				"p lies in every finite stage")
			emptyFinite := arg.Have(
				"the empty set is finite",
				"finite(∅⟨A:A⟩)",
				By(finite_set.FiniteRules.Inst[A]()))
			emptyInM := arg.Have(
				"and lies in M",
				"∅⟨A:A⟩ ⊆ M",
				BySets())
			emptyStage := arg.Have(
				"p lies in the stage of ∅",
				"p ∈ «stage»(∅)",
				By(emptyFinite, emptyInM, pParts[1].At(arg.TermAs[Set[A]]("∅"))))
			additiveOnM := arg.Have(
				"p adds over every pair of M whose sum lies in M, by the stage of the three points",
				Statement{
					Binders:    "∀q:prod(A, A).",
					Hypotheses: []string{"q ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ a(fst(p), snd(p)) ∈ M}"},
					Conclusion: "p(a(fst(q), snd(q))) = p(fst(q)) + p(snd(q))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[A, A]]("q")
					inPanel := b.Assume()
					T := b.TermAs[Set[A]]("{a(fst(q), snd(q)), snd(q), fst(q)}")
					tFinite := b.Have(
						"the three points form a finite set",
						"finite({a(fst(q), snd(q)), snd(q), fst(q)})",
						By(finite_set.FiniteRules.Inst[A]()))
					tInM := b.Have(
						"lying in M",
						"{a(fst(q), snd(q)), snd(q), fst(q)} ⊆ M",
						BySets(inPanel))
					inStage := b.Have(
						"so p lies in their stage",
						"p ∈ «stage»({a(fst(q), snd(q)), snd(q), fst(q)})",
						By(tFinite, tInM, pParts[1].At(T)))
					b.Show(
						"the stage makes p additive at q",
						BySets(inStage))
				}))
			monotoneOnM := arg.Have(
				"p is monotone over every pair of M compared by r, by the stage of the two points",
				Statement{
					Binders:    "∀q:prod(A, A).",
					Hypotheses: []string{"q ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ r(fst(p), snd(p))}"},
					Conclusion: "p(fst(q)) ≤ p(snd(q))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[A, A]]("q")
					inPanel := b.Assume()
					T := b.TermAs[Set[A]]("{snd(q), fst(q)}")
					tFinite := b.Have(
						"the two points form a finite set",
						"finite({snd(q), fst(q)})",
						By(finite_set.FiniteRules.Inst[A]()))
					tInM := b.Have(
						"lying in M",
						"{snd(q), fst(q)} ⊆ M",
						BySets(inPanel))
					inStage := b.Have(
						"so p lies in their stage",
						"p ∈ «stage»({snd(q), fst(q)})",
						By(tFinite, tInM, pParts[1].At(T)))
					qInT := b.Have(
						"q is a compared pair of them",
						"q ∈ {p:prod(A, A) | fst(p) ∈ {snd(q), fst(q)} ∧ snd(p) ∈ {snd(q), fst(q)} ∧ r(fst(p), snd(p))}",
						BySets(inPanel))
					b.Show(
						"the stage makes p monotone at q",
						BySets(inStage, qInT))
				}))
			arg.Take(p)
			arg.Show(
				"p is a state with p(u) = 1",
				Simp(Fwd(StrassenStatesDef)),
				BySets(emptyStage, additiveOnM, monotoneOnM))
		})
	}),
})}
