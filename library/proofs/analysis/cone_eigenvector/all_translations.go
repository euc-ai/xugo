package cone_eigenvector

// All translations at once: the monoid's translations as maps of A that
// commute and keep the cone; the subcone retaining every threshold the
// orbit of x reaches infinitely often; one normalized function of a cone
// comparable with every translation at every positive threshold, found by
// compactness among the refinements of the cone by comparisons; and the
// multiplicativity such a function has on the monoid.

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// MonoidTranslations — the translations y ↦ op(a, y) of a commutative
// monoid M, extended by the identity off M, keep a cone whose functions
// vanish off M and which holds the cut-off translates, commute with one
// another, and step the powers of x: τ(x, xⁿ) = xⁿ⁺¹.
var MonoidTranslations = monoidTranslationsThm{family.Add(registry.ProofEntry{
	Name: "MonoidTranslations",
	Key:  "prop_a2b7f8e4c53e6fa2",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(A). ∀op:(A → A → A). ∀u x:A. ∀C:set(A → real).",
		Hypotheses: []string{
			"comm_monoid_on(M, op, u)",
			"x ∈ M",
			"∀f:(A → real). ∀a:A. f ∈ C ∧ a ∉ M ⇒ f(a) = &0",
			"∀a:A. ∀f:(A → real). a ∈ M ∧ f ∈ C ⇒ (λy:A. COND(y ∈ M, f(op(a, y)), &0)) ∈ C",
		},
		Conclusion: "∃τ:(A → A → A). " +
			"    (∀a y:A. y ∈ M ⇒ τ(a, y) = op(a, y)) ∧ " +
			"    (∀a:A. ∀f:(A → real). a ∈ M ∧ f ∈ C ⇒ (λy:A. f(τ(a, y))) ∈ C) ∧ " +
			"    (∀a d y:A. a ∈ M ∧ d ∈ M ⇒ τ(a, τ(d, y)) = τ(d, τ(a, y))) ∧ " +
			"    monoid_pow(op, u, x, 0) = u ∧ " +
			"    (∀n:num. τ(x, monoid_pow(op, u, x, n)) = monoid_pow(op, u, x, suc(n)))",
	}, func(
		a *Argument,
		M *Expr[Set[A]],
		op *Arrow2[A, A, A],
		u, x *Expr[A],
		C *Expr[Set[Fun[A, Real]]],
		monoid, xInM, vanishOff, cutOffTranslates Fact,
	) {
		τ, τDef := a.LetAs[Fun2[A, A, A]]("τ", "λa y:A. COND(y ∈ M, op(a, y), y)")
		a.Take(τ)
		values := a.Have(
			"τ(a, y) is op(a, y) for y in M and y otherwise",
			"∀a y:A. (y ∈ M ⇒ τ(a, y) = op(a, y)) ∧ (y ∉ M ⇒ τ(a, y) = y)",
			Derive(func(g *Argument) {
				g.FixAs[A]("e")
				g.FixAs[A]("w")
				g.Show(
					"read the definition of τ",
					SplitConj(
						Case(
							"on M",
							Derive(func(h *Argument) {
								inM := h.Assume()
								h.Show(
									"τ(e, w) = op(e, w)",
									By(τDef, inM))
							})),
						Case(
							"off M",
							Derive(func(h *Argument) {
								offM := h.Assume()
								h.Show(
									"τ(e, w) = w",
									By(offM, τDef))
							})),
					))
			}))
		a.Show(
			"τ has the five properties",
			SplitConjAll(
				Case(
					"τ agrees with op on M",
					By(values)),
				Case(
					"translating by e ∈ M keeps the cone",
					Derive(func(g *Argument) {
						e := g.FixAs[A]("e")
						f := g.FixAs[Fun[A, Real]]("f")
						given := g.Assume()
						asCutOff := g.Have(
							"the translate is the cut-off translate, as f vanishes off M",
							"(λy:A. f(τ(e, y))) = (λy:A. COND(y ∈ M, f(op(e, y)), &0))",
							Derive(func(h *Argument) {
								h.Do(Funext())
								w := h.FixAs[A]("w")
								h.Cases(h.TermAs[Bool]("w ∈ M"))
								h.When(
									"on M, τ(e, w) = op(e, w)",
									func(m *Argument, inM Fact) {
										m.Show(
											"both sides are f(op(e, w))",
											By(Normalized, values.At(e, w), inM))
									})
								h.Otherwise(
									"off M, τ(e, w) = w and f vanishes there",
									func(m *Argument, offM Fact) {
										m.Show(
											"both sides are 0",
											By(Normalized, offM, values.At(e, w), vanishOff.At(f, w), given))
									})
							}))
						g.Show(
							"and the cone holds the cut-off translate",
							By(cutOffTranslates.At(e, f), asCutOff, given))
					})),
				Case(
					"translations by members of M commute",
					Derive(func(g *Argument) {
						e := g.FixAs[A]("e")
						d := g.FixAs[A]("d")
						w := g.FixAs[A]("w")
						given := g.Assume()
						g.Cases(g.TermAs[Bool]("w ∈ M"))
						g.When(
							"on M both composites are products in M",
							func(m *Argument, inM Fact) {
								products := m.Have(
									"op(e, w) and op(d, w) lie in M",
									"op(e, w) ∈ M ∧ op(d, w) ∈ M",
									By(inM, given, At(comm_monoid.OpIn.Read(monoid), e, w), At(comm_monoid.OpIn.Read(monoid), d, w)))
								composites := m.Have(
									"the composites are op(e, op(d, w)) and op(d, op(e, w))",
									"τ(e, τ(d, w)) = op(e, op(d, w)) ∧ τ(d, τ(e, w)) = op(d, op(e, w))",
									By(
										Normalized,
										values.At(e, w),
										values.At(d, w),
										values.At(e, op.Apply(d, w)),
										values.At(d, op.Apply(e, w)),
										inM,
										products))
								m.Show(
									"which agree by left commutativity",
									By(inM, given, composites, At(comm_monoid.LeftCommOn.Read(monoid), e, d, w)))
							})
						g.Otherwise(
							"off M both translations fix w",
							func(m *Argument, offM Fact) {
								fixed := m.Have(
									"τ(e, w) = w and τ(d, w) = w",
									"τ(e, w) = w ∧ τ(d, w) = w",
									By(offM, values.At(e, w), values.At(d, w)))
								m.Show(
									"so both composites are w",
									By(Normalized, fixed))
							})
					})),
				Case(
					"the zeroth power is u",
					By(comm_monoid.MonoidPowDef)),
				Case(
					"τ(x, ·) steps the powers of x",
					Derive(func(g *Argument) {
						n := g.FixAs[Nat]("n")
						power := g.TermAs[A]("monoid_pow(op, u, x, n)")
						inM := g.Have(
							"xⁿ lies in M",
							"monoid_pow(op, u, x, n) ∈ M",
							By(xInM, At(comm_monoid.PowIn.Read(monoid), x, n)))
						g.Show(
							"so τ(x, xⁿ) = op(x, xⁿ) = xⁿ⁺¹",
							By(values.At(x, power), inM, comm_monoid.MonoidPowDef))
					})),
			))
	}),
})}

// CommonComparability — a closed invariant cone C with coordinate bounds,
// a function of value 1 at u, and commuting translations holds one
// normalized function q comparable with every translation by s ∈ U at
// every threshold b > 0: the closed invariant subcones of C holding a
// normalized function refine each comparison constraint, so the
// constraints have the finite intersection property on the compact unit
// slice, and a point of the slice in all of them is q.
var CommonComparability = commonComparabilityThm{family.Add(registry.ProofEntry{
	Name: "CommonComparability",
	Key:  "prop_e950ebca0c7cce1e",
	Build: family.Theorem(Statement{
		Binders: "∀z k:(A → real). ∀u:A. ∀U:set(A). ∀τ:(A → A → A). ∀C:set(A → real).",
		Hypotheses: []string{
			"∀f:(A → real). ∀y:A. f ∈ C ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
			"«invariantCone»(C)",
			"∃q:(A → real). q ∈ C ∧ q(u) = &1",
			"∀e d y:A. e ∈ U ∧ d ∈ U ⇒ τ(e, τ(d, y)) = τ(d, τ(e, y))",
		},
		Conclusion: "∃q:(A → real). " +
			"    q ∈ C ∧ " +
			"    q(u) = &1 ∧ " +
			"    (∀s:A. ∀b:real. " +
			"        s ∈ U ∧ &0 < b ⇒ (∀y:A. b * q(y) ≤ q(τ(s, y))) ∨ (∀y:A. q(τ(s, y)) ≤ b * q(y)))",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "unitSlice", Text: "λD:set(A → real). λv:A. {q:(A → real) | q ∈ D ∧ q(v) = &1}"},
			{Name: "invariantCone", Text: "λD:set(A → real). " +
				"    closed_in(«productSpace»(z), D) ∧ " +
				"    (λy:A. &0) ∈ D ∧ " +
				"    (∀f g:(A → real). ∀t:real. f ∈ D ∧ g ∈ D ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ D) ∧ " +
				"    (∀e:A. ∀f:(A → real). e ∈ U ∧ f ∈ D ⇒ (λy:A. f(τ(e, y))) ∈ D)"},
			{Name: "aboveLevel", Text: "λs:A. λr:real. {f:A → real | ∀y:A. r * f(y) ≤ f(τ(s, y))}"},
			{Name: "belowLevel", Text: "λs:A. λr:real. {f:A → real | ∀y:A. f(τ(s, y)) ≤ r * f(y)}"},
		},
	}, func(
		a *Argument,
		z, k *Arrow[A, Real],
		u *Expr[A],
		U *Expr[Set[A]],
		τ *Arrow2[A, A, A],
		C *Expr[Set[Fun[A, Real]]],
		bounded, cCone, hasUnit, commute Fact,
	) {
		everyIndex := a.TermAs[Set[A]]("𝕌")
		realLines := a.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. real_topology")
		product := a.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(z)")
		P, pDef := a.LetAs[Set[Set[Fun[A, Real]]]](
			"P",
			"{D:set(A → real) | D ⊆ C ∧ «invariantCone»(D) ∧ (∃q:(A → real). q ∈ D ∧ q(u) = &1)}")
		F, fDef := a.LetAs[Set[Set[Fun[A, Real]]]](
			"F",
			"{E:set(A → real) | ∃s:A. ∃b:real. s ∈ U ∧ &0 < b ∧ E = «aboveLevel»(s, b) ∪ «belowLevel»(s, b)}")
		K, kDef := a.LetAs[Set[Fun[A, Real]]]("K", "«unitSlice»(C, u)")
		inP := a.Have(
			"P holds the closed invariant subcones of C with a function of value 1 at u",
			"∀D:set(A → real). D ∈ P ⇔ D ⊆ C ∧ «invariantCone»(D) ∧ (∃q:(A → real). q ∈ D ∧ q(u) = &1)",
			Derive(func(g *Argument) {
				g.FixAs[Set[Fun[A, Real]]]("D")
				g.Do(pDef.Rw())
				g.Show(
					"read the set-builder",
					BySets())
			}))
		inF := a.Have(
			"F holds the comparison constraints «aboveLevel»(s, b) ∪ «belowLevel»(s, b), s ∈ U and b > 0",
			"∀E:set(A → real). "+
				"    E ∈ F ⇔ (∃s:A. ∃b:real. s ∈ U ∧ &0 < b ∧ E = «aboveLevel»(s, b) ∪ «belowLevel»(s, b))",
			Derive(func(g *Argument) {
				g.FixAs[Set[Fun[A, Real]]]("E")
				g.Do(fDef.Rw())
				g.Show(
					"read the set-builder",
					BySets())
			}))
		kCompact := a.Have(
			"K is compact",
			"compact_in(«productSpace»(z), K)",
			By(bounded, cCone, kDef, UnitSliceCompact.At(z, k, u, C)))
		pNonempty := a.Have(
			"P is nonempty, holding C itself",
			"P ≠ ∅⟨A:set(A → real)⟩",
			Derive(func(g *Argument) {
				cInP := g.Have(
					"C is in P",
					"C ∈ P",
					By(inP.At(C), cCone, hasUnit, set_order.SubsetRefl.At(C)))
				g.Show(
					"so P has a member",
					BySets(cInP))
			}))
		meetK := a.Have(
			"each member of P meets K",
			"∀D:set(A → real). D ∈ P ⇒ K ∩ D ≠ ∅",
			Derive(func(g *Argument) {
				D := g.FixAs[Set[Fun[A, Real]]]("D")
				member := g.Assume()
				unit := g.Have(
					"D lies in C and holds a function of value 1 at u",
					"D ⊆ C ∧ (∃q:(A → real). q ∈ D ∧ q(u) = &1)",
					By(inP.At(D), member))
				g.Do(kDef.Rw())
				g.Show(
					"that function lies in K ∩ D",
					BySets(unit))
			}))
		fClosed := a.Have(
			"each comparison constraint is closed",
			"∀E:set(A → real). E ∈ F ⇒ closed_in(«productSpace»(z), E)",
			Derive(func(g *Argument) {
				E := g.FixAs[Set[Fun[A, Real]]]("E")
				member := g.Assume()
				_, b, parameters := g.Obtain2As[A, Real](
					"E is «aboveLevel»(s, b) ∪ «belowLevel»(s, b) for some s ∈ U and b > 0",
					"∃s:A. ∃b:real. s ∈ U ∧ &0 < b ∧ E = «aboveLevel»(s, b) ∪ «belowLevel»(s, b)",
					Named("s", "b"),
					By(inF.At(E), member))
				above := g.TermAs[Set[Fun[A, Real]]]("«aboveLevel»(s, b)")
				below := g.TermAs[Set[Fun[A, Real]]]("«belowLevel»(s, b)")
				translate := g.TermAs[Fun[A, A]]("λy:A. τ(s, y)")
				identity := g.TermAs[Fun[A, A]]("λy:A. y")
				zero := g.TermAs[Fun[A, Real]]("λy:A. &0")
				one := g.TermAs[Real]("&1")
				aboveAsInequalities := g.Have(
					"«aboveLevel»(s, b) is cut out by the inequalities b·f(y) ≤ 1·f(τ(s, y)) + 0",
					"closed_in(«productSpace»(z), {f:(A → real) | ∀y:A. y ∈ 𝕌⟨A:A⟩ ⇒ b * f(y) ≤ &1 * f(τ(s, y)) + &0})",
					By(At(real_valued.ClosedAffineHalfspaces, z, zero, identity, translate, everyIndex, b, one)))
				belowAsInequalities := g.Have(
					"«belowLevel»(s, b) is cut out by the inequalities 1·f(τ(s, y)) ≤ b·f(y) + 0",
					"closed_in(«productSpace»(z), {f:(A → real) | ∀y:A. y ∈ 𝕌⟨A:A⟩ ⇒ &1 * f(τ(s, y)) ≤ b * f(y) + &0})",
					By(At(real_valued.ClosedAffineHalfspaces, z, zero, translate, identity, everyIndex, one, b)))
				aboveClosed := g.Simplified(
					aboveAsInequalities,
					Fwd(real_construction.MulLeftId),
					Fwd(real_ring.AddRightId),
					Fwd(set_basic.InUniv))
				belowClosed := g.Simplified(
					belowAsInequalities,
					Fwd(real_construction.MulLeftId),
					Fwd(real_ring.AddRightId),
					Fwd(set_basic.InUniv))
				g.Show(
					"so is their union",
					By(
						aboveClosed,
						belowClosed,
						parameters,
						product_topology.IndexedProductTopology.At(everyIndex, z, realLines),
						topological_space.UnionClosed.At(product, above, below)))
			}))
		refine := a.Have(
			"a member of P and a constraint of F contain a member of P",
			"∀D E:set(A → real). D ∈ P ∧ E ∈ F ⇒ ∃L:set(A → real). L ∈ P ∧ L ⊆ D ∩ E",
			Derive(func(g *Argument) {
				D := g.FixAs[Set[Fun[A, Real]]]("D")
				E := g.FixAs[Set[Fun[A, Real]]]("E")
				both := g.Assume()
				members := g.Conjuncts(
					both,
					"D is in P",
					"E is in F")
				dFacts := g.Have(
					"D is a closed invariant subcone of C with a function of value 1 at u",
					"D ⊆ C ∧ «invariantCone»(D) ∧ (∃q:(A → real). q ∈ D ∧ q(u) = &1)",
					By(inP.At(D), members[0]))
				s, b, parameters := g.Obtain2As[A, Real](
					"E is «aboveLevel»(s, b) ∪ «belowLevel»(s, b) for some s ∈ U and b > 0",
					"∃s:A. ∃b:real. s ∈ U ∧ &0 < b ∧ E = «aboveLevel»(s, b) ∪ «belowLevel»(s, b)",
					Named("s", "b"),
					By(inF.At(E), members[1]))
				dBounded := g.Have(
					"D inherits the coordinate bounds of C",
					"∀f:(A → real). ∀y:A. f ∈ D ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
					Derive(func(h *Argument) {
						f := h.FixAs[Fun[A, Real]]("f")
						w := h.FixAs[A]("w")
						inD := h.Assume()
						inC := h.Have(
							"f is in C",
							"f ∈ C",
							BySets(dFacts, inD))
						h.Show(
							"so it has C's bounds",
							By(bounded.At(f, w), inC))
					}))
				L, lFacts := g.Obtain(
					"refine D by the comparison of τ(s, ·) with b",
					"∃L:set(A → real). «invariantCone»(L) ∧ (∃q:(A → real). q ∈ L ∧ q(u) = &1) ∧ L ⊆ D ∩ E",
					Named("L"),
					Derive(func(h *Argument) {
						refined := h.Have(
							"a refinement inside D ∩ («aboveLevel»(s, b) ∪ «belowLevel»(s, b))",
							"∃L:set(A → real). "+
								"    «invariantCone»(L) ∧ "+
								"    (∃q:(A → real). q ∈ L ∧ q(u) = &1) ∧ "+
								"    L ⊆ D ∩ («aboveLevel»(s, b) ∪ «belowLevel»(s, b))",
							By(commute, dBounded, parameters, dFacts, RefineByComparison.At(z, k, u, U, τ, s, b, D)))
						h.Show(
							"and that union is E",
							By(refined, parameters))
					}))
				g.Take(L)
				inC := g.Have(
					"L lies in C",
					"L ⊆ C",
					BySets(dFacts, lFacts))
				g.Show(
					"so L is in P",
					By(inP.At(L), inC, lFacts))
			}))
		meetAll := a.Have(
			"by compactness K meets all the constraints at once",
			"K ∩ ⋂F ≠ ∅⟨A:(A → real)⟩",
			By(
				kCompact,
				pNonempty,
				fClosed,
				meetK,
				refine,
				At(compact.CompactMeetsRefinedFamily, product, K, F, P)))
		q, qFacts := a.Obtain(
			"so some q lies in K and in every constraint",
			"∃q:(A → real). q ∈ K ∧ q ∈ ⋂F",
			Named("q"),
			BySets(meetAll))
		a.Take(q)
		a.Show(
			"q is normalized and comparable with every translation at every threshold",
			SplitConj(
				Case(
					"q lies in the unit slice",
					BySets(kDef, qFacts)),
				Case(
					"q lies in the constraint of each e ∈ U and r > 0",
					Derive(func(g *Argument) {
						e := g.FixAs[A]("e")
						r := g.FixAs[Real]("r")
						given := g.Assume()
						union := g.TermAs[Set[Fun[A, Real]]]("«aboveLevel»(e, r) ∪ «belowLevel»(e, r)")
						constraint := g.Have(
							"«aboveLevel»(e, r) ∪ «belowLevel»(e, r) is a constraint of F",
							"«aboveLevel»(e, r) ∪ «belowLevel»(e, r) ∈ F",
							Derive(func(h *Argument) {
								witnessed := h.Have(
									"witnessed by e and r",
									"∃s:A. ∃b:real. "+
										"    s ∈ U ∧ "+
										"    &0 < b ∧ "+
										"    «aboveLevel»(e, r) ∪ «belowLevel»(e, r) = «aboveLevel»(s, b) ∪ «belowLevel»(s, b)",
									Derive(func(m *Argument) {
										m.Take(e)
										m.Take(r)
										m.Show(
											"e ∈ U and r > 0",
											By(given))
									}))
								h.Show(
									"so it is in F",
									By(inF.At(union), witnessed))
							}))
						g.Show(
							"and q lies in it",
							BySets(constraint, qFacts))
					})),
			))
	}),
})}

// RetainOrbitBounds — inside a closed invariant cone C with coordinate
// bounds, holding p with p(u) = 1, and for a set R of thresholds r > 0
// that p reaches as rⁿ infinitely often along the orbit w of u under
// τ(x, ·), there is a closed invariant subcone of C holding a function of
// value 1 at u on which every r ∈ R is a lower comparison for τ(x, ·): the
// cones C ∩ {f | r·f ≤ f(τ(x, ·))}, r ∈ R, are closed, invariant, nested,
// and each meets the compact unit slice, so their intersection does.
var RetainOrbitBounds = retainOrbitBoundsThm{family.Add(registry.ProofEntry{
	Name: "RetainOrbitBounds",
	Key:  "prop_ac607a2b2e2ab609",
	Build: family.Theorem(Statement{
		Binders: "∀z k p:(A → real). " +
			"∀u x:A. " +
			"∀U:set(A). " +
			"∀τ:(A → A → A). " +
			"∀C:set(A → real). " +
			"∀w:(num → A). " +
			"∀R:set(real).",
		Hypotheses: []string{
			"∀f:(A → real). ∀y:A. f ∈ C ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
			"«invariantCone»(C)",
			"p ∈ C",
			"p(u) = &1",
			"∀e d y:A. e ∈ U ∧ d ∈ U ⇒ τ(e, τ(d, y)) = τ(d, τ(e, y))",
			"x ∈ U",
			"w(0) = u",
			"∀n:num. τ(x, w(n)) = w(suc(n))",
			"∀r:real. r ∈ R ⇒ &0 < r ∧ (∀N:num. ∃n:num. N < n ∧ r ^ n ≤ p(w(n)))",
		},
		Conclusion: "∃D:set(A → real). " +
			"    D ⊆ C ∧ " +
			"    «invariantCone»(D) ∧ " +
			"    (∃q:(A → real). q ∈ D ∧ q(u) = &1) ∧ " +
			"    (∀r:real. ∀f:(A → real). r ∈ R ∧ f ∈ D ⇒ ∀y:A. r * f(y) ≤ f(τ(x, y)))",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "unitSlice", Text: "λD:set(A → real). λv:A. {q:(A → real) | q ∈ D ∧ q(v) = &1}"},
			{Name: "invariantCone", Text: "λD:set(A → real). " +
				"    closed_in(«productSpace»(z), D) ∧ " +
				"    (λy:A. &0) ∈ D ∧ " +
				"    (∀f g:(A → real). ∀t:real. f ∈ D ∧ g ∈ D ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ D) ∧ " +
				"    (∀e:A. ∀f:(A → real). e ∈ U ∧ f ∈ D ⇒ (λy:A. f(τ(e, y))) ∈ D)"},
			{Name: "aboveLevel", Text: "λr:real. {f:A → real | ∀y:A. r * f(y) ≤ f(τ(x, y))}"},
		},
	}, func(
		a *Argument,
		z, k, p *Arrow[A, Real],
		u, x *Expr[A],
		U *Expr[Set[A]],
		τ *Arrow2[A, A, A],
		C *Expr[Set[Fun[A, Real]]],
		w *Arrow[Nat, A],
		R *Expr[Set[Real]],
		bounded, cCone, pInC, pUnit, commute, xInU, orbitStart, orbit, thresholds Fact,
	) {
		a.Cases(a.TermAs[Bool]("R = ∅⟨A:real⟩"))
		a.When(
			"with no thresholds C itself serves",
			func(g *Argument, noThresholds Fact) {
				g.Take(C)
				g.Show(
					"C is a closed invariant cone holding p, and there is no threshold to check",
					SplitConj(
						Case(
							"C lies in C, is a closed invariant cone and holds p",
							Derive(func(h *Argument) {
								holdsP := h.Have(
									"p lies in C with p(u) = 1",
									"∃q:(A → real). q ∈ C ∧ q(u) = &1",
									Derive(func(m *Argument) {
										m.Take(p)
										m.Show(
											"p itself lies in C with value 1 at u",
											By(pInC, pUnit))
									}))
								h.Show(
									"so C itself",
									By(holdsP, cCone, set_order.SubsetRefl.At(C)))
							})),
						Case(
							"R is empty",
							BySets(noThresholds)),
					))
			})
		a.Otherwise(
			"for thresholds in R, intersect the cones where each holds",
			func(g *Argument, nonempty Fact) {
				identity := g.TermAs[Fun[A, A]]("λy:A. y")
				translate := g.TermAs[Fun[A, A]]("λy:A. τ(x, y)")
				one := g.TermAs[Real]("&1")
				slice := g.TermAs[Set[Fun[A, Real]]]("«unitSlice»(C, u)")
				E, eDef := g.LetAs[Fun[Real, Set[Fun[A, Real]]]]("E", "λr:real. C ∩ «aboveLevel»(r)")
				atRate := g.Have(
					"E(r) is the part of C where the translate by x is at least r times the function",
					"∀r:real. E(r) = C ∩ «aboveLevel»(r)",
					By(eDef))
				xCommutes := g.Have(
					"τ(x, ·) commutes with every translation by U",
					"∀e:A. e ∈ U ⇒ ∀y:A. τ(x, τ(e, y)) = τ(e, τ(x, y))",
					By(commute.At(x), xInU))
				rateCones := g.Have(
					"each E(r) is a closed invariant cone",
					"∀r:real. «invariantCone»(E(r))",
					Derive(func(h *Argument) {
						r := h.FixAs[Real]("r")
						withOne := h.Have(
							"comparing r·f with 1·f(τ(x, ·)) gives a closed invariant cone",
							"«invariantCone»({f:A → real | ∀y:A. r * f(y) ≤ &1 * f(τ(x, y))})",
							By(xCommutes, CommutingComparisonCone.At(z, U, τ, identity, translate, r, one)))
						// 1·f(τ(x, y)) is f(τ(x, y)): the cone «aboveLevel»(r).
						aboveCone := h.Simplified(withOne, Fwd(real_construction.MulLeftId))
						withC := h.Have(
							"so is its intersection with C",
							"«invariantCone»(C ∩ «aboveLevel»(r))",
							By(
								aboveCone,
								cCone,
								InvariantConePairIntersection.At(z, U, τ, C, h.TermAs[Set[Fun[A, Real]]]("«aboveLevel»(r)"))))
						h.Show(
							"and that is E(r)",
							By(Normalized, atRate.At(r), withC))
					}))
				imageCones := g.Have(
					"each E(r) with r ∈ R is one",
					"∀X:set(A → real). X ∈ image(E, R) ⇒ «invariantCone»(X)",
					By(
						rateCones,
						set_image.ForallInImage.At(
							E,
							R,
							g.TermAs[Fun[Set[Fun[A, Real]], Bool]]("λX:set(A → real). «invariantCone»(X)"))))
				intersectionCone := g.Have(
					"so is their intersection",
					"«invariantCone»(⋂image(E, R))",
					By(
						imageCones,
						InvariantConeIntersection.At(z, U, τ, g.TermAs[Set[Set[Fun[A, Real]]]]("image(E, R)"))))
				retainedCone := g.Have(
					"and its intersection with C",
					"«invariantCone»(C ∩ ⋂image(E, R))",
					By(
						intersectionCone,
						cCone,
						InvariantConePairIntersection.At(z, U, τ, C, g.TermAs[Set[Fun[A, Real]]]("⋂image(E, R)"))))
				sliceCompact := g.Have(
					"the unit slice is compact",
					"compact_in(«productSpace»(z), «unitSlice»(C, u))",
					By(bounded, cCone, UnitSliceCompact.At(z, k, u, C)))
				shrinking := g.Have(
					"a larger threshold gives a smaller cone, the functions being nonnegative",
					"∀r s:real. r ≤ s ⇒ E(s) ⊆ E(r)",
					Derive(func(h *Argument) {
						r := h.FixAs[Real]("r")
						s := h.FixAs[Real]("s")
						smaller := h.Assume()
						h.Do(Simp(Fwd(set_basic.SubsetDef)))
						f := h.FixAs[Fun[A, Real]]("f")
						inEs := h.Assume()
						atS := h.Have(
							"f lies in C with s·f ≤ f(τ(x, ·))",
							"f ∈ C ∧ (∀y:A. s * f(y) ≤ f(τ(x, y)))",
							BySets(atRate.At(s), inEs))
						atR := h.Have(
							"so r·f ≤ f(τ(x, ·))",
							"∀y:A. r * f(y) ≤ f(τ(x, y))",
							Derive(func(m *Argument) {
								v := m.FixAs[A]("v")
								parts := m.Conjuncts(
									atS,
									"f is in C",
									"the comparison at s")
								nonnegative := m.Have(
									"f(v) ≥ 0",
									"&0 ≤ f(v)",
									By(bounded.At(f, v), parts[0]))
								m.Show(
									"r·f(v) ≤ s·f(v) ≤ f(τ(x, v))",
									ByArith(nonnegative, smaller, parts[1].At(v)))
							}))
						h.Show(
							"so f lies in E(r)",
							BySets(atRate.At(r), atR, atS))
					}))
				chain := g.Have(
					"so the cones E(r), r ∈ R, form a chain",
					"∀r s:real. r ∈ R ∧ s ∈ R ⇒ E(r) ⊆ E(s) ∨ E(s) ⊆ E(r)",
					Derive(func(h *Argument) {
						r := h.FixAs[Real]("r")
						s := h.FixAs[Real]("s")
						_ = h.Assume()
						h.Show(
							"any two thresholds are comparable",
							By(shrinking.At(r, s), shrinking.At(s, r), real_construction.LessEqTotal.At(r, s)))
					}))
				closedMeeting := g.Have(
					"each E(r), r ∈ R, is closed and meets the unit slice",
					"∀r:real. r ∈ R ⇒ closed_in(«productSpace»(z), E(r)) ∧ «unitSlice»(C, u) ∩ E(r) ≠ ∅",
					Derive(func(h *Argument) {
						r := h.FixAs[Real]("r")
						inR := h.Assume()
						h.Show(
							"closed, and holding a normalized function",
							SplitConj(
								Case(
									"E(r) is a closed invariant cone",
									By(rateCones.At(r))),
								Case(
									"p reaches rⁿ infinitely often along the orbit, so r is a lower comparison",
									Derive(func(m *Argument) {
										translateInC := m.Have(
											"C is invariant under τ(x, ·)",
											"∀f:(A → real). f ∈ C ⇒ (λy:A. f(τ(x, y))) ∈ C",
											By(cCone, xInU))
										lower := m.Have(
											"some normalized function of C has r·q ≤ q(τ(x, ·))",
											"∃q:(A → real). q ∈ C ∧ q(u) = &1 ∧ (∀y:A. r * q(y) ≤ q(τ(x, y)))",
											By(
												bounded,
												cCone,
												translateInC,
												orbit,
												thresholds.At(r),
												orbitStart,
												pUnit,
												pInC,
												inR,
												OrbitLowerComparison.At(z, k, p, u, C, translate, r, w)))
										m.Show(
											"it lies in the unit slice and in E(r)",
											BySets(atRate.At(r), lower))
									})),
							))
					}))
				common := g.Have(
					"by compactness a normalized function lies in every E(r), r ∈ R",
					"∃q:(A → real). q ∈ «unitSlice»(C, u) ∧ (∀r:real. r ∈ R ⇒ q ∈ E(r))",
					By(
						nonempty,
						sliceCompact,
						chain,
						closedMeeting,
						At(compact.CompactMeetsChain, g.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(z)"), slice, R, E)))
				inhabited := g.Have(
					"so C ∩ ⋂E(R) holds a function of value 1 at u",
					"∃q:(A → real). q ∈ C ∩ ⋂image(E, R) ∧ q(u) = &1",
					Simp(Fwd(set_image.IntersImage)),
					BySets(common))
				g.Take(g.TermAs[Set[Fun[A, Real]]]("C ∩ ⋂image(E, R)"))
				g.Show(
					"C ∩ ⋂E(R) is the subcone",
					SplitConj(
						Case(
							"it lies in C, is a closed invariant cone and holds a normalized function",
							Derive(func(h *Argument) {
								inside := h.Have(
									"it lies in C",
									"C ∩ ⋂image(E, R) ⊆ C",
									BySets())
								h.Show(
									"with the cone laws and the normalized function above",
									By(inside, retainedCone, inhabited))
							})),
						Case(
							"every threshold of R is a lower comparison on it",
							Derive(func(h *Argument) {
								r := h.FixAs[Real]("r")
								h.FixAs[Fun[A, Real]]("f")
								given := h.Assume()
								inAll := h.Have(
									"f lies in every E(s), s ∈ R",
									"f ∈ ⋂image(E, R)",
									BySets(given))
								inEr := h.Have(
									"in particular in E(r)",
									"f ∈ E(r)",
									BySets(given, h.Simplified(inAll, Fwd(set_image.IntersImage))))
								h.Show(
									"which is the comparison at r",
									BySets(inEr, atRate.At(r)))
							})),
					))
			})
	}),
})}

// productFromComparisons — nonnegative reals with s compared to v·w at
// every positive threshold b (b ≤ v and b·w ≤ s, or v ≤ b and s ≤ b·w)
// have s = v·w: for w > 0 a threshold strictly between v and s/w is on
// the wrong side of one of them, and for w = 0 the threshold v + 1 forces
// s ≤ 0.
func productFromComparisons(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀v w s:real.",
		Hypotheses: []string{
			"&0 ≤ v",
			"&0 ≤ w",
			"&0 ≤ s",
			"∀b:real. &0 < b ⇒ b ≤ v ∧ b * w ≤ s ∨ (v ≤ b ∧ s ≤ b * w)",
		},
		Conclusion: "s = v * w",
	}, func(a *Argument, v, w, s *Expr[Real], vNonnegative, wNonnegative, sNonnegative, compare Fact) {
		a.Cases(a.TermAs[Bool]("&0 < w"))
		a.When(
			"w is positive: compare at thresholds near d = s / w",
			func(g *Argument, wPositive Fact) {
				_, dDef := g.LetAs[Real]("d", "s / w")
				quotient := g.Have(
					"d·w = s",
					"d * w = s",
					ByArith(dDef, wPositive))
				g.Cases(g.TermAs[Bool]("d = v"))
				g.When(
					"d = v gives s = v·w",
					func(h *Argument, equal Fact) {
						h.Show(
							"s = d·w = v·w",
							ByArith(equal, quotient))
					})
				g.Otherwise(
					"d ≠ v: the midpoint of v and d contradicts the comparison",
					func(h *Argument, differ Fact) {
						midpoint := h.Have(
							"the midpoint of v and d is positive",
							"&0 < (v + d) / &2",
							ByArith(differ, quotient, sNonnegative, vNonnegative, wPositive))
						atMidpoint := h.Have(
							"compare at the midpoint",
							"((v + d) / &2 ≤ v ∧ (v + d) / &2 * w ≤ s) ∨ (v ≤ (v + d) / &2 ∧ s ≤ (v + d) / &2 * w)",
							By(compare.At(h.TermAs[Real]("(v + d) / &2")), midpoint))
						h.Show(
							"either way the midpoint lies on the wrong side of d",
							ByArith(differ, quotient, wPositive, atMidpoint))
					})
			})
		a.Otherwise(
			"w is zero: compare at v + 1",
			func(g *Argument, notPositive Fact) {
				above := g.Have(
					"v + 1 is positive",
					"&0 < v + &1",
					ByArith(vNonnegative))
				atAbove := g.Have(
					"compare at v + 1",
					"(v + &1 ≤ v ∧ (v + &1) * w ≤ s) ∨ (v ≤ v + &1 ∧ s ≤ (v + &1) * w)",
					By(compare.At(g.TermAs[Real]("v + &1")), above))
				g.Show(
					"so s ≤ 0 = v·w",
					ByArith(notPositive, sNonnegative, wNonnegative, atAbove))
			})
	})
}

// ComparableMultiplicative — a nonnegative function q with q(u) = 1 that
// is comparable with every translation op(a, ·), a ∈ M, at every positive
// threshold is multiplicative on the monoid: comparing the translation by
// c with a threshold t at u and at d compares t with q(c) and t·q(d) with
// q(op(c, d)) the same way, which pins q(op(c, d)) to q(c)·q(d).
var ComparableMultiplicative = comparableMultiplicativeThm{family.Add(registry.ProofEntry{
	Name: "ComparableMultiplicative",
	Key:  "prop_29e02a8fe367740f",
	Build: family.Sections(Statement{
		Binders: "∀M:set(A). ∀op:(A → A → A). ∀u:A. ∀q:(A → real). ∀c d:A.",
		Hypotheses: []string{
			"comm_monoid_on(M, op, u)",
			"q(u) = &1",
			"∀a:A. a ∈ M ⇒ &0 ≤ q(a)",
			"∀a:A. ∀t:real. " +
				"    a ∈ M ∧ &0 < t ⇒ " +
				"    (∀y:A. y ∈ M ⇒ t * q(y) ≤ q(op(a, y))) ∨ (∀y:A. y ∈ M ⇒ q(op(a, y)) ≤ t * q(y))",
			"c ∈ M",
			"d ∈ M",
		},
		Conclusion: "q(op(c, d)) = q(c) * q(d)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		product := productFromComparisons(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			M *Expr[Set[A]],
			op *Arrow2[A, A, A],
			u *Expr[A],
			q *Arrow[A, Real],
			c, d *Expr[A],
			monoid, unit, nonnegative, comparable, cInM, dInM Fact,
		) {
			closure := a.Have(
				"u and op(c, d) lie in M, and op(c, u) = c",
				"u ∈ M ∧ op(c, u) = c ∧ op(c, d) ∈ M",
				By(
					cInM,
					dInM,
					monoid,
					comm_monoid.IdentityIn.Read(monoid),
					At(comm_monoid.RightIdentityOn.Read(monoid), c),
					At(comm_monoid.OpIn.Read(monoid), c, d)))
			atThreshold := a.Have(
				"the translation by c compares t with q(c) and t·q(d) with q(op(c, d)) the same way",
				"∀t:real. &0 < t ⇒ t ≤ q(c) ∧ t * q(d) ≤ q(op(c, d)) ∨ (q(c) ≤ t ∧ q(op(c, d)) ≤ t * q(d))",
				Derive(func(g *Argument) {
					t := g.FixAs[Real]("t")
					positive := g.Assume()
					atUAndD := g.Have(
						"the comparison at t, read at u and at d",
						"(t * q(u) ≤ q(op(c, u)) ∧ t * q(d) ≤ q(op(c, d))) ∨ "+
							"(q(op(c, u)) ≤ t * q(u) ∧ q(op(c, d)) ≤ t * q(d))",
						By(comparable.At(c, t), positive, cInM, dInM, closure))
					g.Show(
						"with q(u) = 1 and op(c, u) = c",
						ByArith(unit, closure, atUAndD))
				}))
			a.Show(
				"so q(op(c, d)) = q(c)·q(d)",
				By(
					nonnegative.At(c),
					nonnegative.At(d),
					nonnegative.At(op.Apply(c, d)),
					atThreshold,
					cInM,
					dInM,
					closure,
					At(product, q.Apply(c), q.Apply(d), a.TermAs[Real]("q(op(c, d))"))))
		})
	}),
})}
