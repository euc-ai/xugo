package cone_eigenvector

// Closed invariant cones: the sets of functions A → real that are closed
// in the topology of pointwise convergence, contain zero, are closed under
// nonnegative combinations and under the translations f ↦ f(τ(e, ·)) by
// the members e of U. Intersections of them are again such cones, and the
// comparison sets {f | b·f(v(y)) ≤ c·f(w(y)) for all y} are such cones when
// v and w commute with the translations.

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// InvariantConeIntersection — an intersection of closed invariant cones is
// a closed invariant cone: each law holds in every member, hence in the
// intersection, and an intersection of closed sets of the product of real
// lines is closed.
var InvariantConeIntersection = invariantConeIntersectionThm{family.Add(registry.ProofEntry{
	Name: "InvariantConeIntersection",
	Key:  "prop_b3f32ea26a882130",
	Build: family.Theorem(Statement{
		Binders: "∀z:(A → real). ∀U:set(A). ∀τ:(A → A → A). ∀F:set(set(A → real)).",
		Hypotheses: []string{
			"∀D:set(A → real). D ∈ F ⇒ «invariantCone»(D)",
		},
		Conclusion: "«invariantCone»(⋂F)",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "invariantCone", Text: "λD:set(A → real). " +
				"    closed_in(«productSpace»(z), D) ∧ " +
				"    (λy:A. &0) ∈ D ∧ " +
				"    (∀f g:(A → real). ∀t:real. f ∈ D ∧ g ∈ D ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ D) ∧ " +
				"    (∀e:A. ∀f:(A → real). e ∈ U ∧ f ∈ D ⇒ (λy:A. f(τ(e, y))) ∈ D)"},
		},
	}, func(
		a *Argument,
		z *Arrow[A, Real],
		U *Expr[Set[A]],
		τ *Arrow2[A, A, A],
		F *Expr[Set[Set[Fun[A, Real]]]],
		members Fact,
	) {
		a.Show(
			"each law passes from the members to their intersection",
			SplitConjAll(
				Case(
					"an intersection of closed sets of the product is closed",
					By(
						members,
						product_topology.IndexedProductTopology.At(
							a.TermAs[Set[A]]("𝕌"),
							z,
							a.TermAs[Fun2[A, Set[Real], Bool]]("λa:A. real_topology")),
						product_topology.IndexedPowerWhole.At(z, a.TermAs[Set[Set[Real]]]("real_topology")),
						real_topology.RealSpace,
						topological_space.IntersClosedWhole.At(a.TermAs[Set[Set[Fun[A, Real]]]]("«productSpace»(z)"), F))),
				Case(
					"zero lies in every member",
					Derive(func(b *Argument) {
						inEach := b.Have(
							"zero lies in each member",
							"∀D:set(A → real). D ∈ F ⇒ (λy:A. &0) ∈ D",
							By(members))
						b.Show(
							"so in the intersection",
							BySets(inEach))
					})),
				Case(
					"a nonnegative combination of points of the intersection lies in every member",
					Derive(func(b *Argument) {
						b.FixAs[Fun[A, Real]]("f")
						b.FixAs[Fun[A, Real]]("g")
						b.FixAs[Real]("t")
						both := b.Assume()
						inEach := b.Have(
							"it lies in each member",
							"∀D:set(A → real). D ∈ F ⇒ (λy:A. t * f(y) + g(y)) ∈ D",
							Derive(func(c *Argument) {
								D := c.FixAs[Set[Fun[A, Real]]]("D")
								member := c.Assume()
								there := c.Have(
									"f and g lie in D, and t ≥ 0",
									"f ∈ D ∧ g ∈ D ∧ &0 ≤ t",
									BySets(member, both))
								c.Show(
									"D is a cone",
									By(members.At(D), member, there))
							}))
						b.Show(
							"so in the intersection",
							BySets(inEach))
					})),
				Case(
					"a translate of a point of the intersection lies in every member",
					Derive(func(b *Argument) {
						b.FixAs[A]("e")
						b.FixAs[Fun[A, Real]]("f")
						given := b.Assume()
						inEach := b.Have(
							"it lies in each member",
							"∀D:set(A → real). D ∈ F ⇒ (λy:A. f(τ(e, y))) ∈ D",
							Derive(func(c *Argument) {
								D := c.FixAs[Set[Fun[A, Real]]]("D")
								member := c.Assume()
								there := c.Have(
									"e is in U and f lies in D",
									"e ∈ U ∧ f ∈ D",
									BySets(member, given))
								c.Show(
									"D is invariant",
									By(members.At(D), member, there))
							}))
						b.Show(
							"so in the intersection",
							BySets(inEach))
					})),
			))
	}),
})}

// InvariantConePairIntersection — the intersection of two closed invariant
// cones is a closed invariant cone: it is the intersection of the family
// {D, E}.
var InvariantConePairIntersection = invariantConePairIntersectionThm{family.Add(registry.ProofEntry{
	Name: "InvariantConePairIntersection",
	Key:  "prop_58cf283a9d23e2f1",
	Build: family.Theorem(Statement{
		Binders: "∀z:(A → real). ∀U:set(A). ∀τ:(A → A → A). ∀D E:set(A → real).",
		Hypotheses: []string{
			"«invariantCone»(D)",
			"«invariantCone»(E)",
		},
		Conclusion: "«invariantCone»(D ∩ E)",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "invariantCone", Text: "λD:set(A → real). " +
				"    closed_in(«productSpace»(z), D) ∧ " +
				"    (λy:A. &0) ∈ D ∧ " +
				"    (∀f g:(A → real). ∀t:real. f ∈ D ∧ g ∈ D ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ D) ∧ " +
				"    (∀e:A. ∀f:(A → real). e ∈ U ∧ f ∈ D ⇒ (λy:A. f(τ(e, y))) ∈ D)"},
		},
	}, func(
		a *Argument,
		z *Arrow[A, Real],
		U *Expr[Set[A]],
		τ *Arrow2[A, A, A],
		D, E *Expr[Set[Fun[A, Real]]],
		bothCones Fact,
	) {
		eachMember := a.Have(
			"each member of {D, E} is a closed invariant cone",
			"∀G:set(A → real). G ∈ {D, E} ⇒ «invariantCone»(G)",
			Derive(func(b *Argument) {
				b.FixAs[Set[Fun[A, Real]]]("G")
				member := b.Assume()
				either := b.Have(
					"G is D or E",
					"G = D ∨ G = E",
					BySets(member))
				b.Show(
					"both are",
					By(Normalized, bothCones, either))
			}))
		pair := a.Have(
			"so their intersection is one",
			"«invariantCone»(⋂{D, E})",
			By(eachMember, InvariantConeIntersection.At(z, U, τ, a.TermAs[Set[Set[Fun[A, Real]]]]("{D, E}"))))
		a.Show(
			"and ⋂{D, E} = D ∩ E",
			By(a.Simplified(pair, Fwd(set_algebra.IntersPair))))
	}),
})}

// CommutingComparisonCone — for maps v and w of A that commute with each
// translation τ(e, ·), e ∈ U, the functions f with b·f(v(y)) ≤ c·f(w(y))
// at every y form a closed invariant cone: the comparison is a family of
// coordinate inequalities, homogeneous and linear in f, and translating f
// by τ(e, ·) reads it at τ(e, y).
var CommutingComparisonCone = commutingComparisonConeThm{family.Add(registry.ProofEntry{
	Name: "CommutingComparisonCone",
	Key:  "prop_94b679b12951a985",
	Build: family.Theorem(Statement{
		Binders: "∀z:(A → real). ∀U:set(A). ∀τ:(A → A → A). ∀v w:(A → A). ∀b c:real.",
		Hypotheses: []string{
			"∀e:A. e ∈ U ⇒ ∀y:A. v(τ(e, y)) = τ(e, v(y)) ∧ w(τ(e, y)) = τ(e, w(y))",
		},
		Conclusion: "«invariantCone»({f:A → real | ∀y:A. b * f(v(y)) ≤ c * f(w(y))})",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "invariantCone", Text: "λD:set(A → real). " +
				"    closed_in(«productSpace»(z), D) ∧ " +
				"    (λy:A. &0) ∈ D ∧ " +
				"    (∀f g:(A → real). ∀t:real. f ∈ D ∧ g ∈ D ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ D) ∧ " +
				"    (∀e:A. ∀f:(A → real). e ∈ U ∧ f ∈ D ⇒ (λy:A. f(τ(e, y))) ∈ D)"},
		},
	}, func(
		a *Argument,
		z *Arrow[A, Real],
		U *Expr[Set[A]],
		τ *Arrow2[A, A, A],
		v, w *Arrow[A, A],
		b, c *Expr[Real],
		commuting Fact,
	) {
		a.Show(
			"the comparison set has the four laws",
			SplitConjAll(
				Case(
					"it is cut out by coordinate inequalities, so closed",
					Derive(func(g *Argument) {
						asInequalities := g.Have(
							"it is the set of the inequalities b·f(v(y)) ≤ c·f(w(y)) + 0 over every index",
							"{f:(A → real) | ∀y:A. y ∈ 𝕌⟨A:A⟩ ⇒ b * f(v(y)) ≤ c * f(w(y)) + &0} = "+
								"{f:(A → real) | ∀y:A. b * f(v(y)) ≤ c * f(w(y))}",
							Derive(func(h *Argument) {
								zeroShift := h.Have(
									"adding zero changes nothing",
									"∀f:(A → real). ∀y:A. b * f(v(y)) ≤ c * f(w(y)) + &0 ⇔ b * f(v(y)) ≤ c * f(w(y))",
									Derive(func(k *Argument) {
										k.FixAs[Fun[A, Real]]("f")
										k.FixAs[A]("x")
										k.Show(
											"drop the zero",
											ByArith())
									}))
								h.Show(
									"compare memberships",
									BySets(zeroShift))
							}))
						g.Show(
							"so it is closed",
							By(
								asInequalities,
								At(
									real_valued.ClosedAffineHalfspaces,
									z,
									g.TermAs[Fun[A, Real]]("λy:A. &0"),
									v,
									w,
									g.TermAs[Set[A]]("𝕌"),
									b,
									c)))
					})),
				Case(
					"zero satisfies the comparison",
					Derive(func(g *Argument) {
						zeroes := g.Have(
							"b·0 ≤ c·0",
							"b * &0 ≤ c * &0",
							ByArith())
						g.Show(
							"so zero lies in the set",
							BySets(zeroes))
					})),
				Case(
					"a nonnegative combination of two solutions is a solution",
					Derive(func(g *Argument) {
						g.FixAs[Fun[A, Real]]("f")
						g.FixAs[Fun[A, Real]]("h")
						g.FixAs[Real]("t")
						given := g.Assume()
						parts := g.Conjuncts(
							given,
							"f satisfies the comparison",
							"h satisfies the comparison",
							"t is nonnegative")
						combination := g.Have(
							"add t times the comparison for f to the one for h",
							"∀y:A. b * (t * f(v(y)) + h(v(y))) ≤ c * (t * f(w(y)) + h(w(y)))",
							Derive(func(k *Argument) {
								k.FixAs[A]("x")
								atX := k.Have(
									"both comparisons at x",
									"b * f(v(x)) ≤ c * f(w(x)) ∧ b * h(v(x)) ≤ c * h(w(x))",
									BySets(parts[0], parts[1]))
								k.Show(
									"scale by t ≥ 0 and add",
									ByArith(parts[2], atX))
							}))
						g.Show(
							"so the combination lies in the set",
							BySets(combination))
					})),
				Case(
					"translating by e ∈ U reads the comparison at τ(e, y), as τ(e, ·) commutes with v and w",
					Derive(func(g *Argument) {
						e := g.FixAs[A]("e")
						g.FixAs[Fun[A, Real]]("f")
						given := g.Assume()
						parts := g.Conjuncts(
							given,
							"e is in U",
							"f satisfies the comparison")
						commutes := g.Have(
							"τ(e, ·) commutes with v and w",
							"∀y:A. v(τ(e, y)) = τ(e, v(y)) ∧ w(τ(e, y)) = τ(e, w(y))",
							By(commuting.At(e), parts[0]))
						translated := g.Have(
							"the comparison at τ(e, y)",
							"∀y:A. b * f(τ(e, v(y))) ≤ c * f(τ(e, w(y)))",
							Derive(func(k *Argument) {
								x := k.FixAs[A]("x")
								k.Show(
									"read f's comparison at τ(e, x)",
									BySets(commutes.At(x), parts[1]))
							}))
						g.Show(
							"so the translate lies in the set",
							BySets(translated))
					})),
			))
	}),
})}

// RefineByComparison — a closed invariant cone D with coordinate bounds
// and a function of value 1 at u can be cut down, for a translation by
// s ∈ U and a threshold b > 0, to a closed invariant cone inside D on which
// one comparison of τ(s, ·) with b holds throughout, still holding a
// function of value 1 at u: τ(s, ·) is comparable with b on D, and the set
// where that comparison holds is a closed invariant cone because the
// translations commute.
var RefineByComparison = refineByComparisonThm{family.Add(registry.ProofEntry{
	Name: "RefineByComparison",
	Key:  "prop_2f751fdad38aa721",
	Build: family.Theorem(Statement{
		Binders: "∀z k:(A → real). ∀u:A. ∀U:set(A). ∀τ:(A → A → A). ∀s:A. ∀b:real. ∀D:set(A → real).",
		Hypotheses: []string{
			"s ∈ U",
			"&0 < b",
			"«invariantCone»(D)",
			"∀f:(A → real). ∀y:A. f ∈ D ⇒ &0 ≤ f(y) ∧ f(y) ≤ k(y) * f(u)",
			"∃q:(A → real). q ∈ D ∧ q(u) = &1",
			"∀e d y:A. e ∈ U ∧ d ∈ U ⇒ τ(e, τ(d, y)) = τ(d, τ(e, y))",
		},
		Conclusion: "∃L:set(A → real). " +
			"    «invariantCone»(L) ∧ " +
			"    (∃q:(A → real). q ∈ L ∧ q(u) = &1) ∧ " +
			"    L ⊆ D ∩ («aboveLevel» ∪ «belowLevel»)",
		Abbrev: Abbrev{
			{Name: "productSpace", Text: "λd:(A → real). indexed_product_topology(𝕌, d, λa:A. real_topology)"},
			{Name: "invariantCone", Text: "λD:set(A → real). " +
				"    closed_in(«productSpace»(z), D) ∧ " +
				"    (λy:A. &0) ∈ D ∧ " +
				"    (∀f g:(A → real). ∀t:real. f ∈ D ∧ g ∈ D ∧ &0 ≤ t ⇒ (λy:A. t * f(y) + g(y)) ∈ D) ∧ " +
				"    (∀e:A. ∀f:(A → real). e ∈ U ∧ f ∈ D ⇒ (λy:A. f(τ(e, y))) ∈ D)"},
			{Name: "aboveLevel", Text: "{f:A → real | ∀y:A. b * f(y) ≤ f(τ(s, y))}"},
			{Name: "belowLevel", Text: "{f:A → real | ∀y:A. f(τ(s, y)) ≤ b * f(y)}"},
		},
	}, func(
		a *Argument,
		z, k *Arrow[A, Real],
		u *Expr[A],
		U *Expr[Set[A]],
		τ *Arrow2[A, A, A],
		s *Expr[A],
		b *Expr[Real],
		D *Expr[Set[Fun[A, Real]]],
		sInU, positive, dCone, bounded, hasUnit, commute Fact,
	) {
		identity := a.TermAs[Fun[A, A]]("λy:A. y")
		translate := a.TermAs[Fun[A, A]]("λy:A. τ(s, y)")
		one := a.TermAs[Real]("&1")
		above := a.TermAs[Set[Fun[A, Real]]]("«aboveLevel»")
		below := a.TermAs[Set[Fun[A, Real]]]("«belowLevel»")
		commutesWithA := a.Have(
			"τ(s, ·) commutes with every translation by U",
			"∀d:A. d ∈ U ⇒ ∀y:A. τ(s, τ(d, y)) = τ(d, τ(s, y))",
			By(commute.At(s), sInU))
		aboveWithOne := a.Have(
			"comparing b·f with 1·f(τ(s, ·)) gives a closed invariant cone",
			"«invariantCone»({f:A → real | ∀y:A. b * f(y) ≤ &1 * f(τ(s, y))})",
			By(commutesWithA, CommutingComparisonCone.At(z, U, τ, identity, translate, b, one)))
		// 1·f(τ(s, y)) is f(τ(s, y)): the set where the translate by s is at least
		// b times the function.
		aboveCone := a.Simplified(aboveWithOne, Fwd(real_construction.MulLeftId))
		belowWithOne := a.Have(
			"comparing 1·f(τ(s, ·)) with b·f gives a closed invariant cone",
			"«invariantCone»({f:A → real | ∀y:A. &1 * f(τ(s, y)) ≤ b * f(y)})",
			By(commutesWithA, CommutingComparisonCone.At(z, U, τ, translate, identity, one, b)))
		// 1·f(τ(s, y)) is f(τ(s, y)): the set where the translate by s is at most
		// b times the function.
		belowCone := a.Simplified(belowWithOne, Fwd(real_construction.MulLeftId))
		q, qUnit := a.UnpackAs[Fun[A, Real]](hasUnit, "q")
		translateInD := a.Have(
			"D is invariant under τ(s, ·)",
			"∀f:(A → real). f ∈ D ⇒ (λy:A. f(τ(s, y))) ∈ D",
			By(dCone, sInU))
		comparable := a.Have(
			"τ(s, ·) is comparable with b on D",
			"(∃q:(A → real). q ∈ D ∧ q(u) = &1 ∧ (∀y:A. b * q(y) ≤ q(τ(s, y)))) ∨ "+
				"(∃q:(A → real). q ∈ D ∧ q(u) = &1 ∧ (∀y:A. q(τ(s, y)) ≤ b * q(y)))",
			By(
				bounded,
				dCone,
				translateInD,
				positive,
				qUnit,
				TranslationComparable.At(z, k, q, u, D, translate, b)))
		a.Show(
			"refine D by the comparison that holds",
			comparable.SplitDisj(
				LeftHolds(
					"the translate by s is at least b times some r: refine by «aboveLevel»",
					Given(func(g *Argument, lower Fact) {
						r, rFacts := g.Unpack(lower, "r")
						g.Take(g.TermAs[Set[Fun[A, Real]]]("D ∩ «aboveLevel»"))
						refined := g.Have(
							"D ∩ «aboveLevel» is a closed invariant cone",
							"«invariantCone»(D ∩ «aboveLevel»)",
							By(dCone, aboveCone, InvariantConePairIntersection.At(z, U, τ, D, above)))
						inhabited := g.Have(
							"it holds r, with r(u) = 1",
							"∃q:(A → real). q ∈ D ∩ «aboveLevel» ∧ q(u) = &1",
							Derive(func(h *Argument) {
								h.Take(r)
								h.Show(
									"r lies in D and in «aboveLevel»",
									BySets(rFacts))
							}))
						inside := g.Have(
							"and it lies inside D ∩ («aboveLevel» ∪ «belowLevel»)",
							"D ∩ «aboveLevel» ⊆ D ∩ («aboveLevel» ∪ «belowLevel»)",
							BySets())
						g.Show(
							"so it is the refinement",
							By(refined, inhabited, inside))
					}),
				),
				RightHolds(
					"the translate by s is at most b times some r: refine by «belowLevel»",
					Given(func(g *Argument, upper Fact) {
						r, rFacts := g.Unpack(upper, "r")
						g.Take(g.TermAs[Set[Fun[A, Real]]]("D ∩ «belowLevel»"))
						refined := g.Have(
							"D ∩ «belowLevel» is a closed invariant cone",
							"«invariantCone»(D ∩ «belowLevel»)",
							By(dCone, belowCone, InvariantConePairIntersection.At(z, U, τ, D, below)))
						inhabited := g.Have(
							"it holds r, with r(u) = 1",
							"∃q:(A → real). q ∈ D ∩ «belowLevel» ∧ q(u) = &1",
							Derive(func(h *Argument) {
								h.Take(r)
								h.Show(
									"r lies in D and in «belowLevel»",
									BySets(rFacts))
							}))
						inside := g.Have(
							"and it lies inside D ∩ («aboveLevel» ∪ «belowLevel»)",
							"D ∩ «belowLevel» ⊆ D ∩ («aboveLevel» ∪ «belowLevel»)",
							BySets())
						g.Show(
							"so it is the refinement",
							By(refined, inhabited, inside))
					}),
				),
			))
	}),
})}
