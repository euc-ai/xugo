package disk_euler

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CornerGradientFreedom — the corner gradients of a connected port map with
// terminals have one free coordinate fewer than there are corner runs: a
// rotation arc leaves every proper part of the run representatives, since a
// potential constant on the runs and under rotation is constant, so arcs
// spanning the representatives integrate any prescribed differences, and the
// gradient is determined by its values on them.
var CornerGradientFreedom = cornerGradientFreedomThm{family.Add(registry.ProofEntry{
	Name: "CornerGradientFreedom",
	Key:  "prop_69855e224c1e4168",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"0 < n",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
		},
		Conclusion: "port_degrees_of_freedom(V, " +
			"    corner_gradient(V, σ, n, b), " +
			"    card(port_runs(V, σ, n, b)) - 1)",
		Abbrev: Abbrev{
			{Name: "internal arcs", Text: "λ(a:(prod(num, num) → prod(num, num))) (b:(prod(num, num) → prod(num, num))) (U:set(prod(num, num))) (K:set(prod(num, num))). " +
				"∀d:prod(num, num). " +
				"    d ∈ K ⇒ a(d) ∈ U ∧ b(d) ∈ U"},
			{Name: "ordered differences", Text: "λ(a:(prod(num, num) → prod(num, num))) (b:(prod(num, num) → prod(num, num))) (K:set(prod(num, num))) (t:(prod(num, num) → real)) (p:(prod(num, num) → real)). " +
				"∀d:prod(num, num). " +
				"    d ∈ K ⇒ p(b(d)) - p(a(d)) = t(d)"},
			{Name: "constant across arcs", Text: "λ(a:(prod(num, num) → prod(num, num))) (b:(prod(num, num) → prod(num, num))) (K:set(prod(num, num))) (p:(prod(num, num) → real)). " +
				"∀d:prod(num, num). " +
				"    d ∈ K ⇒ p(a(d)) = p(b(d))"},
			{Name: "constant on vertices", Text: "λ(U:set(prod(num, num))) (r:prod(num, num)) (p:(prod(num, num) → real)). " +
				"∀v:prod(num, num). " +
				"    v ∈ U ⇒ p(v) = p(r)"},
			{Name: "integrable coordinates", Text: "λ(a:(prod(num, num) → prod(num, num))) (b:(prod(num, num) → prod(num, num))) (U:set(prod(num, num))) (K:set(prod(num, num))) (r:prod(num, num)). " +
				"    «internal arcs»(a, b, U, K) ∧ " +
				"    (∀t:(prod(num, num) → real). ∃p:(prod(num, num) → real). " +
				"        «ordered differences»(a, b, K, t, p)) ∧ " +
				"    (∀p:(prod(num, num) → real). " +
				"        «constant across arcs»(a,b,K,p) ⇒ «constant on vertices»(U,r,p))"},
			{Name: "arc crosses cut", Text: "λ(a:(prod(num, num) → prod(num, num))) (b:(prod(num, num) → prod(num, num))) (E:set(prod(num, num))) (T:set(prod(num, num))) (U:set(prod(num, num))). " +
				"∃u v d:prod(num, num). " +
				"    u ∈ U ∧ v ∈ T ∧ v ∉ U ∧ d ∈ E ∧ (a(d) = u ∧ b(d) = v ∨ a(d) = v ∧ b(d) = u)"},
			{Name: "run representative equality", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))) (r:(prod(num, num) → prod(num, num))). " +
				"∀d e:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ e ∈ port_darts(V) ⇒ (r(d) = r(e) ⇔ port_run(σ,C,d,e))"},
			{Name: "corner class", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))) (d:prod(num, num)). " +
				"    {e:prod(num, num) | e ∈ port_darts(V) ∧ port_run(σ,C,d,e)}"},
			{Name: "run representatives", Text: "λ(V:set(num)) (r:(prod(num, num) → prod(num, num))). " +
				"    image(r,port_darts(V))"},
			{Name: "next representative", Text: "λ(r:(prod(num, num) → prod(num, num))) (d:prod(num, num)). " +
				"    r(port_rot(d))"},
			{Name: "side potential", Text: "λ(r:(prod(num, num) → prod(num, num))) (U:set(prod(num, num))) (d:prod(num, num)). " +
				"    COND(r(d) ∈ U, real_of_num(1), real_of_num(0))"},
			{Name: "equality of corner runs", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))) (f:(prod(num, num) → real)). " +
				"∀d e:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ e ∈ port_darts(V) ∧ port_run(σ,C,d,e) ⇒ f(d) = f(e)"},
			{Name: "flow coordinate values", Text: "λ(B:set(prod(num, num))) (t:(prod(num, num) → real)) (x:(prod(num, num) → real)). " +
				"∀d:prod(num, num). " +
				"    d ∈ B ⇒ x(d) = t(d)"},
		},
	}, cornerGradientSections),
})}

func cornerGradientSections(ctx *Script, headline string) *GoalStackNode {
	adjoinArc := ctx.Lemma(Statement{
		Binders: "∀a b:(prod(num, num) → prod(num, num)). " +
			"∀U K:set(prod(num, num)). " +
			"∀r u v d:prod(num, num).",
		Hypotheses: []string{
			"u ∈ U",
			"v ∉ U",
			"a(d) = u ∧ b(d) = v ∨ a(d) = v ∧ b(d) = u",
			"«integrable coordinates»(a, b, U, K, r)",
		},
		Conclusion: "«integrable coordinates»(a, b, insert(v, U), insert(d, K), r)",
	}, func(
		arg *Argument,
		a, b *Arrow[dart, dart],
		U, K *Expr[Set[dart]],
		r, u, v, d *Expr[dart],
		uIn, vOut, joins, integrable Fact,
	) {
		parts := arg.Conjuncts(
			integrable,
			"the arcs of K join vertices of U",
			"differences along K integrate on U",
			"a potential constant across K is constant on U")
		inside := arg.Have(
			"the old arcs stay inside, and d joins u to the new vertex v",
			"«internal arcs»(a, b, insert(v, U), insert(d, K))",
			Derive(func(c *Argument) {
				c.FixAs[dart]("e")
				arc := c.Assume()
				c.Show(
					"by cases on whether e is d",
					BySets(arc, uIn, joins, parts[0]))
			}))
		integrates := arg.Have(
			"extend a potential integrating t along K to v through the arc d",
			"∀t:(prod(num, num) → real). ∃p:(prod(num, num) → real). "+
				"    «ordered differences»(a, b, insert(d, K), t, p)",
			Derive(func(c *Argument) {
				t := c.FixAs[Fun[dart, Real]]("t")
				_, old := c.ObtainAs[Fun[dart, Real]](
					"a potential p integrates t along K",
					"∃p:(prod(num, num) → real). «ordered differences»(a, b, K, t, p)",
					By(parts[1].At(t)))
				q, qDef := c.LetAs[Fun[dart, Real]](
					"q",
					"λz:prod(num, num). COND(z = v, COND(a(d) = v, p(u) - t(d), p(u) + t(d)), p(z))")
				c.Take(q)
				c.Show(
					"q differs from p only at v, where the arc d prescribes its value",
					Derive(func(e *Argument) {
						x := e.FixAs[dart]("x")
						arc := e.Assume()
						e.Cases(e.TermAs[Bool]("x = d"))
						e.When(
							"along the new arc the difference at v is t(d) in either orientation",
							func(g *Argument, isD Fact) {
								g.Cases(g.TermAs[Bool]("a(d) = v"))
								g.When(
									"d runs from v to u: q(a(d)) = p(u) - t(d) and q(b(d)) = p(u)",
									func(h *Argument, fromV Fact) {
										ends := h.Have(
											"then b(d) = u, which is not v",
											"a(d) = v ∧ b(d) = u ∧ u ≠ v",
											By(Normalized, uIn, vOut, joins, fromV))
										values := h.Have(
											"q is p(u) - t(d) at the tail v and p(u) at the head u",
											"q(a(x)) = p(u) - t(d) ∧ q(b(x)) = p(u) ∧ t(x) = t(d)",
											By(Normalized, ends, isD, qDef))
										h.Show(
											"so q(b(x)) - q(a(x)) = t(x)",
											ByArith(values))
									})
								g.Otherwise(
									"d runs from u to v: q(a(d)) = p(u) and q(b(d)) = p(u) + t(d)",
									func(h *Argument, notFromV Fact) {
										ends := h.Have(
											"then a(d) = u and b(d) = v, which differ",
											"a(d) = u ∧ b(d) = v ∧ u ≠ v",
											By(Normalized, uIn, vOut, joins, notFromV))
										values := h.Have(
											"q is p(u) at the tail u and p(u) + t(d) at the head v",
											"q(a(x)) = p(u) ∧ q(b(x)) = p(u) + t(d) ∧ t(x) = t(d)",
											By(Normalized, ends, isD, qDef))
										h.Show(
											"so q(b(x)) - q(a(x)) = t(x)",
											ByArith(values))
									})
							})
						e.Otherwise(
							"along an old arc both ends lie in U, away from v, where q is p",
							func(g *Argument, notD Fact) {
								oldArc := g.Have(
									"x is an arc of K",
									"x ∈ K",
									BySets(arc, notD))
								avoids := g.Have(
									"its ends lie in U, so neither is v",
									"a(x) ≠ v ∧ b(x) ≠ v",
									By(Normalized, oldArc, vOut, parts[0].At(x)))
								g.Show(
									"so its difference is p's, which is t(x)",
									By(avoids, oldArc, qDef, old.At(x)))
							})
					}))
			}))
		constant := arg.Have(
			"a potential constant across the arcs is constant on U, and so at v, across d",
			Statement{
				Binders: "∀p:(prod(num, num) → real).",
				Hypotheses: []string{
					"«constant across arcs»(a, b, insert(d, K), p)",
				},
				Conclusion: "«constant on vertices»(insert(v, U), r, p)",
			},
			Derive(func(c *Argument) {
				p := c.FixAs[Fun[dart, Real]]("p")
				across := c.Assume()
				oldArcs := c.Have(
					"p is constant across the arcs of K",
					"«constant across arcs»(a, b, K, p)",
					BySets(across))
				onU := c.Have(
					"so p is constant on U",
					"«constant on vertices»(U, r, p)",
					By(oldArcs, parts[2].At(p)))
				newArc := c.Have(
					"and p agrees at the two ends of d",
					"p(a(d)) = p(b(d))",
					BySets(across))
				c.Show(
					"one end of d is u in U and the other is v",
					BySets(onU, newArc, uIn, joins))
			}))
		arg.Show(
			"all three conditions hold for the enlarged sets",
			By(inside, integrates, constant))
	})
	growingArcs := ctx.Lemma(Statement{
		Binders: "∀E T:set(prod(num, num)). " +
			"∀a b:(prod(num, num) → prod(num, num)). " +
			"∀r:prod(num, num). " +
			"∀k:num.",
		Hypotheses: []string{
			"finite(E)",
			"finite(T)",
			"r ∈ T",
			"∀U:set(prod(num, num)). U ⊆ T ∧ r ∈ U ∧ U ≠ T ⇒ «arc crosses cut»(a, b, E, T, U)",
			"k < card(T)",
		},
		Conclusion: "∃U K:set(prod(num, num)). " +
			"    r ∈ U ∧ " +
			"    U ⊆ T ∧ " +
			"    K ⊆ E ∧ " +
			"    card(U) = k + 1 ∧ " +
			"    card(K) = k ∧ " +
			"    «integrable coordinates»(a, b, U, K, r)",
	}, func(
		arg *Argument,
		E, T *Expr[Set[dart]],
		a, b *Arrow[dart, dart],
		r *Expr[dart],
		finiteE, finiteT, rIn, crossed Fact,
	) {
		arg.Induct("k")
		arg.Base(
			"start from the root alone and no arcs",
			func(c *Argument) {
				c.Assume()
				c.Take(c.TermAs[Set[dart]]("{r}"))
				c.Take(c.TermAs[Set[dart]]("∅"))
				trivial := c.Have(
					"with no arcs there is nothing to integrate, and a potential is constant on the root alone",
					"«integrable coordinates»(a, b, {r}, ∅, r)",
					BySets())
				inside := c.Have(
					"the root lies in T, and no arcs lie in E",
					"r ∈ {r} ∧ {r} ⊆ T ∧ ∅⟨A:prod(num, num)⟩ ⊆ E",
					BySets(rIn))
				counts := c.Have(
					"the root alone is one vertex, reached by no arcs",
					"card({r}) = 0 + 1 ∧ card(∅⟨A:prod(num, num)⟩) = 0",
					ByArith(cardinality.CardSing.At(r), cardinality.CardClauses))
				c.Show(
					"so the root and no arcs start the growth",
					By(inside, counts, trivial))
			})
		arg.Step(
			"adjoin one vertex and the arc that reaches it across the cut",
			func(c *Argument, ih Fact) {
				room := c.Assume()
				smaller := c.Have(
					"k is below card(T) too",
					"k < card(T)",
					ByArith(room))
				U, K, reached := c.Obtain2As[Set[dart], Set[dart]](
					"the vertices U and arcs K reached in k steps",
					"∃U K:set(prod(num, num)). "+
						"    r ∈ U ∧ "+
						"    U ⊆ T ∧ "+
						"    K ⊆ E ∧ "+
						"    card(U) = k + 1 ∧ "+
						"    card(K) = k ∧ "+
						"    «integrable coordinates»(a, b, U, K, r)",
					By(smaller, ih))
				fewer := c.Have(
					"U has fewer elements than T",
					"card(U) < card(T)",
					ByArith(reached, room))
				proper := c.Have(
					"so U is not all of T",
					"U ≠ T",
					By(Normalized, fewer, nat_order.LessThanIrrefl.At(c.TermAs[Nat]("card(T)"))))
				u, v, d, crossing := c.Obtain3As[dart, dart, dart](
					"an arc d joins a vertex u of U to a vertex v of T outside U",
					"«arc crosses cut»(a, b, E, T, U)",
					By(proper, reached, crossed.At(U)))
				fresh := c.Have(
					"d is not yet among the arcs, which have both ends in U",
					"d ∉ K",
					By(Normalized, crossing, reached))
				finite := c.Have(
					"U and K are finite, lying in T and E",
					"finite(U) ∧ finite(K)",
					By(finiteE, finiteT, reached, finite_set.FiniteSubset.At(U, T), finite_set.FiniteSubset.At(K, E)))
				grown := c.Have(
					"adjoining v and d adds one vertex and one arc",
					"card(insert(v, U)) = suc(card(U)) ∧ card(insert(d, K)) = suc(card(K))",
					By(
						finite,
						crossing,
						fresh,
						cardinality.InsertCountsOneMore.At(U, v),
						cardinality.InsertCountsOneMore.At(K, d)))
				extended := c.Have(
					"and keeps the differences integrable",
					"«integrable coordinates»(a, b, insert(v, U), insert(d, K), r)",
					By(crossing, reached, At(adjoinArc, a, b, U, K, r, u, v, d)))
				inside := c.Have(
					"the enlarged sets still contain the root and lie in T and E",
					"r ∈ insert(v, U) ∧ insert(v, U) ⊆ T ∧ insert(d, K) ⊆ E",
					BySets(reached, crossing))
				counts := c.Have(
					"with suc(k) + 1 vertices and suc(k) arcs",
					"card(insert(v, U)) = suc(k) + 1 ∧ card(insert(d, K)) = suc(k)",
					ByArith(grown, reached))
				c.Take(c.TermAs[Set[dart]]("insert(v, U)"))
				c.Take(c.TermAs[Set[dart]]("insert(d, K)"))
				c.Show(
					"the enlarged sets reach one step further",
					By(inside, counts, extended))
			})
	})
	spanningArcs := ctx.Lemma(Statement{
		Binders: "∀E T:set(prod(num, num)). ∀a b:(prod(num, num) → prod(num, num)). ∀r:prod(num, num).",
		Hypotheses: []string{
			"finite(E)",
			"finite(T)",
			"r ∈ T",
			"∀U:set(prod(num, num)). U ⊆ T ∧ r ∈ U ∧ U ≠ T ⇒ «arc crosses cut»(a, b, E, T, U)",
		},
		Conclusion: "∃K:set(prod(num, num)). " +
			"    K ⊆ E ∧ card(K) = card(T) - 1 ∧ «integrable coordinates»(a, b, T, K, r)",
	}, func(
		arg *Argument,
		E, T *Expr[Set[dart]],
		a, b *Arrow[dart, dart],
		r *Expr[dart],
		finiteE, finiteT, rIn, crossed Fact,
	) {
		nonempty := arg.Have(
			"T contains the root",
			"T ≠ ∅",
			BySets(rIn))
		positive := arg.Have(
			"so T has a positive number of elements",
			"card(T) ≠ 0",
			By(Normalized, finiteT, nonempty, cardinality.CardEqZero.At(T)))
		last := arg.Have(
			"the last step is one below card(T)",
			"card(T) - 1 < card(T)",
			ByArith(positive))
		U, K, reached := arg.Obtain2As[Set[dart], Set[dart]](
			"grow the vertices and arcs for card(T) - 1 steps",
			"∃U K:set(prod(num, num)). "+
				"    r ∈ U ∧ "+
				"    U ⊆ T ∧ "+
				"    K ⊆ E ∧ "+
				"    card(U) = card(T) - 1 + 1 ∧ "+
				"    card(K) = card(T) - 1 ∧ "+
				"    «integrable coordinates»(a, b, U, K, r)",
			By(
				finiteE,
				finiteT,
				rIn,
				crossed,
				last,
				At(growingArcs, E, T, a, b, r, arg.TermAs[Nat]("card(T) - 1"))))
		full := arg.Have(
			"U then has as many elements as T",
			"card(U) = card(T)",
			ByArith(reached, positive))
		all := arg.Have(
			"so U is all of T",
			"U = T",
			By(finiteT, reached, full, cardinality.CardSubsetEq.At(U, T)))
		arg.Take(K)
		arg.Show(
			"the arcs K serve for all of T",
			By(Normalized, all, reached))
	})
	uncrossedArc := ctx.Lemma(Statement{
		Binders: "∀a b:(prod(num, num) → prod(num, num)). " +
			"∀E T U:set(prod(num, num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"d ∈ E",
			"a(d) ∈ T",
			"b(d) ∈ T",
			"¬«arc crosses cut»(a, b, E, T, U)",
		},
		Conclusion: "a(d) ∈ U ⇔ b(d) ∈ U",
	}, func(
		arg *Argument,
		a, b *Arrow[dart, dart],
		E, T, U *Expr[Set[dart]],
		d *Expr[dart],
		arc, tailIn, headIn, uncrossed Fact,
	) {
		arg.Iff()
		arg.Forward(
			"an arc from U to a vertex of T outside U would cross the cut",
			func(c *Argument, tailInU Fact) {
				headOut := c.SupposeNot()
				crossing := c.Have(
					"then d crosses the cut from its tail",
					"«arc crosses cut»(a, b, E, T, U)",
					Derive(func(e *Argument) {
						e.Take(e.TermAs[dart]("a(d)"))
						e.Take(e.TermAs[dart]("b(d)"))
						e.Take(d)
						e.Show(
							"its tail is in U and its head is not",
							By(tailInU, headOut, arc, headIn))
					}))
				c.Show(
					"which no arc does",
					By(crossing, uncrossed))
			})
		arg.Backward(
			"an arc into U from a vertex of T outside U would cross the cut",
			func(c *Argument, headInU Fact) {
				tailOut := c.SupposeNot()
				crossing := c.Have(
					"then d crosses the cut from its head",
					"«arc crosses cut»(a, b, E, T, U)",
					Derive(func(e *Argument) {
						e.Take(e.TermAs[dart]("b(d)"))
						e.Take(e.TermAs[dart]("a(d)"))
						e.Take(d)
						e.Show(
							"its head is in U and its tail is not",
							By(headInU, tailOut, arc, tailIn))
					}))
				c.Show(
					"which no arc does",
					By(crossing, uncrossed))
			})
	})
	representativesCountRuns := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀r:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"finite(port_darts(V))",
			"«run representative equality»(V, σ, C, r)",
		},
		Conclusion: "card(«run representatives»(V, r)) = " +
			"card(image(λd:prod(num, num). «corner class»(V, σ, C, d), port_darts(V)))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		r *Arrow[dart, dart],
		finite, representative Fact,
	) {
		class := a.TermAs[Fun[dart, Set[dart]]]("λd:prod(num, num). «corner class»(V, σ, C, d)")
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		sameFibres := a.Have(
			"two darts have one representative exactly when they have one run",
			Statement{
				Binders:    "∀d e:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V)", "e ∈ port_darts(V)"},
				Conclusion: "r(d) = r(e) ⇔ «corner class»(V, σ, C, d) = «corner class»(V, σ, C, e)",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				e := b.FixAs[dart]("e")
				both := b.Assume()
				b.Iff()
				b.Forward(
					"darts with one representative have the same runs through them",
					func(c *Argument, same Fact) {
						c.Show(
							"compare membership of any third dart",
							Simp(Fwd(set_basic.Extension)),
							Derive(func(g *Argument) {
								x := g.FixAs[dart]("x")
								g.Show(
									"runs are the fibres of r",
									BySets(same, both, representative.At(d, x), representative.At(e, x)))
							}))
					})
				b.Backward(
					"darts with the same run class lie in each other's run",
					func(c *Argument, same Fact) {
						c.Show(
							"each lies in its own class",
							BySets(same, both, representative.At(d, d), representative.At(e, d)))
					})
			}))
		a.Show(
			"so the representatives and the runs are equinumerous",
			By(
				sameFibres,
				finite,
				finite_set.FiniteImage.At(class, darts),
				cardinality.CardImageSameFibres.At(r, class, darts)))
	})
	arcEnds := ctx.Lemma(
		"∀V:set(num). ∀r:(prod(num, num) → prod(num, num)). "+
			"    «internal arcs»(r, «next representative»(r), «run representatives»(V, r), port_darts(V))",
		func(a *Argument, V *Expr[Set[Nat]], r *Arrow[dart, dart]) {
			a.Show(
				"a dart and its rotation are darts, with their representatives among the representatives",
				Derive(func(b *Argument) {
					d := b.FixAs[dart]("d")
					dIn := b.Assume()
					b.Show(
						"rotation keeps darts darts",
						BySets(dIn, port_map.PortRotDart.At(V, d)))
				}))
		})
	cutsCrossed := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀r:(prod(num, num) → prod(num, num)). " +
			"∀U:set(prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"«run representative equality»(V, σ, C, r)",
			"U ⊆ «run representatives»(V, r)",
			"U ≠ ∅",
			"U ≠ «run representatives»(V, r)",
		},
		Conclusion: "«arc crosses cut»(r, " +
			"    «next representative»(r), " +
			"    port_darts(V), " +
			"    «run representatives»(V, r), " +
			"    U)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		r *Arrow[dart, dart],
		mapped, openings, connected, representative Fact,
		U *Expr[Set[dart]],
		inside, nonempty, proper Fact,
	) {
		uncrossed := a.SupposeNot()
		d, e, separated := a.Obtain2As[dart, dart](
			"some dart has its representative in U and some has not",
			"∃d e:prod(num, num). d ∈ port_darts(V) ∧ e ∈ port_darts(V) ∧ r(d) ∈ U ∧ r(e) ∉ U",
			BySets(inside, nonempty, proper))
		onRuns := a.Have(
			"the indicator of r(x) ∈ U is constant on runs, as r is",
			Statement{
				Binders:    "∀x y:prod(num, num).",
				Hypotheses: []string{"x ∈ port_darts(V)", "y ∈ port_darts(V)", "port_run(σ, C, x, y)"},
				Conclusion: "«side potential»(r, U, x) = «side potential»(r, U, y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[dart]("x")
				y := b.FixAs[dart]("y")
				run := b.Assume()
				b.Show(
					"x and y have one representative",
					By(Normalized, run, representative.At(x, y)))
			}))
		invariant := a.Have(
			"no rotation arc crosses the cut, so the indicator is invariant under rotation",
			Statement{
				Binders: "∀x:prod(num, num).",
				Hypotheses: []string{
					"x ∈ port_darts(V)",
				},
				Conclusion: "«side potential»(r, U, port_rot(x)) = «side potential»(r, U, x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[dart]("x")
				xIn := b.Assume()
				same := b.Have(
					"r(x) and r(port_rot(x)) lie on the same side of the cut",
					"r(x) ∈ U ⇔ «next representative»(r, x) ∈ U",
					By(
						xIn,
						uncrossed,
						At(arcEnds, V, r, x),
						At(
							uncrossedArc,
							r,
							b.TermAs[Fun[dart, dart]]("«next representative»(r)"),
							b.TermAs[Set[dart]]("port_darts(V)"),
							b.TermAs[Set[dart]]("«run representatives»(V, r)"),
							U,
							x)))
				b.Show(
					"so the indicator takes one value at both",
					By(Normalized, same))
			}))
		constant := a.Have(
			"a potential constant on runs and under rotation is constant",
			"«side potential»(r, U, d) = «side potential»(r, U, e)",
			By(
				mapped,
				openings,
				connected,
				onRuns,
				invariant,
				separated,
				CornerPotentialConstant.At(V, σ, C, a.TermAs[Fun[dart, Real]]("«side potential»(r, U)"), d, e)))
		a.Show(
			"yet it is 1 at d and 0 at e",
			ByArith(Normalized, constant, separated))
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		mapped, connected, positive, openings Fact,
	) {
		C := a.TermAs[Set[dart]]("port_boundary(n, b)")
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		finiteDarts := a.Have(
			"there are finitely many darts",
			"finite(port_darts(V))",
			By(mapped, port_map.PortMapOnDef.At(V, σ), port_map.PortDartsFinite.At(V)))
		terminal := a.Have(
			"the first terminal b(0) is a dart",
			"b(0) ∈ port_darts(V)",
			BySets(positive, openings, port_map.PortBoundaryDef.At(n, b), port_map.PortOpenDef.At(V, σ)))
		r, representative := a.ObtainAs[Fun[dart, dart]](
			"choose a representative dart r(d) of the run of each dart d",
			"∃r:(prod(num, num) → prod(num, num)). «run representative equality»(V, σ, port_boundary(n, b), r)",
			By(mapped, CornerRuns.At(V, σ, n, b)))
		next := a.TermAs[Fun[dart, dart]]("«next representative»(r)")
		representatives := a.TermAs[Set[dart]]("«run representatives»(V, r)")
		count := a.Have(
			"there are as many representatives as runs",
			"card(«run representatives»(V, r)) = card(port_runs(V, σ, n, b))",
			By(
				finiteDarts,
				representative,
				At(representativesCountRuns, V, σ, C, r),
				port_map.PortRunsDef.At(V, σ, n, b)))
		finite := a.Have(
			"and finitely many",
			"finite(«run representatives»(V, r))",
			By(finiteDarts, finite_set.FiniteImage.At(r, darts)))
		root := a.Have(
			"the representative of b(0) serves as the root",
			"r(b(0)) ∈ «run representatives»(V, r)",
			BySets(terminal))
		crossed := a.Have(
			"every proper part of the representatives containing the root is left by a rotation arc",
			Statement{
				Binders: "∀U:set(prod(num, num)).",
				Hypotheses: []string{
					"U ⊆ «run representatives»(V, r)",
					"r(b(0)) ∈ U",
					"U ≠ «run representatives»(V, r)",
				},
				Conclusion: "«arc crosses cut»(r, " +
					"    «next representative»(r), " +
					"    port_darts(V), " +
					"    «run representatives»(V, r), " +
					"    U)",
			},
			Derive(func(c *Argument) {
				U := c.FixAs[Set[dart]]("U")
				part := c.Conjuncts(
					c.Assume(),
					"U lies among the representatives",
					"U contains the root",
					"U is not all of them")
				nonempty := c.Have(
					"U is not empty",
					"U ≠ ∅",
					BySets(part[1]))
				c.Show(
					"a nonempty proper part is crossed",
					By(
						mapped,
						openings,
						connected,
						representative,
						part[0],
						nonempty,
						part[2],
						At(cutsCrossed, V, σ, C, r, U)))
			}))
		K, spanning := a.ObtainAs[Set[dart]](
			"choose arcs K, one fewer than the runs, along which any differences integrate",
			"∃K:set(prod(num, num)). "+
				"    K ⊆ port_darts(V) ∧ "+
				"    card(K) = card(«run representatives»(V, r)) - 1 ∧ "+
				"    «integrable coordinates»(r, "+
				"        «next representative»(r), "+
				"        «run representatives»(V, r), "+
				"        K, "+
				"        r(b(0)))",
			By(
				finiteDarts,
				finite,
				root,
				crossed,
				At(spanningArcs, darts, representatives, r, next, a.TermAs[dart]("r(b(0))"))))
		arcs := a.Conjuncts(
			spanning,
			"K lies among the darts",
			"K has one arc fewer than the representatives",
			"the arcs of K join representatives",
			"differences along K integrate",
			"a potential constant across K is constant on the representatives")
		exists := a.Have(
			"any values t on K are taken by the gradient of a potential integrating t along K",
			"∀t:(prod(num, num) → real). ∃x:(prod(num, num) → real). "+
				"    corner_gradient(V, σ, n, b, x) ∧ «flow coordinate values»(K, t, x)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[dart, Real]]("t")
				_, integrates := c.ObtainAs[Fun[dart, Real]](
					"a potential p on the representatives integrates t along K",
					"∃p:(prod(num, num) → real). "+
						"    «flow coordinate values»(K, t, λd:prod(num, num). p(«next representative»(r, d)) - p(r(d)))",
					By(spanning))
				c.Take(c.TermAs[Fun[dart, Real]]("λd:prod(num, num). p(«next representative»(r, d)) - p(r(d))"))
				gradient := c.Have(
					"it is the gradient of p ∘ r, which is constant on runs as r is",
					"corner_gradient(V, σ, n, b, λd:prod(num, num). p(«next representative»(r, d)) - p(r(d)))",
					Simp(Fwd(port_map.CornerGradientDef)),
					Derive(func(e *Argument) {
						e.Take(e.TermAs[Fun[dart, Real]]("λd:prod(num, num). p(r(d))"))
						e.Show(
							"darts of one run have one representative",
							By(Normalized, representative))
					}))
				c.Show(
					"so it is a corner gradient with the values t on K",
					By(gradient, integrates))
			}))
		factors := a.Have(
			"a corner gradient is the difference of a potential on the representatives",
			Statement{
				Binders: "∀y:(prod(num, num) → real).",
				Hypotheses: []string{
					"corner_gradient(V, σ, n, b, y)",
				},
				Conclusion: "∃h:(prod(num, num) → real). " +
					"    «flow coordinate values»(port_darts(V), " +
					"        λd:prod(num, num). h(«next representative»(r, d)) - h(r(d)), " +
					"        y)",
			},
			Derive(func(c *Argument) {
				y := c.FixAs[Fun[dart, Real]]("y")
				_, potential := c.ObtainAs[Fun[dart, Real]](
					"y is the difference of a potential g constant on runs",
					"∃g:(prod(num, num) → real). "+
						"    «equality of corner runs»(V, σ, port_boundary(n, b), g) ∧ "+
						"    «flow coordinate values»(port_darts(V), λd:prod(num, num). g(port_rot(d)) - g(d), y)",
					By(c.Assume(), port_map.CornerGradientDef.At(V, σ, n, b, y)))
				g := c.TermAs[Fun[dart, Real]]("g")
				onRuns := c.Have(
					"g takes one value at darts with one representative",
					"∀d e:prod(num, num). d ∈ port_darts(V) ∧ e ∈ port_darts(V) ∧ r(d) = r(e) ⇒ g(d) = g(e)",
					Derive(func(e *Argument) {
						x := e.FixAs[dart]("d")
						z := e.FixAs[dart]("e")
						same := e.Assume()
						e.Show(
							"they lie in one run",
							By(same, representative.At(x, z), potential))
					}))
				_, factor := c.ObtainAs[Fun[dart, Real]](
					"so g factors through r",
					"∃h:(prod(num, num) → real). "+
						"    «flow coordinate values»(port_darts(V), λd:prod(num, num). h(r(d)), g)",
					By(
						onRuns,
						functions.FactorsLeftGen.At(c.TermAs[Set[dart]]("λd:prod(num, num). d ∈ port_darts(V)"), g, r)))
				c.Take(c.TermAs[Fun[dart, Real]]("h"))
				c.Show(
					"y(d) = g(port_rot(d)) - g(d) = h(r(port_rot(d))) - h(r(d))",
					Derive(func(e *Argument) {
						d := e.FixAs[dart]("d")
						dIn := e.Assume()
						e.Show(
							"read g through h at d and at its rotation",
							By(
								Normalized,
								dIn,
								factor.At(d),
								factor.At(e.TermAs[dart]("port_rot(d)")),
								potential,
								port_map.PortRotDart.At(V, d)))
					}))
			}))
		agree := a.Have(
			"two corner gradients equal on K are equal",
			Statement{
				Binders: "∀x y:(prod(num, num) → real).",
				Hypotheses: []string{
					"corner_gradient(V, σ, n, b, x)",
					"corner_gradient(V, σ, n, b, y)",
					"«flow coordinate values»(K, y, x)",
				},
				Conclusion: "«flow coordinate values»(port_darts(V), y, x)",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[dart, Real]]("x")
				y := c.FixAs[Fun[dart, Real]]("y")
				given := c.Conjuncts(
					c.Assume(),
					"x is a corner gradient",
					"so is y",
					"they agree on K")
				_, ofX := c.ObtainAs[Fun[dart, Real]](
					"x is the difference of a potential h on the representatives",
					"∃h:(prod(num, num) → real). "+
						"    «flow coordinate values»(port_darts(V), "+
						"        λd:prod(num, num). h(«next representative»(r, d)) - h(r(d)), "+
						"        x)",
					By(given[0], factors.At(x)))
				_, ofY := c.ObtainAs[Fun[dart, Real]](
					"and y of a potential k",
					"∃k:(prod(num, num) → real). "+
						"    «flow coordinate values»(port_darts(V), "+
						"        λd:prod(num, num). k(«next representative»(r, d)) - k(r(d)), "+
						"        y)",
					By(given[1], factors.At(y)))
				difference := c.TermAs[Fun[dart, Real]]("λz:prod(num, num). h(z) - k(z)")
				across := c.Have(
					"h - k is constant across the arcs of K, where x and y agree",
					"«constant across arcs»(r, «next representative»(r), K, λz:prod(num, num). h(z) - k(z))",
					Derive(func(e *Argument) {
						d := e.FixAs[dart]("d")
						dIn := e.Assume()
						isDart := e.Have(
							"an arc of K is a dart",
							"d ∈ port_darts(V)",
							BySets(dIn, spanning))
						e.Show(
							"the differences of h and of k along d agree",
							ByArith(dIn, isDart, given[2].At(d), ofX.At(d), ofY.At(d)))
					}))
				constant := c.Have(
					"so h - k is constant on the representatives",
					"«constant on vertices»(«run representatives»(V, r), r(b(0)), λz:prod(num, num). h(z) - k(z))",
					By(across, arcs[4].At(difference)))
				c.Show(
					"and the differences of h and of k agree at every dart",
					Derive(func(e *Argument) {
						d := e.FixAs[dart]("d")
						dIn := e.Assume()
						ends := e.Have(
							"r(d) and r(port_rot(d)) are representatives",
							"r(d) ∈ «run representatives»(V, r) ∧ «next representative»(r, d) ∈ «run representatives»(V, r)",
							By(dIn, At(arcEnds, V, r, d)))
						e.Show(
							"x(d) - y(d) is the change of h - k along d, which is zero",
							ByArith(
								ends,
								dIn,
								constant.At(e.TermAs[dart]("r(d)")),
								constant.At(e.TermAs[dart]("«next representative»(r, d)")),
								ofX.At(d),
								ofY.At(d)))
					}))
			}))
		coordinates := a.Have(
			"so the values on K determine a unique corner gradient",
			"∀t:(prod(num, num) → real). ∃x:(prod(num, num) → real). "+
				"    corner_gradient(V, σ, n, b, x) ∧ "+
				"    «flow coordinate values»(K, t, x) ∧ "+
				"    (∀y:(prod(num, num) → real). "+
				"        corner_gradient(V, σ, n, b, y) ∧ «flow coordinate values»(K, t, y) ⇒ "+
				"        «flow coordinate values»(port_darts(V), y, x))",
			Derive(func(c *Argument) {
				t := c.FixAs[Fun[dart, Real]]("t")
				x, made := c.ObtainAs[Fun[dart, Real]](
					"the gradient x with the values t on K",
					"∃x:(prod(num, num) → real). corner_gradient(V, σ, n, b, x) ∧ «flow coordinate values»(K, t, x)",
					By(exists.At(t)))
				c.Take(x)
				c.Show(
					"any other with the values t on K agrees with x on K, hence everywhere",
					By(made, agree))
			}))
		a.Show(
			"K is a set of free coordinates, one fewer than the runs",
			Simp(Fwd(port_map.PortDegreesOfFreedomDef)),
			Derive(func(c *Argument) {
				c.Take(K)
				c.Show(
					"K lies among the darts and has the counted size",
					By(spanning, count, coordinates))
			}))
	})
}
