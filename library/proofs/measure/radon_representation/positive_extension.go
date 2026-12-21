// positive_extension.go — the Hahn–Banach extension for a space of real
// functions: a linear functional below a sublinear one and equal to it at
// a given point, positive when the sublinear one is monotone.

package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_completeness"
	"github.com/euc-ai/xugo/library/proofs/relations/order"
	"github.com/euc-ai/xugo/library/registry"
)

// DominatedExtensionStep — a linear functional P dominated by a sublinear
// L on a subspace W of V extends to one more direction u of V with the
// domination kept: some value c at u has P(f) + t·c ≤ L(t·u + f) for
// every f in W and every real t. For v and w in W, P(v) + P(w) is
// P(v + w) ≤ L(v + w) ≤ L(v − u) + L(w + u), so each P(v) − L(v − u)
// lies below each L(w + u) − P(w), and c is the supremum of the former.
// V and W are closed only under a·f + g, so v − u, w + u and f/t are
// written in that form: −1·u + v, 1·u + w and (1/t − 1)·f + f.
// At t > 0 the bound c ≤ L(u + f/t) − P(f/t) is scaled by t, at t < 0
// the bound P(f/|t|) − L(f/|t| − u) ≤ c by |t|, and at t = 0 the claim
// is the domination on W.
var DominatedExtensionStep = dominatedExtensionStepThm{family.Add(registry.ProofEntry{
	Name: "DominatedExtensionStep",
	Key:  "prop_fe72588354cd8591",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A → real). " +
			"∀L:((A → real) → real). " +
			"∀W:set(A → real). " +
			"∀P:((A → real) → real). " +
			"∀u:(A → real).",
		Hypotheses: []string{
			"∀f g:(A → real). ∀a:real. " +
				"    f ∈ V ∧ g ∈ V ⇒ " +
				"    (λx:A. a * f(x) + g(x)) ∈ V ∧ " +
				"    L(λx:A. f(x) + g(x)) ≤ L(f) + L(g) ∧ " +
				"    (&0 ≤ a ⇒ L(λx:A. a * f(x)) = a * L(f))",
			"W ⊆ V",
			"W ≠ ∅",
			"∀f g:(A → real). ∀a:real. f ∈ W ∧ g ∈ W ⇒ (λx:A. a * f(x) + g(x)) ∈ W",
			"test_linear(W, P)",
			"∀f:(A → real). f ∈ W ⇒ P(f) ≤ L(f)",
			"u ∈ V",
		},
		Conclusion: "∃c:real. ∀f:(A → real). ∀t:real. f ∈ W ⇒ P(f) + t * c ≤ L(λx:A. t * u(x) + f(x))",
		Abbrev: Abbrev{
			{Name: "lowerValue", Text: "λy:real. ∃v:(A → real). v ∈ W ∧ y = P(v) - L(λx:A. -&1 * u(x) + v(x))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Fun[A, Real]]],
		L *Arrow[Fun[A, Real], Real],
		sublinear Fact,
		W *Expr[Set[Fun[A, Real]]],
		inV, nonEmpty, closed Fact,
		P *Arrow[Fun[A, Real], Real],
		linear, dominated Fact,
		u *Arrow[A, Real],
		uIn Fact,
	) {
		one, minusOne := a.Term("&1"), a.Term("-&1")
		additive := a.Unfolded(linear, TestLinearDef)
		separated := a.Have(
			"each P(v) − L(v − u) lies below each L(w + u) − P(w)",
			Statement{
				Binders:    "∀v w:(A → real).",
				Hypotheses: []string{"v ∈ W", "w ∈ W"},
				Conclusion: "P(v) - L(λx:A. -&1 * u(x) + v(x)) ≤ L(λx:A. &1 * u(x) + w(x)) - P(w)",
			},
			Derive(func(b *Argument) {
				v, w := b.Fix(), b.Fix()
				inW := b.Assume()
				inVBoth := b.Have(
					"v and w lie in V",
					"v ∈ V ∧ w ∈ V",
					BySets(inV, inW))
				vMinusU := b.Term("λx:A. -&1 * u(x) + v(x)")
				wPlusU := b.Term("λx:A. &1 * u(x) + w(x)")
				vPlusW := b.Term("λx:A. &1 * v(x) + w(x)")
				regroup := b.Have(
					"v + w is the sum of v − u and w + u",
					"(λx:A. &1 * v(x) + w(x)) = (λx:A. (-&1 * u(x) + v(x)) + (&1 * u(x) + w(x)))",
					ByArith())
				b.Show(
					"P(v) + P(w) = P(v + w) ≤ L(v + w) ≤ L(v − u) + L(w + u)",
					ByArith(
						additive.At(v, w, one),
						closed.At(v, w, one),
						dominated.At(vPlusW),
						sublinear.At(u, v, minusOne),
						sublinear.At(u, w, one),
						sublinear.At(vMinusU, wPlusU, one),
						regroup,
						uIn,
						inVBoth,
						inW))
			}))
		w0, w0In := a.Obtain(
			"W has a member w₀",
			"∃w:(A → real). w ∈ W",
			BySets(nonEmpty),
			Named("w₀"))
		occupied := a.Have(
			"P(w₀) − L(w₀ − u) is a lower value",
			"∃y:real. «lowerValue»(y)",
			Derive(func(b *Argument) {
				b.Take(b.Term("P(w₀) - L(λx:A. -&1 * u(x) + w₀(x))"))
				b.Take(w0)
				b.Show(
					"w₀ lies in W",
					By(w0In))
			}))
		bounds := a.Have(
			"each upper value L(w + u) − P(w) bounds the lower values",
			"∀w:(A → real). w ∈ W ⇒ ∀y:real. «lowerValue»(y) ⇒ y ≤ L(λx:A. &1 * u(x) + w(x)) - P(w)",
			Derive(func(b *Argument) {
				w := b.Fix()
				wIn := b.Assume()
				b.Fix()
				v, vAt := b.Unpack(b.Assume())
				b.Show(
					"the separation at v and w",
					By(Normalized, separated.At(v, w), wIn, vAt))
			}))
		bounded := a.Have(
			"L(w₀ + u) − P(w₀) bounds the lower values",
			"∃M:real. ∀y:real. «lowerValue»(y) ⇒ y ≤ M",
			Derive(func(b *Argument) {
				b.Take(b.Term("L(λx:A. &1 * u(x) + w₀(x)) - P(w₀)"))
				b.Show(
					"the bound at w₀",
					By(bounds.At(w0), w0In))
			}))
		M, sup := a.Unpack(
			GroupPremises(occupied, bounded, At(real_completeness.RealComplete, a.Term("«lowerValue»"))))
		least := a.Conjuncts(
			sup,
			"M bounds the lower values",
			"M lies below every bound of them")
		below := a.Have(
			"each lower value is at most M",
			"∀v:(A → real). v ∈ W ⇒ P(v) - L(λx:A. -&1 * u(x) + v(x)) ≤ M",
			By(least[0]))
		above := a.Have(
			"M is at most each upper value",
			"∀w:(A → real). w ∈ W ⇒ M ≤ L(λx:A. &1 * u(x) + w(x)) - P(w)",
			Derive(func(b *Argument) {
				w := b.Fix()
				wIn := b.Assume()
				b.Show(
					"M is the least bound of the lower values",
					By(least[1].At(b.Term("L(λx:A. &1 * u(x) + w(x)) - P(w)")), bounds.At(w), wIn))
			}))
		a.Take(M)
		f, t := a.Fix(), a.Fix()
		fIn := a.Assume()
		a.Cases(a.Term("&0 < t"))
		a.When(
			"t > 0: scale the upper bound at f/t by t",
			func(b *Argument, positive Fact) {
				scale := b.Term("&1 / t - &1")
				shrunk := b.Term("λx:A. (&1 / t - &1) * f(x) + f(x)")
				shifted := b.Term("λx:A. &1 * u(x) + ((&1 / t - &1) * f(x) + f(x))")
				shrunkIn := b.Have(
					"f/t lies in W and in V",
					"(λx:A. (&1 / t - &1) * f(x) + f(x)) ∈ W ∧ (λx:A. (&1 / t - &1) * f(x) + f(x)) ∈ V",
					BySets(closed.At(f, f, scale), fIn, inV))
				rescaled := b.Have(
					"t·(u + f/t) is t·u + f",
					"(λx:A. t * (&1 * u(x) + ((&1 / t - &1) * f(x) + f(x)))) = (λx:A. t * u(x) + f(x))",
					ByArith(positive))
				b.Show(
					"t·c ≤ t·L(u + f/t) − P(f) = L(t·u + f) − P(f)",
					ByArith(
						additive.At(f, f, scale),
						above.At(shrunk),
						sublinear.At(u, shrunk, one),
						sublinear.At(shifted, u, t),
						rescaled,
						positive,
						fIn,
						uIn,
						shrunkIn))
			})
		a.Otherwise(
			"t ≤ 0",
			func(b *Argument, notPositive Fact) {
				b.Cases(b.Term("t = &0"))
				b.When(
					"t = 0: the domination on W",
					func(c *Argument, zero Fact) {
						still := c.Have(
							"0·u + f is f",
							"(λx:A. t * u(x) + f(x)) = f",
							ByArith(zero))
						c.Show(
							"P(f) ≤ L(f)",
							ByArith(dominated.At(f), still, zero, fIn))
					})
				b.Otherwise(
					"t < 0: scale the lower bound at f/|t| by |t|",
					func(c *Argument, nonzero Fact) {
						scale := c.Term("-&1 / t - &1")
						shrunk := c.Term("λx:A. (-&1 / t - &1) * f(x) + f(x)")
						shifted := c.Term("λx:A. -&1 * u(x) + ((-&1 / t - &1) * f(x) + f(x))")
						shrunkIn := c.Have(
							"f/|t| lies in W and in V",
							"(λx:A. (-&1 / t - &1) * f(x) + f(x)) ∈ W ∧ (λx:A. (-&1 / t - &1) * f(x) + f(x)) ∈ V",
							BySets(closed.At(f, f, scale), fIn, inV))
						rescaled := c.Have(
							"|t|·(f/|t| − u) is t·u + f",
							"(λx:A. -t * (-&1 * u(x) + ((-&1 / t - &1) * f(x) + f(x)))) = (λx:A. t * u(x) + f(x))",
							ByArith(nonzero))
						c.Show(
							"P(f) − |t|·L(f/|t| − u) ≤ |t|·c, and |t|·L(f/|t| − u) = L(t·u + f)",
							ByArith(
								additive.At(f, f, scale),
								below.At(shrunk),
								sublinear.At(u, shrunk, minusOne),
								sublinear.At(shifted, u, c.Term("-t")),
								rescaled,
								nonzero,
								notPositive,
								fIn,
								uIn,
								shrunkIn))
					})
			})
	}),
})}

// DominatedExtension — the Hahn–Banach theorem for a space V of real
// functions: a sublinear L on V is dominated by a linear P on V that
// agrees with L at a given h. A graph is a set of pairs (f, r) read as
// "P(f) = r"; the dominated graphs are those inside V × ℝ below L, closed
// under combination, single-valued and through (h, L(h)). The line
// {(t·h, t·L(h))} is one, since t·L(h) ≤ L(t·h) for t of either sign;
// the union of a chain of them is one; so Zorn's lemma gives a maximal M.
// Its domain W is all of V: for u outside W, DominatedExtensionStep gives
// a value c at u, and the graph of P(w) + s·c at w + s·u is a dominated
// graph strictly containing M. V is closed only under a·f + g, so −h, t·h
// and 0 are written in that form: −2·h + h, (t − 1)·h + h and −1·h + h.
var DominatedExtension = dominatedExtensionThm{family.Add(registry.ProofEntry{
	Name: "DominatedExtension",
	Key:  "prop_f5fb32abe8c2560",
	Build: family.Sections(Statement{
		Binders: "∀V:set(A → real). ∀L:((A → real) → real). ∀h:(A → real).",
		Hypotheses: []string{
			"h ∈ V",
			"∀f g:(A → real). ∀a:real. " +
				"    f ∈ V ∧ g ∈ V ⇒ " +
				"    (λx:A. a * f(x) + g(x)) ∈ V ∧ " +
				"    L(λx:A. f(x) + g(x)) ≤ L(f) + L(g) ∧ " +
				"    (&0 ≤ a ⇒ L(λx:A. a * f(x)) = a * L(f))",
		},
		Conclusion: "∃P:((A → real) → real). " +
			"    test_linear(V, P) ∧ P(h) = L(h) ∧ (∀f:(A → real). f ∈ V ⇒ P(f) ≤ L(f))",
		Abbrev: Abbrev{
			{Name: "dominatedGraph", Text: "λG:set(prod(A → real, real)). " +
				"    (∀f:(A → real). ∀r:real. (f, r) ∈ G ⇒ f ∈ V ∧ r ≤ L(f)) ∧ " +
				"    (∀f g:(A → real). ∀r s a:real. " +
				"        (f, r) ∈ G ∧ (g, s) ∈ G ⇒ ((λx:A. a * f(x) + g(x)), a * r + s) ∈ G) ∧ " +
				"    (∀f:(A → real). ∀r s:real. (f, r) ∈ G ∧ (f, s) ∈ G ⇒ r = s) ∧ " +
				"    (h, L(h)) ∈ G"},
			{Name: "line", Text: "{(λx:A. (t - &1) * h(x) + h(x), t * L(h)) | t:real | ⊤}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		line := ctx.Lemma(Statement{
			Binders: "∀V:set(A → real). ∀L:((A → real) → real). ∀h:(A → real).",
			Hypotheses: []string{
				"h ∈ V",
				"∀f g:(A → real). ∀a:real. " +
					"    f ∈ V ∧ g ∈ V ⇒ " +
					"    (λx:A. a * f(x) + g(x)) ∈ V ∧ " +
					"    L(λx:A. f(x) + g(x)) ≤ L(f) + L(g) ∧ " +
					"    (&0 ≤ a ⇒ L(λx:A. a * f(x)) = a * L(f))",
			},
			Conclusion: "«dominatedGraph»(«line»)",
		}, func(
			a *Argument,
			V *Expr[Set[Fun[A, Real]]],
			L *Arrow[Fun[A, Real], Real],
			h *Arrow[A, Real],
			hIn, sublinear Fact,
		) {
			zero, one, minusTwo := a.Term("&0"), a.Term("&1"), a.Term("-&2")
			negH := a.Term("λx:A. -&2 * h(x) + h(x)")
			cancel := a.Have(
				"h + (−h) is 0·h",
				"(λx:A. h(x) + (-&2 * h(x) + h(x))) = (λx:A. &0 * h(x))",
				ByArith())
			balanced := a.Have(
				"0 = L(0·h) ≤ L(h) + L(−h)",
				"&0 ≤ L(h) + L(λx:A. -&2 * h(x) + h(x))",
				ByArith(sublinear.At(h, negH, zero), sublinear.At(h, h, minusTwo), cancel, hIn))
			_, sDef := a.LetAs[Set[Prod[Fun[A, Real], Real]]](
				"S", "«line»")
			inS := a.Have(
				"(f, r) lies on the line when f = t·h and r = t·L(h)",
				"∀f:(A → real). ∀r:real. (f, r) ∈ S ⇔ ∃t:real. f = (λx:A. (t - &1) * h(x) + h(x)) ∧ r = t * L(h)",
				Derive(func(b *Argument) {
					b.Fix()
					b.Fix()
					b.Do(sDef.Rw())
					b.Iff()
					b.Forward(
						"a pair of the line is (t·h, t·L(h))",
						func(c *Argument, in Fact) {
							_, pair := c.Unpack(in)
							c.Show(
								"compare the components",
								By(pair, pairs.PairEq))
						})
					b.Backward(
						"(t·h, t·L(h)) is a pair of the line",
						func(c *Argument, at Fact) {
							_, parts := c.Unpack(at)
							c.Show(
								"the pair at t",
								By(parts))
						})
				}))
			lineDominated := a.Have(
				"the line lies in V × ℝ below L",
				"∀f:(A → real). ∀r:real. (f, r) ∈ S ⇒ f ∈ V ∧ r ≤ L(f)",
				Derive(func(b *Argument) {
					f, r := b.Fix(), b.Fix()
					in := b.Assume()
					t, at := b.Obtain(
						"f = t·h and r = t·L(h)",
						"∃t:real. f = (λx:A. (t - &1) * h(x) + h(x)) ∧ r = t * L(h)",
						By(inS.At(f, r), in))
					b.Cases(b.Term("&0 ≤ t"))
					b.When(
						"t ≥ 0: L(t·h) = t·L(h)",
						func(c *Argument, nonnegative Fact) {
							scaled := c.Have(
								"f is t·h",
								"f = (λx:A. t * h(x))",
								ByArith(at))
							c.Show(
								"homogeneity at t",
								ByArith(sublinear.At(h, h, c.Term("t - &1")), sublinear.At(h, h, t), scaled, nonnegative, hIn, at))
						})
					b.Otherwise(
						"t < 0: L(t·h) = |t|·L(−h) ≥ −|t|·L(h)",
						func(c *Argument, negative Fact) {
							reflected := c.Have(
								"f is |t|·(−h)",
								"f = (λx:A. -t * (-&2 * h(x) + h(x)))",
								ByArith(at))
							c.Show(
								"homogeneity at |t|, and L(h) + L(−h) ≥ 0",
								ByArith(
									sublinear.At(h, h, c.Term("t - &1")),
									sublinear.At(h, h, minusTwo),
									sublinear.At(negH, h, c.Term("-t")),
									negative,
									reflected,
									balanced,
									hIn,
									at))
						})
				}))
			lineClosed := a.Have(
				"the line is closed under combination",
				"∀f g:(A → real). ∀r s a:real. (f, r) ∈ S ∧ (g, s) ∈ S ⇒ ((λx:A. a * f(x) + g(x)), a * r + s) ∈ S",
				Derive(func(b *Argument) {
					f, g, r, s := b.Fix(), b.Fix(), b.Fix(), b.Fix()
					b.Fix()
					both := b.Assume()
					_, atF := b.Obtain(
						"f = t·h and r = t·L(h)",
						"∃t:real. f = (λx:A. (t - &1) * h(x) + h(x)) ∧ r = t * L(h)",
						By(inS.At(f, r), both))
					_, atG := b.Obtain(
						"g = t′·h and s = t′·L(h)",
						"∃t':real. g = (λx:A. (t' - &1) * h(x) + h(x)) ∧ s = t' * L(h)",
						By(inS.At(g, s), both))
					combined := b.Have(
						"a·f + g is (a·t + t′)·h",
						"(λx:A. a * f(x) + g(x)) = (λx:A. (a * t + t' - &1) * h(x) + h(x)) ∧ "+
							"a * r + s = (a * t + t') * L(h)",
						ByArith(atF, atG))
					b.Show(
						"the pair at a·t + t′",
						By(inS.At(b.Term("λx:A. a * f(x) + g(x)"), b.Term("a * r + s")), combined))
				}))
			lineSingleValued := a.Have(
				"the line is single-valued",
				"∀f:(A → real). ∀r s:real. (f, r) ∈ S ∧ (f, s) ∈ S ⇒ r = s",
				Derive(func(b *Argument) {
					f, r, s := b.Fix(), b.Fix(), b.Fix()
					both := b.Assume()
					_, _, at := b.Obtain2(
						"f = t·h = u·h, r = t·L(h) and s = u·L(h)",
						"∃t u:real. "+
							"    f = (λx:A. (t - &1) * h(x) + h(x)) ∧ "+
							"    r = t * L(h) ∧ "+
							"    f = (λx:A. (u - &1) * h(x) + h(x)) ∧ "+
							"    s = u * L(h)",
						By(inS.At(f, r), inS.At(f, s), both))
					b.Cases(b.Term("t = u"))
					b.When(
						"t = u",
						func(c *Argument, same Fact) {
							c.Show(
								"r = t·L(h) = s",
								ByArith(same, at))
						})
					b.Otherwise(
						"t ≠ u: then h vanishes, and so does L(h)",
						func(c *Argument, apart Fact) {
							pointwise := c.Have(
								"t·h and u·h agree at each point",
								"∀y:A. (t - &1) * h(y) + h(y) = (u - &1) * h(y) + h(y)",
								By(Normalized, at))
							vanishes := c.Have(
								"h is 0·h",
								"h = (λx:A. &0 * h(x))",
								Funext(),
								Derive(func(d *Argument) {
									y := d.Fix()
									d.Show(
										"(t − u)·h(y) = 0 with t ≠ u",
										ByArith(apart, pointwise.At(y)))
								}))
							nothing := c.Have(
								"L(h) = L(0·h) = 0",
								"L(h) = &0",
								ByArith(sublinear.At(h, h, zero), vanishes, hIn))
							c.Show(
								"r = s = 0",
								ByArith(nothing, at))
						})
				}))
			hOnLine := a.Have(
				"(h, L(h)) lies on the line",
				"(h, L(h)) ∈ S",
				Derive(func(b *Argument) {
					// ByArith closes an equation (λx. …) = f, either way round, only
					// where the unit laws 0·y = 0, 1·y = y, 0 + y = y bring the body to
					// f(x) (0·u + f below); a body that needs arithmetic of its own,
					// (1 − 1)·h + h here or 1·u + (−h + h) further on, is compared
					// pointwise after Funext.
					unit := b.Have(
						"h is 1·h",
						"(λx:A. (&1 - &1) * h(x) + h(x)) = h",
						Funext(),
						Derive(func(d *Argument) {
							d.Fix()
							d.Show(
								"pointwise",
								ByArith())
						}))
					atOne := b.Have(
						"h = 1·h and L(h) = 1·L(h)",
						"∃t:real. h = (λx:A. (t - &1) * h(x) + h(x)) ∧ L(h) = t * L(h)",
						Derive(func(d *Argument) {
							d.Take(one)
							d.Show(
								"at t = 1",
								ByArith(unit))
						}))
					b.Show(
						"the pair at t = 1",
						By(inS.At(h, b.Term("L(h)")), atOne))
				}))
			a.Show(
				"so the line is a dominated graph",
				By(lineDominated, lineClosed, lineSingleValued, hOnLine))
		})
		unions := ctx.Lemma(Statement{
			Binders: "∀V:set(A → real). " +
				"∀L:((A → real) → real). " +
				"∀h:(A → real). " +
				"∀c:set(set(prod(A → real, real))).",
			Hypotheses: []string{
				"∀G:set(prod(A → real, real)). G ∈ c ⇒ «dominatedGraph»(G)",
				"c ≠ ∅",
				"∀s t:set(prod(A → real, real)). s ∈ c ∧ t ∈ c ⇒ s ⊆ t ∨ t ⊆ s",
			},
			Conclusion: "«dominatedGraph»(⋃c)",
		}, func(
			a *Argument,
			V *Expr[Set[Fun[A, Real]]],
			L *Arrow[Fun[A, Real], Real],
			h *Arrow[A, Real],
			c *Expr[Set[Set[Prod[Fun[A, Real], Real]]]],
			members, nonEmpty, isChain Fact,
		) {
			valued := a.Have(
				"the union lies in V × ℝ below L",
				"∀f:(A → real). ∀r:real. (f, r) ∈ ⋃c ⇒ f ∈ V ∧ r ≤ L(f)",
				BySets(members))
			closed := a.Have(
				"the union is closed under combination",
				"∀f g:(A → real). ∀r s a:real. (f, r) ∈ ⋃c ∧ (g, s) ∈ ⋃c ⇒ (λx:A. a * f(x) + g(x), a * r + s) ∈ ⋃c",
				Derive(func(b *Argument) {
					b.Fix("f")
					b.Fix("g")
					b.Fix("r")
					b.Fix("s")
					b.Fix("a")
					in := b.Assume()
					G, H, both := b.Obtain2(
						"(f, r) lies in some G of c and (g, s) in some H",
						"∃G H:set(prod(A → real, real)). G ∈ c ∧ H ∈ c ∧ (f, r) ∈ G ∧ (g, s) ∈ H",
						BySets(in))
					b.Show(
						"the larger of G and H holds both pairs and their combination",
						BySets(isChain.At(G, H), members.At(G), members.At(H), both))
				}))
			singleValued := a.Have(
				"the union is single-valued",
				"∀f:(A → real). ∀r s:real. (f, r) ∈ ⋃c ∧ (f, s) ∈ ⋃c ⇒ r = s",
				Derive(func(b *Argument) {
					b.Fix()
					b.Fix()
					b.Fix()
					in := b.Assume()
					G, H, both := b.Obtain2(
						"(f, r) lies in some G of c and (f, s) in some H",
						"∃G H:set(prod(A → real, real)). G ∈ c ∧ H ∈ c ∧ (f, r) ∈ G ∧ (f, s) ∈ H",
						BySets(in))
					b.Show(
						"the larger of G and H holds both pairs",
						BySets(isChain.At(G, H), members.At(G), members.At(H), both))
				}))
			through := a.Have(
				"the union holds (h, L(h))",
				"(h, L(h)) ∈ ⋃c",
				BySets(members, nonEmpty))
			a.Show(
				"so the union is a dominated graph",
				By(valued, closed, singleValued, through))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[Fun[A, Real]]],
			L *Arrow[Fun[A, Real], Real],
			h *Arrow[A, Real],
			hIn, sublinear Fact,
		) {
			zero, one, minusOne := a.Term("&0"), a.Term("&1"), a.Term("-&1")
			F, fDef := a.LetAs[Set[Set[Prod[Fun[A, Real], Real]]]](
				"F", "{G:set(prod(A → real, real)) | «dominatedGraph»(G)}")
			inF := a.Have(
				"F holds the dominated graphs",
				"∀G:set(prod(A → real, real)). G ∈ F ⇔ «dominatedGraph»(G)",
				BySets(fDef))
			lineInF := a.Have(
				"the line through (h, L(h)) is a dominated graph",
				"«line» ∈ F",
				By(inF.At(a.Term("«line»")), At(line, V, L, h), hIn, sublinear))
			nonEmpty := a.Have(
				"F is not empty",
				"F ≠ ∅",
				BySets(lineInF))

			chains := a.Have(
				"F contains the union of each nonempty chain of its members",
				Statement{
					Binders: "∀c:set(set(prod(A → real, real))).",
					Hypotheses: []string{
						"c ⊆ F",
						"c ≠ ∅",
						"∀s t:set(prod(A → real, real)). s ∈ c ∧ t ∈ c ⇒ s ⊆ t ∨ t ⊆ s",
					},
					Conclusion: "⋃c ∈ F",
				},
				Derive(func(b *Argument) {
					c := b.Fix()
					parts := b.Conjuncts(
						b.Assume(),
						"c lies in F",
						"c is not empty",
						"c is a chain")
					members := b.Have(
						"each member of c is a dominated graph",
						"∀G:set(prod(A → real, real)). G ∈ c ⇒ «dominatedGraph»(G)",
						Derive(func(d *Argument) {
							G := d.Fix()
							in := d.Assume()
							inFG := d.Have(
								"G lies in F",
								"G ∈ F",
								BySets(parts[0], in))
							d.Show(
								"the reading of F",
								By(inF.At(G), inFG))
						}))
					b.Show(
						"and the union of a chain of dominated graphs is one",
						By(inF.At(b.Term("⋃c")), At(unions, V, L, h, c), members, parts[1], parts[2]))
				}))

			// A maximal dominated graph, and the functional it is the graph of.
			M, maximal := a.Obtain(
				"Zorn's lemma: a dominated graph M that no other dominated graph contains",
				"∃M:set(prod(A → real, real)). M ∈ F ∧ (∀N:set(prod(A → real, real)). N ∈ F ∧ M ⊆ N ⇒ N = M)",
				By(nonEmpty, chains, At(order.ZornFamily, F)))
			maximality := a.Conjuncts(
				maximal,
				"M lies in F",
				"no dominated graph strictly contains M")
			graph := a.Have(
				"M is a dominated graph",
				"«dominatedGraph»(M)",
				By(inF.At(M), maximality[0]))
			mParts := a.Conjuncts(
				graph,
				"M lies in V × ℝ below L",
				"M is closed under combination",
				"M is single-valued",
				"M holds (h, L(h))")
			P, pDef := a.LetAs[Fun[Fun[A, Real], Real]]("P", "λf:(A → real). εr:real. (f, r) ∈ M")
			W, wDef := a.LetAs[Set[Fun[A, Real]]]("W", "{f:A → real | ∃r:real. (f, r) ∈ M}")
			value := a.Have(
				"P reads M",
				"∀f:(A → real). ∀r:real. (f, r) ∈ M ⇒ P(f) = r",
				By(pDef, mParts[2]))
			inW := a.Have(
				"f lies in W when (f, P(f)) lies in M",
				"∀f:(A → real). f ∈ W ⇔ (f, P(f)) ∈ M",
				BySets(wDef, value))
			hInW := a.Have(
				"h lies in W",
				"h ∈ W",
				BySets(wDef, mParts[3]))
			wInV := a.Have(
				"W lies in V and is not empty",
				"W ⊆ V ∧ W ≠ ∅",
				BySets(wDef, mParts[0], mParts[3]))
			wParts := a.Conjuncts(
				wInV,
				"W lies in V",
				"W is not empty")
			combines := a.Have(
				"W is closed under combination and P is linear on it",
				Statement{
					Binders:    "∀f g:(A → real). ∀a:real.",
					Hypotheses: []string{"f ∈ W", "g ∈ W"},
					Conclusion: "(λx:A. a * f(x) + g(x)) ∈ W ∧ P(λx:A. a * f(x) + g(x)) = a * P(f) + P(g)",
				},
				Derive(func(b *Argument) {
					f, g, α := b.Fix(), b.Fix(), b.Fix()
					both := b.Assume()
					sum := b.Term("λx:A. a * f(x) + g(x)")
					b.Show(
						"(a·f + g, a·P(f) + P(g)) lies in M",
						By(
							mParts[1].At(f, g, b.Term("P(f)"), b.Term("P(g)"), α),
							inW.At(f),
							inW.At(g),
							inW.At(sum),
							value.At(sum, b.Term("a * P(f) + P(g)")),
							both))
				}))
			linearW := a.Have(
				"P is linear on W",
				"test_linear(W, P)",
				Derive(func(b *Argument) {
					b.Do(Unfold(TestLinearDef))
					b.Show(
						"the linearity above",
						By(combines))
				}))
			dominatedW := a.Have(
				"P lies below L on W",
				"∀f:(A → real). f ∈ W ⇒ P(f) ≤ L(f)",
				By(inW, mParts[0]))

			full := a.Have(
				"W is all of V",
				"∀u:(A → real). u ∈ V ⇒ u ∈ W",
				Derive(func(b *Argument) {
					u := b.Fix()
					uIn := b.Assume()
					outside := b.SupposeNot()
					_, step := b.Obtain(
						"a value c at u keeps P below L",
						"∃c:real. ∀f:(A → real). ∀t:real. f ∈ W ⇒ P(f) + t * c ≤ L(λx:A. t * u(x) + f(x))",
						By(
							sublinear,
							wParts[0],
							wParts[1],
							combines,
							linearW,
							dominatedW,
							uIn,
							At(DominatedExtensionStep, V, L, W, P, u)))
					_, eDef := b.LetAs[Set[Prod[Fun[A, Real], Real]]](
						"E",
						"{(λx:A. s * u(x) + w(x), s * c + P(w)) | w:A → real, s:real | w ∈ W}")
					inE := b.Have(
						"(f, r) lies in E when f = s·u + w and r = s·c + P(w) for w in W",
						"∀f:(A → real). ∀r:real. "+
							"    (f, r) ∈ E ⇔ ∃w:(A → real). ∃s:real. w ∈ W ∧ f = (λx:A. s * u(x) + w(x)) ∧ r = s * c + P(w)",
						Derive(func(d *Argument) {
							d.Fix()
							d.Fix()
							d.Do(eDef.Rw())
							d.Iff()
							d.Forward(
								"a pair of E is (s·u + w, s·c + P(w))",
								func(e *Argument, in Fact) {
									_, _, pair := e.Unpack2(in)
									e.Show(
										"compare the components",
										By(pair, pairs.PairEq))
								})
							d.Backward(
								"(s·u + w, s·c + P(w)) is a pair of E",
								func(e *Argument, at Fact) {
									_, _, parts := e.Unpack2(at)
									e.Show(
										"the pair at w and s",
										By(parts))
								})
						}))
					extension := b.Have(
						"E is a dominated graph that holds M",
						"«dominatedGraph»(E) ∧ M ⊆ E",
						Derive(func(c *Argument) {
							eDominated := c.Have(
								"E lies in V × ℝ below L",
								"∀f:(A → real). ∀r:real. (f, r) ∈ E ⇒ f ∈ V ∧ r ≤ L(f)",
								Derive(func(d *Argument) {
									f, r := d.Fix(), d.Fix()
									in := d.Assume()
									w, s, at := d.Obtain2(
										"f = s·u + w and r = s·c + P(w)",
										"∃w:(A → real). ∃s:real. w ∈ W ∧ f = (λx:A. s * u(x) + w(x)) ∧ r = s * c + P(w)",
										By(inE.At(f, r), in))
									wV := d.Have(
										"w lies in V",
										"w ∈ V",
										BySets(wParts[0], at))
									d.Show(
										"the value c at w and s",
										ByArith(sublinear.At(u, w, s), step.At(w, s), uIn, wV, at))
								}))
							eClosed := c.Have(
								"E is closed under combination",
								"∀f g:(A → real). ∀p q a:real. (f, p) ∈ E ∧ (g, q) ∈ E ⇒ ((λx:A. a * f(x) + g(x)), a * p + q) ∈ E",
								Derive(func(d *Argument) {
									f, g, p, q, α := d.Fix(), d.Fix(), d.Fix(), d.Fix(), d.Fix()
									both := d.Assume()
									v, w, _, _, at := d.Obtain4(
										"f = m·u + v, p = m·c + P(v), g = n·u + w and q = n·c + P(w)",
										"∃v w:(A → real). ∃m n:real. "+
											"    v ∈ W ∧ "+
											"    f = (λx:A. m * u(x) + v(x)) ∧ "+
											"    p = m * c + P(v) ∧ "+
											"    w ∈ W ∧ "+
											"    g = (λx:A. n * u(x) + w(x)) ∧ "+
											"    q = n * c + P(w)",
										By(inE.At(f, p), inE.At(g, q), both))
									combined := d.Have(
										"a·f + g is (a·m + n)·u + (a·v + w)",
										"(λx:A. a * f(x) + g(x)) = (λx:A. (a * m + n) * u(x) + (a * v(x) + w(x))) ∧ "+
											"a * p + q = (a * m + n) * c + P(λx:A. a * v(x) + w(x))",
										ByArith(combines.At(v, w, α), at))
									d.Show(
										"the pair at a·v + w and a·m + n",
										By(
											inE.At(d.Term("λx:A. a * f(x) + g(x)"), d.Term("a * p + q")),
											combines.At(v, w, α),
											combined,
											at))
								}))
							eSingleValued := c.Have(
								"E is single-valued, u lying outside W",
								"∀f:(A → real). ∀p q:real. (f, p) ∈ E ∧ (f, q) ∈ E ⇒ p = q",
								Derive(func(d *Argument) {
									f, p, q := d.Fix(), d.Fix(), d.Fix()
									both := d.Assume()
									v, w, _, _, at := d.Obtain4(
										"f = m·u + v = n·u + w, p = m·c + P(v) and q = n·c + P(w)",
										"∃v w:(A → real). ∃m n:real. "+
											"    v ∈ W ∧ "+
											"    f = (λx:A. m * u(x) + v(x)) ∧ "+
											"    p = m * c + P(v) ∧ "+
											"    w ∈ W ∧ "+
											"    f = (λx:A. n * u(x) + w(x)) ∧ "+
											"    q = n * c + P(w)",
										By(inE.At(f, p), inE.At(f, q), both))
									pointwise := d.Have(
										"m·u + v and n·u + w agree at each point",
										"∀y:A. m * u(y) + v(y) = n * u(y) + w(y)",
										By(Normalized, at))
									d.Cases(d.Term("m = n"))
									d.When(
										"m = n: then v = w",
										func(e *Argument, same Fact) {
											equal := e.Have(
												"v = w",
												"v = w",
												Funext(),
												Derive(func(k *Argument) {
													y := k.Fix()
													k.Show(
														"cancel m·u(y)",
														ByArith(pointwise.At(y), same))
												}))
											e.Show(
												"p = q",
												ByArith(equal, same, at))
										})
									d.Otherwise(
										"m ≠ n: then u = (w − v)/(m − n) would lie in W",
										func(e *Argument, apart Fact) {
											solved := e.Have(
												"u = (w − v)/(m − n)",
												"u = (λx:A. &1 / (m - n) * w(x) + ((-(&1 / (m - n)) - &1) * v(x) + v(x)))",
												Funext(),
												Derive(func(k *Argument) {
													y := k.Fix()
													k.Show(
														"solve for u(y)",
														ByArith(apart, pointwise.At(y)))
												}))
											ratio := e.Term("&1 / (m - n)")
											e.Show(
												"u would lie in W",
												By(
													combines.At(v, v, e.Term("-(&1 / (m - n)) - &1")),
													combines.At(w, e.Term("λx:A. (-(&1 / (m - n)) - &1) * v(x) + v(x)"), ratio),
													outside,
													solved,
													at))
										})
								}))
							mInE := c.Have(
								"each pair of M lies in E, at s = 0",
								"∀f:(A → real). ∀r:real. (f, r) ∈ M ⇒ (f, r) ∈ E",
								Derive(func(d *Argument) {
									f, r := d.Fix(), d.Fix()
									in := d.Assume()
									still := d.Have(
										"0·u + f is f",
										"(λx:A. &0 * u(x) + f(x)) = f",
										ByArith())
									at := d.Have(
										"f = 0·u + f and r = 0·c + P(f)",
										"∃w:(A → real). ∃s:real. w ∈ W ∧ f = (λx:A. s * u(x) + w(x)) ∧ r = s * c + P(w)",
										Derive(func(k *Argument) {
											k.Take(f)
											k.Take(zero)
											k.Show(
												"f lies in W with P(f) = r",
												ByArith(value.At(f, r), inW.At(f), still, in))
										}))
									d.Show(
										"the pair at f and 0",
										By(inE.At(f, r), at))
								}))
							contains := c.Have(
								"M lies in E",
								"M ⊆ E",
								BySets(mInE, pairs.PairEta))
							c.Show(
								"so E is a dominated graph, and it holds M",
								By(eDominated, eClosed, eSingleValued, mInE.At(h, c.Term("L(h)")), mParts[3], contains))
						}))
					same := b.Have(
						"E is M",
						"E = M",
						By(maximality[1].At(b.Term("E")), inF.At(b.Term("E")), extension))
					nought := b.Term("λx:A. -&1 * h(x) + h(x)")
					noughtIn := b.Have(
						"0 = −h + h lies in W",
						"(λx:A. -&1 * h(x) + h(x)) ∈ W",
						By(combines.At(h, h, minusOne), hInW))
					recovered := b.Have(
						"1·u + 0 is u",
						"(λx:A. &1 * u(x) + (-&1 * h(x) + h(x))) = u",
						Funext(),
						Derive(func(d *Argument) {
							d.Fix()
							d.Show(
								"pointwise",
								ByArith())
						}))
					onU := b.Have(
						"u = 1·u + 0 and 1·c + P(0) is the value at 1 and 0",
						"∃w:(A → real). ∃s:real. "+
							"    w ∈ W ∧ u = (λx:A. s * u(x) + w(x)) ∧ &1 * c + P(λx:A. -&1 * h(x) + h(x)) = s * c + P(w)",
						Derive(func(d *Argument) {
							d.Take(nought)
							d.Take(one)
							d.Show(
								"0 lies in W",
								By(noughtIn, recovered))
						}))
					b.Show(
						"then (u, c + P(0)) lies in E = M, so u lies in W",
						BySets(outside, inE.At(u, b.Term("&1 * c + P(λx:A. -&1 * h(x) + h(x))")), onU, wDef, same))
				}))
			a.Take(P)
			linearV := a.Have(
				"P is linear on V",
				"test_linear(V, P)",
				Derive(func(b *Argument) {
					b.Do(Unfold(TestLinearDef))
					f, g, α := b.Fix(), b.Fix(), b.Fix()
					both := b.Assume()
					b.Show(
						"f and g lie in W",
						By(combines.At(f, g, α), full.At(f), full.At(g), both))
				}))
			a.Show(
				"P is linear on V, agrees with L at h and lies below L",
				By(linearV, value.At(h, a.Term("L(h)")), mParts[3], full, dominatedW))
		})
	}),
})}

// PositiveExtension — the Hahn–Banach extension through h, positive when
// L is monotone. DominatedExtension gives a linear P on V below L with
// P(h) = L(h). For monotone L and f ≥ 0 in V, −f ≤ 0·f pointwise, so
// −P(f) = P(−f) ≤ L(−f) ≤ L(0·f) = 0. V is closed only under a·f + g, so
// −f and 0 are written in that form: −2·f + f and −1·f + f.
var PositiveExtension = positiveExtensionThm{family.Add(registry.ProofEntry{
	Name: "PositiveExtension",
	Key:  "prop_af51bc7393b8402f",
	Reading: "V is any set of real functions closed under a·f + g, with no topology or " +
		"norm, and L is asked to be subadditive and positively homogeneous on V alone; its " +
		"values off V, like P's, play no part. Monotonicity of L is the antecedent of the " +
		"last conjunct, not a hypothesis, so one P serves both readings. Choice enters " +
		"twice: Zorn's lemma gives the maximal dominated graph, and ε reads P off it.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(A → real). ∀L:((A → real) → real). ∀h:(A → real).",
		Hypotheses: []string{
			"h ∈ V",
			"∀f g:(A → real). ∀a:real. " +
				"    f ∈ V ∧ g ∈ V ⇒ " +
				"    (λx:A. a * f(x) + g(x)) ∈ V ∧ " +
				"    L(λx:A. f(x) + g(x)) ≤ L(f) + L(g) ∧ " +
				"    (&0 ≤ a ⇒ L(λx:A. a * f(x)) = a * L(f))",
		},
		Conclusion: "∃P:((A → real) → real). " +
			"    test_linear(V, P) ∧ " +
			"    P(h) = L(h) ∧ " +
			"    (∀f:(A → real). f ∈ V ⇒ P(f) ≤ L(f)) ∧ " +
			"    ((∀f g:(A → real). f ∈ V ∧ g ∈ V ∧ (∀x:A. f(x) ≤ g(x)) ⇒ L(f) ≤ L(g)) ⇒ " +
			"        ∀f:(A → real). f ∈ V ∧ (∀x:A. &0 ≤ f(x)) ⇒ &0 ≤ P(f))",
	}, func(
		a *Argument,
		V *Expr[Set[Fun[A, Real]]],
		L *Arrow[Fun[A, Real], Real],
		h *Arrow[A, Real],
		hIn, sublinear Fact,
	) {
		P, extension := a.Unpack(GroupPremises(hIn, sublinear, At(DominatedExtension, V, L, h)))
		parts := a.Conjuncts(
			extension,
			"P is linear on V",
			"P(h) = L(h)",
			"P lies below L on V")
		additive := a.Unfolded(parts[0], TestLinearDef)
		a.Take(P)
		positive := a.Have(
			"for monotone L, P is positive",
			"(∀f g:(A → real). f ∈ V ∧ g ∈ V ∧ (∀x:A. f(x) ≤ g(x)) ⇒ L(f) ≤ L(g)) ⇒ "+
				"∀f:(A → real). f ∈ V ∧ (∀x:A. &0 ≤ f(x)) ⇒ &0 ≤ P(f)",
			Derive(func(b *Argument) {
				monotone := b.Assume()
				f := b.Fix()
				fParts := b.Conjuncts(
					b.Assume(),
					"f lies in V",
					"f is nonnegative")
				negated := b.Term("λx:A. -&2 * f(x) + f(x)")
				nought := b.Term("λx:A. -&1 * f(x) + f(x)")
				below := b.Have(
					"−f ≤ 0 at each point",
					"∀x:A. -&2 * f(x) + f(x) ≤ -&1 * f(x) + f(x)",
					Derive(func(d *Argument) {
						x := d.Fix()
						d.Show(
							"f(x) ≥ 0",
							ByArith(fParts[1].At(x)))
					}))
				vanish := b.Have(
					"0 = −f + f is 0·f",
					"(λx:A. -&1 * f(x) + f(x)) = (λx:A. &0 * f(x))",
					ByArith())
				members := b.Have(
					"−f and 0 lie in V",
					"(λx:A. -&2 * f(x) + f(x)) ∈ V ∧ (λx:A. -&1 * f(x) + f(x)) ∈ V",
					By(sublinear.At(f, f, b.Term("-&2")), sublinear.At(f, f, b.Term("-&1")), fParts[0]))
				lowered := b.Have(
					"L(−f) ≤ L(0), L being monotone",
					"L(λx:A. -&2 * f(x) + f(x)) ≤ L(λx:A. -&1 * f(x) + f(x))",
					By(monotone.At(negated, nought), members, below))
				b.Show(
					"−P(f) = P(−f) ≤ L(−f) ≤ L(0) = 0",
					ByArith(
						additive.At(f, f, b.Term("-&2")),
						parts[2].At(negated),
						sublinear.At(f, f, b.Term("&0")),
						lowered,
						vanish,
						members,
						fParts[0]))
			}))
		a.Show(
			"the four properties",
			By(parts[0], parts[1], parts[2], positive))
	}),
})}
