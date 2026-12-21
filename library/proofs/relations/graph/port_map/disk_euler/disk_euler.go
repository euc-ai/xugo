package disk_euler

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// DiskEuler — a patch is a disk exactly when its runs and its vertices
// together number its inner pairs and its terminals plus one, and each
// rotated terminal runs into the next terminal: a flow x has a primitive in
// its local prefix sums, and the defect of that primitive against a cyclic
// primitive of x along the terminals pairs with any flow y to the total area
// of x and y less their boundary area. On a disk that pairing vanishes, so the
// defect comes from a vertex potential (FlowAnnihilator), and subtracting it
// leaves a primitive constant on runs: every flow is a corner gradient whose
// potential steps from each rotated terminal to the next. Conversely, when
// every flow is a corner gradient with that order, the defect cancels and the
// patch is a disk; and every flow is a corner gradient exactly when the two
// families have equally many free coordinates (PortFreedomNested), which by
// CornerGradientFreedom and PortFlowFreedom is the Euler count.
var DiskEuler = diskEulerThm{family.Add(registry.ProofEntry{
	Name: "DiskEuler",
	Key:  "prop_a6ca573fc516bee7",
	Reading: "A connected patch with b > 0 distinct ordered terminals " +
		"is a disk exactly when runs plus vertices equal inner pairs plus " +
		"b + 1 and successive boundary marks follow the prescribed order.",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
		},
		Conclusion: "port_disk(V, σ, n, b) ⇔ " +
			"2 * (card(port_runs(V, σ, n, b)) + card(V)) = " +
			"card(port_darts(V) ∖ port_open(V, σ)) + 2 * (n + 1) ∧ " +
			"(∀i:num. i < n ⇒ port_run(σ, port_boundary(n, b), port_rot(b(i)), b(rem(i + 1, n))))",
		Abbrev: Abbrev{
			{Name: "inner darts", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))). " +
				"    port_darts(V) ∖ port_open(V, σ)"},
			{Name: "dart primitive", Text: "λ(V:set(num)) (x:(prod(num, num) → real)) (f:(prod(num, num) → real)). " +
				"∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ⇒ f(port_rot(d)) - f(d) = x(d)"},
			{Name: "local prefix", Text: "λ(x:(prod(num, num) → real)) (d:prod(num, num)). " +
				"    Σ_{i<snd(d)} x((fst(d), i))"},
			{Name: "area weight", Text: "λ(f:(prod(num, num) → real)) (x:(prod(num, num) → real)) (y:(prod(num, num) → real)) (d:prod(num, num)). " +
				"    (&2 * f(d) + x(d)) * y(d)"},
			{Name: "area defect", Text: "λ(C:set(prod(num, num))) (x:(prod(num, num) → real)) (f:(prod(num, num) → real)) (q:(prod(num, num) → real)) (d:prod(num, num)). " +
				"    COND(d ∈ C, &2 * (f(d) - q(d)), &2 * f(d) + x(d))"},
			{Name: "prefix area defect", Text: "λ(C:set(prod(num, num))) (x:(prod(num, num) → real)) (q:(prod(num, num) → real)). " +
				"    «area defect»(C, x, λd:prod(num, num). «local prefix»(x, d), q)"},
			{Name: "corrected potential", Text: "λ(x:(prod(num, num) → real)) (c:(num → real)) (d:prod(num, num)). " +
				"    «local prefix»(x, d) - c(fst(d)) / &2"},
			{Name: "run-constant potential", Text: "λ(V:set(num)) (σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))) (f:(prod(num, num) → real)). " +
				"∀d e:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ e ∈ port_darts(V) ∧ port_run(σ, C, d, e) ⇒ f(d) = f(e)"},
			{Name: "run edge relation", Text: "λ(σ:(prod(num, num) → prod(num, num))) (C:set(prod(num, num))) (d:prod(num, num)) (e:prod(num, num)). " +
				"    snd(d) < 4 ∧ d ∉ C ∧ port_rot(σ(d)) = e ∨ snd(e) < 4 ∧ e ∉ C ∧ port_rot(σ(e)) = d"},
			{Name: "zero padding", Text: "λ(S:set(A)) (f:(A → real)) (d:A). COND(d ∈ S, f(d), &0)"},
			{Name: "ordered successor values", Text: "λ(n:num) (b:(num → prod(num, num))) (f:(prod(num, num) → real)). " +
				"∀i:num. " +
				"    i < n ⇒ f(port_rot(b(i))) = f(b(rem(i + 1, n)))"},
			{Name: "boundary run order", Text: "λ(σ:(prod(num, num) → prod(num, num))) (n:num) (b:(num → prod(num, num))). " +
				"∀i:num. " +
				"    i < n ⇒ port_run(σ, port_boundary(n, b), port_rot(b(i)), b(rem(i + 1, n)))"},
		},
	}, diskEulerSections),
})}

func diskEulerSections(ctx *Script, headline string) *GoalStackNode {
	cyclicPrefix := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀x:(num → real). ∀i:num.",
		Hypotheses: []string{
			"Σ_{j<n} x(j) = &0",
			"i < n",
		},
		Conclusion: "Σ_{j<rem(i + 1, n)} x(j) - Σ_{j<i} x(j) = x(i)",
	}, func(a *Argument, n *Expr[Nat], x *Arrow[Nat, Real], balanced Fact, i *Expr[Nat], index Fact) {
		step := a.Have(
			"the prefix sum after i adds x(i)",
			"Σ_{j<suc(i)} x(j) = Σ_{j<i} x(j) + x(i)",
			By(real_sum.BelowClauses.At(x)))
		next := a.Have(
			"the successor of i is i + 1",
			"suc(i) = i + 1",
			By(nat_arith.Add1.At(i)))
		a.Cases(a.TermAs[Bool]("i + 1 < n"))
		a.When(
			"before the last index the successor does not wrap",
			func(b *Argument, inside Fact) {
				b.Show(
					"the next prefix sum is the one up to i + 1",
					ByArith(inside, step, next, nat_div_mod.ModLessThan.At(b.TermAs[Nat]("i + 1"), n)))
			})
		a.Otherwise(
			"after the last index the successor wraps to 0",
			func(b *Argument, last Fact) {
				wrap := b.Have(
					"i is the last index",
					"i + 1 = n",
					ByArith(index, last))
				b.Show(
					"the prefix sum up to n is zero, and the one up to 0 is empty",
					ByArith(wrap, balanced, step, next, nat_div_mod.ModRefl.At(n), real_sum.BelowClauses.At(x)))
			})
	})
	localPrimitive := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀x:(prod(num, num) → real). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_flow(V, σ, C, x)",
			"d ∈ port_darts(V)",
		},
		Conclusion: "«local prefix»(x, port_rot(d)) - «local prefix»(x, d) = x(d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		x *Arrow[dart, Real],
		flow Fact,
		d *Expr[dart],
		isDart Fact,
	) {
		vertex := a.TermAs[Nat]("fst(d)")
		next := a.TermAs[Nat]("rem(snd(d) + 1, 4)")
		parts := a.Have(
			"d has its vertex in V and its port below 4",
			"fst(d) ∈ V ∧ snd(d) < 4",
			By(isDart, port_map.PortDartMember.At(V, d)))
		balanced := a.Have(
			"x sums to zero around the vertex of d",
			"Σ_{i<4} x((fst(d), i)) = &0",
			By(parts, flow, port_map.PortFlowDef.At(V, σ, C, x)))
		cyclic := a.Have(
			"so its prefix sums step by x at the port of d",
			"Σ_{i<rem(snd(d) + 1, 4)} x((fst(d), i)) - «local prefix»(x, d) = x((fst(d), snd(d)))",
			By(
				parts,
				balanced,
				At(
					cyclicPrefix,
					a.TermAs[Nat]("4"),
					a.TermAs[Fun[Nat, Real]]("λi:num. x((fst(d), i))"),
					a.TermAs[Nat]("snd(d)"))))
		rotated := a.Have(
			"rotation keeps the vertex and moves to the next port",
			"fst(port_rot(d)) = fst(d) ∧ snd(port_rot(d)) = rem(snd(d) + 1, 4)",
			By(port_map.PortRotDef.At(d), pairs.Fst.At(vertex, next), pairs.Snd.At(vertex, next)))
		a.Show(
			"the local prefix sums step by x along the rotation",
			By(cyclic, rotated, pairs.PairEta))
	})
	totalArea := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀x y f:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_flow(V, σ, C, x)",
			"port_flow(V, σ, C, y)",
			"«dart primitive»(V, x, f)",
		},
		Conclusion: "port_total(V, x, y) = Σ_{d∈port_darts(V)} (&2 * f(d) + x(d)) * y(d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		x, y, f *Arrow[dart, Real],
		mapped, flowX, flowY, primitive Fact,
	) {
		vertexArea := a.Have(
			"around each vertex the area of x and y is the pairing of y with 2f + x",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ V"},
				Conclusion: "port_area(4, λi:num. x((v, i)), λi:num. y((v, i))) = " +
					"Σ_{i<4} (&2 * f((v, i)) + x((v, i))) * y((v, i))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				inV := b.Assume()
				xBalanced := b.Have(
					"x sums to zero around v",
					"Σ_{i<4} x((v, i)) = &0",
					By(flowX, inV, port_map.PortFlowDef.At(V, σ, C, x)))
				yBalanced := b.Have(
					"and so does y",
					"Σ_{i<4} y((v, i)) = &0",
					By(flowY, inV, port_map.PortFlowDef.At(V, σ, C, y)))
				cyclic := b.Have(
					"f steps by x from each port of v to the next",
					"∀i:num. i < 4 ⇒ f((v, rem(i + 1, 4))) - f((v, i)) = x((v, i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						port := c.TermAs[dart]("(v, i)")
						isDart := c.Have(
							"(v, i) is a dart",
							"(v, i) ∈ port_darts(V)",
							By(inV, below, port_map.PortDartAt.At(V, v, i)))
						c.Show(
							"rotation moves (v, i) to the next port of v",
							By(
								Normalized,
								primitive,
								isDart,
								port_map.PortRotDef.At(port),
								pairs.Fst.At(v, i),
								pairs.Snd.At(v, i)))
					}))
				b.Show(
					"read the area through the cyclic primitive f",
					By(
						xBalanced,
						yBalanced,
						cyclic,
						port_map.PortAreaPrimitive.At(
							b.TermAs[Nat]("4"),
							b.TermAs[Fun[Nat, Real]]("λi:num. x((v, i))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. y((v, i))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. f((v, i))"))))
			}))
		finite := a.Have(
			"a port map has finitely many vertices",
			"finite(V)",
			By(mapped, port_map.PortMapOnDef.At(V, σ)))
		summed := a.Have(
			"so the total area is the sum over the vertices of the pairings at each",
			"Σ_{v∈V} port_area(4, λi:num. x((v, i)), λi:num. y((v, i))) = "+
				"Σ_{v∈V} Σ_{i<4} (&2 * f((v, i)) + x((v, i))) * y((v, i))",
			By(
				vertexArea,
				real_sum.Congruence.At(
					V,
					a.TermAs[Fun[Nat, Real]]("λv:num. port_area(4, λi:num. x((v, i)), λi:num. y((v, i)))"),
					a.TermAs[Fun[Nat, Real]]("λv:num. Σ_{i<4} (&2 * f((v, i)) + x((v, i))) * y((v, i))"))))
		a.Show(
			"which is the pairing over all darts",
			By(
				finite,
				summed,
				port_map.PortDartSum.At(
					V, a.TermAs[Fun[dart, Real]]("λd:prod(num, num). «area weight»(f, x, y, d)")),
				port_map.PortTotalDef.At(V, x, y)))
	})
	splitDefect := ctx.Lemma(Statement{
		Binders: "∀W C:set(prod(num, num)). ∀x y f q:(prod(num, num) → real).",
		Hypotheses: []string{
			"finite(W)",
			"C ⊆ W",
		},
		Conclusion: "Σ_{d∈W} «area defect»(C, x, f, q, d) * y(d) = " +
			"Σ_{d∈W} (&2 * f(d) + x(d)) * y(d) - Σ_{d∈C} (&2 * q(d) + x(d)) * y(d)",
	}, func(a *Argument, W, C *Expr[Set[dart]], x, y, f, q *Arrow[dart, Real], finite, inside Fact) {
		pointwise := a.Have(
			"the defect at a dart is its weight under f less, on C, its weight under q",
			"∀d:prod(num, num). "+
				"    «area defect»(C, x, f, q, d) * y(d) = "+
				"    «area weight»(f, x, y, d) - COND(d ∈ C, «area weight»(q, x, y, d), &0)",
			ByArith())
		summed := a.Have(
			"summed over W",
			"Σ_{d∈W} «area defect»(C, x, f, q, d) * y(d) = "+
				"Σ_{d∈W} («area weight»(f, x, y, d) - COND(d ∈ C, «area weight»(q, x, y, d), &0))",
			By(
				pointwise,
				real_sum.CongruenceEverywhere.At(
					W,
					a.TermAs[Fun[dart, Real]]("λd:prod(num, num). «area defect»(C, x, f, q, d) * y(d)"),
					a.TermAs[Fun[dart, Real]](
						"λd:prod(num, num). «area weight»(f, x, y, d) - COND(d ∈ C, «area weight»(q, x, y, d), &0)"))))
		split := a.Have(
			"the finite sum splits over the difference",
			"Σ_{d∈W} («area weight»(f, x, y, d) - COND(d ∈ C, «area weight»(q, x, y, d), &0)) = "+
				"Σ_{d∈W} «area weight»(f, x, y, d) - Σ_{d∈W} COND(d ∈ C, «area weight»(q, x, y, d), &0)",
			By(
				finite,
				real_sum.Sub.At(
					W,
					a.TermAs[Fun[dart, Real]]("λd:prod(num, num). «area weight»(f, x, y, d)"),
					a.TermAs[Fun[dart, Real]]("λd:prod(num, num). COND(d ∈ C, «area weight»(q, x, y, d), &0)"))))
		within := a.Have(
			"the darts of W in C are those of C",
			"{d:prod(num, num) | d ∈ W ∧ d ∈ C} = C",
			BySets(inside))
		restricted := a.Have(
			"so the weights under q, kept on C, sum over C",
			"Σ_{d∈W} COND(d ∈ C, «area weight»(q, x, y, d), &0) = Σ_{d∈C} «area weight»(q, x, y, d)",
			By(
				within,
				real_sum.Restrict.At(
					W,
					a.TermAs[Set[dart]]("λd:prod(num, num). d ∈ C"),
					a.TermAs[Fun[dart, Real]]("λd:prod(num, num). «area weight»(q, x, y, d)"))))
		a.Show(
			"the defect pairing is the difference of the two pairings",
			ByArith(summed, split, restricted))
	})
	areaDefect := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀x y f q:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			"port_flow(V, σ, port_boundary(n, b), x)",
			"port_flow(V, σ, port_boundary(n, b), y)",
			"«dart primitive»(V, x, f)",
			"∀i:num. i < n ⇒ q(b(rem(i + 1, n))) - q(b(i)) = x(b(i))",
		},
		Conclusion: "port_total(V, x, y) - port_area(n, λi:num. x(b(i)), λi:num. y(b(i))) = " +
			"Σ_{d∈port_darts(V)} «area defect»(port_boundary(n, b), x, f, q, d) * y(d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		x, y, f, q *Arrow[dart, Real],
		mapped, injective, opens, flowX, flowY, primitive, cyclic Fact,
	) {
		boundary := a.TermAs[Set[dart]]("port_boundary(n, b)")
		finite := a.Have(
			"a port map has finitely many darts",
			"finite(port_darts(V))",
			By(mapped, port_map.PortMapOnDef.At(V, σ), port_map.PortDartsFinite.At(V)))
		inside := a.Have(
			"the terminals are darts",
			"port_boundary(n, b) ⊆ port_darts(V)",
			BySets(opens, port_map.PortOpenDef.At(V, σ)))
		total := a.Have(
			"the total area is the pairing of y with 2f + x over the darts",
			"port_total(V, x, y) = Σ_{d∈port_darts(V)} (&2 * f(d) + x(d)) * y(d)",
			By(mapped, flowX, flowY, primitive, At(totalArea, V, σ, boundary, x, y, f)))
		balanced := a.Have(
			"x and y sum to zero along the terminals",
			"Σ_{i<n} x(b(i)) = &0 ∧ Σ_{i<n} y(b(i)) = &0",
			By(
				mapped,
				injective,
				opens,
				flowX,
				flowY,
				port_map.PortFlowTerminalSum.At(V, σ, n, b, x),
				port_map.PortFlowTerminalSum.At(V, σ, n, b, y)))
		boundaryArea := a.Have(
			"so the boundary area is the pairing of y with 2q + x along the terminals",
			"port_area(n, λi:num. x(b(i)), λi:num. y(b(i))) = Σ_{i<n} (&2 * q(b(i)) + x(b(i))) * y(b(i))",
			By(
				balanced,
				cyclic,
				port_map.PortAreaPrimitive.At(
					n,
					a.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"),
					a.TermAs[Fun[Nat, Real]]("λi:num. q(b(i))"))))
		listed := a.Have(
			"which is that pairing over the terminals, listed by b without repetition",
			"Σ_{d∈port_boundary(n, b)} (&2 * q(d) + x(d)) * y(d) = Σ_{i<n} (&2 * q(b(i)) + x(b(i))) * y(b(i))",
			By(
				injective,
				port_map.PortBoundaryDef.At(n, b),
				real_sum.Image.At(
					a.TermAs[Set[Nat]]("{i:num | i < n}"),
					b,
					a.TermAs[Fun[dart, Real]]("λd:prod(num, num). «area weight»(q, x, y, d)")),
				functions.ComposeApply))
		split := a.Have(
			"the defect pairing is the difference of the pairing over the darts and that over the terminals",
			"Σ_{d∈port_darts(V)} «area defect»(port_boundary(n, b), x, f, q, d) * y(d) = "+
				"Σ_{d∈port_darts(V)} (&2 * f(d) + x(d)) * y(d) - "+
				"Σ_{d∈port_boundary(n, b)} (&2 * q(d) + x(d)) * y(d)",
			By(finite, inside, At(splitDefect, a.TermAs[Set[dart]]("port_darts(V)"), boundary, x, y, f, q)))
		a.Show(
			"so it measures the total area less the boundary area",
			ByArith(split, listed, boundaryArea, total))
	})
	terminal := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀i:num.",
		Hypotheses: []string{
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			"i < n",
		},
		Conclusion: "b(i) ∈ port_boundary(n, b) ∧ b(i) ∈ port_darts(V)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		opens Fact,
		i *Expr[Nat],
		index Fact,
	) {
		listed := a.Have(
			"b(i) is one of the terminals",
			"b(i) ∈ port_boundary(n, b)",
			BySets(index, port_map.PortBoundaryDef.At(n, b)))
		a.Show(
			"and the terminals are open darts",
			BySets(listed, opens, port_map.PortOpenDef.At(V, σ)))
	})
	paddedStep := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀f:(prod(num, num) → real). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀d:prod(num, num). d ∈ port_darts(V) ∖ C ⇒ f(d) = f(port_rot(σ(d)))",
			"snd(d) < 4",
			"d ∉ C",
		},
		Conclusion: "«zero padding»(port_darts(V), f, d) = " +
			"«zero padding»(port_darts(V), f, port_rot(σ(d)))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		f *Arrow[dart, Real],
		mapped, steps Fact,
		d *Expr[dart],
		port, offC Fact,
	) {
		mate := a.TermAs[dart]("σ(d)")
		a.Cases(a.TermAs[Bool]("d ∈ port_darts(V)"))
		a.When(
			"at a dart, f takes one value at d and at the next port after its mate",
			func(b *Argument, isDart Fact) {
				mateDart := b.Have(
					"the mate of d is a dart",
					"σ(d) ∈ port_darts(V)",
					By(mapped, isDart, port_map.PortMapOnDef.At(V, σ)))
				rotated := b.Have(
					"and so is the next port after it",
					"port_rot(σ(d)) ∈ port_darts(V)",
					By(mateDart, port_map.PortRotDart.At(V, mate)))
				same := b.Have(
					"f is invariant under the step at d",
					"f(d) = f(port_rot(σ(d)))",
					BySets(steps, isDart, offC))
				b.Show(
					"so the padded values agree",
					By(isDart, rotated, same))
			})
		a.Otherwise(
			"off the darts both padded values vanish",
			func(b *Argument, off Fact) {
				outsideV := b.Have(
					"d, with its port below 4, has its vertex outside V",
					"fst(d) ∉ V",
					By(off, port, port_map.PortDartMember.At(V, d)))
				fixed := b.Have(
					"σ fixes a point that is not a dart",
					"σ(d) = d",
					By(off, mapped, port_map.PortMapOnDef.At(V, σ)))
				rotatedOff := b.Have(
					"so the next port after it is no dart either",
					"port_rot(σ(d)) ∉ port_darts(V)",
					By(
						Normalized,
						outsideV,
						fixed,
						port_map.PortDartMember.At(V, b.TermAs[dart]("port_rot(σ(d))")),
						port_map.PortRotVertex.At(d)))
				b.Show(
					"both padded values are zero",
					By(off, rotatedOff))
			})
	})
	runConstant := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀d:prod(num, num). d ∈ port_darts(V) ∖ C ⇒ f(d) = f(port_rot(σ(d)))",
		},
		Conclusion: "«run-constant potential»(V, σ, C, f)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		f *Arrow[dart, Real],
		mapped, steps Fact,
		d, e *Expr[dart],
		ends Fact,
	) {
		edges := a.TermAs[Fun2[dart, dart, Bool]](
			"λd:prod(num, num). λe:prod(num, num). «run edge relation»(σ, C, d, e)")
		padded := a.TermAs[Fun2[dart, dart, Bool]](
			"λd:prod(num, num). λe:prod(num, num). " +
				"    «zero padding»(port_darts(V), f, d) = «zero padding»(port_darts(V), f, e)")
		alongEdges := a.Have(
			"the padded potential agrees across each step of a run, either way",
			Statement{
				Binders:    "∀u v:prod(num, num).",
				Hypotheses: []string{"«run edge relation»(σ, C, u, v)"},
				Conclusion: "«zero padding»(port_darts(V), f, u) = «zero padding»(port_darts(V), f, v)",
			},
			By(mapped, steps, At(paddedStep, V, σ, C, f)))
		transitive := a.Have(
			"agreement is transitive",
			Statement{
				Binders: "∀u v z:prod(num, num).",
				Hypotheses: []string{
					"«zero padding»(port_darts(V), f, u) = «zero padding»(port_darts(V), f, v)",
					"«zero padding»(port_darts(V), f, v) = «zero padding»(port_darts(V), f, z)",
				},
				Conclusion: "«zero padding»(port_darts(V), f, u) = «zero padding»(port_darts(V), f, z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[dart]("u")
				b.FixAs[dart]("v")
				b.FixAs[dart]("z")
				chain := b.Assume()
				b.Show(
					"chain the two equations",
					By(chain))
			}))
		run := a.Unfolded(ends, port_map.PortRunDef)
		alongRun := a.Have(
			"so it agrees at the two ends of a run",
			"«zero padding»(port_darts(V), f, d) = «zero padding»(port_darts(V), f, e)",
			By(
				run,
				alongEdges,
				transitive,
				closure.ReflexiveTransitiveClosureDef.At(edges, d, e),
				closure.TransitiveClosureInduct.At(edges, padded, d, e)))
		a.Show(
			"the ends are darts, where the padding is f itself",
			By(alongRun, ends))
	})
	boundaryPrimitive := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀b:(num → prod(num, num)). ∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"0 < n",
			"injective_on({i:num | i < n}, b)",
			"Σ_{i<n} x(b(i)) = &0",
		},
		Conclusion: "∃q:(prod(num, num) → real). ∀i:num. i < n ⇒ q(b(rem(i + 1, n))) - q(b(i)) = x(b(i))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		x *Arrow[dart, Real],
		positive, injective, balanced Fact,
	) {
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		distinct := a.Have(
			"b lists the terminals without repetition",
			"∀i j:num. i < n ∧ j < n ∧ b(i) = b(j) ⇒ i = j",
			BySets(injective, functions.InjectiveOnDef.At(indices, b)))
		q, prefix := a.ObtainAs[Fun[dart, Real]](
			"so the prefix sums of x along the terminals are a function q of the terminal",
			"∃q:(prod(num, num) → real). ∀i:num. i < n ⇒ q(b(i)) = Σ_{j<i} x(b(j))",
			By(
				distinct,
				functions.FactorsLeftGen.At(
					a.TermAs[Set[Nat]]("λi:num. i < n"),
					a.TermAs[Fun[Nat, Real]]("λi:num. Σ_{j<i} x(b(j))"),
					b)))
		a.Take(q)
		a.Show(
			"x is balanced along the terminals, so its prefix sums are a cyclic primitive",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				index := c.Assume()
				next := c.Have(
					"the cyclic successor of i is again an index",
					"rem(i + 1, n) < n",
					ByArith(positive, nat_div_mod.Division.At(c.TermAs[Nat]("i + 1"), n)))
				c.Show(
					"q is the prefix sum at i and at its cyclic successor",
					By(
						index,
						next,
						balanced,
						prefix,
						At(cyclicPrefix, n, c.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"), i)))
			}))
	})
	integrate := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < n",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			"port_disk(V, σ, n, b)",
			"port_flow(V, σ, port_boundary(n, b), x)",
		},
		Conclusion: "∃f:(prod(num, num) → real). " +
			"    «run-constant potential»(V, σ, port_boundary(n, b), f) ∧ " +
			"    «dart primitive»(V, x, f) ∧ " +
			"    «ordered successor values»(n, b, f)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		x *Arrow[dart, Real],
		mapped, positive, injective, opens, disk, flow Fact,
	) {
		boundary := a.TermAs[Set[dart]]("port_boundary(n, b)")
		local := a.Have(
			"the local prefix sums are a primitive of x",
			"«dart primitive»(V, x, λd:prod(num, num). «local prefix»(x, d))",
			By(flow, At(localPrimitive, V, σ, boundary, x)))
		q, cyclic := a.ObtainAs[Fun[dart, Real]](
			"x is balanced along the terminals, so it has a cyclic primitive q there",
			"∃q:(prod(num, num) → real). ∀i:num. i < n ⇒ q(b(rem(i + 1, n))) - q(b(i)) = x(b(i))",
			By(
				mapped,
				positive,
				injective,
				opens,
				flow,
				port_map.PortFlowTerminalSum.At(V, σ, n, b, x),
				At(boundaryPrimitive, n, b, x)))
		defect := a.TermAs[Fun[dart, Real]]("«prefix area defect»(port_boundary(n, b), x, q)")
		orthogonal := a.Have(
			"on a disk the defect of the two primitives pairs to zero with every flow",
			Statement{
				Binders:    "∀y:(prod(num, num) → real).",
				Hypotheses: []string{"port_flow(V, σ, port_boundary(n, b), y)"},
				Conclusion: "Σ_{d∈port_darts(V)} «prefix area defect»(port_boundary(n, b), x, q, d) * y(d) = &0",
			},
			Derive(func(e *Argument) {
				y := e.FixAs[Fun[dart, Real]]("y")
				flowY := e.Assume()
				areas := e.Have(
					"the total and the boundary area of x and y agree",
					"port_total(V, x, y) = port_area(n, λi:num. x(b(i)), λi:num. y(b(i)))",
					By(disk, flow, flowY, port_map.PortDiskDef.At(V, σ, n, b)))
				pairing := e.Have(
					"and the defect pairing is their difference",
					"port_total(V, x, y) - port_area(n, λi:num. x(b(i)), λi:num. y(b(i))) = "+
						"Σ_{d∈port_darts(V)} «prefix area defect»(port_boundary(n, b), x, q, d) * y(d)",
					By(
						mapped,
						injective,
						opens,
						flow,
						flowY,
						local,
						cyclic,
						At(
							areaDefect,
							V,
							σ,
							n,
							b,
							x,
							y,
							e.TermAs[Fun[dart, Real]]("λd:prod(num, num). «local prefix»(x, d)"),
							q)))
				e.Show(
					"so it vanishes",
					ByArith(areas, pairing))
			}))
		_, potential := a.ObtainAs[Fun[Nat, Real]](
			"so the defect comes from a vertex potential c",
			"∃c:(num → real). "+
				"    (∀d:prod(num, num). "+
				"        d ∈ port_boundary(n, b) ⇒ "+
				"        «prefix area defect»(port_boundary(n, b), x, q, d) = c(fst(d))) ∧ "+
				"    (∀d:prod(num, num). "+
				"        d ∈ port_darts(V) ∖ port_boundary(n, b) ⇒ "+
				"        «prefix area defect»(port_boundary(n, b), x, q, d) - "+
				"        «prefix area defect»(port_boundary(n, b), x, q, σ(d)) = "+
				"        c(fst(d)) - c(fst(σ(d))))",
			By(mapped, opens, orthogonal, FlowAnnihilator.At(V, σ, boundary, defect)))
		coefficients := a.Conjuncts(
			potential,
			"at the terminals the defect is c at the vertex",
			"across the pairs its difference is that of c")
		corrected := a.TermAs[Fun[dart, Real]]("«corrected potential»(x, c)")
		primitive := a.Have(
			"subtracting half of c at the vertex keeps a primitive of x",
			"«dart primitive»(V, x, «corrected potential»(x, c))",
			Derive(func(e *Argument) {
				d := e.FixAs[dart]("d")
				isDart := e.Assume()
				e.Show(
					"rotation keeps the vertex, so c cancels",
					ByArith(port_map.PortRotVertex.At(d), isDart, local.At(d)))
			}))
		invariant := a.Have(
			"and makes the potential invariant under each step of a run",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V) ∖ port_boundary(n, b)"},
				Conclusion: "«corrected potential»(x, c, d) = «corrected potential»(x, c, port_rot(σ(d)))",
			},
			Derive(func(e *Argument) {
				d := e.FixAs[dart]("d")
				outside := e.Assume()
				mate := e.TermAs[dart]("σ(d)")
				pair := e.Have(
					"d and its mate are darts off the terminals",
					"d ∉ port_boundary(n, b) ∧ σ(d) ∈ port_darts(V) ∧ σ(d) ∉ port_boundary(n, b)",
					BySets(mapped, opens, outside, port_map.PortMateOffOpenings.At(V, σ, boundary, d)))
				opposite := e.Have(
					"x is opposite on the pair",
					"x(d) = -x(σ(d))",
					BySets(flow, outside, port_map.PortFlowDef.At(V, σ, boundary, x)))
				mateStep := e.Have(
					"the local prefix steps by x at the mate",
					"«local prefix»(x, port_rot(σ(d))) - «local prefix»(x, σ(d)) = x(σ(d))",
					By(local, pair))
				sameVertex := e.Have(
					"rotation keeps the vertex of the mate",
					"fst(port_rot(σ(d))) = fst(σ(d))",
					By(port_map.PortRotVertex.At(mate)))
				difference := e.Have(
					"the defect across the pair is the difference of c",
					"«prefix area defect»(port_boundary(n, b), x, q, d) - "+
						"«prefix area defect»(port_boundary(n, b), x, q, σ(d)) = "+
						"c(fst(d)) - c(fst(σ(d)))",
					By(outside, coefficients[1]))
				e.Show(
					"so the corrected values agree",
					ByArith(sameVertex, opposite, mateStep, difference, pair))
			}))
		onTerminals := a.Have(
			"at the terminals the corrected potential is q",
			"∀i:num. i < n ⇒ «corrected potential»(x, c, b(i)) = q(b(i))",
			Derive(func(e *Argument) {
				i := e.FixAs[Nat]("i")
				index := e.Assume()
				listed := e.Have(
					"b(i) is a terminal",
					"b(i) ∈ port_boundary(n, b)",
					By(opens, index, At(terminal, V, σ, n, b, i)))
				value := e.Have(
					"where the defect is c at its vertex",
					"«prefix area defect»(port_boundary(n, b), x, q, b(i)) = c(fst(b(i)))",
					By(listed, coefficients[0]))
				e.Show(
					"which the correction cancels",
					ByArith(listed, value))
			}))
		a.Take(corrected)
		runs := a.Have(
			"so it is constant on runs",
			"«run-constant potential»(V, σ, port_boundary(n, b), «corrected potential»(x, c))",
			By(mapped, invariant, At(runConstant, V, σ, boundary, corrected)))
		successors := a.Have(
			"and steps from each rotated terminal to the next terminal as q does",
			"«ordered successor values»(n, b, «corrected potential»(x, c))",
			Derive(func(e *Argument) {
				i := e.FixAs[Nat]("i")
				index := e.Assume()
				next := e.TermAs[Nat]("rem(i + 1, n)")
				isDart := e.Have(
					"b(i) is a dart",
					"b(i) ∈ port_darts(V)",
					By(opens, index, At(terminal, V, σ, n, b, i)))
				nextIndex := e.Have(
					"the cyclic successor of i is again an index",
					"rem(i + 1, n) < n",
					ByArith(positive, nat_div_mod.Division.At(e.TermAs[Nat]("i + 1"), n)))
				step := e.Have(
					"the corrected potential steps by x(b(i)) to the rotated terminal",
					"«corrected potential»(x, c, port_rot(b(i))) - «corrected potential»(x, c, b(i)) = x(b(i))",
					By(isDart, primitive))
				qStep := e.Have(
					"as q does to the next terminal",
					"q(b(rem(i + 1, n))) - q(b(i)) = x(b(i))",
					By(index, cyclic))
				agree := e.Have(
					"and the two agree at both terminals",
					"«corrected potential»(x, c, b(i)) = q(b(i)) ∧ "+
						"«corrected potential»(x, c, b(rem(i + 1, n))) = q(b(rem(i + 1, n)))",
					By(index, nextIndex, onTerminals.At(i), onTerminals.At(next)))
				e.Show(
					"so the rotated terminal and the next terminal have one value",
					ByArith(qStep, step, agree))
			}))
		a.Show(
			"the corrected potential is the potential sought",
			By(runs, primitive, successors))
	})
	defectVanishes := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀w y:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"port_flow(V, σ, C, y)",
			"∀d:prod(num, num). d ∈ C ⇒ w(d) = &0",
			"∀d:prod(num, num). d ∈ port_darts(V) ∖ C ⇒ w(d) = w(σ(d))",
		},
		Conclusion: "Σ_{d∈port_darts(V)} w(d) * y(d) = &0",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		w, y *Arrow[dart, Real],
		mapped, openings, flow, zeroOnC, symmetric Fact,
	) {
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		rest := a.TermAs[Set[dart]]("port_darts(V) ∖ C")
		summand := a.TermAs[Fun[dart, Real]]("λd:prod(num, num). w(d) * y(d)")
		finite := a.Have(
			"the darts are finite, and C lies among them",
			"finite(port_darts(V)) ∧ C ⊆ port_darts(V)",
			BySets(
				mapped,
				openings,
				port_map.PortMapOnDef.At(V, σ),
				port_map.PortDartsFinite.At(V),
				port_map.PortOpenDef.At(V, σ)))
		partition := a.Have(
			"so they split into C and the darts off C",
			"finite(port_darts(V) ∖ C) ∧ "+
				"finite(C) ∧ "+
				"disjoint(C, port_darts(V) ∖ C) ∧ "+
				"port_darts(V) = C ∪ (port_darts(V) ∖ C)",
			BySets(finite, finite_set.FiniteDiff.At(darts, C), finite_set.FiniteSubset.At(C, darts)))
		split := a.Have(
			"and the pairing splits accordingly",
			"Σ_{d∈port_darts(V)} w(d) * y(d) = Σ_{d∈C} w(d) * y(d) + Σ_{d∈port_darts(V) ∖ C} w(d) * y(d)",
			By(partition, real_sum.Union.At(C, rest, summand)))
		pointwise := a.Have(
			"w vanishes on C",
			"∀d:prod(num, num). d ∈ C ⇒ w(d) * y(d) = &0",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				inC := b.Assume()
				b.Show(
					"a zero weight cancels the summand",
					ByArith(inC, zeroOnC.At(d)))
			}))
		onC := a.Have(
			"so the part over C is zero",
			"Σ_{d∈C} w(d) * y(d) = &0",
			By(pointwise, real_sum.EqZero.At(C, summand)))
		mates := a.Have(
			"off C, σ pairs the darts, reversing the sign of y and keeping w",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V) ∖ C"},
				Conclusion: "σ(d) ∈ port_darts(V) ∖ C ∧ σ(σ(d)) = d ∧ -(w(σ(d)) * y(σ(d))) = w(d) * y(d)",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				outside := b.Assume()
				mate := b.Have(
					"the mate of d is a dart off C, whose mate is d",
					"σ(d) ∈ port_darts(V) ∖ C ∧ σ(σ(d)) = d",
					By(mapped, openings, outside, port_map.PortMateOffOpenings.At(V, σ, C, d)))
				opposite := b.Have(
					"y is opposite on the pair",
					"y(d) = -y(σ(d))",
					BySets(flow, outside, port_map.PortFlowDef.At(V, σ, C, y)))
				same := b.Have(
					"w is equal on it",
					"w(d) = w(σ(d))",
					By(outside, symmetric))
				b.Show(
					"so the two summands are opposite",
					ByArith(mate, same, Scaled(b.TermAs[Real]("w(d)"), opposite)))
			}))
		reindexed := a.Have(
			"reindexing by σ, the part off C is the sum of the negated summands",
			"Σ_{d∈port_darts(V) ∖ C} w(d) * y(d) = Σ_{d∈port_darts(V) ∖ C} -(w(d) * y(d))",
			Simp(Fwd(real_sum.RealSumDef)),
			By(
				mates,
				At(
					monoidal.Reindex.Read(real_ring.MonoidalAdd),
					rest,
					rest,
					summand,
					a.TermAs[Fun[dart, Real]]("λd:prod(num, num). -(w(d) * y(d))"),
					σ,
					σ)))
		offC := a.Have(
			"so it is its own negative, and zero",
			"Σ_{d∈port_darts(V) ∖ C} w(d) * y(d) = &0",
			ByArith(reindexed, real_sum.Neg.At(summand, rest)))
		a.Show(
			"both parts vanish",
			ByArith(onC, split, offC))
	})
	diskFromGradients := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < n",
			"injective_on({i:num | i < n}, b)",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
			"«boundary run order»(σ, n, b)",
			"∀x:(prod(num, num) → real). " +
				"    port_flow(V, σ, port_boundary(n, b), x) ⇒ corner_gradient(V, σ, n, b, x)",
		},
		Conclusion: "port_disk(V, σ, n, b)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		mapped, positive, injective, opens, order, gradients Fact,
	) {
		boundary := a.TermAs[Set[dart]]("port_boundary(n, b)")
		a.Do(Unfold(port_map.PortDiskDef))
		x := a.FixAs[Fun[dart, Real]]("x")
		y := a.FixAs[Fun[dart, Real]]("y")
		flows := a.Conjuncts(
			a.Assume(),
			"x is a flow",
			"so is y")
		gradient := a.Have(
			"x is a corner gradient",
			"corner_gradient(V, σ, n, b, x)",
			By(gradients, flows[0]))
		f, potential := a.UnpackAs[Fun[dart, Real]](a.Unfolded(gradient, port_map.CornerGradientDef), "f")
		parts := a.Conjuncts(
			potential,
			"f is constant on runs",
			"and x is its cyclic difference")
		successors := a.Have(
			"f takes one value at each rotated terminal and the next terminal, which share a run",
			"«ordered successor values»(n, b, f)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				index := c.Assume()
				next := c.Have(
					"the cyclic successor of i is again an index",
					"rem(i + 1, n) < n",
					ByArith(positive, nat_div_mod.Division.At(c.TermAs[Nat]("i + 1"), n)))
				ends := c.Have(
					"the terminal and the next are darts",
					"b(i) ∈ port_darts(V) ∧ b(rem(i + 1, n)) ∈ port_darts(V)",
					By(
						opens,
						index,
						next,
						At(terminal, V, σ, n, b, i),
						At(terminal, V, σ, n, b, c.TermAs[Nat]("rem(i + 1, n)"))))
				rotated := c.Have(
					"and so is the rotated terminal",
					"port_rot(b(i)) ∈ port_darts(V)",
					By(ends, port_map.PortRotDart.At(V, c.TermAs[dart]("b(i)"))))
				c.Show(
					"the rotated terminal runs into the next",
					By(order, parts[0], index, ends, rotated))
			}))
		boundaryStep := a.Have(
			"so f steps by x from each terminal to the next",
			"∀i:num. i < n ⇒ f(b(rem(i + 1, n))) - f(b(i)) = x(b(i))",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				index := c.Assume()
				ends := c.Have(
					"the terminal is a dart",
					"b(i) ∈ port_darts(V)",
					By(opens, index, At(terminal, V, σ, n, b, i)))
				c.Show(
					"replace the rotated terminal by the next",
					By(successors, index, ends, parts[1]))
			}))
		atTerminals := a.Have(
			"with f as the boundary primitive the defect vanishes at the terminals",
			"∀d:prod(num, num). d ∈ port_boundary(n, b) ⇒ «area defect»(port_boundary(n, b), x, f, f, d) = &0",
			Derive(func(c *Argument) {
				c.FixAs[dart]("d")
				listed := c.Assume()
				c.Show(
					"the two copies of f cancel",
					ByArith(listed))
			}))
		acrossPairs := a.Have(
			"and is equal across each pair off the terminals",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V) ∖ port_boundary(n, b)"},
				Conclusion: "«area defect»(port_boundary(n, b), x, f, f, d) = " +
					"«area defect»(port_boundary(n, b), x, f, f, σ(d))",
			},
			Derive(func(c *Argument) {
				d := c.FixAs[dart]("d")
				outside := c.Assume()
				mate := c.TermAs[dart]("σ(d)")
				pair := c.Have(
					"d and its mate are darts off the terminals",
					"d ∈ port_darts(V) ∧ d ∉ port_boundary(n, b) ∧ σ(d) ∈ port_darts(V) ∧ σ(d) ∉ port_boundary(n, b)",
					BySets(mapped, opens, outside, port_map.PortMateOffOpenings.At(V, σ, boundary, d)))
				rotatedMate := c.Have(
					"the next port after the mate is a dart",
					"port_rot(σ(d)) ∈ port_darts(V)",
					By(pair, port_map.PortRotDart.At(V, mate)))
				port := c.Have(
					"d has its port below 4",
					"snd(d) < 4",
					By(pair, port_map.PortDartMember.At(V, d)))
				joined := c.Have(
					"so d runs into the next port after its mate",
					"port_run(σ, port_boundary(n, b), d, port_rot(σ(d)))",
					By(port, pair, PortRunStep.At(σ, boundary, d)))
				match := c.Have(
					"where f has the same value",
					"f(d) = f(port_rot(σ(d)))",
					By(parts[0], pair, rotatedMate, joined))
				mateDifference := c.Have(
					"x at the mate is the cyclic difference of f there",
					"x(σ(d)) = f(port_rot(σ(d))) - f(σ(d))",
					By(parts[1], pair))
				opposite := c.Have(
					"and x is opposite on the pair",
					"x(d) = -x(σ(d))",
					By(flows[0], pair, port_map.PortFlowDef.At(V, σ, boundary, x)))
				c.Show(
					"so the two defects agree",
					ByArith(pair, opposite, mateDifference, match))
			}))
		vanishes := a.Have(
			"so the defect pairs to zero with y",
			"Σ_{d∈port_darts(V)} «area defect»(port_boundary(n, b), x, f, f, d) * y(d) = &0",
			By(
				atTerminals,
				acrossPairs,
				mapped,
				opens,
				flows[1],
				At(
					defectVanishes,
					V,
					σ,
					boundary,
					a.TermAs[Fun[dart, Real]]("λd:prod(num, num). «area defect»(port_boundary(n, b), x, f, f, d)"),
					y)))
		measured := a.Have(
			"and the defect pairing measures the total area less the boundary area",
			"port_total(V, x, y) - port_area(n, λi:num. x(b(i)), λi:num. y(b(i))) = "+
				"Σ_{d∈port_darts(V)} «area defect»(port_boundary(n, b), x, f, f, d) * y(d)",
			By(
				mapped,
				injective,
				opens,
				flows[0],
				flows[1],
				parts[1],
				boundaryStep,
				At(areaDefect, V, σ, n, b, x, y, f, f)))
		a.Show(
			"so the total area is the boundary area",
			ByArith(measured, vanishes))
	})
	successorValues := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_disk(V, σ, n, b)",
			"«run-constant potential»(V, σ, port_boundary(n, b), f)",
		},
		Conclusion: "«ordered successor values»(n, b, f)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		f *Arrow[dart, Real],
		patch, disk, runs Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"σ is a port map on V",
			"its simple graph is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		difference := a.TermAs[Fun[dart, Real]]("λd:prod(num, num). f(port_rot(d)) - f(d)")
		gradientFlow := a.Have(
			"the cyclic difference of f is a flow",
			"port_flow(V, σ, port_boundary(n, b), λd:prod(num, num). f(port_rot(d)) - f(d))",
			By(patch, runs, CornerPotential.At(V, σ, n, b, f)))
		_, integrated := a.ObtainAs[Fun[dart, Real]](
			"on a disk it is the cyclic difference of a potential "+
				"g that steps from each rotated terminal to the next",
			"∃g:(prod(num, num) → real). "+
				"    «run-constant potential»(V, σ, port_boundary(n, b), g) ∧ "+
				"    «dart primitive»(V, λd:prod(num, num). f(port_rot(d)) - f(d), g) ∧ "+
				"    «ordered successor values»(n, b, g)",
			By(
				parts[0],
				parts[2],
				parts[3],
				parts[4],
				disk,
				gradientFlow,
				At(integrate, V, σ, n, b, difference)))
		gParts := a.Conjuncts(
			integrated,
			"g is constant on runs",
			"with the cyclic difference of f",
			"and steps from each rotated terminal to the next")
		offset := a.TermAs[Fun[dart, Real]]("λd:prod(num, num). f(d) - g(d)")
		offsetRuns := a.Have(
			"f - g is constant on runs",
			"«run-constant potential»(V, σ, port_boundary(n, b), λd:prod(num, num). f(d) - g(d))",
			Derive(func(c *Argument) {
				d := c.FixAs[dart]("d")
				e := c.FixAs[dart]("e")
				ends := c.Assume()
				c.Show(
					"f and g are both constant on runs",
					ByArith(ends, runs.At(d, e), gParts[0].At(d, e)))
			}))
		offsetFlat := a.Have(
			"and has no cyclic difference",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(port_rot(d)) - g(port_rot(d)) = f(d) - g(d)",
			Derive(func(c *Argument) {
				d := c.FixAs[dart]("d")
				isDart := c.Assume()
				c.Show(
					"g has the cyclic difference of f",
					ByArith(isDart, gParts[1].At(d)))
			}))
		_, constant := a.ObtainAs[Real](
			"so f - g is constant",
			"∃k:real. ∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(d) - g(d) = k",
			By(patch, offsetRuns, offsetFlat, CornerPotential.At(V, σ, n, b, offset)))
		a.Show(
			"and f steps as g does",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				index := c.Assume()
				rotated := c.TermAs[dart]("port_rot(b(i))")
				next := c.TermAs[dart]("b(rem(i + 1, n))")
				nextIndex := c.Have(
					"the cyclic successor of i is again an index",
					"rem(i + 1, n) < n",
					ByArith(parts[2], nat_div_mod.Division.At(c.TermAs[Nat]("i + 1"), n)))
				ends := c.Have(
					"the terminal and the next are darts",
					"b(i) ∈ port_darts(V) ∧ b(rem(i + 1, n)) ∈ port_darts(V)",
					By(
						parts[4],
						index,
						nextIndex,
						At(terminal, V, σ, n, b, i),
						At(terminal, V, σ, n, b, c.TermAs[Nat]("rem(i + 1, n)"))))
				rotatedDart := c.Have(
					"and so is the rotated terminal",
					"port_rot(b(i)) ∈ port_darts(V)",
					By(ends, port_map.PortRotDart.At(V, c.TermAs[dart]("b(i)"))))
				gStep := c.Have(
					"g has one value at the rotated terminal and the next",
					"g(port_rot(b(i))) = g(b(rem(i + 1, n)))",
					By(index, gParts[2]))
				c.Show(
					"f differs from g by one constant at both",
					ByArith(gStep, ends, rotatedDart, constant.At(rotated), constant.At(next)))
			}))
	})
	runOrder := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_disk(V, σ, n, b)",
		},
		Conclusion: "«boundary run order»(σ, n, b)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		patch, disk Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"σ is a port map on V",
			"its simple graph is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		_, representatives := a.ObtainAs[Fun[dart, dart]](
			"each run has a representative r",
			"∃r:(prod(num, num) → prod(num, num)). ∀d e:prod(num, num). "+
				"    d ∈ port_darts(V) ∧ e ∈ port_darts(V) ⇒ "+
				"    (r(d) = r(e) ⇔ port_run(σ, port_boundary(n, b), d, e))",
			By(parts[0], CornerRuns.At(V, σ, n, b)))
		a.Show(
			"the indicator of a run has one value at a rotated "+
				"terminal and the next, which therefore share the run",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				index := c.Assume()
				rotated := c.TermAs[dart]("port_rot(b(i))")
				next := c.TermAs[dart]("b(rem(i + 1, n))")
				indicator := c.TermAs[Fun[dart, Real]](
					"λd:prod(num, num). COND(r(d) = r(port_rot(b(i))), real_of_num(1), real_of_num(0))")
				nextIndex := c.Have(
					"the cyclic successor of i is again an index",
					"rem(i + 1, n) < n",
					ByArith(parts[2], nat_div_mod.Division.At(c.TermAs[Nat]("i + 1"), n)))
				ends := c.Have(
					"the terminal and the next are darts",
					"b(i) ∈ port_darts(V) ∧ b(rem(i + 1, n)) ∈ port_darts(V)",
					By(
						parts[4],
						index,
						nextIndex,
						At(terminal, V, σ, n, b, i),
						At(terminal, V, σ, n, b, c.TermAs[Nat]("rem(i + 1, n)"))))
				rotatedDart := c.Have(
					"and so is the rotated terminal",
					"port_rot(b(i)) ∈ port_darts(V)",
					By(ends, port_map.PortRotDart.At(V, c.TermAs[dart]("b(i)"))))
				constantOnRuns := c.Have(
					"the indicator of the run of the rotated terminal is constant on runs",
					"«run-constant potential»(V, "+
						"    σ, "+
						"    port_boundary(n, b), "+
						"    λd:prod(num, num). COND(r(d) = r(port_rot(b(i))), real_of_num(1), real_of_num(0)))",
					By(representatives))
				values := c.Have(
					"so on a disk it steps from each rotated terminal to the next",
					"«ordered successor values»(n, "+
						"    b, "+
						"    λd:prod(num, num). COND(r(d) = r(port_rot(b(i))), real_of_num(1), real_of_num(0)))",
					By(patch, disk, constantOnRuns, At(successorValues, V, σ, n, b, indicator)))
				same := c.Have(
					"so the rotated terminal and the next have one representative",
					"r(port_rot(b(i))) = r(b(rem(i + 1, n)))",
					Derive(func(e *Argument) {
						different := e.SupposeNot()
						apart := e.Have(
							"otherwise the indicator is 0 at the next terminal",
							"r(b(rem(i + 1, n))) ≠ r(port_rot(b(i)))",
							By(different))
						e.Show(
							"while it is 1 at the rotated terminal",
							ByArith(apart, index, values.At(i)))
					}))
				c.Show(
					"and lie in one run",
					By(representatives.At(rotated, next), same, rotatedDart, ends))
			}))
	})
	gradientsAreFlows := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"corner_gradient(V, σ, n, b, x)",
		},
		Conclusion: "port_flow(V, σ, port_boundary(n, b), x)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		x *Arrow[dart, Real],
		patch, gradient Fact,
	) {
		boundary := a.TermAs[Set[dart]]("port_boundary(n, b)")
		parts := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"σ is a port map on V",
			"its simple graph is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		f, potential := a.UnpackAs[Fun[dart, Real]](a.Unfolded(gradient, port_map.CornerGradientDef), "f")
		fParts := a.Conjuncts(
			potential,
			"f is constant on runs",
			"and x is its cyclic difference")
		difference := a.TermAs[Fun[dart, Real]]("λd:prod(num, num). f(port_rot(d)) - f(d)")
		differenceFlow := a.Have(
			"the cyclic difference of f is a flow",
			"port_flow(V, σ, port_boundary(n, b), λd:prod(num, num). f(port_rot(d)) - f(d))",
			By(patch, fParts[0], CornerPotential.At(V, σ, n, b, f)))
		opposite := a.Have(
			"so x is opposite across each pair off the terminals",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ port_boundary(n, b) ⇒ x(d) = -x(σ(d))",
			Derive(func(c *Argument) {
				d := c.FixAs[dart]("d")
				outside := c.Assume()
				mate := c.Have(
					"the mate of d is a dart off the terminals",
					"σ(d) ∈ port_darts(V) ∧ σ(d) ∉ port_boundary(n, b)",
					BySets(parts[0], parts[4], outside, port_map.PortMateOffOpenings.At(V, σ, boundary, d)))
				c.Show(
					"x agrees with the cyclic difference at d and at its mate",
					By(fParts[1], differenceFlow, mate, outside, port_map.PortFlowDef.At(V, σ, boundary, difference)))
			}))
		balanced := a.Have(
			"and sums to zero around each vertex",
			"∀v:num. v ∈ V ⇒ Σ_{i<4} x((v, i)) = &0",
			Derive(func(c *Argument) {
				v := c.FixAs[Nat]("v")
				inV := c.Assume()
				differenceBalanced := c.Have(
					"the cyclic difference sums to zero around v",
					"Σ_{i<4} (f(port_rot((v, i))) - f((v, i))) = &0",
					By(inV, differenceFlow, port_map.PortFlowDef.At(V, σ, boundary, difference)))
				agree := c.Have(
					"and agrees with x at the four ports of v",
					"∀i:num. i < 4 ⇒ x((v, i)) = f(port_rot((v, i))) - f((v, i))",
					Derive(func(e *Argument) {
						i := e.FixAs[Nat]("i")
						below := e.Assume()
						isDart := e.Have(
							"(v, i) is a dart",
							"(v, i) ∈ port_darts(V)",
							By(inV, below, port_map.PortDartAt.At(V, v, i)))
						e.Show(
							"x is the cyclic difference at the dart (v, i)",
							By(isDart, fParts[1]))
					}))
				same := c.Have(
					"so the two sums agree",
					"Σ_{i<4} x((v, i)) = Σ_{i<4} (f(port_rot((v, i))) - f((v, i)))",
					BySets(
						agree,
						real_sum.Congruence.At(
							c.TermAs[Set[Nat]]("{i:num | i < 4}"),
							c.TermAs[Fun[Nat, Real]]("λi:num. x((v, i))"),
							c.TermAs[Fun[Nat, Real]]("λi:num. f(port_rot((v, i))) - f((v, i))"))))
				c.Show(
					"so x sums to zero around v",
					By(differenceBalanced, same))
			}))
		a.Show(
			"opposite across the pairs and balanced at the vertices, x is a flow",
			By(opposite, balanced, port_map.PortFlowDef.At(V, σ, boundary, x)))
	})
	positiveRuns := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"0 < n",
			"port_boundary(n, b) ⊆ port_open(V, σ)",
		},
		Conclusion: "0 < card(port_runs(V, σ, n, b))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		mapped, positive, opens Fact,
	) {
		darts := a.TermAs[Set[dart]]("port_darts(V)")
		runOf := a.TermAs[Fun[dart, Set[dart]]](
			"λd:prod(num, num). " +
				"    {e:prod(num, num) | e ∈ port_darts(V) ∧ port_run(σ, port_boundary(n, b), d, e)}")
		runs := a.TermAs[Set[Set[dart]]]("port_runs(V, σ, n, b)")
		first := a.Have(
			"the first terminal is a dart",
			"b(0) ∈ port_darts(V)",
			By(opens, positive, At(terminal, V, σ, n, b, a.TermAs[Nat]("0"))))
		finite := a.Have(
			"the runs are the images of the finitely many darts, so finitely many",
			"finite(port_runs(V, σ, n, b))",
			By(
				mapped,
				port_map.PortMapOnDef.At(V, σ),
				port_map.PortDartsFinite.At(V),
				port_map.PortRunsDef.At(V, σ, n, b),
				finite_set.FiniteImage.At(runOf, darts)))
		present := a.Have(
			"the run of the first terminal is one of them",
			"{e:prod(num, num) | e ∈ port_darts(V) ∧ port_run(σ, port_boundary(n, b), b(0), e)} ∈ "+
				"port_runs(V, σ, n, b)",
			By(
				first,
				port_map.PortRunsDef.At(V, σ, n, b),
				set_image.FunInImage.At(runOf, darts, a.TermAs[dart]("b(0)"))))
		nonempty := a.Have(
			"so there is a run",
			"port_runs(V, σ, n, b) ≠ ∅",
			By(present, set_basic.MemberNotEmpty))
		nonzero := a.Have(
			"a finite nonempty set has a nonzero count",
			"card(port_runs(V, σ, n, b)) ≠ 0",
			By(finite, nonempty, cardinality.CardEqZero.At(runs)))
		a.Show(
			"the count is positive",
			ByArith(nonzero))
	})
	gradientsClosed := ctx.Lemma(
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)). "+
			"    (∀x y:(prod(num, num) → real). "+
			"        corner_gradient(V, σ, n, b, x) ∧ corner_gradient(V, σ, n, b, y) ⇒ "+
			"        corner_gradient(V, σ, n, b, λd:prod(num, num). x(d) + y(d))) ∧ "+
			"    (∀c:real. ∀x:(prod(num, num) → real). "+
			"        corner_gradient(V, σ, n, b, x) ⇒ "+
			"        corner_gradient(V, σ, n, b, λd:prod(num, num). c * x(d)))",
		func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart], n *Expr[Nat], b *Arrow[Nat, dart]) {
			sums := a.Have(
				"a sum of corner gradients is the corner gradient of the sum of their potentials",
				Statement{
					Binders: "∀x y:(prod(num, num) → real).",
					Hypotheses: []string{
						"corner_gradient(V, σ, n, b, x)",
						"corner_gradient(V, σ, n, b, y)",
					},
					Conclusion: "corner_gradient(V, σ, n, b, λd:prod(num, num). x(d) + y(d))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[dart, Real]]("x")
					c.FixAs[Fun[dart, Real]]("y")
					both := c.Conjuncts(
						c.Assume(),
						"x is a corner gradient",
						"so is y")
					_, fPotential := c.UnpackAs[Fun[dart, Real]](c.Unfolded(both[0], port_map.CornerGradientDef), "f")
					_, gPotential := c.UnpackAs[Fun[dart, Real]](c.Unfolded(both[1], port_map.CornerGradientDef), "g")
					fParts := c.Conjuncts(
						fPotential,
						"f is constant on runs",
						"with cyclic difference x")
					gParts := c.Conjuncts(
						gPotential,
						"g is constant on runs",
						"with cyclic difference y")
					c.Do(Unfold(port_map.CornerGradientDef))
					c.Take(c.TermAs[Fun[dart, Real]]("λd:prod(num, num). f(d) + g(d)"))
					runs := c.Have(
						"f + g is constant on runs",
						"«run-constant potential»(V, σ, port_boundary(n, b), λd:prod(num, num). f(d) + g(d))",
						Derive(func(e *Argument) {
							d := e.FixAs[dart]("d")
							e2 := e.FixAs[dart]("e")
							ends := e.Assume()
							e.Show(
								"both summands are",
								By(ends, fParts[0].At(d, e2), gParts[0].At(d, e2)))
						}))
					differences := c.Have(
						"with cyclic difference x + y",
						Statement{
							Binders:    "∀d:prod(num, num).",
							Hypotheses: []string{"d ∈ port_darts(V)"},
							Conclusion: "x(d) + y(d) = (f(port_rot(d)) + g(port_rot(d))) - (f(d) + g(d))",
						},
						Derive(func(e *Argument) {
							d := e.FixAs[dart]("d")
							isDart := e.Assume()
							e.Show(
								"add the two differences",
								ByArith(isDart, fParts[1].At(d), gParts[1].At(d)))
						}))
					c.Show(
						"f + g is a potential of x + y",
						By(runs, differences))
				}))
			multiples := a.Have(
				"a multiple of a corner gradient is the corner gradient of the multiple of its potential",
				Statement{
					Binders:    "∀c:real. ∀x:(prod(num, num) → real).",
					Hypotheses: []string{"corner_gradient(V, σ, n, b, x)"},
					Conclusion: "corner_gradient(V, σ, n, b, λd:prod(num, num). c * x(d))",
				},
				Derive(func(e *Argument) {
					scalar := e.FixAs[Real]("c")
					e.FixAs[Fun[dart, Real]]("x")
					gradient := e.Assume()
					_, potential := e.UnpackAs[Fun[dart, Real]](e.Unfolded(gradient, port_map.CornerGradientDef), "f")
					fParts := e.Conjuncts(
						potential,
						"f is constant on runs",
						"with cyclic difference x")
					e.Do(Unfold(port_map.CornerGradientDef))
					e.Take(e.TermAs[Fun[dart, Real]]("λd:prod(num, num). c * f(d)"))
					runs := e.Have(
						"c f is constant on runs",
						"«run-constant potential»(V, σ, port_boundary(n, b), λd:prod(num, num). c * f(d))",
						Derive(func(g *Argument) {
							d := g.FixAs[dart]("d")
							e2 := g.FixAs[dart]("e")
							ends := g.Assume()
							g.Show(
								"so is f",
								By(Normalized, ends, fParts[0].At(d, e2)))
						}))
					differences := e.Have(
						"with cyclic difference c x",
						"∀d:prod(num, num). d ∈ port_darts(V) ⇒ c * x(d) = c * f(port_rot(d)) - c * f(d)",
						Derive(func(g *Argument) {
							d := g.FixAs[dart]("d")
							isDart := g.Assume()
							g.Show(
								"scale the difference",
								ByArith(isDart, Scaled(scalar, fParts[1].At(d))))
						}))
					e.Show(
						"c f is a potential of c x",
						By(runs, differences))
				}))
			a.Show(
				"corner gradients are closed under sums and multiples",
				By(sums, multiples))
		})
	gradientOnDarts := ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀x y:(prod(num, num) → real).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ x(d) = y(d)",
			"corner_gradient(V, σ, n, b, x)",
		},
		Conclusion: "corner_gradient(V, σ, n, b, y)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		x, y *Arrow[dart, Real],
		agree, gradient Fact,
	) {
		f, potential := a.UnpackAs[Fun[dart, Real]](a.Unfolded(gradient, port_map.CornerGradientDef), "f")
		parts := a.Conjuncts(
			potential,
			"f is constant on runs",
			"with cyclic difference x")
		a.Do(Unfold(port_map.CornerGradientDef))
		a.Take(f)
		differences := a.Have(
			"y agrees with x on the darts, so it is the cyclic difference of f there too",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = f(port_rot(d)) - f(d)",
			Derive(func(c *Argument) {
				d := c.FixAs[dart]("d")
				isDart := c.Assume()
				c.Show(
					"x and y agree at the dart d",
					By(Normalized, agree.At(d), parts[1].At(d), isDart))
			}))
		a.Show(
			"f is a potential of y",
			By(parts[0], differences))
	})
	coverIffCounts := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
		},
		Conclusion: "card(port_runs(V, σ, n, b)) - 1 = div(card(«inner darts»(V, σ)), 2) + n - card(V) ⇔ " +
			"∀x:(prod(num, num) → real). " +
			"    port_flow(V, σ, port_boundary(n, b), x) ⇒ corner_gradient(V, σ, n, b, x)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		patch Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"σ is a port map on V",
			"its simple graph is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		gradients := a.TermAs[Set[Fun[dart, Real]]]("corner_gradient(V, σ, n, b)")
		flows := a.TermAs[Set[Fun[dart, Real]]]("port_flow(V, σ, port_boundary(n, b))")
		finite := a.Have(
			"a port map has finitely many vertices",
			"finite(V)",
			By(parts[0], port_map.PortMapOnDef.At(V, σ)))
		nested := a.Have(
			"corner gradients are flows",
			"corner_gradient(V, σ, n, b) ⊆ port_flow(V, σ, port_boundary(n, b))",
			BySets(patch, At(gradientsAreFlows, V, σ, n, b)))
		gradientFreedom := a.Have(
			"the corner gradients have one free coordinate fewer than there are runs",
			"port_degrees_of_freedom(V, corner_gradient(V, σ, n, b), card(port_runs(V, σ, n, b)) - 1)",
			By(parts[0], parts[1], parts[2], parts[4], CornerGradientFreedom.At(V, σ, n, b)))
		flowFreedom := a.Have(
			"the flows have one for each inner pair and each terminal, less one for each vertex",
			"port_degrees_of_freedom(V, "+
				"    port_flow(V, σ, port_boundary(n, b)), "+
				"    div(card(«inner darts»(V, σ)), 2) + n - card(V))",
			By(parts[0], parts[1], parts[2], parts[3], parts[4], PortFlowFreedom.At(V, σ, n, b)))
		closed := a.Conjuncts(
			At(gradientsClosed, V, σ, n, b),
			"a sum of corner gradients is a corner gradient",
			"and so is a multiple")
		compare := a.Have(
			"the corner gradients are closed under sums and multiples, so they "+
				"cover the flows exactly when they have as many free coordinates",
			"card(port_runs(V, σ, n, b)) - 1 = div(card(«inner darts»(V, σ)), 2) + n - card(V) ⇔ "+
				"∀y:(prod(num, num) → real). "+
				"    port_flow(V, σ, port_boundary(n, b), y) ⇒ "+
				"    ∃x:(prod(num, num) → real). "+
				"        corner_gradient(V, σ, n, b, x) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ x(d) = y(d))",
			By(
				finite,
				closed[0],
				closed[1],
				nested,
				gradientFreedom,
				flowFreedom,
				PortFreedomNested.At(
					V,
					gradients,
					flows,
					a.TermAs[Nat]("card(port_runs(V, σ, n, b)) - 1"),
					a.TermAs[Nat]("div(card(«inner darts»(V, σ)), 2) + n - card(V)"))))
		a.Iff()
		a.Forward(
			"equal counts give each flow a corner gradient equal to it on the darts",
			func(c *Argument, equal Fact) {
				x := c.FixAs[Fun[dart, Real]]("x")
				flowX := c.Assume()
				y, near := c.ObtainAs[Fun[dart, Real]](
					"a corner gradient y agrees with x on the darts",
					"∃y:(prod(num, num) → real). "+
						"    corner_gradient(V, σ, n, b, y) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = x(d))",
					By(equal, compare, flowX))
				c.Show(
					"which makes x a corner gradient",
					By(near, At(gradientOnDarts, V, σ, n, b, y, x)))
			})
		a.Backward(
			"if every flow is a corner gradient, each flow covers itself",
			func(c *Argument, every Fact) {
				covered := c.Have(
					"every flow agrees on the darts with a corner gradient, itself",
					Statement{
						Binders:    "∀y:(prod(num, num) → real).",
						Hypotheses: []string{"port_flow(V, σ, port_boundary(n, b), y)"},
						Conclusion: "∃x:(prod(num, num) → real). " +
							"    corner_gradient(V, σ, n, b, x) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ x(d) = y(d))",
					},
					Derive(func(e *Argument) {
						y := e.FixAs[Fun[dart, Real]]("y")
						flowY := e.Assume()
						e.Take(y)
						e.Show(
							"y is a corner gradient",
							By(every, flowY))
					}))
				c.Show(
					"so the counts agree",
					By(compare, covered))
			})
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		patch Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"σ is a port map on V",
			"its simple graph is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		innerPairs := a.Have(
			"the inner darts come in pairs, at least one per vertex after the first",
			"card(«inner darts»(V, σ)) = 2 * div(card(«inner darts»(V, σ)), 2) ∧ "+
				"card(V) ≤ div(card(«inner darts»(V, σ)), 2) + 1",
			By(parts[0], parts[1], port_map.PortInnerPairCount.At(V, σ)))
		runs := a.Have(
			"there is a run, that of the first terminal",
			"0 < card(port_runs(V, σ, n, b))",
			By(parts[0], parts[2], parts[4], At(positiveRuns, V, σ, n, b)))
		euler := a.Have(
			"with a run and a terminal, the count of free coordinates is the Euler count",
			"card(port_runs(V, σ, n, b)) - 1 = div(card(«inner darts»(V, σ)), 2) + n - card(V) ⇔ "+
				"2 * (card(port_runs(V, σ, n, b)) + card(V)) = card(«inner darts»(V, σ)) + 2 * (n + 1)",
			ByArith(innerPairs, runs, parts[2]))
		integrable := a.Have(
			"so the Euler count says that every flow is a corner gradient",
			"2 * (card(port_runs(V, σ, n, b)) + card(V)) = card(«inner darts»(V, σ)) + 2 * (n + 1) ⇔ "+
				"∀x:(prod(num, num) → real). "+
				"    port_flow(V, σ, port_boundary(n, b), x) ⇒ corner_gradient(V, σ, n, b, x)",
			By(euler, patch, At(coverIffCounts, V, σ, n, b)))
		a.Iff()
		a.Forward(
			"a disk integrates every flow, which gives the Euler count, and its runs follow the terminals",
			func(c *Argument, disk Fact) {
				every := c.Have(
					"every flow is a corner gradient",
					Statement{
						Binders:    "∀x:(prod(num, num) → real).",
						Hypotheses: []string{"port_flow(V, σ, port_boundary(n, b), x)"},
						Conclusion: "corner_gradient(V, σ, n, b, x)",
					},
					Derive(func(e *Argument) {
						x := e.FixAs[Fun[dart, Real]]("x")
						flowX := e.Assume()
						f, integrated := e.ObtainAs[Fun[dart, Real]](
							"on a disk x has a potential f constant on runs",
							"∃f:(prod(num, num) → real). "+
								"    «run-constant potential»(V, σ, port_boundary(n, b), f) ∧ "+
								"    «dart primitive»(V, x, f) ∧ "+
								"    «ordered successor values»(n, b, f)",
							By(parts[0], parts[2], parts[3], parts[4], disk, flowX, At(integrate, V, σ, n, b, x)))
						fParts := e.Conjuncts(
							integrated,
							"f is constant on runs",
							"with cyclic difference x",
							"and steps from each rotated terminal to the next")
						e.Do(Unfold(port_map.CornerGradientDef))
						e.Take(f)
						e.Show(
							"f witnesses the corner gradient",
							By(fParts[0], fParts[1]))
					}))
				order := c.Have(
					"each rotated terminal runs into the next",
					"«boundary run order»(σ, n, b)",
					By(patch, disk, At(runOrder, V, σ, n, b)))
				c.Show(
					"the Euler count and the run order hold",
					By(every, integrable, order))
			})
		a.Backward(
			"the Euler count makes every flow a corner gradient, and with the run order the patch is a disk",
			func(c *Argument, countAndOrder Fact) {
				claims := c.Conjuncts(
					countAndOrder,
					"the Euler count holds",
					"each rotated terminal runs into the next")
				every := c.Have(
					"every flow is a corner gradient",
					Statement{
						Binders:    "∀x:(prod(num, num) → real).",
						Hypotheses: []string{"port_flow(V, σ, port_boundary(n, b), x)"},
						Conclusion: "corner_gradient(V, σ, n, b, x)",
					},
					By(integrable, claims[0]))
				c.Show(
					"so the patch is a disk",
					By(parts[0], parts[2], parts[3], parts[4], claims[1], every, At(diskFromGradients, V, σ, n, b)))
			})
	})
}
