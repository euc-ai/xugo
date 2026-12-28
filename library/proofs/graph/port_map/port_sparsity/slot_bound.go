package port_sparsity

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/hypercube"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SlotBound — when the rows of a finite set S of vertices, listing their
// neighbours along finitely many arcs, inherit k area tests, any colouring of
// the vertices, with red, green and blue the colours 0, 1 and 2, has at most
// 2·#S + k slots, a slot of a red vertex being a pair of consecutive positions
// 2i, 2i + 1 of its row whose neighbours are green then blue. Each slot carries
// a weight t, and two lane flows X and Y are built from t: X puts the weight of
// a slot on the arc from its centre to the green neighbour, Y on the arc to the
// blue one, each with the opposite value on the reverse arc. A red row's area
// is then the sum of the squares of its slots' weights, and every other row's
// area is 0, since one of the two lanes vanishes along it. The balances of both
// lanes at each vertex, indexed by the lanes 0 and 1, and the k area tests of
// X, indexed by the tag 2, are 2·#S + k linear conditions on the weights, one
// unknown for each slot. With more slots a nonzero t meets them all, the
// inherited tests make the total area Σ t² vanish, and t is zero after all.
var SlotBound = slotBoundThm{family.Add(registry.ProofEntry{
	Name: "SlotBound",
	Key:  "prop_542241cfb8f5540e",
	Reading: "For any three-colouring of S the disjoint consecutive neighbour " +
		"pairs with a red centre and green then blue neighbours number at most 2·#S + k.",
	Build: family.Sections(Statement{
		Binders: "∀S:set(num). ∀A:set(prod(num, num)). ∀k:num. ∀r:(num → num → num). ∀c:(num → num).",
		Hypotheses: []string{
			"finite(S)",
			"finite(A)",
			"port_rows(S, A, k, r)",
		},
		Conclusion: "Σ_{u∈S} card({i:num | 2 * i + 1 < card(port_neighbours(A, u)) ∧ c(u) = 0 ∧ c(r(u, 2 * i)) = 1 ∧ c(r(u, 2 * i + 1)) = 2}) ≤ " +
			"2 * card(S) + k",
		Abbrev: Abbrev{
			{Name: "prefix wedge", Text: "λx y:(num → real). λj:num. " +
				"    real_sum({i:num | i < j}, x) * y(j) - real_sum({i:num | i < j}, y) * x(j)"},
			{Name: "slot pairs", Text: "λ(S:set(num)) (T:(num → set(num))). " +
				"    {e:prod(num,num) | fst(e) ∈ S ∧ snd(e) ∈ T(fst(e))}"},
			{Name: "endpoints", Text: "λ(r:(num → num → num)) (b:num) (e:prod(num,num)). " +
				"    (fst(e), r(fst(e), 2 * snd(e) + b))"},
			{Name: "signed coefficient", Text: "λ(g:(num → prod(num,num) → prod(num,num))) (b:num) (q:prod(num,num)) (e:prod(num,num)). " +
				"    COND(q = g(b,e), &1, &0) - COND((snd(q), fst(q)) = g(b,e), &1, &0)"},
			{Name: "slot flow", Text: "λ(D:set(prod(num,num))) (H:(num → prod(num,num) → prod(num,num) → real)) (t:(prod(num,num) → real)) (b:num) (q:prod(num,num)). " +
				"    Σ_{e∈D} H(b,q,e) * t(e)"},
			{Name: "quotient area", Text: "λ(S:set(num)) (d:(num → num)) (r:(num → num → num)) (F:(prod(num,num) → real) → num → prod(num,num) → real) (t:(prod(num,num) → real)). " +
				"    Σ_{u∈S} port_area(d(u), λi:num. F(t,0,(u,r(u,i))), λi:num. F(t,1,(u,r(u,i))))"},
			{Name: "test weights", Text: "λ(A:set(prod(num,num))) (a:(num → prod(num,num) → real)) (H:(num → prod(num,num) → prod(num,num) → real)) (j:prod(num,num)) (e:prod(num,num)). " +
				"    COND(fst(j) < 2, " +
				"        Σ_{v∈port_neighbours(A,snd(j))} H(fst(j),(snd(j),v),e), " +
				"        Σ_{q∈A} a(snd(j),q) * H(0,q,e))"},
		},
	}, slotBoundProof),
})}

type slotSigned = Fun[Nat, dartMatrix]
type slotLift = Fun[dartValues, Fun[Nat, dartValues]]

func slotPrefixArea(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀n:num. ∀x y:(num → real). port_area(n,x,y) = Σ_{j<n} «prefix wedge»(x,y,j)",
		func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real]) {
			row := a.Have(
				"factor each ending position out of its prefix sum",
				"∀j:num. j ∈ {k:num | k < n} ⇒ (Σ_{i<j} (x(i)*y(j)-y(i)*x(j))) = «prefix wedge»(x,y,j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Assume()
					js := b.TermAs[Set[Nat]]("{i:num | i < j}")
					xTerm := b.TermAs[Fun[Nat, Real]]("λi:num. x(i)*y(j)")
					yTerm := b.TermAs[Fun[Nat, Real]]("λi:num. y(i)*x(j)")
					b.Show(
						"subtract the two scaled prefix sums",
						By(
							num_segment.FiniteBelowStrict.At(j),
							real_sum.Sub.At(js, xTerm, yTerm),
							real_sum.ScalarRight.At(b.TermAs[Real]("y(j)"), x, js),
							real_sum.ScalarRight.At(b.TermAs[Real]("x(j)"), y, js)))
				}))
			a.Show(
				"sum the prefix wedges in row order",
				Unfold(port_map.PortAreaDef),
				By(
					row,
					real_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{j:num | j < n}"),
						a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<j} (x(i)*y(j)-y(i)*x(j))"),
						a.TermAs[Fun[Nat, Real]]("λj:num. «prefix wedge»(x,y,j)"))))
		})
}

func slotPairSums(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀m:num. ∀f:(num → real). (Σ_{j<2 * m} f(j)) = Σ_{i<m} (f(2*i)+f(2*i+1))",
		func(a *Argument, m *Expr[Nat], f *Arrow[Nat, Real]) {
			a.Show(
				"interleave the consecutive positions from zero",
				By(
					real_sum.InterleavedSum.At(a.TermAs[Nat]("0"), m, f),
					real_sum.BelowClauses.At(f),
					nat_arith.AddLeftZeroClause,
					real_ring.AddRightId,
					real_construction.AddSym))
		})
}

func slotEvenArea(ctx *Script, prefix, pairsSum *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀m:num. ∀x y t:(num → real).",
		Hypotheses: []string{"∀i:num. i < m ⇒ x(2*i)=t(i) ∧ y(2*i)=&0 ∧ x(2*i+1)=&0 ∧ y(2*i+1)=t(i)"},
		Conclusion: "port_area(2*m,x,y) = Σ_{i<m} t(i)*t(i)",
	}, func(a *Argument, m *Expr[Nat], x, y, t *Arrow[Nat, Real], coordinates Fact) {
		prefixBalance := a.Have(
			"the two coordinates have equal sums before each pair",
			"∀i:num. i < m ⇒ (Σ_{j<2*i} x(j)) = Σ_{j<2*i} y(j)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inRange := b.Assume()
				paired := b.Have(
					"each preceding pair adds the same amount to both coordinates",
					"∀j:num. j ∈ {k:num | k<i} ⇒ x(2*j)+x(2*j+1)=y(2*j)+y(2*j+1)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						earlier := c.Assume()
						below := c.Have(
							"the earlier pair is in range",
							"j < m",
							ByArith(inRange, earlier))
						c.Show(
							"use the two positions of the earlier pair",
							ByArith(below, coordinates.At(j)))
					}))
				b.Show(
					"group each prefix into its pairs",
					By(
						At(pairsSum, i, x),
						At(pairsSum, i, y),
						paired,
						real_sum.Congruence.At(b.TermAs[Set[Nat]]("{j:num | j<i}"),
							b.TermAs[Fun[Nat, Real]]("λj:num. x(2*j)+x(2*j+1)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. y(2*j)+y(2*j+1)"))))
			}))
		wedges := a.Have(
			"the two ending positions contribute the square of their shared weight",
			"∀i:num. i ∈ {j:num | j<m} ⇒ «prefix wedge»(x,y,2*i) + «prefix wedge»(x,y,2*i+1) = t(i)*t(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inRange := b.Assume()
				below := b.Have(
					"the pair index is below the number of pairs",
					"i<m",
					BySets(inRange))
				pair := b.Have(
					"read the coordinates of the pair",
					"x(2*i)=t(i) ∧ y(2*i)=&0 ∧ x(2*i+1)=&0 ∧ y(2*i+1)=t(i)",
					By(below, coordinates.At(i)))
				added := b.Have(
					"the first position adds the weight to the first coordinate",
					"(Σ_{j<2*i+1} x(j)) = (Σ_{j<2*i} y(j)) + t(i)",
					By(
						below,
						pair,
						prefixBalance.At(i),
						real_sum.BelowClauses.At(x),
						nat_arith.Add1.At(b.TermAs[Nat]("2*i"))))
				b.Show(
					"cancel the contributions from earlier pairs",
					Simp(Fwd(pair), Fwd(added), Fwd(real_ring.MulRightZero), Fwd(real_ring.SubRightZero)),
					ByArith())
			}))
		a.Show(
			"sum the square from each pair",
			By(
				wedges,
				At(prefix, a.TermAs[Nat]("2*m"), x, y),
				At(pairsSum, m, a.TermAs[Fun[Nat, Real]]("λj:num. «prefix wedge»(x,y,j)")),
				real_sum.Congruence.At(a.TermAs[Set[Nat]]("{i:num | i<m}"),
					a.TermAs[Fun[Nat, Real]]("λi:num. «prefix wedge»(x,y,2*i) + «prefix wedge»(x,y,2*i+1)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. t(i)*t(i)"))))
	})
}

func slotZeroWedge(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀x y:(num → real).",
		Hypotheses: []string{"∀i j:num. i<j ∧ j<n ⇒ x(i)*y(j)-y(i)*x(j)=&0"},
		Conclusion: "port_area(n,x,y)=&0",
	}, func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real], zero Fact) {
		rows := a.Have(
			"each ending position has zero sum of wedges",
			"∀j:num. j ∈ {k:num | k<n} ⇒ (Σ_{i<j} (x(i)*y(j)-y(i)*x(j))) = &0",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				beforeEnd := b.Assume()
				wedges := b.Have(
					"each earlier position has zero wedge with this one",
					"∀i:num. i ∈ {k:num | k<j} ⇒ x(i)*y(j)-y(i)*x(j)=&0",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						beforeJ := c.Assume()
						c.Show(
							"apply the zero wedge at the two positions",
							BySets(beforeJ, beforeEnd, zero.At(i, j)))
					}))
				b.Show(
					"sum the zero wedges in this prefix",
					By(
						wedges,
						real_sum.EqZero.At(b.TermAs[Set[Nat]]("{i:num | i<j}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. x(i)*y(j)-y(i)*x(j)"))))
			}))
		a.Show(
			"sum the zero contributions along the row",
			Unfold(port_map.PortAreaDef),
			By(
				rows,
				real_sum.EqZero.At(a.TermAs[Set[Nat]]("{j:num | j<n}"),
					a.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<j} (x(i)*y(j)-y(i)*x(j))"))))
	})
}

func slotFibre(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(num). ∀T:(num → set(num)). ∀D:set(prod(num,num)). ∀u:num.",
		Hypotheses: []string{"D = «slot pairs»(S,T)", "u ∈ S"},
		Conclusion: "{e:prod(num,num) | e ∈ D ∧ fst(e)=u} = image(λi:num. (u,i), T(u))",
	}, func(
		a *Argument,
		S *Expr[Set[Nat]],
		T *Arrow[Nat, Set[Nat]],
		D *Expr[dartSet],
		u *Expr[Nat],
		pairsDef, inS Fact,
	) {
		a.Do(pairsDef.Rw(), Simp(Fwd(set_basic.Extension)))
		x := a.FixAs[dart]("x")
		f := a.TermAs[Fun[Nat, dart]]("λi:num. (u,i)")
		set := a.TermAs[Set[Nat]]("T(u)")
		a.Show(
			"the second coordinate parametrizes the fibre",
			BySets(inS, set_basic.InImage.At(f, set, x), pairs.PairEta.At(x), pairs.Fst, pairs.Snd))
	})
}

func slotDeltaSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀D:set(prod(num,num)). ∀p:bool. ∀a:prod(num,num). ∀t:(prod(num,num) → real). "+
		"    (Σ_{e∈D} COND(p ∧ e=a,&1,&0)*t(e)) = COND(p ∧ a∈D,t(a),&0)",
		func(arg *Argument, D *Expr[dartSet], p *Expr[Bool], a *Expr[dart], t *Expr[dartValues]) {
			delta := arg.Have(
				"the conditional coefficient retains just the selected coordinate",
				"∀e:prod(num,num). e∈D ⇒ COND(p ∧ e=a,&1,&0)*t(e) = COND(e=a,COND(p,t(a),&0),&0)",
				Derive(func(b *Argument) {
					b.FixAs[dart]("e")
					b.Assume()
					b.Show(
						"evaluate the indicator at the coordinate",
						By(real_ring.MulLeftZero, real_construction.MulLeftId))
				}))
			left := arg.TermAs[dartValues]("λe:prod(num,num). COND(p ∧ e=a,&1,&0)*t(e)")
			right := arg.TermAs[dartValues]("λe:prod(num,num). COND(e=a,COND(p,t(a),&0),&0)")
			value := arg.TermAs[Real]("COND(p,t(a),&0)")
			arg.Cases(p)
			arg.When(
				"the coordinate is selected",
				func(b *Argument, selected Fact) {
					b.Show(
						"sum the contribution at that coordinate",
						By(selected, delta, real_sum.Delta.At(value, D, a), real_sum.Congruence.At(D, left, right)))
				})
			arg.Otherwise(
				"the coordinate is inactive",
				func(b *Argument, inactive Fact) {
					b.Show(
						"the retained value is zero",
						By(inactive, delta, real_sum.Delta.At(value, D, a), real_sum.Congruence.At(D, left, right)))
				})
		})
}

func slotMaskedSquares(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀T U:set(num). ∀f z:(num → real).",
		Hypotheses: []string{"T ⊆ U", "∀i:num. z(i)=COND(i∈T,f(i),&0)"},
		Conclusion: "(Σ_{i∈U} z(i)*z(i)) = Σ_{i∈T} f(i)*f(i)",
	}, func(a *Argument, T, U *Expr[Set[Nat]], f, z *Arrow[Nat, Real], subset, mask Fact) {
		off := a.Have(
			"the masked square vanishes off the selected indices",
			"∀i:num. i∈U ∧ i∉T ⇒ z(i)*z(i)=&0",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				other := b.Assume()
				b.Show(
					"the inactive value is zero",
					By(other, mask.At(i), real_ring.MulLeftZero))
			}))
		inside := a.Have(
			"the masked square agrees on the selected indices",
			"∀i:num. i∈T ⇒ z(i)*z(i)=f(i)*f(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inT := b.Assume()
				b.Show(
					"read the assigned weight at the selected index",
					By(Normalized, inT, mask.At(i)))
			}))
		z2 := a.TermAs[Fun[Nat, Real]]("λi:num. z(i)*z(i)")
		f2 := a.TermAs[Fun[Nat, Real]]("λi:num. f(i)*f(i)")
		a.Show(
			"restrict to the selected squares",
			By(off, inside, subset, real_sum.Superset.At(T, U, z2), real_sum.Congruence.At(T, z2, f2)))
	})
}

func slotMeasuredZero(
	arg *Argument, S *Expr[Set[Nat]], A, D *Expr[dartSet], k *Expr[Nat],
	r *Expr[Fun2[Nat, Nat, Nat]],
	finiteS, finiteA, finiteD, rows, degreeDef, signedDef, flowDef, areaDef Fact,
) {
	excess := arg.Assume()
	_, testLaw := arg.ObtainAs[Fun[Nat, dartValues]](
		"take the inherited weights for the area tests",
		"∃a:(num → prod(num,num) → real). ∀x y:(prod(num,num) → real). "+
			"    port_row_flow(S,A,x) ∧ port_row_flow(S,A,y) ∧ (∀i:num. i<k ⇒ (Σ_{q∈A} a(i,q)*x(q))=&0) ⇒ "+
			"    (Σ_{u∈S} port_area(d(u), λi:num. x((u,r(u,i))), λi:num. y((u,r(u,i))))) = &0",
		degreeDef.Rw(),
		By(rows, port_map.PortRowsDef.At(S, A, k, r)))
	J, indexDef := arg.LetAs[dartSet]("J", "set_cross({b:num | b<2},S) ∪ set_cross({2},{i:num | i<k})")
	two := arg.TermAs[Nat]("2")
	lanes := arg.TermAs[Set[Nat]]("{b:num | b<2}")
	below := arg.TermAs[Set[Nat]]("{i:num | i<k}")
	testTag := arg.TermAs[Set[Nat]]("{2}")
	balSet := arg.TermAs[dartSet]("set_cross({b:num | b<2},S)")
	testSet := arg.TermAs[dartSet]("set_cross({2},{i:num | i<k})")
	balanceSize := arg.Have(
		"there are two balance coordinates for each selected vertex",
		"finite(set_cross({b:num | b<2},S)) ∧ card(set_cross({b:num | b<2},S)) = 2*card(S)",
		By(
			finiteS,
			num_segment.FiniteBelowStrict.At(two),
			num_segment.CardBelowStrict.At(two),
			finite_set.FiniteProduct.At(lanes, S),
			cardinality.CardProduct.At(lanes, S)))
	testSize := arg.Have(
		"each area test contributes one coordinate",
		"finite(set_cross({2},{i:num | i<k})) ∧ card(set_cross({2},{i:num | i<k}))=k",
		ByArith(
			finite_set.FiniteSing.At(two),
			num_segment.FiniteBelowStrict.At(k),
			cardinality.CardSing.At(two),
			num_segment.CardBelowStrict.At(k),
			finite_set.FiniteProduct.At(testTag, below),
			cardinality.CardProduct.At(testTag, below)))
	measurements := arg.Have(
		"the measurement indices are finite and fit within the budget",
		"finite(J) ∧ card(J) ≤ 2*card(S)+k",
		indexDef.Rw(),
		ByArith(
			balanceSize,
			testSize,
			finite_set.FiniteUnion.At(balSet, testSet),
			cardinality.CardUnionLe.At(balSet, testSet)))
	fewer := arg.Have(
		"there are fewer measurements than slots",
		"card(J)<card(D)",
		ByArith(excess, measurements))
	M, matrixDef := arg.LetAs[dartMatrix]("M", "«test weights»(A,a,H)")
	t, chosen := arg.ObtainAs[dartValues](
		"choose nonzero slot weights which kill every measurement",
		"∃t:(prod(num,num) → real). "+
			"    (∃e:prod(num,num). e∈D ∧ t(e)≠&0) ∧ (∀j:prod(num,num). j∈J ⇒ (Σ_{e∈D} M(j,e)*t(e))=&0)",
		By(fewer, finiteD, measurements, hypercube.SmallRowsKernel.At(D, J, M)))
	solutionParts := arg.Conjuncts(
		chosen,
		"some slot is nonzero",
		"the measurement sums vanish")
	selected, killed := solutionParts[0], solutionParts[1]
	X, xDef := arg.LetAs[dartValues]("X", "F(t,0)")
	Y, yDef := arg.LetAs[dartValues]("Y", "F(t,1)")
	skew := arg.Have(
		"reversing an arc negates either coordinate of its flow",
		"∀b u v:num. F(t,b,(u,v)) = -F(t,b,(v,u))",
		Derive(func(b *Argument) {
			b.FixAs[Nat]("b")
			b.FixAs[Nat]("u")
			b.FixAs[Nat]("v")
			opposite := b.Have(
				"the signed coefficients swap their two indicators",
				"∀e:prod(num,num). H(b,(u,v),e)*t(e) = -(H(b,(v,u),e)*t(e))",
				Derive(func(c *Argument) {
					c.FixAs[dart]("e")
					c.Show(
						"reversing the two indicators negates their difference",
						Simp(Fwd(signedDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						ByArith())
				}))
			forward := b.TermAs[dartValues]("λe:prod(num,num). H(b,(u,v),e)*t(e)")
			reverse := b.TermAs[dartValues]("λe:prod(num,num). H(b,(v,u),e)*t(e)")
			negReverse := b.TermAs[dartValues]("λe:prod(num,num). -(H(b,(v,u),e)*t(e))")
			b.Show(
				"sum the opposite weights on opposite arcs",
				flowDef.Rw(),
				By(opposite, real_sum.Neg.At(reverse, D), real_sum.CongruenceEverywhere.At(D, forward, negReverse)))
		}))
	balanced := arg.Have(
		"each coordinate balances at every selected vertex",
		"∀b u:num. b<2 ∧ u∈S ⇒ (Σ_{v∈port_neighbours(A,u)} F(t,b,(u,v)))=&0",
		Derive(func(b *Argument) {
			lane, u := b.FixAs[Nat]("b"), b.FixAs[Nat]("u")
			guard := b.Assume()
			index := b.TermAs[dart]("(b,u)")
			inJ := b.Have(
				"the coordinate and vertex label a balance measurement",
				"(b,u)∈J",
				indexDef.Rw(),
				BySets(guard, set_product.InCross.At(lanes, S, lane, u)))
			weight := b.Have(
				"the measurement weight sums the signed neighbour coefficients",
				"∀e:prod(num,num). e∈D ⇒ M((b,u),e)*t(e) = (Σ_{v∈port_neighbours(A,u)} H(b,(u,v),e))*t(e)",
				Derive(func(c *Argument) {
					c.FixAs[dart]("e")
					c.Assume()
					c.Show(
						"read the balance branch of the measurement",
						Simp(Fwd(matrixDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(guard))
				}))
			names := b.TermAs[Set[Nat]]("port_neighbours(A,u)")
			coeff := b.TermAs[Fun2[Nat, dart, Real]]("λ(v:num) (e:prod(num,num)). H(b,(u,v),e)")
			measure := b.TermAs[dartValues]("λe:prod(num,num). M((b,u),e)*t(e)")
			summed := b.TermAs[dartValues]("λe:prod(num,num). (Σ_{v∈port_neighbours(A,u)} H(b,(u,v),e))*t(e)")
			finiteRow := b.Have(
				"u has finitely many neighbours",
				"finite(port_neighbours(A,u))",
				By(finiteA, At(port_map.PortNeighboursFinite, A, u)))
			unweighted := b.Simplified(
				GroupPremises(
					finiteRow,
					finiteD,
					At(port_map.RealSumTranspose, names, D, b.TermAs[Fun[Nat, Real]]("λv:num. &1"), coeff, t)),
				Fwd(real_construction.MulLeftId))
			b.Show(
				"transpose the neighbour sum to read the vanishing measurement",
				flowDef.Rw(),
				By(killed.At(index), inJ, weight, unweighted, real_sum.Congruence.At(D, measure, summed)))
		}))
	tested := arg.Have(
		"the first coordinate passes every inherited area test",
		"∀i:num. i<k ⇒ (Σ_{q∈A} a(i,q)*X(q))=&0",
		Derive(func(b *Argument) {
			i := b.FixAs[Nat]("i")
			inRange := b.Assume()
			index := b.TermAs[dart]("(2,i)")
			inJ := b.Have(
				"the area test has its own index",
				"(2,i)∈J",
				indexDef.Rw(),
				BySets(inRange, set_product.InCross.At(testTag, below, two, i)))
			weight := b.Have(
				"the measurement weight sums the signed test coefficients",
				"∀e:prod(num,num). e∈D ⇒ M((2,i),e)*t(e) = (Σ_{q∈A} a(i,q)*H(0,q,e))*t(e)",
				Derive(func(c *Argument) {
					c.FixAs[dart]("e")
					c.Assume()
					c.Show(
						"read the test branch of the measurement",
						Simp(Fwd(matrixDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						ByArith())
				}))
			row := b.TermAs[dartValues]("λq:prod(num,num). a(i,q)")
			coeff := b.TermAs[dartMatrix]("λq e:prod(num,num). H(0,q,e)")
			measure := b.TermAs[dartValues]("λe:prod(num,num). M((2,i),e)*t(e)")
			summed := b.TermAs[dartValues]("λe:prod(num,num). (Σ_{q∈A} a(i,q)*H(0,q,e))*t(e)")
			b.Show(
				"transpose the arc sum to read the vanishing test",
				xDef.Rw(),
				flowDef.Rw(),
				By(
					finiteA,
					finiteD,
					killed.At(index),
					inJ,
					weight,
					At(port_map.RealSumTranspose, A, D, row, coeff, t),
					real_sum.Congruence.At(D, measure, summed)))
		}))
	flows := arg.Have(
		"each coordinate defines a row flow",
		"∀b:num. b < 2 ⇒ port_row_flow(S,A,F(t,b))",
		Derive(func(b *Argument) {
			lane := b.FixAs[Nat]("b")
			valid := b.Assume()
			odd := b.Have(
				"the coordinate is antisymmetric on arcs",
				"∀u v:num. (u,v)∈A ⇒ F(t,b,(u,v))=-F(t,b,(v,u))",
				Derive(func(c *Argument) {
					u, v := c.FixAs[Nat]("u"), c.FixAs[Nat]("v")
					c.Assume()
					c.Show(
						"apply arc reversal",
						By(skew.At(lane, u, v)))
				}))
			zero := b.Have(
				"the coordinate sum vanishes at every selected vertex",
				"∀u:num. u∈S ⇒ (Σ_{v∈port_neighbours(A,u)} F(t,b,(u,v)))=&0",
				Derive(func(c *Argument) {
					u := c.FixAs[Nat]("u")
					inS := c.Assume()
					c.Show(
						"apply the corresponding balance measurement",
						By(valid, inS, balanced.At(lane, u)))
				}))
			b.Show(
				"combine antisymmetry and zero balances",
				Unfold(port_map.PortRowFlowDef),
				By(odd, zero))
		}))
	both := arg.Have(
		"both signed coordinate assignments are row flows",
		"port_row_flow(S,A,X) ∧ port_row_flow(S,A,Y)",
		ByArith(flows.At(arg.TermAs[Nat]("0")), flows.At(arg.TermAs[Nat]("1")), xDef, yDef))
	zeroArea := arg.Have(
		"the inherited tests force the total area to vanish",
		"(Σ_{u∈S} port_area(d(u),λi:num. X((u,r(u,i))),λi:num. Y((u,r(u,i)))))=&0",
		By(both, tested, testLaw.At(X, Y)))
	arg.Take(t)
	arg.Show(
		"retain the nonzero slot and the vanishing area",
		By(selected, zeroArea, xDef, yDef, areaDef))
}

func slotSquaredArea(
	a *Argument, S *Expr[Set[Nat]], A, D *Expr[dartSet], T *Expr[Fun[Nat, Set[Nat]]],
	r *Expr[Fun2[Nat, Nat, Nat]], k *Expr[Nat],
	finiteD, rows, degreeDef, slotsDef, pairsDef, endpointDef, signedDef, flowDef, areaDef Fact,
	fibre, delta, even, zeroWedge, mask *GoalStackNode,
) {
	t := a.FixAs[dartValues]("t")
	injective := a.Have(
		"each row enumerates its neighbours without repetition",
		"∀u:num. u∈S ⇒ injective_on({i:num | i<d(u)},r(u))",
		Derive(func(b *Argument) {
			b.FixAs[Nat]("u")
			inS := b.Assume()
			image := b.Have(
				"the positions below the degree enumerate the neighbourhood",
				"image(r(u),{i:num | i<d(u)}) = port_neighbours(A,u)",
				degreeDef.Rw(),
				By(rows, inS, port_map.PortRowsDef.At(S, A, k, r)))
			b.Show(
				"a listing by as many positions as neighbours repeats none",
				By(
					Normalized,
					image,
					degreeDef,
					At(
						port_map.ListingInjective,
						b.TermAs[Set[Nat]]("port_neighbours(A,u)"),
						b.TermAs[Fun[Nat, Nat]]("r(u)"))))
		}))
	inSlot := a.Have(
		"the slot predicate supplies both colours and the row bound",
		Statement{
			Binders: "∀e:prod(num, num).",
			Hypotheses: []string{
				"e ∈ D",
			},
			Conclusion: "fst(e) ∈ S ∧ " +
				"2 * snd(e) + 1 < d(fst(e)) ∧ " +
				"c(fst(e)) = 0 ∧ " +
				"c(r(fst(e), 2 * snd(e))) = 1 ∧ " +
				"c(r(fst(e), 2 * snd(e) + 1)) = 2",
		},
		Derive(func(b *Argument) {
			b.FixAs[dart]("e")
			inD := b.Assume()
			b.Show(
				"read the slot centre and its two ordered neighbours",
				BySets(b.Simplified(inD, Fwd(pairsDef), Fwd(slotsDef))))
		}))
	colours := a.Have(
		"each selected signed coordinate points from red to its own neighbour colour",
		Statement{
			Binders: "∀e:prod(num, num). ∀b:num.",
			Hypotheses: []string{
				"e ∈ D",
				"b < 2",
			},
			Conclusion: "c(fst(g(b, e))) = 0 ∧ c(snd(g(b, e))) = b + 1 ∧ 2 * snd(e) + b < d(fst(e))",
		},
		Derive(func(b *Argument) {
			e := b.FixAs[dart]("e")
			b.FixAs[Nat]("b")
			selected := b.Assume()
			b.Do(Simp(Fwd(endpointDef), Fwd(pairs.Fst), Fwd(pairs.Snd)))
			b.Cases(b.TermAs[Bool]("b=0"))
			b.When(
				"the first coordinate leads to green",
				func(c *Argument, first Fact) {
					c.Show(
						"read the even position",
						ByArith(
							first,
							selected,
							inSlot.At(e),
							nat_arith.AddZero.At(c.TermAs[Nat]("2*snd(e)")),
							nat_arith.AddLeftZeroClause))
				})
			b.Otherwise(
				"the second coordinate leads to blue",
				func(c *Argument, other Fact) {
					one := c.Have(
						"the second coordinate is indexed by one",
						"b=1",
						ByArith(other, selected))
					c.Show(
						"read the odd position",
						ByArith(one, selected, inSlot.At(e)))
				})
		}))
	redCoefficient := a.Have(
		"a red row entry receives only its own slot coordinate",
		Statement{
			Binders:    "∀u i j b:num. ∀e:prod(num,num).",
			Hypotheses: []string{"u∈S ∧ c(u)=0 ∧ 2*i+j<d(u) ∧ j<2 ∧ b<2 ∧ e∈D"},
			Conclusion: "H(b,(u,r(u,2*i+j)),e) = COND(j=b ∧ e=(u,i),&1,&0)",
		},
		Derive(func(b *Argument) {
			u := b.FixAs[Nat]("u")
			b.FixAs[Nat]("i")
			b.FixAs[Nat]("j")
			lane := b.FixAs[Nat]("b")
			e := b.FixAs[dart]("e")
			guard := b.Assume()
			head := b.TermAs[Nat]("r(u,2*i+j)")
			noReverse := b.Have(
				"the reverse arc ends at red and cannot realize the signed coordinate",
				"(r(u,2*i+j),u) ≠ g(b,e)",
				ByArith(guard, colours.At(e, lane), pairs.Snd.At(head, u)))
			match := b.Have(
				"a forward arc matches exactly the slot and its coordinate",
				"(u,r(u,2*i+j)) = g(b,e) ⇔ j=b ∧ e=(u,i)",
				Derive(func(c *Argument) {
					c.Iff()
					c.Forward(
						"read the common centre and the common neighbour",
						func(ded *Argument, arc Fact) {
							coords := ded.Have(
								"the endpoints agree component by component",
								"fst(e)=u ∧ r(fst(e),2*snd(e)+b)=r(u,2*i+j)",
								By(ded.Simplified(arc, Fwd(endpointDef), Fwd(pairs.PairEq))))
							index := ded.Have(
								"row injectivity identifies the two positions",
								"2*i+j=2*snd(e)+b",
								BySets(
									coords,
									guard,
									injective.At(u),
									colours.At(e, lane),
									functions.InjectiveOnDef.At(ded.TermAs[Set[Nat]]("{k:num | k<d(u)}"),
										ded.TermAs[Fun[Nat, Nat]]("r(u)"))))
							ded.Show(
								"the parity gives the coordinate and the quotient gives the slot",
								ByArith(index, coords, guard, pairs.PairEta.At(e)))
						})
					c.Backward(
						"the same slot and coordinate determine the same arc",
						func(ded *Argument, same Fact) {
							ded.Show(
								"substitute the slot coordinates",
								By(same, endpointDef, pairs.Fst, pairs.Snd))
						})
				}))
			b.Show(
				"only the forward indicator can contribute",
				Simp(Fwd(signedDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(Normalized, noReverse, match, real_ring.SubRightZero))
		}))
	redFlow := a.Have(
		"a red row entry reads the weight of its matching slot",
		Statement{
			Binders:    "∀u i j b:num.",
			Hypotheses: []string{"u∈S ∧ c(u)=0 ∧ 2*i+j<d(u) ∧ j<2 ∧ b<2"},
			Conclusion: "F(t,b,(u,r(u,2*i+j))) = COND(j=b ∧ (u,i)∈D,t((u,i)),&0)",
		},
		Derive(func(b *Argument) {
			u, i, j, lane := b.FixAs[Nat]("u"), b.FixAs[Nat]("i"), b.FixAs[Nat]("j"), b.FixAs[Nat]("b")
			guard := b.Assume()
			pointwise := b.Have(
				"each signed summand is its corresponding indicator summand",
				"∀e:prod(num,num). e∈D ⇒ H(b,(u,r(u,2*i+j)),e)*t(e) = COND(j=b ∧ e=(u,i),&1,&0)*t(e)",
				Derive(func(c *Argument) {
					e := c.FixAs[dart]("e")
					inD := c.Assume()
					c.Show(
						"apply the red row coefficient rule",
						By(inD, guard, redCoefficient.At(u, i, j, lane, e)))
				}))
			left := b.TermAs[dartValues]("λe:prod(num,num). H(b,(u,r(u,2*i+j)),e)*t(e)")
			right := b.TermAs[dartValues]("λe:prod(num,num). COND(j=b ∧ e=(u,i),&1,&0)*t(e)")
			b.Show(
				"sum the one matching coordinate",
				flowDef.Rw(),
				By(
					pointwise,
					real_sum.Congruence.At(D, left, right),
					At(delta, D, b.TermAs[Bool]("j=b"), b.TermAs[dart]("(u,i)"), t)))
		}))
	offFlow := a.Have(
		"a non-red row has zero flow in each other colour coordinate",
		"∀u v b:num. c(u) ≠ 0 ∧ c(u) ≠ b + 1 ∧ b < 2 ⇒ F(t, b, (u, v)) = &0",
		Derive(func(b *Argument) {
			u, v, lane := b.FixAs[Nat]("u"), b.FixAs[Nat]("v"), b.FixAs[Nat]("b")
			guard := b.Assume()
			pointwise := b.Have(
				"neither orientation has the colour of this row at the required endpoint",
				"∀e:prod(num,num). e∈D ⇒ H(b,(u,v),e)*t(e)=&0",
				Derive(func(c *Argument) {
					e := c.FixAs[dart]("e")
					inD := c.Assume()
					c.Show(
						"both signed indicators vanish",
						Simp(Fwd(signedDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(
							colours.At(e, lane),
							inD,
							guard,
							pairs.Fst.At(u, v),
							pairs.Snd.At(v, u),
							real_ring.SubRightZero,
							real_ring.MulLeftZero))
				}))
			b.Show(
				"sum the zero contributions",
				flowDef.Rw(),
				By(pointwise, real_sum.EqZero.At(D, b.TermAs[dartValues]("λe:prod(num,num). H(b,(u,v),e)*t(e)"))))
		}))
	rowAreas := a.Have(
		"each row contributes exactly the squares of its selected slots",
		Statement{
			Binders: "∀u:num.",
			Hypotheses: []string{
				"u ∈ S",
			},
			Conclusion: "port_area(d(u), λi:num. F(t, 0, (u, r(u, i))), λi:num. F(t, 1, (u, r(u, i)))) = " +
				"Σ_{i∈T(u)} t((u, i)) * t((u, i))",
		},
		Derive(func(b *Argument) {
			u := b.FixAs[Nat]("u")
			inS := b.Assume()
			b.Cases(b.TermAs[Bool]("c(u)=0"))
			b.When(
				"a red row uses both coordinates",
				func(c *Argument, red Fact) {
					slotRedRowArea(c, D, u, t, inS, red, slotsDef, pairsDef, inSlot, redFlow, even, mask)
				})
			b.Otherwise(
				"a non-red row is collinear",
				func(c *Argument, nonRed Fact) {
					empty := c.Have(
						"a non-red row has no selected slots",
						"T(u)=∅",
						slotsDef.Rw(),
						Simp(Fwd(set_basic.Extension)),
						BySets(nonRed))
					wedges := c.Have(
						"all wedges in a non-red row vanish",
						Statement{
							Binders: "∀i j:num.",
							Hypotheses: []string{
								"i < j",
								"j < d(u)",
							},
							Conclusion: "F(t, 0, (u, r(u, i))) * F(t, 1, (u, r(u, j))) - " +
								"F(t, 1, (u, r(u, i))) * F(t, 0, (u, r(u, j))) = " +
								"&0",
						},
						Derive(func(ded *Argument) {
							ded.FixAs[Nat]("i")
							ded.FixAs[Nat]("j")
							ded.Assume()
							v, w := ded.TermAs[Nat]("r(u,i)"), ded.TermAs[Nat]("r(u,j)")
							zero, one := ded.TermAs[Nat]("0"), ded.TermAs[Nat]("1")
							ded.Cases(ded.TermAs[Bool]("c(u)=1"))
							ded.When(
								"the green row has zero second coordinate",
								func(e *Argument, green Fact) {
									e.Show(
										"the second coordinate vanishes at both positions",
										ByArith(green, nonRed, offFlow.At(u, v, one), offFlow.At(u, w, one)))
								})
							ded.Otherwise(
								"the row has zero first coordinate",
								func(e *Argument, other Fact) {
									e.Show(
										"the first coordinate vanishes at both positions",
										ByArith(other, nonRed, offFlow.At(u, v, zero), offFlow.At(u, w, zero)))
								})
						}))
					c.Show(
						"the area and the empty slot sum both vanish",
						Simp(Fwd(empty), Fwd(real_sum.Clauses)),
						By(
							wedges,
							At(zeroWedge, c.TermAs[Nat]("d(u)"),
								c.TermAs[Fun[Nat, Real]]("λi:num. F(t,0,(u,r(u,i)))"),
								c.TermAs[Fun[Nat, Real]]("λi:num. F(t,1,(u,r(u,i)))"))))
				})
		}))
	image := a.Have(
		"projection of the slots stays within the selected centres",
		"image(λe:prod(num,num). fst(e),D) ⊆ S",
		Simp(Fwd(set_image.ImageSubsetIff), Fwd(pairsDef)),
		BySets())
	fibreSums := a.Have(
		"the sum over a centre fibre reads the squares of its slots",
		"∀u:num. u∈S ⇒ (Σ_{e∈{e:prod(num,num) | e∈D ∧ fst(e)=u}} t(e)*t(e)) = Σ_{i∈T(u)} t((u,i))*t((u,i))",
		Derive(func(b *Argument) {
			u := b.FixAs[Nat]("u")
			inS := b.Assume()
			asImage := b.Have(
				"parametrize the fibre by the row indices",
				"{e:prod(num,num) | e∈D ∧ fst(e)=u} = image(λi:num. (u,i),T(u))",
				By(pairsDef, inS, At(fibre, S, T, D, u)))
			set := b.TermAs[Set[Nat]]("T(u)")
			fun := b.TermAs[Fun[Nat, dart]]("λi:num. (u,i)")
			b.Show(
				"read the square sum through the injective parametrization",
				asImage.Rw(),
				By(
					pairs.PairInjectiveRight.At(u, set),
					real_sum.Image.At(set, fun, b.TermAs[dartValues]("λe:prod(num,num). t(e)*t(e)")),
					functions.ComposeApply))
		}))
	squares := a.TermAs[dartValues]("λe:prod(num,num). t(e)*t(e)")
	slots := a.TermAs[Fun[Nat, Real]]("λu:num. Σ_{i∈T(u)} t((u,i))*t((u,i))")
	areas := a.TermAs[Fun[Nat, Real]](
		"λu:num. port_area(d(u),λi:num. F(t,0,(u,r(u,i))),λi:num. F(t,1,(u,r(u,i))))")
	byCentre := a.TermAs[Fun[Nat, Real]]("λu:num. Σ_{e∈{e:prod(num,num) | e∈D ∧ fst(e)=u}} t(e)*t(e)")
	a.Show(
		"regroup all slot squares by their centre",
		areaDef.Rw(),
		By(
			finiteD,
			image,
			rowAreas,
			fibreSums,
			real_sum.Regroup.At(D, a.TermAs[Fun[dart, Nat]]("λe:prod(num,num). fst(e)"), squares, S),
			real_sum.Congruence.At(S, areas, slots),
			real_sum.Congruence.At(S, byCentre, slots)))
}

func slotRedRowArea(
	a *Argument, D *Expr[dartSet], u *Expr[Nat], t *Expr[dartValues],
	inS, red, slotsDef, pairsDef, inSlot, redFlow Fact,
	even, mask *GoalStackNode,
) {
	x, xDef := a.LetAs[Fun[Nat, Real]]("x", "λi:num. F(t,0,(u,r(u,i)))")
	y, yDef := a.LetAs[Fun[Nat, Real]]("y", "λi:num. F(t,1,(u,r(u,i)))")
	z, zDef := a.LetAs[Fun[Nat, Real]]("z", "λi:num. COND((u,i)∈D,t((u,i)),&0)")
	m, mDef := a.LetAs[Nat]("m", "div(d(u),2)")
	n := a.TermAs[Nat]("d(u)")
	zero, one, two := a.TermAs[Nat]("0"), a.TermAs[Nat]("1"), a.TermAs[Nat]("2")
	parity := a.Have(
		"the row consists of pairs and possibly one final position",
		"d(u)=2*m ∨ d(u)=2*m+1",
		ByArith(mDef, nat_div_mod.Division.At(n, two)))
	coordinates := a.Have(
		"the complete pairs have the two axis coordinates",
		"∀i:num. i<m ⇒ x(2*i)=z(i) ∧ y(2*i)=&0 ∧ x(2*i+1)=&0 ∧ y(2*i+1)=z(i)",
		Derive(func(b *Argument) {
			i := b.FixAs[Nat]("i")
			inRange := b.Assume()
			inside := b.Have(
				"both positions are below the row length",
				"2*i+0<d(u) ∧ 2*i+1<d(u)",
				ByArith(inRange, parity))
			b.Show(
				"read each of the four coordinate values",
				ByArith(
					inside,
					inS,
					red,
					xDef,
					yDef,
					zDef,
					nat_arith.AddZero.At(b.TermAs[Nat]("2*i")),
					redFlow.At(u, i, zero, zero),
					redFlow.At(u, i, zero, one),
					redFlow.At(u, i, one, zero),
					redFlow.At(u, i, one, one)))
		}))
	pairedArea := a.Have(
		"the red row area is the sum of its masked slot squares",
		"port_area(d(u),x,y) = Σ_{i<m} z(i)*z(i)",
		Derive(func(b *Argument) {
			b.Cases(b.TermAs[Bool]("d(u)=2*m"))
			b.When(
				"the row ends with a complete pair",
				func(c *Argument, complete Fact) {
					c.Show(
						"sum the squares in the complete pairs",
						By(complete, coordinates, At(even, m, x, y, z)))
				})
			b.Otherwise(
				"one final position remains",
				func(c *Argument, remainder Fact) {
					odd := c.Have(
						"the extra position follows the pairs",
						"d(u)=2*m+1",
						By(remainder, parity))
					inactive := c.Have(
						"the extra position cannot form another selected pair",
						"(u,m)∉D",
						ByArith(odd, inSlot.At(c.TermAs[dart]("(u,m)")), pairs.Fst.At(u, m), pairs.Snd.At(u, m)))
					tail := c.Have(
						"both coordinates vanish in the final position",
						"x(2*m)=&0 ∧ y(2*m)=&0",
						ByArith(
							odd,
							inactive,
							inS,
							red,
							xDef,
							yDef,
							nat_arith.AddZero.At(c.TermAs[Nat]("2*m")),
							redFlow.At(u, m, zero, zero),
							redFlow.At(u, m, zero, one)))
					c.Show(
						"drop the zero final position and sum the complete pairs",
						ByArith(
							odd,
							coordinates,
							tail,
							At(even, m, x, y, z),
							port_map.PortAreaSucc.At(c.TermAs[Nat]("2*m"), x, y),
							nat_arith.Add1.At(c.TermAs[Nat]("2*m"))))
				})
		}))
	subset := a.Have(
		"every selected slot is a complete pair",
		"T(u) ⊆ {i:num | i<m}",
		slotsDef.Rw(),
		Simp(Fwd(set_basic.SubsetDef)),
		Derive(func(b *Argument) {
			b.FixAs[Nat]("i")
			selected := b.Assume()
			b.Show(
				"the second position fits below the row length",
				ByArith(selected, parity))
		}))
	masked := a.Have(
		"the masked weights keep exactly the selected row slots",
		"∀i:num. z(i)=COND(i∈T(u),t((u,i)),&0)",
		Derive(func(b *Argument) {
			i := b.FixAs[Nat]("i")
			b.Show(
				"a slot with this centre belongs to its row index set",
				Simp(Fwd(zDef), Fwd(pairsDef)),
				BySets(inS, pairs.Fst.At(u, i), pairs.Snd.At(u, i)))
		}))
	a.Show(
		"remove the zero weights from unselected pairs",
		By(
			pairedArea,
			subset,
			masked,
			xDef,
			yDef,
			At(mask, a.TermAs[Set[Nat]]("T(u)"), a.TermAs[Set[Nat]]("{i:num | i<m}"),
				a.TermAs[Fun[Nat, Real]]("λi:num. t((u,i))"), z)))
}

func slotBoundProof(ctx *Script, headline string) *GoalStackNode {
	prefix := slotPrefixArea(ctx)
	interleaved := slotPairSums(ctx)
	even := slotEvenArea(ctx, prefix, interleaved)
	zeroWedge := slotZeroWedge(ctx)
	fibre := slotFibre(ctx)
	delta := slotDeltaSum(ctx)
	mask := slotMaskedSquares(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		S *Expr[Set[Nat]],
		A *Expr[dartSet],
		k *Expr[Nat],
		r *Expr[Fun2[Nat, Nat, Nat]],
		c *Arrow[Nat, Nat],
		finiteS, finiteA, rows Fact,
	) {
		_, degreeDef := a.LetAs[Fun[Nat, Nat]]("d", "λu:num. card(port_neighbours(A,u))")
		T, slotsDef := a.LetAs[Fun[Nat, Set[Nat]]]("T",
			"λu:num. {i:num | 2*i+1<d(u) ∧ c(u)=0 ∧ c(r(u,2*i))=1 ∧ c(r(u,2*i+1))=2}")
		D, pairsDef := a.LetAs[dartSet]("D", "«slot pairs»(S,T)")
		finiteT := a.Have(
			"each selected slot set is contained in a finite degree interval",
			"∀u:num. u∈S ⇒ finite(T(u))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("u")
				b.Assume()
				subset := b.Have(
					"the slot index itself lies below the degree",
					"T(u) ⊆ {i:num | i<d(u)}",
					slotsDef.Rw(),
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						selected := c.Assume()
						c.Show(
							"the slot fits only below the end of the row",
							ByArith(selected))
					}))
				b.Show(
					"apply finiteness of the natural interval",
					By(
						subset,
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("d(u)")),
						finite_set.FiniteSubset.At(b.TermAs[Set[Nat]]("T(u)"), b.TermAs[Set[Nat]]("{i:num | i<d(u)}"))))
			}))
		dependent := a.Have(
			"the slot pairs are the slot sets laid over their centres",
			"D = {(u, i) | u:num, i:num | u ∈ S ∧ i ∈ T(u)}",
			pairsDef.Rw(),
			Simp(Fwd(set_basic.Extension)),
			BySets(pairs.Fst, pairs.Snd, pairs.PairEta))
		size := a.Have(
			"the pairs form a finite set with the given slot count",
			"finite(D) ∧ card(D)=(Σ_{u∈S} card(T(u)))",
			dependent.Rw(),
			By(
				finiteS,
				finiteT,
				finite_set.FiniteProductDependent.At(a.TermAs[Fun2[Nat, Nat, dart]]("λu i:num. (u, i)"), S, T),
				nat_sum.CardProductDependent.At(S, T)))
		sizeParts := a.Conjuncts(
			size,
			"the selected pair set is finite",
			"the row counts sum to the number of pairs")
		finiteD, countD := sizeParts[0], sizeParts[1]
		_, endpointDef := a.LetAs[Fun2[Nat, dart, dart]]("g", "«endpoints»(r)")
		_, signedDef := a.LetAs[slotSigned]("H", "«signed coefficient»(g)")
		_, flowDef := a.LetAs[slotLift]("F", "«slot flow»(D,H)")
		_, areaDef := a.LetAs[Fun[dartValues, Real]]("L", "«quotient area»(S,d,r,F)")
		kernelVector := a.Have(
			"exceeding the measurement budget gives a nonzero assignment of zero total area",
			Statement{
				Hypotheses: []string{"2*card(S)+k<card(D)"},
				Conclusion: "∃t:(prod(num,num) → real). (∃e:prod(num,num). e∈D ∧ t(e)≠&0) ∧ L(t)=&0",
			},
			Derive(func(b *Argument) {
				slotMeasuredZero(
					b,
					S,
					A,
					D,
					k,
					r,
					finiteS,
					finiteA,
					finiteD,
					rows,
					degreeDef,
					signedDef,
					flowDef,
					areaDef)
			}))
		squares := a.Have(
			"the total area is the sum of all the slot squares",
			"∀t:(prod(num,num) → real). L(t) = Σ_{e∈D} t(e)*t(e)",
			Derive(func(b *Argument) {
				slotSquaredArea(b, S, A, D, T, r, k, finiteD, rows, degreeDef, slotsDef, pairsDef, endpointDef,
					signedDef, flowDef, areaDef, fibre, delta, even, zeroWedge, mask)
			}))
		a.Show(
			"the measurements bound the number of selected slots",
			Derive(func(b *Argument) {
				excess := b.Assuming(
					b.TermAs[Bool]("2*card(S)+k<card(D)"),
					"the bound already holds when the slot count fits the budget",
					Given(func(c *Argument, within Fact) {
						c.Show(
							"replace the finite pair count by the row sum",
							ByArith(within, countD))
					}))
				t, chosen := b.ObtainAs[dartValues](
					"take the zero-area assignment from the excess of slots",
					"∃t:(prod(num,num) → real). (∃e:prod(num,num). e∈D ∧ t(e)≠&0) ∧ L(t)=&0",
					By(excess, kernelVector))
				chosenParts := b.Conjuncts(
					chosen,
					"some weight is nonzero",
					"the total area vanishes")
				nonzero, vanishes := chosenParts[0], chosenParts[1]
				e, active := b.UnpackAs[dart](nonzero, "e")
				nonnegative := b.Have(
					"each weight has a nonnegative square",
					"∀q:prod(num,num). q∈D ⇒ &0≤t(q)*t(q)",
					Derive(func(c *Argument) {
						c.FixAs[dart]("q")
						c.Assume()
						c.Show(
							"a real square is nonnegative",
							By(real_order_ring.SquareNonneg.At(c.TermAs[Real]("t(q)"))))
					}))
				b.Show(
					"a nonzero square contradicts the zero sum of nonnegative squares",
					By(
						active,
						vanishes,
						finiteD,
						nonnegative,
						squares.At(t),
						real_sum.NonnegEqZero.At(D, b.TermAs[dartValues]("λq:prod(num,num). t(q)*t(q)"), e),
						real_ring.MulEqZero.At(b.TermAs[Real]("t(e)"), b.TermAs[Real]("t(e)"))))
			}))
	})
}
