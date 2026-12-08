package vec_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// FirstOrderedPartialJacobian — the ordered partial of order one of the i-th
// coordinate along a word starting with an active column j is the Jacobian
// entry (i, j): order one is the partial along the word's first letter.
var FirstOrderedPartialJacobian = firstOrderedPartialJacobianThm{family.Add(registry.ProofEntry{
	Name: "FirstOrderedPartialJacobian",
	Key:  "prop_ef95c4af606d6f7e",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀F:((num → real) → num → real). ∀i j:num. ∀w:(num → num). ∀x:(num → real).",
		Hypotheses: []string{
			"i < m",
			"j < n",
			"w(0) = j",
		},
		Conclusion: "ordered_partial_derivative(λz:(num → real). F(z, i), 1, w, x) = " +
			"vec_jacobian_matrix⟨n, m⟩(F, x, i, j)",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		F *Arrow2[Fun[Nat, Real], Nat, Real],
		i, j *Expr[Nat],
		w *Arrow[Nat, Nat],
		x *Arrow[Nat, Real],
		activeRow, activeColumn, direction Fact,
	) {
		a.Show(
			"order one is the partial of the coordinate function along w(0) = j, the active Jacobian entry",
			Simp(
				Fwd(nat_arith.OneIsSucZero),
				Fwd(vec_smooth.OrderedPartialDerivativeDef),
				Fwd(direction),
				Fwd(vec_smooth.JacobianMatrixDef)),
			By(activeRow, activeColumn))
	}),
})}

// FirstOrderVanishingIffJacobianZero — the ordered partials of order one
// vanish at x exactly when the active Jacobian entries at x do: each is the
// entry of its word's first letter, and each entry is that of a constant word.
var FirstOrderVanishingIffJacobianZero = firstOrderVanishingIffJacobianZeroThm{family.Add(registry.ProofEntry{
	Name: "FirstOrderVanishingIffJacobianZero",
	Key:  "prop_3f03de883516bb0e",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀F:((num → real) → num → real). ∀x:(num → real).",
		Conclusion: "«vanishes»(n, m, F, 1, x) ⇔ " +
			"∀i j:num. i < m ∧ j < n ⇒ vec_jacobian_matrix⟨n, m⟩(F, x, i, j) = &0",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		F *VecFun[Real, DimN, DimM],
		x *Vec[Real, DimN],
	) {
		a.Do(SplitIff(
			Forward(
				"each active entry is the order-one partial for its column",
				Given(func(b *Argument, vanishing Fact) {
					i := b.FixAs[Nat]()
					j := b.FixAs[Nat]()
					active := b.Assume()
					w := b.TermAs[Fun[Nat, Nat]]("λk:num. j")
					one := b.TermAs[Nat]("1")
					zero := b.Have(
						"the order-one partial vanishes along this constant word",
						"ordered_partial_derivative(λz:(num → real). F(z, i), 1, λk:num. j, x) = &0",
						ByArith(vanishing.At(i, one, w), active, nat_order.LessEqRefl))
					b.Do(By(FirstOrderedPartialJacobian.At(F, i, j, w, x), zero, active))
				})),
			Backward(
				"every admissible positive depth up to one gives an active entry",
				Given(func(b *Argument, zeroJacobian Fact) {
					i := b.FixAs[Nat]()
					b.FixAs[Nat]()
					w := b.FixAs[Fun[Nat, Nat]]()
					admissible := b.Assume()
					one := b.Have(
						"the depth is one and its first direction is active",
						"h = 1 ∧ w(0) < n",
						ByArith(admissible, nat_arith.OneIsSucZero))
					j := b.TermAs[Nat]("w(0)")
					b.Do(
						Simp(Fwd(one)),
						By(FirstOrderedPartialJacobian.At(F, i, j, w, x), zeroJacobian.At(i, j), one, admissible))
				})),
		))
	}),
})}

// OrderedPartialVanishingJacobianZero — where the ordered partials of every
// positive order up to k vanish, the whole zero-padded Jacobian vanishes: the
// orders include one, whose partials are the active entries.
var OrderedPartialVanishingJacobianZero = orderedPartialVanishingJacobianZeroThm{family.Add(registry.ProofEntry{
	Name: "OrderedPartialVanishingJacobianZero",
	Key:  "prop_95cafef5eb2d965f",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. ∀F:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"0 < k",
			"«vanishes»(n, m, F, k, x)",
		},
		Conclusion: "vec_jacobian_matrix⟨n, m⟩(F, x) = λi:num. λj:num. &0",
	}, func(
		a *Argument,
		n, m, k *Expr[Nat],
		F *VecFun[Real, DimN, DimM],
		x *Vec[Real, DimN],
		positive, vanishing Fact,
	) {
		first := a.Have(
			"the vanishing orders include one",
			"«vanishes»(n, m, F, 1, x)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				h := b.FixAs[Nat]()
				w := b.FixAs[Fun[Nat, Nat]]()
				admissible := b.Assume()
				b.Do(ByArith(vanishing.At(i, h, w), positive, admissible, nat_order.OneLessEqIffPos))
			}))
		activeZero := a.Have(
			"every active Jacobian entry vanishes",
			"∀i j:num. i < m ∧ j < n ⇒ vec_jacobian_matrix⟨n, m⟩(F, x, i, j) = &0",
			By(first, FirstOrderVanishingIffJacobianZero.At(F, x)))
		a.Do(Funext())
		i := a.FixAs[Nat]("i")
		j := a.FixAs[Nat]("j")
		a.Cases(a.TermAs[Bool]("i < m ∧ j < n"))
		a.When(
			"entries in the active block vanish by first-order vanishing",
			func(a *Argument, active Fact) {
				a.Do(By(activeZero.At(i, j), active))
			})
		a.Otherwise(
			"the Jacobian definition pads the remaining entries with zero",
			func(a *Argument, inactive Fact) {
				a.Do(Simp(Fwd(vec_smooth.JacobianMatrixDef)), By(inactive))
			})
	}),
})}

// OrderedPartialStratumWitness — where the ordered partials of the coordinates
// of F vanish at x through order k but not through order k + 1, an ordered
// partial g of order k vanishes wherever those through order k do, is smooth
// on U, and has a nonzero first partial at x: g is the order-k partial whose
// successor along its word is nonzero at x.
var OrderedPartialStratumWitness = orderedPartialStratumWitnessThm{family.Add(registry.ProofEntry{
	Name: "OrderedPartialStratumWitness",
	Key:  "prop_c1f6c28bb2a5360d",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. ∀U:set(num → real). ∀F:((num → real) → num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"0 < k",
			"∀i:num. i < m ⇒ vec_smooth_on⟨n⟩(U, λz:(num → real). F(z, i))",
			"«vanishes»(n, m, F, k, x)",
			"¬«vanishes»(n, m, F, suc(k), x)",
		},
		Conclusion: "∃j:num. ∃g:((num → real) → real). " +
			"    j < n ∧ " +
			"    vec_smooth_on⟨n⟩(U, g) ∧ " +
			"    partial_derivative(g, j, x) ≠ &0 ∧ " +
			"    (∀z:(num → real). «vanishes»(n, m, F, k, z) ⇒ g(z) = &0)",
	}, func(
		a *Argument,
		n, m, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		F *Arrow2[Fun[Nat, Real], Nat, Real],
		x *Arrow[Nat, Real],
		positive, coordinates, previous, higher Fact,
	) {
		i, h, w, nonzero := a.Obtain3As[Nat, Nat, Fun[Nat, Nat]](
			"choose an admissible derivative that is nonzero at x",
			"∃i h:num. ∃w:(num → num). "+
				"    i < m ∧ "+
				"    0 < h ∧ "+
				"    h ≤ suc(k) ∧ "+
				"    (∀j:num. j < h ⇒ w(j) < n) ∧ "+
				"    ordered_partial_derivative(λz:(num → real). F(z, i), h, w, x) ≠ &0",
			By(higher))
		bounds := a.Conjuncts(
			nonzero,
			"the target index is in range",
			"the order is positive",
			"the order is at most the successor",
			"each derivative direction is in range",
			"the chosen derivative is nonzero")
		above := a.Have(
			"the previous vanishing condition rules out order at most k",
			"¬(h ≤ k)",
			By(bounds[0], bounds[1], bounds[3], bounds[4], previous.At(i, h, w)))
		last := a.Have(
			"the order is exactly the successor of k",
			"h = suc(k)",
			ByArith(bounds[2], above))
		beforeLast := a.Have(
			"the last derivative direction occurs at index k",
			"k < h",
			ByArith(last))
		jInRange := a.Have(
			"the last derivative direction is in range",
			"w(k) < n",
			By(beforeLast, bounds[3].At(k)))
		prefix := a.Have(
			"the preceding derivative uses admissible directions",
			"∀j:num. j < k ⇒ w(j) < n",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]()
				below := b.Assume()
				ahead := b.Have(
					"every preceding index occurs in the longer list",
					"j < h",
					ByArith(below, beforeLast))
				b.Do(By(ahead, bounds[3].At(j)))
			}))
		g := a.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). F(z, i)")
		smoothPartials := a.Conjuncts(
			vec_smooth.OrderedPartialTower.At(n, U, g),
			"only the first k letters enter the ordered partials of the i-th coordinate",
			"along letters below n they are smooth, the coordinate being smooth")[1]
		smooth := a.Have(
			"the order-k partial is smooth, the i-th coordinate being smooth",
			"vec_smooth_on⟨n⟩(U, ordered_partial_derivative(λz:(num → real). F(z, i), k, w))",
			By(bounds[0], coordinates.At(i), prefix, smoothPartials.At(k, w)))
		partialNonzero := a.Have(
			"its partial along the last letter w(k) is the chosen partial of order k + 1, nonzero at x",
			"partial_derivative(ordered_partial_derivative(λz:(num → real). F(z, i), k, w), w(k), x) ≠ &0",
			By(Normalized, last, bounds[4], vec_smooth.OrderedPartialDerivativeDef))
		vanishes := a.Have(
			"the order-k partial vanishes wherever the ordered partials through order k do",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"«vanishes»(n, m, F, k, y)",
				},
				Conclusion: "ordered_partial_derivative(λz:(num → real). F(z, i), k, w, y) = &0",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]()
				vanishing := b.Assume()
				reflexive := b.Have(
					"k is among the orders through k",
					"k ≤ k",
					ByArith())
				b.Do(By(bounds[0], positive, reflexive, prefix, vanishing.At(i, k, w)))
			}))
		a.Take(a.TermAs[Nat]("w(k)"))
		a.Take(
			a.TermAs[Fun[Fun[Nat, Real], Real]]("ordered_partial_derivative(λz:(num → real). F(z, i), k, w)"))
		a.Show(
			"the order-k partial has the required derivative and vanishing",
			By(jInRange, smooth, partialNonzero, vanishes))
	}),
})}
