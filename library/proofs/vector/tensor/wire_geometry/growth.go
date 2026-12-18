package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/fock_space"
	"github.com/euc-ai/xugo/library/registry"
)

// LogSqrtSlack — for every rate e > 0 there is a threshold past which each n has
// a number m with (an + 1)^d ≤ 2^m and a number k with 2cn ≤ k², while m(m + k)
// stays below en: m grows like the logarithm of n and k like its square root. With
// j the integer square root of n and i the binary length of j, m = (a + 2i + 2)·d
// and k = (K + 1)(j + 1) for a whole number K ≥ 2c; once 2^i overtakes the linear
// (T + 1)(a + 2)(i + 1), the bound m(m + k) ≤ (d² + 2d(K + 1))·n/(T + 1) is below en.
var LogSqrtSlack = logSqrtSlackThm{family.Add(registry.ProofEntry{
	Name: "LogSqrtSlack",
	Key:  "prop_d144e7d8718e0540",
	Build: family.Theorem(Statement{
		Binders:    "∀c e:real. ∀a d:num.",
		Hypotheses: []string{"&0 < e"},
		Conclusion: "∃N:num. ∀n:num. " +
			"    N ≤ n ⇒ ∃m k:num. (a * n + 1) ^ d ≤ 2 ^ m ∧ &2 * c * &n ≤ &(k * k) ∧ &(m * (m + k)) ≤ e * &n",
	}, func(arg *Argument, c, e *Expr[Real], a, d *Expr[Nat], positive Fact) {
		_, aboveTwiceC := arg.UnpackAs[Nat](
			At(real_archimedean.ExistsNumAbove, arg.TermAs[Real]("&2 * c")), "K")
		T, aboveRatio := arg.UnpackAs[Nat](
			At(real_archimedean.ExistsNumAbove, arg.TermAs[Real]("&(d * d + 2 * d * (K + 1)) / e")), "T")
		I, doubling := arg.UnpackAs[Nat](
			At(nat_order.PowTwoOvertakesLinear, arg.TermAs[Nat]("(T + 1) * (a + 2)")), "I")
		arg.Take(arg.TermAs[Nat]("2 ^ I * 2 ^ I"))
		n := arg.FixAs[Nat]("n")
		large := arg.Assume()
		j, root := arg.UnpackAs[Nat](At(nat_order.SquareBracket, n), "j")
		square := arg.Conjuncts(
			root,
			"j² is at most n",
			"n lies below (j + 1)²")
		power := arg.TermAs[Nat]("2 ^ I")
		past := arg.Have(
			"j is at least 2^I, since n ≥ 2^I · 2^I",
			"2 ^ I ≤ j",
			ByArith(
				square[1],
				large,
				At(nat_order.LessEqMul2, arg.TermAs[Nat]("j + 1"), power, arg.TermAs[Nat]("j + 1"), power)))
		i, length := arg.ObtainAs[Nat](
			"the binary length i of j",
			"∃i:num. 2 ^ i ≤ j ∧ j < 2 ^ (i + 1)",
			ByArith(past, At(nat_order.PowerBracket, arg.TermAs[Nat]("2"), j)),
			Named("i"))
		bits := arg.Conjuncts(
			length,
			"2^i is at most j",
			"j lies below 2^(i + 1)")
		late := arg.Have(
			"i is past I, since 2^I ≤ j < 2^(i + 1)",
			"I ≤ i",
			ByArith(
				bits[1],
				past,
				At(nat_order.LessThanPow, arg.TermAs[Nat]("2"), I, arg.TermAs[Nat]("i + 1"))))
		_, bitBound := arg.LetAs[Nat]("L", "a + (i + 1) + (i + 1)")
		short := arg.Have(
			"(T + 1)L ≤ (T + 1)(a + 2)(i + 1) ≤ 2^i ≤ j",
			"(T + 1) * L ≤ j",
			ByArith(doubling.At(i), late, bits[0], bitBound))
		top := arg.TermAs[Nat]("2 ^ (i + 1)")
		below := arg.Have(
			"n lies below (j + 1)² ≤ 2^(i + 1) · 2^(i + 1)",
			"n ≤ 2 ^ (i + 1) * 2 ^ (i + 1)",
			ByArith(
				bits[1],
				square[1],
				At(nat_order.LessEqMul2, arg.TermAs[Nat]("j + 1"), top, arg.TermAs[Nat]("j + 1"), top)))
		exponent := arg.Have(
			"2^L = 2^a · 2^(i + 1) · 2^(i + 1)",
			"2 ^ L = 2 ^ a * (2 ^ (i + 1) * 2 ^ (i + 1))",
			By(
				bitBound,
				At(
					nat_arith.PowAdd, arg.TermAs[Nat]("2"), arg.TermAs[Nat]("a + (i + 1)"), arg.TermAs[Nat]("i + 1")),
				At(nat_arith.PowAdd, arg.TermAs[Nat]("2"), a, arg.TermAs[Nat]("i + 1")),
				nat_arith.MulAssoc))
		bitsOfN := arg.Have(
			"an + 1 ≤ (a + 1)n ≤ 2^a · 2^(i + 1) · 2^(i + 1) = 2^L",
			"a * n + 1 ≤ 2 ^ L",
			ByArith(
				large,
				arg.Have(
					"(a + 1)n ≤ 2^a · 2^(i + 1) · 2^(i + 1), as a + 1 ≤ 2^a",
					"(a + 1) * n ≤ 2 ^ L",
					ByArith(
						below,
						exponent,
						arg.Have(
							"a + 1 ≤ 2^a",
							"a + 1 ≤ 2 ^ a",
							ByArith(At(nat_order.LessThanPowTwoSelf, a)))))))
		arg.Take(arg.TermAs[Nat]("L * d"))
		arg.Take(arg.TermAs[Nat]("(K + 1) * (j + 1)"))
		powers := arg.Have(
			"(an + 1)^d ≤ (2^L)^d = 2^(Ld)",
			"(a * n + 1) ^ d ≤ 2 ^ (L * d)",
			By(
				bitsOfN,
				At(
					nat_order.PowBaseMonotone,
					arg.TermAs[Nat]("a * n + 1"),
					arg.TermAs[Nat]("2 ^ L"),
					d),
				At(nat_arith.PowPow, arg.TermAs[Nat]("2"), arg.TermAs[Nat]("L"), d)))
		wide := arg.Have(
			"2cn ≤ Kn ≤ (K + 1)n ≤ (K + 1)²(j + 1)²",
			"&2 * c * &n ≤ &((K + 1) * (j + 1) * ((K + 1) * (j + 1)))",
			ByArith(
				arg.Have(
					"n < (j + 1)², scaled by K + 1 and once more",
					"(K + 1) * n ≤ (K + 1) * (j + 1) * ((K + 1) * (j + 1))",
					ByArith(square[1])),
				arg.Have(
					"2c ≤ K, scaled by n",
					"&2 * c * &n ≤ &K * &n",
					ByArith(aboveTwiceC))))
		row := arg.Have(
			"Ld + (K + 1)(j + 1) ≤ (d + 2(K + 1))j, as L ≤ j and j ≥ 1",
			"L * d + (K + 1) * (j + 1) ≤ (d + 2 * (K + 1)) * j",
			ByArith(
				arg.Have(
					"L is at most j",
					"L ≤ j",
					ByArith(short)),
				arg.Have(
					"j is at least 1",
					"1 ≤ j",
					ByArith(past))))
		scaled := arg.Have(
			"(T + 1)·m(m + k) ≤ j · d · (m + k) ≤ (d² + 2d(K + 1))j² ≤ (d² + 2d(K + 1))n",
			"(T + 1) * (L * d * (L * d + (K + 1) * (j + 1))) ≤ (d * d + 2 * d * (K + 1)) * n",
			ByArith(
				square[0],
				row,
				arg.Have(
					"(T + 1)L ≤ j, scaled by d(m + k)",
					"(T + 1) * (L * d * (L * d + (K + 1) * (j + 1))) ≤ j * d * (L * d + (K + 1) * (j + 1))",
					ByArith(short))))
		rate := arg.Have(
			"(d² + 2d(K + 1)) ≤ eT, scaled by n",
			"&(d * d + 2 * d * (K + 1)) * &n ≤ e * &T * &n",
			ByArith(
				arg.Have(
					"d² + 2d(K + 1) ≤ eT, clearing e > 0",
					"&(d * d + 2 * d * (K + 1)) ≤ e * &T",
					ByArith(aboveRatio, positive))))
		_, product := arg.LetAs[Nat](
			"X", "L * d * (L * d + (K + 1) * (j + 1))")
		slack := arg.Have(
			"so X = m(m + k) ≤ (d² + 2d(K + 1))n/(T + 1) ≤ en",
			"&X ≤ e * &n",
			ByArith(scaled, rate, positive, At(real_order_ring.NumNonneg, T)))
		arg.Show(
			"m = Ld and k = (K + 1)(j + 1) meet the three bounds",
			By(powers, wide, slack, product))
	}),
})}

// OccupationShift — when every state of energy at most H has at most k levels, raising
// the energy by m(m + k) multiplies the number of states at least by 2^m. A pattern W
// of the first m levels and a state Z of energy at most H give the state W ∪ (Z + m):
// W carries at most m·m, and shifting Z up by m adds m to each of its at most k levels,
// so the new state has energy at most H + m(m + k). The pair is read back from it, the
// part below m being W and the rest Z + m, so the 2^m · D(H) pairs give as many states.
var OccupationShift = occupationShiftThm{family.Add(registry.ProofEntry{
	Name: "OccupationShift",
	Key:  "prop_cecf8d8eab6eb74c",
	Build: family.Sections(Statement{
		Binders:    "∀m k:num. ∀H:real.",
		Hypotheses: []string{"∀S:set(num). S ∈ occupation_states(H) ⇒ card(S) ≤ k"},
		Conclusion: "2 ^ m * occupation_count(H) ≤ occupation_count(H + &(m * (m + k)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		shiftEnergy := ctx.Lemma(Statement{
			Binders:    "∀m:num. ∀W Z:set(num).",
			Hypotheses: []string{"W ⊆ {i:num | i < m}", "finite(Z)"},
			Conclusion: "Σ_{i∈W ∪ image(λj:num. j + m, Z)} (&i + &1 / &2) ≤ " +
				"&(m * m) + Σ_{i∈Z} (&i + &1 / &2) + &m * &card(Z)",
		}, func(a *Argument, m *Expr[Nat], W, Z *Expr[Set[Nat]], low, finite Fact) {
			segment := a.TermAs[Set[Nat]]("{i:num | i < m}")
			shift := a.TermAs[Fun[Nat, Nat]]("λj:num. j + m")
			energy := a.TermAs[Fun[Nat, Real]]("λi:num. &i + &1 / &2")
			level := a.TermAs[Real]("&m")
			finiteW := a.Have(
				"W is finite, a set of levels below m",
				"finite(W)",
				By(low, At(num_segment.FiniteBelowStrict, m), At(finite_set.FiniteSubset, W, segment)))
			apart := a.Have(
				"the shifted levels lie at m or above, apart from W",
				"disjoint(W, image(λj:num. j + m, Z))",
				BySets(
					low,
					a.Have(
						"no shifted level lies below m",
						"∀x:num. ¬(x + m < m)",
						ByArith())))
			split := a.Have(
				"the energy splits over W and the shifted Z, which is Z read one-to-one through the shift",
				"Σ_{i∈W ∪ image(λj:num. j + m, Z)} (&i + &1 / &2) = "+
					"Σ_{i∈W} (&i + &1 / &2) + Σ_{j∈Z} (&(j + m) + &1 / &2)",
				By(
					finiteW,
					finite,
					apart,
					a.Have(
						"the shift is one-to-one",
						"injective_on(Z, λj:num. j + m)",
						ByArith(At(functions.InjectiveOnDef, Z, shift))),
					At(finite_set.FiniteImage, shift, Z),
					At(real_sum.Union, W, a.TermAs[Set[Nat]]("image(λj:num. j + m, Z)"), energy),
					At(real_sum.Image, Z, shift, energy),
					functions.ComposeApply))
			raised := a.Have(
				"each shifted level carries m more",
				"Σ_{j∈Z} (&(j + m) + &1 / &2) = Σ_{i∈Z} (&i + &1 / &2) + &card(Z) * &m",
				ByArith(
					finite,
					At(real_sum.Add, energy, a.TermAs[Fun[Nat, Real]]("λi:num. &m"), Z),
					At(real_sum.Const, Z, level),
					At(
						real_sum.CongruenceEverywhere,
						Z,
						a.TermAs[Fun[Nat, Real]]("λj:num. &(j + m) + &1 / &2"),
						a.TermAs[Fun[Nat, Real]]("λi:num. &i + &1 / &2 + &m"))))
			each := a.Have(
				"a level of W lies below m, so it carries less than m",
				"∀i:num. i ∈ W ⇒ &i + &1 / &2 ≤ &m",
				Derive(func(d *Argument) {
					d.FixAs[Nat]("i")
					in := d.Assume()
					d.Show(
						"as i < m",
						ByArith(d.Have(
							"i lies below m",
							"i < m",
							BySets(in, low))))
				}))
			lowPart := a.Have(
				"so W carries at most card(W) · m",
				"Σ_{i∈W} (&i + &1 / &2) ≤ &card(W) * &m",
				ByArith(
					finiteW,
					each,
					At(real_sum.Const, W, level),
					At(real_sum.Monotone, W, energy, a.TermAs[Fun[Nat, Real]]("λi:num. &m"))))
			few := a.Have(
				"W has at most m levels",
				"card(W) ≤ m",
				By(
					low,
					At(num_segment.FiniteBelowStrict, m),
					At(num_segment.CardBelowStrict, m),
					At(cardinality.CardSubset, W, segment)))
			a.Show(
				"so the energy is at most m · m, the energy of Z, and m for each level of Z",
				ByArith(few, raised, split, lowPart, At(real_order_ring.NumNonneg, m)))
		})
		readBack := ctx.Lemma(Statement{
			Binders: "∀m:num. ∀V W Y Z:set(num).",
			Hypotheses: []string{
				"V ⊆ {i:num | i < m}",
				"W ⊆ {i:num | i < m}",
				"V ∪ image(λj:num. j + m, Y) = W ∪ image(λj:num. j + m, Z)",
			},
			Conclusion: "V = W ∧ Y = Z",
		}, func(a *Argument, m *Expr[Nat], V, W, Y, Z *Expr[Set[Nat]], lowV, lowW, same Fact) {
			a.Show(
				"below m the two sets are V and W, and at m and above the shifts of Y and Z",
				BySets(
					a.Have(
						"no shifted level lies below m",
						"∀x:num. ¬(x + m < m)",
						ByArith()),
					a.Have(
						"the shift by m is one-to-one",
						"∀x y:num. x + m = y + m ⇒ x = y",
						ByArith()),
					lowV,
					lowW,
					same))
		})
		return ctx.Theorem(headline, func(a *Argument, m, k *Expr[Nat], H *Expr[Real], few Fact) {
			segment := a.TermAs[Set[Nat]]("{i:num | i < m}")
			count := a.Have(
				"the patterns on the first m levels number 2^m",
				"card({W:set(num) | W ⊆ {i:num | i < m}}) = 2 ^ m",
				By(
					At(num_segment.FiniteBelowStrict, m),
					At(num_segment.CardBelowStrict, m),
					At(cardinality.CardPowerset, segment)))
			finitelyMany := a.Have(
				"and they are finitely many",
				"finite({W:set(num) | W ⊆ {i:num | i < m}})",
				By(At(num_segment.FiniteBelowStrict, m), At(finite_set.FinitePowerset, segment)))
			patterns, patternsDef := a.LetAs[Set[Set[Nat]]]("P", "{W:set(num) | W ⊆ {i:num | i < m}}")
			low := a.TermAs[Set[Set[Nat]]]("occupation_states(H)")
			high := a.TermAs[Set[Set[Nat]]]("occupation_states(H + &(m * (m + k)))")
			raisedH := a.TermAs[Real]("H + &(m * (m + k))")
			lowCount := a.Have(
				"the states of energy at most H are finitely many, D(H) of them",
				"finite(occupation_states(H)) ∧ card(occupation_states(H)) = occupation_count(H)",
				By(At(fock_space.OccupationFinite, H), At(OccupationCountDef, H)))
			highCount := a.Have(
				"and those of energy at most H + m(m + k) number D(H + m(m + k))",
				"finite(occupation_states(H + &(m * (m + k)))) ∧ "+
					"card(occupation_states(H + &(m * (m + k)))) = occupation_count(H + &(m * (m + k)))",
				By(At(fock_space.OccupationFinite, raisedH), At(OccupationCountDef, raisedH)))
			shift := a.TermAs[Fun[Prod[Set[Nat], Set[Nat]], Set[Nat]]](
				"λp:prod(set(num), set(num)). fst(p) ∪ image(λj:num. j + m, snd(p))")
			crossed := a.TermAs[Set[Prod[Set[Nat], Set[Nat]]]]("set_cross(P, occupation_states(H))")
			readable := a.Have(
				"a pair is read back from its state",
				Statement{
					Binders: "∀p q:prod(set(num), set(num)).",
					Hypotheses: []string{
						"p ∈ set_cross(P, occupation_states(H)) ∧ " +
							"q ∈ set_cross(P, occupation_states(H)) ∧ " +
							"fst(p) ∪ image(λj:num. j + m, snd(p)) = fst(q) ∪ image(λj:num. j + m, snd(q))",
					},
					Conclusion: "p = q",
				},
				Derive(func(d *Argument) {
					p := d.FixAs[Prod[Set[Nat], Set[Nat]]]("p")
					q := d.FixAs[Prod[Set[Nat], Set[Nat]]]("q")
					parts := d.Conjuncts(
						d.Assume(),
						"p is a pair of P × occupation_states(H)",
						"so is q",
						"their states agree")
					bounded := d.Have(
						"both patterns lie below m",
						"fst(p) ⊆ {i:num | i < m} ∧ fst(q) ⊆ {i:num | i < m}",
						BySets(patternsDef, parts[0], parts[1], set_product.InCrossProjections))
					d.Show(
						"so the patterns agree and the states of energy at most H agree, and with them the pairs",
						By(
							parts[2],
							bounded,
							At(
								readBack,
								m,
								d.TermAs[Set[Nat]]("fst(p)"),
								d.TermAs[Set[Nat]]("fst(q)"),
								d.TermAs[Set[Nat]]("snd(p)"),
								d.TermAs[Set[Nat]]("snd(q)")),
							At(pairs.PairEta, p),
							At(pairs.PairEta, q)))
				}))
			into := a.Have(
				"the state of a pair has energy at most H + m(m + k)",
				Statement{
					Binders:    "∀p:prod(set(num), set(num)).",
					Hypotheses: []string{"p ∈ set_cross(P, occupation_states(H))"},
					Conclusion: "fst(p) ∪ image(λj:num. j + m, snd(p)) ∈ occupation_states(H + &(m * (m + k)))",
				},
				Derive(func(d *Argument) {
					d.FixAs[Prod[Set[Nat], Set[Nat]]]("p")
					parts := d.Conjuncts(
						d.Have(
							"its pattern lies below m and its second part is a state of energy at most H",
							"fst(p) ⊆ {i:num | i < m} ∧ finite(snd(p)) ∧ Σ_{i∈snd(p)} (&i + &1 / &2) ≤ H",
							BySets(patternsDef, d.Assume(), set_product.InCrossProjections)),
						"the pattern lies below m",
						"the second part is finite",
						"its energy is at most H")
					first := d.TermAs[Set[Nat]]("fst(p)")
					second := d.TermAs[Set[Nat]]("snd(p)")
					energy := d.Have(
						"the state has energy at most m · m + H + m · k",
						"Σ_{i∈fst(p) ∪ image(λj:num. j + m, snd(p))} (&i + &1 / &2) ≤ H + &(m * (m + k))",
						ByArith(
							parts[0],
							parts[1],
							parts[2],
							few.At(second),
							At(shiftEnergy, m, first, second),
							At(real_order_ring.NumNonneg, m)))
					shiftLevels := d.TermAs[Fun[Nat, Nat]]("λj:num. j + m")
					finiteState := d.Have(
						"and it is finite",
						"finite(fst(p) ∪ image(λj:num. j + m, snd(p)))",
						By(
							parts[0],
							parts[1],
							At(num_segment.FiniteBelowStrict, m),
							At(finite_set.FiniteSubset, first, segment),
							At(finite_set.FiniteImage, shiftLevels, second),
							At(finite_set.FiniteUnion, first, d.TermAs[Set[Nat]]("image(λj:num. j + m, snd(p))"))))
					d.Show(
						"so it is one of the states of energy at most H + m(m + k)",
						BySets(finiteState, energy))
				}))
			image := a.TermAs[Set[Set[Nat]]](
				"image(λp:prod(set(num), set(num)). fst(p) ∪ image(λj:num. j + m, snd(p)), " +
					"    set_cross(P, occupation_states(H)))")
			a.Show(
				"so 2^m · D(H) pairs give as many states of energy at most H + m(m + k)",
				By(
					finitelyMany,
					count,
					lowCount,
					highCount,
					a.Have(
						"the map is one-to-one on the pairs",
						"injective_on(set_cross(P, occupation_states(H)), "+
							"    λp:prod(set(num), set(num)). fst(p) ∪ image(λj:num. j + m, snd(p)))",
						By(readable, At(functions.InjectiveOnDef, crossed, shift))),
					a.Have(
						"and lands among those states",
						"image(λp:prod(set(num), set(num)). fst(p) ∪ image(λj:num. j + m, snd(p)), "+
							"    set_cross(P, occupation_states(H))) ⊆ "+
							"occupation_states(H + &(m * (m + k)))",
						By(into, At(set_image.ImageSubsetIff, shift, crossed, high))),
					At(finite_set.FiniteProduct, patterns, low),
					At(cardinality.CardProduct, patterns, low),
					At(cardinality.CardImageInj, shift, crossed),
					At(cardinality.CardSubset, image, high)))
		})
	}),
})}

// OccupationGrowth — the number D(H) of states of energy at most H grows faster than
// any polynomial in n once the energy is raised by en: for every rate e > 0, past some
// threshold, (an + 1)^d · D(H) ≤ D(H + en) for every H ≤ cn. At such an n,
// LogSqrtSlack gives m and k with (an + 1)^d ≤ 2^m, 2cn ≤ k² and m(m + k) ≤ en; a
// state of energy at most H has at most k levels, since k levels weigh at least k² and
// the weight is twice the energy, so OccupationShift multiplies D(H) by 2^m within
// the raise m(m + k).
var OccupationGrowth = occupationGrowthThm{family.Add(registry.ProofEntry{
	Name: "OccupationGrowth",
	Key:  "prop_a4f98e2be5f5eaef",
	Build: family.Theorem(Statement{
		Binders:    "∀c e:real. ∀a d:num.",
		Hypotheses: []string{"&0 < e"},
		Conclusion: "∃N:num. ∀n:num. ∀H:real. " +
			"    N ≤ n ∧ H ≤ c * &n ⇒ (a * n + 1) ^ d * occupation_count(H) ≤ occupation_count(H + e * &n)",
	}, func(arg *Argument, c, e *Expr[Real], a, d *Expr[Nat], positive Fact) {
		N, slack := arg.UnpackAs[Nat](GroupPremises(positive, At(LogSqrtSlack, c, e, a, d)), "N")
		arg.Take(N)
		n := arg.FixAs[Nat]("n")
		H := arg.FixAs[Real]("H")
		given := arg.Conjuncts(
			arg.Assume(),
			"n is past N",
			"H is at most cn")
		m, k, chosen := arg.Unpack2As[Nat, Nat](GroupPremises(given[0], slack.At(n)), "m", "k")
		bounds := arg.Conjuncts(
			chosen,
			"(an + 1)^d is at most 2^m",
			"2cn is at most k²",
			"m(m + k) is at most en")
		few := arg.Have(
			"a state of energy at most H has at most k levels",
			"∀S:set(num). S ∈ occupation_states(H) ⇒ card(S) ≤ k",
			Derive(func(b *Argument) {
				S := b.FixAs[Set[Nat]]("S")
				held := b.Conjuncts(
					b.Assume(),
					"S is finite",
					"its energy is at most H")
				squares := b.Have(
					"card(S)² is at most its weight, twice its energy, so at most 2H ≤ 2cn ≤ k²",
					"card(S) * card(S) ≤ k * k",
					ByArith(
						held[0],
						held[1],
						given[1],
						bounds[1],
						At(fock_space.FockWeightSquare, S),
						At(fock_space.OccupationEnergy, S)))
				past := b.TermAs[Nat]("k + 1")
				count := b.TermAs[Nat]("card(S)")
				b.Show(
					"so card(S) ≤ k",
					ByArith(squares, At(nat_order.LessEqMul2, past, count, past, count)))
			}))
		arg.Show(
			"(an + 1)^d · D(H) ≤ 2^m · D(H) ≤ D(H + m(m + k)) ≤ D(H + en)",
			ByArith(
				bounds[0],
				bounds[2],
				few,
				At(OccupationShift, m, k, H),
				At(OccupationMonotone, arg.TermAs[Real]("H + &(m * (m + k))"), arg.TermAs[Real]("H + e * &n")),
				At(
					nat_order.LessEqMul2,
					arg.TermAs[Nat]("(a * n + 1) ^ d"),
					arg.TermAs[Nat]("2 ^ m"),
					arg.TermAs[Nat]("occupation_count(H)"),
					arg.TermAs[Nat]("occupation_count(H)"))))
	}),
})}

// OccupationMonotone — the number of states of energy at most H grows with H: the
// states below H are among those below H', of which there are finitely many.
var OccupationMonotone = occupationMonotoneThm{family.Add(registry.ProofEntry{
	Name: "OccupationMonotone",
	Key:  "prop_2c91b568bb7d8de",
	Build: family.Theorem(Statement{
		Binders:    "∀H H':real.",
		Hypotheses: []string{"H ≤ H'"},
		Conclusion: "occupation_count(H) ≤ occupation_count(H')",
	}, func(a *Argument, H, HWide *Expr[Real], wider Fact) {
		a.Show(
			"a state of energy at most H has energy at most H'",
			By(
				Normalized,
				a.Have(
					"the states below H are among the states below H'",
					"occupation_states(H) ⊆ occupation_states(H')",
					BySets(wider, real_construction.LessEqTrans)),
				At(OccupationCountDef, H),
				At(OccupationCountDef, HWide),
				At(fock_space.OccupationFinite, HWide),
				cardinality.CardSubset))
	}),
})}
