package fermion_channels

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/fock_space"
	"github.com/euc-ai/xugo/library/registry"
)

// BlockChannel — a channel indexed by the pairs (x, β) of X × {β < B³}, whose first factor
// is a sum of blocks, the block of w sitting at the code (u·B + c)·B + s(w), and whose second
// factor reads a code β back as its leading digits div(β, B) and its last digit rem(β, B),
// pairs each block with the second factor at the block's own last digit when the leading
// digits u, c of the blocks are those v, d the second factor asks for, and vanishes
// otherwise. Collapsing the blocks (int_sum.CrossBlockSum) leaves each block read at its own code;
// three digits below B are read back off their code, so the leading digits match exactly
// when u = v and c = d.
var BlockChannel = blockChannelThm{family.Add(registry.ProofEntry{
	Name: "BlockChannel",
	Key:  "prop_63847af2712b5470",
	Build: family.Sections(Statement{
		Binders: "∀X:set(D). " +
			"∀S:set(E). " +
			"∀B u c v d:num. " +
			"∀s:(E → num). " +
			"∀f:(E → D → int). " +
			"∀g:(num → D → int).",
		Hypotheses: []string{
			"finite(X)",
			"finite(S)",
			"u < B",
			"c < B",
			"v < B",
			"d < B",
			"∀w:E. w ∈ S ⇒ s(w) < B",
		},
		Conclusion: "Σ_{p∈set_cross(X, {β:num | β < B ^ 3})} (Σ_{w∈S} COND(snd(p) = (u * B + c) * B + s(w), f(w, fst(p)), &0)) * " +
			"COND(div(snd(p), B) = v * B + d, g(rem(snd(p), B), fst(p)), &0) = " +
			"COND(u = v ∧ c = d, Σ_{w∈S} Σ_{x∈X} f(w, x) * g(s(w), x), &0)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		coded := ctx.Lemma(Statement{
			Binders:    "∀B u c x:num.",
			Hypotheses: []string{"u < B", "c < B", "x < B"},
			Conclusion: "(u * B + c) * B + x < B ^ 3 ∧ " +
				"div((u * B + c) * B + x, B) = u * B + c ∧ " +
				"rem((u * B + c) * B + x, B) = x",
		}, func(arg *Argument, B, u, c, x *Expr[Nat], uBelow, cBelow, xBelow Fact) {
			pair := arg.Have(
				"the pair (u, c) codes below B²",
				"u * B + c < B * B",
				ByArith(
					cBelow,
					arg.Have(
						"u + 1 ≤ B, scaled by B",
						"(u + 1) * B ≤ B * B",
						ByArith(uBelow))))
			arg.Show(
				"so the triple codes below B³, and division by B reads off its last digit",
				ByArith(
					xBelow,
					arg.Have(
						"the code of the pair, plus one, scaled by B",
						"(u * B + c + 1) * B ≤ B * B * B",
						ByArith(pair)),
					At(
						nat_div_mod.DivModUniq,
						arg.TermAs[Nat]("(u * B + c) * B + x"),
						B,
						arg.TermAs[Nat]("u * B + c"),
						x)))
		})
		paired := ctx.Lemma(Statement{
			Binders:    "∀B u c v d:num.",
			Hypotheses: []string{"c < B", "d < B", "u * B + c = v * B + d"},
			Conclusion: "u = v ∧ c = d",
		}, func(arg *Argument, B, u, c, v, d *Expr[Nat], cBelow, dBelow, same Fact) {
			arg.Show(
				"division by B reads both pairs back",
				By(
					cBelow,
					dBelow,
					same,
					At(nat_div_mod.DivModUniq, arg.TermAs[Nat]("u * B + c"), B, u, c),
					At(nat_div_mod.DivModUniq, arg.TermAs[Nat]("v * B + d"), B, v, d)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			X *Expr[Set[D]],
			S *Expr[Set[E]],
			B, u, c, v, d *Expr[Nat],
			s *Arrow[E, Nat],
			f *Arrow2[E, D, Int],
			g *Arrow2[Nat, D, Int],
			finX, finS, uBelow, cBelow, vBelow, dBelow, sitesBelow Fact,
		) {
			codes := a.Have(
				"the block of w sits at a code below B³, with leading digits u·B + c and last digit s(w)",
				Statement{
					Binders:    "∀w:E.",
					Hypotheses: []string{"w ∈ S"},
					Conclusion: "(u * B + c) * B + s(w) ∈ {β:num | β < B ^ 3} ∧ " +
						"div((u * B + c) * B + s(w), B) = u * B + c ∧ " +
						"rem((u * B + c) * B + s(w), B) = s(w)",
				},
				Derive(func(e *Argument) {
					w := e.FixAs[E]("w")
					in := e.Assume()
					e.Show(
						"its last digit s(w) is below B",
						By(sitesBelow.At(w), in, uBelow, cBelow, At(coded, B, u, c, e.TermAs[Nat]("s(w)"))))
				}))
			collapsed := a.Have(
				"collapsing the blocks reads the second factor at each block's own code",
				"Σ_{p∈set_cross(X, {β:num | β < B ^ 3})} (Σ_{w∈S} COND(snd(p) = (u * B + c) * B + s(w), f(w, fst(p)), &0)) * "+
					"COND(div(snd(p), B) = v * B + d, g(rem(snd(p), B), fst(p)), &0) = "+
					"Σ_{w∈S} Σ_{x∈X} f(w, x) * "+
					"COND(div((u * B + c) * B + s(w), B) = v * B + d, g(rem((u * B + c) * B + s(w), B), x), &0)",
				By(
					finX,
					finS,
					codes,
					At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("B ^ 3")),
					At(int_sum.CrossBlockSum, X,
						S,
						a.TermAs[Set[Nat]]("{β:num | β < B ^ 3}"),
						a.TermAs[Fun[E, Nat]]("λw:E. (u * B + c) * B + s(w)"),
						f,
						a.TermAs[Fun2[D, Nat, Int]]("λx:D. λβ:num. COND(div(β, B) = v * B + d, g(rem(β, B), x), &0)"))))
			a.Cases(a.Term("u = v ∧ c = d"))
			a.When(
				"the leading digits match: each block meets the second factor at its last digit",
				func(b *Argument, match Fact) {
					read := b.Have(
						"the code of w reads back as u·B + c and s(w)",
						Statement{
							Binders:    "∀w:E.",
							Hypotheses: []string{"w ∈ S"},
							Conclusion: "Σ_{x∈X} f(w, x) * " +
								"COND(div((u * B + c) * B + s(w), B) = v * B + d, g(rem((u * B + c) * B + s(w), B), x), &0) = " +
								"Σ_{x∈X} f(w, x) * g(s(w), x)",
						},
						Derive(func(e *Argument) {
							w := e.FixAs[E]("w")
							in := e.Assume()
							e.Show(
								"by its digits",
								By(codes.At(w), in, match))
						}))
					b.Show(
						"so the blocks sum to the pairing at the last digits",
						By(
							collapsed,
							read,
							match,
							At(
								int_sum.Congruence.Inst[E](),
								S,
								b.TermAs[Fun[E, Int]]("λw:E. "+
									"    Σ_{x∈X} f(w, x) * "+
									"    COND(div((u * B + c) * B + s(w), B) = v * B + d, g(rem((u * B + c) * B + s(w), B), x), &0)"),
								b.TermAs[Fun[E, Int]]("λw:E. Σ_{x∈X} f(w, x) * g(s(w), x)"))))
				})
			a.Otherwise(
				"the leading digits differ: no block meets the second factor",
				func(b *Argument, differ Fact) {
					silent := b.Have(
						"each block vanishes against the second factor",
						Statement{
							Binders:    "∀w:E.",
							Hypotheses: []string{"w ∈ S"},
							Conclusion: "Σ_{x∈X} f(w, x) * " +
								"COND(div((u * B + c) * B + s(w), B) = v * B + d, g(rem((u * B + c) * B + s(w), B), x), &0) = " +
								"&0",
						},
						Derive(func(e *Argument) {
							w := e.FixAs[E]("w")
							in := e.Assume()
							apart := e.Have(
								"the leading digits of the code of w are not v·B + d",
								"div((u * B + c) * B + s(w), B) ≠ v * B + d",
								By(differ, cBelow, dBelow, codes.At(w), in, At(paired, B, u, c, v, d)))
							e.Show(
								"so each term of the block is 0, and so is their sum",
								By(
									e.Have(
										"each term has the second factor 0",
										Statement{
											Binders:    "∀x:D.",
											Hypotheses: []string{"x ∈ X"},
											Conclusion: "f(w, x) * " +
												"COND(div((u * B + c) * B + s(w), B) = v * B + d, g(rem((u * B + c) * B + s(w), B), x), &0) = " +
												"&0",
										},
										e.ForEach(func(x *Expr[D]) Action { return ByArith(apart) })),
									int_sum.Vanish))
						}))
					b.Show(
						"so the blocks sum to 0",
						By(
							differ,
							silent,
							collapsed,
							At(
								int_sum.Vanish,
								S,
								b.TermAs[Fun[E, Int]]("λw:E. "+
									"    Σ_{x∈X} f(w, x) * "+
									"    COND(div((u * B + c) * B + s(w), B) = v * B + d, g(rem((u * B + c) * B + s(w), B), x), &0)"))))
				})
		})
	}),
})}

// FermionBlock — the binomial minor P(W, J) between two equal-size sets of modes, at a
// pair of states U, V of one weight, splits over the two channels: the states Z of
// energy at most H + K + σ, where the first channel pairs the evaluated coefficient of
// W from U to Z with the binomially weighted coefficient Λ of J from Z to V, and the
// states of energy at most H + K − σ, where the order of the two factors is reversed.
// The shift s₁ is an integer within one below σ. With no modes the coefficients compare
// states, and the identity of states is carried by the channel whose energies hold U
// (or V). With modes, Wick's identity at the exact order L, its first factor evaluated
// at its homogeneous shift, holds at a cutoff past both channels; the coefficient of J
// vanishes on the states a channel's energy excludes, by homogeneity, so each cut sum
// is the channel's sum; the binomial weights are then carried inside, and the sign of
// W, a power of −1, is moved to the right.
var FermionBlock = fermionBlockThm{family.Add(registry.ProofEntry{
	Name: "FermionBlock",
	Key:  "prop_d1da7f8c03d28819",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀P:(set(num) → set(num) → int). " +
			"∀W J U V:set(num). " +
			"∀s₁:int. " +
			"∀H K σ:real.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"fock_minor(λi k:num. int_of_num(binomial(i + k, i)), P)",
			"finite(W)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"card(W) = card(J)",
			"&fock_weight(W) ≤ &2 * H",
			"&fock_weight(J) ≤ &2 * H",
			"&fock_weight(U) ≤ &2 * K",
			"fock_weight(U) = fock_weight(V)",
			"real_of_int(s₁) ≤ σ",
			"σ ≤ real_of_int(s₁) + &1",
		},
		Conclusion: "P(W, J) * COND(U = V, int_of_num(1), int_of_num(0)) = " +
			"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * «g»(Σ_{i∈W} i, J, V, Z) + " +
			"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * «q»(Σ_{i∈W} i, J, U, Z)",
		Abbrev: Abbrev{
			{Name: "Λ", Text: "λL:num. λJ A C:set(num). " +
				"    Σ_{a<L + 1} (-int_of_num(1)) ^ a * " +
				"    int_of_num(binomial(L, a)) * " +
				"    Y(J, s₁ - int_of_num(a), A, C)"},
			{Name: "g", Text: "λx:num. λJ V Z:set(num). " +
				"    COND(J = ∅, " +
				"        COND(&0 ≤ H + σ ∧ Z = V, int_of_num(1), int_of_num(0)), " +
				"        (-int_of_num(1)) ^ (binomial(card(J), 2) + x) * " +
				"        «Λ»(x + Σ_{i∈J} i + card(J) - 1, J, Z, V))"},
			{Name: "q", Text: "λx:num. λJ U Z:set(num). " +
				"    COND(J = ∅, " +
				"        COND(H + σ < &0 ∧ Z = U, int_of_num(1), int_of_num(0)), " +
				"        -((-int_of_num(1)) ^ (binomial(card(J), 2) + x) * " +
				"            (-int_of_num(1)) ^ (card(J) * card(J)) * " +
				"            «Λ»(x + Σ_{i∈J} i + card(J) - 1, J, U, Z)))"},
		},
	}, func(
		arg *Argument,
		Y Term,
		P *Arrow2[Set[Nat], Set[Nat], Int],
		W, J, U, V *Expr[Set[Nat]],
		s1 *Expr[Int],
		H, K, σ *Expr[Real],
		modes, minor, finW, finJ, finU, finV, sameCount, boundW, boundJ, boundU, sameWeight, floorBelow, floorAbove Fact,
	) {
		arg.Cases(arg.Term("J = ∅"))
		arg.When(
			"no modes: the identity of states, carried by the channel whose energies hold it",
			func(b *Argument, noModes Fact) {
				noRows := b.Have(
					"W has as many modes as J, none",
					"W = ∅",
					By(finW, noModes, sameCount, At(cardinality.CardEqZero.Inst[Nat](), W), cardinality.CardClauses))
				unit := b.Have(
					"the minor with no rows is 1",
					"P(W, J) = int_of_num(1)",
					By(noModes, noRows, fock_space.FockMinorEmpty.Read(minor)))
				weightless := b.Have(
					"the empty set weighs nothing",
					"fock_weight(∅) = 0",
					By(At(fock_space.FockWeightDef, b.TermAs[Set[Nat]]("∅")), nat_sum.Clauses))
				identity := b.Have(
					"with no modes Y is the identity at shift 0",
					"∀b:int. ∀A C:set(num). "+
						"    Y(∅, b, A, C) = COND(b = int_of_num(0) ∧ A = C, int_of_num(1), int_of_num(0))",
					By(fock_space.FockModesEmpty.Read(modes)))
				compare := b.Have(
					"so evaluating no modes compares the two states",
					"∀A C:set(num). fock_eval(Y, ∅, A, C) = COND(A = C, int_of_num(1), int_of_num(0))",
					Derive(func(d *Argument) {
						A := d.FixAs[Set[Nat]]("A")
						C := d.FixAs[Set[Nat]]("C")
						shift := d.TermAs[Int](
							"div(int_of_num(fock_weight(A)) - int_of_num(fock_weight(C)) - int_of_num(fock_weight(∅)), " +
								"    int_of_num(2))")
						d.Cases(d.Term("A = C"))
						d.When(
							"one state: the homogeneous shift is 0",
							func(e *Argument, same Fact) {
								e.Show(
									"the weights cancel, and 0 halves to 0",
									ByArith(
										same,
										weightless,
										identity.At(shift, A, C),
										At(fock_space.FockEvalDef, Y, e.TermAs[Set[Nat]]("∅"), A, C),
										At(int_div_rem.ZeroDiv, e.TermAs[Int]("int_of_num(2)"))))
							})
						d.Otherwise(
							"two states: the identity vanishes between them",
							func(e *Argument, other Fact) {
								e.Show(
									"whatever the shift",
									By(other, identity.At(shift, A, C), At(fock_space.FockEvalDef, Y, e.TermAs[Set[Nat]]("∅"), A, C)))
							})
					}))
				b.Do(noRows.Rw(), noModes.Rw())
				firstTerms := b.Have(
					"the first channel's terms vanish off Z = U",
					"∀Z:set(num). "+
						"    fock_eval(Y, ∅, U, Z) * «g»(Σ_{i∈∅} i, ∅, V, Z) = "+
						"    COND(Z = U, COND(&0 ≤ H + σ ∧ U = V, int_of_num(1), int_of_num(0)), int_of_num(0))",
					Derive(func(d *Argument) {
						Z := d.FixAs[Set[Nat]]("Z")
						d.Cases(d.Term("Z = U"))
						d.When(
							"at Z = U the coefficient is 1",
							func(e *Argument, same Fact) {
								e.Show(
									"compare U with itself",
									ByArith(same, compare.At(U, Z)))
							})
						d.Otherwise(
							"elsewhere it is 0",
							func(e *Argument, other Fact) {
								e.Show(
									"the evaluation vanishes",
									ByArith(
										other,
										e.Have(
											"U and Z are two states",
											"fock_eval(Y, ∅, U, Z) = int_of_num(0)",
											By(other, compare.At(U, Z)))))
							})
					}))
				secondTerms := b.Have(
					"the second channel's terms vanish off Z = V",
					"∀Z:set(num). "+
						"    fock_eval(Y, ∅, Z, V) * «q»(Σ_{i∈∅} i, ∅, U, Z) = "+
						"    COND(Z = V, COND(H + σ < &0 ∧ U = V, int_of_num(1), int_of_num(0)), int_of_num(0))",
					Derive(func(d *Argument) {
						Z := d.FixAs[Set[Nat]]("Z")
						d.Cases(d.Term("Z = V"))
						d.When(
							"at Z = V the coefficient is 1",
							func(e *Argument, same Fact) {
								e.Do(same.Rw())
								e.Show(
									"compare V with itself",
									ByArith(compare.At(V, V)))
							})
						d.Otherwise(
							"elsewhere it is 0",
							func(e *Argument, other Fact) {
								e.Show(
									"the evaluation vanishes",
									ByArith(
										other,
										e.Have(
											"Z and V are two states",
											"fock_eval(Y, ∅, Z, V) = int_of_num(0)",
											// Normalized: Z ≠ V evaluates the comparison's COND to 0, no refutation.
											By(Normalized, other, compare.At(Z, V)))))
							})
					}))
				first := b.Have(
					"the first channel sums to the identity where its energies hold U",
					"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, ∅, U, Z) * «g»(Σ_{i∈∅} i, ∅, V, Z) = "+
						"COND(U ∈ occupation_states(H + K + σ), "+
						"    COND(&0 ≤ H + σ ∧ U = V, int_of_num(1), int_of_num(0)), "+
						"    int_of_num(0))",
					By(
						firstTerms,
						At(
							int_sum.Congruence.Inst[Set[Nat]](),
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
							b.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, ∅, U, Z) * «g»(Σ_{i∈∅} i, ∅, V, Z)"),
							b.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). COND(Z = U, COND(&0 ≤ H + σ ∧ U = V, int_of_num(1), int_of_num(0)), int_of_num(0))")),
						At(
							int_sum.Delta.Inst[Set[Nat]](),
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
							b.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). COND(&0 ≤ H + σ ∧ U = V, int_of_num(1), int_of_num(0))"),
							U)))
				second := b.Have(
					"the second channel sums to the identity where its energies hold V",
					"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, ∅, Z, V) * «q»(Σ_{i∈∅} i, ∅, U, Z) = "+
						"COND(V ∈ occupation_states(H + K - σ), "+
						"    COND(H + σ < &0 ∧ U = V, int_of_num(1), int_of_num(0)), "+
						"    int_of_num(0))",
					By(
						secondTerms,
						At(
							int_sum.Congruence.Inst[Set[Nat]](),
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
							b.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, ∅, Z, V) * «q»(Σ_{i∈∅} i, ∅, U, Z)"),
							b.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). COND(Z = V, COND(H + σ < &0 ∧ U = V, int_of_num(1), int_of_num(0)), int_of_num(0))")),
						At(
							int_sum.Delta.Inst[Set[Nat]](),
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
							b.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). COND(H + σ < &0 ∧ U = V, int_of_num(1), int_of_num(0))"),
							V)))
				held := b.Have(
					"U is a state of the first channel when H + σ ≥ 0, and V of the second otherwise, as H ≥ 0",
					"(&0 ≤ H + σ ⇒ U ∈ occupation_states(H + K + σ)) ∧ (H + σ < &0 ⇒ V ∈ occupation_states(H + K - σ))",
					ByArith(
						finU,
						finV,
						noRows,
						sameWeight,
						weightless,
						boundU,
						boundW,
						At(fock_space.OccupationWeight, b.TermAs[Real]("H + K + σ"), U),
						At(fock_space.OccupationWeight, b.TermAs[Real]("H + K - σ"), V)))
				b.Cases(b.Term("U = V"))
				b.When(
					"one state: the channel the energies allow carries it",
					func(c *Argument, same Fact) {
						c.Cases(c.Term("&0 ≤ H + σ"))
						c.When(
							"H + σ ≥ 0: the first channel carries the identity",
							func(e *Argument, firstHolds Fact) {
								e.Show(
									"the second channel is silent",
									ByArith(same, firstHolds, unit, first, second, held))
							})
						c.Otherwise(
							"H + σ < 0: the second channel carries it",
							func(e *Argument, secondHolds Fact) {
								e.Show(
									"the first channel is silent",
									ByArith(same, secondHolds, unit, first, second, held))
							})
					})
				b.Otherwise(
					"two states: both channels are silent",
					func(c *Argument, other Fact) {
						c.Show(
							"neither channel pairs U with V",
							ByArith(other, unit, first, second))
					})
			})
		arg.Otherwise(
			"modes: Wick's identity at the exact order, cut down to the two channels",
			func(b *Argument, someModes Fact) {
				sites := b.Have(
					"J has a mode",
					"0 < card(J)",
					ByArith(finJ, someModes, At(cardinality.CardEqZero.Inst[Nat](), J)))
				L, LDef := b.LetAs[Nat]("L", "Σ_{i∈W} i + Σ_{i∈J} i + card(J) - 1")
				order := b.Have(
					"L is the exact order of W and J",
					"2 * L + 2 = fock_weight(W) + fock_weight(J)",
					ByArith(
						LDef,
						finW,
						finJ,
						sites,
						sameCount,
						At(fock_space.FockWeightSites, W),
						At(fock_space.FockWeightSites, J)))
				_, wick := b.UnpackAs[Nat](
					GroupPremises(
						modes,
						minor,
						finW,
						finJ,
						finU,
						finV,
						sameCount,
						order,
						At(fock_space.FockSupercommutator, Y, P, W, J, U, V, s1, L)),
					"N")
				_, above := b.UnpackAs[Nat](
					At(real_archimedean.ExistsNumAbove, b.TermAs[Real]("|H| + |K| + |σ|")), "m")
				n, nDef := b.LetAs[Nat]("n", "N + m")
				past := b.Have(
					"n is past N",
					"N ≤ n",
					ByArith(nDef))
				cuts := b.Have(
					"the states of both channels are states below n",
					"occupation_states(H + K + σ) ⊆ fock_cut(n) ∧ occupation_states(H + K - σ) ⊆ fock_cut(n)",
					By(
						b.Have(
							"both energies are below n",
							"H + K + σ ≤ &n ∧ H + K - σ ≤ &n",
							ByArith(nDef, above)),
						At(fock_space.OccupationCut, b.TermAs[Real]("H + K + σ"), n),
						At(fock_space.OccupationCut, b.TermAs[Real]("H + K - σ"), n)))
				inCut := b.Conjuncts(
					cuts,
					"the first channel's states lie below n",
					"the second channel's states lie below n")
				evaluated := b.Have(
					"Wick's identity at n, its first factor evaluated at its homogeneous shift",
					"(-int_of_num(1)) ^ (binomial(card(W), 2) + Σ_{i∈W} i) * "+
						"P(W, J) * "+
						"COND(U = V, int_of_num(1), int_of_num(0)) = "+
						"Σ_{a<L + 1} (-int_of_num(1)) ^ a * "+
						"int_of_num(binomial(L, a)) * "+
						"(Σ_{Z∈fock_cut(n)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - "+
						"    (-int_of_num(1)) ^ (card(W) * card(J)) * "+
						"    Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * "+
						"    fock_eval(Y, W, Z, V))",
					By(
						past,
						wick.At(n),
						modes,
						finJ,
						finU,
						finV,
						sameWeight,
						order,
						At(fock_space.FockEvalChannels, Y, W, J, U, V, s1, L, n)))
				finiteBelow := b.Have(
					"a state below the cutoff is finite",
					"∀Z:set(num). Z ∈ fock_cut(n) ⇒ finite(Z)",
					BySets(fock_space.FockCutDef))
				firstSilent := b.Have(
					"the coefficient of J from Z to V vanishes on the states below n of energy above H + K + σ",
					Statement{
						Binders:    "∀a:num. ∀Z:set(num).",
						Hypotheses: []string{"Z ∈ fock_cut(n) ∧ Z ∉ occupation_states(H + K + σ)"},
						Conclusion: "Y(J, s₁ - int_of_num(a), Z, V) = int_of_num(0)",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("a")
						Z := d.FixAs[Set[Nat]]("Z")
						parts := d.Conjuncts(
							d.Assume(),
							"Z is a state below n",
							"Z is not a state of the first channel")
						finZ := d.Have(
							"Z is finite",
							"finite(Z)",
							By(parts[0], finiteBelow.At(Z)))
						balanced := d.Have(
							"where the coefficient does not vanish, the modes J carry Z to V at shift s₁ − a",
							Statement{
								Hypotheses: []string{"Y(J, s₁ - int_of_num(a), Z, V) ≠ int_of_num(0)"},
								Conclusion: "int_of_num(fock_weight(Z)) ≤ " +
									"int_of_num(fock_weight(V)) + int_of_num(fock_weight(J)) + int_of_num(2) * s₁",
							},
							Derive(func(e *Argument) {
								nonzero := e.Assume()
								e.Show(
									"by homogeneity, and a ≥ 0",
									ByArith(
										finJ,
										finV,
										finZ,
										modes,
										nonzero,
										At(fock_space.FockModesHomogeneous, Y, J, Z, V, e.TermAs[Int]("s₁ - int_of_num(a)"))))
							}))
						d.Show(
							"so Z would weigh at most 2(H + K + σ), a state of the first channel",
							ByArith(
								finZ,
								parts[1],
								sameWeight,
								floorBelow,
								boundJ,
								boundU,
								balanced,
								At(fock_space.OccupationWeight, d.TermAs[Real]("H + K + σ"), Z),
								At(
									real_int.LessEqBridge,
									d.TermAs[Int]("int_of_num(fock_weight(Z))"),
									d.TermAs[Int]("int_of_num(fock_weight(V)) + int_of_num(fock_weight(J)) + int_of_num(2) * s₁")),
								real_int.AddBridge,
								real_int.MulBridge,
								real_int.OfNumBridge))
					}))
				secondSilent := b.Have(
					"for a ≤ L the coefficient of J from U to Z vanishes "+
						"on the states below n of energy above H + K − σ",
					Statement{
						Binders:    "∀a:num. ∀Z:set(num).",
						Hypotheses: []string{"a < L + 1 ∧ Z ∈ fock_cut(n) ∧ Z ∉ occupation_states(H + K - σ)"},
						Conclusion: "Y(J, s₁ - int_of_num(a), U, Z) = int_of_num(0)",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("a")
						Z := d.FixAs[Set[Nat]]("Z")
						parts := d.Conjuncts(
							d.Assume(),
							"a is at most L",
							"Z is a state below n",
							"Z is not a state of the second channel")
						finZ := d.Have(
							"Z is finite",
							"finite(Z)",
							By(parts[1], finiteBelow.At(Z)))
						balanced := d.Have(
							"where the coefficient does not vanish, the modes J carry U to Z at shift s₁ − a",
							Statement{
								Hypotheses: []string{"Y(J, s₁ - int_of_num(a), U, Z) ≠ int_of_num(0)"},
								Conclusion: "int_of_num(fock_weight(Z)) + int_of_num(2) * s₁ + int_of_num(2) ≤ " +
									"int_of_num(fock_weight(U)) + int_of_num(fock_weight(W))",
							},
							Derive(func(e *Argument) {
								nonzero := e.Assume()
								e.Show(
									"by homogeneity, and 2a ≤ 2L = w(W) + w(J) − 2",
									ByArith(
										finJ,
										finU,
										finZ,
										modes,
										nonzero,
										parts[0],
										order,
										At(fock_space.FockModesHomogeneous, Y, J, U, Z, e.TermAs[Int]("s₁ - int_of_num(a)"))))
							}))
						d.Show(
							"so Z would weigh at most 2(H + K − σ), a state of the second channel",
							ByArith(
								finZ,
								parts[2],
								floorAbove,
								boundU,
								boundW,
								balanced,
								At(fock_space.OccupationWeight, d.TermAs[Real]("H + K - σ"), Z),
								At(
									real_int.LessEqBridge,
									d.TermAs[Int]("int_of_num(fock_weight(Z)) + int_of_num(2) * s₁ + int_of_num(2)"),
									d.TermAs[Int]("int_of_num(fock_weight(U)) + int_of_num(fock_weight(W))")),
								real_int.AddBridge,
								real_int.MulBridge,
								real_int.OfNumBridge))
					}))
				firstCut := b.Have(
					"so the first channel's sum below n is its sum over the states of energy at most H + K + σ",
					"∀a:num. "+
						"    Σ_{Z∈fock_cut(n)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) = "+
						"    Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V)",
					Derive(func(d *Argument) {
						a := d.FixAs[Nat]("a")
						silent := d.Have(
							"the terms past the channel vanish",
							Statement{
								Binders:    "∀Z:set(num).",
								Hypotheses: []string{"Z ∈ fock_cut(n) ∧ Z ∉ occupation_states(H + K + σ)"},
								Conclusion: "fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) = &0",
							},
							Derive(func(e *Argument) {
								Z := e.FixAs[Set[Nat]]("Z")
								outside := e.Assume()
								e.Show(
									"their second factor is 0",
									ByArith(outside, firstSilent.At(a, Z)))
							}))
						d.Show(
							"enlarging the channel by silent states does not move the sum",
							By(
								silent,
								inCut[0],
								int_sum.Superset.At(
									d.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
									d.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
									d.TermAs[Fun[Set[Nat], Int]](
										"λZ:set(num). fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V)"))))
					}))
				secondCut := b.Have(
					"and for a ≤ L the second channel's sum below n is "+
						"its sum over the states of energy at most H + K − σ",
					Statement{
						Binders:    "∀a:num.",
						Hypotheses: []string{"a < L + 1"},
						Conclusion: "Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, W, Z, V) = " +
							"Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, W, Z, V)",
					},
					Derive(func(d *Argument) {
						a := d.FixAs[Nat]("a")
						low := d.Assume()
						silent := d.Have(
							"the terms past the channel vanish",
							Statement{
								Binders:    "∀Z:set(num).",
								Hypotheses: []string{"Z ∈ fock_cut(n) ∧ Z ∉ occupation_states(H + K - σ)"},
								Conclusion: "Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, W, Z, V) = &0",
							},
							Derive(func(e *Argument) {
								Z := e.FixAs[Set[Nat]]("Z")
								outside := e.Assume()
								e.Show(
									"their first factor is 0",
									ByArith(low, outside, secondSilent.At(a, Z)))
							}))
						d.Show(
							"enlarging the channel by silent states does not move the sum",
							By(
								silent,
								inCut[1],
								int_sum.Superset.At(
									d.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
									d.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
									d.TermAs[Fun[Set[Nat], Int]](
										"λZ:set(num). Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, W, Z, V)"))))
					}))
				weights := b.TermAs[Set[Nat]]("{a:num | a < L + 1}")
				channelPair := b.TermAs[Fun[Nat, Int]](
					"λa:num. " +
						"    (-int_of_num(1)) ^ a * " +
						"    int_of_num(binomial(L, a)) * " +
						"    (Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * " +
						"        Y(J, s₁ - int_of_num(a), Z, V) - " +
						"        (-int_of_num(1)) ^ (card(W) * card(J)) * " +
						"        Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * " +
						"        fock_eval(Y, W, Z, V))")
				restricted := b.Have(
					"so Wick's identity holds with each channel summed over its own states",
					"(-int_of_num(1)) ^ (binomial(card(W), 2) + Σ_{i∈W} i) * "+
						"P(W, J) * "+
						"COND(U = V, int_of_num(1), int_of_num(0)) = "+
						"Σ_{a<L + 1} (-int_of_num(1)) ^ a * "+
						"int_of_num(binomial(L, a)) * "+
						"(Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - "+
						"    (-int_of_num(1)) ^ (card(W) * card(J)) * "+
						"    Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * "+
						"    fock_eval(Y, W, Z, V))",
					By(
						evaluated,
						b.Have(
							"term by term in a",
							Statement{
								Binders:    "∀a:num.",
								Hypotheses: []string{"a < L + 1"},
								Conclusion: "(-int_of_num(1)) ^ a * " +
									"int_of_num(binomial(L, a)) * " +
									"(Σ_{Z∈fock_cut(n)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - " +
									"    (-int_of_num(1)) ^ (card(W) * card(J)) * " +
									"    Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * " +
									"    fock_eval(Y, W, Z, V)) = " +
									"(-int_of_num(1)) ^ a * " +
									"int_of_num(binomial(L, a)) * " +
									"(Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - " +
									"    (-int_of_num(1)) ^ (card(W) * card(J)) * " +
									"    Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * " +
									"    fock_eval(Y, W, Z, V))",
							},
							Derive(func(d *Argument) {
								a := d.FixAs[Nat]("a")
								low := d.Assume()
								d.Show(
									"both cut sums are channel sums",
									By(low, firstCut.At(a), secondCut.At(a)))
							})),
						At(
							int_sum.Congruence.Inst[Nat](),
							weights,
							b.TermAs[Fun[Nat, Int]](
								"λa:num. "+
									"    (-int_of_num(1)) ^ a * "+
									"    int_of_num(binomial(L, a)) * "+
									"    (Σ_{Z∈fock_cut(n)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - "+
									"        (-int_of_num(1)) ^ (card(W) * card(J)) * "+
									"        Σ_{Z∈fock_cut(n)} Y(J, s₁ - int_of_num(a), U, Z) * "+
									"        fock_eval(Y, W, Z, V))"),
							channelPair)))
				split := b.Have(
					"the binomial weights distribute over the two channels",
					"Σ_{a<L + 1} (-int_of_num(1)) ^ a * "+
						"int_of_num(binomial(L, a)) * "+
						"(Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V) - "+
						"    (-int_of_num(1)) ^ (card(W) * card(J)) * "+
						"    Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * "+
						"    fock_eval(Y, W, Z, V)) = "+
						"Σ_{a<L + 1} (-int_of_num(1)) ^ a * "+
						"int_of_num(binomial(L, a)) * "+
						"(Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V)) - "+
						"(-int_of_num(1)) ^ (card(W) * card(J)) * "+
						"Σ_{a<L + 1} (-int_of_num(1)) ^ a * "+
						"int_of_num(binomial(L, a)) * "+
						"(Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, W, Z, V))",
					ByArith(
						b.Have(
							"term by term in a",
							"∀a:num. "+
								"    (-int_of_num(1)) ^ a * "+
								"    int_of_num(binomial(L, a)) * "+
								"    (Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * "+
								"        Y(J, s₁ - int_of_num(a), Z, V) - "+
								"        (-int_of_num(1)) ^ (card(W) * card(J)) * "+
								"        Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * "+
								"        fock_eval(Y, W, Z, V)) = "+
								"    (-int_of_num(1)) ^ a * "+
								"    int_of_num(binomial(L, a)) * "+
								"    (Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * "+
								"        Y(J, s₁ - int_of_num(a), Z, V)) - "+
								"    (-int_of_num(1)) ^ (card(W) * card(J)) * "+
								"    ((-int_of_num(1)) ^ a * "+
								"        int_of_num(binomial(L, a)) * "+
								"        (Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * "+
								"            fock_eval(Y, W, Z, V)))",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("a")
								d.Show(
									"a ring identity",
									ByArith())
							})),
						At(num_segment.FiniteBelowStrict, b.TermAs[Nat]("L + 1")),
						At(
							int_sum.Congruence.Inst[Nat](),
							weights,
							channelPair,
							b.TermAs[Fun[Nat, Int]](
								"λa:num. "+
									"    (-int_of_num(1)) ^ a * "+
									"    int_of_num(binomial(L, a)) * "+
									"    (Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * "+
									"        Y(J, s₁ - int_of_num(a), Z, V)) - "+
									"    (-int_of_num(1)) ^ (card(W) * card(J)) * "+
									"    ((-int_of_num(1)) ^ a * "+
									"        int_of_num(binomial(L, a)) * "+
									"        (Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * "+
									"            fock_eval(Y, W, Z, V)))")),
						At(
							int_sum.Sub.Inst[Nat](),
							weights,
							b.TermAs[Fun[Nat, Int]](
								"λa:num. "+
									"    (-int_of_num(1)) ^ a * "+
									"    int_of_num(binomial(L, a)) * "+
									"    (Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V))"),
							b.TermAs[Fun[Nat, Int]](
								"λa:num. "+
									"    (-int_of_num(1)) ^ (card(W) * card(J)) * "+
									"    ((-int_of_num(1)) ^ a * "+
									"        int_of_num(binomial(L, a)) * "+
									"        (Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * "+
									"            fock_eval(Y, W, Z, V)))")),
						At(
							int_sum.ScalarLeft.Inst[Nat](),
							b.TermAs[Int]("(-int_of_num(1)) ^ (card(W) * card(J))"),
							weights,
							b.TermAs[Fun[Nat, Int]](
								"λa:num. "+
									"    (-int_of_num(1)) ^ a * "+
									"    int_of_num(binomial(L, a)) * "+
									"    (Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * "+
									"        fock_eval(Y, W, Z, V))"))))
				firstExchanged := b.Have(
					"in the first channel the weights pass inside, onto the coefficients of J",
					"Σ_{a<L + 1} (-int_of_num(1)) ^ a * "+
						"int_of_num(binomial(L, a)) * "+
						"(Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * Y(J, s₁ - int_of_num(a), Z, V)) = "+
						"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * «Λ»(L, J, Z, V)",
					By(
						At(num_segment.FiniteBelowStrict, b.TermAs[Nat]("L + 1")),
						At(fock_space.OccupationFinite, b.TermAs[Real]("H + K + σ")),
						At(
							int_sum.Exchange.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Set[Nat]]()),
							weights,
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
							b.TermAs[Fun[Nat, Int]]("λa:num. (-int_of_num(1)) ^ a * int_of_num(binomial(L, a))"),
							b.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, W, U, Z)"),
							b.TermAs[Fun2[Nat, Set[Nat], Int]]("λa:num. λZ:set(num). Y(J, s₁ - int_of_num(a), Z, V)"))))
				secondExchanged := b.Have(
					"and so in the second, the factors taken in the other order",
					"Σ_{a<L + 1} (-int_of_num(1)) ^ a * "+
						"int_of_num(binomial(L, a)) * "+
						"(Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, W, Z, V)) = "+
						"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * «Λ»(L, J, U, Z)",
					By(
						b.Have(
							"the two factors of each term commute",
							"∀a:num. "+
								"    Σ_{Z∈occupation_states(H + K - σ)} Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, W, Z, V) = "+
								"    Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * Y(J, s₁ - int_of_num(a), U, Z)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("a")
								d.Show(
									"term by term",
									ByArith(
										At(
											int_sum.Congruence.Inst[Set[Nat]](),
											d.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
											d.TermAs[Fun[Set[Nat], Int]](
												"λZ:set(num). Y(J, s₁ - int_of_num(a), U, Z) * fock_eval(Y, W, Z, V)"),
											d.TermAs[Fun[Set[Nat], Int]](
												"λZ:set(num). fock_eval(Y, W, Z, V) * Y(J, s₁ - int_of_num(a), U, Z)"))))
							})),
						At(num_segment.FiniteBelowStrict, b.TermAs[Nat]("L + 1")),
						At(fock_space.OccupationFinite, b.TermAs[Real]("H + K - σ")),
						At(
							int_sum.Exchange.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Set[Nat]]()),
							weights,
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
							b.TermAs[Fun[Nat, Int]]("λa:num. (-int_of_num(1)) ^ a * int_of_num(binomial(L, a))"),
							b.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, W, Z, V)"),
							b.TermAs[Fun2[Nat, Set[Nat], Int]]("λa:num. λZ:set(num). Y(J, s₁ - int_of_num(a), U, Z)"))))
				channels := b.Have(
					"the signed minor is the first channel less the signed second",
					"(-int_of_num(1)) ^ (binomial(card(W), 2) + Σ_{i∈W} i) * "+
						"P(W, J) * "+
						"COND(U = V, int_of_num(1), int_of_num(0)) = "+
						"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * «Λ»(L, J, Z, V) - "+
						"(-int_of_num(1)) ^ (card(W) * card(J)) * "+
						"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * "+
						"«Λ»(L, J, U, Z)",
					By(restricted, split, firstExchanged, secondExchanged))
				first := b.Have(
					"with modes the first channel's coefficient is the signed Λ",
					"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * "+
						"COND(J = ∅, "+
						"    COND(&0 ≤ H + σ ∧ Z = V, int_of_num(1), int_of_num(0)), "+
						"    (-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * «Λ»(L, J, Z, V)) = "+
						"(-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
						"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * "+
						"«Λ»(L, J, Z, V)",
					By(
						b.Have(
							"term by term",
							"∀Z:set(num). "+
								"    fock_eval(Y, W, U, Z) * "+
								"    COND(J = ∅, "+
								"        COND(&0 ≤ H + σ ∧ Z = V, int_of_num(1), int_of_num(0)), "+
								"        (-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * «Λ»(L, J, Z, V)) = "+
								"    (-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
								"    (fock_eval(Y, W, U, Z) * «Λ»(L, J, Z, V))",
							Derive(func(d *Argument) {
								d.FixAs[Set[Nat]]("Z")
								d.Show(
									"J has modes",
									ByArith(someModes, LDef))
							})),
						At(fock_space.OccupationFinite, b.TermAs[Real]("H + K + σ")),
						At(
							int_sum.Congruence.Inst[Set[Nat]](),
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
							b.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). "+
									"    fock_eval(Y, W, U, Z) * "+
									"    COND(J = ∅, "+
									"        COND(&0 ≤ H + σ ∧ Z = V, int_of_num(1), int_of_num(0)), "+
									"        (-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * «Λ»(L, J, Z, V))"),
							b.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). "+
									"    (-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
									"    (fock_eval(Y, W, U, Z) * «Λ»(L, J, Z, V))")),
						At(
							int_sum.ScalarLeft.Inst[Set[Nat]](),
							b.TermAs[Int]("(-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i)"),
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
							b.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, W, U, Z) * «Λ»(L, J, Z, V)"))))
				second := b.Have(
					"and the second channel's is minus the signed Λ, signed again by (−1)^(|J|·|J|)",
					"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * "+
						"COND(J = ∅, "+
						"    COND(H + σ < &0 ∧ Z = U, int_of_num(1), int_of_num(0)), "+
						"    -((-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
						"        (-int_of_num(1)) ^ (card(J) * card(J)) * "+
						"        «Λ»(L, J, U, Z))) = "+
						"-((-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
						"    (-int_of_num(1)) ^ (card(J) * card(J))) * "+
						"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * "+
						"«Λ»(L, J, U, Z)",
					By(
						b.Have(
							"term by term",
							"∀Z:set(num). "+
								"    fock_eval(Y, W, Z, V) * "+
								"    COND(J = ∅, "+
								"        COND(H + σ < &0 ∧ Z = U, int_of_num(1), int_of_num(0)), "+
								"        -((-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
								"            (-int_of_num(1)) ^ (card(J) * card(J)) * "+
								"            «Λ»(L, J, U, Z))) = "+
								"    -((-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
								"        (-int_of_num(1)) ^ (card(J) * card(J))) * "+
								"    (fock_eval(Y, W, Z, V) * «Λ»(L, J, U, Z))",
							Derive(func(d *Argument) {
								d.FixAs[Set[Nat]]("Z")
								d.Show(
									"J has modes",
									ByArith(someModes, LDef))
							})),
						At(fock_space.OccupationFinite, b.TermAs[Real]("H + K - σ")),
						At(
							int_sum.Congruence.Inst[Set[Nat]](),
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
							b.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). "+
									"    fock_eval(Y, W, Z, V) * "+
									"    COND(J = ∅, "+
									"        COND(H + σ < &0 ∧ Z = U, int_of_num(1), int_of_num(0)), "+
									"        -((-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
									"            (-int_of_num(1)) ^ (card(J) * card(J)) * "+
									"            «Λ»(L, J, U, Z)))"),
							b.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). "+
									"    -((-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
									"        (-int_of_num(1)) ^ (card(J) * card(J))) * "+
									"    (fock_eval(Y, W, Z, V) * «Λ»(L, J, U, Z))")),
						At(
							int_sum.ScalarLeft.Inst[Set[Nat]](),
							b.TermAs[Int](
								"-((-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
									"    (-int_of_num(1)) ^ (card(J) * card(J)))"),
							b.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
							b.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, W, Z, V) * «Λ»(L, J, U, Z)"))))
				sign := b.TermAs[Nat]("binomial(card(J), 2) + Σ_{i∈W} i")
				signed := b.Have(
					"W and J have one count, so the channel identity carries the sign of J",
					"(-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) * "+
						"P(W, J) * "+
						"COND(U = V, int_of_num(1), int_of_num(0)) = "+
						"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * «Λ»(L, J, Z, V) - "+
						"(-int_of_num(1)) ^ (card(J) * card(J)) * "+
						"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * "+
						"«Λ»(L, J, U, Z)",
					By(channels, sameCount))
				b.Cases(b.Term("(-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) = int_of_num(1)"))
				b.When(
					"the sign is 1",
					func(c *Argument, plus Fact) {
						c.Show(
							"the channel identity as it stands",
							ByArith(signed, plus, first, second))
					})
				b.Otherwise(
					"the sign is −1",
					func(c *Argument, notPlus Fact) {
						minus := c.Have(
							"a power of −1 other than 1 is −1",
							"(-int_of_num(1)) ^ (binomial(card(J), 2) + Σ_{i∈W} i) = -int_of_num(1)",
							ByArith(notPlus, At(int_pow.NegOnePowValues, sign)))
						c.Show(
							"the channel identity with both sides negated",
							ByArith(signed, minus, first, second))
					})
			})
	}),
})}

// FermionChannels — for energies H, K ≤ M the identity on the pairs (I, U) of states of
// energy at most H and K factors through two channels, the states of energy at most
// H + K + σ and those of energy at most H + K − σ, each indexed also by (2M + 1)³ blocks.
// A block β = (w(U)·B + |I|)·B + ΣW, B = 2M + 1, holds the term of a set W of |I| sites
// of weight at most T = ⌊2H⌋: the first factor of the first channel is the integral left
// inverse Inv(|I|) of the binomial minors at (I, W) times the evaluated coefficient of W
// from U, and the second factor reads W's site sum and U's weight back off the block and
// is the coefficient of J that FermionBlock pairs with it. Collapsing the blocks
// (BlockChannel), unequal weights or sizes leave nothing; otherwise each W contributes
// Inv(I, W) times FermionBlock's minor Δ(W, J) at U, V, and the inverse sums them to the
// identity on I, J.
var FermionChannels = fermionChannelsThm{family.Add(registry.ProofEntry{
	Name: "FermionChannels",
	Key:  "prop_f68fe52ba9300017",
	Build: family.Sections(Statement{
		Binders:    "∀H K σ:real. ∀M:num.",
		Hypotheses: []string{"H ≤ &M", "K ≤ &M"},
		Conclusion: "∃F G P Q:(set(num) → set(num) → prod(set(num), num) → int). ∀I J U V:set(num). " +
			"    I ∈ occupation_states(H) ∧ " +
			"    J ∈ occupation_states(H) ∧ " +
			"    U ∈ occupation_states(K) ∧ " +
			"    V ∈ occupation_states(K) ⇒ " +
			"    COND(I = J ∧ U = V, int_of_num(1), int_of_num(0)) = " +
			"    Σ_{Z∈set_cross(occupation_states(H + K + σ), {β:num | β < (2 * M + 1) ^ 3})} F(I, U, Z) * " +
			"    G(J, V, Z) + " +
			"    Σ_{Z∈set_cross(occupation_states(H + K - σ), {β:num | β < (2 * M + 1) ^ 3})} P(I, V, Z) * " +
			"    Q(J, U, Z)",
		Abbrev: Abbrev{
			{Name: "Blocks", Text: "λc T:num. {S:set(num) | finite(S) ∧ card(S) = c ∧ fock_weight(S) ≤ T}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		factorOut := ctx.Lemma(Statement{
			Binders:    "∀X:set(A). ∀a:int. ∀b c:(A → int).",
			Hypotheses: []string{"finite(X)"},
			Conclusion: "Σ_{Z∈X} a * b(Z) * c(Z) = a * Σ_{Z∈X} b(Z) * c(Z)",
		}, func(arg *Argument, X *Expr[Set[A]], a *Expr[Int], b, c *Arrow[A, Int], finite Fact) {
			arg.Show(
				"a constant factor passes through a finite sum",
				ByArith(
					finite,
					At(int_sum.ScalarLeft.Inst[A](), a, X, arg.TermAs[Fun[A, Int]]("λZ:A. b(Z) * c(Z)")),
					At(
						int_sum.Congruence.Inst[A](),
						X,
						arg.TermAs[Fun[A, Int]]("λZ:A. a * b(Z) * c(Z)"),
						arg.TermAs[Fun[A, Int]]("λZ:A. a * (b(Z) * c(Z))"))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			H, K, σ *Expr[Real],
			M *Expr[Nat],
			boundH, boundK Fact,
		) {
			arg.Cases(arg.Term("&0 ≤ H"))
			arg.Otherwise(
				"H < 0: no state has energy at most H",
				func(b *Argument, negative Fact) {
					zero := b.Term("λA C:set(num). λp:prod(set(num), num). int_of_num(0)")
					b.Take(zero)
					b.Take(zero)
					b.Take(zero)
					b.Take(zero)
					I := b.FixAs[Set[Nat]]("I")
					b.FixAs[Set[Nat]]("J")
					b.FixAs[Set[Nat]]("U")
					b.FixAs[Set[Nat]]("V")
					held := b.Assume()
					b.Show(
						"a state of energy at most H would weigh at most 2H < 0",
						ByArith(negative, held, fock_space.OccupationWeight.At(H, I)))
				})
			arg.When(
				"H ≥ 0",
				func(b *Argument, nonneg Fact) {
					Y, modes := b.UnpackAs[Fun[Set[Nat], Fun3[Int, Set[Nat], Set[Nat], Int]]](
						fock_space.FockModesExist, "Y")
					Δ, minor := b.UnpackAs[Fun2[Set[Nat], Set[Nat], Int]](
						At(MinorsExist, b.TermAs[Fun2[Nat, Nat, Int]]("λi k:num. int_of_num(binomial(i + k, i))")), "Δ")
					T, floorT := b.ObtainAs[Nat](
						"the integer part T of 2H",
						"∃T:num. &T ≤ &2 * H ∧ &2 * H < &T + &1",
						ByArith(nonneg, At(rational.NonnegIntegerPart, b.TermAs[Real]("&2 * H"))),
						Named("T"))
					_, bounds := b.UnpackAs[Nat](At(real_archimedean.ExistsNumBounds, σ), "N")
					m, floorM := b.ObtainAs[Nat](
						"the integer part m of σ + N",
						"∃m:num. &m ≤ σ + &N ∧ σ + &N < &m + &1",
						ByArith(bounds, At(rational.NonnegIntegerPart, b.TermAs[Real]("σ + &N"))),
						Named("m"))
					s1, s1Def := b.LetAs[Int]("s₁", "int_of_num(m) - int_of_num(N)")
					floorS := b.Have(
						"so s₁ = m − N lies within one below σ",
						"real_of_int(s₁) ≤ σ ∧ σ ≤ real_of_int(s₁) + &1",
						ByArith(
							s1Def,
							floorM,
							At(real_int.SubBridge, b.TermAs[Int]("int_of_num(m)"), b.TermAs[Int]("int_of_num(N)")),
							At(real_int.OfNumBridge, m),
							At(real_int.OfNumBridge, b.TermAs[Nat]("N"))))
					invDef := b.Let("Inv", b.Term("λc:num. εR:(set(num) → set(num) → int). ∀I J:set(num). "+
						"    I ∈ «Blocks»(c, T) ∧ J ∈ «Blocks»(c, T) ⇒ "+
						"    Σ_{X∈«Blocks»(c, T)} R(I, X) * Δ(X, J) = COND(I = J, int_of_num(1), int_of_num(0))"))
					inverse := b.Have(
						"for each size c, Inv(c) is a left inverse of the "+
							"minors on the sets of c sites of weight at most T",
						Statement{
							Binders:    "∀c:num. ∀I J:set(num).",
							Hypotheses: []string{"I ∈ «Blocks»(c, T) ∧ J ∈ «Blocks»(c, T)"},
							Conclusion: "Σ_{X∈«Blocks»(c, T)} Inv(c, I, X) * Δ(X, J) = " +
								"COND(I = J, int_of_num(1), int_of_num(0))",
						},
						Derive(func(d *Argument) {
							c := d.FixAs[Nat]("c")
							_, chosen := d.ObtainChosen(
								"the left inverse at c, as Inv chooses it",
								"∃R:(set(num) → set(num) → int). ∀I J:set(num). "+
									"    I ∈ «Blocks»(c, T) ∧ J ∈ «Blocks»(c, T) ⇒ "+
									"    Σ_{X∈«Blocks»(c, T)} R(I, X) * Δ(X, J) = COND(I = J, int_of_num(1), int_of_num(0))",
								minor,
								PascalLeftInverse.At(Δ, c, T))
							d.Do(invDef.Rw())
							d.Show(
								"by the choice that defines Inv",
								By(chosen))
						}))
					gDef := b.Let("g", b.Term("λx:num. λJ V Z:set(num). "+
						"    COND(J = ∅, "+
						"        COND(&0 ≤ H + σ ∧ Z = V, int_of_num(1), int_of_num(0)), "+
						"        (-int_of_num(1)) ^ (binomial(card(J), 2) + x) * "+
						"        Σ_{a<x + Σ_{i∈J} i + card(J) - 1 + 1} (-int_of_num(1)) ^ a * "+
						"        int_of_num(binomial(x + Σ_{i∈J} i + card(J) - 1, a)) * "+
						"        Y(J, s₁ - int_of_num(a), Z, V))"))
					qDef := b.Let("q", b.Term("λx:num. λJ U Z:set(num). "+
						"    COND(J = ∅, "+
						"        COND(H + σ < &0 ∧ Z = U, int_of_num(1), int_of_num(0)), "+
						"        -((-int_of_num(1)) ^ (binomial(card(J), 2) + x) * "+
						"            (-int_of_num(1)) ^ (card(J) * card(J)) * "+
						"            Σ_{a<x + Σ_{i∈J} i + card(J) - 1 + 1} (-int_of_num(1)) ^ a * "+
						"            int_of_num(binomial(x + Σ_{i∈J} i + card(J) - 1, a)) * "+
						"            Y(J, s₁ - int_of_num(a), U, Z)))"))
					FDef := b.Let("F", b.Term("λI U:set(num). λp:prod(set(num), num). "+
						"    Σ_{W∈«Blocks»(card(I), T)} COND(snd(p) = (fock_weight(U) * (2 * M + 1) + card(I)) * (2 * M + 1) + Σ_{i∈W} i, Inv(card(I), I, W) * fock_eval(Y, W, U, fst(p)), int_of_num(0))"))
					GDef := b.Let("G", b.Term("λJ V:set(num). λp:prod(set(num), num). "+
						"    COND(div(snd(p), 2 * M + 1) = fock_weight(V) * (2 * M + 1) + card(J), "+
						"        g(rem(snd(p), 2 * M + 1), J, V, fst(p)), "+
						"        int_of_num(0))"))
					PDef := b.Let("P", b.Term("λI V:set(num). λp:prod(set(num), num). "+
						"    Σ_{W∈«Blocks»(card(I), T)} COND(snd(p) = (fock_weight(V) * (2 * M + 1) + card(I)) * (2 * M + 1) + Σ_{i∈W} i, Inv(card(I), I, W) * fock_eval(Y, W, fst(p), V), int_of_num(0))"))
					QDef := b.Let("Q", b.Term("λJ U:set(num). λp:prod(set(num), num). "+
						"    COND(div(snd(p), 2 * M + 1) = fock_weight(U) * (2 * M + 1) + card(J), "+
						"        q(rem(snd(p), 2 * M + 1), J, U, fst(p)), "+
						"        int_of_num(0))"))
					b.Take(b.Term("F"))
					b.Take(b.Term("G"))
					b.Take(b.Term("P"))
					b.Take(b.Term("Q"))
					I := b.FixAs[Set[Nat]]("I")
					J := b.FixAs[Set[Nat]]("J")
					U := b.FixAs[Set[Nat]]("U")
					V := b.FixAs[Set[Nat]]("V")
					states := b.Conjuncts(
						b.Assume(),
						"I is a state of energy at most H",
						"so is J",
						"U is a state of energy at most K",
						"so is V")
					weightI := b.Have(
						"I is a finite set of weight at most 2H",
						"finite(I) ∧ &fock_weight(I) ≤ &2 * H",
						By(states[0], fock_space.OccupationWeight.At(H, I)))
					weightJ := b.Have(
						"so is J",
						"finite(J) ∧ &fock_weight(J) ≤ &2 * H",
						By(states[1], fock_space.OccupationWeight.At(H, J)))
					weightU := b.Have(
						"U is a finite set of weight at most 2K",
						"finite(U) ∧ &fock_weight(U) ≤ &2 * K",
						By(states[2], fock_space.OccupationWeight.At(K, U)))
					weightV := b.Have(
						"so is V",
						"finite(V) ∧ &fock_weight(V) ≤ &2 * K",
						By(states[3], fock_space.OccupationWeight.At(K, V)))
					digits := b.Have(
						"the weights of U and V and the sizes of I and J are digits below 2M + 1",
						"fock_weight(U) < 2 * M + 1 ∧ "+
							"fock_weight(V) < 2 * M + 1 ∧ "+
							"card(I) < 2 * M + 1 ∧ "+
							"card(J) < 2 * M + 1",
						ByArith(
							weightI,
							weightJ,
							weightU,
							weightV,
							boundH,
							boundK,
							fock_space.FockWeightSites.At(I),
							fock_space.FockWeightSites.At(J)))
					blocks := b.Have(
						"a set of |I| sites of weight at most T weighs at most 2H, and its site sum is a digit",
						Statement{
							Binders:    "∀W:set(num).",
							Hypotheses: []string{"W ∈ «Blocks»(card(I), T)"},
							Conclusion: "finite(W) ∧ card(W) = card(I) ∧ &fock_weight(W) ≤ &2 * H ∧ Σ_{i∈W} i < 2 * M + 1",
						},
						Derive(func(d *Argument) {
							W := d.FixAs[Set[Nat]]("W")
							in := d.Assume()
							d.Show(
								"its weight, twice its site sum plus its size, is at most T ≤ 2H ≤ 2M",
								ByArith(boundH, floorT, in, fock_space.FockWeightSites.At(W)))
						}))
					energies := b.Have(
						"each such set is a state of energy at most H",
						"«Blocks»(card(I), T) ⊆ occupation_states(H)",
						BySets(blocks, At(fock_space.OccupationWeight, H)))
					finiteBlocks := b.Have(
						"so there are finitely many of them",
						"finite(«Blocks»(card(I), T))",
						By(
							energies,
							fock_space.OccupationFinite.At(H),
							At(
								finite_set.FiniteSubset.Inst[Set[Nat]](),
								b.TermAs[Set[Set[Nat]]]("«Blocks»(card(I), T)"),
								b.TermAs[Set[Set[Nat]]]("occupation_states(H)"))))
					first := b.Have(
						"the first channel pairs the blocks with G exactly when U, V weigh alike and I, J have one size",
						"Σ_{Z∈set_cross(occupation_states(H + K + σ), {β:num | β < (2 * M + 1) ^ 3})} F(I, U, Z) * "+
							"G(J, V, Z) = "+
							"COND(fock_weight(U) = fock_weight(V) ∧ card(I) = card(J), "+
							"    Σ_{W∈«Blocks»(card(I), T)} Σ_{Z∈occupation_states(H + K + σ)} Inv(card(I), I, W) * "+
							"    fock_eval(Y, W, U, Z) * "+
							"    g(Σ_{i∈W} i, J, V, Z), "+
							"    int_of_num(0))",
						Derive(func(d *Argument) {
							d.Do(FDef.Rw(), GDef.Rw())
							d.Show(
								"the blocks sit at the codes (w(U)·B + |I|)·B + ΣW, and G asks for w(V)·B + |J|",
								By(
									finiteBlocks,
									blocks,
									digits,
									fock_space.OccupationFinite.At(d.TermAs[Real]("H + K + σ")),
									BlockChannel.At(d.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
										d.TermAs[Set[Set[Nat]]]("«Blocks»(card(I), T)"),
										d.TermAs[Nat]("2 * M + 1"),
										d.TermAs[Nat]("fock_weight(U)"),
										d.TermAs[Nat]("card(I)"),
										d.TermAs[Nat]("fock_weight(V)"),
										d.TermAs[Nat]("card(J)"),
										d.TermAs[Fun[Set[Nat], Nat]]("λW:set(num). Σ_{i∈W} i"),
										d.TermAs[Fun2[Set[Nat], Set[Nat], Int]](
											"λW Z:set(num). Inv(card(I), I, W) * fock_eval(Y, W, U, Z)"),
										d.TermAs[Fun2[Nat, Set[Nat], Int]]("λx:num. λZ:set(num). g(x, J, V, Z)"))))
						}))
					second := b.Have(
						"and the second pairs them with Q exactly when V, U weigh alike and I, J have one size",
						"Σ_{Z∈set_cross(occupation_states(H + K - σ), {β:num | β < (2 * M + 1) ^ 3})} P(I, V, Z) * "+
							"Q(J, U, Z) = "+
							"COND(fock_weight(V) = fock_weight(U) ∧ card(I) = card(J), "+
							"    Σ_{W∈«Blocks»(card(I), T)} Σ_{Z∈occupation_states(H + K - σ)} Inv(card(I), I, W) * "+
							"    fock_eval(Y, W, Z, V) * "+
							"    q(Σ_{i∈W} i, J, U, Z), "+
							"    int_of_num(0))",
						Derive(func(d *Argument) {
							d.Do(PDef.Rw(), QDef.Rw())
							d.Show(
								"the blocks sit at the codes (w(V)·B + |I|)·B + ΣW, and Q asks for w(U)·B + |J|",
								By(
									finiteBlocks,
									blocks,
									digits,
									fock_space.OccupationFinite.At(d.TermAs[Real]("H + K - σ")),
									BlockChannel.At(d.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
										d.TermAs[Set[Set[Nat]]]("«Blocks»(card(I), T)"),
										d.TermAs[Nat]("2 * M + 1"),
										d.TermAs[Nat]("fock_weight(V)"),
										d.TermAs[Nat]("card(I)"),
										d.TermAs[Nat]("fock_weight(U)"),
										d.TermAs[Nat]("card(J)"),
										d.TermAs[Fun[Set[Nat], Nat]]("λW:set(num). Σ_{i∈W} i"),
										d.TermAs[Fun2[Set[Nat], Set[Nat], Int]](
											"λW Z:set(num). Inv(card(I), I, W) * fock_eval(Y, W, Z, V)"),
										d.TermAs[Fun2[Nat, Set[Nat], Int]]("λx:num. λZ:set(num). q(x, J, U, Z)"))))
						}))
					b.Cases(b.Term("fock_weight(U) = fock_weight(V) ∧ card(I) = card(J)"))
					b.Otherwise(
						"U, V weigh differently or I, J differ in size: both channels vanish, as the identity does",
						func(c *Argument, unequal Fact) {
							apart := c.Have(
								"so the pairs (I, U) and (J, V) differ",
								"¬(I = J ∧ U = V)",
								// Normalized: I = J and U = V would equate the weights and the sizes, no refutation.
								By(Normalized, unequal))
							c.Show(
								"both sides are 0",
								// Normalized: Arith declines until the negated conjunction is opened.
								ByArith(Normalized, apart, unequal, first, second))
						})
					b.When(
						"U, V weigh alike and I, J have one size",
						func(c *Argument, equal Fact) {
							perBlock := c.Have(
								"each block W carries Inv(I, W) times the minor Δ(W, J) at U, V",
								Statement{
									Binders:    "∀W:set(num).",
									Hypotheses: []string{"W ∈ «Blocks»(card(I), T)"},
									Conclusion: "Σ_{Z∈occupation_states(H + K + σ)} Inv(card(I), I, W) * " +
										"fock_eval(Y, W, U, Z) * " +
										"g(Σ_{i∈W} i, J, V, Z) + " +
										"Σ_{Z∈occupation_states(H + K - σ)} Inv(card(I), I, W) * " +
										"fock_eval(Y, W, Z, V) * " +
										"q(Σ_{i∈W} i, J, U, Z) = " +
										"COND(U = V, int_of_num(1), int_of_num(0)) * Inv(card(I), I, W) * Δ(W, J)",
								},
								Derive(func(d *Argument) {
									W := d.FixAs[Set[Nat]]("W")
									in := d.Assume()
									sized := d.Have(
										"W is finite, of the size of J, and weighs at most 2H",
										"finite(W) ∧ card(W) = card(J) ∧ &fock_weight(W) ≤ &2 * H",
										By(blocks.At(W), in, equal))
									split := d.Have(
										"FermionBlock: the minor Δ(W, J) at U, V splits over the two channels",
										"Δ(W, J) * COND(U = V, int_of_num(1), int_of_num(0)) = "+
											"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * g(Σ_{i∈W} i, J, V, Z) + "+
											"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * q(Σ_{i∈W} i, J, U, Z)",
										Derive(func(e *Argument) {
											e.Do(gDef.Rw(), qDef.Rw())
											e.Show(
												"W and J have one size and weigh at most 2H, U and V weigh alike",
												By(
													modes,
													minor,
													weightJ,
													weightU,
													weightV,
													floorS,
													sized,
													equal,
													FermionBlock.At(Y, Δ, W, J, U, V, s1, H, K, σ)))
										}))
									firstOut := d.Have(
										"Inv(I, W) comes out of the first channel's sum",
										"Σ_{Z∈occupation_states(H + K + σ)} Inv(card(I), I, W) * "+
											"fock_eval(Y, W, U, Z) * "+
											"g(Σ_{i∈W} i, J, V, Z) = "+
											"Inv(card(I), I, W) * "+
											"Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * "+
											"g(Σ_{i∈W} i, J, V, Z)",
										By(
											fock_space.OccupationFinite.At(d.TermAs[Real]("H + K + σ")),
											At(
												factorOut,
												d.TermAs[Set[Set[Nat]]]("occupation_states(H + K + σ)"),
												d.TermAs[Int]("Inv(card(I), I, W)"),
												d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, W, U, Z)"),
												d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). g(Σ_{i∈W} i, J, V, Z)"))))
									secondOut := d.Have(
										"and out of the second's",
										"Σ_{Z∈occupation_states(H + K - σ)} Inv(card(I), I, W) * "+
											"fock_eval(Y, W, Z, V) * "+
											"q(Σ_{i∈W} i, J, U, Z) = "+
											"Inv(card(I), I, W) * "+
											"Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * "+
											"q(Σ_{i∈W} i, J, U, Z)",
										By(
											fock_space.OccupationFinite.At(d.TermAs[Real]("H + K - σ")),
											At(
												factorOut,
												d.TermAs[Set[Set[Nat]]]("occupation_states(H + K - σ)"),
												d.TermAs[Int]("Inv(card(I), I, W)"),
												d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). fock_eval(Y, W, Z, V)"),
												d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). q(Σ_{i∈W} i, J, U, Z)"))))
									scaled := d.Have(
										"the split, scaled by Inv(I, W)",
										"Inv(card(I), I, W) * "+
											"(Σ_{Z∈occupation_states(H + K + σ)} fock_eval(Y, W, U, Z) * g(Σ_{i∈W} i, J, V, Z) + "+
											"    Σ_{Z∈occupation_states(H + K - σ)} fock_eval(Y, W, Z, V) * q(Σ_{i∈W} i, J, U, Z)) = "+
											"COND(U = V, int_of_num(1), int_of_num(0)) * Inv(card(I), I, W) * Δ(W, J)",
										ByArith(split))
									d.Show(
										"so the two sums add up",
										ByArith(scaled, firstOut, secondOut))
								}))
							summed := c.Have(
								"summing over the blocks",
								"Σ_{W∈«Blocks»(card(I), T)} Σ_{Z∈occupation_states(H + K + σ)} Inv(card(I), I, W) * "+
									"fock_eval(Y, W, U, Z) * "+
									"g(Σ_{i∈W} i, J, V, Z) + "+
									"Σ_{W∈«Blocks»(card(I), T)} Σ_{Z∈occupation_states(H + K - σ)} Inv(card(I), I, W) * "+
									"fock_eval(Y, W, Z, V) * "+
									"q(Σ_{i∈W} i, J, U, Z) = "+
									"Σ_{W∈«Blocks»(card(I), T)} COND(U = V, int_of_num(1), int_of_num(0)) * "+
									"Inv(card(I), I, W) * "+
									"Δ(W, J)",
								By(
									finiteBlocks,
									perBlock,
									At(
										int_sum.Add.Inst[Set[Nat]](),
										c.TermAs[Set[Set[Nat]]]("«Blocks»(card(I), T)"),
										c.TermAs[Fun[Set[Nat], Int]]("λW:set(num). "+
											"    Σ_{Z∈occupation_states(H + K + σ)} Inv(card(I), I, W) * "+
											"    fock_eval(Y, W, U, Z) * "+
											"    g(Σ_{i∈W} i, J, V, Z)"),
										c.TermAs[Fun[Set[Nat], Int]]("λW:set(num). "+
											"    Σ_{Z∈occupation_states(H + K - σ)} Inv(card(I), I, W) * "+
											"    fock_eval(Y, W, Z, V) * "+
											"    q(Σ_{i∈W} i, J, U, Z)")),
									At(
										int_sum.Congruence.Inst[Set[Nat]](),
										c.TermAs[Set[Set[Nat]]]("«Blocks»(card(I), T)"),
										c.TermAs[Fun[Set[Nat], Int]]("λW:set(num). "+
											"    Σ_{Z∈occupation_states(H + K + σ)} Inv(card(I), I, W) * "+
											"    fock_eval(Y, W, U, Z) * "+
											"    g(Σ_{i∈W} i, J, V, Z) + "+
											"    Σ_{Z∈occupation_states(H + K - σ)} Inv(card(I), I, W) * "+
											"    fock_eval(Y, W, Z, V) * "+
											"    q(Σ_{i∈W} i, J, U, Z)"),
										c.TermAs[Fun[Set[Nat], Int]]("λW:set(num). "+
											"    COND(U = V, int_of_num(1), int_of_num(0)) * Inv(card(I), I, W) * Δ(W, J)"))))
							pulled := c.Have(
								"the indicator of U = V comes out",
								"Σ_{W∈«Blocks»(card(I), T)} COND(U = V, int_of_num(1), int_of_num(0)) * "+
									"Inv(card(I), I, W) * "+
									"Δ(W, J) = "+
									"COND(U = V, int_of_num(1), int_of_num(0)) * "+
									"Σ_{W∈«Blocks»(card(I), T)} Inv(card(I), I, W) * "+
									"Δ(W, J)",
								By(
									finiteBlocks,
									At(
										factorOut,
										c.TermAs[Set[Set[Nat]]]("«Blocks»(card(I), T)"),
										c.TermAs[Int]("COND(U = V, int_of_num(1), int_of_num(0))"),
										c.TermAs[Fun[Set[Nat], Int]]("λW:set(num). Inv(card(I), I, W)"),
										c.TermAs[Fun[Set[Nat], Int]]("λW:set(num). Δ(W, J)"))))
							sites := c.Have(
								"I and J are sets of |I| sites of weight at most T",
								"I ∈ «Blocks»(card(I), T) ∧ J ∈ «Blocks»(card(I), T)",
								ByArith(weightI, weightJ, floorT, equal))
							c.Show(
								"and the left inverse sums Inv(I, W) Δ(W, J) to the identity on I, J",
								ByArith(inverse.At(c.TermAs[Nat]("card(I)"), I, J), sites, first, second, equal, summed, pulled))
						})
				})
		})
	}),
})}
