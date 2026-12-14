// The shuffle product of forms. Proved here: the wedge of a p-form and a q-form
// is a (p + q)-form, it commutes with normalizing to a smaller set, and wedging on
// the left with a degree-0 factor multiplies by that factor's value. The laws that
// make forms a graded commutative algebra (bilinearity, associativity, graded
// commutativity and the unit) are stated here as cards.

package vec_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// permutation is the Go type of a permutation of the column indices, the
// type a shuffle has.
type permutation = symmetric_group.Permutation[Nat]

// ShuffleAdjacentTransposition — exchanging two consecutive values l and
// l + 1 that a (p, q)-shuffle does not place in order inside one block gives
// a shuffle again. The exchange τ is a permutation of the columns below
// p + q, and it keeps the order of any two values except l < l + 1, so τ·s
// still increases on each block.
var ShuffleAdjacentTransposition = shuffleAdjacentTranspositionThm{family.Add(registry.ProofEntry{
	Name: "ShuffleAdjacentTransposition",
	Key:  "prop_9aa2afee02fece48",
	Build: family.Theorem(Statement{
		Binders: "∀p q l:num. ∀s:permutation(num).",
		Hypotheses: []string{
			"s ∈ «shuffles»",
			"l + 1 < p + q",
			"¬(∃i j:num. i < j ∧ j < p ∧ permutation_map(s, i) = l ∧ permutation_map(s, j) = l + 1)",
			"¬(∃i j:num. i < j ∧ j < q ∧ permutation_map(s, p + i) = l ∧ permutation_map(s, p + j) = l + 1)",
		},
		Conclusion: "transposition(l, l + 1) * s ∈ «shuffles»",
	}, func(
		a *Argument,
		p, q, l *Expr[Nat],
		s *Expr[permutation],
		shuffle, bound, apartFirst, apartSecond Fact,
	) {
		tau := a.TermAs[permutation]("transposition(l, l + 1)")
		columns := a.TermAs[Set[Nat]]("{j:num | j < p + q}")
		order := a.Have(
			"τ keeps the order of two values unless they are l < l + 1",
			Statement{
				Binders:    "∀a b:num.",
				Hypotheses: []string{"a < b", "¬(a = l ∧ b = l + 1)"},
				Conclusion: "permutation_map(transposition(l, l + 1), a) < " +
					"permutation_map(transposition(l, l + 1), b)",
			},
			ByArith(symmetric_group.MapTransposition))
		parts := a.Conjuncts(
			shuffle,
			"s permutes the columns below p + q",
			"s increases on the first block",
			"s increases on the second block")
		below := a.Have(
			"l lies below p + q",
			"l < p + q",
			ByArith(bound))
		permutes := a.Have(
			"τ·s permutes the columns below p + q: their permutations are a subgroup holding τ",
			"transposition(l, l + 1) * s ∈ symmetric_group({j:num | j < p + q})",
			By(
				below,
				bound,
				parts[0],
				group.SubgroupMul.At(
					a.TermAs[group.GroupOps[permutation]]("permutation_group"),
					a.TermAs[Set[permutation]]("symmetric_group({j:num | j < p + q})"),
					tau,
					s),
				symmetric_group.SymmetricGroupSubgroup.At(columns),
				symmetric_group.TranspositionInSymmetricGroup.At(columns, l, a.TermAs[Nat]("l + 1"))))
		first := a.Have(
			"τ·s increases on the first block, which does not hold l and l + 1 in order",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < j", "j < p"},
				Conclusion: "permutation_map(transposition(l, l + 1) * s, i) < " +
					"permutation_map(transposition(l, l + 1) * s, j)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				inBlock := b.Assume()
				b.Show(
					"s keeps i, j in order, and τ keeps their values in order",
					By(
						inBlock,
						apartFirst,
						parts[1].At(i, j),
						order.At(b.TermAs[Nat]("permutation_map(s, i)"), b.TermAs[Nat]("permutation_map(s, j)")),
						symmetric_group.MapCompose.At(tau, s, i),
						symmetric_group.MapCompose.At(tau, s, j)))
			}))
		second := a.Have(
			"τ·s increases on the second block, which does not hold l and l + 1 in order",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"p ≤ i", "i < j", "j < p + q"},
				Conclusion: "permutation_map(transposition(l, l + 1) * s, i) < " +
					"permutation_map(transposition(l, l + 1) * s, j)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				inBlock := b.Assume()
				offsets := b.Have(
					"i and j are the positions i − p < j − p of the second block",
					"p + (i - p) = i ∧ p + (j - p) = j ∧ i - p < j - p ∧ j - p < q",
					ByArith(inBlock))
				b.Show(
					"s keeps i, j in order, and τ keeps their values in order",
					By(
						inBlock,
						offsets,
						apartSecond,
						parts[2].At(i, j),
						order.At(b.TermAs[Nat]("permutation_map(s, i)"), b.TermAs[Nat]("permutation_map(s, j)")),
						symmetric_group.MapCompose.At(tau, s, i),
						symmetric_group.MapCompose.At(tau, s, j)))
			}))
		a.Show(
			"so τ·s is a shuffle",
			By(permutes, first, second))
	}),
})}

// WedgeForm — the shuffle product of a p-form and a q-form is a
// (p + q)-form. On U the wedge is the finite real sum, over the (p, q)-shuffles
// s, of the sign of s times α at the columns of the first block times β at
// those of the second, and FormFromAlternating asks four things of it beside
// U open and the wedge zero off U. Each term is a product of smooth functions
// of the point. A term reads only the n × (p + q) block. A column is read by
// exactly one of the two factors, which is linear in it while the other
// ignores it. And when columns j and j + 1 are equal, a term with j and j + 1
// in one block has a factor with two equal columns, while τ = (j j+1) pairs
// each other shuffle with one of the opposite sign and the same frames, so the
// terms cancel (real_sum.SumInvolutionCancels).
var WedgeForm = wedgeFormThm{family.Add(registry.ProofEntry{
	Name: "WedgeForm",
	Key:  "prop_d5c8899ff962edb0",
	Build: family.Sections(Statement{
		Binders:    "∀n p q:num. ∀U:set(num → real). ∀α β:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, p, α)", "vec_form_on⟨n⟩(U, q, β)"},
		Conclusion: "vec_form_on⟨n⟩(U, p + q, vec_form_wedge⟨n⟩(U, p, q, α, β))",
		Abbrev: Abbrev{
			{Name: "term", Text: "λx:(num → real). λP:(num → num → real). λs:permutation(num). " +
				"    «sign»(s) * α(x, «first block»(P, s)) * β(x, «second block»(P, s))"}},
	}, func(ctx *Script, headline string) *GoalStackNode {
		columnIgnored := ctx.Lemma(Statement{
			Binders: "∀n k:num. " +
				"∀U:set(num → real). " +
				"∀ω:((num → real) → (num → num → real) → real). " +
				"∀x:(num → real). " +
				"∀σ:(num → num). " +
				"∀P:(num → num → real). " +
				"∀j:num. " +
				"∀w:(num → real).",
			Hypotheses: []string{
				"vec_form_on⟨n⟩(U, k, ω)",
				"∀r:num. r < k ⇒ σ(r) ≠ j",
			},
			Conclusion: "ω(x, «selected»(«with column»(P, j, w))) = ω(x, «selected»(P))",
			Abbrev: Abbrev{
				{Name: "selected", Text: "λQ:(num → num → real). λi:num. λl:num. " +
					"    COND(i < n ∧ l < k, Q(i, σ(l)), &0)"},
			},
		}, func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Arrow[Nat, Real],
			σ *Arrow[Nat, Nat],
			P *Arrow2[Nat, Nat, Real],
			j *Expr[Nat],
			w *Arrow[Nat, Real],
			form, missed Fact,
		) {
			agree := a.Have(
				"the two frames agree on the block, since σ never selects column j",
				"∀i l:num. i < n ∧ l < k ⇒ «selected»(«with column»(P, j, w), i, l) = «selected»(P, i, l)",
				By(missed))
			a.Show(
				"so ω takes one value at both",
				By(agree, form, FormAlternating.At(n, k, U, ω, x)))
		})
		columnLinear := ctx.Lemma(Statement{
			Binders: "∀n k:num. " +
				"∀U:set(num → real). " +
				"∀ω:((num → real) → (num → num → real) → real). " +
				"∀x:(num → real). " +
				"∀σ:(num → num). " +
				"∀P:(num → num → real). " +
				"∀j t:num. " +
				"∀u v:(num → real). " +
				"∀c:real.",
			Hypotheses: []string{
				"vec_form_on⟨n⟩(U, k, ω)",
				"t < k",
				"σ(t) = j",
				"∀r:num. r < k ∧ σ(r) = j ⇒ r = t",
			},
			Conclusion: "ω(x, «selected»(«with column»(P, j, λi:num. c * u(i) + v(i)))) = " +
				"c * ω(x, «selected»(«with column»(P, j, u))) + ω(x, «selected»(«with column»(P, j, v)))",
			Abbrev: Abbrev{
				{Name: "selected", Text: "λQ:(num → num → real). λi:num. λl:num. " +
					"    COND(i < n ∧ l < k, Q(i, σ(l)), &0)"},
			},
		}, func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Arrow[Nat, Real],
			σ *Arrow[Nat, Nat],
			P *Arrow2[Nat, Nat, Real],
			j, t *Expr[Nat],
			u, v *Arrow[Nat, Real],
			c *Expr[Real],
			form, position, value, only Fact,
		) {
			reading := a.Have(
				"ω reads column j of P through σ as column t of the frame σ selects",
				"∀z:(num → real). "+
					"    ω(x, «selected»(«with column»(P, j, z))) = "+
					"    ω(x, λi:num. λl:num. COND(l = t, z(i), «selected»(P, i, l)))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("z")
					agree := b.Have(
						"the two frames agree on the block: σ selects j at t and nowhere else",
						Statement{
							Binders:    "∀i l:num.",
							Hypotheses: []string{"i < n", "l < k"},
							Conclusion: "«selected»(«with column»(P, j, z), i, l) = COND(l = t, z(i), «selected»(P, i, l))",
						},
						By(only, value))
					b.Show(
						"so ω takes one value at both",
						By(agree, form, FormAlternating.At(n, k, U, ω, x)))
				}))
			a.Show(
				"and ω is linear in column t",
				By(
					reading.At(a.TermAs[Fun[Nat, Real]]("λi:num. c * u(i) + v(i)")),
					reading.At(u),
					reading.At(v),
					position,
					form,
					FormAlternating.At(n, k, U, ω, x)))
		})
		columnRepeated := ctx.Lemma(Statement{
			Binders: "∀n k:num. " +
				"∀U:set(num → real). " +
				"∀ω:((num → real) → (num → num → real) → real). " +
				"∀x:(num → real). " +
				"∀σ:(num → num). " +
				"∀P:(num → num → real). " +
				"∀i m:num.",
			Hypotheses: []string{
				"vec_form_on⟨n⟩(U, k, ω)",
				"i < m",
				"m < k",
				"∀r:num. r < n ⇒ P(r, σ(i)) = P(r, σ(m))",
			},
			Conclusion: "ω(x, «selected»(P)) = &0",
			Abbrev: Abbrev{
				{Name: "selected", Text: "λQ:(num → num → real). λi:num. λl:num. " +
					"    COND(i < n ∧ l < k, Q(i, σ(l)), &0)"},
			},
		}, func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Arrow[Nat, Real],
			σ *Arrow[Nat, Nat],
			P *Arrow2[Nat, Nat, Real],
			i, m *Expr[Nat],
			form, before, inside, equal Fact,
		) {
			same := a.Have(
				"columns i and m of the selected frame are the equal columns σ(i) and σ(m) of P",
				"∀r:num. r < n ⇒ «selected»(P, r, i) = «selected»(P, r, m)",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					row := b.Assume()
					b.Show(
						"both lie in the block",
						ByArith(before, inside, row, equal.At(r)))
				}))
			a.Show(
				"so ω vanishes there",
				By(same, before, inside, form, FormAlternating.At(n, k, U, ω, x)))
		})
		termLinear := ctx.Lemma(Statement{
			Binders: "∀n p q:num. " +
				"∀U:set(num → real). " +
				"∀α β:((num → real) → (num → num → real) → real). " +
				"∀x:(num → real). " +
				"∀P:(num → num → real). " +
				"∀j:num. " +
				"∀u v:(num → real). " +
				"∀c:real. " +
				"∀s:permutation(num).",
			Hypotheses: []string{
				"vec_form_on⟨n⟩(U, p, α)",
				"vec_form_on⟨n⟩(U, q, β)",
				"j < p + q",
				"s ∈ «shuffles»",
			},
			Conclusion: "«term»(x, «with column»(P, j, λi:num. c * u(i) + v(i)), s) = " +
				"c * «term»(x, «with column»(P, j, u), s) + «term»(x, «with column»(P, j, v), s)",
		}, func(
			a *Argument,
			n, p, q *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			α, β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Arrow[Nat, Real],
			P *Arrow2[Nat, Nat, Real],
			j *Expr[Nat],
			u, v *Arrow[Nat, Real],
			c *Expr[Real],
			s *Expr[permutation],
			formα, formβ, bound, shuffle Fact,
		) {
			parts := a.Conjuncts(
				shuffle,
				"s permutes the columns below p + q",
				"s increases on the first block",
				"s increases on the second block")
			t, position := a.ObtainAs[Nat](
				"some position t carries column j",
				"∃t:num. t < p + q ∧ permutation_map(s, t) = j",
				BySets(
					bound,
					parts[0],
					symmetric_group.SymmetricGroupMapsOnto.At(a.TermAs[Set[Nat]]("{i:num | i < p + q}"), s)))
			only := a.Have(
				"and only t, s being one to one",
				"∀r:num. permutation_map(s, r) = j ⇒ r = t",
				BySets(
					position,
					symmetric_group.MapBijective.At(s),
					functions.InjectiveOnDef.At(
						a.TermAs[Set[Nat]]("𝕌"), a.TermAs[Fun[Nat, Nat]]("permutation_map(s)"))))
			combined := a.TermAs[Fun[Nat, Real]]("λi:num. c * u(i) + v(i)")
			firstColumns := a.TermAs[Fun[Nat, Nat]]("permutation_map(s)")
			secondColumns := a.TermAs[Fun[Nat, Nat]]("λm:num. permutation_map(s, p + m)")
			a.Cases(a.Term("t < p"))
			a.When(
				"column j lies in the first block: α reads it linearly and β does not read it",
				func(b *Argument, first Fact) {
					missed := b.Have(
						"no position of the second block carries j",
						"∀r:num. r < q ⇒ permutation_map(s, p + r) ≠ j",
						ByArith(only, first))
					linear := b.Have(
						"α is linear in column j",
						"α(x, «first block»(«with column»(P, j, λi:num. c * u(i) + v(i)), s)) = "+
							"c * α(x, «first block»(«with column»(P, j, u), s)) + "+
							"α(x, «first block»(«with column»(P, j, v), s))",
						By(only, first, position, formα, At(columnLinear, n, p, U, α, x, firstColumns, P, j, t, u, v, c)))
					b.Show(
						"and β is constant in it, so the term is linear",
						linear.Rw(),
						ByArith(
							missed,
							formβ,
							At(columnIgnored, n, q, U, β, x, secondColumns, P, j, combined),
							At(columnIgnored, n, q, U, β, x, secondColumns, P, j, u),
							At(columnIgnored, n, q, U, β, x, secondColumns, P, j, v)))
				})
			a.Otherwise(
				"column j lies in the second block: β reads it linearly and α does not read it",
				func(b *Argument, second Fact) {
					offset := b.Have(
						"it is position t − p of the second block, and the only one there",
						"t - p < q ∧ "+
							"permutation_map(s, p + (t - p)) = j ∧ "+
							"(∀r:num. r < q ∧ permutation_map(s, p + r) = j ⇒ r = t - p)",
						ByArith(second, only, position))
					missed := b.Have(
						"no position of the first block carries j",
						"∀r:num. r < p ⇒ permutation_map(s, r) ≠ j",
						ByArith(second, only))
					linear := b.Have(
						"β is linear in column j",
						"β(x, «second block»(«with column»(P, j, λi:num. c * u(i) + v(i)), s)) = "+
							"c * β(x, «second block»(«with column»(P, j, u), s)) + "+
							"β(x, «second block»(«with column»(P, j, v), s))",
						By(
							offset,
							formβ,
							At(columnLinear, n, q, U, β, x, secondColumns, P, j, b.TermAs[Nat]("t - p"), u, v, c)))
					b.Show(
						"and α is constant in it, so the term is linear",
						linear.Rw(),
						ByArith(
							missed,
							formα,
							At(columnIgnored, n, p, U, α, x, firstColumns, P, j, combined),
							At(columnIgnored, n, p, U, α, x, firstColumns, P, j, u),
							At(columnIgnored, n, p, U, α, x, firstColumns, P, j, v)))
				})
		})
		pairing := ctx.Lemma(Statement{
			Binders: "∀n p q:num. " +
				"∀U:set(num → real). " +
				"∀α β:((num → real) → (num → num → real) → real). " +
				"∀x:(num → real). " +
				"∀P:(num → num → real). " +
				"∀j:num. " +
				"∀s:permutation(num).",
			Hypotheses: []string{
				"vec_form_on⟨n⟩(U, p, α)",
				"vec_form_on⟨n⟩(U, q, β)",
				"j + 1 < p + q",
				"∀i:num. P(i, j) = P(i, j + 1)",
				"s ∈ «shuffles»",
				"«term»(x, P, s) ≠ &0",
			},
			Conclusion: "transposition(j, j + 1) * s ∈ «shuffles» ∧ " +
				"transposition(j, j + 1) * (transposition(j, j + 1) * s) = s ∧ " +
				"«term»(x, P, transposition(j, j + 1) * s) = -«term»(x, P, s)",
		}, func(
			a *Argument,
			n, p, q *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			α, β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Arrow[Nat, Real],
			P *Arrow2[Nat, Nat, Real],
			j *Expr[Nat],
			s *Expr[permutation],
			formα, formβ, bound, equal, shuffle, surviving Fact,
		) {
			tau := a.TermAs[permutation]("transposition(j, j + 1)")
			next := a.TermAs[Nat]("j + 1")
			factors := a.Have(
				"neither factor of the term vanishes",
				"α(x, «first block»(P, s)) ≠ &0 ∧ β(x, «second block»(P, s)) ≠ &0",
				ByArith(surviving))
			firstColumns := a.TermAs[Fun[Nat, Nat]]("permutation_map(s)")
			secondColumns := a.TermAs[Fun[Nat, Nat]]("λm:num. permutation_map(s, p + m)")
			firstVanishes := a.Have(
				"α vanishes when the first block holds j and j + 1 in order: its frame has two equal columns",
				Statement{
					Binders: "∀i m:num.",
					Hypotheses: []string{
						"i < m",
						"m < p",
						"permutation_map(s, i) = j",
						"permutation_map(s, m) = j + 1",
					},
					Conclusion: "α(x, «first block»(P, s)) = &0",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					m := b.FixAs[Nat]("m")
					pair := b.Assume()
					b.Show(
						"the columns s selects at i and m are P's equal columns j and j + 1",
						By(pair, equal, formα, At(columnRepeated, n, p, U, α, x, firstColumns, P, i, m)))
				}))
			secondVanishes := a.Have(
				"β vanishes when the second block holds j and j + 1 in order: its frame has two equal columns",
				Statement{
					Binders: "∀i m:num.",
					Hypotheses: []string{
						"i < m",
						"m < q",
						"permutation_map(s, p + i) = j",
						"permutation_map(s, p + m) = j + 1",
					},
					Conclusion: "β(x, «second block»(P, s)) = &0",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					m := b.FixAs[Nat]("m")
					pair := b.Assume()
					b.Show(
						"the columns s selects at p + i and p + m are P's equal columns j and j + 1",
						By(pair, equal, formβ, At(columnRepeated, n, q, U, β, x, secondColumns, P, i, m)))
				}))
			apart := a.Have(
				"so neither block holds j and j + 1 in order",
				"¬(∃i m:num. i < m ∧ m < p ∧ permutation_map(s, i) = j ∧ permutation_map(s, m) = j + 1) ∧ "+
					"¬(∃i m:num. i < m ∧ m < q ∧ permutation_map(s, p + i) = j ∧ permutation_map(s, p + m) = j + 1)",
				By(firstVanishes, secondVanishes, factors))
			stays := a.Have(
				"so τ·s is again a shuffle",
				"transposition(j, j + 1) * s ∈ «shuffles»",
				By(bound, shuffle, apart, At(ShuffleAdjacentTransposition, p, q, j, s)))
			undo := a.Have(
				"τ undoes itself",
				"transposition(j, j + 1) * (transposition(j, j + 1) * s) = s",
				By(
					group.Assoc.Read(symmetric_group.SymmetricGroup).At(tau, tau, s),
					symmetric_group.TranspositionSelfInverse.At(j, next),
					group.LeftIdentity.Read(symmetric_group.SymmetricGroup).At(s)))
			swapped := a.Have(
				"exchanging columns j and j + 1 leaves every entry of P where it is",
				"∀r y:num. P(r, permutation_map(transposition(j, j + 1), y)) = P(r, y)",
				By(equal, symmetric_group.MapTransposition))
			sign := a.Have(
				"τ·s has the opposite sign",
				"«sign»(transposition(j, j + 1) * s) = -«sign»(s)",
				ByArith(
					bound,
					shuffle,
					symmetric_group.ParityAfterTransposition.At(a.TermAs[Nat]("p + q"), j, next, s)))
			opposite := a.Have(
				"τ·s reads the frames s reads, with the opposite sign",
				"«term»(x, P, transposition(j, j + 1) * s) = -«term»(x, P, s)",
				Simp(Fwd(symmetric_group.MapCompose), Fwd(swapped)),
				ByArith(sign))
			a.Show(
				"so τ pairs s with a shuffle whose term is the opposite",
				By(stays, undo, opposite))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n, p, q *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			α, β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			formα, formβ Fact,
		) {
			shuffles := a.TermAs[Set[permutation]]("«shuffles»")
			finite := a.Have(
				"the shuffles are finitely many: they are permutations of the columns below p + q",
				"finite(«shuffles»)",
				By(
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("p + q")),
					symmetric_group.SymmetricGroupFinite.At(a.TermAs[Set[Nat]]("{j:num | j < p + q}")),
					finite_set.FiniteRestrict.At(
						a.TermAs[Set[permutation]]("symmetric_group({j:num | j < p + q})"),
						a.TermAs[Set[permutation]](
							"λs:permutation(num). "+
								"    (∀i j:num. i < j ∧ j < p ⇒ permutation_map(s, i) < permutation_map(s, j)) ∧ "+
								"    (∀i j:num. p ≤ i ∧ i < j ∧ j < p + q ⇒ permutation_map(s, i) < permutation_map(s, j))"))))
			expansion := a.Have(
				"on U the wedge is the real sum of its terms over the shuffles",
				Statement{
					Binders:    "∀x:(num → real). ∀P:(num → num → real).",
					Hypotheses: []string{"x ∈ U"},
					Conclusion: "vec_form_wedge⟨n⟩(U, p, q, α, β, x, P) = Σ_{s∈«shuffles»} «term»(x, P, s)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun2[Nat, Nat, Real]]("P")
					b.Assume()
					b.Show(
						"the module sum of the definition is the real sum, the shuffles being finitely many",
						Simp(Fwd(WedgeDef), Fwd(real_ring.RealRingDef)),
						By(
							finite,
							real_sum.RealModuleSum.At(
								b.TermAs[Fun[permutation, Real]]("λs:permutation(num). «term»(x, P, s)"), shuffles)))
				}))
			open := a.Have(
				"U is open",
				"U ∈ euclidean_topology(n)",
				By(formα, FormOnDef))
			smooth := a.Have(
				"at every frame the wedge is smooth on U",
				"∀P:(num → num → real). "+
					"    vec_smooth_on⟨n⟩(U, λx:(num → real). vec_form_wedge⟨n⟩(U, p, q, α, β, x, P))",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[Nat, Nat, Real]]("P")
					terms := b.Have(
						"each term is a constant sign times two values of forms at fixed frames",
						"∀s:permutation(num). vec_smooth_on⟨n⟩(U, λx:(num → real). «term»(x, P, s))",
						Derive(func(c *Argument) {
							c.FixAs[permutation]("s")
							c.Show(
								"a product of smooth functions is smooth",
								By(
									open,
									formα,
									formβ,
									euclidean_topology.OpenSubsetSpace.At(n, U),
									vec_smooth.SmoothConst.At(n, U, c.TermAs[Real]("«sign»(s)")),
									FormValueSmooth.At(n, p, U, α, c.TermAs[Fun2[Nat, Nat, Real]]("«first block»(P, s)")),
									FormValueSmooth.At(n, q, U, β, c.TermAs[Fun2[Nat, Nat, Real]]("«second block»(P, s)")),
									vec_smooth.SmoothMul.At(
										n,
										U,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). «sign»(s)"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). α(x, «first block»(P, s))")),
									vec_smooth.SmoothMul.At(
										n,
										U,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). «sign»(s) * α(x, «first block»(P, s))"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). β(x, «second block»(P, s))"))))
						}))
					b.Show(
						"so is their finite sum, which is the wedge on U",
						By(
							finite,
							expansion,
							terms,
							open,
							vec_smooth.SmoothSetSum.At(
								n,
								U,
								shuffles,
								b.TermAs[Fun2[permutation, Fun[Nat, Real], Real]](
									"λs:permutation(num). λx:(num → real). «term»(x, P, s)")),
							vec_smooth.SmoothCongruence.At(
								n,
								U,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). Σ_{s∈«shuffles»} «term»(x, P, s)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). vec_form_wedge⟨n⟩(U, p, q, α, β, x, P)"))))
				}))
			zero := a.Have(
				"off U the wedge is zero by its definition",
				"∀x:(num → real). ∀P:(num → num → real). x ∉ U ⇒ vec_form_wedge⟨n⟩(U, p, q, α, β, x, P) = &0",
				By(WedgeDef))
			block := a.Have(
				"the wedge reads a frame only in its n × (p + q) block",
				Statement{
					Binders: "∀x:(num → real). ∀P Q:(num → num → real).",
					Hypotheses: []string{
						"x ∈ U",
						"∀i j:num. i < n ∧ j < p + q ⇒ P(i, j) = Q(i, j)",
					},
					Conclusion: "vec_form_wedge⟨n⟩(U, p, q, α, β, x, P) = vec_form_wedge⟨n⟩(U, p, q, α, β, x, Q)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
					Q := b.FixAs[Fun2[Nat, Nat, Real]]("Q")
					premises := b.Conjuncts(
						b.Assume(),
						"x lies in U",
						"P and Q agree on the block")
					termwise := b.Have(
						"each term reads P and Q only inside the block, where they agree",
						"∀s:permutation(num). s ∈ «shuffles» ⇒ «term»(x, P, s) = «term»(x, Q, s)",
						Derive(func(c *Argument) {
							s := c.FixAs[permutation]("s")
							shuffle := c.Assume()
							through := c.Have(
								"s sends a column below p + q to a column below p + q",
								"∀i m:num. i < n ∧ m < p + q ⇒ P(i, permutation_map(s, m)) = Q(i, permutation_map(s, m))",
								By(
									premises[1],
									shuffle,
									At(symmetric_group.SymmetricGroupMapsInto, c.TermAs[Set[Nat]]("{j:num | j < p + q}"), s)))
							firstAgree := c.Have(
								"so the frames α reads agree on its block",
								"∀i m:num. i < n ∧ m < p ⇒ «first block»(P, s, i, m) = «first block»(Q, s, i, m)",
								ByArith(through))
							secondAgree := c.Have(
								"and so do the frames β reads",
								"∀i m:num. i < n ∧ m < q ⇒ «second block»(P, s, i, m) = «second block»(Q, s, i, m)",
								ByArith(through))
							factors := c.Have(
								"so α and β take the same values",
								"α(x, «first block»(P, s)) = α(x, «first block»(Q, s)) ∧ "+
									"β(x, «second block»(P, s)) = β(x, «second block»(Q, s))",
								By(
									firstAgree,
									secondAgree,
									formα,
									formβ,
									FormAlternating.At(n, p, U, α, x),
									FormAlternating.At(n, q, U, β, x)))
							c.Show(
								"and the two terms are one",
								By(factors))
						}))
					b.Show(
						"so the two sums over the shuffles are equal",
						By(
							premises[0],
							termwise,
							expansion.At(x, P),
							expansion.At(x, Q),
							real_sum.Congruence.At(
								shuffles,
								b.TermAs[Fun[permutation, Real]]("λs:permutation(num). «term»(x, P, s)"),
								b.TermAs[Fun[permutation, Real]]("λs:permutation(num). «term»(x, Q, s)"))))
				}))
			linear := a.Have(
				"the wedge is linear in each column",
				Statement{
					Binders: "∀x:(num → real). ∀P:(num → num → real). ∀j:num. ∀u v:(num → real). ∀c:real.",
					Hypotheses: []string{
						"x ∈ U",
						"j < p + q",
					},
					Conclusion: "vec_form_wedge⟨n⟩(U, " +
						"    p, " +
						"    q, " +
						"    α, " +
						"    β, " +
						"    x, " +
						"    λi:num. λl:num. COND(l = j, c * u(i) + v(i), P(i, l))) = " +
						"c * vec_form_wedge⟨n⟩(U, p, q, α, β, x, λi:num. λl:num. COND(l = j, u(i), P(i, l))) + " +
						"vec_form_wedge⟨n⟩(U, p, q, α, β, x, λi:num. λl:num. COND(l = j, v(i), P(i, l)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
					j := b.FixAs[Nat]("j")
					u := b.FixAs[Fun[Nat, Real]]("u")
					v := b.FixAs[Fun[Nat, Real]]("v")
					c := b.FixAs[Real]("c")
					premises := b.Conjuncts(
						b.Assume(),
						"x lies in U",
						"j is a column below p + q")
					b.Show(
						"each term of the sum over the shuffles is linear in column j",
						CalcEq(
							Leg(
								b.TermAs[Real]("Σ_{s∈«shuffles»} «term»(x, «with column»(P, j, λi:num. c * u(i) + v(i)), s)"),
								"on U the wedge is its sum over the shuffles",
								By(
									premises[0],
									expansion.At(x, b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(P, j, λi:num. c * u(i) + v(i))")))),
							Leg(
								b.TermAs[Real](
									"Σ_{s∈«shuffles»} (c * «term»(x, «with column»(P, j, u), s) + «term»(x, «with column»(P, j, v), s))"),
								"each term is linear in column j",
								By(
									premises[1],
									formα,
									formβ,
									At(termLinear, n, p, q, U, α, β, x, P, j, u, v, c),
									real_sum.Congruence)),
							Leg(
								b.TermAs[Real](
									"c * Σ_{s∈«shuffles»} «term»(x, «with column»(P, j, u), s) + "+
										"Σ_{s∈«shuffles»} «term»(x, «with column»(P, j, v), s)"),
								"a finite sum is linear",
								By(
									finite,
									real_sum.Add.At(
										b.TermAs[Fun[permutation, Real]]("λs:permutation(num). c * «term»(x, «with column»(P, j, u), s)"),
										b.TermAs[Fun[permutation, Real]]("λs:permutation(num). «term»(x, «with column»(P, j, v), s)"),
										shuffles),
									real_sum.ScalarLeft.At(
										c,
										b.TermAs[Fun[permutation, Real]]("λs:permutation(num). «term»(x, «with column»(P, j, u), s)"),
										shuffles))),
							FinalLeg(
								"on U the two sums are the wedge again",
								By(
									premises[0],
									expansion.At(x, b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(P, j, u)")),
									expansion.At(x, b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(P, j, v)")))),
						))
				}))
			alternating := a.Have(
				"the wedge vanishes when two adjacent columns are equal",
				Statement{
					Binders: "∀x:(num → real). ∀P:(num → num → real). ∀j:num.",
					Hypotheses: []string{
						"x ∈ U",
						"j + 1 < p + q",
						"∀i:num. P(i, j) = P(i, j + 1)",
					},
					Conclusion: "vec_form_wedge⟨n⟩(U, p, q, α, β, x, P) = &0",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
					j := b.FixAs[Nat]("j")
					premises := b.Conjuncts(
						b.Assume(),
						"x lies in U",
						"j + 1 is a column below p + q",
						"columns j and j + 1 of P are equal")
					b.Show(
						"τ = (j j+1) pairs the surviving terms into opposite ones, so the sum over the shuffles cancels",
						By(
							premises[0],
							premises[1],
							premises[2],
							formα,
							formβ,
							expansion.At(x, P),
							At(pairing, n, p, q, U, α, β, x, P, j),
							At(
								real_sum.SumInvolutionCancels,
								shuffles,
								b.TermAs[Fun[permutation, permutation]]("λs:permutation(num). transposition(j, j + 1) * s"),
								b.TermAs[Fun[permutation, Real]]("λs:permutation(num). «term»(x, P, s)"))))
				}))
			a.Show(
				"so the wedge is a (p + q)-form",
				By(
					FormFromAlternating.At(
						n,
						a.TermAs[Nat]("p + q"),
						U,
						a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("vec_form_wedge⟨n⟩(U, p, q, α, β)")),
					open,
					smooth,
					zero,
					block,
					linear,
					alternating))
		})
	}),
})}

// WedgeRestrict — normalizing a wedge over U to zero off a smaller V is the
// wedge over V of the two normalized factors. At a point of V, which lies in
// U, both sides are the one shuffle sum of the factors' values there; off V
// both sides are zero.
var WedgeRestrict = wedgeRestrictThm{family.Add(registry.ProofEntry{
	Name: "WedgeRestrict",
	Key:  "prop_cfc769dfdcef3be6",
	Reading: "Neither factor need be a form and V need not be open: " +
		"the shuffle sum reads each factor only at the point itself.",
	Build: family.Theorem(Statement{
		Binders:    "∀n p q:num. ∀U V:set(num → real). ∀α β:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"V ⊆ U"},
		Conclusion: "normalize_on(V, λP:(num → num → real). &0, vec_form_wedge⟨n⟩(U, p, q, α, β)) = " +
			"vec_form_wedge⟨n⟩(V, " +
			"    p, " +
			"    q, " +
			"    normalize_on(V, λP:(num → num → real). &0, α), " +
			"    normalize_on(V, λP:(num → num → real). &0, β))",
	}, func(
		a *Argument,
		n, p, q *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		α, β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		smaller Fact,
	) {
		a.Show(
			"the two sides agree at every point and frame",
			Funext(),
			Derive(func(b *Argument) {
				b.VecFixAs[Real, DimN]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Cases(b.Term("x ∈ V"))
				b.Otherwise(
					"off V both sides are zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"by the normalization to V and by the guard of the wedge over V",
							By(outside, functions.NormalizeOnDef, WedgeDef))
					})
				b.When(
					"at a point of V both sides are the shuffle sum of α and β there",
					func(c *Argument, inV Fact) {
						inU := c.Have(
							"x lies in U",
							"x ∈ U",
							BySets(inV, smaller))
						c.Show(
							"the normalizations and both guards read the factors at x",
							Simp(Fwd(functions.NormalizeOnDef), Fwd(WedgeDef), Fwd(inV), Fwd(inU)),
							Refl())
					})
			}))
	}),
})}

// WedgeZeroFormLeft — at a point x of U, wedging a k-form β on the left with
// any α taken in degree 0 multiplies β by α's value at the empty frame. A
// (0, k)-shuffle keeps the order of all k columns, so it is the identity,
// which is even: the shuffle sum is its one term, where α reads the empty
// frame and β the n×k block of P, which is all of P that β reads.
var WedgeZeroFormLeft = wedgeZeroFormLeftThm{family.Add(registry.ProofEntry{
	Name: "WedgeZeroFormLeft",
	Key:  "prop_7473210c3e214127",
	Reading: "α need not be a form: the sole (0, k)-shuffle reads it at the empty " +
		"frame alone. β must be a k-form: the shuffle term reads β at the n×k block " +
		"of P, which is β at P only because a k-form ignores the rest of the frame.",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀α β:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, β)", "x ∈ U"},
		Conclusion: "vec_form_wedge⟨n⟩(U, 0, k, α, β, x, P) = α(x, «empty frame») * β(x, P)",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		α, β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		x *Arrow[Nat, Real],
		P *Expr[Fun2[Nat, Nat, Real]],
		form, inU Fact,
	) {
		identity := a.TermAs[permutation]("permutation_identity")
		sole := a.Have(
			"the identity is the only (0, k)-shuffle: a shuffle keeps the order of the k columns",
			"{s:permutation(num) | "+
				"    s ∈ symmetric_group({j:num | j < 0 + k}) ∧ "+
				"    (∀i j:num. i < j ∧ j < 0 ⇒ permutation_map(s, i) < permutation_map(s, j)) ∧ "+
				"    (∀i j:num. 0 ≤ i ∧ i < j ∧ j < 0 + k ⇒ permutation_map(s, i) < permutation_map(s, j))} = "+
				"{permutation_identity}",
			BySets(
				At(symmetric_group.IncreasingPermutationIdentity, a.TermAs[Nat]("0 + k")),
				nat_order.ZeroLessEq,
				nat_order.LessThanZeroClause,
				symmetric_group.InSymmetricGroup.Inst[Nat](),
				symmetric_group.MapIdentity.Inst[Nat]()))
		single := a.Have(
			"a real sum over the identity alone is its term there",
			"∀F:(permutation(num) → real). "+
				"    module_sum(real_add, &0, {permutation_identity}, F) = F(permutation_identity)",
			a.ForEach(func(F *Expr[Fun[permutation, Real]]) Action {
				return BySets(finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(real_ring.CommRingOn)).At(
					a.TermAs[Set[permutation]]("{permutation_identity}"), identity, F))
			}))
		block := a.Have(
			"β reads P only in its n×k block",
			"β(x, «cut»(P, k)) = β(x, P)",
			By(form, FormAlternating.At(n, k, U, β, x)))
		a.Show(
			"so the shuffle sum is its term at the even identity, α at the empty frame times β at P",
			Unfold(WedgeDef),
			sole.Rw(),
			Simp(
				Fwd(inU),
				Fwd(single),
				Fwd(symmetric_group.MapIdentity),
				Fwd(symmetric_group.PermutationIdentityEven),
				Fwd(nat_order.LessThanZeroClause),
				Fwd(nat_arith.AddLeftZeroClause),
				Fwd(block),
				Fwd(real_construction.MulLeftId)),
			Refl())
	}),
})}

var WedgeBilinear = wedgeBilinearThm{family.Add(registry.ProofEntry{
	Name: "WedgeBilinear",
	Key:  "prop_2061c61b6d5e03c",
	Deps: []registry.EntryLike{WedgeForm, FormModule, WedgeDef},
	Build: family.Card(Statement{
		Binders:    "∀n p q:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "bilinear_map(real_ring, " +
			"    vec_form_module⟨n⟩(U, p), " +
			"    vec_form_module⟨n⟩(U, q), " +
			"    vec_form_module⟨n⟩(U, p + q), " +
			"    vec_form_wedge⟨n⟩(U, p, q))",
	},
		"Distribute the finite shuffle sum through pointwise addition and scalar "+
			"multiplication in either factor. WedgeForm gives the target carrier, and "+
			"FormModule supplies the three module structures required by bilinear_map."),
})}

var WedgeAssociative = wedgeAssociativeThm{family.Add(registry.ProofEntry{
	Name: "WedgeAssociative",
	Key:  "prop_7c673f2a0e0b2398",
	Deps: []registry.EntryLike{WedgeForm, WedgeDef},
	Build: family.Card(Statement{
		Binders: "∀n p q r:num. ∀U:set(num → real). ∀α β γ:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"vec_form_on⟨n⟩(U, p, α)",
			"vec_form_on⟨n⟩(U, q, β)",
			"vec_form_on⟨n⟩(U, r, γ)",
		},
		Conclusion: "vec_form_wedge⟨n⟩(U, p + q, r, vec_form_wedge⟨n⟩(U, p, q, α, β), γ) = " +
			"vec_form_wedge⟨n⟩(U, p, q + r, α, vec_form_wedge⟨n⟩(U, q, r, β, γ))",
	},
		"Both iterated sums index ordered partitions of the columns into three increasing "+
			"blocks of sizes p, q and r. The bijection between the two nestings preserves the "+
			"product of permutation signs and the three evaluations; normalization agrees outside U."),
})}

var WedgeGradedCommutative = wedgeGradedCommutativeThm{family.Add(registry.ProofEntry{
	Name: "WedgeGradedCommutative",
	Key:  "prop_7cdf6c58bd206e6e",
	Deps: []registry.EntryLike{WedgeDef},
	Build: family.Card(Statement{
		Binders:    "∀n p q:num. ∀U:set(num → real). ∀α β:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, p, α)", "vec_form_on⟨n⟩(U, q, β)"},
		Conclusion: "vec_form_wedge⟨n⟩(U, p, q, α, β) = " +
			"(λx:(num → real). λP:(num → num → real). (-&1)^(p * q) * vec_form_wedge⟨n⟩(U, q, p, β, α, x, P))",
	},
		"Exchange the two ordered shuffle blocks. Moving p columns past q columns contributes the "+
			"sign (-1)^(pq), and the real-valued factors commute; this includes either block being empty."),
})}

var WedgeUnit = wedgeUnitThm{family.Add(registry.ProofEntry{
	Name: "WedgeUnit",
	Key:  "prop_57dc8591452bc0bb",
	Reading: "The multiplicative unit is one on U and zero off U. A globally constant-one " +
		"function would violate the form normalization whenever U is a proper open set.",
	Deps: []registry.EntryLike{WedgeDef, FormZeroDegree, vec_smooth.SmoothConst},
	Build: family.Card(Statement{
		Binders:    "∀n k:num. ∀U:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)"},
		Conclusion: "vec_form_on⟨n⟩(U, 0, «unit») ∧ " +
			"vec_form_wedge⟨n⟩(U, 0, k, «unit», ω) = ω ∧ " +
			"vec_form_wedge⟨n⟩(U, k, 0, ω, «unit») = ω",
	},
		"The normalized constant one is locally constant on the open U and is a zero-form by "+
			"FormZeroDegree. With one shuffle block empty the identity is the sole shuffle, and "+
			"the other factor reads exactly its active matrix block; both sides are zero off U."),
})}
