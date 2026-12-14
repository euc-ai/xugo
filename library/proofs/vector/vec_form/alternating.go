// Functions of a frame that read only its n×k block, are linear in each
// column and vanish on two equal adjacent columns. Such a function is
// linear in each column over finite sums, changes sign when two adjacent
// columns are exchanged, is determined by its values at the increasing
// coordinate frames, and equals the sum of those values times the
// determinants of the k×k minors of the frame. The facts about those
// minor determinants are proved here too: at rows below n each of them,
// and so each combination of them, has the three properties, and at the
// increasing coordinate frames they are 1 or 0; so is the finiteness of
// the increasing index lists. A form is such a function at each point,
// and the exchanges carry a column across its frame: with either of two
// equal columns deleted, a form takes the same value up to the sign of the
// shift between them. Adding a multiple of one column to the columns before
// it leaves a form's value, and so a k-form on R^(k+1) at the edge frame
// e_1 − e_0, …, e_k − e_0 is the alternating sum of its values at the
// coordinate frames with one e_j left out.

package vec_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// AdjacentSwap — a function of a frame that is linear in each column and
// vanishes on two equal adjacent columns changes sign when two adjacent
// columns are exchanged: expanding it at the frame whose two columns are
// both the sum of the original two, the terms with a repeated column
// vanish and the two mixed terms cancel.
var AdjacentSwap = adjacentSwapThm{family.Add(registry.ProofEntry{
	Name: "AdjacentSwap",
	Key:  "prop_4cd403e3b63355e3",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀F:((num → num → real) → real). ∀P:(num → num → real). ∀j:num.",
		Hypotheses: []string{
			"«column linear»(F)",
			"«adjacent alternating»(F)",
			"j + 1 < k",
		},
		Conclusion: "F(λi:num. λl:num. COND(l = j, P(i, j + 1), COND(l = j + 1, P(i, j), P(i, l)))) = " +
			"-F(P)",
		Abbrev: Abbrev{
			{Name: "pair", Text: "λx y:(num → real). λi:num. λl:num. " +
				"    COND(l = j, x(i), COND(l = j + 1, y(i), P(i, l)))"},
		},
	}, func(
		a *Argument,
		k *Expr[Nat],
		F *Arrow[Fun2[Nat, Nat, Real], Real],
		P *Arrow2[Nat, Nat, Real],
		j *Expr[Nat],
		linear, alternating, below Fact,
	) {
		reordered := a.Have(
			"the two replaced columns may be written in either order",
			"∀x y:(num → real). "+
				"    «pair»(x, y) = (λi:num. λl:num. COND(l = j + 1, y(i), COND(l = j, x(i), P(i, l))))",
			ByArith())
		repeated := a.Have(
			"a frame whose two columns agree is sent to zero",
			"∀w:(num → real). F(«pair»(w, w)) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("w")
				b.Show(
					"the two columns j and j + 1 are both w",
					By(below, alternating.At(b.TermAs[Fun2[Nat, Nat, Real]]("«pair»(w, w)"), j)))
			}))
		original := a.Have(
			"putting back the frame's own columns gives the frame",
			"«pair»(λi:num. P(i, j), λi:num. P(i, j + 1)) = P",
			Funext(),
			ByArith())
		second := a.Have(
			"F is additive in the second of the two columns",
			"∀x y z:(num → real). F(«pair»(x, λi:num. y(i) + z(i))) = F(«pair»(x, y)) + F(«pair»(x, z))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				y := b.FixAs[Fun[Nat, Real]]("y")
				z := b.FixAs[Fun[Nat, Real]]("z")
				b.Show(
					"linearity in column j + 1, read with the columns written the other way",
					ByArith(
						below,
						linear.At(
							b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λl:num. COND(l = j, x(i), P(i, l))"),
							b.TermAs[Nat]("j + 1"),
							y,
							z,
							b.TermAs[Real]("&1")),
						reordered.At(x, b.TermAs[Fun[Nat, Real]]("λi:num. y(i) + z(i)")),
						reordered.At(x, y),
						reordered.At(x, z)))
			}))
		u := a.TermAs[Fun[Nat, Real]]("λi:num. P(i, j)")
		v := a.TermAs[Fun[Nat, Real]]("λi:num. P(i, j + 1)")
		a.Show(
			"both columns u + v: the repeated terms vanish and the mixed ones cancel",
			ByArith(
				below,
				original,
				linear.At(
					a.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λl:num. COND(l = j + 1, P(i, j) + P(i, j + 1), P(i, l))"),
					j,
					u,
					v,
					a.TermAs[Real]("&1")),
				second.At(u, u, v),
				second.At(v, u, v),
				repeated.At(a.TermAs[Fun[Nat, Real]]("λi:num. P(i, j) + P(i, j + 1)")),
				repeated.At(u),
				repeated.At(v)))
	}),
})}

// FormDeleteEqualColumns — where two columns a < b of a frame agree in
// the rows a form reads, deleting column b gives the form's value with
// column a deleted, times the sign (−1)^(b − 1 − a): the two deleted frames
// differ by carrying that column from position a to position b − 1, one
// adjacent exchange at a time. By induction on b: exchanging columns b and
// b + 1 of the frame reduces b + 1 to b at the cost of one exchange of
// adjacent columns (AdjacentSwap) in the frame with column a deleted.
var FormDeleteEqualColumns = formDeleteEqualColumnsThm{family.Add(registry.ProofEntry{
	Name: "FormDeleteEqualColumns",
	Key:  "prop_721a087282387030",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀z:(num → real). " +
			"∀S:(num → num → real). " +
			"∀a b:num.",
		Hypotheses: []string{
			"vec_form_on⟨n⟩(U, k, ω)",
			"a < b",
			"b ≤ k",
			"∀i:num. i < n ⇒ S(i, a) = S(i, b)",
		},
		Conclusion: "ω(z, «deleted»(S, b)) = (-&1) ^ (b - 1 - a) * ω(z, «deleted»(S, a))",
		Abbrev: Abbrev{
			{Name: "deleted", Text: "λT:(num → num → real). λj:num. λi:num. λc:num. " +
				"    T(i, COND(c < j, c, c + 1))"},
		},
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		z *Arrow[Nat, Real],
	) {
		arg.Induct("b")
		arg.Base(
			"no column lies before column 0",
			ByArith())
		arg.Step(
			"to delete column b + 1, exchange it with column b first",
			func(c *Argument, ih Fact) {
				c.FixAs[Fun2[Nat, Nat, Real]]("S")
				a := c.FixAs[Nat]("a")
				c.Do(Simp(Fwd(nat_arith.Add1)))
				given := c.Conjuncts(
					c.Assume(),
					"ω is a k-form",
					"a < b + 1",
					"b + 1 ≤ k",
					"columns a and b + 1 of S agree in the rows below n")
				form, below, within, equal := given[0], given[1], given[2], given[3]
				alternating := c.Conjuncts(
					GroupPremises(form, FormAlternating.At(n, k, U, ω, z)),
					"ω(z, ·) reads only the n×k block of a frame",
					"ω(z, ·) is linear in each column",
					"ω(z, ·) vanishes on two equal columns")
				block, linear, vanishing := alternating[0], alternating[1], alternating[2]
				c.Cases(c.TermAs[Bool]("a = b"))
				c.When(
					"columns a and a + 1 agree, so deleting either leaves one frame",
					func(d *Argument, same Fact) {
						agree := d.Have(
							"the two deletions agree in the n×k block",
							"∀i j:num. i < n ∧ j < k ⇒ «deleted»(S, b + 1, i, j) = «deleted»(S, a, i, j)",
							Derive(func(e *Argument) {
								i := e.FixAs[Nat]("i")
								e.FixAs[Nat]("j")
								bounds := e.Assume()
								e.Show(
									"they differ only at position a, where S has equal columns",
									ByArith(bounds, same, equal.At(i)))
							}))
						d.Show(
							"the sign is (−1)^0",
							ByArith(
								agree,
								same,
								block.At(
									d.TermAs[Fun2[Nat, Nat, Real]]("«deleted»(S, b + 1)"),
									d.TermAs[Fun2[Nat, Nat, Real]]("«deleted»(S, a)")),
								real_pow.PowExpZeroClause.At(d.TermAs[Real]("-&1"))))
					})
				c.Otherwise(
					"a < b: column b + 1 moves to position b at the cost of one exchange",
					func(d *Argument, apart Fact) {
						exchanged := d.TermAs[Fun2[Nat, Nat, Real]](
							"λi:num. λc:num. S(i, COND(c = b, b + 1, COND(c = b + 1, b, c)))")
						shifted := d.Have(
							"the induction hypothesis at S with columns b and b + 1 exchanged",
							"ω(z, «deleted»(λi:num. λc:num. S(i, COND(c = b, b + 1, COND(c = b + 1, b, c))), b)) = "+
								"(-&1) ^ (b - 1 - a) * "+
								"ω(z, «deleted»(λi:num. λc:num. S(i, COND(c = b, b + 1, COND(c = b + 1, b, c))), a))",
							ByArith(apart, below, within, form, equal, ih.At(exchanged, a)))
						last := d.Have(
							"deleting column b of the exchanged frame deletes column b + 1 of S",
							"ω(z, «deleted»(λi:num. λc:num. S(i, COND(c = b, b + 1, COND(c = b + 1, b, c))), b)) = "+
								"ω(z, «deleted»(S, b + 1))",
							ByArith(block.At(
								d.TermAs[Fun2[Nat, Nat, Real]](
									"«deleted»(λi:num. λc:num. S(i, COND(c = b, b + 1, COND(c = b + 1, b, c))), b)"),
								d.TermAs[Fun2[Nat, Nat, Real]]("«deleted»(S, b + 1)"))))
						room := d.Have(
							"positions b − 1 and b both lie below k",
							"b - 1 + 1 < k",
							ByArith(apart, below, within))
						adjacent := d.Have(
							"ω(z, ·) vanishes on two equal adjacent columns",
							"∀X:(num → num → real). ∀s:num. s + 1 < k ∧ (∀r:num. X(r, s) = X(r, s + 1)) ⇒ ω(z, X) = &0",
							Derive(func(e *Argument) {
								X := e.FixAs[Fun2[Nat, Nat, Real]]("X")
								s := e.FixAs[Nat]("s")
								columns := e.Assume()
								e.Show(
									"columns s < s + 1 agree in every row",
									ByArith(columns, vanishing.At(X, s, e.TermAs[Nat]("s + 1"))))
							}))
						once := d.Have(
							"exchanging positions b − 1 and b of S with column a deleted negates ω",
							"ω(z, "+
								"    λi:num. λl:num. "+
								"        COND(l = b - 1, "+
								"            «deleted»(S, a, i, b - 1 + 1), "+
								"            COND(l = b - 1 + 1, «deleted»(S, a, i, b - 1), «deleted»(S, a, i, l)))) = "+
								"-ω(z, «deleted»(S, a))",
							By(
								room,
								linear,
								adjacent,
								AdjacentSwap.At(
									k,
									d.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("ω(z)"),
									d.TermAs[Fun2[Nat, Nat, Real]]("«deleted»(S, a)"),
									d.TermAs[Nat]("b - 1"))))
						first := d.Have(
							"deleting column a of the exchanged frame is that exchange",
							"ω(z, «deleted»(λi:num. λc:num. S(i, COND(c = b, b + 1, COND(c = b + 1, b, c))), a)) = "+
								"-ω(z, «deleted»(S, a))",
							ByArith(
								apart,
								below,
								once,
								block.At(
									d.TermAs[Fun2[Nat, Nat, Real]](
										"«deleted»(λi:num. λc:num. S(i, COND(c = b, b + 1, COND(c = b + 1, b, c))), a)"),
									d.TermAs[Fun2[Nat, Nat, Real]](
										"λi:num. λl:num. "+
											"    COND(l = b - 1, "+
											"        «deleted»(S, a, i, b - 1 + 1), "+
											"        COND(l = b - 1 + 1, «deleted»(S, a, i, b - 1), «deleted»(S, a, i, l)))"))))
						exponent := d.Have(
							"one more exchange",
							"b + 1 - 1 - a = b - 1 - a + 1",
							ByArith(apart, below))
						sign := d.Have(
							"the sign changes once more",
							"(-&1) ^ (b + 1 - 1 - a) = -((-&1) ^ (b - 1 - a))",
							ByArith(exponent, real_pow.PowAddOne.At(d.TermAs[Real]("-&1"), d.TermAs[Nat]("b - 1 - a"))))
						d.Show(
							"so deleting column b + 1 costs one sign more than deleting column b",
							ByArith(
								Scaled(d.TermAs[Real]("(-&1) ^ (b - 1 - a)"), first),
								last,
								shifted,
								Scaled(d.TermAs[Real]("ω(z, «deleted»(S, a))"), sign)))
					})
			})
	}),
})}

// FormColumnShear — adding c times column s of a frame to each of its columns
// before m ≤ s, s < k, leaves the value of a k-form. By induction on m: column
// m gaining c times column s adds, by linearity in that column, c times the
// value at the frame with column s copied into column m, which has two equal
// columns and so is zero.
var FormColumnShear = formColumnShearThm{family.Add(registry.ProofEntry{
	Name: "FormColumnShear",
	Key:  "prop_8a3909efbbf167cb",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real). " +
			"∀X:(num → num → real). " +
			"∀c:real. " +
			"∀s m:num.",
		Hypotheses: []string{
			"vec_form_on⟨n⟩(U, k, ω)",
			"s < k",
			"m ≤ s",
		},
		Conclusion: "ω(x, «shear»(X, c, s, m)) = ω(x, X)",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		x *Arrow[Nat, Real],
		X *Arrow2[Nat, Nat, Real],
		c *Expr[Real],
		s *Expr[Nat],
		form, below Fact,
	) {
		alternating := a.Conjuncts(
			GroupPremises(form, FormAlternating.At(n, k, U, ω, x)),
			"ω(x, ·) reads only the n×k block of a frame",
			"ω(x, ·) is linear in each column",
			"ω(x, ·) vanishes on two equal columns")
		block, linear, vanishing := alternating[0], alternating[1], alternating[2]
		a.Induct("m")
		a.Base(
			"no column lies before column 0",
			ByArith())
		a.Step(
			"column m gains c times column s as well",
			func(b *Argument, ih Fact) {
				b.Do(Simp(Fwd(nat_arith.Add1)))
				before := b.Assume()
				m := b.TermAs[Nat]("m")
				sheared := b.TermAs[Fun2[Nat, Nat, Real]]("«shear»(X, c, s, m)")
				copied := b.Have(
					"with column s copied into column m the frame has two equal columns",
					"ω(x, «with column»(«shear»(X, c, s, m), m, λi:num. X(i, s))) = &0",
					ByArith(
						below,
						before,
						vanishing.At(
							b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(«shear»(X, c, s, m), m, λi:num. X(i, s))"),
							m,
							s)))
				added := b.Have(
					"by linearity in column m, adding c times column s "+
						"there adds c times the frame with column s copied",
					"ω(x, «shear»(X, c, s, m + 1)) = "+
						"c * ω(x, «with column»(«shear»(X, c, s, m), m, λi:num. X(i, s))) + ω(x, «shear»(X, c, s, m))",
					ByArith(
						below,
						before,
						linear.At(
							sheared,
							m,
							b.TermAs[Fun[Nat, Real]]("λi:num. X(i, s)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. X(i, m)"),
							c),
						block.At(
							b.TermAs[Fun2[Nat, Nat, Real]]("«shear»(X, c, s, m + 1)"),
							b.TermAs[Fun2[Nat, Nat, Real]](
								"«with column»(«shear»(X, c, s, m), m, λi:num. c * X(i, s) + X(i, m))")),
						block.At(
							b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(«shear»(X, c, s, m), m, λi:num. X(i, m))"),
							sheared)))
				b.Show(
					"the added part is c times zero",
					ByArith(before, ih, added, copied))
			})
	}),
})}

// EdgeFrameExpansion — a k-form on R^(k+1) at the edge frame e_1 − e_0, …,
// e_k − e_0 of the simplex is the alternating sum over j of its values at the
// coordinate frames with e_j left out. By induction on the number r of leading
// columns that carry −e_0: by linearity the −e_0 in column r contributes minus
// the value at the frame with e_0 there; against that column the −e_0 parts of
// the earlier columns drop out, since adding a multiple of one column to the
// columns before it leaves a form's value (FormColumnShear); and carrying e_0
// from column r to the front takes r adjacent exchanges, the sign (−1)^r.
var EdgeFrameExpansion = edgeFrameExpansionThm{family.Add(registry.ProofEntry{
	Name: "EdgeFrameExpansion",
	Key:  "prop_c26f24a71292cf0d",
	Build: family.Sections(Statement{
		Binders: "∀k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"vec_form_on⟨k + 1⟩(U, k, ω)",
		},
		Conclusion: "ω(x, «edge frame»(k)) = Σ_{j<k + 1} (-&1) ^ j * ω(x, «frame without»(j))",
		Abbrev: Abbrev{
			{Name: "e0", Text: "λi:num. COND(i = 0, &1, &0)"},
			{Name: "partial edge frame", Text: "λr:num. λi:num. λj:num. " +
				"    COND(j < k, COND(i = 0, COND(j < r, -&1, &0), COND(i = j + 1, &1, &0)), &0)"},
			{Name: "frame without", Text: "λj:num. λa:num. λb:num. " +
				"    COND(a < k + 1 ∧ b < k, COND(a = COND(b < j, b, b + 1), &1, &0), &0)"},
			{Name: "e0 repeated at", Text: "λj:num. " +
				"    «with column»(λi:num. λc:num. COND(i = c, &1, &0), j, «e0»)"},
			{Name: "deleted", Text: "λT:(num → num → real). λj:num. λi:num. λc:num. " +
				"    T(i, COND(c < j, c, c + 1))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// At the frame whose first r columns are e_(b+1) − e_0 and whose other
		// columns are e_(b+1), a form is the alternating sum of its values at the
		// coordinate frames without e_j, j ≤ r.
		partial := ctx.Lemma(Statement{
			Binders: "∀k:num. " +
				"∀U:set(num → real). " +
				"∀ω:((num → real) → (num → num → real) → real). " +
				"∀x:(num → real). " +
				"∀r:num.",
			Hypotheses: []string{
				"vec_form_on⟨k + 1⟩(U, k, ω)",
				"r ≤ k",
			},
			Conclusion: "ω(x, «partial edge frame»(r)) = Σ_{j<r + 1} (-&1) ^ j * ω(x, «frame without»(j))",
		}, func(
			a *Argument,
			k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Arrow[Nat, Real],
			form Fact,
		) {
			n := a.TermAs[Nat]("k + 1")
			alternating := a.Conjuncts(
				GroupPremises(form, FormAlternating.At(n, k, U, ω, x)),
				"ω(x, ·) reads only the (k + 1)×k block of a frame",
				"ω(x, ·) is linear in each column",
				"ω(x, ·) vanishes on two equal columns")
			block, linear := alternating[0], alternating[1]
			terms := a.TermAs[Fun[Nat, Real]]("λj:num. (-&1) ^ j * ω(x, «frame without»(j))")
			last := a.Have(
				"the sum below m + 1 is the sum below m and its term at m",
				"∀m:num. "+
					"    Σ_{j<m + 1} (-&1) ^ j * ω(x, «frame without»(j)) = "+
					"    Σ_{j<m} (-&1) ^ j * ω(x, «frame without»(j)) + (-&1) ^ m * ω(x, «frame without»(m))",
				a.ForEach(func(m *Expr[Nat]) Action {
					return By(real_sum.BelowClauses.At(terms), nat_arith.Add1.At(m))
				}))
			a.Induct("r")
			a.Base(
				"with no column carrying −e_0 the frame is e_1, …, e_k, the one term of the sum",
				func(b *Argument) {
					first := b.Have(
						"the frame is the coordinate frame without e_0",
						"ω(x, «partial edge frame»(0)) = ω(x, «frame without»(0))",
						ByArith(block.At(
							b.TermAs[Fun2[Nat, Nat, Real]]("«partial edge frame»(0)"),
							b.TermAs[Fun2[Nat, Nat, Real]]("«frame without»(0)"))))
					b.Show(
						"the sum below 1 is its term at 0",
						ByArith(first, last.At(b.TermAs[Nat]("0")), real_sum.BelowClauses.At(terms)))
				})
			a.Step(
				"column r turns from e_(r+1) into e_(r+1) − e_0",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(nat_arith.Add1)))
					below := b.Assume()
					r := b.TermAs[Nat]("r")
					minusOne := b.TermAs[Real]("-&1")
					edges := b.TermAs[Fun2[Nat, Nat, Real]]("«partial edge frame»(r)")
					next := b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = r + 1, &1, &0)")
					split := b.Have(
						"by linearity in column r, its −e_0 contributes minus the frame with e_0 there",
						"ω(x, «partial edge frame»(r + 1)) = "+
							"ω(x, «partial edge frame»(r)) - ω(x, «with column»(«partial edge frame»(r), r, «e0»))",
						ByArith(
							below,
							linear.At(edges, r, b.TermAs[Fun[Nat, Real]]("«e0»"), next, minusOne),
							block.At(
								b.TermAs[Fun2[Nat, Nat, Real]]("«partial edge frame»(r + 1)"),
								b.TermAs[Fun2[Nat, Nat, Real]](
									"«with column»(«partial edge frame»(r), r, λi:num. -&1 * «e0»(i) + COND(i = r + 1, &1, &0))")),
							block.At(
								b.TermAs[Fun2[Nat, Nat, Real]](
									"«with column»(«partial edge frame»(r), r, λi:num. COND(i = r + 1, &1, &0))"),
								edges)))
					front := b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(«partial edge frame»(0), r, «e0»)")
					stripped := b.Have(
						"against e_0 in column r, the −e_0 parts of the earlier columns drop out",
						"ω(x, «with column»(«partial edge frame»(r), r, «e0»)) = "+
							"ω(x, «with column»(«partial edge frame»(0), r, «e0»))",
						ByArith(
							form,
							below,
							FormColumnShear.At(n, k, U, ω, x, front, minusOne, r, r),
							block.At(
								b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(«partial edge frame»(r), r, «e0»)"),
								b.TermAs[Fun2[Nat, Nat, Real]](
									"«shear»(«with column»(«partial edge frame»(0), r, «e0»), -&1, r, r)"))))
					exchanged := b.Have(
						"carrying e_0 from column r to the front takes r adjacent exchanges",
						"ω(x, «frame without»(r + 1)) = (-&1) ^ r * ω(x, «with column»(«partial edge frame»(0), r, «e0»))",
						Derive(func(c *Argument) {
							repeated := c.TermAs[Fun2[Nat, Nat, Real]]("«e0 repeated at»(r + 1)")
							agree := c.Have(
								"e_0 stands in columns 0 and r + 1 of the coordinate frame with e_0 written over column r + 1",
								"∀i:num. i < k + 1 ⇒ «e0 repeated at»(r + 1, i, 0) = «e0 repeated at»(r + 1, i, r + 1)",
								ByArith())
							moved := c.Have(
								"deleting the copy of e_0 in column r + 1 or the one in column 0",
								"ω(x, «deleted»(«e0 repeated at»(r + 1), r + 1)) = "+
									"(-&1) ^ (r + 1 - 1 - 0) * ω(x, «deleted»(«e0 repeated at»(r + 1), 0))",
								ByArith(
									form,
									below,
									agree,
									FormDeleteEqualColumns.At(n, k, U, ω, x, repeated, c.TermAs[Nat]("0"), c.TermAs[Nat]("r + 1"))))
							without := c.Have(
								"deleting the copy in column r + 1 leaves the coordinate frame without e_(r+1)",
								"ω(x, «deleted»(«e0 repeated at»(r + 1), r + 1)) = ω(x, «frame without»(r + 1))",
								ByArith(block.At(
									c.TermAs[Fun2[Nat, Nat, Real]]("«deleted»(«e0 repeated at»(r + 1), r + 1)"),
									c.TermAs[Fun2[Nat, Nat, Real]]("«frame without»(r + 1)"))))
							inFront := c.Have(
								"deleting the copy in column 0 leaves e_0 in column r",
								"ω(x, «deleted»(«e0 repeated at»(r + 1), 0)) = "+
									"ω(x, «with column»(«partial edge frame»(0), r, «e0»))",
								ByArith(block.At(c.TermAs[Fun2[Nat, Nat, Real]]("«deleted»(«e0 repeated at»(r + 1), 0)"), front)))
							c.Show(
								"so the two values differ by the sign (−1)^r",
								ByArith(moved, without, inFront))
						}))
					sign := b.Have(
						"(−1)^(r+1) times (−1)^r is −1, (−1)^r squaring to 1",
						"(-&1) ^ (r + 1) * (-&1) ^ r = -&1",
						ByArith(
							real_pow.NegOnePowMulSelf.At(r),
							Scaled(b.TermAs[Real]("(-&1) ^ r"), real_pow.PowAddOne.At(minusOne, r))))
					b.Show(
						"so the sum gains the term (−1)^(r+1) at the frame "+
							"without e_(r+1), minus the value with e_0 in column r",
						ByArith(
							below,
							ih,
							split,
							stripped,
							Scaled(b.TermAs[Real]("(-&1) ^ (r + 1)"), exchanged),
							Scaled(b.TermAs[Real]("ω(x, «with column»(«partial edge frame»(0), r, «e0»))"), sign),
							last.At(b.TermAs[Nat]("r + 1"))))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Arrow[Nat, Real],
			form Fact,
		) {
			block := a.Conjuncts(
				GroupPremises(form, FormAlternating.At(a.TermAs[Nat]("k + 1"), k, U, ω, x)),
				"ω(x, ·) reads only the (k + 1)×k block of a frame",
				"ω(x, ·) is linear in each column",
				"ω(x, ·) vanishes on two equal columns")[0]
			a.Show(
				"the edge frame is the partial edge frame at r = k",
				ByArith(
					form,
					At(partial, k, U, ω, x, k),
					block.At(
						a.TermAs[Fun2[Nat, Nat, Real]]("«edge frame»(k)"),
						a.TermAs[Fun2[Nat, Nat, Real]]("«partial edge frame»(k)"))))
		})
	}),
})}

// FormColumnSum — a function of a frame that is linear in each column is
// linear in each column over finite sums: its value at the frame whose
// column l is a combination of vectors is the same combination of its
// values at the frames carrying each vector there. By induction on the
// number of terms, the empty combination putting the zero column, where
// the function vanishes.
var FormColumnSum = formColumnSumThm{family.Add(registry.ProofEntry{
	Name: "FormColumnSum",
	Key:  "prop_cc8cf3f0261418ea",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀F:((num → num → real) → real). " +
			"∀Q:(num → num → real). " +
			"∀l N:num. " +
			"∀a:(num → real). " +
			"∀w:(num → num → real).",
		Hypotheses: []string{"«column linear»(F)", "l < k"},
		Conclusion: "F(λi:num. λj:num. COND(j = l, Σ_{r<N} a(r) * w(r, i), Q(i, j))) = " +
			"Σ_{r<N} a(r) * F(λi:num. λj:num. COND(j = l, w(r, i), Q(i, j)))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		F *Arrow[Fun2[Nat, Nat, Real], Real],
		Q *Arrow2[Nat, Nat, Real],
		l *Expr[Nat],
	) {
		arg.Induct("N")
		arg.Base(
			"the empty combination puts the zero column, where F vanishes",
			func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("a")
				b.FixAs[Fun2[Nat, Nat, Real]]("w")
				given := b.Conjuncts(
					b.Assume(),
					"F is linear in each column",
					"l is below k")
				linear, below := given[0], given[1]
				zero := b.TermAs[Fun[Nat, Real]]("λi:num. &0")
				b.Show(
					"the zero column is twice itself",
					Simp(Fwd(real_sum.BelowClauses)),
					ByArith(below, linear.At(Q, l, zero, zero, b.TermAs[Real]("&1"))))
			})
		arg.Step(
			"one more term splits off by linearity in column l",
			func(b *Argument, ih Fact) {
				a := b.FixAs[Fun[Nat, Real]]("a")
				w := b.FixAs[Fun2[Nat, Nat, Real]]("w")
				given := b.Conjuncts(
					b.Assume(),
					"F is linear in each column",
					"l is below k")
				linear, below := given[0], given[1]
				b.Show(
					"the combination of N + 1 vectors is the last one plus the combination of N",
					Simp(Fwd(real_sum.BelowClauses)),
					ByArith(
						below,
						linear,
						ih.At(a, w),
						linear.At(Q, l,
							b.TermAs[Fun[Nat, Real]]("λi:num. w(N, i)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. Σ_{r<N} a(r) * w(r, i)"),
							b.TermAs[Real]("a(N)"))))
			})
	}),
})}

// SortingVanishing — a function of index sequences that changes sign when
// two adjacent entries among the first k are exchanged and vanishes where
// two adjacent ones agree, and that vanishes at the increasing sequences below
// n, vanishes at every sequence whose first k entries lie below n.
// Exchanging an adjacent inversion lowers the potential Σ_{l<k} (k − l)·f(l),
// so by strong induction on it a sequence with an inversion reduces to one
// of smaller potential; a sequence without one either repeats an adjacent
// entry or increases.
var SortingVanishing = sortingVanishingThm{family.Add(registry.ProofEntry{
	Name: "SortingVanishing",
	Key:  "prop_90e900e6f9ae4b80",
	Build: family.Sections(Statement{
		Binders: "∀n k:num. ∀g:((num → num) → real). ∀f:(num → num).",
		Hypotheses: []string{
			"∀h:(num → num). ∀j:num. " +
				"    j + 1 < k ⇒ g(λl:num. COND(l = j, h(j + 1), COND(l = j + 1, h(j), h(l)))) = -g(h)",
			"∀h:(num → num). ∀j:num. j + 1 < k ∧ h(j) = h(j + 1) ⇒ g(h) = &0",
			"∀h:(num → num). (∀j:num. j < k ⇒ h(j) < n) ∧ (∀i j:num. i < j ∧ j < k ⇒ h(i) < h(j)) ⇒ g(h) = &0",
			"∀j:num. j < k ⇒ f(j) < n",
		},
		Conclusion: "g(f) = &0",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Two sums whose terms agree off j and j + 1 differ only by their terms there.
		pairChange := ctx.Lemma(Statement{
			Binders:    "∀j:num. ∀h g:(num → num). ∀K:num.",
			Hypotheses: []string{"∀l:num. l ≠ j ∧ l ≠ j + 1 ⇒ g(l) = h(l)"},
			Conclusion: "Σ_{l<K} g(l) + COND(j < K, h(j), 0) + COND(j + 1 < K, h(j + 1), 0) = " +
				"Σ_{l<K} h(l) + COND(j < K, g(j), 0) + COND(j + 1 < K, g(j + 1), 0)",
		}, func(a *Argument, j *Expr[Nat], h, g *Arrow[Nat, Nat], agree Fact) {
			a.Induct("K")
			a.Base(
				"below 0 both sums are empty and neither index counts",
				ByArith(nat_sum.BelowClauses.At(h), nat_sum.BelowClauses.At(g)))
			a.Step(
				"the sums below K + 1 add the terms at K",
				func(b *Argument, ih Fact) {
					b.Cases(b.Term("K = j"))
					b.When(
						"the new term is the first of the pair",
						func(c *Argument, first Fact) {
							c.Show(
								"the term at j enters both sides",
								ByArith(ih, first, nat_sum.BelowClauses.At(h), nat_sum.BelowClauses.At(g)))
						})
					b.Otherwise(
						"the new term is not the first of the pair",
						func(c *Argument, notFirst Fact) {
							c.Cases(c.Term("K = j + 1"))
							c.When(
								"the new term is the second of the pair",
								func(d *Argument, second Fact) {
									d.Show(
										"the term at j + 1 enters both sides",
										ByArith(ih, second, nat_sum.BelowClauses.At(h), nat_sum.BelowClauses.At(g)))
								})
							c.Otherwise(
								"off the pair the new terms agree",
								func(d *Argument, notSecond Fact) {
									d.Show(
										"the two sums gain the same term",
										ByArith(
											ih,
											notFirst,
											notSecond,
											agree.At(d.TermAs[Nat]("K")),
											nat_sum.BelowClauses.At(h),
											nat_sum.BelowClauses.At(g)))
								})
						})
				})
		})
		chain := ctx.Lemma(Statement{
			Binders: "∀k:num. ∀f:(num → num). ∀i j:num.",
			Hypotheses: []string{
				"∀l:num. l + 1 < k ⇒ f(l) < f(l + 1)",
				"i < j",
				"j < k",
			},
			Conclusion: "f(i) < f(j)",
		}, func(a *Argument, k *Expr[Nat], f *Arrow[Nat, Nat], i *Expr[Nat], step Fact) {
			a.Induct("j")
			a.Base(
				"no index lies below 0",
				ByArith())
			a.Step(
				"one more step from j to j + 1",
				func(b *Argument, ih Fact) {
					bounds := b.Assume()
					j := b.TermAs[Nat]("j")
					b.Cases(b.Term("i = j"))
					b.When(
						"i is j: one step",
						func(c *Argument, same Fact) {
							c.Show(
								"f increases from j to j + 1",
								ByArith(same, bounds, step.At(j)))
						})
					b.Otherwise(
						"i lies below j: up to j, then one step",
						func(c *Argument, other Fact) {
							c.Show(
								"f increases up to j and from j to j + 1",
								ByArith(other, bounds, ih, step.At(j)))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n, k *Expr[Nat],
			g *Arrow[Fun[Nat, Nat], Real],
			f *Arrow[Nat, Nat],
			exchange, repeat, increasing, bounded Fact,
		) {
			potential := a.Have(
				"by strong induction on the potential Σ_{l<k} (k − l)·p(l)",
				"∀N:num. ∀p:(num → num). Σ_{l<k} (k - l) * p(l) = N ∧ (∀j:num. j < k ⇒ p(j) < n) ⇒ g(p) = &0",
				ByInduction(nat_order.StrongInduction, Case(
					"granted at every smaller potential, it holds at N",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("N")
						smaller := b.Assume()
						p := b.FixAs[Fun[Nat, Nat]]("p")
						parts := b.Conjuncts(
							b.Assume(),
							"p has potential N",
							"p lies below n")
						b.Cases(b.Term("∃j:num. j + 1 < k ∧ p(j + 1) < p(j)"))
						b.When(
							"an adjacent inversion of p is exchanged",
							func(c *Argument, inversion Fact) {
								j, at := c.UnpackAs[Nat](inversion, "j")
								facts := c.Conjuncts(
									at,
									"j + 1 lies below k",
									"p decreases at j")
								swapped := c.TermAs[Fun[Nat, Nat]]("λl:num. COND(l = j, p(j + 1), COND(l = j + 1, p(j), p(l)))")
								offPair := c.Have(
									"off the pair the weighted terms agree",
									Statement{
										Binders:    "∀l:num.",
										Hypotheses: []string{"l ≠ j", "l ≠ j + 1"},
										Conclusion: "(k - l) * COND(l = j, p(j + 1), COND(l = j + 1, p(j), p(l))) = (k - l) * p(l)",
									},
									ByArith())
								exchanged := c.Have(
									"the two potentials differ only in the weighted terms at j and j + 1",
									"Σ_{l<k} (k - l) * COND(l = j, p(j + 1), COND(l = j + 1, p(j), p(l))) + "+
										"(k - j) * p(j) + "+
										"(k - (j + 1)) * p(j + 1) = "+
										"Σ_{l<k} (k - l) * p(l) + (k - j) * p(j + 1) + (k - (j + 1)) * p(j)",
									ByArith(
										facts[0],
										offPair,
										At(
											pairChange,
											j,
											c.TermAs[Fun[Nat, Nat]]("λl:num. (k - l) * p(l)"),
											c.TermAs[Fun[Nat, Nat]]("λl:num. (k - l) * COND(l = j, p(j + 1), COND(l = j + 1, p(j), p(l)))"),
											k)))
								weight := c.Have(
									"the weight at j is one more than the weight at j + 1",
									"k - j = (k - (j + 1)) + 1",
									ByArith(facts[0]))
								shifted := c.Simplified(exchanged, Fwd(weight))
								lower := c.Have(
									"so exchanging the inversion lowers the potential",
									"Σ_{l<k} (k - l) * COND(l = j, p(j + 1), COND(l = j + 1, p(j), p(l))) < N",
									ByArith(facts[1], shifted, parts[0]))
								stillBounded := c.Have(
									"the exchanged sequence still lies below n",
									"∀l:num. l < k ⇒ COND(l = j, p(j + 1), COND(l = j + 1, p(j), p(l))) < n",
									Derive(func(d *Argument) {
										l := d.FixAs[Nat]("l")
										inside := d.Assume()
										d.Show(
											"each entry is an entry of p",
											ByArith(inside, facts[0], parts[1].At(l), parts[1].At(j), parts[1].At(d.TermAs[Nat]("j + 1"))))
									}))
								c.Show(
									"g vanishes at the exchanged sequence, and the exchange changes its sign",
									ByArith(
										facts[0],
										lower,
										stillBounded,
										smaller.At(
											c.TermAs[Nat]("Σ_{l<k} (k - l) * COND(l = j, p(j + 1), COND(l = j + 1, p(j), p(l)))"),
											swapped),
										exchange.At(p, j)))
							})
						b.Otherwise(
							"p has no adjacent inversion",
							func(c *Argument, none Fact) {
								c.Cases(c.Term("∃j:num. j + 1 < k ∧ p(j) = p(j + 1)"))
								c.When(
									"two adjacent entries agree",
									func(d *Argument, equal Fact) {
										j, at := d.UnpackAs[Nat](equal, "j")
										d.Show(
											"g vanishes at a repeated adjacent entry",
											By(at, repeat.At(p, j)))
									})
								c.Otherwise(
									"p increases at every step",
									func(d *Argument, distinct Fact) {
										steps := d.Have(
											"each step of p increases",
											"∀l:num. l + 1 < k ⇒ p(l) < p(l + 1)",
											By(none, distinct, nat_order.LessThanTrichotomy))
										d.Show(
											"so p increases and g vanishes at it",
											By(parts[1], steps, increasing.At(p), At(chain, k, p)))
									})
							})
					}))))
			a.Show(
				"whatever its potential, g vanishes at f",
				By(bounded, potential.At(a.TermAs[Nat]("Σ_{l<k} (k - l) * f(l)"), f)))
		})
	}),
})}

// CoordinateFrameSpanning — a function of a frame that reads only its
// n×k block and is linear in each column, vanishing at every coordinate
// frame, vanishes everywhere. By induction on m, it vanishes when the
// columns from m on are coordinate columns: column m is P(N, m) times the
// coordinate vector e_N plus column m cut off at N, an induction on N.
var CoordinateFrameSpanning = coordinateFrameSpanningThm{family.Add(registry.ProofEntry{
	Name: "CoordinateFrameSpanning",
	Key:  "prop_7cd4275176de472e",
	Build: family.Sections(Statement{
		Binders: "∀n k:num. ∀F:((num → num → real) → real). ∀P:(num → num → real).",
		Hypotheses: []string{
			"«reads the block»(F)",
			"«column linear»(F)",
			"∀f:(num → num). (∀j:num. j < k ⇒ f(j) < n) ⇒ F(vec_form_basis⟨n, k⟩(f)) = &0",
		},
		Conclusion: "F(P) = &0",
	}, func(ctx *Script, headline string) *GoalStackNode {
		oneColumn := ctx.Lemma(Statement{
			Binders: "∀n k:num. " +
				"∀F:((num → num → real) → real). " +
				"∀m:num. " +
				"∀P:(num → num → real). " +
				"∀f:(num → num). " +
				"∀N:num.",
			Hypotheses: []string{
				"«column linear»(F)",
				"m < k",
				"∀Q:(num → num → real). ∀g:(num → num). " +
					"    (∀j:num. " +
					"        m ≤ j ∧ j < k ⇒ g(j) < n ∧ (∀i:num. i < n ⇒ Q(i, j) = vec_form_basis⟨n, k⟩(g, i, j))) ⇒ " +
					"    F(Q) = &0",
				"∀j:num. m < j ∧ j < k ⇒ f(j) < n ∧ (∀i:num. i < n ⇒ P(i, j) = vec_form_basis⟨n, k⟩(f, i, j))",
				"N ≤ n",
			},
			Conclusion: "F(λi:num. λl:num. COND(l = m, COND(i < N, P(i, m), &0), P(i, l))) = &0",
		}, func(
			a *Argument,
			n, k *Expr[Nat],
			F *Arrow[Fun2[Nat, Nat, Real], Real],
			m *Expr[Nat],
			linear, inside, atM Fact,
			P *Arrow2[Nat, Nat, Real],
			f *Arrow[Nat, Nat],
			later Fact,
		) {
			a.Induct("N")
			a.Base(
				"cut off at 0, column m is zero",
				ByArith(
					inside,
					linear.At(
						P,
						m,
						a.TermAs[Fun[Nat, Real]]("λi:num. COND(i < 0, P(i, m), &0)"),
						a.TermAs[Fun[Nat, Real]]("λi:num. COND(i < 0, P(i, m), &0)"),
						a.TermAs[Real]("&1"))))
			a.Step(
				"cut off at N + 1, column m is P(N, m)·e_N plus column m cut off at N",
				func(b *Argument, ih Fact) {
					fits := b.Assume()
					shorter := b.Have(
						"cut off at N the column gives zero",
						"F(λi:num. λl:num. COND(l = m, COND(i < N, P(i, m), &0), P(i, l))) = &0",
						ByArith(fits, ih))
					coordinates := b.Have(
						"with e_N in column m, the columns from m on are coordinate columns",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"m ≤ j", "j < k"},
							Conclusion: "COND(j = m, N, f(j)) < n ∧ " +
								"(∀i:num. " +
								"    i < n ⇒ " +
								"    COND(j = m, COND(i = N, &1, &0), P(i, j)) = " +
								"    vec_form_basis⟨n, k⟩(λl:num. COND(l = m, N, f(l)), i, j))",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							from := c.Assume()
							c.Cases(c.Term("j = m"))
							c.When(
								"column m is e_N, and N lies below n",
								func(d *Argument, at Fact) {
									d.Do(at.Rw())
									d.Show(
										"the coordinate frame has e_N in column m",
										ByArith(inside, fits, formBasisDef))
								})
							c.Otherwise(
								"a later column is a coordinate column of f",
								func(d *Argument, other Fact) {
									past := d.Have(
										"j lies past m",
										"m < j",
										ByArith(other, from))
									d.Show(
										"the coordinate frame keeps f's column there",
										By(other, past, from, later.At(j), formBasisDef))
								})
						}))
					basisColumn := b.Have(
						"F vanishes with e_N in column m",
						"F(λi:num. λl:num. COND(l = m, COND(i = N, &1, &0), P(i, l))) = &0",
						By(
							coordinates,
							atM.At(
								b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λl:num. COND(l = m, COND(i = N, &1, &0), P(i, l))"),
								b.TermAs[Fun[Nat, Nat]]("λl:num. COND(l = m, N, f(l))"))))
					b.Show(
						"by linearity in column m",
						ByArith(
							inside,
							shorter,
							basisColumn,
							linear.At(
								P,
								m,
								b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = N, &1, &0)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. COND(i < N, P(i, m), &0)"),
								b.TermAs[Real]("P(N, m)"))))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n, k *Expr[Nat],
			F *Arrow[Fun2[Nat, Nat, Real], Real],
			P *Arrow2[Nat, Nat, Real],
			block, linear, vanish Fact,
		) {
			columns := a.Have(
				"by induction on m, F vanishes once the columns from m on are coordinate columns",
				Statement{
					Binders: "∀m:num. ∀Q:(num → num → real). ∀g:(num → num).",
					Hypotheses: []string{
						"∀j:num. m ≤ j ∧ j < k ⇒ g(j) < n ∧ (∀i:num. i < n ⇒ Q(i, j) = vec_form_basis⟨n, k⟩(g, i, j))",
					},
					Conclusion: "F(Q) = &0",
				},
				Derive(func(b *Argument) {
					b.Induct("m")
					b.Base(
						"when every column is a coordinate column, Q agrees with a coordinate frame on the block",
						func(c *Argument) {
							Q := c.FixAs[Fun2[Nat, Nat, Real]]("Q")
							g := c.FixAs[Fun[Nat, Nat]]("g")
							agree := c.Assume()
							c.Show(
								"F reads only the block",
								By(
									agree,
									block.At(Q, c.TermAs[Fun2[Nat, Nat, Real]]("vec_form_basis⟨n, k⟩(g)")),
									vanish.At(g),
									nat_order.ZeroLessEq))
						})
					b.Step(
						"one more column may be arbitrary",
						func(c *Argument, ih Fact) {
							Q := c.FixAs[Fun2[Nat, Nat, Real]]("Q")
							g := c.FixAs[Fun[Nat, Nat]]("g")
							later := c.Assume()
							m := c.TermAs[Nat]("m")
							c.Cases(c.Term("m < k"))
							c.When(
								"column m lies in the block",
								func(d *Argument, inside Fact) {
									pastM := d.Have(
										"the columns past m are coordinate columns",
										"∀j:num. m < j ∧ j < k ⇒ g(j) < n ∧ (∀i:num. i < n ⇒ Q(i, j) = vec_form_basis⟨n, k⟩(g, i, j))",
										By(later, nat_order.SucLessEqIffLessThan))
									kept := d.Have(
										"F vanishes with column m kept on the rows below n",
										"F(λi:num. λl:num. COND(l = m, COND(i < n, Q(i, m), &0), Q(i, l))) = &0",
										By(linear, inside, ih, pastM, nat_order.LessEqRefl, At(oneColumn, n, k, F, m, Q, g, n)))
									agree := d.Have(
										"on the block that frame is Q",
										"∀i j:num. i < n ∧ j < k ⇒ Q(i, j) = COND(j = m, COND(i < n, Q(i, m), &0), Q(i, j))",
										ByArith())
									d.Show(
										"F reads only the block",
										By(
											agree,
											kept,
											block.At(
												Q,
												d.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λl:num. COND(l = m, COND(i < n, Q(i, m), &0), Q(i, l))"))))
								})
							c.Otherwise(
								"past the block nothing is asked of column m",
								func(d *Argument, outside Fact) {
									d.Show(
										"the hypothesis at m holds vacuously",
										ByArith(outside, ih.At(Q, g)))
								})
						})
				}))
			a.Show(
				"at m = k every column may be arbitrary",
				ByArith(columns.At(k, P, a.TermAs[Fun[Nat, Nat]]("λj:num. 0"))))
		})
	}),
})}

// AlternatingVanishing — a function of a frame that reads only its n×k
// block, is linear in each column and vanishes on two equal adjacent
// columns, and that vanishes at every increasing coordinate frame,
// vanishes everywhere. At a coordinate frame its indices are sorted by
// exchanging adjacent columns, and the coordinate frames span.
var AlternatingVanishing = alternatingVanishingThm{family.Add(registry.ProofEntry{
	Name: "AlternatingVanishing",
	Key:  "prop_22adcfc00eeaea70",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀F:((num → num → real) → real). ∀P:(num → num → real).",
		Hypotheses: []string{
			"«reads the block»(F)",
			"«column linear»(F)",
			"«adjacent alternating»(F)",
			"∀a:(num → num). a ∈ vec_form_indices(n, k) ⇒ F(vec_form_basis⟨n, k⟩(a)) = &0",
		},
		Conclusion: "F(P) = &0",
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		F *Arrow[Fun2[Nat, Nat, Real], Real],
		P *Arrow2[Nat, Nat, Real],
		block, linear, alternating, increasing Fact,
	) {
		exchange := arg.Have(
			"exchanging two adjacent indices exchanges two adjacent columns of the frame",
			Statement{
				Binders:    "∀h:(num → num). ∀j:num.",
				Hypotheses: []string{"j + 1 < k"},
				Conclusion: "F( " +
					"    vec_form_basis⟨n, k⟩(λl:num. COND(l = j, h(j + 1), COND(l = j + 1, h(j), h(l))))) = " +
					"-F(vec_form_basis⟨n, k⟩(h))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("h")
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				frame := b.Have(
					"the frame of the exchanged indices is the frame with two columns exchanged",
					"vec_form_basis⟨n, k⟩(λl:num. COND(l = j, h(j + 1), COND(l = j + 1, h(j), h(l)))) = "+
						"(λi:num. λl:num. "+
						"    COND(l = j, "+
						"        vec_form_basis⟨n, k⟩(h, i, j + 1), "+
						"        COND(l = j + 1, vec_form_basis⟨n, k⟩(h, i, j), vec_form_basis⟨n, k⟩(h, i, l))))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.FixAs[Nat]("l")
						c.Show(
							"entry by entry, the exchange is the same",
							Simp(Fwd(formBasisDef)),
							ByArith(below))
					}))
				b.Show(
					"so F changes sign",
					By(
						frame,
						linear,
						alternating,
						below,
						At(AdjacentSwap, k, F, b.TermAs[Fun2[Nat, Nat, Real]]("vec_form_basis⟨n, k⟩(h)"), j)))
			}))
		repeat := arg.Have(
			"two equal adjacent indices give two equal adjacent columns",
			"∀h:(num → num). ∀j:num. j + 1 < k ∧ h(j) = h(j + 1) ⇒ F(vec_form_basis⟨n, k⟩(h)) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("h")
				j := b.FixAs[Nat]("j")
				equal := b.Assume()
				columns := b.Have(
					"columns j and j + 1 of the frame agree",
					"∀r:num. vec_form_basis⟨n, k⟩(h, r, j) = vec_form_basis⟨n, k⟩(h, r, j + 1)",
					ByArith(equal, formBasisDef))
				b.Show(
					"so F vanishes",
					By(columns, equal, alternating.At(b.TermAs[Fun2[Nat, Nat, Real]]("vec_form_basis⟨n, k⟩(h)"), j)))
			}))
		sorted := arg.Have(
			"an increasing sequence below n has the frame of an increasing index list",
			Statement{
				Binders:    "∀h:(num → num).",
				Hypotheses: []string{"∀j:num. j < k ⇒ h(j) < n", "∀i j:num. i < j ∧ j < k ⇒ h(i) < h(j)"},
				Conclusion: "F(vec_form_basis⟨n, k⟩(h)) = &0",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("h")
				given := b.Assume()
				properties := b.Have(
					"cut off at k, h lies below n, increases, and is 0 from k on",
					"(∀j:num. j < k ⇒ COND(j < k, h(j), 0) < n) ∧ "+
						"(∀i j:num. i < j ∧ j < k ⇒ COND(i < k, h(i), 0) < COND(j < k, h(j), 0)) ∧ "+
						"(∀j:num. k ≤ j ⇒ COND(j < k, h(j), 0) = 0)",
					ByArith(given))
				index := b.Have(
					"so it is an increasing index list",
					"(λj:num. COND(j < k, h(j), 0)) ∈ vec_form_indices(n, k)",
					Simp(Fwd(FormIndicesDef)),
					By(properties))
				sameFrame := b.Have(
					"the cut leaves the frame unchanged",
					"vec_form_basis⟨n, k⟩(λj:num. COND(j < k, h(j), 0)) = vec_form_basis⟨n, k⟩(h)",
					Funext(),
					ByArith(formBasisDef))
				b.Show(
					"so F vanishes at it",
					By(index, sameFrame, increasing.At(b.TermAs[Fun[Nat, Nat]]("λj:num. COND(j < k, h(j), 0)"))))
			}))
		coordinates := arg.Have(
			"F vanishes at every coordinate frame below n",
			"∀f:(num → num). (∀j:num. j < k ⇒ f(j) < n) ⇒ F(vec_form_basis⟨n, k⟩(f)) = &0",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[Nat, Nat]]("f")
				bounded := b.Assume()
				b.Show(
					"sorting its indices",
					By(
						exchange,
						repeat,
						sorted,
						bounded,
						At(
							SortingVanishing,
							n,
							k,
							b.TermAs[Fun[Fun[Nat, Nat], Real]]("λh:(num → num). F(vec_form_basis⟨n, k⟩(h))"),
							f)))
			}))
		arg.Show(
			"so F vanishes everywhere, the coordinate frames spanning",
			By(block, linear, coordinates, At(CoordinateFrameSpanning, n, k, F, P)))
	}),
})}

// FormIndicesFinite — there are finitely many increasing lists of k
// indices below n: each is a map sending the points below k below n and
// every other point to 0, and those maps are finitely many.
var FormIndicesFinite = formIndicesFiniteThm{family.Add(registry.ProofEntry{
	Name: "FormIndicesFinite",
	Key:  "prop_7a0ad55953916d11",
	Build: family.Theorem("∀n k:num. finite(vec_form_indices(n, k))",
		func(a *Argument, n, k *Expr[Nat]) {
			maps := a.TermAs[Set[Fun[Nat, Nat]]](
				"{h:(num → num) | " +
					"    (∀x:num. x ∈ {j:num | j < k} ⇒ h(x) ∈ {i:num | i < n}) ∧ " +
					"    (∀x:num. x ∉ {j:num | j < k} ⇒ h(x) = 0)}")
			finiteMaps := a.Have(
				"the maps from the points below k to the points below n, 0 elsewhere, are finitely many",
				"finite({h:(num → num) | "+
					"        (∀x:num. x ∈ {j:num | j < k} ⇒ h(x) ∈ {i:num | i < n}) ∧ "+
					"        (∀x:num. x ∉ {j:num | j < k} ⇒ h(x) = 0)})",
				By(
					num_segment.FiniteBelowStrict.At(k),
					num_segment.FiniteBelowStrict.At(n),
					cardinality.FiniteFunspace.At(
						a.TermAs[Set[Nat]]("{j:num | j < k}"),
						a.TermAs[Set[Nat]]("{i:num | i < n}"),
						a.TermAs[Nat]("0"))))
			inside := a.Have(
				"an increasing list of indices is such a map",
				"vec_form_indices(n, k) ⊆ "+
					"{h:(num → num) | "+
					"    (∀x:num. x ∈ {j:num | j < k} ⇒ h(x) ∈ {i:num | i < n}) ∧ "+
					"    (∀x:num. x ∉ {j:num | j < k} ⇒ h(x) = 0)}",
				Simp(Fwd(FormIndicesDef)),
				ByArith(set_basic.SubsetDef))
			a.Show(
				"a subset of a finite set is finite",
				By(
					finiteMaps,
					inside,
					finite_set.FiniteSubset.At(a.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)"), maps)))
		}),
})}

// MinorBasisDelta — the k×k minor of an increasing coordinate frame at an
// increasing list of rows has determinant 1 when the rows are the frame's
// own indices and 0 otherwise. At its own indices the minor is the
// identity, the indices being distinct. Otherwise some index of the frame
// is none of the rows, since an increasing list whose entries all occur
// in another increasing list of the same length is that list; the column
// of the minor at that index is zero.
var MinorBasisDelta = minorBasisDeltaThm{family.Add(registry.ProofEntry{
	Name: "MinorBasisDelta",
	Key:  "prop_fc68bc8d1fecf193",
	Build: family.Sections(Statement{
		Binders: "∀n k:num. ∀a b:(num → num).",
		Hypotheses: []string{
			"a ∈ vec_form_indices(n, k)",
			"b ∈ vec_form_indices(n, k)",
		},
		Conclusion: "determinant(real_ring, " +
			"    k, " +
			"    λi:num. λj:num. COND(i < k ∧ j < k, vec_form_basis⟨n, k⟩(b, a(i), j), &0)) = " +
			"COND(a = b, &1, &0)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		zeroColumn := ctx.Lemma(Statement{
			Binders: "∀k:num. ∀M:(num → num → real). ∀j:num.",
			Hypotheses: []string{
				"matrix_over(real_ring, k, M)",
				"j < k",
				"∀i:num. M(i, j) = &0",
			},
			Conclusion: "determinant(real_ring, k, M) = &0",
		}, func(
			a *Argument,
			k *Expr[Nat],
			M *Arrow2[Nat, Nat, Real],
			j *Expr[Nat],
			over, inside, zero Fact,
		) {
			laws := a.Conjuncts(
				a.Unfolded(a.Have(
					"the determinant is linear in each column",
					"column_multilinear(real_ring, k, determinant(real_ring, k))",
					By(determinant.DeterminantColumnMultilinear.Read(real_ring.CommRingOn).At(k))),
					determinant.ColumnMultilinearDef),
				"determinants lie in the carrier",
				"additivity in a column",
				"homogeneity in a column")
			zeroVector := a.Have(
				"the zero vector lies in the finite free module",
				"(λr:num. &0) ∈ finite_supp(&0, 𝕌, {i:num | i < k})",
				By(
					set_basic.InUniv,
					matrix.CoordinateVectorMember.At(
						a.TermAs[module_record.RingOps[Real]]("real_ring"), k, a.TermAs[Fun[Nat, Real]]("λr:num. &0"))))
			padding := a.Have(
				"M vanishes outside its k×k block",
				"∀i j:num. k ≤ i ∨ k ≤ j ⇒ M(i, j) = &0",
				By(over, matrix.MatrixOverEntries.Read(real_ring.CommRingOn).At(k, M)))
			unchanged := a.Have(
				"putting zero times the zero vector into column j leaves M unchanged",
				"matrix_replace_column(real_ring, k, M, j, fun_smul(real_ring.mul, &0, λr:num. &0)) = M",
				Funext(),
				Simp(Fwd(matrix.ColumnReplaceDef), Fwd(function_module.FunSmulDef), Fwd(real_ring.RealRingDef)),
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					c := b.FixAs[Nat]("c")
					b.Show(
						"inside the block column j is zero, outside it M is zero",
						By(padding.At(r, c), zero.At(r), nat_order.NotLessThan, real_ring.MulRightZero))
				}))
			a.Show(
				"so the determinant is zero times a determinant",
				By(
					over,
					inside,
					zeroVector,
					unchanged,
					laws[2].At(M, j, a.TermAs[Fun[Nat, Real]]("λr:num. &0"), a.TermAs[Real]("&0")),
					set_basic.InUniv,
					real_ring.MulLeftZero))
		})
		sameRows := ctx.Lemma(Statement{
			Binders: "∀n k:num. ∀a b:(num → num).",
			Hypotheses: []string{
				"a ∈ vec_form_indices(n, k)",
				"b ∈ vec_form_indices(n, k)",
				"∀j:num. j < k ⇒ ∃i:num. i < k ∧ a(i) = b(j)",
			},
			Conclusion: "a = b",
		}, func(arg *Argument, n, k *Expr[Nat], a, b *Arrow[Nat, Nat], aIn, bIn, covered Fact) {
			aParts := arg.Conjuncts(
				arg.Unfolded(aIn, FormIndicesDef),
				"a is below n",
				"a increases",
				"a vanishes from k on")
			bParts := arg.Conjuncts(
				arg.Unfolded(bIn, FormIndicesDef),
				"b is below n",
				"b increases",
				"b vanishes from k on")
			σ, matched := arg.ObtainAs[Fun[Nat, Nat]](
				"choose for each j below k a position σ(j) of b(j) in a",
				"∃σ:(num → num). ∀j:num. j < k ⇒ σ(j) < k ∧ a(σ(j)) = b(j)",
				By(covered))
			increasing := arg.Have(
				"σ increases, since a and b do",
				"∀j:num. suc(j) < k ⇒ σ(j) < σ(suc(j))",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					next := c.Assume()
					below := c.Have(
						"j lies below k",
						"j < k",
						ByArith(next))
					step := c.Have(
						"b increases from j to j + 1",
						"b(j) < b(suc(j))",
						ByArith(next, bParts[1].At(j, c.TermAs[Nat]("suc(j)"))))
					c.Show(
						"σ(j + 1) ≤ σ(j) would make a decrease or repeat",
						By(
							below,
							next,
							step,
							matched.At(j),
							matched.At(c.TermAs[Nat]("suc(j)")),
							aParts[1].At(c.TermAs[Nat]("σ(suc(j))"), c.TermAs[Nat]("σ(j)")),
							nat_order.LessThanTrichotomy.At(c.TermAs[Nat]("σ(j)"), c.TermAs[Nat]("σ(suc(j))")),
							nat_order.LessThanIrrefl,
							nat_order.LessThanAsym))
				}))
			identity := arg.Have(
				"an increasing self-map of the points below k is the identity",
				"∀j:num. j < k ⇒ σ(j) = j",
				By(matched, increasing, At(num_segment.IncreasingSelfMapIsIdentity, k, σ)))
			arg.Show(
				"a and b agree below k through σ, and both vanish from k on",
				Funext(),
				Derive(func(c *Argument) {
					x := c.FixAs[Nat]("x")
					c.Cases(c.Term("x < k"))
					c.When(
						"below k, b(x) = a(σ(x)) = a(x)",
						func(d *Argument, below Fact) {
							d.Show(
								"σ fixes x",
								By(Normalized, below, identity.At(x), matched.At(x)))
						})
					c.Otherwise(
						"from k on both lists are 0",
						func(d *Argument, beyond Fact) {
							d.Show(
								"both tails vanish",
								ByArith(beyond, aParts[2].At(x), bParts[2].At(x)))
						})
				}))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			n, k *Expr[Nat],
			a, b *Arrow[Nat, Nat],
			aIn, bIn Fact,
		) {
			arg.Cases(arg.Term("a = b"))
			arg.When(
				"at its own indices the minor is the identity",
				func(c *Argument, same Fact) {
					c.Do(same.Rw())
					bParts := c.Conjuncts(
						c.Unfolded(bIn, FormIndicesDef),
						"b is below n",
						"b increases",
						"b vanishes from k on")
					identity := c.Have(
						"the minor is the identity matrix, b being one-to-one below k",
						"(λi:num. λj:num. COND(i < k ∧ j < k, vec_form_basis⟨n, k⟩(b, b(i), j), &0)) = "+
							"matrix_identity(real_ring, k)",
						Funext(),
						Simp(Fwd(formBasisDef), Fwd(matrix.MatrixIdentityDef), Fwd(real_ring.RealRingDef)),
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							j := d.FixAs[Nat]("j")
							d.Show(
								"b(i) = b(j) below k only at i = j",
								By(
									bParts[1].At(i, j),
									bParts[1].At(j, i),
									bParts[0].At(i),
									nat_order.LessThanTrichotomy.At(i, j),
									nat_order.LessThanIrrefl))
						}))
					c.Show(
						"the identity has determinant one",
						By(identity, determinant.DeterminantIdentity.Read(real_ring.CommRingOn).At(k)))
				})
			arg.Otherwise(
				"at other rows the minor has a zero column",
				func(c *Argument, other Fact) {
					m, missing := c.ObtainAs[Nat](
						"some index of b is none of the rows",
						"∃m:num. m < k ∧ (∀i:num. i < k ⇒ a(i) ≠ b(m))",
						By(Normalized, other, aIn, bIn, At(sameRows, n, k, a, b)))
					parts := c.Conjuncts(
						missing,
						"m lies below k",
						"no row is b(m)")
					minor := c.TermAs[Fun2[Nat, Nat, Real]](
						"λi:num. λj:num. COND(i < k ∧ j < k, vec_form_basis⟨n, k⟩(b, a(i), j), &0)")
					zero := c.Have(
						"column m of the minor is zero",
						"∀i:num. COND(i < k ∧ m < k, vec_form_basis⟨n, k⟩(b, a(i), m), &0) = &0",
						c.ForEach(func(i *Expr[Nat]) Action {
							return By(parts[1].At(i), formBasisDef)
						}))
					over := c.Have(
						"the minor is a matrix over the reals",
						"matrix_over(real_ring, "+
							"    k, "+
							"    λi:num. λj:num. COND(i < k ∧ j < k, vec_form_basis⟨n, k⟩(b, a(i), j), &0))",
						Simp(Fwd(matrix.MatrixOverEntries.Read(real_ring.CommRingOn)), Fwd(real_ring.RealRingDef)),
						By(set_basic.InUniv, nat_order.NotLessThan))
					c.Show(
						"a matrix with a zero column has determinant zero",
						By(other, over, parts[0], zero, At(zeroColumn, k, minor, m)))
				})
		})
	}),
})}

// MinorDeterminantAlternating — at rows a(i) below n, the determinant of
// the k×k minor of a frame reads only the frame's n×k block, is linear in
// each column, and vanishes when two of the first k columns agree on the
// rows below n. A column of the frame enters the minor as the matching
// column read at the rows, where the determinant is linear and alternating.
var MinorDeterminantAlternating = minorDeterminantAlternatingThm{family.Add(registry.ProofEntry{
	Name: "MinorDeterminantAlternating",
	Key:  "prop_1e88ad65bf26a0dd",
	Build: family.Theorem(Statement{
		Binders:    "∀n k:num. ∀a:(num → num).",
		Hypotheses: []string{"∀i:num. i < k ⇒ a(i) < n"},
		Conclusion: "«reads the block»(«minor determinant»(a)) ∧ " +
			"«column linear»(«minor determinant»(a)) ∧ " +
			"(∀X:(num → num → real). ∀i j:num. " +
			"    i < j ∧ j < k ∧ (∀r:num. r < n ⇒ X(r, i) = X(r, j)) ⇒ «minor determinant»(a, X) = &0)",
	}, func(arg *Argument, n, k *Expr[Nat], a *Arrow[Nat, Nat], rows Fact) {
		over := arg.Have(
			"every minor is a matrix over the reals",
			"∀X:(num → num → real). "+
				"    matrix_over(real_ring, k, λi:num. λj:num. COND(i < k ∧ j < k, X(a(i), j), &0))",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Real]]("X")
				b.Show(
					"its entries are reals and vanish outside the k×k block",
					Simp(Fwd(matrix.MatrixOverEntries.Read(real_ring.CommRingOn)), Fwd(real_ring.RealRingDef)),
					By(set_basic.InUniv, nat_order.NotLessThan))
			}))
		arg.Show(
			"the three properties, through the minor",
			SplitConjAll(
				Case(
					"the minor reads the frame only at rows a(i) below n of its first k columns",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[Nat, Nat, Real]]("X")
						b.FixAs[Fun2[Nat, Nat, Real]]("Y")
						agree := b.Assume()
						same := b.Have(
							"the two minors agree",
							"(λi:num. λj:num. COND(i < k ∧ j < k, X(a(i), j), &0)) = "+
								"(λi:num. λj:num. COND(i < k ∧ j < k, Y(a(i), j), &0))",
							Funext(),
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								j := c.FixAs[Nat]("j")
								c.Show(
									"at a row a(i) below n the frames agree",
									By(rows.At(i), agree.At(c.TermAs[Nat]("a(i)"), j)))
							}))
						b.Show(
							"and so do their determinants",
							By(same))
					})),
				Case(
					"a column of the frame enters the minor linearly, where the determinant is linear",
					Derive(func(b *Argument) {
						X := b.FixAs[Fun2[Nat, Nat, Real]]("X")
						s := b.FixAs[Nat]("s")
						u := b.FixAs[Fun[Nat, Real]]("u")
						v := b.FixAs[Fun[Nat, Real]]("v")
						c := b.FixAs[Real]("c")
						inside := b.Assume()
						minor := b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. COND(i < k ∧ j < k, X(a(i), j), &0)")
						replaced := b.Have(
							"putting a column w in column s of the frame puts w read at the rows in column s of the minor",
							"∀w:(num → real). "+
								"    (λi:num. λj:num. COND(i < k ∧ j < k, COND(j = s, w(a(i)), X(a(i), j)), &0)) = "+
								"    matrix_replace_column(real_ring, "+
								"        k, "+
								"        λi:num. λj:num. COND(i < k ∧ j < k, X(a(i), j), &0), "+
								"        s, "+
								"        λr:num. COND(r < k, w(a(r)), &0))",
							Derive(func(d *Argument) {
								d.FixAs[Fun[Nat, Real]]("w")
								d.Show(
									"entry by entry",
									Funext(),
									Derive(func(e *Argument) {
										e.FixAs[Nat]("i")
										e.FixAs[Nat]("j")
										e.Show(
											"both read w at the row in column s and X elsewhere",
											Simp(Fwd(matrix.ColumnReplaceDef), Fwd(real_ring.RealRingDef)),
											ByArith())
									}))
							}))
						inModule := b.Have(
							"such a column lies in the finite free module",
							"∀w:(num → real). (λr:num. COND(r < k, w(a(r)), &0)) ∈ finite_supp(&0, 𝕌, {i:num | i < k})",
							Derive(func(d *Argument) {
								d.FixAs[Fun[Nat, Real]]("w")
								d.Show(
									"it vanishes from k on",
									ByArith(
										set_basic.InUniv,
										matrix.CoordinateVectorMember.At(
											d.TermAs[module_record.RingOps[Real]]("real_ring"),
											k,
											d.TermAs[Fun[Nat, Real]]("λr:num. COND(r < k, w(a(r)), &0)"))))
							}))
						combined := b.Have(
							"the column of c·u + v is c times the column of u plus the column of v",
							"fun_add(real_ring.add, "+
								"    fun_smul(real_ring.mul, c, λr:num. COND(r < k, u(a(r)), &0)), "+
								"    λr:num. COND(r < k, v(a(r)), &0)) = "+
								"(λr:num. COND(r < k, c * u(a(r)) + v(a(r)), &0))",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("r")
								d.Show(
									"entry by entry",
									Simp(Fwd(function_module.FunAddDef), Fwd(function_module.FunSmulDef), Fwd(real_ring.RealRingDef)),
									ByArith())
							}))
						scaled := b.Have(
							"c times the column of u is the column of c·u",
							"fun_smul(real_ring.mul, c, λr:num. COND(r < k, u(a(r)), &0)) = "+
								"(λr:num. COND(r < k, c * u(a(r)), &0))",
							Funext(),
							Derive(func(d *Argument) {
								d.FixAs[Nat]("r")
								d.Show(
									"entry by entry",
									Simp(Fwd(function_module.FunSmulDef), Fwd(real_ring.RealRingDef)),
									ByArith())
							}))
						scaledIn := b.Have(
							"so it lies in the finite free module too",
							"fun_smul(real_ring.mul, c, λr:num. COND(r < k, u(a(r)), &0)) ∈ "+
								"finite_supp(&0, 𝕌, {i:num | i < k})",
							By(scaled, inModule.At(b.TermAs[Fun[Nat, Real]]("λi:num. c * u(i)"))))
						laws := b.Conjuncts(
							b.Unfolded(
								b.Have(
									"the determinant is linear in each column",
									"column_multilinear(real_ring, k, determinant(real_ring, k))",
									By(determinant.DeterminantColumnMultilinear.Read(real_ring.CommRingOn).At(k))),
								determinant.ColumnMultilinearDef),
							"determinants lie in the carrier",
							"additivity in a column",
							"homogeneity in a column")
						uColumn := b.TermAs[Fun[Nat, Real]]("λr:num. COND(r < k, u(a(r)), &0)")
						vColumn := b.TermAs[Fun[Nat, Real]]("λr:num. COND(r < k, v(a(r)), &0)")
						b.Show(
							"additivity and homogeneity in column s of the minor",
							ByArith(
								over.At(X),
								inside,
								scaledIn,
								combined,
								inModule.At(u),
								inModule.At(v),
								replaced.At(b.TermAs[Fun[Nat, Real]]("λi:num. c * u(i) + v(i)")),
								replaced.At(u),
								replaced.At(v),
								laws[1].At(
									minor,
									s,
									b.TermAs[Fun[Nat, Real]]("fun_smul(real_ring.mul, c, λr:num. COND(r < k, u(a(r)), &0))"),
									vColumn),
								laws[2].At(minor, s, uColumn, c),
								set_basic.InUniv))
					})),
				Case(
					"two columns agreeing on the rows below n give two equal columns of the minor",
					Derive(func(b *Argument) {
						X := b.FixAs[Fun2[Nat, Nat, Real]]("X")
						i := b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						parts := b.Conjuncts(
							b.Assume(),
							"i lies below j",
							"j lies below k",
							"columns i and j of X agree on the rows below n")
						minor := b.TermAs[Fun2[Nat, Nat, Real]]("λp:num. λq:num. COND(p < k ∧ q < k, X(a(p), q), &0)")
						same := b.Have(
							"columns i and j of the minor agree, its rows lying below n",
							"transpose(λp:num. λq:num. COND(p < k ∧ q < k, X(a(p), q), &0), i) = "+
								"transpose(λp:num. λq:num. COND(p < k ∧ q < k, X(a(p), q), &0), j)",
							Funext(),
							Derive(func(c *Argument) {
								r := c.FixAs[Nat]("r")
								c.Show(
									"entry by entry",
									ByArith(parts[0], parts[1], rows.At(r), parts[2].At(c.TermAs[Nat]("a(r)")), matrix.TransposeDef))
							}))
						b.Show(
							"a matrix with two equal columns has determinant zero",
							ByArith(
								parts[0],
								parts[1],
								same,
								over.At(X),
								determinant.DeterminantEqualColumns.Read(real_ring.CommRingOn).At(k, minor, i, j)))
					}))))
	}),
})}

// MinorCombinationAlternating — a combination of the minor determinants at
// the increasing index lists, with any weights, reads only the n×k block of
// its frame, is linear in each column, and vanishes when two of the first k
// columns agree on the rows below n: every minor determinant at an
// increasing index list does, and each property passes through the finite
// sum term by term.
var MinorCombinationAlternating = minorCombinationAlternatingThm{family.Add(registry.ProofEntry{
	Name: "MinorCombinationAlternating",
	Key:  "prop_7d169d84f6b3e462",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀w:((num → num) → real).",
		Conclusion: "«reads the block»(«combination») ∧ " +
			"«column linear»(«combination») ∧ " +
			"(∀X:(num → num → real). ∀i j:num. " +
			"    i < j ∧ j < k ∧ (∀r:num. r < n ⇒ X(r, i) = X(r, j)) ⇒ «combination»(X) = &0)",
		Abbrev: Abbrev{
			{Name: "combination", Text: "λP:(num → num → real). " +
				"    Σ_{a∈vec_form_indices(n, k)} w(a) * «minor determinant»(a, P)"},
		},
	}, func(arg *Argument, n, k *Expr[Nat], w *Arrow[Fun[Nat, Nat], Real]) {
		indices := arg.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)")
		rows := arg.Have(
			"the entries of an increasing index list lie below n",
			"∀a:(num → num). a ∈ vec_form_indices(n, k) ⇒ ∀i:num. i < k ⇒ a(i) < n",
			BySets(FormIndicesDef.At(n, k)))
		blockMinor := arg.Have(
			"at an increasing index list the minor determinant reads only the block",
			"∀a:(num → num). a ∈ vec_form_indices(n, k) ⇒ «reads the block»(«minor determinant»(a))",
			Derive(func(b *Argument) {
				a := b.FixAs[Fun[Nat, Nat]]("a")
				b.Show(
					"its rows lie below n",
					By(b.Assume(), rows.At(a), At(MinorDeterminantAlternating, n, k, a)))
			}))
		linearMinor := arg.Have(
			"at an increasing index list the minor determinant is linear in each column",
			"∀a:(num → num). a ∈ vec_form_indices(n, k) ⇒ «column linear»(«minor determinant»(a))",
			Derive(func(b *Argument) {
				a := b.FixAs[Fun[Nat, Nat]]("a")
				b.Show(
					"its rows lie below n",
					By(b.Assume(), rows.At(a), At(MinorDeterminantAlternating, n, k, a)))
			}))
		alternatingMinor := arg.Have(
			"at an increasing index list the minor determinant vanishes on two columns equal below row n",
			"∀a:(num → num). "+
				"    a ∈ vec_form_indices(n, k) ⇒ "+
				"    ∀X:(num → num → real). ∀i j:num. "+
				"        i < j ∧ j < k ∧ (∀r:num. r < n ⇒ X(r, i) = X(r, j)) ⇒ «minor determinant»(a, X) = &0",
			Derive(func(b *Argument) {
				a := b.FixAs[Fun[Nat, Nat]]("a")
				b.Show(
					"its rows lie below n",
					By(b.Assume(), rows.At(a), At(MinorDeterminantAlternating, n, k, a)))
			}))
		arg.Show(
			"the three properties pass from the minor determinants to the combination",
			SplitConjAll(
				Case(
					"the combination reads only the block, as every minor determinant does",
					Derive(func(b *Argument) {
						X := b.FixAs[Fun2[Nat, Nat, Real]]("X")
						Y := b.FixAs[Fun2[Nat, Nat, Real]]("Y")
						agree := b.Assume()
						termwise := b.Have(
							"each term reads only the block",
							Statement{
								Binders:    "∀a:(num → num).",
								Hypotheses: []string{"a ∈ vec_form_indices(n, k)"},
								Conclusion: "w(a) * «minor determinant»(a, X) = w(a) * «minor determinant»(a, Y)",
							},
							Derive(func(d *Argument) {
								a := d.FixAs[Fun[Nat, Nat]]("a")
								d.Show(
									"the minor determinant at a reads only the block",
									By(agree, d.Assume(), blockMinor.At(a, X, Y)))
							}))
						b.Show(
							"so the two sums agree term by term",
							By(
								termwise,
								real_sum.Congruence.At(
									indices,
									b.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). w(a) * «minor determinant»(a, X)"),
									b.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). w(a) * «minor determinant»(a, Y)"))))
					})),
				Case(
					"the combination is linear in each column, as every minor determinant is",
					Derive(func(b *Argument) {
						X := b.FixAs[Fun2[Nat, Nat, Real]]("X")
						s := b.FixAs[Nat]("s")
						u := b.FixAs[Fun[Nat, Real]]("u")
						v := b.FixAs[Fun[Nat, Real]]("v")
						c := b.FixAs[Real]("c")
						inside := b.Assume()
						termwise := b.Have(
							"each term is linear in column s",
							Statement{
								Binders:    "∀a:(num → num).",
								Hypotheses: []string{"a ∈ vec_form_indices(n, k)"},
								Conclusion: "w(a) * " +
									"«minor determinant»(a, λi:num. λl:num. COND(l = s, c * u(i) + v(i), X(i, l))) = " +
									"c * (w(a) * «minor determinant»(a, λi:num. λl:num. COND(l = s, u(i), X(i, l)))) + " +
									"w(a) * «minor determinant»(a, λi:num. λl:num. COND(l = s, v(i), X(i, l)))",
							},
							Derive(func(d *Argument) {
								a := d.FixAs[Fun[Nat, Nat]]("a")
								d.Show(
									"the minor determinant at a is linear in column s",
									ByArith(inside, d.Assume(), Scaled(d.TermAs[Real]("w(a)"), linearMinor.At(a, X, s, u, v, c))))
							}))
						uTerms := b.TermAs[Fun[Fun[Nat, Nat], Real]](
							"λa:(num → num). w(a) * «minor determinant»(a, λi:num. λl:num. COND(l = s, u(i), X(i, l)))")
						vTerms := b.TermAs[Fun[Fun[Nat, Nat], Real]](
							"λa:(num → num). w(a) * «minor determinant»(a, λi:num. λl:num. COND(l = s, v(i), X(i, l)))")
						b.Show(
							"so is the finite sum",
							ByArith(
								At(FormIndicesFinite, n, k),
								termwise,
								real_sum.Congruence.At(
									indices,
									b.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
										"    w(a) * «minor determinant»(a, λi:num. λl:num. COND(l = s, c * u(i) + v(i), X(i, l)))"),
									b.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
										"    c * (w(a) * «minor determinant»(a, λi:num. λl:num. COND(l = s, u(i), X(i, l)))) + "+
										"    w(a) * «minor determinant»(a, λi:num. λl:num. COND(l = s, v(i), X(i, l)))")),
								real_sum.Add.At(
									b.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
										"    c * (w(a) * «minor determinant»(a, λi:num. λl:num. COND(l = s, u(i), X(i, l))))"),
									vTerms,
									indices),
								real_sum.ScalarLeft.At(c, uTerms, indices)))
					})),
				Case(
					"the combination vanishes on two columns equal below row n, as every minor determinant does",
					Derive(func(b *Argument) {
						X := b.FixAs[Fun2[Nat, Nat, Real]]("X")
						i := b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						equal := b.Assume()
						termwise := b.Have(
							"each term vanishes",
							"∀a:(num → num). a ∈ vec_form_indices(n, k) ⇒ w(a) * «minor determinant»(a, X) = &0",
							Derive(func(d *Argument) {
								a := d.FixAs[Fun[Nat, Nat]]("a")
								d.Show(
									"the minor determinant at a vanishes",
									ByArith(equal, d.Assume(), alternatingMinor.At(a, X, i, j)))
							}))
						b.Show(
							"so does the sum",
							By(
								termwise,
								real_sum.EqZero.At(
									indices,
									b.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). w(a) * «minor determinant»(a, X)"))))
					}))))
	}),
})}

// AlternatingExpansion — a function of a frame that reads only its n×k
// block, is linear in each column and vanishes on two equal adjacent
// columns is the sum, over the increasing index lists a, of its value at
// the coordinate frame of a times the determinant of the minor of the
// frame at the rows a. The right side, a combination of minor determinants,
// has the three properties, so the difference of the two sides has them; it
// vanishes at every increasing coordinate frame, where the minors are the
// identity or have a zero column, and so everywhere.
var AlternatingExpansion = alternatingExpansionThm{family.Add(registry.ProofEntry{
	Name: "AlternatingExpansion",
	Key:  "prop_dbcffd6c1ed2cf7a",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀F:((num → num → real) → real). ∀P:(num → num → real).",
		Hypotheses: []string{
			"«reads the block»(F)",
			"«column linear»(F)",
			"«adjacent alternating»(F)",
		},
		Conclusion: "F(P) = " +
			"Σ_{a∈vec_form_indices(n, k)} F(vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)",
		Abbrev: Abbrev{
			{Name: "difference", Text: "λQ:(num → num → real). " +
				"    F(Q) - Σ_{a∈vec_form_indices(n, k)} F(vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, Q)"},
		},
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		F *Arrow[Fun2[Nat, Nat, Real], Real],
		P *Arrow2[Nat, Nat, Real],
		block, linear, alternating Fact,
	) {
		indices := arg.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)")
		expansion := arg.Conjuncts(
			At(
				MinorCombinationAlternating,
				n,
				k,
				arg.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). F(vec_form_basis⟨n, k⟩(a))")),
			"the expansion reads only the block",
			"the expansion is linear in each column",
			"the expansion vanishes on two columns equal below row n")
		blockDifference := arg.Have(
			"the difference reads only the block",
			"«reads the block»(«difference»)",
			Derive(func(d *Argument) {
				X := d.FixAs[Fun2[Nat, Nat, Real]]("X")
				Y := d.FixAs[Fun2[Nat, Nat, Real]]("Y")
				agree := d.Assume()
				d.Show(
					"F and its expansion do",
					By(agree, block.At(X, Y), expansion[0].At(X, Y)))
			}))
		linearDifference := arg.Have(
			"the difference is linear in each column",
			"«column linear»(«difference»)",
			Derive(func(d *Argument) {
				X := d.FixAs[Fun2[Nat, Nat, Real]]("X")
				s := d.FixAs[Nat]("s")
				u := d.FixAs[Fun[Nat, Real]]("u")
				v := d.FixAs[Fun[Nat, Real]]("v")
				c := d.FixAs[Real]("c")
				inside := d.Assume()
				d.Show(
					"F and its expansion are",
					ByArith(inside, linear.At(X, s, u, v, c), expansion[1].At(X, s, u, v, c)))
			}))
		alternatingDifference := arg.Have(
			"the difference vanishes on two equal adjacent columns",
			"«adjacent alternating»(«difference»)",
			Derive(func(d *Argument) {
				X := d.FixAs[Fun2[Nat, Nat, Real]]("X")
				s := d.FixAs[Nat]("s")
				equal := d.Assume()
				belowRows := d.Have(
					"in particular columns s and s + 1 agree on the rows below n",
					"∀r:num. r < n ⇒ X(r, s) = X(r, s + 1)",
					By(equal))
				d.Show(
					"F and its expansion do",
					ByArith(equal, belowRows, alternating.At(X, s), expansion[2].At(X, s, d.TermAs[Nat]("s + 1"))))
			}))
		atIndices := arg.Have(
			"the difference vanishes at every increasing coordinate frame",
			"∀b:(num → num). b ∈ vec_form_indices(n, k) ⇒ «difference»(vec_form_basis⟨n, k⟩(b)) = &0",
			Derive(func(d *Argument) {
				b := d.FixAs[Fun[Nat, Nat]]("b")
				bIn := d.Assume()
				termwise := d.Have(
					"only the term at b survives",
					Statement{
						Binders:    "∀a:(num → num).",
						Hypotheses: []string{"a ∈ vec_form_indices(n, k)"},
						Conclusion: "F(vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, vec_form_basis⟨n, k⟩(b)) = " +
							"COND(a = b, F(vec_form_basis⟨n, k⟩(b)), &0)",
					},
					Derive(func(e *Argument) {
						a := e.FixAs[Fun[Nat, Nat]]("a")
						aIn := e.Assume()
						e.Show(
							"the minor of the frame of b at the rows a has determinant 1 or 0",
							By(aIn, bIn, At(MinorBasisDelta, n, k, a, b), real_ring.MulRightId, real_ring.MulRightZero))
					}))
				d.Show(
					"the sum keeps F at the frame of b",
					ByArith(
						bIn,
						termwise,
						real_sum.Congruence.At(
							indices,
							d.TermAs[Fun[Fun[Nat, Nat], Real]](
								"λa:(num → num). F(vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, vec_form_basis⟨n, k⟩(b))"),
							d.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). COND(a = b, F(vec_form_basis⟨n, k⟩(b)), &0)")),
						real_sum.Delta.At(d.TermAs[Real]("F(vec_form_basis⟨n, k⟩(b))"), indices, b)))
			}))
		arg.Show(
			"so the difference vanishes everywhere",
			By(
				blockDifference,
				linearDifference,
				alternatingDifference,
				atIndices,
				At(AlternatingVanishing, n, k, arg.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("«difference»"), P),
				real_ring.SubEqZero))
	}),
})}
