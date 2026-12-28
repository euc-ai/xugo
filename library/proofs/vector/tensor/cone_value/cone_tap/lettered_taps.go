// lettered_taps.go — where the lettered tensor of a context does not vanish, its choice of labels
// is read off one assignment: the body at that assignment does not vanish at the labels on the
// legs, and the rear indices carry its letters.
//
// The lettered tensor of a context with one more tap: the tap's leg carries the label of the tapped
// value at the one assignment whose body does not vanish at the labels of the legs, and the rest is
// the lettered tensor of the context.
//
// At a rear point of a sector, the letters the lettered tensor of a context places there read a
// value of that sector's type.

package cone_tap

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// LetteredSupport — where the lettered tensor of a context D with L listed pairs does not vanish at a
// choice y of labels, the assignment the reader picks off y's labels on the legs is an assignment
// whose body does not vanish there, and y carries its letters on the rear indices. The lettered
// tensor sums over the assignments the body beside the word of their letters, so some assignment x
// has a term that does not vanish: its body does not vanish at y's labels on the legs and its word is
// spelled on the rear indices. At one choice at most one assignment has a body that does not vanish
// (cone_context.ConeBodiesSeparate), so x is the assignment the reader picks.
var LetteredSupport = letteredSupportThm{family.Add(registry.ProofEntry{
	Name: "LetteredSupport",
	Key:  "prop_e79b072a3860f66f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀D:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀L:num. " +
			"∀y:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, D)",
			"cone_lettered(K, D, δ, L).coeff(y) ≠ K.zero",
		},
		Conclusion: "«reader»(y) ∈ cone_assignments(D) ∧ " +
			"D.body(«reader»(y)).coeff(«cut»(y)) ≠ K.zero ∧ " +
			"(∀l:num. l < L ⇒ y(D.legs + l) = number_label(«reader»(y)(fst(δ(l)))))",
		Abbrev: Abbrev{
			// A choice of labels kept on the legs of D, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < D.legs, y(j), λk:num. 0)"},
			// The assignment whose body does not vanish at a choice's labels on the legs.
			{Name: "reader", Text: "λy:(num → num → num). εx:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ D.body(x).coeff(«cut»(y)) ≠ K.zero"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		D *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		L *Expr[Nat],
		y *Arrow2[Nat, Nat, Nat],
		isField, context, nonzero Fact,
	) {
		sum := a.Simplified(
			nonzero,
			Fwd(cone_value.ConeLetteredDef),
			Fwd(site_tensor.SiteCoeffDef),
			Fwd(tensor_family.SiteFamilySumDef),
			Fwd(tensor_family.SiteJuxtaposeDef),
			Fwd(site_tensor.SiteWordDef))
		finitelyMany := a.Have(
			"there are finitely many assignments",
			"finite(cone_assignments(D))",
			By(context, At(cone_context.ConeAssignmentsFinite, K, ν, D)))
		x, contributes := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment x whose term does not vanish at y, the sum over the assignments not vanishing",
			"∃x:(num → num). "+
				"    x ∈ cone_assignments(D) ∧ "+
				"    D.body(x).coeff(«cut»(y)) * "+
				"    COND( "+
				"        (λj:num. y(D.legs + j)) = (λl:num. COND(l < L, number_label(x(fst(δ(l)))), λk:num. 0)), "+
				"        K.one, "+
				"        K.zero) ≠ "+
				"    K.zero",
			By(
				sum,
				finitelyMany,
				At(finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(isField))),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)"),
					a.TermAs[Fun[Fun[Nat, Nat], A]]("λx:(num → num). "+
						"    D.body(x).coeff(«cut»(y)) * "+
						"    COND( "+
						"        (λj:num. y(D.legs + j)) = (λl:num. COND(l < L, number_label(x(fst(δ(l)))), λk:num. 0)), "+
						"        K.one, "+
						"        K.zero)"))),
			Named("x"))
		term := a.Conjuncts(
			contributes,
			"x is an assignment",
			"its term does not vanish at y")
		assignment, termNonzero := term[0], term[1]
		inField := a.Have(
			"the body's coefficient lies in K",
			"D.body(x).coeff(«cut»(y)) ∈ K.carrier",
			By(
				isField,
				context,
				assignment,
				At(
					cone_context.ConeCoeffInField,
					K,
					ν,
					D,
					x,
					a.TermAs[Fun2[Nat, Nat, Nat]]("«cut»(y)"))))
		spelled := a.Conjuncts(
			a.Have(
				"so x's body does not vanish at y's labels on the legs, and y spells x's word on the rear indices",
				"D.body(x).coeff(«cut»(y)) ≠ K.zero ∧ "+
					"(λj:num. y(D.legs + j)) = (λl:num. COND(l < L, number_label(x(fst(δ(l)))), λk:num. 0))",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool](
						"(λj:num. y(D.legs + j)) = (λl:num. COND(l < L, number_label(x(fst(δ(l)))), λk:num. 0))"))
					b.When(
						"the word is spelled: the term is the body's coefficient",
						func(c *Argument, word Fact) {
							c.Show(
								"which does not vanish",
								ByArith(isField, termNonzero, word, inField))
						})
					b.Otherwise(
						"the word is not spelled: the term is zero",
						func(c *Argument, other Fact) {
							c.Show(
								"which it is not",
								ByArith(isField, termNonzero, other, inField))
						})
				})),
			"x's body does not vanish at y's labels on the legs",
			"y spells x's word on the rear indices")
		bodyNonzero, wordSpelled := spelled[0], spelled[1]
		chosen := a.Have(
			"the reader picks an assignment whose body does not vanish there, x being one",
			"«reader»(y) ∈ cone_assignments(D) ∧ D.body(«reader»(y)).coeff(«cut»(y)) ≠ K.zero",
			By(assignment, bodyNonzero))
		isReader := a.Have(
			"two assignments whose bodies do not vanish at one choice are one, so the reader picks x",
			"«reader»(y) = x",
			By(
				context,
				assignment,
				bodyNonzero,
				chosen,
				At(cone_context.ConeBodiesSeparate,
					K,
					ν,
					D,
					a.TermAs[Fun[Nat, Nat]]("«reader»(y)"),
					x,
					a.TermAs[Fun2[Nat, Nat, Nat]]("«cut»(y)"))))
		letters := a.Have(
			"y carries x's letters on the rear indices",
			"∀l:num. l < L ⇒ y(D.legs + l) = number_label(x(fst(δ(l))))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				listed := b.Assume()
				atL := b.Have(
					"the word read at l",
					"(λj:num. y(D.legs + j))(l) = (λi:num. COND(i < L, number_label(x(fst(δ(i)))), λk:num. 0))(l)",
					By(Normalized, wordSpelled))
				b.Show(
					"l is listed",
					By(Normalized, listed, atL))
			}))
		a.Show(
			"so the reader's assignment is x",
			isReader.Rw(),
			By(letters, assignment, bodyNonzero))
	}),
})}

// LetteredTapCoefficient — the lettered tensor of C with one more tap of f reads, at a choice w of
// labels, the lettered tensor of C at w with the tap's leg C.legs taken out, where that leg carries the
// label of f at the assignment whose body does not vanish at w's labels on the legs, and zero where it
// carries another. Assignment by assignment the tapped body is the body beside the word of f, so the
// term of e reads the body at w's labels on the legs, the word of f(e) at the tap's label and the rear
// word at the labels after it. Where the body of e does not vanish, e is the assignment the reader
// picks (cone_context.ConeBodiesSeparate), so the word of f(e) is spelled exactly when the tap carries the label of
// f at the reader; where it vanishes, both terms are zero.
var LetteredTapCoefficient = letteredTapCoefficientThm{family.Add(registry.ProofEntry{
	Name: "LetteredTapCoefficient",
	Key:  "prop_35d8cfdfd3bc24d2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀L:num. " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀w:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "cone_lettered(K, cone_tap(K, C, f, b), δ, L).coeff(w) = " +
			"COND(w(C.legs) = number_label(f(«reader»(w))), " +
			"    cone_lettered(K, C, δ, L).coeff(λj:num. COND(j < C.legs, w(j), w(j + 1))), " +
			"    K.zero)",
		Abbrev: Abbrev{
			// The assignment whose body does not vanish at a choice's labels on the legs.
			{Name: "reader", Text: "λy:(num → num → num). εx:(num → num). " +
				"    x ∈ cone_assignments(C) ∧ " +
				"    C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ≠ K.zero"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		L *Expr[Nat],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		w *Arrow2[Nat, Nat, Nat],
		isField, context Fact,
	) {
		sameAssignments := a.Have(
			"the tap keeps the assignments of C",
			"cone_assignments(cone_tap(K, C, f, b)) = cone_assignments(C)",
			By(At(ConeTapFields, K, C, f, b)))
		a.Do(Simp(
			Fwd(cone_value.ConeLetteredDef),
			Fwd(site_tensor.SiteCoeffDef),
			Fwd(tensor_family.SiteFamilySumDef)))
		a.Do(sameAssignments.Rw())
		cut := a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, w(j), λk:num. 0)")
		readerIs := a.Have(
			"an assignment whose body does not vanish at w's labels on the legs is the one the reader picks",
			Statement{
				Binders: "∀e:(num → num).",
				Hypotheses: []string{
					"e ∈ cone_assignments(C)",
					"C.body(e).coeff(λj:num. COND(j < C.legs, w(j), λk:num. 0)) ≠ K.zero",
				},
				Conclusion: "«reader»(w) = e",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				given := c.Assume()
				chosen := c.Have(
					"the reader picks an assignment whose body does not vanish there, e being one",
					"«reader»(w) ∈ cone_assignments(C) ∧ "+
						"C.body(«reader»(w)).coeff(λj:num. COND(j < C.legs, w(j), λk:num. 0)) ≠ K.zero",
					By(given))
				c.Show(
					"two assignments whose bodies do not vanish at one choice are one",
					By(
						context,
						given,
						chosen,
						At(cone_context.ConeBodiesSeparate, K, ν, C, c.TermAs[Fun[Nat, Nat]]("«reader»(w)"), e, cut)))
			}))
		legsTapped := a.Have(
			"the tapped sum reads w on the legs of C alone",
			"(λj:num. COND(j < C.legs, COND(j < C.legs + 1, w(j), λk:num. 0), λk:num. 0)) = "+
				"(λj:num. COND(j < C.legs, w(j), λk:num. 0))",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.FixAs[Nat]("k")
				c.Cases(c.TermAs[Bool]("j < C.legs"))
				c.When(
					"a leg of C lies below C.legs + 1",
					func(d *Argument, below Fact) {
						d.Show(
							"both read w there",
							ByArith(below))
					})
				c.Otherwise(
					"past the legs both read λk. 0",
					func(d *Argument, past Fact) {
						d.Show(
							"λk. 0",
							By(past))
					})
			}))
		legsUntapped := a.Have(
			"and so does the untapped one",
			"(λj:num. COND(j < C.legs, COND(j < C.legs, w(j), w(j + 1)), λk:num. 0)) = "+
				"(λj:num. COND(j < C.legs, w(j), λk:num. 0))",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.FixAs[Nat]("k")
				c.Cases(c.TermAs[Bool]("j < C.legs"))
				c.When(
					"on a leg of C",
					func(d *Argument, below Fact) {
						d.Show(
							"both read w",
							By(below))
					})
				c.Otherwise(
					"past the legs",
					func(d *Argument, past Fact) {
						d.Show(
							"both read λk. 0",
							By(past))
					})
			}))
		rearShift := a.Have(
			"the rear labels of the untapped choice are those after the tap",
			"(λj:num. COND(C.legs + j < C.legs, w(C.legs + j), w(C.legs + j + 1))) = "+
				"(λj:num. w(C.legs + 1 + j))",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.FixAs[Nat]("k")
				c.Show(
					"C.legs + j is no leg of C, and C.legs + j + 1 is C.legs + 1 + j",
					ByArith())
			}))
		ring := field.RingOn.Read(isField)
		indicator := a.Have(
			"an indicator is one or zero, both in K",
			"∀P:bool. COND(P, K.one, K.zero) ∈ K.carrier",
			Derive(func(c *Argument) {
				c.FixAs[Bool]("P")
				c.Show(
					"one and zero lie in K",
					By(comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring), field.FieldRingDef))
			}))
		termwise := a.Have(
			"term by term, the tapped sum reads the untapped one where the "+
				"tap's leg carries the label of f at the reader, and zero elsewhere",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(C)"},
				Conclusion: "C.body(e).coeff( " +
					"    λj:num. COND(j < C.legs, COND(j < C.legs + 1, w(j), λk:num. 0), λk:num. 0)) * " +
					"COND((λj:num. COND(C.legs + j < C.legs + 1, w(C.legs + j), λk:num. 0)) = " +
					"    (λj:num. COND(j = 0, number_label(f(e)), λk:num. 0)), " +
					"    K.one, " +
					"    K.zero) * " +
					"COND( " +
					"    (λj:num. w(C.legs + 1 + j)) = (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), " +
					"    K.one, " +
					"    K.zero) = " +
					"COND(w(C.legs) = number_label(f(«reader»(w))), " +
					"    C.body(e).coeff(λj:num. COND(j < C.legs, COND(j < C.legs, w(j), w(j + 1)), λk:num. 0)) * " +
					"    COND((λj:num. COND(C.legs + j < C.legs, w(C.legs + j), w(C.legs + j + 1))) = " +
					"        (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), " +
					"        K.one, " +
					"        K.zero), " +
					"    K.zero)",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				member := c.Assume()
				tapWord := c.Have(
					"the word of f(e) is spelled on the tap's leg exactly when that leg carries the label of f(e)",
					"(λj:num. COND(C.legs + j < C.legs + 1, w(C.legs + j), λk:num. 0)) = "+
						"(λj:num. COND(j = 0, number_label(f(e)), λk:num. 0)) ⇔ "+
						"w(C.legs) = number_label(f(e))",
					Derive(func(d *Argument) {
						d.Iff()
						d.Forward(
							"read at the index 0, the word gives the tap's label",
							func(g *Argument, spelled Fact) {
								atZero := g.Have(
									"the word read at the index 0",
									"COND(C.legs + 0 < C.legs + 1, w(C.legs + 0), λk:num. 0) = "+
										"COND(0 = 0, number_label(f(e)), λk:num. 0)",
									spelled.CongrArg(g.TermAs[Fun[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]]]("λF:(num → num → num). F(0)")),
									Basic())
								g.Show(
									"the label of f(e)",
									ByArith(atZero))
							})
						d.Backward(
							"the tap's leg carries the label of f(e), and the word nothing past it",
							func(g *Argument, label Fact) {
								g.Show(
									"index by index",
									Funext(),
									Derive(func(h *Argument) {
										h.FixAs[Nat]("j")
										h.FixAs[Nat]("k")
										h.Cases(h.TermAs[Bool]("j = 0"))
										h.When(
											"at the tap's own index",
											func(i *Argument, atZero Fact) {
												i.Show(
													"the label of f(e)",
													ByArith(atZero, label))
											})
										h.Otherwise(
											"past it",
											func(i *Argument, past Fact) {
												i.Show(
													"λk. 0",
													ByArith(past))
											})
									}))
							})
					}))
				inK := c.Have(
					"the body's coefficient lies in K",
					"C.body(e).coeff(λj:num. COND(j < C.legs, w(j), λk:num. 0)) ∈ K.carrier",
					By(isField, context, member, cone_context.ConeCoeffInField.At(K, ν, C, e, cut)))
				sameRear := c.Have(
					"the untapped rear word is spelled exactly when the tapped one is",
					"COND((λj:num. COND(C.legs + j < C.legs, w(C.legs + j), w(C.legs + j + 1))) = "+
						"    (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"    K.one, "+
						"    K.zero) = "+
						"COND( "+
						"    (λj:num. w(C.legs + 1 + j)) = (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"    K.one, "+
						"    K.zero)",
					By(rearShift))
				untapped := c.Have(
					"the untapped term is the body times the rear word",
					"C.body(e).coeff(λj:num. COND(j < C.legs, COND(j < C.legs, w(j), w(j + 1)), λk:num. 0)) * "+
						"COND((λj:num. COND(C.legs + j < C.legs, w(C.legs + j), w(C.legs + j + 1))) = "+
						"    (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"    K.one, "+
						"    K.zero) = "+
						"C.body(e).coeff(λj:num. COND(j < C.legs, w(j), λk:num. 0)) * "+
						"COND( "+
						"    (λj:num. w(C.legs + 1 + j)) = (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"    K.one, "+
						"    K.zero)",
					By(legsUntapped, sameRear))
				tapped := c.Have(
					"the tapped term is the body times the word of f(e) times the rear word",
					"C.body(e).coeff(λj:num. COND(j < C.legs, COND(j < C.legs + 1, w(j), λk:num. 0), λk:num. 0)) * "+
						"COND((λj:num. COND(C.legs + j < C.legs + 1, w(C.legs + j), λk:num. 0)) = "+
						"    (λj:num. COND(j = 0, number_label(f(e)), λk:num. 0)), "+
						"    K.one, "+
						"    K.zero) * "+
						"COND( "+
						"    (λj:num. w(C.legs + 1 + j)) = (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"    K.one, "+
						"    K.zero) = "+
						"C.body(e).coeff(λj:num. COND(j < C.legs, w(j), λk:num. 0)) * "+
						"COND(w(C.legs) = number_label(f(e)), K.one, K.zero) * "+
						"COND( "+
						"    (λj:num. w(C.legs + 1 + j)) = (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"    K.one, "+
						"    K.zero)",
					By(legsTapped, tapWord))
				rearIn := c.Have(
					"the rear word's indicator lies in K",
					"COND( "+
						"    (λj:num. w(C.legs + 1 + j)) = (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"    K.one, "+
						"    K.zero) ∈ "+
						"K.carrier",
					By(indicator))
				c.Cases(c.TermAs[Bool]("C.body(e).coeff(λj:num. COND(j < C.legs, w(j), λk:num. 0)) = K.zero"))
				c.When(
					"the body of e vanishes at w's labels on the legs: both terms are zero",
					func(d *Argument, vanishes Fact) {
						tapIn := d.Have(
							"the word's indicator lies in K",
							"COND(w(C.legs) = number_label(f(e)), K.one, K.zero) ∈ K.carrier",
							By(indicator))
						tappedZero := d.Have(
							"the tapped term is zero",
							"C.body(e).coeff(λj:num. COND(j < C.legs, COND(j < C.legs + 1, w(j), λk:num. 0), λk:num. 0)) * "+
								"COND((λj:num. COND(C.legs + j < C.legs + 1, w(C.legs + j), λk:num. 0)) = "+
								"    (λj:num. COND(j = 0, number_label(f(e)), λk:num. 0)), "+
								"    K.one, "+
								"    K.zero) * "+
								"COND( "+
								"    (λj:num. w(C.legs + 1 + j)) = (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
								"    K.one, "+
								"    K.zero) = "+
								"K.zero",
							ByArith(isField, tapped, vanishes, tapIn, rearIn))
						untappedZero := d.Have(
							"and so is the untapped one",
							"C.body(e).coeff(λj:num. COND(j < C.legs, COND(j < C.legs, w(j), w(j + 1)), λk:num. 0)) * "+
								"COND((λj:num. COND(C.legs + j < C.legs, w(C.legs + j), w(C.legs + j + 1))) = "+
								"    (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
								"    K.one, "+
								"    K.zero) = "+
								"K.zero",
							ByArith(isField, untapped, vanishes, rearIn))
						d.Show(
							"zero either way",
							By(tappedZero, untappedZero))
					})
				c.Otherwise(
					"the body of e does not vanish there: e is the reader's assignment",
					func(d *Argument, nonzero Fact) {
						isReader := d.Have(
							"e is the assignment the reader picks",
							"«reader»(w) = e",
							By(member, nonzero, readerIs.At(e)))
						d.Cases(d.TermAs[Bool]("w(C.legs) = number_label(f(e))"))
						d.When(
							"the tap carries the label of f(e), that of f at the reader",
							func(g *Argument, carries Fact) {
								atReader := g.Have(
									"the tap carries the label of f at the reader",
									"w(C.legs) = number_label(f(«reader»(w)))",
									isReader.Rw(),
									By(carries))
								g.Show(
									"the word of f(e) is spelled, and both terms are the body times the rear word",
									ByArith(isField, tapped, untapped, atReader, carries, inK, rearIn))
							})
						d.Otherwise(
							"the tap carries another label",
							func(g *Argument, other Fact) {
								notReader := g.Have(
									"which is not the label of f at the reader",
									"¬(w(C.legs) = number_label(f(«reader»(w))))",
									isReader.Rw(),
									By(other))
								g.Show(
									"the word of f(e) is not spelled, and the tapped term is zero",
									ByArith(isField, tapped, notReader, other, inK, rearIn))
							})
					})
			}))
		finite := a.Have(
			"there are finitely many assignments",
			"finite(cone_assignments(C))",
			By(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)))
		a.Cases(a.TermAs[Bool]("w(C.legs) = number_label(f(«reader»(w)))"))
		a.When(
			"the tap carries the label of f at the reader: the two sums agree term by term",
			func(c *Argument, carries Fact) {
				sums := c.Have(
					"term by term the two sums agree",
					"module_sum(K.add, "+
						"    K.zero, "+
						"    cone_assignments(C), "+
						"    λe:(num → num). "+
						"        C.body(e).coeff( "+
						"            λj:num. COND(j < C.legs, COND(j < C.legs + 1, w(j), λk:num. 0), λk:num. 0)) * "+
						"        COND((λj:num. COND(C.legs + j < C.legs + 1, w(C.legs + j), λk:num. 0)) = "+
						"            (λj:num. COND(j = 0, number_label(f(e)), λk:num. 0)), "+
						"            K.one, "+
						"            K.zero) * "+
						"        COND((λj:num. w(C.legs + 1 + j)) = "+
						"            (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"            K.one, "+
						"            K.zero)) = "+
						"module_sum(K.add, "+
						"    K.zero, "+
						"    cone_assignments(C), "+
						"    λe:(num → num). "+
						"        C.body(e).coeff( "+
						"            λj:num. COND(j < C.legs, COND(j < C.legs, w(j), w(j + 1)), λk:num. 0)) * "+
						"        COND((λj:num. COND(C.legs + j < C.legs, w(C.legs + j), w(C.legs + j + 1))) = "+
						"            (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"            K.one, "+
						"            K.zero))",
					ByModuleSum(ring, termwise, carries))
				c.Show(
					"so the tapped sum is the untapped one",
					By(sums, carries))
			})
		a.Otherwise(
			"the tap carries another label: every term of the tapped sum is zero",
			func(c *Argument, other Fact) {
				zero := c.Have(
					"a sum of zeros",
					"module_sum(K.add, "+
						"    K.zero, "+
						"    cone_assignments(C), "+
						"    λe:(num → num). "+
						"        C.body(e).coeff( "+
						"            λj:num. COND(j < C.legs, COND(j < C.legs + 1, w(j), λk:num. 0), λk:num. 0)) * "+
						"        COND((λj:num. COND(C.legs + j < C.legs + 1, w(C.legs + j), λk:num. 0)) = "+
						"            (λj:num. COND(j = 0, number_label(f(e)), λk:num. 0)), "+
						"            K.one, "+
						"            K.zero) * "+
						"        COND((λj:num. w(C.legs + 1 + j)) = "+
						"            (λl:num. COND(l < L, number_label(e(fst(δ(l)))), λk:num. 0)), "+
						"            K.one, "+
						"            K.zero)) = "+
						"K.zero",
					ByModuleSum(ring, finite, termwise, other))
				c.Show(
					"so the tapped sum is zero",
					By(zero, other))
			})
	}),
})}

// RearLettersRead — let δ list below L the extended pairs of a context D for a set S of
// sectors holding I, f a value of type I, and c a rear point of I at a radius r > 0. Where the lettered
// tensor of D does not vanish at a choice w cut to its indices, an assignment spelled by w on the rear
// indices standing at c has the value of f the reader's assignment has. The reader's assignment
// does not vanish there (LetteredSupport), so it is one such assignment, and the chosen one carries
// its letters on every listed pair at the point c/r; two maps agreeing there agree on every variable
// whose sector lies within I (cone_reindex.ExtendedListingLetters), and f, of type I, reads those alone.
var RearLettersRead = rearLettersReadThm{family.Add(registry.ProofEntry{
	Name: "RearLettersRead",
	Key:  "prop_c2ea9d49fc0e0de8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀D:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀S:set(prod(real, real)). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀L:num. " +
			"∀r:real. " +
			"∀c:(num → real). " +
			"∀w:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, D)",
			"cone_type(D, I, f)",
			"I ∈ S",
			"image(δ, {l:num | l < L}) = «extended»",
			"&0 < r",
			"c ∈ sector_rear_points(I, r)",
			"cone_lettered(K, D, δ, L).coeff(«cutIndices»(w)) ≠ K.zero",
		},
		Conclusion: "f(«rearReader»(c, w)) = f(«reader»(«cutIndices»(w)))",
		Abbrev: Abbrev{
			// A choice of labels kept on the legs of D, the empty label past them.
			{Name: "cutLegs", Text: "λy:(num → num → num). λj:num. COND(j < D.legs, y(j), λk:num. 0)"},
			// The assignment whose body does not vanish at a choice's labels on the legs.
			{Name: "reader", Text: "λy:(num → num → num). εx:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ D.body(x).coeff(«cutLegs»(y)) ≠ K.zero"},
			// A choice of labels kept on the D.legs + L indices of the lettered tensor.
			{Name: "cutIndices", Text: "λy:(num → num → num). λj:num. COND(j < D.legs + L, y(j), λk:num. 0)"},
			// The pairs of a variable with a rear point at the radius one of a sector of S its own lies within.
			{Name: "extended", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < D.arity ∧ " +
				"    (∃J:prod(real, real). " +
				"        J ∈ S ∧ sector_within(D.sector(fst(w)), J) ∧ snd(w) ∈ sector_rear_points(J, &1))}"},
			// An assignment spelled by w on the rear indices standing at c.
			{Name: "rearReader", Text: "λc:(num → real). λw:(num → num → num). εx:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ " +
				"    (∀l:num. " +
				"        l < L ∧ cone_rear_placement(D, δ, L, D.site, r, D.legs + l) = c ⇒ " +
				"        w(D.legs + l) = number_label(x(fst(δ(l)))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		D *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		S *Expr[Set[Prod[Real, Real]]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		L *Expr[Nat],
		r *Expr[Real],
		c *Arrow[Nat, Real],
		w *Arrow2[Nat, Nat, Nat],
		isField, context, typed, inS, listing, positive, rearPoint, nonzero Fact,
	) {
		support := a.Have(
			"the reader's assignment does not vanish at the cut, which carries its letters on the rear indices",
			"«reader»(«cutIndices»(w)) ∈ cone_assignments(D) ∧ "+
				"D.body(«reader»(«cutIndices»(w))).coeff(«cutLegs»(«cutIndices»(w))) ≠ K.zero ∧ "+
				"(∀l:num. "+
				"    l < L ⇒ «cutIndices»(w)(D.legs + l) = number_label(«reader»(«cutIndices»(w))(fst(δ(l)))))",
			By(
				isField,
				context,
				nonzero,
				At(LetteredSupport, K, ν, D, δ, L, a.TermAs[Fun2[Nat, Nat, Nat]]("«cutIndices»(w)"))))
		letters := a.Have(
			"so w carries the reader's letters on the rear indices",
			"∀l:num. l < L ⇒ w(D.legs + l) = number_label(«reader»(«cutIndices»(w))(fst(δ(l))))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				listedIndex := b.Assume()
				b.Show(
					"the cut keeps the rear indices",
					By(
						listedIndex,
						support,
						b.Have(
							"D.legs + l is an index",
							"D.legs + l < D.legs + L",
							ByArith(listedIndex))))
			}))
		chosen := a.Have(
			"so an assignment spelled by w at c is chosen",
			"«rearReader»(c, w) ∈ cone_assignments(D) ∧ "+
				"(∀l:num. "+
				"    l < L ∧ cone_rear_placement(D, δ, L, D.site, r, D.legs + l) = c ⇒ "+
				"    w(D.legs + l) = number_label(«rearReader»(c, w)(fst(δ(l)))))",
			By(support, letters))
		u, scaled := a.ObtainAs[Fun[Nat, Real]](
			"c is r times a rear point u of I at the radius one",
			"∃u:(num → real). u ∈ sector_rear_points(I, &1) ∧ c = (λk:num. r * u(k))",
			BySets(rearPoint, positive, At(plane_sector.SectorRearPointsScale, I, r)),
			Named("u"))
		unit := a.Conjuncts(
			scaled,
			"u is a rear point of I at the radius one",
			"c is r times u")
		uRear, cScaled := unit[0], unit[1]
		agree := a.Have(
			"the chosen assignment and the reader's agree on the variables of the pairs listed at u",
			Statement{
				Binders:    "∀l:num.",
				Hypotheses: []string{"l < L", "snd(δ(l)) = u"},
				Conclusion: "«rearReader»(c, w)(fst(δ(l))) = «reader»(«cutIndices»(w))(fst(δ(l)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				given := b.Conjuncts(
					b.Assume(),
					"l is listed",
					"at the point u")
				lListed, atU := given[0], given[1]
				atC := b.Have(
					"the rear index D.legs + l of l stands at c",
					"cone_rear_placement(D, δ, L, D.site, r, D.legs + l) = c",
					By(
						lListed,
						atU,
						cScaled,
						At(
							cone_value.ConeRearPlacementEval,
							D,
							δ,
							L,
							b.TermAs[Fun2[Nat, Nat, Real]]("D.site"),
							r,
							b.TermAs[Nat]("l"))))
				b.Show(
					"w carries both letters there, and a label names its number",
					By(lListed, atC, chosen, letters, site_tensor.NumberLabelInjective))
			}))
		listingAgree := a.Have(
			"so they agree on every variable whose sector lies within a sector of S with the rear point u",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < D.arity",
					"∃J:prod(real, real). J ∈ S ∧ sector_within(D.sector(i), J) ∧ u ∈ sector_rear_points(J, &1)",
				},
				Conclusion: "«rearReader»(c, w)(i) = «reader»(«cutIndices»(w))(i)",
			},
			By(
				agree,
				listing,
				At(cone_reindex.ExtendedListingLetters,
					D,
					S,
					δ,
					L,
					u,
					a.TermAs[Fun[Nat, Nat]]("«rearReader»(c, w)"),
					a.TermAs[Fun[Nat, Nat]]("«reader»(«cutIndices»(w))"))))
		withinI := a.Have(
			"in particular on every variable whose sector lies within I",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < D.arity",
					"sector_within(D.sector(i), I)",
				},
				Conclusion: "«rearReader»(c, w)(i) = «reader»(«cutIndices»(w))(i)",
			},
			By(listingAgree, inS, uRear))
		a.Show(
			"f, of type I, reads those variables alone",
			By(typed, withinI, chosen, support, cone_context.ConeTypeDef))
	}),
})}
