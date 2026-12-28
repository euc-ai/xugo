package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// referenceWithoutVariables shows, in an argument whose member names the taps «taps» of m
// variables and the words «tapped» of an assignment on them, that the reference context with no
// variable is the context with no variable, no leg and the unit tensor for body: there is no tap,
// and every assignment shows the empty label everywhere.
func referenceWithoutVariables(b *Argument) Fact {
	noTaps := b.Have(
		"with no variable there is no tap",
		"«taps»(0) = λj:num. {λk:num. 0}",
		Funext(),
		ByArith())
	emptyWord := b.Have(
		"and every assignment shows the empty label everywhere",
		"∀x:(num → num). «tapped»(0, x) = λj:num. λk:num. 0",
		Derive(func(c *Argument) {
			c.FixAs[Fun[Nat, Nat]]("x")
			c.Show(
				"no leg is below zero",
				Funext(),
				ByArith())
		}))
	return b.Have(
		"so the reference with no variable is the unit tensor on no leg",
		"cone_reference(K, X, I, 0, u) = "+
			"cone_context_of(0, X, I, 0, λj:num. u, λx:(num → num). site_unit(field_ring(K)))",
		By(noTaps, emptyWord, ConeReferenceDef, site_tensor.SiteWordDef, site_tensor.SiteUnitDef))
}

// ConeReferenceSuccessor — the reference context of n + 1 variables is the product of the
// reference of n variables with the single tap of the last variable at u, read along the identity:
// the identity is a triangular change of variables between the two, which have the same
// assignments and, variable by variable, the same sectors; and the reference reads the product
// along it, with as many legs, all at u, and one body at every assignment, the word of the first
// n taps beside the word of the last tap being the word of all the taps (SiteJuxtaposeWords).
var ConeReferenceSuccessor = coneReferenceSuccessorThm{family.Add(registry.ProofEntry{
	Name: "ConeReferenceSuccessor",
	Key:  "prop_df2f6df8e1ccbcae",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀X:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀u:(num → real). " +
			"∀n:num.",
		Hypotheses: []string{"field_on(K)"},
		Conclusion: "cone_triangular(«joined», cone_reference(K, X, I, suc(n), u), λx:(num → num). x) ∧ " +
			"cone_reads_along(«joined», cone_reference(K, X, I, suc(n), u), λx:(num → num). x)",
		Abbrev: Abbrev{
			// The labels of the taps of m variables: the letters of the variable j on the leg j.
			{Name: "taps", Text: "λm:num. λj:num. COND(j < m, {number_label(c) | c | c ∈ X(j)}, {λk:num. 0})"},
			// The word of an assignment x on those taps.
			{Name: "tapped", Text: "λm:num. λx:(num → num). λj:num. " +
				"    COND(j < m, number_label(x(j)), λk:num. 0)"},
			// The variable n alone, tapped once at u, and the product of the reference of n
			// variables with it.
			{Name: "tap", Text: "cone_label(K, X(n), I(n), 1, λj:num. u)"},
			{Name: "joined", Text: "cone_product(K, cone_reference(K, X, I, n, u), «tap»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		X *Arrow2[Nat, Nat, Bool],
		I *Arrow[Nat, Prod[Real, Real]],
		u *Arrow[Nat, Real],
		n *Expr[Nat],
		isField field.FieldFact[on.K],
	) {
		ring := field.RingOn.Read(isField)
		// Below n + 1 the product's sector at the variable i is I's: the product's last variable is
		// the tap's one variable, whose sector is I(n).
		lastSector := func(d *Argument, within Fact) Fact {
			return d.Have(
				"below n + 1 the product's sector is I's",
				"COND(i < n, I(i), I(n)) = I(i)",
				Derive(func(e *Argument) {
					e.Cases(e.TermAs[Bool]("i < n"))
					e.When(
						"an early variable keeps its sector",
						func(f *Argument, early Fact) {
							f.Show(
								"by the early branch",
								ByArith(early))
						})
					e.Otherwise(
						"the last variable has the sector I(n)",
						func(f *Argument, late Fact) {
							f.Show(
								"i is n",
								ByArith(within, late))
						})
				}))
		}
		bodyForm := a.Have(
			"the body of the product at x is the n taps of x beside the tap of its last letter",
			"∀x:(num → num). "+
				"    «joined».body(x) = "+
				"    site_juxtapose(field_ring(K), "+
				"        n, "+
				"        site_word(field_ring(K), «taps»(n), «tapped»(n, x)), "+
				"        site_word(field_ring(K), "+
				"            λj:num. COND(j < 1, {number_label(c) | c | c ∈ X(n)}, {λk:num. 0}), "+
				"            λj:num. COND(j < 1, number_label(x(n)), λk:num. 0)))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				c.Show(
					"the product's body read at the two parts of x",
					Simp(
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef),
						Fwd(cone_context.ConeSectorDef),
						Fwd(cone_context.ConeLegsDef),
						Fwd(cone_context.ConeSiteDef),
						Fwd(cone_context.ConeBodyDef),
						Fwd(cone_product.ConeProductDef),
						Fwd(ConeReferenceDef),
						Fwd(ConeLabelDef)),
					ByArith())
			}))
		allTaps := a.Have(
			"the taps of n variables and then the tap of the last are the taps of n + 1 variables",
			"(λj:num. "+
				"    COND(j < n, "+
				"        «taps»(n, j), "+
				"        COND(j - n < 1, {number_label(c) | c | c ∈ X(n)}, {λk:num. 0}))) = "+
				"«taps»(suc(n))",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Fix()
				c.Cases(c.TermAs[Bool]("j < n"))
				c.When(
					"an early leg is a tap of one of the first n variables",
					func(d *Argument, early Fact) {
						d.Show(
							"on both sides the letters of that variable",
							ByArith(early))
					})
				c.Otherwise(
					"a later leg is the tap of the last variable or no tap",
					func(d *Argument, late Fact) {
						d.Cases(d.TermAs[Bool]("j = n"))
						d.When(
							"the leg n carries the letters of the last variable",
							func(e *Argument, at Fact) {
								e.Show(
									"on both sides",
									ByArith(late, at))
							})
						d.Otherwise(
							"past the leg n there is no tap",
							func(e *Argument, past Fact) {
								e.Show(
									"on both sides the empty label",
									ByArith(late, past))
							})
					})
			}))
		allTapped := a.Have(
			"and so are the words of an assignment on them",
			"∀x:(num → num). "+
				"    (λj:num. COND(j < n, «tapped»(n, x, j), COND(j - n < 1, number_label(x(n)), λk:num. 0))) = "+
				"    «tapped»(suc(n), x)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				c.Show(
					"leg by leg",
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						d.Fix()
						d.Cases(d.TermAs[Bool]("j < n"))
						d.When(
							"an early leg shows the letter of its variable",
							func(e *Argument, early Fact) {
								e.Show(
									"on both sides",
									ByArith(early))
							})
						d.Otherwise(
							"a later leg shows the last letter or nothing",
							func(e *Argument, late Fact) {
								e.Cases(e.TermAs[Bool]("j = n"))
								e.When(
									"the leg n shows the last letter",
									func(f *Argument, at Fact) {
										f.Show(
											"on both sides",
											ByArith(late, at))
									})
								e.Otherwise(
									"past the leg n the empty label",
									func(f *Argument, past Fact) {
										f.Show(
											"on both sides",
											ByArith(late, past))
									})
							})
					}))
			}))
		bodies := a.Have(
			"so the product and the reference with n + 1 variables have one body at every assignment",
			"∀x:(num → num). «joined».body(x) = cone_reference(K, X, I, suc(n), u).body(x)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				beyond := c.Have(
					"the word of the first n taps shows the empty label from the leg n on",
					"∀j:num. n ≤ j ⇒ «tapped»(n, x, j) = λk:num. 0",
					ByArith())
				c.Show(
					"two words side by side are one word",
					By(
						allTapped,
						bodyForm,
						beyond,
						allTaps,
						At(
							tensor_family.SiteJuxtaposeWords,
							c.TermAs[RingOps[A]]("field_ring(K)"),
							n,
							c.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«taps»(n)"),
							c.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]](
								"λj:num. COND(j < 1, {number_label(c) | c | c ∈ X(n)}, {λk:num. 0})"),
							c.TermAs[Fun2[Nat, Nat, Nat]]("«tapped»(n, x)"),
							c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < 1, number_label(x(n)), λk:num. 0)")),
						ConeReferenceDef,
						cone_context.ConeBodyDef,
						ring))
			}))
		agree := a.Have(
			"below n + 1 the alphabets of the product are X's",
			"∀i:num. i < suc(n) ⇒ X(i) = COND(i < n, X(i), X(n))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				below := c.Assume()
				c.Cases(c.TermAs[Bool]("i < n"))
				c.When(
					"an early variable keeps its alphabet",
					func(d *Argument, early Fact) {
						d.Show(
							"by the early branch",
							ByArith(early))
					})
				c.Otherwise(
					"the last variable has the alphabet X(n)",
					func(d *Argument, late Fact) {
						d.Show(
							"i is n",
							ByArith(below, late))
					})
			}))
		indices := a.Have(
			"the variables below n + 1 are those below suc(n)",
			"{i:num | i < n + 1} = {i:num | i < suc(n)}",
			Simp(Fwd(set_basic.Extension)),
			ByArith())
		assignments := a.Have(
			"the product and the reference with n + 1 variables have one set of assignments",
			"cone_assignments(«joined») = cone_assignments(cone_reference(K, X, I, suc(n), u))",
			Simp(
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(cone_product.ConeProductDef),
				Fwd(ConeReferenceDef),
				Fwd(ConeLabelDef)),
			By(
				agree,
				indices,
				indexed_functions.IndexedFunctionsCongruence.At(
					a.TermAs[Set[Nat]]("{i:num | i < suc(n)}"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
					X,
					a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. COND(i < n, X(i), X(n))"))))
		triangular := a.Have(
			"so the identity is a triangular change of variables from the reference to the product",
			"cone_triangular(«joined», cone_reference(K, X, I, suc(n), u), λx:(num → num). x)",
			Unfold(cone_reindex.ConeTriangularDef),
			Simp(Fwd(ConeReferenceDef)),
			SplitConj(
				Case(
					"the identity maps the assignments of the one onto those of the other",
					By(assignments, ConeReferenceDef)),
				Case(
					"and the variables of a sector within J agree on both sides",
					Derive(func(c *Argument) {
						c.FixAs[Prod[Real, Real]]("J")
						c.FixAs[Fun[Nat, Nat]]("x")
						c.FixAs[Fun[Nat, Nat]]("y")
						c.Assume()
						c.Iff()
						c.Forward(
							"agreement on the reference's variables gives agreement on the product's",
							func(d *Argument, onReference Fact) {
								d.FixAs[Nat]("i")
								within := d.Assume()
								sector := lastSector(d, within)
								d.Show(
									"the variable i has the same sector on both sides",
									ByArith(onReference, within, sector))
							})
						c.Backward(
							"agreement on the product's variables gives agreement on the reference's",
							func(d *Argument, onProduct Fact) {
								d.FixAs[Nat]("i")
								within := d.Assume()
								sector := lastSector(d, within)
								d.Show(
									"the variable i has the same sector on both sides",
									ByArith(onProduct, within, sector))
							})
					}))))
		legs := a.Have(
			"both have n + 1 legs, all at u",
			"cone_reference(K, X, I, suc(n), u).legs = «joined».legs ∧ "+
				"(∀j:num. j < «joined».legs ⇒ cone_reference(K, X, I, suc(n), u).site(j) = «joined».site(j))",
			ByArith(cone_product.ConeProductDef, ConeReferenceDef, ConeLabelDef))
		reads := a.Have(
			"so the reference reads the product along the identity, with one body at every assignment",
			"cone_reads_along(«joined», cone_reference(K, X, I, suc(n), u), λx:(num → num). x)",
			Simp(Fwd(cone_context.ConeReadsAlongDef)),
			By(legs, bodies))
		a.Show(
			"a triangular change of variables along the identity, along which the reference reads the product",
			By(triangular, reads))
	}),
})}

// ConeReferenceContext — the reference context of n variables with the alphabets X(i) and the
// sectors I(i), all its n legs at one point u of the plane, the leg j carrying the letter of the
// variable j, is a context. By induction on n: with no variable it is the context with no
// variable, no leg and the unit for body (cone_value.ConeUnitContext); with one more variable the product of
// the reference of n variables with the single tap of the last one at u is a context
// (ConeLabelContext, cone_product.ConeProductContext), and the reference of n + 1 variables reads that
// product along the identity (ConeReferenceSuccessor, cone_reindex.ConeReindexContext).
var ConeReferenceContext = coneReferenceContextThm{family.Add(registry.ProofEntry{
	Name: "ConeReferenceContext",
	Key:  "prop_93ba844a47e76c3a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀u:(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"u ∈ vec_plane",
			"∀i:num. i < n ⇒ finite(X(i)) ∧ X(i) ≠ ∅ ∧ fst(I(i)) < snd(I(i))",
		},
		Conclusion: "cone_context_on(K, ν, cone_reference(K, X, I, n, u))",
		Abbrev: Abbrev{
			// The labels of the taps of m variables: the letters of the variable j on the leg j.
			{Name: "taps", Text: "λm:num. λj:num. COND(j < m, {number_label(c) | c | c ∈ X(j)}, {λk:num. 0})"},
			// The word of an assignment x on those taps.
			{Name: "tapped", Text: "λm:num. λx:(num → num). λj:num. " +
				"    COND(j < m, number_label(x(j)), λk:num. 0)"},
			// The variable n alone, tapped once at u, and the product of the reference of n
			// variables with it.
			{Name: "tap", Text: "cone_label(K, X(n), I(n), 1, λj:num. u)"},
			{Name: "joined", Text: "cone_product(K, cone_reference(K, X, I, n, u), «tap»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Arrow2[Nat, Nat, Bool],
		I *Arrow[Nat, Prod[Real, Real]],
		u *Arrow[Nat, Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		inPlane Fact,
		n *Expr[Nat],
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		a.Induct(n)
		a.Base(
			"with no variable the reference is the unit tensor on no leg, a context",
			func(b *Argument) {
				b.Assume()
				unitContext := referenceWithoutVariables(b)
				b.Show(
					"no variable, no leg and the unit for body make a context",
					By(
						unitContext,
						isField,
						At(cone_value.ConeUnitContext, K, ν, X, I, b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. u"))))
			})
		a.Step(
			"one more variable is the product of the reference with the single tap of the last variable at u",
			func(b *Argument, ih Fact) {
				alphabets := b.Assume()
				reference := b.Have(
					"by induction the first n variables make a context",
					"cone_context_on(K, ν, cone_reference(K, X, I, n, u))",
					ByArith(ih, alphabets))
				last := b.Have(
					"the last variable has a finite nonempty alphabet and a sector of positive length",
					"finite(X(n)) ∧ X(n) ≠ ∅ ∧ fst(I(n)) < snd(I(n))",
					ByArith(alphabets))
				tap := b.Have(
					"the last variable alone, tapped once at u, is a context",
					"cone_context_on(K, ν, «tap»)",
					By(
						last,
						isField,
						inPlane,
						At(
							ConeLabelContext,
							K,
							ν,
							b.TermAs[Set[Nat]]("X(n)"),
							b.TermAs[Prod[Real, Real]]("I(n)"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. u"))))
				joined := b.TermAs[ConeContext[A]]("«joined»")
				product := b.Have(
					"so the product of the two is a context, ν being the logarithm of an absolute value",
					"cone_context_on(K, ν, «joined»)",
					By(
						valuation,
						reference,
						tap,
						At(
							cone_product.ConeProductContext,
							K,
							ν,
							b.TermAs[ConeContext[A]]("cone_reference(K, X, I, n, u)"),
							b.TermAs[ConeContext[A]]("«tap»"))))
				successor := b.Conjuncts(
					GroupPremises(isField, At(ConeReferenceSuccessor, K, X, I, u, n)),
					"the identity is a triangular change of variables "+
						"from the reference of n + 1 variables to the product",
					"along which the reference reads the product")
				triangular, reads := successor[0], successor[1]
				b.Show(
					"so the reference of n + 1 variables, the product read along the identity, is a context",
					ByArith(
						reads,
						alphabets,
						product,
						triangular,
						At(
							cone_reindex.ConeReindexContext,
							K,
							ν,
							joined,
							b.TermAs[ConeContext[A]]("cone_reference(K, X, I, suc(n), u)"),
							b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). x")),
						cone_product.ConeProductDef))
			})
	}),
})}

// ConeReferenceValue — the reference context of n variables with the alphabets X(i) and the
// sectors I(i), all its n legs at one point u of the plane, the leg j carrying the letter of the
// variable j, is a context, and its cone value is the sum over the variables of log|X(i)| times
// the width of {u} in I(i). By induction on n: with no variable the body is the unit tensor, a
// context of value zero (cone_value.ConeUnitValue); with one more variable the product of the reference of n
// variables with the single tap of the last one at u is a context whose value is the sum of the
// two (cone_product.ConeValueProduct), the tap's being sector_width(I(n), {u}) · log|X(n)| (ConeLabelValue),
// and the reference of n + 1 variables reads that product along the identity, a triangular change
// of variables (ConeReferenceSuccessor), so the two have one value (cone_reindex.ConeValueReindex).
var ConeReferenceValue = coneReferenceValueThm{family.Add(registry.ProofEntry{
	Name: "ConeReferenceValue",
	Key:  "prop_626f79b7cbb24a31",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:(num → set(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀u:(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"u ∈ vec_plane",
			"∀i:num. i < n ⇒ finite(X(i)) ∧ X(i) ≠ ∅ ∧ fst(I(i)) < snd(I(i))",
		},
		Conclusion: "cone_context_on(K, ν, cone_reference(K, X, I, n, u)) ∧ " +
			"cone_value(K, p, cone_reference(K, X, I, n, u)) = " +
			"Σ_{i<n} log(&card(X(i))) * sector_width(I(i), {u})",
		Abbrev: Abbrev{
			// The labels of the taps of m variables: the letters of the variable j on the leg j.
			{Name: "taps", Text: "λm:num. λj:num. COND(j < m, {number_label(c) | c | c ∈ X(j)}, {λk:num. 0})"},
			// The word of an assignment x on those taps.
			{Name: "tapped", Text: "λm:num. λx:(num → num). λj:num. " +
				"    COND(j < m, number_label(x(j)), λk:num. 0)"},
			// The variable n alone, tapped once at u, and the product of the reference of n
			// variables with it.
			{Name: "tap", Text: "cone_label(K, X(n), I(n), 1, λj:num. u)"},
			{Name: "joined", Text: "cone_product(K, cone_reference(K, X, I, n, u), «tap»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Arrow2[Nat, Nat, Bool],
		I *Arrow[Nat, Prod[Real, Real]],
		u *Arrow[Nat, Real],
		functional, inPlane Fact,
		n *Expr[Nat],
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		a.Induct(n)
		a.Base(
			"with no variable the reference is the unit tensor on no leg, a context of value zero",
			func(b *Argument) {
				b.Assume()
				unitContext := referenceWithoutVariables(b)
				b.Show(
					"no variable, no leg and the unit for body make a context of value zero, the empty sum",
					By(
						unitContext,
						functional,
						At(cone_value.ConeUnitValue, K, ν, p, X, I, b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. u")),
						real_sum.BelowClauses.At(
							b.TermAs[Fun[Nat, Real]]("λi:num. log(&card(X(i))) * sector_width(I(i), {u})"))))
			})
		a.Step(
			"one more variable is the product of the reference with the single tap of the last variable at u",
			func(b *Argument, ih Fact) {
				alphabets := b.Assume()
				reference := b.Have(
					"by induction the first n variables make a context of value the sum below n",
					"cone_context_on(K, ν, cone_reference(K, X, I, n, u)) ∧ "+
						"cone_value(K, p, cone_reference(K, X, I, n, u)) = "+
						"Σ_{i<n} log(&card(X(i))) * sector_width(I(i), {u})",
					ByArith(ih, alphabets))
				last := b.Have(
					"the last variable has a finite nonempty alphabet and a sector of positive length",
					"finite(X(n)) ∧ X(n) ≠ ∅ ∧ fst(I(n)) < snd(I(n))",
					ByArith(alphabets))
				zeroBelowOne := b.Have(
					"zero is below one",
					"0 < 1",
					ByArith())
				onePoint := b.Have(
					"the one tap sits at u",
					"{u | j:num | j < 1} = {u}",
					BySets(zeroBelowOne))
				tap := b.Have(
					"the last variable alone, tapped once at u, is a context of value the width of {u} times log|X(n)|",
					"cone_context_on(K, ν, «tap») ∧ "+
						"cone_value(K, p, «tap») = sector_width(I(n), {u}) * log(&card(X(n)))",
					By(
						onePoint,
						last,
						functional,
						inPlane,
						ConeLabelValue.At(
							K,
							ν,
							p,
							b.TermAs[Set[Nat]]("X(n)"),
							b.TermAs[Prod[Real, Real]]("I(n)"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun2[Nat, Nat, Real]]("λj:num. u"))))
				reference0 := b.TermAs[ConeContext[A]]("cone_reference(K, X, I, n, u)")
				tapContext := b.TermAs[ConeContext[A]]("«tap»")
				product := b.Have(
					"so the product of the two is a context, its value the sum of theirs",
					"cone_context_on(K, ν, «joined») ∧ "+
						"cone_value(K, p, «joined») = "+
						"cone_value(K, p, cone_reference(K, X, I, n, u)) + cone_value(K, p, «tap»)",
					By(functional, reference, tap, cone_product.ConeValueProduct.At(K, ν, p, reference0, tapContext)))
				successor := b.Conjuncts(
					GroupPremises(isField, At(ConeReferenceSuccessor, K, X, I, u, n)),
					"the identity is a triangular change of variables "+
						"from the reference of n + 1 variables to the product",
					"along which the reference reads the product")
				triangular, reads := successor[0], successor[1]
				reindexed := b.Have(
					"so the reference with n + 1 variables is a context with the product's value",
					"cone_context_on(K, ν, cone_reference(K, X, I, suc(n), u)) ∧ "+
						"cone_value(K, p, cone_reference(K, X, I, suc(n), u)) = cone_value(K, p, «joined»)",
					ByArith(
						reads,
						alphabets,
						product,
						triangular,
						functional,
						cone_reindex.ConeValueReindex.At(
							K,
							ν,
							p,
							b.TermAs[ConeContext[A]]("«joined»"),
							b.TermAs[ConeContext[A]]("cone_reference(K, X, I, suc(n), u)"),
							b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). x")),
						cone_product.ConeProductDef))
				b.Show(
					"the sum below n + 1 adds the last variable's term",
					ByArith(
						product,
						tap,
						reference,
						reindexed,
						real_sum.BelowClauses.At(
							b.TermAs[Fun[Nat, Real]]("λi:num. log(&card(X(i))) * sector_width(I(i), {u})"))))
			})
	}),
})}
