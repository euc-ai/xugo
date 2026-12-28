// label_context.go — the context of one variable tapped at k sites is a context: its
// only legs carry the letter of the variable, finitely many labels each, so no leg is
// infinite and every truncation is the body itself, a word with the coefficient one.

package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLabelAssignments — the assignments of a label give its one variable a letter of Q and are 0
// off it, so two assignments with one letter are one.
var ConeLabelAssignments = coneLabelAssignmentsThm{family.Add(registry.ProofEntry{
	Name: "ConeLabelAssignments",
	Key:  "prop_d14834a62d712eb9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀Q:set(num). ∀I:prod(real, real). ∀k:num. ∀a:(num → num → real).",
		Conclusion: "cone_assignments(«label») = " +
			"indexed_functions({i:num | i < 1}, λi:num. 0, λi:num. Q) ∧ " +
			"(∀x y:(num → num). " +
			"    x ∈ cone_assignments(«label») ∧ y ∈ cone_assignments(«label») ∧ x(0) = y(0) ⇒ x = y)",
		Abbrev: Abbrev{
			{Name: "label", Text: "cone_label(K, Q, I, k, a)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		Q *Expr[Set[Nat]],
		I *Expr[Prod[Real, Real]],
		k *Expr[Nat],
		a *Arrow2[Nat, Nat, Real],
	) {
		below := arg.TermAs[Set[Nat]]("{i:num | i < 1}")
		empty := arg.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		alphabet := arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. Q")
		assignments := arg.Have(
			"the assignments give the one variable a letter of Q",
			"cone_assignments(«label») = indexed_functions({i:num | i < 1}, λi:num. 0, λi:num. Q)",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(ConeLabelDef)),
			Refl())
		separated := arg.Have(
			"the one variable is the number 0, the only one "+
				"below 1, so two assignments with one letter are one",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(«label»)",
					"y ∈ cone_assignments(«label»)",
					"x(0) = y(0)",
				},
				Conclusion: "x = y",
			},
			ByArith(assignments, At(indexed_functions.IndexedFunctionsExtensional, below, empty, alphabet)))
		arg.Show(
			"the assignments, told apart by their letter",
			By(assignments, separated))
	}),
})}

// ConeLabelContext — one variable with a finite nonempty alphabet and a sector of positive
// length, tapped at k > 0 sites of the plane, is a context with no infinite leg whose body is
// nonzero at every assignment: each leg carries the labels of the letters, finitely many, so
// every truncation is the body; the body at an assignment is the word showing its letter on
// every leg, a nonzero tensor on the legs; the first leg reads the letter, which tells the
// assignments apart; and the one nonzero coefficient, one, decays at any rate.
var ConeLabelContext = coneLabelContextThm{family.Add(registry.ProofEntry{
	Name: "ConeLabelContext",
	Key:  "prop_3e852456394b966f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀Q:set(num). " +
			"∀I:prod(real, real). " +
			"∀k:num. " +
			"∀a:(num → num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"finite(Q)",
			"Q ≠ ∅",
			"fst(I) < snd(I)",
			"0 < k",
			"∀j:num. j < k ⇒ a(j) ∈ vec_plane",
		},
		Conclusion: "cone_context_on(K, ν, «label») ∧ " +
			"cone_finite_legs(«label») ∧ " +
			"(∀x:(num → num). x ∈ cone_assignments(«label») ⇒ site_nonzero(field_ring(K), «label».body(x)))",
		Abbrev: Abbrev{
			{Name: "label", Text: "cone_label(K, Q, I, k, a)"},
			{Name: "letters", Text: "λj:num. COND(j < k, {number_label(c) | c | c ∈ Q}, {λn:num. 0})"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		Q *Expr[Set[Nat]],
		finiteQ, nonemptyQ Fact,
		I *Expr[Prod[Real, Real]],
		sector Fact,
		k *Expr[Nat],
		someLeg Fact,
		a *Arrow2[Nat, Nat, Real],
		inPlane Fact,
	) {
		below := arg.TermAs[Set[Nat]]("{i:num | i < 1}")
		empty := arg.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		alphabet := arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. Q")
		assigned := arg.Conjuncts(
			At(ConeLabelAssignments, K, Q, I, k, a),
			"the assignments give the one variable a letter of Q",
			"and two assignments with one letter are one")
		assignments, separated := assigned[0], assigned[1]
		letter := arg.Have(
			"so an assignment's letter is a letter of Q",
			"∀x:(num → num). x ∈ cone_assignments(«label») ⇒ x(0) ∈ Q",
			By(
				assignments,
				At(indexed_functions.IndexedFunctionsCoordinate, below, empty, alphabet, arg.TermAs[Nat]("0"))))
		image := arg.Have(
			"the labels of the letters are the image of Q",
			"{number_label(c) | c | c ∈ Q} = image(λc:num. number_label(c), Q)",
			BySets())
		finiteLabels := arg.Have(
			"every leg carries finitely many labels",
			"∀j:num. finite(«letters»(j))",
			By(
				finiteQ,
				image,
				finite_set.FiniteImage.At(arg.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λc:num. number_label(c)"), Q),
				finite_set.FiniteSing.At(arg.TermAs[Fun[Nat, Nat]]("λn:num. 0"))))
		bodies := arg.Have(
			"at an assignment the body is the word of its letter, a nonzero tensor on the legs",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«label»)"},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < k}, «label».body(x)) ∧ " +
					"site_nonzero(field_ring(K), «label».body(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				assignment := b.Assume()
				word := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < k, number_label(x(0)), λn:num. 0)")
				shown := b.Have(
					"the label of its letter is a label of every leg",
					"number_label(x(0)) ∈ {number_label(c) | c | c ∈ Q}",
					BySets(letter.At(x), assignment))
				choice := b.Have(
					"so the word is a choice of the legs' labels",
					"(λj:num. COND(j < k, number_label(x(0)), λn:num. 0)) ∈ "+
						"indexed_functions({j:num | j < k}, λs:num. λm:num. 0, «letters»)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(shown))
				one := b.Have(
					"the word's coefficient at the word is one, which is not zero",
					"site_word(field_ring(K), «letters», λj:num. COND(j < k, number_label(x(0)), λn:num. 0)).coeff( "+
						"    λj:num. COND(j < k, number_label(x(0)), λn:num. 0)) ≠ "+
						"K.zero",
					By(site_tensor.SiteWordDef, site_tensor.SiteCoeffDef, field.OneNotZeroOn.Read(isField)))
				b.Show(
					"the word is on the legs, and nonzero there",
					Simp(Fwd(ConeLabelDef)),
					By(
						finiteLabels,
						choice,
						one,
						site_tensor.SiteNonzeroDef,
						num_segment.FiniteBelowStrict.At(k),
						site_tensor.SiteWordOn.Read(field.RingOn.Read(isField)).At(
							b.TermAs[Set[Nat]]("{j:num | j < k}"),
							b.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«letters»"),
							word)))
			}))
		truncations := arg.Have(
			"with finitely many labels on every leg, every truncation of the body is the body",
			"∀n:num. ∀x:(num → num). site_truncate(field_ring(K), n, «label».body(x)) = «label».body(x)",
			By(
				finiteLabels,
				tensor_family.SiteTruncateFinite,
				ConeLabelDef,
				site_tensor.SiteWordDef,
				site_tensor.SiteLabelsDef))
		levels := arg.Have(
			"so every level is a level",
			"∀n:num. cone_level(K, «label», n)",
			Simp(Fwd(cone_context.ConeLevelDef), Fwd(truncations)),
			By(bodies))
		finiteLegs := arg.Have(
			"no leg is infinite",
			"cone_finite_legs(«label»)",
			Simp(
				Fwd(cone_context.ConeFiniteLegsDef),
				Fwd(ConeLabelDef),
				Fwd(site_tensor.SiteWordDef),
				Fwd(site_tensor.SiteLabelsDef)),
			By(finiteLabels))
		vanishing := arg.Have(
			"with no infinite leg the decay sums no index",
			"∀y:(num → num → num). Σ_{j<k} COND(finite(«letters»(j)), &0, &y(j, 0)) = &0",
			By(finiteLabels, real_sum.EqZero))
		context := arg.Have(
			"the clauses of a context, read off the label",
			"cone_context_on(K, ν, «label»)",
			Unfold(cone_context.ConeContextOn),
			SplitConjAll(
				Case(
					"the one variable has a finite nonempty alphabet and a sector of positive length",
					By(finiteQ, nonemptyQ, sector)),
				Case(
					"the legs stand in the plane",
					By(inPlane)),
				Case(
					"no leg carries infinitely many labels",
					By(finiteLabels)),
				Case(
					"every level from 0 on is a level",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Nat]("0"))
						b.Show(
							"every level is one",
							By(levels))
					})),
				Case(
					"the first leg reads the letter, which tells the assignments apart",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Set[Nat]]("{0}"))
						b.Take(b.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("λj:num. λx:(num → num). number_label(x(0))"))
						b.Do(
							Unfold(cone_context.ConeSeparatingDef),
							SplitConjAll(
								Case(
									"the first leg is a leg",
									BySets(someLeg)),
								Case(
									"it carries finitely many labels",
									By(finiteLabels)),
								Case(
									"a nonzero coefficient sits at the word, which reads the letter on the first leg",
									BySets(someLeg)),
								Case(
									"the label of a letter is the letter",
									BySets(separated, site_tensor.NumberLabelDef))))
					})),
				Case(
					"the one nonzero coefficient is one, of ν(one) at any rate of decay",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Real]("&1"))
						b.Take(b.TermAs[Real]("ν(K.one)"))
						b.Do(
							Unfold(cone_context.ConeDecaysDef),
							SplitConj(
								Case(
									"the rate is positive",
									ByArith()),
								Case(
									"the coefficient is one at the word and the decay sums nothing",
									Derive(func(c *Argument) {
										c.FixAs[Fun[Nat, Nat]]("x")
										y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
										nonzero := c.Assume()
										atWord := c.Have(
											"a nonzero coefficient sits at the word",
											"y = (λj:num. COND(j < k, number_label(x(0)), λn:num. 0))",
											By(nonzero, field.OneNotZeroOn.Read(isField)))
										c.Show(
											"so the coefficient is one and the bound is ν(one)",
											ByArith(vanishing.At(y), finiteLabels, atWord))
									}))))
					}))))
		arg.Show(
			"a context with finite legs and nonzero bodies",
			By(context, finiteLegs, bodies))
	}),
})}
