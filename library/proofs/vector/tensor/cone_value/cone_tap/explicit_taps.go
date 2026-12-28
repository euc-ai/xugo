// explicit_taps.go — explicit taps kept: an explicit tap of a value stays explicit, read at the old
// part of the assignment, in every extension; tapping a value keeps every explicit tap of the
// context; and a leg that carries one label at every assignment keeps it with one more tap.

package cone_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeExtensionExplicitTap — an explicit tap of f at the site a in C is an explicit tap, at a, of f
// read at the old part of the assignment in every extension E of C along u. The extension carries
// the tap's leg j to a leg w(j) of E at the same site. A coefficient of E is the coefficient of C at
// the old part, read along w, times the extension's factor; where it is nonzero so is the one of C,
// zero absorbing the factor, and the label C's coefficient reads on j, the one E's reads on w(j), is
// that of f at the old part.
var ConeExtensionExplicitTap = coneExtensionExplicitTapThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionExplicitTap",
	Key:  "prop_fa59beef0e6f56b0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C E:cone_context(A). " +
			"∀u:(num → num). " +
			"∀f:((num → num) → num). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_extension(K, ν, C, E, u)",
			"cone_explicit_tap(K, C, f, a)",
		},
		Conclusion: "cone_explicit_tap(K, E, λx:(num → num). f(cone_assignment_pull(C.arity, u, x)), a)",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C, E *Expr[ConeContext[A]],
		u *Arrow[Nat, Nat],
		f *Arrow[Fun[Nat, Nat], Nat],
		a *Arrow[Nat, Real],
		extension, tapped Fact,
	) {
		j, tap := arg.UnpackAs[Nat](arg.Unfolded(tapped, ConeExplicitTapDef), "j")
		tapLeg := arg.Conjuncts(
			tap,
			"j is a leg of C",
			"at the site a",
			"on which every nonzero coefficient of C reads the label of f")
		_, _, embedding := arg.Unpack2(Read(cone_context.ConeExtensionLegs, extension), "w", "g")
		arg.Do(Unfold(ConeExplicitTapDef))
		arg.Take(arg.TermAs[Nat]("w(j)"))
		atSite := arg.Have(
			"the tap's leg goes to the leg w(j) of E, at the site a",
			"w(j) < E.legs ∧ E.site(w(j)) = a",
			By(Normalized, Read(cone_context.ConeLegEmbeddingSites, embedding).At(j), tapLeg[0], tapLeg[1]))
		labels := arg.Have(
			"a nonzero coefficient of E reads on w(j) the label of f at the old part",
			Statement{
				Binders:    "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(E) ∧ E.body(x).coeff(y) ≠ K.zero"},
				Conclusion: "y(w(j)) = number_label(f(cone_assignment_pull(C.arity, u, x)))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				given := b.Conjuncts(
					b.Assume(),
					"x is an assignment of E",
					"E's coefficient at y is nonzero")
				factored := b.Have(
					"that coefficient is C's at the old part, read along w, times g",
					"E.body(x).coeff(y) = "+
						"C.body(cone_assignment_pull(C.arity, u, x)).coeff( "+
						"    λi:num. COND(i < C.legs, y(w(i)), λk:num. 0)) * "+
						"g(x, y)",
					By(Read(cone_context.ConeLegEmbeddingBody, embedding).At(x, y), given[0]))
				oldNonzero := b.Have(
					"so C's coefficient at the old part is nonzero, zero absorbing the factor",
					"C.body(cone_assignment_pull(C.arity, u, x)).coeff( "+
						"    λi:num. COND(i < C.legs, y(w(i)), λk:num. 0)) ≠ "+
						"K.zero",
					By(
						comm_ring.MulLeftZeroOn.Read(field.RingOn.Read(isField)),
						given[1],
						factored,
						Read(cone_context.ConeLegEmbeddingFactorIn, embedding).At(x, y)))
				b.Show(
					"the old part is an assignment of C, on whose coefficient the leg j reads the label of f",
					By(
						tapLeg[2].At(
							b.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, x)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, y(w(i)), λk:num. 0)")),
						oldNonzero,
						tapLeg[0],
						extension,
						given[0],
						cone_context.ConeExtensionPull.At(K, ν, C, E, u, x)))
			}))
		arg.Show(
			"so the leg w(j) is an explicit tap of f read at the old part",
			By(atSite, labels))
	}),
})}

// ConeTapKeepsExplicitTap — tapping a value at a site keeps every explicit tap of the context. The
// tapped context has the assignments of the context and one more leg after the old ones, which keep
// their sites; a nonzero coefficient of it restricts to a nonzero coefficient of the context at the
// labels cut back to the old legs (ConeTapStructure), which on an old leg are the labels themselves.
var ConeTapKeepsExplicitTap = coneTapKeepsExplicitTapThm{family.Add(registry.ProofEntry{
	Name: "ConeTapKeepsExplicitTap",
	Key:  "prop_ef8b4809d4a4459a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f g:((num → num) → num). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
			"cone_explicit_tap(K, C, f, a)",
		},
		Conclusion: "cone_explicit_tap(K, cone_tap(K, C, g, b), f, a)",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		f, g *Arrow[Fun[Nat, Nat], Nat],
		a, b *Arrow[Nat, Real],
		context, plane, explicit Fact,
	) {
		structure := GroupPremises(isField, context, plane, ConeTapStructure.At(K, ν, C, g, b))
		fields := At(ConeTapFields, K, C, g, b)
		j, leg := arg.UnpackAs[Nat](arg.Unfolded(explicit, ConeExplicitTapDef), "j")
		onLeg := arg.Conjuncts(
			leg,
			"j is a leg of C",
			"at the site a",
			"on which a nonzero coefficient of C reads the label of f")
		arg.Do(Unfold(ConeExplicitTapDef))
		arg.Take(j)
		stays := arg.Have(
			"the tapped context has one more leg, after the old legs at their sites: j is a leg of it, at a",
			"j < cone_tap(K, C, g, b).legs ∧ cone_tap(K, C, g, b).site(j) = a",
			ByArith(onLeg[0], onLeg[1], fields))
		labels := arg.Have(
			"a nonzero coefficient of the tapped context reads on j the label of f",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(cone_tap(K, C, g, b)) ∧ cone_tap(K, C, g, b).body(x).coeff(y) ≠ K.zero",
				},
				Conclusion: "y(j) = number_label(f(x))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				c.FixAs[Fun2[Nat, Nat, Nat]]("y")
				given := c.Conjuncts(
					c.Assume(),
					"x is an assignment of the tapped context",
					"with a nonzero coefficient at y")
				cut := c.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, y(i), λk:num. 0)")
				old := c.Have(
					"x is an assignment of C, where the coefficient at the labels cut back to C's legs is not zero",
					"x ∈ cone_assignments(C) ∧ C.body(x).coeff(λi:num. COND(i < C.legs, y(i), λk:num. 0)) ≠ K.zero",
					By(given[0], given[1], fields, structure))
				c.Show(
					"so the cut labels read the label of f on j, an old leg, where they are y's",
					By(old, onLeg[0], onLeg[2].At(x, cut)))
			}))
		arg.Show(
			"so the same leg is an explicit tap of f",
			By(stays, labels))
	}),
})}

// ConeTapKeepsLegLabel — a leg j of a context C that carries the one label w(x) at every assignment
// x is a leg of C with one more tap, at the same site, and carries the same label there: the tap
// adds its leg after those of C, and a nonzero coefficient of the tapped body at a choice y of
// labels is one of C's body at y cut to the legs of C (ConeTapStructure), which reads w(x) at j.
var ConeTapKeepsLegLabel = coneTapKeepsLegLabelThm{family.Add(registry.ProofEntry{
	Name: "ConeTapKeepsLegLabel",
	Key:  "prop_5794e25fcedc38b1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀j:num. " +
			"∀w:((num → num) → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
			"j < C.legs",
			"∀x:(num → num). ∀y:(num → num → num). " +
				"    x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(j) = w(x)",
		},
		Conclusion: "j < «tapped».legs ∧ " +
			"«tapped».site(j) = C.site(j) ∧ " +
			"(∀x:(num → num). ∀y:(num → num → num). " +
			"    x ∈ cone_assignments(«tapped») ∧ «tapped».body(x).coeff(y) ≠ K.zero ⇒ y(j) = w(x))",
		Abbrev: Abbrev{
			{Name: "tapped", Text: "cone_tap(K, C, f, b)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		j *Expr[Nat],
		w *Arrow2[Fun[Nat, Nat], Nat, Nat],
		isField, context, inPlane, isLeg, reads Fact,
	) {
		placed := a.Have(
			"the tap adds one leg after those of C, which keep their sites",
			"«tapped».legs = C.legs + 1 ∧ (∀k:num. «tapped».site(k) = COND(k < C.legs, C.site(k), b))",
			By(At(ConeTapFields, K, C, f, b)))
		kept := a.Have(
			"it keeps the assignments, and a nonzero coefficient of "+
				"its body at y is one of C's body at y cut to the legs of C",
			"cone_assignments(«tapped») = cone_assignments(C) ∧ "+
				"(∀x:(num → num). ∀y:(num → num → num). "+
				"    x ∈ cone_assignments(C) ∧ «tapped».body(x).coeff(y) ≠ K.zero ⇒ "+
				"    C.body(x).coeff(λi:num. COND(i < C.legs, y(i), λk:num. 0)) ≠ K.zero)",
			By(isField, context, inPlane, At(ConeTapStructure, K, ν, C, f, b), At(ConeTapFields, K, C, f, b)))
		label := a.Have(
			"so a nonzero coefficient of the tapped body reads "+
				"at j what the cut choice reads there, the label w(x)",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(«tapped»)",
					"«tapped».body(x).coeff(y) ≠ K.zero",
				},
				Conclusion: "y(j) = w(x)",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				c.FixAs[Fun2[Nat, Nat, Nat]]("y")
				nonzero := c.Assume()
				c.Show(
					"j is a leg of C, so the cut choice reads y(j) there",
					By(
						reads.At(x, c.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, y(i), λk:num. 0)")),
						kept,
						nonzero,
						isLeg))
			}))
		a.Show(
			"j is below the legs of C, hence a leg of the tapped context at its own site, with its label",
			ByArith(placed, isLeg, label))
	}),
})}
