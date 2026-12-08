package determinant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// DeterminantCongruent — matrices over R whose entries agree modulo c have determinants that agree modulo c.
var DeterminantCongruent = determinantCongruentThm{family.Add(registry.ProofEntry{
	Name: "DeterminantCongruent",
	Key:  "prop_712138cf83afd9b1",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀c:A. ∀P Q:(num→num→A).",
		Hypotheses: []string{
			"c∈R.carrier ∧ " +
				"matrix_over(R, d, P) ∧ " +
				"matrix_over(R, d, Q) ∧ " +
				"(∀i j:num. ∃z:A. z∈R.carrier ∧ P(i, j)=Q(i, j)+c*z)",
		},
		Conclusion: "∃w:A. w∈R.carrier ∧ determinant(R, d, P)=determinant(R, d, Q)+c*w",
		Abbrev: Abbrev{
			{Name: "idealC", Text: "ideal_span(R, {c})"},
			{Name: "projectionC", Text: "ideal_quotient_projection(R, «idealC»)"},
			{Name: "quotientC", Text: "ideal_quotient_ring(R, «idealC»)"},
		},
	}, determinantCongruent),
})}

// principalResidues — Identify congruence with equality in the principal quotient.
func principalResidues(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀c:A.",
		Hypotheses: []string{"c∈R.carrier"},
		Conclusion: "ring_homomorphism(R, «quotientC», «projectionC») ∧ " +
			"(∀x y:A. " +
			"    x∈R.carrier ∧ y∈R.carrier ⇒ " +
			"    («projectionC»(x)=«projectionC»(y) ⇔ ∃z:A. z∈R.carrier ∧ x=y+c*z))",
	}, func(arg *Argument, R comm_ring.CommRingFact[on.R], c *Expr[A], given Fact) {
		ideal := arg.Have(
			"the principal ideal is a ring ideal",
			"ring_ideal(R, «idealC»)",
			BySets(given, At(ring_ideal.SpanIdeal.Read(R), arg.TermAs[Set[A]]("{c}"))))
		projection := arg.Have(
			"the natural projection preserves the ring operations",
			"ring_homomorphism(R, «quotientC», «projectionC»)",
			By(ideal, At(quotient_ring.IdealQuotientProjection.Read(R), arg.TermAs[Set[A]]("«idealC»"))))
		multiples := arg.Have(
			"the principal ideal consists of multiples of its generator",
			"«idealC» = {v:A | ∃z:A. z ∈ R.carrier ∧ v = z * c}",
			By(given, At(ring_ideal.PrincipalIdealMultiples.Read(R), c)))
		residues := arg.Have(
			"two elements have equal images exactly when their difference is a multiple of the generator",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x ∈ R.carrier ∧ y ∈ R.carrier"},
				Conclusion: "(«projectionC»(x) = «projectionC»(y) ⇔ ∃z:A. z ∈ R.carrier ∧ x = y + c * z)",
			},
			Derive(func(arg *Argument) {
				arg.FixAs[A]("x")
				arg.FixAs[A]("y")
				elements := arg.Assume()
				cosets := arg.Have(
					"equal cosets correspond to a difference in the ideal",
					"«projectionC»(x) = «projectionC»(y) ⇔ x - y ∈ «idealC»",
					Simp(Fwd(quotient_ring.IdealQuotientProjectionDef)),
					By(
						ideal,
						elements,
						At(
							quotient_ring.CosetEqIff.Read(R),
							arg.TermAs[Set[A]]("«idealC»"),
							arg.TermAs[A]("x"),
							arg.TermAs[A]("y"))))
				difference := arg.Have(
					"read ideal membership as divisibility by the generator",
					"x - y ∈ «idealC» ⇔ ∃z:A. z ∈ R.carrier ∧ x - y = z * c",
					BySets(multiples))
				translate := arg.Have(
					"move the second entry to the other side of the equation",
					"∀z:A. z ∈ R.carrier ⇒ (x - y = z * c ⇔ x = y + c * z)",
					ByArith(R, given, elements))
				arg.Show(
					"two elements have equal images exactly when their difference is a multiple of the generator",
					By(cosets, difference, translate))
			}))
		arg.Show(
			"identify congruence with equality in the principal quotient",
			By(projection, residues))
	})
}

// determinantCongruent — Equal projected matrices give congruent determinants.
func determinantCongruent(ctx *Script, headline string) *GoalStackNode {
	principalResiduesRule := principalResidues(ctx)
	return ctx.Theorem(headline, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		c *Expr[A],
		P, Q *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		projection := arg.Have(
			"the principal quotient tests entrywise congruence",
			"ring_homomorphism(R, «quotientC», «projectionC») ∧ "+
				"(∀x y:A. "+
				"    x ∈ R.carrier ∧ y ∈ R.carrier ⇒ "+
				"    («projectionC»(x) = «projectionC»(y) ⇔ ∃z:A. z ∈ R.carrier ∧ x = y + c * z))",
			By(
				R,
				given,
				At(ctx.AtTypeVars(principalResiduesRule, TypeBinder.BindA[A]()), arg.TermAs[RingOps[A]]("R"), c)))
		quotient := arg.Conjuncts(
			projection,
			"the projection is a ring map",
			"the projection detects divisibility")
		conditions := arg.Conjuncts(
			given,
			"the scalar belongs to the ring",
			"the first matrix is over the ring",
			"the second matrix is over the ring",
			"the corresponding entries are congruent")
		entries := arg.Have(
			"both matrices have ring-valued entries",
			"∀i j:num. P(i, j) ∈ R.carrier ∧ Q(i, j) ∈ R.carrier",
			By(given, At(matrix.MatrixOverEntries.Read(R), d, P), At(matrix.MatrixOverEntries.Read(R), d, Q)))
		equalImages := arg.Have(
			"the projected matrices agree at every entry",
			"(λi:num. λj:num. «projectionC»(P(i, j))) = λi:num. λj:num. «projectionC»(Q(i, j))",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				i := arg.FixAs[Nat]("i")
				j := arg.FixAs[Nat]("j")
				arg.Show(
					"reduce the two entries at the chosen indices",
					By(
						At(entries, i, j),
						At(conditions[3], i, j),
						At(quotient[1], arg.TermAs[A]("P(i,j)"), arg.TermAs[A]("Q(i,j)"))))
			}))
		detImages := arg.Have(
			"the determinant commutes with projection for both matrices",
			"«projectionC»(determinant(R, d, P)) = «projectionC»(determinant(R, d, Q))",
			By(
				quotient[0],
				equalImages,
				given,
				At(
					DeterminantRingMap.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Set[A]]()),
					arg.TermAs[RingOps[A]]("R"),
					arg.TermAs[RingOps[Set[A]]]("«quotientC»"),
					arg.TermAs[Fun2[A, A, Bool]]("«projectionC»"),
					d,
					P),
				At(
					DeterminantRingMap.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Set[A]]()),
					arg.TermAs[RingOps[A]]("R"),
					arg.TermAs[RingOps[Set[A]]]("«quotientC»"),
					arg.TermAs[Fun2[A, A, Bool]]("«projectionC»"),
					d,
					Q)))
		detEntries := arg.Have(
			"both determinants belong to the base ring",
			"determinant(R, d, P) ∈ R.carrier ∧ determinant(R, d, Q) ∈ R.carrier",
			By(given, At(DeterminantInCarrier.Read(R), d, P), At(DeterminantInCarrier.Read(R), d, Q)))
		arg.Show(
			"equal projected matrices give congruent determinants",
			By(
				At(quotient[1], arg.TermAs[A]("determinant(R,d,P)"), arg.TermAs[A]("determinant(R,d,Q)")),
				detImages,
				detEntries))
	})
}
