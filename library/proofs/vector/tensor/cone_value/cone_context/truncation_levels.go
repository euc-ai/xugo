// truncation_levels.go — the fields of a truncated context, and the levels of a context: the
// levels where every truncated term is nonzero, and they stay levels upward.

package cone_context

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTruncateFields — the truncation of C at n has C's variables, alphabets, sectors, legs and
// sites, the bodies of C truncated at n for bodies, so C's assignments, and finitely many labels on
// every leg.
var ConeTruncateFields = coneTruncateFieldsThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncateFields",
	Key:  "prop_433fe92613ba1460",
	Build: family.Theorem(
		"∀K:field_ops(A). ∀n:num. ∀C:cone_context(A). "+
			"    cone_truncate(K, n, C).arity = C.arity ∧ "+
			"    cone_truncate(K, n, C).alphabet = C.alphabet ∧ "+
			"    cone_truncate(K, n, C).sector = C.sector ∧ "+
			"    cone_truncate(K, n, C).legs = C.legs ∧ "+
			"    cone_truncate(K, n, C).site = C.site ∧ "+
			"    (∀x:(num → num). cone_truncate(K, n, C).body(x) = «truncated»(n, x)) ∧ "+
			"    cone_assignments(cone_truncate(K, n, C)) = cone_assignments(C) ∧ "+
			"    cone_finite_legs(cone_truncate(K, n, C))",
		func(a *Argument, K *Expr[FieldOps[A]], n *Expr[Nat], C *Expr[ConeContext[A]]) {
			fields := a.Have(
				"the truncation keeps the fields of C and truncates the bodies",
				"cone_truncate(K, n, C).arity = C.arity ∧ "+
					"cone_truncate(K, n, C).alphabet = C.alphabet ∧ "+
					"cone_truncate(K, n, C).sector = C.sector ∧ "+
					"cone_truncate(K, n, C).legs = C.legs ∧ "+
					"cone_truncate(K, n, C).site = C.site ∧ "+
					"(∀x:(num → num). cone_truncate(K, n, C).body(x) = «truncated»(n, x))",
				Simp(
					Fwd(ConeTruncateDef),
					Fwd(ConeArityDef),
					Fwd(ConeAlphabetDef),
					Fwd(ConeSectorDef),
					Fwd(ConeLegsDef),
					Fwd(ConeSiteDef),
					Fwd(ConeBodyDef)),
				Basic())
			assignments := a.Have(
				"so it has the assignments of C",
				"cone_assignments(cone_truncate(K, n, C)) = cone_assignments(C)",
				Simp(Fwd(ConeAssignmentsDef), Fwd(fields)),
				Basic())
			finiteLegs := a.Have(
				"and every leg of a truncated body has finitely many labels",
				"cone_finite_legs(cone_truncate(K, n, C))",
				By(fields, assignments, ConeFiniteLegsDef, tensor_family.SiteTruncateLabelsFinite))
			a.Show(
				"the fields, the assignments and the finite legs",
				By(fields, assignments, finiteLegs))
		}),
})}

// ConeLevelIffNonzero — for a context, n is a level exactly when every term truncated at n is
// nonzero: at every level the truncated terms are tensors on the legs (ConeTruncateOnLegs).
var ConeLevelIffNonzero = coneLevelIffNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ConeLevelIffNonzero",
	Key:  "prop_a81e6212a7f17d1",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num.",
		Hypotheses: []string{"cone_context_on(K, ν, C)"},
		Conclusion: "cone_level(K, C, n) ⇔ " +
			"(∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		context ConeContextFact[on.K],
	) {
		onLegs := a.Have(
			"at every level the truncated terms are tensors on the legs",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)"},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				inA := b.Assume()
				b.Show(
					"a context's truncated terms are tensors on its legs",
					By(inA, context, ConeTruncateOnLegs.At(K, ν, C, n, x)))
			}))
		a.Show(
			"a level asks the truncated terms to be tensors on the legs, which they are, and nonzero",
			Unfold(ConeLevelDef),
			By(onLegs))
	}),
})}

// ConeLevelUpward — a level of a context stays a level upward: at a higher level the truncated
// terms are still tensors on the legs (ConeTruncateOnLegs), and a nonzero coefficient of a term
// truncated at the lower level sits on its labels, where the truncation at the higher level, of
// which it is a cut (SiteTruncateCut), keeps it.
var ConeLevelUpward = coneLevelUpwardThm{family.Add(registry.ProofEntry{
	Name: "ConeLevelUpward",
	Key:  "prop_3e221b79d1eded55",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n m:num.",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_level(K, C, n)",
			"n ≤ m",
		},
		Conclusion: "cone_level(K, C, m)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n, m *Expr[Nat],
		context ConeContextFact[on.K],
		level, lower Fact,
	) {
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		legs := a.TermAs[Set[Nat]]("{j:num | j < C.legs}")
		atN := a.Unfolded(level, ConeLevelDef)
		nonzeroM := a.Have(
			"a nonzero truncated term at n stays nonzero at m",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(m, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				inA := b.Assume()
				body := b.TermAs[SiteTensor[A, Nat]]("C.body(x)")
				term := b.Conjuncts(
					GroupPremises(inA, atN.At(x)),
					"the term truncated at n is a tensor on the legs",
					"and nonzero")
				onN, nonzeroN := term[0], term[1]
				t, nonzeroAt := b.ObtainAs[Fun[Nat, Fun[Nat, Nat]]](
					"the truncated term at n has a nonzero coefficient t",
					"∃t:(num → num → num). «truncated»(n, x).coeff(t) ≠ field_ring(K).zero",
					By(nonzeroN, site_tensor.SiteNonzeroDef),
					Named("t"))
				onLabels := b.Have(
					"t reads the labels of the truncated term at n",
					"∀j:num. t(j) ∈ «truncated»(n, x).labels(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"a nonzero coefficient of a tensor on the legs sits on its labels",
							By(
								nonzeroAt,
								onN,
								site_tensor.NonzeroAtLabels.At(
									F,
									legs,
									c.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
									t,
									j)))
					}))
				cut := b.Have(
					"the truncation at n is the truncation at m cut down to its labels",
					"site_cut(«truncated»(n, x), «truncated»(m, x))",
					By(lower, tensor_family.SiteTruncateCut.At(F, n, m, body)))
				kept := b.Have(
					"so the truncation at m keeps that coefficient",
					"«truncated»(n, x).coeff(t) = «truncated»(m, x).coeff(t)",
					By(onLabels, b.Unfolded(cut, site_tensor.SiteCutDef)))
				b.Show(
					"a nonzero coefficient at m",
					By(nonzeroAt, kept, site_tensor.SiteNonzeroDef))
			}))
		a.Show(
			"so m is a level: the terms truncated at m are tensors on the legs and nonzero",
			By(context, nonzeroM, At(ConeLevelIffNonzero, K, ν, C, m)))
	}),
})}
