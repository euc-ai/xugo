package tensor_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/multivariate_rational_function"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowResidueLetters — all the integers of a fixed host reduce at once.
// On the indices realizing the local place, nonzero integers have nonpositive
// log norm. The zero constant reduces independently of the valuation formula.
var WindowResidueLetters = windowResidueLettersThm{family.Add(registry.ProofEntry{
	Name: "WindowResidueLetters", Key: "prop_ab9585e11c31162c",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀K:field_ops(complex).",
		Hypotheses: []string{"local_limit_system(H, p, t, S)", "nf_host(K)"},
		Conclusion: "«letters» ∈ S.filter",
		Abbrev: Abbrev{
			{Name: "letters", Text: "{i:D | " +
				"    ∀x:complex. " +
				"        x ∈ nf_integers(K).carrier ⇒ " +
				"        window_residue(S, i, window_constant(S, i, x)) ∈ window_group(S, i).carrier}"},
			{Name: "valid", Text: "{i:D | " +
				"    nf_host(S.base(i)) ∧ " +
				"    (∃r:real. &0 < r ∧ S.point(i) ∈ price_system(H, r, p)) ∧ " +
				"    window_ring_on(S, i)}"},
			{Name: "contains", Text: "{i:D | K.carrier ⊆ S.base(i).carrier}"},
			{Name: "values", Text: "∀x:complex. " +
				"    x ∈ S.base(i).carrier ∧ x ≠ &0 ⇒ " +
				"    window_valuation(S, i, window_constant(S, i, x)) = -(t * place_value(p, O, x))"},
			{Name: "agrees", Text: "λz:prod(set(complex), site_tensor(complex, num → real) → real). " +
				"    {i:D | " +
				"        S.point(i) = z ∧ " +
				"        (∀x:complex. " +
				"            x ∈ S.base(i).carrier ∧ x ≠ &0 ⇒ " +
				"            window_valuation(S, i, window_constant(S, i, x)) = " +
				"            -(t * place_value(p, window_place(p, z), x))) ∧ " +
				"        (∀L:num. ∀x y:complex. " +
				"            window_valuation(S, i, S.modulus(i)) = -(&L * (t * log(&p))) ∧ " +
				"            x ∈ S.base(i).carrier ∧ " +
				"            y ∈ S.base(i).carrier ∧ " +
				"            x ∈ window_place(p, z) ∧ " +
				"            y ∈ window_place(p, z) ⇒ " +
				"            (window_residue(S, i, window_constant(S, i, x)) = " +
				"                window_residue(S, i, window_constant(S, i, y)) ⇔ " +
				"                place_residue(p, window_place(p, z), L, x) = " +
				"                place_residue(p, window_place(p, z), L, y)))}"},
			{Name: "common", Text: "(«valid» ∩ «contains») ∩ «agrees»(z)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		nonnegative := ctx.Lemma(Statement{
			Binders: "∀p:num. ∀O:set(complex). ∀K:field_ops(complex). ∀x:complex.",
			Hypotheses: []string{
				"algebraic_valuation_ring(p, O)",
				"nf_host(K)",
				"x ∈ nf_integers(K).carrier",
				"x ≠ &0",
			},
			Conclusion: "&0 ≤ place_value(p, O, x)",
		}, func(
			a *Argument,
			p *Expr[Nat],
			O *Expr[Set[Complex]],
			K *Expr[FieldOps[Complex]],
			x *Expr[Complex],
			place, host, integer, nz Fact,
		) {
			laws := valuation_tilt.AlgebraicValuationRingDef.At(p, O)
			inside := a.Have(
				"The valuation ring contains the host integers",
				"nf_integers(K).carrier ⊆ O",
				By(place, host, laws, valuation_tilt.AlgebraicValuationIntegers.At(O, K)))
			algebraic := a.Have(
				"The valuation ring lies in the algebraic numbers",
				"O ⊆ algebraic_numbers",
				By(place, laws, valuation_tilt.AlgebraicValuationIntegrallyClosed.At(O)))
			member := a.Have(
				"The integer belongs to both rings",
				"x ∈ O ∧ x ∈ algebraic_numbers",
				BySets(inside, algebraic, integer))
			a.Show(
				"The place is nonnegative on its valuation ring",
				By(member, place, nz, valuation_tilt.AlgebraicValuationLaws.At(p, O, x, x)))
		})
		reduce := ctx.Lemma(Statement{
			Binders: "∀p:num. ∀t:real. ∀S:window_system(D). ∀i:D. ∀O:set(complex). ∀K:field_ops(complex).",
			Hypotheses: []string{
				"nf_host(S.base(i))",
				"window_ring_on(S, i)",
				"algebraic_valuation_ring(p, O)",
				"nf_host(K)",
				"K.carrier ⊆ S.base(i).carrier",
				"&0 < t",
				"«values»",
			},
			Conclusion: "∀x:complex. " +
				"    x ∈ nf_integers(K).carrier ⇒ " +
				"    window_residue(S, i, window_constant(S, i, x)) ∈ window_group(S, i).carrier",
		}, func(
			a *Argument,
			p *Expr[Nat],
			t *Expr[Real],
			S *Expr[WindowSystem[D]],
			i *Expr[D],
			O *Expr[Set[Complex]],
			K *Expr[FieldOps[Complex]],
			base, ring, place, host, contains, positive, values Fact,
		) {
			x := a.FixAs[Complex]("x")
			integer := a.Assume()
			F := a.TermAs[FieldOps[Complex]]("S.base(i)")
			inside := a.Have(
				"Integers lie in the host",
				"nf_integers(K).carrier ⊆ K.carrier",
				By(host, number_field_places.HostRingOperations.At(K)))
			available := a.Have(
				"The base contains this integer",
				"x ∈ S.base(i).carrier",
				BySets(integer, inside, contains))
			field := a.Have(
				"The local base is a field",
				"field_on(S.base(i))",
				By(base, number_field_places.NfHostDef, number_field.NumberFieldDef))
			zero := a.Have(
				"The constant zero is the rational function zero",
				"window_constant(S, i, &0) = window_field(S, i).zero",
				By(
					field,
					base,
					multivariate_rational_function.PolynomialFractionZero.At(F, a.TermAs[Nat]("S.variables(i)")),
					number_field_places.HostRingOperations.At(F),
					WindowFieldDef,
					WindowConstantDef))
			integral := a.Have(
				"The integer satisfies the reduction criterion",
				"window_constant(S, i, x) = window_field(S, i).zero ∨ "+
					"window_valuation(S, i, window_constant(S, i, x)) ≤ &0",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("x = &0"))
					b.When(
						"Zero reduces directly",
						func(c *Argument, isZero Fact) {
							c.Show(
								"Use the constant map",
								By(isZero, zero))
						})
					b.Otherwise(
						"The log norm of a nonzero integer is nonpositive",
						func(c *Argument, nz Fact) {
							sign := c.Have(
								"The place is nonnegative",
								"&0 ≤ place_value(p, O, x)",
								By(place, host, integer, nz, At(nonnegative, p, O, K, x)))
							scaled := c.Have(
								"Positive scaling preserves the sign",
								"&0 ≤ t * place_value(p, O, x)",
								ByArith(positive, sign))
							c.Show(
								"The valuation uses the opposite sign",
								ByArith(available, nz, scaled, values.At(x)))
						})
				}))
			reduction := a.Have(
				"The window ring supplies representatives of integral constants",
				Statement{
					Binders: "∀u:complex.",
					Hypotheses: []string{
						"u ∈ S.base(i).carrier",
						"window_constant(S, i, u) = window_field(S, i).zero ∨ " +
							"window_valuation(S, i, window_constant(S, i, u)) ≤ &0",
					},
					Conclusion: "∃y:num. " +
						"    y ∈ S.ring(i).carrier ∧ window_congruent(S, i, window_constant(S, i, u), S.lift(i, y))",
				},
				By(ring, WindowRingOnDef.At(S, i)))
			represented := a.Have(
				"There is a residue of this integer",
				"∃y:num. y ∈ S.ring(i).carrier ∧ window_congruent(S, i, window_constant(S, i, x), S.lift(i, y))",
				By(available, integral, reduction.At(x)))
			a.Show(
				"The selected residue belongs to the additive group",
				By(
					represented,
					At(WindowResidueDef, S, i, a.Term("window_constant(S, i, x)")),
					WindowGroupDef,
					module_record.AdditiveGroupDef))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			t *Expr[Real],
			S *Expr[WindowSystem[D]],
			K *Expr[FieldOps[Complex]],
			local, host Fact,
		) {
			system := a.Have(
				"The local scale is positive",
				"window_system_on(H, p, S) ∧ &0 < t",
				By(local, LocalLimitSystemDef))
			valid := a.Have(
				"The base and the residue ring are available together",
				"ultra_on(S.filter) ∧ «valid» ∈ S.filter",
				By(system, WindowSystemOnDef))
			cofinal := a.Have(
				"The bases exhaust the number fields",
				"∀E:field_ops(complex). nf_host(E) ⇒ {i:D | E.carrier ⊆ S.base(i).carrier} ∈ S.filter",
				By(local, LocalLimitSystemDef))
			contains := a.Have(
				"In particular they contain K on a large set",
				"«contains» ∈ S.filter",
				By(host, cofinal.At(K)))
			_, realizes := a.Obtain(
				"Fix the place of the local system",
				"∃z:prod(set(complex), site_tensor(complex, num → real) → real). "+
					"    z ∈ price_system(H, t, p) ∧ "+
					"    algebraic_valuation_ring(p, window_place(p, z)) ∧ "+
					"    (∀E:field_ops(complex). "+
					"        nf_host(E) ⇒ "+
					"        place_ideal(window_place(p, z)) ∩ nf_integers(E).carrier = fst(z) ∩ E.carrier) ∧ "+
					"    «agrees»(z) ∈ S.filter",
				By(local, LocalSystemPlace.At(H, p, t, S)))
			laws := ultrafilter.UltraOnDef.At(a.TermAs[Set[Set[D]]]("S.filter"))
			meet := a.Have(
				"Large sets are closed under intersection",
				"∀A B:set(D). A ∈ S.filter ∧ B ∈ S.filter ⇒ A ∩ B ∈ S.filter",
				By(valid, laws))
			both := a.Have(
				"Restrict to valid indices containing K",
				"«valid» ∩ «contains» ∈ S.filter",
				By(valid, contains, meet.At(a.Term("«valid»"), a.Term("«contains»"))))
			common := a.Have(
				"Require the constant valuation formula there as well",
				"«common» ∈ S.filter",
				By(both, realizes, meet.At(a.Term("«valid» ∩ «contains»"), a.Term("«agrees»(z)"))))
			every := a.Have(
				"All host integers reduce on these indices",
				"∀i:D. "+
					"    i ∈ «common» ⇒ "+
					"    ∀x:complex. "+
					"        x ∈ nf_integers(K).carrier ⇒ "+
					"        window_residue(S, i, window_constant(S, i, x)) ∈ window_group(S, i).carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[D]("i")
					here := b.Assume()
					atPlace := b.Have(
						"The common index has exactly the conditions for reduction",
						"nf_host(S.base(i)) ∧ "+
							"window_ring_on(S, i) ∧ "+
							"algebraic_valuation_ring(p, window_place(p, z)) ∧ "+
							"nf_host(K) ∧ "+
							"K.carrier ⊆ S.base(i).carrier ∧ "+
							"&0 < t ∧ "+
							"(∀u:complex. "+
							"    u ∈ S.base(i).carrier ∧ u ≠ &0 ⇒ "+
							"    window_valuation(S, i, window_constant(S, i, u)) = "+
							"    -(t * place_value(p, window_place(p, z), u)))",
						BySets(here, realizes, system, host))
					b.Show(
						"Reduce at the chosen place",
						By(atPlace, At(reduce, p, t, S, i, b.Term("window_place(p, z)"), K)))
				}))
			cover := a.Have(
				"The set of indices admitting the letters contains the intersection",
				"«common» ⊆ «letters»",
				BySets(every))
			upward := a.Have(
				"The filter is upward closed",
				"∀A B:set(D). A ∈ S.filter ∧ A ⊆ B ⇒ B ∈ S.filter",
				By(valid, laws))
			a.Show(
				"The set of indices admitting the letters is large",
				By(common, cover, upward.At(a.Term("«common»"), a.Term("«letters»"))))
		})
	}),
})}
