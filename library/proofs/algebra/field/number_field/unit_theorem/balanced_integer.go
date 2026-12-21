// balanced_integer.go — Minkowski's convex body theorem applied to boxes of
// fixed volume stretched along a target in the zero-sum hyperplane.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/registry"
)

// BalancedInteger — for every target t in the weighted zero-sum hyperplane
// there is a nonzero algebraic integer x with |u(x)| ≤ D·exp(t(u)) at every
// place u, for one constant D ≥ 1 of the field. The box of radius D·exp(t(u)) at a
// real place and √D·exp(t(u)) at a complex one has volume
// κ·D^{r₁+r₂}·exp(Σ m_u t(u)) = κ·D^{r₁+r₂}, κ = 2^{r₁}(2π)^{r₂}, whatever the
// target, and D is taken so large that this exceeds 2ⁿ times the covolume of 𝒪:
// Minkowski's convex body theorem puts a nonzero integer in the box.
var BalancedInteger = balancedIntegerThm{family.Add(registry.ProofEntry{
	Name: "BalancedInteger",
	Key:  "prop_d0a305fdfde91e25",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀t:((complex → complex) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * t(u) = &0",
		},
		Conclusion: "&1 ≤ «D» ∧ " +
			"(∃x:complex. " +
			"    x ∈ «O» ∧ x ≠ &0 ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| ≤ «D» * exp(t(u))))",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "kappa", Text: "Π_{u∈nf_arch(K)} COND(nf_mult(u) = 1, real_of_num(2), &2 * π)"},
			{Name: "D", Text: "&1 + nf_volume(K, «O») * &2 ^ nf_degree(K) / «kappa»"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		t *Arrow[Fun[Complex, Complex], Real],
		host, zeroSum Fact,
	) {
		integers := a.TermAs[Set[Complex]]("«O»")
		places := a.TermAs[Set[Fun[Complex, Complex]]]("nf_arch(K)")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		carrier := a.Have(
			"the integer ring of K has the algebraic integers as carrier",
			"nf_integers(K).carrier = «O»",
			By(number_field_places.NfIntegersDef, module_record.RestrictRingDef))
		subring := a.Have(
			"the algebraic integers form a subring of K",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		volume := a.Have(
			"𝒪 is an invertible ideal of itself, of positive covolume",
			"&0 < nf_volume(K, «O»)",
			By(
				host,
				carrier,
				subring,
				fractional_ideal.SubringInvertible.Read(fieldK).At(integers),
				number_field_lattice.VolumeReciprocal.At(K, integers)))

		finite := a.Conjuncts(
			GroupPremises(host, number_field_lattice.ArchPlacesFiniteNonempty.At(K)),
			"there are finitely many places",
			"there is a place",
			"K has positive degree")[0]
		_, _, enumeration := a.Unpack2As[Nat, Fun[Nat, Fun[Complex, Complex]]](
			GroupPremises(host, At(ArchEnumeration, K)), "n", "p")
		chart := a.Conjuncts(
			enumeration,
			"p lists the places",
			"in n > 0 entries",
			"none twice",
			"and the sums over the places run along it")
		count := a.Have(
			"the list has one entry for each place",
			"n = card(nf_arch(K))",
			By(chart[0], NfArchChartDef))
		someplace := a.Have(
			"so there is at least one place",
			"1 ≤ card(nf_arch(K))",
			ByArith(count, chart[1]))

		piPositive := a.Have(
			"π is positive",
			"&0 < π",
			By(real_trigonometry.PiBounds))
		factorsPositive := a.Have(
			"each factor 2 or 2π of κ is positive",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < COND(nf_mult(u) = 1, real_of_num(2), &2 * π)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Complex, Complex]]("u")
				c.Assume()
				c.Cases(c.Term("nf_mult(u) = 1"))
				c.When(
					"2 is positive",
					func(d *Argument, realPlace Fact) {
						d.Show(
							"the factor is 2",
							ByArith(realPlace))
					})
				c.Otherwise(
					"2π is positive",
					func(d *Argument, complexPlace Fact) {
						d.Show(
							"the factor is 2π",
							ByArith(complexPlace, piPositive))
					})
			}))
		weight := a.TermAs[Fun[Fun[Complex, Complex], Real]](
			"λu:(complex → complex). COND(nf_mult(u) = 1, real_of_num(2), &2 * π)")
		kappa := a.Have(
			"so is κ, a finite product of positive factors (the first part of LogProduct)",
			"&0 < «kappa»",
			By(finite, factorsPositive, real_exp_log.LogProduct.At(places, weight)))
		d, dDef := a.LetAs[Real]("d", "«D»")
		atLeastOne := a.Have(
			"d ≥ 1",
			"&1 ≤ d",
			ByArith(
				dDef,
				volume,
				kappa,
				real_pow.PowPos.At(a.TermAs[Real]("&2"), a.TermAs[Nat]("nf_degree(K)"))))
		radius := a.TermAs[Fun[Fun[Complex, Complex], Real]](
			"λu:(complex → complex). COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u))")
		factor := a.Have(
			"each factor of the volume is (2 or 2π)·d·exp(m_u t(u))",
			Statement{
				Binders: "∀u:(complex → complex).",
				Hypotheses: []string{
					"u ∈ nf_arch(K)",
				},
				Conclusion: "COND(nf_mult(u) = 1, " +
					"    &2 * (COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u))), " +
					"    &2 * π * (COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u))) ^ 2) = " +
					"COND(nf_mult(u) = 1, real_of_num(2), &2 * π) * (d * exp(real_of_num(nf_mult(u)) * t(u)))",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Fun[Complex, Complex]]("u")
				c.Assume()
				c.Cases(c.Term("nf_mult(u) = 1"))
				c.When(
					"at a real place, 2·d·exp(t(u))",
					func(e *Argument, realPlace Fact) {
						e.Show(
							"2·(d·e^t) = 2·d·e^{1·t}",
							ByArith(realPlace))
					})
				c.Otherwise(
					"at a complex place, 2π·(√d·exp(t(u)))² = 2π·d·exp(2t(u))",
					func(e *Argument, complexPlace Fact) {
						two := e.Have(
							"a place that is not real counts twice",
							"nf_mult(u) = 2",
							By(complexPlace, number_field_lattice.NfMultDef.At(u)))
						e.Do(two.Rw())
						e.Show(
							"(√d)² = d and exp(2t) = exp(t)²",
							ByArith(
								real_sqrt.SqrtPowTwo.At(d),
								atLeastOne,
								real_exp_log.ExpNatMul.At(e.TermAs[Nat]("2"), t.Apply(u))))
					})
			}))
		stretch := a.TermAs[Fun[Fun[Complex, Complex], Real]](
			"λu:(complex → complex). d * exp(real_of_num(nf_mult(u)) * t(u))")
		boxFactor := a.TermAs[Fun[Fun[Complex, Complex], Real]](
			"λu:(complex → complex). " +
				"    COND(nf_mult(u) = 1, " +
				"        &2 * (COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u))), " +
				"        &2 * π * (COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u))) ^ 2)")
		factored := a.Have(
			"the volume of the box is κ times Π_u d·exp(m_u t(u))",
			"Π_{u∈nf_arch(K)} COND(nf_mult(u) = 1, &2 * (COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u))), &2 * π * (COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u))) ^ 2) = "+
				"«kappa» * Π_{u∈nf_arch(K)} d * exp(real_of_num(nf_mult(u)) * t(u))",
			By(
				finite,
				factor,
				real_product.Congruence.At(places, boxFactor, a.TermAs[Fun[Fun[Complex, Complex], Real]](
					"λu:(complex → complex). "+
						"    COND(nf_mult(u) = 1, real_of_num(2), &2 * π) * (d * exp(real_of_num(nf_mult(u)) * t(u)))")),
				real_product.Pointwise.At(places, weight, stretch)))
		stretched := a.Have(
			"the exponentials multiply to exp(Σ_u m_u t(u)) = 1",
			"Π_{u∈nf_arch(K)} d * exp(real_of_num(nf_mult(u)) * t(u)) = d ^ card(nf_arch(K))",
			ByArith(
				finite,
				zeroSum,
				real_product.Pointwise.At(
					places,
					a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). d"),
					a.TermAs[Fun[Fun[Complex, Complex], Real]](
						"λu:(complex → complex). exp(real_of_num(nf_mult(u)) * t(u))")),
				real_product.ProductConst.At(places, d),
				real_exp_log.ProductExp.At(
					places,
					a.TermAs[Fun[Fun[Complex, Complex], Real]](
						"λu:(complex → complex). real_of_num(nf_mult(u)) * t(u)")),
				real_exp_log.ExpZero))
		large := a.Have(
			"which exceeds 2ⁿ times the covolume of 𝒪, as d ≥ 1 and there is a place",
			"nf_volume(K, «O») * &2 ^ nf_degree(K) < «kappa» * d ^ card(nf_arch(K))",
			ByArith(
				dDef,
				kappa,
				atLeastOne,
				real_pow.PowMonoExp.At(d, a.TermAs[Nat]("1"), a.TermAs[Nat]("card(nf_arch(K))")),
				someplace,
				real_pow.PowOne.At(d)))
		positive := a.Have(
			"the radii are positive",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 < COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u))",
			Derive(func(c *Argument) {
				u := c.FixAs[Fun[Complex, Complex]]("u")
				c.Assume()
				growth := c.Have(
					"exp(t(u)) > 0",
					"&0 < exp(t(u))",
					By(real_exp_log.ExpPositive.At(t.Apply(u))))
				c.Cases(c.Term("nf_mult(u) = 1"))
				c.When(
					"d·exp(t(u)) > 0",
					func(e *Argument, realPlace Fact) {
						e.Show(
							"d ≥ 1",
							ByArith(realPlace, atLeastOne, growth))
					})
				c.Otherwise(
					"√d·exp(t(u)) > 0",
					func(e *Argument, complexPlace Fact) {
						dPositive := e.Have(
							"d > 0",
							"&0 < d",
							ByArith(atLeastOne))
						root := e.Have(
							"√d > 0",
							"&0 < real_sqrt(d)",
							By(dPositive, real_sqrt.SqrtPos.At(d)))
						e.Show(
							"a product of positive reals",
							ByArith(complexPlace, root, growth))
					})
			}))
		x, small := a.ObtainAs[Complex](
			"Minkowski: a nonzero integer in the box",
			"∃x:complex. "+
				"    x ∈ «O» ∧ "+
				"    x ≠ &0 ∧ "+
				"    (∀u:(complex → complex). "+
				"        u ∈ nf_arch(K) ⇒ |u(x)| ≤ COND(nf_mult(u) = 1, d, real_sqrt(d)) * exp(t(u)))",
			By(
				host,
				carrier,
				subring,
				positive,
				factored,
				stretched,
				large,
				fractional_ideal.SubringInvertible.Read(fieldK).At(integers),
				number_field_lattice.ConvexBody.At(K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), radius)))
		rootBound := a.Have(
			"√d ≤ d, as (√d)² = d ≤ d² and both are nonnegative",
			"real_sqrt(d) ≤ d",
			ByArith(
				atLeastOne,
				real_sqrt.SqrtPowTwo.At(d),
				real_sqrt.SqrtNonneg.At(d),
				real_pow.AbsLessEqIffPowTwoLessEq.At(a.TermAs[Real]("real_sqrt(d)"), d)))
		found := a.Have(
			"so the box of radius d·exp(t(u)) holds the nonzero integer x",
			"∃x:complex. x ∈ «O» ∧ x ≠ &0 ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| ≤ d * exp(t(u)))",
			Derive(func(c *Argument) {
				c.Take(x)
				parts := c.Conjuncts(
					small,
					"x is an integer",
					"x is not zero",
					"x lies in the box")
				c.Show(
					"x is a nonzero integer in the larger box",
					ByArith(parts[0], parts[1], parts[2], rootBound, real_exp_log.ExpPositive))
			}))
		a.Show(
			"d ≥ 1, and Minkowski's integer",
			By(atLeastOne, found))
	}),
})}
