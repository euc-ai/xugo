package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_formula"
	"github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// polynomialWitnessSlots represents a polynomial of bounded length by field
// variables in a quantified block. Its coefficients past the bound are zero.
var polynomialWitnessSlots = polynomialWitnessSlotsThm{family.Add(registry.ProofEntry{
	Name: "polynomialWitnessSlots", Key: "prop_502508590059bd24", Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "symbol", Text: "λj:num. " +
				"    COND(j<d,polynomial_algebra_var(int_ring,s+a(j)),«parameterRing»(𝕌).zero)"},
			{Name: "read", Text: "λx:(num→A). λj:num. COND(j<d,x(a(j)),F.zero)"},
		},
			Binders:    "∀F:field_on(A). ∀s n d:num. ∀a:(num→num).",
			Hypotheses: []string{"∀j:num. j<d ⇒ a(j)<n"},
			Conclusion: "«symbol»∈polynomial_ring(«parameterRing»(𝕌)).carrier ∧ " +
				"(∀ρ x:(num→A). " +
				"    (∀l:num. l<n ⇒ x(l)∈F.carrier) ⇒ " +
				"    «specialized»(field_ring(F),fo_update_range(ρ,s,n,x),«symbol»)=«read»(x) ∧ " +
				"    polynomial_over(F.zero,F.carrier,«read»(x)) ∧ " +
				"    vec⟨d⟩(F.zero,«read»(x)))",
		}, func(
			arg *Argument,
			F field.FieldFact[on.F],
			s, n, d *Expr[Nat],
			a *Arrow[Nat, Nat],
			slots Fact,
		) {
			Z := arg.TermAs[module_record.RingOps[IntegerPolynomial]]("«parameterRing»(𝕌)")
			R := arg.TermAs[module_record.RingOps[A]]("field_ring(F)")
			FF := arg.TermAs[field.FieldOps[A]]("F")
			univ := arg.TermAs[Set[Nat]]("𝕌")
			integers := arg.TermAs[module_record.RingOps[Int]]("int_ring")
			zz := arg.TermAs[IntegerPolynomial]("«parameterRing»(𝕌).zero")
			zc := arg.TermAs[Set[IntegerPolynomial]]("«parameterRing»(𝕌).carrier")
			sym := arg.TermAs[Fun[Nat, IntegerPolynomial]]("«symbol»")
			Zring := polynomial_formula.ParameterRingCommutative.At(univ)
			varIn := arg.Have(
				"every variable of the quantified block is a symbolic coefficient",
				"∀j:num. polynomial_algebra_var(int_ring,s+a(j))∈«parameterRing»(𝕌).carrier",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Show(
						"a slot is one of the variables over the integers",
						BySets(
							int_real_lift.CommRingOn,
							polynomial_algebra.PolynomialAlgebraVarIn.At(integers, univ, b.TermAs[Nat]("s+a(j)"))))
				}))
			values := arg.Have(
				"every coefficient is either a polynomial variable or zero",
				"∀j:num. «symbol»(j)∈«parameterRing»(𝕌).carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.Term("j<d"))
					b.When(
						"use the variable attached to this coefficient",
						func(c *Argument, inside Fact) {
							c.Show(
								"a variable is a coefficient expression",
								By(inside, varIn.At(j)))
						})
					b.Otherwise(
						"pad by the zero expression",
						func(c *Argument, out Fact) {
							c.Show(
								"zero belongs to the coefficient ring",
								By(out, Zring, comm_ring.ZeroIn.At(Z)))
						})
				}))
			tail := arg.Have(
				"the symbolic coefficients vanish from the cutoff onward",
				"∀j:num. d≤j ⇒ «symbol»(j)=«parameterRing»(𝕌).zero",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					out := b.Assume()
					less := b.Have(
						"the cutoff excludes this index",
						"¬(j<d)",
						ByArith(out))
					b.Show(
						"use the padded branch",
						By(less))
				}))
			vec := arg.Have(
				"the symbolic sequence has the requested length",
				"vec⟨d⟩(«parameterRing»(𝕌).zero,«symbol»)",
				By(tail, vec_space.VecDef.AsFact().At(zz, d, sym)))
			symbolic := arg.Have(
				"the symbolic coefficient sequence is a polynomial",
				"«symbol»∈polynomial_ring(«parameterRing»(𝕌)).carrier",
				BySets(
					values,
					vec,
					polynomial.PolynomialOverDef.At(zz, zc, sym),
					polynomial.PolynomialRingDef.At(Z)))
			semantic := arg.Have(
				"specialization reads the polynomial and its zero padding",
				Statement{
					Binders: "∀ρ x:(num → A).",
					Hypotheses: []string{
						"∀l:num. l < n ⇒ x(l) ∈ F.carrier",
					},
					Conclusion: "«specialized»(field_ring(F),fo_update_range(ρ, s, n, x), «symbol») = «read»(x) ∧ " +
						"polynomial_over(F.zero, F.carrier, «read»(x)) ∧ " +
						"vec⟨d⟩(F.zero, «read»(x))",
				},
				Derive(func(b *Argument) {
					rho := b.FixAs[Fun[Nat, A]]("ρ")
					x := b.FixAs[Fun[Nat, A]]("x")
					good := b.Assume()
					env := b.TermAs[Fun[Nat, A]]("fo_update_range(ρ,s,n,x)")
					read := b.TermAs[Fun[Nat, A]]("«read»(x)")
					fz := b.TermAs[A]("F.zero")
					fc := b.TermAs[Set[A]]("F.carrier")
					fieldZero := b.Have(
						"zero lies in the field",
						"F.zero∈F.carrier",
						By(field.RingOn.Read(F), comm_ring.ZeroIn.At(R), field.FieldRingDef.At(FF)))
					zero := b.Have(
						"the zero expression evaluates to the field zero",
						"integer_polynomial_eval(field_ring(F),fo_update_range(ρ,s,n,x),«parameterRing»(𝕌).zero)=F.zero",
						By(
							polynomial_formula.ZeroPolynomialValue.At(R, env),
							polynomial_formula.IntegerPolynomialRingOperations,
							module_record.RestrictRingDef,
							field.FieldRingDef.At(FF)))
					point := b.Have(
						"reading the symbolic variable agrees with reading its assigned coefficient",
						"∀j:num. «specialized»(field_ring(F),fo_update_range(ρ,s,n,x),«symbol»,j)=«read»(x,j)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Cases(c.Term("j<d"))
							c.When(
								"read the chosen slot below the bound",
								func(z *Argument, inside Fact) {
									ix := z.TermAs[Nat]("a(j)")
									slot := z.TermAs[Nat]("s+a(j)")
									bounds := z.Have(
										"the variable lies in the consecutive quantified block",
										"s≤s+a(j) ∧ s+a(j)<s+n ∧ (s+a(j))-s=a(j)",
										ByArith(inside, slots.At(j)))
									at := z.Have(
										"the updated environment has the specified value at this variable",
										"fo_update_range(ρ,s,n,x,s+a(j))=x(a(j))",
										By(bounds, first_order.UpdateRangeDef.At(rho, s, n, x, slot)))
									in := z.Have(
										"the value of this variable is in the coefficient field",
										"fo_update_range(ρ,s,n,x,s+a(j))∈field_ring(F).carrier",
										By(inside, slots.At(j), good.At(ix), at, field.FieldRingDef.At(FF)))
									z.Show(
										"variable evaluation reads this field element",
										By(inside, at, in, polynomial_formula.VariableValue.Read(field.RingOn.Read(F)).At(env, slot)))
								})
							c.Otherwise(
								"use the padding beyond the bound",
								func(z *Argument, out Fact) {
									z.Show(
										"the zero expression evaluates to zero",
										By(out, zero))
								})
						}))
					bounded := b.Have(
						"the read polynomial vanishes above its bound",
						"vec⟨d⟩(F.zero,«read»(x))",
						Derive(func(c *Argument) {
							vanishes := c.Have(
								"each coefficient beyond the bound is zero",
								"∀j:num. d≤j ⇒ «read»(x,j)=F.zero",
								Derive(func(z *Argument) {
									z.FixAs[Nat]("j")
									past := z.Assume()
									out := z.Have(
										"the index is outside the coefficient block",
										"¬(j<d)",
										ByArith(past))
									z.Show(
										"read the padding",
										By(out))
								}))
							c.Show(
								"use the coordinate definition of a bounded vector",
								By(vanishes, vec_space.VecDef.AsFact().At(fz, d, read)))
						}))
					fieldValues := b.Have(
						"all read coefficients are in the field",
						"∀j:num. «read»(x,j)∈F.carrier",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Cases(c.Term("j<d"))
							c.When(
								"read a carrier-valued slot",
								func(z *Argument, inside Fact) {
									z.Show(
										"the index lies in the block",
										By(inside, slots.At(j), good.At(z.TermAs[Nat]("a(j)"))))
								})
							c.Otherwise(
								"read a zero coefficient",
								func(z *Argument, out Fact) {
									z.Show(
										"zero is in the field",
										By(out, fieldZero))
								})
						}))
					eq := b.Have(
						"the two coefficient functions coincide",
						"«specialized»(field_ring(F),fo_update_range(ρ,s,n,x),«symbol»)=«read»(x)",
						Funext(),
						By(point))
					b.Show(
						"assemble the coefficient equality and polynomial bounds",
						By(eq, fieldValues, bounded, polynomial.PolynomialOverDef.At(fz, fc, read)))
				}))
			arg.Show(
				"use the polynomial of the selected variables",
				By(symbolic, semantic))
		}),
})}
