package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/registry"
)

// decodedWitnessProjection — a field-valued tuple satisfying a condition on
// its first n entries exists exactly when the formula for that condition
// holds after updating its coordinate block. Pinned entries are preserved.
var decodedWitnessProjection = decodedWitnessProjectionThm{family.Add(registry.ProofEntry{
	Name: "decodedWitnessProjection",
	Key:  "prop_a8759ae714eca446",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "inside", Text: "λv:(num→A). ∀i:num. i<n ⇒ v(i)∈F.carrier"},
		{Name: "pin", Text: "λv:(num→A). ∀e:B. e∈E ⇒ v(h(e))=τ(e)"},
		{Name: "match", Text: "λρ:(num→A). ∀i:num. c≤i ∧ i<b ⇒ ρ(i)=σ(i)"},
		{Name: "update", Text: "λv:(num→A). fo_update_range(η,x,n,v)"},
		{Name: "read", Text: "λρ:(num→A). decode_tuple(field_ring(F),n,x,ρ)"},
	}, Binders: "∀F:field_on(A). " +
		"∀x n c b:num. " +
		"∀σ η:(num→A). " +
		"∀φ:fo_formula((num→num)→int). " +
		"∀H:((num→A)→bool). " +
		"∀E:set(B). " +
		"∀h:(B→num). " +
		"∀τ:(B→A).",
		Hypotheses: []string{"x+n≤c", "fo_env_ok(F.carrier,𝕌,η)", "«match»(η)", "∀e:B. e∈E ⇒ h(e)<n",
			"∀ρ:(num→A). fo_env_ok(F.carrier,𝕌,ρ) ∧ «match»(ρ) ⇒ (ring_formula_eval(F,ρ,φ) ⇔ H(«read»(ρ)))",
			"∀v w:(num→A). " +
				"    fo_env_ok(F.carrier,𝕌,v) ∧ fo_env_ok(F.carrier,𝕌,w) ∧ (∀i:num. i<n ⇒ v(i)=w(i)) ⇒ " +
				"    (H(v) ⇔ H(w))"},
		Conclusion: "(∃v:(num→A). fo_env_ok(F.carrier,𝕌,v) ∧ «pin»(v) ∧ H(v)) ⇔ " +
			"∃v:(num→A). «inside»(v) ∧ «pin»(v) ∧ ring_formula_eval(F,«update»(v),φ)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		x, n, c, b *Expr[Nat],
		σ, η *Arrow[Nat, A],
		φ *Expr[fo.Formula[IntegerPolynomial]],
		H *Arrow[Fun[Nat, A], Bool],
		E *Expr[Set[B]],
		h *Arrow[B, Nat],
		τ *Arrow[B, A],
		apart, base, params, indices, formula, local Fact,
	) {
		type env = Fun[Nat, A]
		R := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
		X := a.TermAs[Set[A]]("F.carrier")
		ff := a.TermAs[FieldOps[A]]("F")
		zero := a.Have(
			"padding a decoded tuple uses a field element",
			"field_ring(F).zero∈F.carrier",
			By(field.RingOn.Read(F), comm_ring.ZeroIn.At(R), field.FieldRingDef.At(ff)))
		decoded := a.Have(
			"decoding the updated block preserves its entries and the private parameters",
			Statement{
				Binders: "∀v:(num → A).",
				Hypotheses: []string{
					"«inside»(v)",
				},
				Conclusion: "fo_env_ok(F.carrier, 𝕌, «read»(«update»(v))) ∧ " +
					"(∀i:num. i < n ⇒ «read»(«update»(v), i) = v(i)) ∧ " +
					"(ring_formula_eval(F, «update»(v), φ) ⇔ H(«read»(«update»(v))))",
			},
			Derive(func(d *Argument) {
				v := d.FixAs[env]("v")
				ok := d.Assume()
				up := d.TermAs[env]("«update»(v)")
				good := d.Have(
					"a legal update preserves field membership",
					"fo_env_ok(F.carrier,𝕌,«update»(v))",
					By(base, ok, fo.UpdateRangeEnvironment.At(X, η, x, n, v)))
				fixed := d.Have(
					"private coordinates are outside the changed block",
					"«match»(«update»(v))",
					Derive(func(z *Argument) {
						i := z.FixAs[Nat]("i")
						private := z.Assume()
						outside := z.Have(
							"the private coordinate follows the updated block",
							"x+n≤i",
							ByArith(private, apart))
						z.Show(
							"use its former value",
							By(Normalized, private, params.At(i), outside, fo.UpdateRangeOutside.At(η, x, n, v, i)))
					}))
				entries := d.Have(
					"each active position reads the corresponding update entry",
					"∀i:num. i<n ⇒ «read»(«update»(v),i)=v(i)",
					Derive(func(z *Argument) {
						z.FixAs[Nat]("i")
						lt := z.Assume()
						address := z.Have(
							"the translated index is in the updated block",
							"x≤x+i ∧ x+i<x+n ∧ x+i-x=i",
							ByArith(lt))
						z.Show(
							"decode the updated address",
							Simp(Fwd(pe.DecodeTupleDef), Fwd(fo.UpdateRangeDef)),
							By(Normalized, lt, address))
					}))
				total := d.Have(
					"the remaining positions decode to zero",
					"fo_env_ok(F.carrier,𝕌,«read»(«update»(v)))",
					Derive(func(z *Argument) {
						z.Do(Simp(Fwd(fo.EnvOKDef)))
						i := z.FixAs[Nat]("i")
						z.Cases(z.Term("i<n"))
						z.When(
							"use the supplied entry",
							func(y *Argument, lt Fact) {
								y.Show(
									"the tuple supplies a field value",
									By(lt, ok.At(i), entries.At(i)))
							})
						z.Otherwise(
							"use zero padding",
							func(y *Argument, out Fact) {
								y.Show(
									"the field contains the padding value",
									By(out, zero, pe.DecodeTupleDef.At(R, n, x, up, i)))
							})
					}))
				d.Show(
					"apply the formula to this updated environment",
					By(total, entries, good, fixed, formula.At(up)))
			}))
		a.Iff()
		a.Forward(
			"install a tuple satisfying the condition",
			func(d *Argument, exists Fact) {
				v, data := d.UnpackAs[env](exists, "v")
				block := d.Have(
					"all active entries lie in the field",
					"«inside»(v)",
					BySets(data, fo.EnvOKDef))
				val := d.TermAs[env]("«read»(«update»(v))")
				same := d.Have(
					"the condition survives zero padding",
					"H(«read»(«update»(v)))",
					By(block, data, decoded.At(v), local.At(val, v)))
				d.Take(v)
				d.Show(
					"the update meets the formula and all pins",
					By(data, block, same, decoded.At(v)))
			})
		a.Backward(
			"read a full tuple out of the bounded witness",
			func(d *Argument, exists Fact) {
				v, data := d.UnpackAs[env](exists, "v")
				val := d.TermAs[env]("«read»(«update»(v))")
				pins := d.Have(
					"all pinned entries lie in the decoded block",
					"«pin»(«read»(«update»(v)))",
					Derive(func(z *Argument) {
						e := z.FixAs[B]("e")
						mem := z.Assume()
						eq := z.Have(
							"decoding reads the specified entry",
							"«read»(«update»(v),h(e))=v(h(e))",
							By(mem, indices.At(e), data, decoded.At(v)))
						z.Show(
							"this is the prescribed value",
							By(mem, eq, data))
					}))
				d.Take(val)
				d.Show(
					"the decoded tuple is field-valued and satisfies the condition",
					By(data, decoded.At(v), pins))
			})
	}),
})}
