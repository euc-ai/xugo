package ring_formula_combinators

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

type scalarParameterVector = Fun[Nat, Fun[Fun[Nat, Nat], A]]

// ParametricBoundedRows compiles a polynomial matrix, target and modulus
// whose univariate coefficients are scalar parameter polynomials. A single
// fixed block works for the entire finite collection of inputs.
var ParametricBoundedRows = parametricBoundedRowsThm{family.Add(registry.ProofEntry{
	Name: "ParametricBoundedRows", Key: "prop_6c2fc7dca865b2f4", Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "P", Text: "polynomial_ring(field_ring(F))"},
		{Name: "B", Text: "polynomial_ring(«parameterRing»(𝕌))"},
		{Name: "at", Text: "λρ:(num→A). λp:(num→(num→num)→A). λj:num. " +
			"    polynomial_value(field_ring(F),p(j),decode_tuple(field_ring(F),n,x,ρ))"},
		{Name: "match", Text: "λb:num. λσ:(num→A). λρ:(num→A). ∀j:num. c≤j ∧ j<b ⇒ ρ(j)=σ(j)"},
		{Name: "short", Text: "λk:num. λp:(num→A). polynomial_over(F.zero,F.carrier,p) ∧ vec⟨k⟩(F.zero,p)"},
		{Name: "bounds", Text: "λD:num. λu:(B→num→A). ∀g:B. g∈G ⇒ «short»(D,u(g))"},
		{Name: "eq", Text: "λρ:(num→A). λu:(B→num→A). λe:C. λv:(num→A). " +
			"    «at»(ρ,w(e))=«P».add( " +
			"        module_sum(«P».add,«P».zero,G,λg:B. «P».mul(u(g),«at»(ρ,T(g,e)))),«P».mul(«at»(ρ,q),v))"},
	}, Binders: "∀F:field_on(A). " +
		"∀n x c:num. " +
		"∀W:set(num→(num→num)→A). " +
		"∀E:set(C). " +
		"∀G:set(B). " +
		"∀T:(B→C→num→(num→num)→A). " +
		"∀w:(C→num→(num→num)→A). " +
		"∀q:(num→(num→num)→A).",
		Hypotheses: []string{
			"x+n≤c",
			"finite(W)",
			"finite(E)",
			"finite(G)",
			"∀p:(num→(num→num)→A). " +
				"    p∈W ⇒ p∈polynomial_ring(polynomial_algebra_ring(field_ring(F),{k:num|k<n})).carrier",
			"q∈W",
			"∀e:C. e∈E ⇒ w(e)∈W",
			"∀g:B. ∀e:C. g∈G ∧ e∈E ⇒ T(g,e)∈W",
		},
		Conclusion: "∃b D:num. ∃σ:(num→A). ∃φ:fo_formula((num→num)→int). " +
			"    c≤b ∧ " +
			"    fo_env_ok(F.carrier,𝕌,σ) ∧ " +
			"    polynomial_formula_wf(φ) ∧ " +
			"    (∀ρ:(num→A). " +
			"        fo_env_ok(F.carrier,𝕌,ρ) ∧ «match»(b,σ,ρ) ⇒ " +
			"        (∀p:(num→(num→num)→A). p∈W ⇒ vec⟨D⟩(F.zero,«at»(ρ,p))) ∧ " +
			"        (ring_formula_eval(F,ρ,φ) ⇔ " +
			"            ∃u:(B→num→A). ∃v:(C→num→A). " +
			"                «bounds»(D,u) ∧ (∀e:C. e∈E ⇒ «short»(suc(D+D),v(e)) ∧ «eq»(ρ,u,e,v(e)))))"}, func(
		a *Argument,
		F field.FieldFact[on.F],
		n, x, c *Expr[Nat],
		W *Expr[Set[scalarParameterVector]],
		E *Expr[Set[C]],
		G *Expr[Set[B]],
		T *Arrow2[B, C, scalarParameterVector],
		w *Arrow[C, scalarParameterVector],
		q *Expr[scalarParameterVector],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the fixed parameters follow the free slots",
			"the input vectors are finite in number",
			"the row indices are finite",
			"the column indices are finite",
			"the inputs are polynomials over the scalar parameter polynomials",
			"the modulus belongs to the family",
			"the targets belong to the family",
			"the matrix entries belong to the family")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(F)")
		FF := a.TermAs[field.FieldOps[A]]("F")
		r := a.TermAs[Nat]("card(E)")
		rangeSet := a.TermAs[Set[Nat]]("{i:num|i<card(E)}")
		size := a.Have(
			"the numeric row set has the size of E",
			"finite({i:num|i<card(E)}) ∧ card({i:num|i<card(E)})=card(E)",
			By(num_segment.HasSizeBelowStrict.At(r), cardinality.HasSizeDef.At(rangeSet, r)))
		rank, f, index := a.Obtain2As[Fun[C, Nat], Fun[Nat, C]](
			"number the row set",
			"∃h:(C→num). ∃f:(num→C). "+
				"    (∀e:C. e∈E ⇒ h(e)∈{i:num|i<card(E)} ∧ f(h(e))=e) ∧ "+
				"    (∀i:num. i∈{j:num|j<card(E)} ⇒ f(i)∈E ∧ h(f(i))=i)",
			By(h[2], size, cardinality.CardEqMutualInverses.At(E, rangeSet)))
		numbering := a.Have(
			"the numbering visits each row and provides an index for its recovery",
			"(∀i:num. i<card(E) ⇒ f(i)∈E) ∧ (∀e:C. e∈E ⇒ h(e)<card(E) ∧ f(h(e))=e)",
			BySets(index))
		id := a.TermAs[Fun[scalarParameterVector, scalarParameterVector]]("λp:(num→(num→num)→A). p")
		b, D, sigma, _, coded := a.Obtain4As[Nat, Nat, Fun[Nat, A], Fun[scalarParameterVector, coefficientExpression]](
			"encode every matrix, target and modulus coefficient with one fixed assignment",
			"∃b D:num. ∃σ:(num→A). ∃K:((num→(num→num)→A)→num→(num→num)→int). "+
				"    c≤b ∧ "+
				"    (∀j:num. σ(j)∈F.carrier) ∧ "+
				"    (∀p:(num→(num→num)→A). p∈W ⇒ K(p)∈«B».carrier) ∧ "+
				"    (∀ρ τ:(num→A). ∀p:(num→(num→num)→A). "+
				"        (∀j:num. j<b ⇒ ρ(j)=τ(j)) ∧ p∈W ⇒ "+
				"        «specialized»(field_ring(F),ρ,K(p))=«specialized»(field_ring(F),τ,K(p))) ∧ "+
				"    (∀ρ:(num→A). ∀p:(num→(num→num)→A). "+
				"        (∀j:num. ρ(j)∈F.carrier) ∧ «match»(b,σ,ρ) ∧ p∈W ⇒ "+
				"        «specialized»(field_ring(F),ρ,K(p))=«at»(ρ,p) ∧ vec⟨D⟩(F.zero,«at»(ρ,p)))",
			By(
				field.RingOn.Read(F),
				h[0],
				h[1],
				h[4],
				At(pe.ParameterPolynomialVectors, R, W, n, x, c, id),
				field.FieldRingDef.At(FF)))
		code := a.Conjuncts(
			coded,
			"the fixed block follows its origin",
			"the fixed assignment lies in the field",
			"the encoded vectors are symbolic polynomials",
			"they depend only on earlier slots",
			"their field specializations give the original bounded vectors")
		const WT = "λi:num. K(w(f(i)))"
		const TT = "λg:B. λi:num. K(T(g,f(i)))"
		wt := a.TermAs[Fun[Nat, coefficientExpression]](WT)
		tt := a.TermAs[Fun[B, Fun[Nat, coefficientExpression]]](TT)
		qs := a.TermAs[coefficientExpression]("K(q)")
		inputs := a.Have(
			"all entries indexed by the numeric rows are encoded polynomials",
			"K(q)∈«B».carrier ∧ "+
				"(∀i:num. i<card(E) ⇒ K(w(f(i)))∈«B».carrier) ∧ "+
				"(∀g:B. ∀i:num. g∈G ∧ i<card(E) ⇒ K(T(g,f(i)))∈«B».carrier)",
			By(code[2], numbering, h[5], h[6], h[7]))
		const N = "card(set_cross(G,{j:num|j<D}))+card(set_cross({i:num|i<card(E)},{j:num|j<suc(D+D)}))"
		const env = "fo_update_range(ρ,b," + N + ",y)"
		before := a.Have(
			"updating coefficient witnesses leaves every encoded input unchanged",
			"∀ρ y:(num→A). ∀p:(num→(num→num)→A). p∈W ⇒ «specialized»(field_ring(F),"+env+",K(p))=«specialized»(field_ring(F),ρ,K(p))",
			Derive(func(z *Argument) {
				rho := z.FixAs[Fun[Nat, A]]("ρ")
				y := z.FixAs[Fun[Nat, A]]("y")
				p := z.FixAs[scalarParameterVector]("p")
				member := z.Assume()
				agree := z.Have(
					"names before b are outside the existential witness block",
					"∀j:num. j<b ⇒ "+env+"(j)=ρ(j)",
					z.ForEach(
						func(j *Expr[Nat]) Action { return By(fo.UpdateRangeOutside.At(rho, b, z.TermAs[Nat](N), y, j)) }))
				z.Show(
					"use agreement on the encoded input support",
					By(agree, member, code[3].At(z.TermAs[Fun[Nat, A]](env), rho, p)))
			}))
		const terms = "λg:B. «P».mul(u(g),«specialized»(field_ring(F),ρ,K(T(g,f(i)))))"
		const eq = "«specialized»(field_ring(F),ρ,K(w(f(i))))=«P».add(module_sum(«P».add,«P».zero,G," + terms + "),«P».mul(«specialized»(field_ring(F),ρ,K(q)),v(i)))"
		fres := a.Have(
			"the witness block preserves the target, modulus and matrix",
			"∀ρ y:(num→A). «specialized»(field_ring(F),"+env+",K(q))=«specialized»(field_ring(F),ρ,K(q)) ∧ (∀i:num. i<card(E) ⇒ «specialized»(field_ring(F),"+env+",K(w(f(i))))=«specialized»(field_ring(F),ρ,K(w(f(i))))) ∧ (∀g:B. ∀i:num. g∈G ∧ i<card(E) ⇒ «specialized»(field_ring(F),"+env+",K(T(g,f(i))))=«specialized»(field_ring(F),ρ,K(T(g,f(i)))))",
			Derive(func(z *Argument) {
				rho := z.FixAs[Fun[Nat, A]]("ρ")
				y := z.FixAs[Fun[Nat, A]]("y")
				z.Show(
					"apply input invariance to every entry",
					By(before.At(rho, y), h[5], h[6], h[7], numbering))
			}))
		const boundPoly = "(∀g:B. g∈G ⇒ «short»(D,u(g))) ∧ (∀i:num. i<card(E) ⇒ «short»(suc(D+D),v(i)))"
		const symbolic = "∃u:(B→num→A). ∃v:(num→num→A). " + boundPoly + " ∧ (∀i:num. i<card(E) ⇒ " + eq + ")"
		phi, compiled := a.ObtainAs[fo.Formula[IntegerPolynomial]](
			"compile the encoded inputs and the bounded unknowns into a field formula",
			"∃φ:fo_formula((num→num)→int). polynomial_formula_wf(φ) ∧ (∀ρ:(num→A). fo_env_ok(F.carrier,𝕌,ρ) ⇒ (ring_formula_eval(F,ρ,φ) ⇔ "+symbolic+"))",
			By(
				F,
				h[3],
				inputs,
				fres,
				At(boundedPolynomialRowFormula, FF, b, r, G, D, a.TermAs[Nat]("suc(D+D)"), tt, wt, qs)))
		const original = "∃u:(B→num→A). ∃v:(C→num→A). «bounds»(D,u) " +
			"∧ (∀e:C. e∈E ⇒ «short»(suc(D+D),v(e)) ∧ «eq»(ρ,u,e,v(e)))"
		const numeric = "∃u:(B→num→A). ∃v:(num→num→A). «bounds»(D,u) ∧ " +
			"(∀i:num. i<card(E) ⇒ «short»(suc(D+D),v(i)) ∧ «eq»(ρ,u,f(i),v(i)))"
		semantic := a.Have(
			"at the prescribed fixed assignment the compiled formula tests the original rows",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"fo_env_ok(F.carrier, 𝕌, ρ)",
					"«match»(b, σ, ρ)",
				},
				Conclusion: "(∀p:(num → (num → num) → A). p ∈ W ⇒ vec⟨D⟩(F.zero, «at»(ρ, p))) ∧ " +
					"(ring_formula_eval(F, ρ, φ) ⇔ " +
					"    ∃u:(B → num → A). ∃v:(C → num → A). " +
					"        «bounds»(D, u) ∧ (∀e:C. e ∈ E ⇒ «short»(suc(D + D), v(e)) ∧ «eq»(ρ, u, e, v(e))))",
			},
			Derive(func(z *Argument) {
				rho := z.FixAs[Fun[Nat, A]]("ρ")
				given := z.Assume()
				values := z.Have(
					"the outer assignment takes field values",
					"∀j:num. ρ(j)∈F.carrier",
					BySets(given, fo.EnvOKDef))
				span := z.Have(
					"each encoded input specializes to its given polynomial",
					Statement{
						Binders: "∀p:(num → (num → num) → A).",
						Hypotheses: []string{
							"p ∈ W",
						},
						Conclusion: "«specialized»(field_ring(F), ρ, K(p)) = «at»(ρ, p) ∧ vec⟨D⟩(F.zero, «at»(ρ, p))",
					},
					z.ForEach(func(p *Expr[scalarParameterVector]) Action {
						return By(given, values, code[4].At(rho, p))
					}))
				pred := z.TermAs[Fun[Fun[B, Fun[Nat, A]], Fun[C, Fun[Fun[Nat, A], Bool]]]](
					"λu:(B→num→A). λe:C. λv:(num→A). «short»(suc(D+D),v) ∧ «eq»(ρ,u,e,v)")
				reindex := z.Have(
					"the true equations admit bounded witnesses on the original and numeric rows simultaneously",
					"("+original+") ⇔ ("+numeric+")",
					By(
						numbering,
						At(
							reindexWitnessRows,
							E,
							r,
							f,
							rank,
							z.TermAs[Fun[Fun[B, Fun[Nat, A]], Bool]]("«bounds»(D)"),
							pred)))
				rows := z.Have(
					"for fixed witnesses each numerical row agrees with its specialized symbolic equation",
					"∀u:(B→num→A). ∀v:(num→num→A). ∀i:num. i<card(E) ⇒ (("+eq+") ⇔ «eq»(ρ,u,f(i),v(i)))",
					Derive(func(k *Argument) {
						k.FixAs[Fun[B, Fun[Nat, A]]]("u")
						k.FixAs[Fun[Nat, Fun[Nat, A]]]("v")
						k.FixAs[Nat]("i")
						active := k.Assume()
						e := k.TermAs[C]("f(i)")
						const actual = "λg:B. «P».mul(u(g),«at»(ρ,T(g,f(i))))"
						equal := k.Have(
							"specializing the matrix gives the same column summands",
							"∀g:B. g∈G ⇒ ("+terms+")(g)=("+actual+")(g)",
							Derive(func(d *Argument) {
								g := d.FixAs[B]("g")
								in := d.Assume()
								d.Show(
									"the encoded matrix entry has its assigned value",
									By(in, active, numbering, h[7].At(g, e), span.At(d.TermAs[scalarParameterVector]("T(g,f(i))"))))
							}))
						sum := k.Have(
							"the two column sums agree",
							"module_sum(«P».add,«P».zero,G,"+terms+")=module_sum(«P».add,«P».zero,G,"+actual+")",
							By(
								equal,
								finite_sum.ModuleSumCongruence.At(
									k.TermAs[Op[Fun[Nat, A]]]("«P».add"),
									k.TermAs[Fun[Nat, A]]("«P».zero"),
									G,
									k.TermAs[Fun[B, Fun[Nat, A]]](terms),
									k.TermAs[Fun[B, Fun[Nat, A]]](actual))))
						k.Show(
							"replace the modulus and target by their values",
							By(
								sum,
								active,
								numbering,
								h[5],
								h[6].At(e),
								span.At(q),
								span.At(k.TermAs[scalarParameterVector]("w(f(i))"))))
					}))
				equiv := z.Have(
					"the encoded and actual numerical equations have the same bounded solutions",
					"("+symbolic+") ⇔ ("+numeric+")",
					Derive(func(k *Argument) {
						k.Iff()
						k.Forward(
							"use the same weights and residuals after specialization",
							func(d *Argument, sol Fact) {
								u, v, bounds := d.Unpack2As[Fun[B, Fun[Nat, A]], Fun[Nat, Fun[Nat, A]]](sol, "u", "v")
								parts := d.Conjuncts(
									bounds,
									"the column weights are bounded",
									"the residual witnesses are bounded",
									"the encoded equations hold")
								right := d.Have(
									"the actual equations and bounds hold at every numeric row",
									"∀i:num. i<card(E) ⇒ «short»(suc(D+D),v(i)) ∧ «eq»(ρ,u,f(i),v(i))",
									d.ForEach(func(i *Expr[Nat]) Action {
										return By(parts[1].At(i), parts[2].At(i), rows.At(u, v, i))
									}))
								d.Show(
									"retain both polynomial vectors",
									Witness(u),
									Witness(v),
									By(parts[0], right))
							})
						k.Backward(
							"use the actual witnesses in the encoded equations",
							func(d *Argument, sol Fact) {
								u, v, bounds := d.Unpack2As[Fun[B, Fun[Nat, A]], Fun[Nat, Fun[Nat, A]]](sol, "u", "v")
								parts := d.Conjuncts(
									bounds,
									"the column coefficients stay bounded",
									"the residuals and equations satisfy the row tests")
								all := d.Have(
									"each encoded equation holds",
									"∀i:num. i<card(E) ⇒ "+eq,
									d.ForEach(func(i *Expr[Nat]) Action { return By(parts[1].At(i), rows.At(u, v, i)) }))
								d.Show(
									"retain the numeric witnesses",
									Witness(u),
									Witness(v),
									By(parts[0], parts[1], all))
							})
					}))
				z.Show(
					"combine coefficient bounds, the formula and the row numbering",
					By(given, span, equiv, reindex, compiled))
			}))
		fixed := a.Have(
			"the fixed assignment is a field-valued environment",
			"fo_env_ok(F.carrier,𝕌,σ)",
			BySets(code[1], fo.EnvOKDef))
		a.Show(
			"return the fixed assignment, the uniform degree bound and the formula",
			Witness(b),
			Witness(D),
			Witness(sigma),
			Witness(phi),
			By(code[0], fixed, compiled, semantic))
	})})}

// reindexWitnessRows — a system with a shared witness and one auxiliary
// witness per row is unchanged when its rows are enumerated by an initial
// segment. A right inverse on the row set suffices in the reverse direction.
var reindexWitnessRows = reindexWitnessRowsThm{family.Add(registry.ProofEntry{
	Name: "reindexWitnessRows",
	Key:  "prop_eb2be9ad02607a0",
	Build: family.Theorem(Statement{
		Binders: "∀E:set(C). " +
			"∀r:num. " +
			"∀f:(num → C). " +
			"∀rank:(C → num). " +
			"∀U:(B → bool). " +
			"∀P:(B → C → A → bool).",
		Hypotheses: []string{"∀j:num. j<r ⇒ f(j) ∈ E", "∀e:C. e ∈ E ⇒ rank(e)<r ∧ f(rank(e))=e"},
		Conclusion: "(∃u:B. ∃v:(C → A). U(u) ∧ (∀e:C. e ∈ E ⇒ P(u,e,v(e)))) ⇔ " +
			"(∃u:B. ∃v:(num → A). U(u) ∧ (∀j:num. j<r ⇒ P(u,f(j),v(j))))",
	}, func(
		a *Argument,
		E *Expr[Set[C]],
		r *Expr[Nat],
		f *Arrow[Nat, C],
		rank *Arrow[C, Nat],
		U *Arrow[B, Bool],
		P *Arrow[B, Fun[C, Fun[A, Bool]]],
		lands, section Fact,
	) {
		a.Iff()
		a.Forward(
			"read each row witness along the enumeration",
			func(b *Argument, ex Fact) {
				u, _, data := b.Unpack2As[B, Fun[C, A]](ex, "u", "v")
				props := b.Conjuncts(
					data,
					"the shared witness is allowed",
					"each row has its required witness")
				b.Take(u)
				b.Take(b.TermAs[Fun[Nat, A]]("λj:num. v(f(j))"))
				rows := b.Have(
					"the witness for the enumerated row proves its relation",
					"∀j:num. j<r ⇒ P(u,f(j),v(f(j)))",
					b.ForEach(func(j *Expr[Nat]) Action { return By(lands.At(j), props[1].At(f.Apply(j))) }))
				b.Show(
					"the shared witness and the reindexed rows solve the numbered system",
					By(props[0], rows))
			})
		a.Backward(
			"read one numbered witness at the chosen rank of each row",
			func(b *Argument, ex Fact) {
				u, _, data := b.Unpack2As[B, Fun[Nat, A]](ex, "u", "v")
				props := b.Conjuncts(
					data,
					"the shared witness is allowed",
					"all numbered rows have witnesses")
				b.Take(u)
				b.Take(b.TermAs[Fun[C, A]]("λe:C. v(rank(e))"))
				rows := b.Have(
					"the rank of each row refers to that row itself",
					"∀e:C. e ∈ E ⇒ P(u,e,v(rank(e)))",
					b.ForEach(func(e *Expr[C]) Action { return By(section.At(e), props[1].At(rank.Apply(e))) }))
				b.Show(
					"these witnesses solve the original system on its row set",
					By(props[0], rows))
			})
	}),
})}
