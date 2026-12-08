package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	fo "github.com/euc-ai/xugo/library/proofs/datatypes/first_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedParameterExpressions encodes an arbitrary finite family of scalar
// parameter polynomials. Its coefficients occupy one block after the free
// coordinates. All variables of the codes lie below the end of that block.
var IndexedParameterExpressions = indexedParameterExpressionsThm{family.Add(registry.ProofEntry{
	Name: "IndexedParameterExpressions",
	Key:  "prop_75a7970bab4fe736",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "params", Text: "{j:num | j < n}"},
		{Name: "all", Text: "λρ:(num → A). ∀j:num. ρ(j) ∈ R.carrier"},
		{Name: "match", Text: "λb:num. λσ:(num → A). λρ:(num → A). ∀j:num. c ≤ j ∧ j < b ⇒ ρ(j) = σ(j)"},
	},
		Binders: "∀R:ring_ops(A). ∀S:set(B). ∀n x c:num. ∀P:(B → (num → num) → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(S)",
			"x + n ≤ c",
			"∀i:B. i ∈ S ⇒ P(i) ∈ polynomial_algebra(R, «params»)",
		},
		Conclusion: "∃b:num. ∃σ:(num → A). ∃K:(B → (num → num) → int). " +
			"    c ≤ b ∧ " +
			"    «all»(σ) ∧ " +
			"    (∀i:B. " +
			"        i ∈ S ⇒ integer_polynomial(K(i)) ∧ integer_polynomial_vars(K(i)) ⊆ {j:num | j < b}) ∧ " +
			"    (∀ρ:(num → A). ∀i:B. " +
			"        «all»(ρ) ∧ «match»(b, σ, ρ) ∧ i ∈ S ⇒ " +
			"        integer_polynomial_eval(R, ρ, K(i)) = " +
			"        polynomial_value(R, P(i), decode_tuple(R, n, x, ρ)))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		S *Expr[Set[B]],
		n, x, c *Expr[Nat],
		P *Expr[Fun[B, Fun[Fun[Nat, Nat], A]]],
		ring, finite, disjoint, over Fact,
	) {
		m := a.TermAs[Nat]("card(S)")
		segment := a.TermAs[Set[Nat]]("{j:num | j < card(S)}")
		size := a.Have(
			"the indexing interval has the size of S",
			"finite({j:num | j < card(S)}) ∧ card({j:num | j < card(S)}) = card(S)",
			By(num_segment.HasSizeBelowStrict.At(m), cardinality.HasSizeDef.At(segment, m)))
		_, _, numbering := a.Obtain2As[Fun[B, Nat], Fun[Nat, B]](
			"number the finite index set",
			"∃f:(B → num). ∃g:(num → B). "+
				"    (∀i:B. i ∈ S ⇒ f(i) ∈ {j:num | j < card(S)} ∧ g(f(i)) = i) ∧ "+
				"    (∀j:num. j ∈ {l:num | l < card(S)} ⇒ g(j) ∈ S ∧ f(g(j)) = j)",
			By(finite, size, cardinality.CardEqMutualInverses.At(S, segment)))
		index := a.Have(
			"the number of an index reads back to it",
			"∀i:B. i ∈ S ⇒ f(i) < card(S) ∧ g(f(i)) = i",
			BySets(numbering))
		family := a.TermAs[Fun[Nat, Fun[Fun[Nat, Nat], A]]]("λj:num. P(g(j))")
		numbered := a.Have(
			"every active number denotes a parameter polynomial",
			"∀j:num. j < card(S) ⇒ P(g(j)) ∈ polynomial_algebra(R, «params»)",
			BySets(numbering, over))
		d, bound := a.ObtainAs[Nat](
			"choose a common degree for the numbered polynomials",
			"∃d:num. ∀j:num. j < card(S) ⇒ polynomial_bound(R, n, d, P(g(j)))",
			By(ring, numbered, CommonDegreeBound.At(R, n, m, family)),
			Named("d"))
		sigma, blocks := a.ObtainAs[Fun[Nat, A]](
			"place the coefficients of each numbered polynomial in its own block from c on",
			"∃σ:(num → A). "+
				"    fo_env_ok(R.carrier, 𝕌, σ) ∧ "+
				"    (∀j:num. j < card(S) ⇒ decode_polynomials(R, n, d, c, σ, j) = P(g(j)))",
			By(ring, comm_ring.ZeroIn.At(R), bound, coefficientBlockRepresentation.At(R, n, d, c, m, family)),
			Named("σ"))
		placed := a.Conjuncts(
			blocks,
			"the fixed assignment has carrier values",
			"each block decodes to its polynomial")
		carrier := a.TermAs[Set[A]]("R.carrier")
		everywhere := a.TermAs[Set[Nat]]("𝕌")
		assigned := a.Have(
			"the fixed assignment has carrier values everywhere",
			"«all»(σ)",
			BySets(placed[0], fo.EnvOKDef.At(carrier, everywhere, sigma)))
		integral := a.Have(
			"every code is an integer polynomial",
			"∀y j:num. integer_polynomial(polynomial_code(n, d, c + j * coefficient_count(n, d), y))",
			Derive(func(v *Argument) {
				y := v.FixAs[Nat]("y")
				v.FixAs[Nat]("j")
				v.Show(
					"a polynomial code is an integer polynomial",
					By(PolynomialCodeSupport.At(n, d, v.TermAs[Nat]("c + j * coefficient_count(n, d)"), y)))
			}))
		evaluates := a.Have(
			"a code evaluates to its numbered polynomial at the free coordinates",
			Statement{
				Binders: "∀y:num. ∀ρ:(num → A). ∀j:num.",
				Hypotheses: []string{
					"«all»(ρ)",
					"«match»(c + card(S) * coefficient_count(n, d), σ, ρ)",
					"j < card(S)",
				},
				Conclusion: "integer_polynomial_eval(R, " +
					"    ρ, " +
					"    polynomial_code(n, d, c + j * coefficient_count(n, d), y)) = " +
					"polynomial_value(R, P(g(j)), decode_tuple(R, n, y, ρ))",
			},
			Derive(func(v *Argument) {
				y := v.FixAs[Nat]("y")
				rho := v.FixAs[Fun[Nat, A]]("ρ")
				j := v.FixAs[Nat]("j")
				given := v.Assume()
				legal := v.Have(
					"ρ is carrier-valued on every set of names",
					"∀U:set(num). fo_env_ok(R.carrier, U, ρ)",
					Simp(Fwd(fo.EnvOKDef)),
					By(given))
				row := v.Have(
					"the block of ρ still decodes to its polynomial",
					"decode_polynomials(R, n, d, c, ρ, j) = P(g(j))",
					By(given, placed[1], DecodePolynomialsCongruence.At(R, n, d, c, m, rho, sigma, j)))
				v.Show(
					"evaluate the integer code in two stages",
					By(
						ring,
						legal,
						row,
						TwoStageEvaluation.At(R, n, d, v.TermAs[Nat]("c + j * coefficient_count(n, d)"), y, rho),
						DecodePolynomialsDef.At(R, n, d, c, rho, j)))
			}))
		laws := []Fact{assigned, integral, evaluates}
		count := a.TermAs[Nat]("coefficient_count(n, d)")
		b := a.TermAs[Nat]("c + card(S) * coefficient_count(n, d)")
		const code = "polynomial_code(n,d,c+f(i)*coefficient_count(n,d),x)"
		K := a.TermAs[Fun[B, IntegerPolynomial]]("λi:B. " + code)
		end := a.Have(
			"the end of the coefficient block follows its beginning",
			"c ≤ c + card(S) * coefficient_count(n, d)",
			ByArith())
		valid := a.Have(
			"the code for every member is well formed and supported below the end",
			"∀i:B. i∈S ⇒ integer_polynomial("+code+") ∧ integer_polynomial_vars("+code+")⊆{j:num|j<c+card(S)*coefficient_count(n,d)}",
			Derive(func(v *Argument) {
				i := v.FixAs[B]("i")
				member := v.Assume()
				j := v.TermAs[Nat]("f(i)")
				start := v.TermAs[Nat]("c + f(i) * coefficient_count(n, d)")
				fits := v.Have(
					"this coefficient block and the free coordinate block lie before the end",
					"c + f(i) * coefficient_count(n, d) + coefficient_count(n, d) ≤ "+
						"c + card(S) * coefficient_count(n, d) ∧ "+
						"x + n ≤ c + card(S) * coefficient_count(n, d)",
					ByArith(
						member,
						index.At(i),
						disjoint,
						end,
						nat_order.LessEqMul2.At(v.TermAs[Nat]("suc(f(i))"), m, count, count)))
				v.Show(
					"bound the support of the individual code",
					By(fits, laws[1].At(x, j), CodeSupportBelow.At(n, d, start, x, b)))
			}))
		values := a.Have(
			"each indexed code evaluates its original polynomial",
			"∀ρ:(num→A). ∀i:B. «all»(ρ) ∧ «match»(c+card(S)*coefficient_count(n,d),σ,ρ) ∧ i∈S ⇒ integer_polynomial_eval(R,ρ,"+code+")=polynomial_value(R,P(i),decode_tuple(R,n,x,ρ))",
			Derive(func(v *Argument) {
				rho := v.FixAs[Fun[Nat, A]]("ρ")
				i := v.FixAs[B]("i")
				input := v.Assume()
				v.Show(
					"use the code at the number of this index",
					By(input, index.At(i), laws[2].At(x, rho, v.TermAs[Nat]("f(i)"))))
			}))
		a.Show(
			"choose the block end, fixed assignment and indexed expressions",
			Witness(b),
			Witness(sigma),
			Witness(K),
			By(end, laws[0], valid, values))
	})})}
