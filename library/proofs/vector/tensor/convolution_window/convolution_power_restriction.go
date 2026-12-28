package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_convolution"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/weak_compositions"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerRestriction — the restriction of a stage at one site
// through the integral power correction: the tensors X(e) and Y(e) over the
// field K agree in their labels away from the site s, where X carries the
// label table L; every coefficient of X at a word y is a common scalar β
// times the power of the correction factor γ at the gain of the powers P of
// the label at s times the column of power query entries of the scaled
// inputs; and relabelling the word at s by the packing φ of a residual
// exponent h and a word of the row gives the coefficient of Y as β times
// the monomials of the word times the column of entries of the zero lift.
// The rows of the restriction are indexed by the residual exponents and the
// words of their rows, weighted by the table of the power correction at the
// pair (P, h): the zero lift kills every row whose exponent differs from the
// one read off the word, and on the matching rows the power correction
// gives the coefficient of X as the weighted sum of the coefficients of Y.
var PowerRestriction = powerRestrictionThm{family.Add(registry.ProofEntry{
	Name: "PowerRestriction",
	Key:  "prop_84b6ec20926d1850",
	Build: family.Sections(Statement{
		Binders: "∀k B:num. " +
			"∀K:field_ops(rational_function(complex)). " +
			"∀ν:(rational_function(complex) → real). " +
			"∀u γ η:rational_function(complex). " +
			"∀S:set(num → real). " +
			"∀s:(num → real). " +
			"∀E L H:set(num → num). " +
			"∀X Y:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀P:((num → num) → num → num). " +
			"∀φ:((num → num) → (num → num) → prod(num → num, num → num) → num → num).",
		Hypotheses: []string{
			"power_correction(k, B)",
			"integral_valued(K, ν, γ)",
			"u ∈ K.carrier",
			"η ∈ K.carrier",
			"s ∈ S",
			"finite(L)",
			"finite(H)",
			"∀v:(num → num). v ∈ L ⇒ fun_support(0, P(v)) ⊆ {i:num | i < 2 * k}",
			"∀q:(num → num). q ∈ H ⇒ fun_support(0, q) ⊆ {i:num | i < 2 * k}",
			"∀e:(num → num). " +
				"    e ∈ E ⇒ " +
				"    site_tensor_on(field_ring(K), S, X(e)) ∧ " +
				"    site_tensor_on(field_ring(K), S, Y(e)) ∧ " +
				"    (∀t:(num → real). X(e).labels(t) = COND(t = s, L, Y(e).labels(t)))",
			"∀e v h:(num → num). ∀z:prod(num → num, num → num). " +
				"    e ∈ E ∧ v ∈ L ∧ h ∈ H ∧ z ∈ conv_words(k, B, P(v), h) ⇒ φ(v, h, z) ∈ Y(e).labels(s)",
			"∀e:(num → num). ∀y:((num → real) → num → num). " +
				"    e ∈ E ∧ y ∈ «coordinates»(e) ⇒ " +
				"    ∃q:(num → num). ∃c w:(num → rational_function(complex)). ∃β:rational_function(complex). " +
				"        q ∈ H ∧ " +
				"        β ∈ K.carrier ∧ " +
				"        (∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier) ∧ " +
				"        (∀j:num. " +
				"            j < 2 * k - 1 ⇒ " +
				"            w(j) = " +
				"            K.mul(module_sum(K.add, " +
				"                    K.zero, " +
				"                    conv_diag(k, j), " +
				"                    λi:num. K.mul(K.mul(u, c(i)), K.mul(u, c(k + (j - i))))), " +
				"                γ)) ∧ " +
				"        X(e).coeff(y) = " +
				"        K.mul(β, " +
				"            K.mul(monoid_pow(K.mul, K.one, γ, conv_gain(k, B, P(y(s)))), " +
				"                module_sum(K.mul, " +
				"                    K.one, " +
				"                    {i:num | i < 2 * k}, " +
				"                    λi:num. power_query_entry(K, u, η, c(i), P(y(s), i), q(i))))) ∧ " +
				"        (∀h:(num → num). ∀z:prod(num → num, num → num). " +
				"            h ∈ H ∧ " +
				"            (∀i:num. i < 2 * k ⇒ h(i) ≤ P(y(s), i)) ∧ " +
				"            z ∈ conv_words(k, B, P(y(s)), h) ⇒ " +
				"            Y(e).coeff(λt:(num → real). COND(t = s, φ(y(s), h, z), y(t))) = " +
				"            K.mul(β, " +
				"                K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), " +
				"                        monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), " +
				"                    module_sum(K.mul, " +
				"                        K.one, " +
				"                        {i:num | i < 2 * k}, " +
				"                        λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, h(i), q(i))))))",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, X, Y)",
		Abbrev: Abbrev{
			// The words a coordinate of X(e) ranges over: a label of X(e) at each site.
			{Name: "coordinates", Text: "λe:(num → num). " +
				"    indexed_functions(S, λt:(num → real). λr:num. 0, X(e).labels)"},
			// The row of the exponents d written out, as the proof reads it: the
			// gain of d, and the words of its weak compositions and residual
			// monomials.
			{Name: "firstDegree", Text: "λf:(num → num). Σ_{i<k} f(i)"},
			{Name: "secondDegree", Text: "λf:(num → num). Σ_{i<k} f(k + i)"},
			{Name: "extract", Text: "λp:(num → num). nat_min(«firstDegree»(p), «secondDegree»(p)) - B"},
			{Name: "difference", Text: "λp:(num → num). λh:(num → num). λi:num. p(i) - h(i)"},
			{Name: "degrees", Text: "λd:(num → num). " +
				"    set_cross(weak_compositions(2 * k - 1, «extract»(d)), " +
				"        {μ:num → num | " +
				"            μ ∈ monomials({i:num | i < 2 * k}) ∧ " +
				"            «firstDegree»(μ) = «firstDegree»(d) - «extract»(d) ∧ " +
				"            «secondDegree»(μ) = «secondDegree»(d) - «extract»(d)})"},
			// The words of the power correction at the exponents (p, q), as
			// the proof reads the correction.
			{Name: "powerSlice", Text: "λp:(num → num). λq:(num → num). " +
				"    set_cross(weak_compositions(2 * k - 1, " +
				"            min(Σ_{i<k} (p(i) - q(i)), Σ_{i<k} (p(k + i) - q(k + i))) - B), " +
				"        {ν₀:num → num | " +
				"            ν₀ ∈ monomials({r₀:num | r₀ < 2 * k}) ∧ " +
				"            Σ_{i<k} ν₀(i) = " +
				"            Σ_{i<k} (p(i) - q(i)) - " +
				"            (min(Σ_{i<k} (p(i) - q(i)), Σ_{i<k} (p(k + i) - q(k + i))) - B) ∧ " +
				"            Σ_{i<k} ν₀(k + i) = " +
				"            Σ_{i<k} (p(k + i) - q(k + i)) - " +
				"            (min(Σ_{i<k} (p(i) - q(i)), Σ_{i<k} (p(k + i) - q(k + i))) - B)})"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Both the diagonal and off-diagonal terms use this same pair of monomials.
		evaluations := ctx.Lemma(Statement{
			Binders: "∀k B:num. " +
				"∀K:field_ops(rational_function(complex)). " +
				"∀u γ:rational_function(complex). " +
				"∀c w:(num → rational_function(complex)). " +
				"∀p h:(num → num). " +
				"∀z:prod(num → num, num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"u ∈ K.carrier",
				"γ ∈ K.carrier",
				"∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier",
				"∀j:num. " +
					"    j < 2 * k - 1 ⇒ " +
					"    w(j) = " +
					"    K.mul((λv:(num → rational_function(complex)). λj:num. " +
					"            module_sum(K.add, " +
					"                K.zero, " +
					"                {i:num | i < k ∧ i ≤ j ∧ j - i < k}, " +
					"                λi:num. K.mul(v(i), v(k + (j - i)))))( " +
					"            (λc:(num → rational_function(complex)). λi:num. K.mul(u, c(i)))(c), j), " +
					"        γ)",
				"z ∈ «degrees»(«difference»(p, h))",
			},
			Conclusion: "K.mul(monomial_eval(field_ring(K), w, fst(z)), " +
				"    monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))) ∈ " +
				"K.carrier",
		}, func(
			a *Argument,
			k, B *Expr[Nat],
			K *Expr[FieldOps[blockScalar]],
			u, γ *Expr[blockScalar],
			c, w *Arrow[Nat, blockScalar],
			p, h *Arrow[Nat, Nat],
			z *Expr[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]],
			fieldOn, uIn, gammaIn, input, convolution, degree Fact,
		) {
			scaled := a.Have(
				"Scaling the input letters preserves the carrier",
				"∀i:num. i < 2 * k ⇒ K.mul(u, c(i)) ∈ K.carrier",
				By(input, uIn, Read(comm_ring.MulIn, Read(field.RingOn, fieldOn))))
			output := a.Have(
				"Every convolution letter belongs to the field",
				"∀j:num. j < 2 * k - 1 ⇒ w(j) ∈ K.carrier",
				Derive(func(a *Argument) {
					j := a.Fix("j")
					within := a.Assume()
					finite := a.Have(
						"The diagonal lies in a finite interval",
						"finite({i:num | i < k ∧ i ≤ j ∧ j - i < k})",
						BySets(
							num_segment.FiniteBelowStrict,
							At(
								finite_set.FiniteSubset, a.Term("{i:num | i < k ∧ i ≤ j ∧ j - i < k}"), a.Term("{i:num | i < k}"))))
					products := a.Have(
						"Each product on the diagonal belongs to the field",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < k ∧ i ≤ j ∧ j - i < k}"},
							Conclusion: "K.mul(K.mul(u, c(i)), K.mul(u, c(k + (j - i)))) ∈ K.carrier",
						},
						Derive(func(a *Argument) {
							i := a.Fix("i")
							member := a.Assume()
							indices := a.Have(
								"Both coordinates are input letters",
								"i < 2 * k ∧ k + (j - i) < 2 * k",
								ByArith(member))
							a.Show(
								"Multiply the two scaled letters",
								By(
									At(scaled, i),
									At(scaled, a.Term("k + (j - i)")),
									indices,
									Read(comm_ring.MulIn, Read(field.RingOn, fieldOn))))
						}))
					sum := a.Have(
						"The unscaled convolution is a field sum",
						"module_sum(K.add, "+
							"    K.zero, "+
							"    {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
							"    λi:num. K.mul(K.mul(u, c(i)), K.mul(u, c(k + (j - i))))) ∈ "+
							"K.carrier",
						By(
							finite,
							products,
							At(
								Read(finite_sum.ModuleSumIn, Read(comm_ring.AddMonoidOn, Read(field.RingOn, fieldOn))),
								a.Term("λi:num. K.mul(K.mul(u, c(i)), K.mul(u, c(k + (j - i))))"),
								a.Term("{i:num | i < k ∧ i ≤ j ∧ j - i < k}"))))
					a.Show(
						"Multiply by the output factor",
						By(At(convolution, j), within, gammaIn, sum, Read(comm_ring.MulIn, Read(field.RingOn, fieldOn))))
				}))
			powers := a.Have(
				"The two projections have the required degrees",
				"fst(z) ∈ "+
					"weak_compositions(2 * k - 1, "+
					"    nat_min(Σ_{r<k} (p(r) - h(r)), Σ_{r<k} (p(k + r) - h(k + r))) - B) ∧ "+
					"snd(z) ∈ monomials({i:num | i < 2 * k})",
				BySets(
					degree,
					At(
						set_product.InCrossProjections,
						a.Term(
							"weak_compositions(2 * k - 1, nat_min(Σ_{r<k} (p(r) - h(r)), Σ_{r<k} (p(k + r) - h(k + r))) - B)"),
						a.Term(
							"{μ:num → num | "+
								"    μ ∈ monomials({i:num | i < 2 * k}) ∧ "+
								"    Σ_{i<k} μ(i) = "+
								"    Σ_{r<k} (p(r) - h(r)) - "+
								"    (nat_min(Σ_{r<k} (p(r) - h(r)), Σ_{r<k} (p(k + r) - h(k + r))) - B) ∧ "+
								"    Σ_{i<k} μ(k + i) = "+
								"    Σ_{r<k} (p(k + r) - h(k + r)) - "+
								"    (nat_min(Σ_{r<k} (p(r) - h(r)), Σ_{r<k} (p(k + r) - h(k + r))) - B)}"),
						z)))
			leftSupport := a.Have(
				"A weak composition is supported on the output indices",
				"fst(z) ∈ monomials({i:num | i < 2 * k - 1})",
				By(
					powers,
					At(
						polynomial_convolution.WeakCompositionMonomial,
						a.Term("2 * k - 1"),
						a.Term("nat_min(Σ_{r<k} (p(r) - h(r)), Σ_{r<k} (p(k + r) - h(k + r))) - B"),
						a.Term("fst(z)"))))
			outputOn := a.Have(
				"Restrict the convolution to these indices",
				"∀x:num. x ∈ {i:num | i < 2 * k - 1} ⇒ w(x) ∈ K.carrier",
				BySets(output))
			left := a.Have(
				"The output monomial evaluates in the field",
				"monomial_eval(field_ring(K), w, fst(z)) ∈ K.carrier",
				By(
					outputOn,
					leftSupport,
					powers,
					Read(field.RingOn, fieldOn),
					At(
						polynomial_algebra_evaluation.MonomialEvalIn,
						a.Term("field_ring(K)"),
						a.Term("{i:num | i < 2 * k - 1}"),
						w,
						a.Term("fst(z)"))))
			inputOn := a.Have(
				"Restrict the scaled letters to the input indices",
				"∀x:num. x ∈ {i:num | i < 2 * k} ⇒ (λi:num. K.mul(u, c(i)))(x) ∈ K.carrier",
				BySets(scaled))
			right := a.Have(
				"The input monomial evaluates in the field",
				"monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z)) ∈ K.carrier",
				By(
					inputOn,
					outputOn,
					leftSupport,
					powers,
					Read(field.RingOn, fieldOn),
					At(
						polynomial_algebra_evaluation.MonomialEvalIn,
						a.Term("field_ring(K)"),
						a.Term("{i:num | i < 2 * k}"),
						a.Term("λi:num. K.mul(u, c(i))"),
						a.Term("snd(z)"))))
			a.Show(
				"Multiply the two evaluations",
				By(left, right, Read(comm_ring.MulIn, Read(field.RingOn, fieldOn))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			k, B *Expr[Nat],
			K *Expr[FieldOps[blockScalar]],
			ν *Arrow[blockScalar, Real],
			u, γ, η *Expr[blockScalar],
			S *Expr[Set[Fun[Nat, Real]]],
			s *Arrow[Nat, Real],
			E, L, H *Expr[Set[Fun[Nat, Nat]]],
			X, Y *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			P *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
			φ *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]]],
			correction, integralValued, uIn, etaIn, site, finiteLabels, finiteExponents Fact,
			powersOn, tableOn, formats, labelsIn, factorizationIn Fact,
		) {
			// The power correction, the integral valued factor and the row data
			// written out, as the lemma above and the rows below read them.
			integral := a.Simplified(
				a.Unfolded(correction, PowerCorrectionDef),
				Fwd(IntegralValuedDef),
				Fwd(ConvWordsDef),
				Fwd(ConvGainDef),
				Fwd(ConvBigradeDef))
			valued := a.Conjuncts(
				a.Unfolded(integralValued, IntegralValuedDef),
				"The valuation is an ultrametric log-absolute value",
				"The correction factor lies in the field",
				"The correction factor is nonzero",
				"The correction factor has nonnegative log-absolute value")
			logAbs, gammaIn, nonzero, nonnegative := valued[0], valued[1], valued[2], valued[3]
			labels := a.Simplified(labelsIn, Fwd(ConvWordsDef), Fwd(ConvGainDef), Fwd(ConvBigradeDef))
			factorization := a.Simplified(
				factorizationIn,
				Fwd(ConvDiagDef),
				Fwd(ConvGainDef),
				Fwd(ConvWordsDef),
				Fwd(ConvBigradeDef))

			matrix := a.Let(
				"M",
				a.Term(
					"λp:(num → num). λq:(num → num). εM₀:(prod(num → num, num → num) → rational_function(complex)). "+
						"    (∀z:prod(num → num, num → num). "+
						"        z ∈ «powerSlice»(p, q) ⇒ M₀(z) ∈ K.carrier ∧ (M₀(z) = K.zero ∨ ν(M₀(z)) ≤ &0)) ∧ "+
						"    (∀u η:rational_function(complex). ∀c w:(num → rational_function(complex)). "+
						"        u ∈ K.carrier ∧ "+
						"        η ∈ K.carrier ∧ "+
						"        (∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier) ∧ "+
						"        (∀j:num. "+
						"            j < 2 * k - 1 ⇒ "+
						"            w(j) = "+
						"            module_sum(K.add, "+
						"                K.zero, "+
						"                {i₀:num | i₀ < k ∧ i₀ ≤ j ∧ j - i₀ < k}, "+
						"                λi:num. u * c(i) * (u * c(k + (j - i)))) * "+
						"            γ) ⇒ "+
						"        monoid_pow(K.mul, K.one, γ, min(Σ_{i<k} p(i), Σ_{i<k} p(k + i)) - B) * "+
						"        module_sum(K.mul, "+
						"            K.one, "+
						"            {r₀:num | r₀ < 2 * k}, "+
						"            λi:num. power_query_entry(K, u, η, c(i), p(i), q(i))) = "+
						"        module_sum(K.add, "+
						"            K.zero, "+
						"            «powerSlice»(p, q), "+
						"            λz:prod(num → num, num → num). "+
						"                M₀(z) * "+
						"                (monomial_eval(field_ring(K), w, fst(z)) * "+
						"                    monomial_eval(field_ring(K), λi:num. u * c(i), snd(z)) * "+
						"                    module_sum(K.mul, "+
						"                        K.one, "+
						"                        {r₀:num | r₀ < 2 * k}, "+
						"                        λi:num. power_query_entry(K, u * γ, η, K.zero, q(i), q(i))))))"))
			rows := a.Let(
				"R",
				a.Term(
					"λv:(num → num). "+
						"    {a:prod(num → num, prod(num → num, num → num)) | "+
						"        fst(a) ∈ H ∧ "+
						"        (∀i:num. i < 2 * k ⇒ fst(a)(i) ≤ P(v)(i)) ∧ "+
						"        snd(a) ∈ «degrees»(«difference»(P(v), fst(a)))}"))
			expansion := a.Have(
				"Choose the same integral coefficients for every assignment",
				Statement{
					Binders:    "∀p q:(num → num).",
					Hypotheses: []string{"fun_support(0, p) ⊆ {i:num | i < 2 * k}", "∀i:num. i < 2 * k ⇒ q(i) ≤ p(i)"},
					Conclusion: "(∀z:prod(num → num, num → num). " +
						"    z ∈ «powerSlice»(p, q) ⇒ " +
						"    M(p, q, z) ∈ K.carrier ∧ (M(p, q, z) = K.zero ∨ ν(M(p, q, z)) ≤ &0)) ∧ " +
						"(∀u η:rational_function(complex). ∀c w:(num → rational_function(complex)). " +
						"    u ∈ K.carrier ∧ " +
						"    η ∈ K.carrier ∧ " +
						"    (∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier) ∧ " +
						"    (∀j:num. " +
						"        j < 2 * k - 1 ⇒ " +
						"        w(j) = " +
						"        module_sum(K.add, " +
						"            K.zero, " +
						"            {i₀:num | i₀ < k ∧ i₀ ≤ j ∧ j - i₀ < k}, " +
						"            λi:num. u * c(i) * (u * c(k + (j - i)))) * " +
						"        γ) ⇒ " +
						"    monoid_pow(K.mul, K.one, γ, min(Σ_{i<k} p(i), Σ_{i<k} p(k + i)) - B) * " +
						"    module_sum(K.mul, " +
						"        K.one, " +
						"        {r₀:num | r₀ < 2 * k}, " +
						"        λi:num. power_query_entry(K, u, η, c(i), p(i), q(i))) = " +
						"    module_sum(K.add, " +
						"        K.zero, " +
						"        «powerSlice»(p, q), " +
						"        λz:prod(num → num, num → num). " +
						"            M(p, q, z) * " +
						"            (monomial_eval(field_ring(K), w, fst(z)) * " +
						"                monomial_eval(field_ring(K), λi:num. u * c(i), snd(z)) * " +
						"                module_sum(K.mul, " +
						"                    K.one, " +
						"                    {r₀:num | r₀ < 2 * k}, " +
						"                    λi:num. power_query_entry(K, u * γ, η, K.zero, q(i), q(i))))))",
				},
				Derive(func(a *Argument) {
					p := a.Fix("p")
					q := a.Fix("q")
					admissible := a.Assume()
					supported := a.Have(
						"Subtracting exponents introduces no new support",
						"fun_support(0, λi:num. p(i) - q(i)) ⊆ {i:num | i < 2 * k}",
						Derive(func(a *Argument) {
							remains := a.Have(
								"A nonzero difference requires a nonzero minuend",
								"∀x:num. p(x) - q(x) ≠ 0 ⇒ p(x) ≠ 0",
								ByArith())
							a.Show(
								"Restrict the difference to the input indices",
								BySets(admissible, remains))
						}))
					_, chosen := a.ObtainChosen(
						"Apply the integral expansion to this difference",
						"∃M₀:(prod(num → num, num → num) → rational_function(complex)). "+
							"    (∀z:prod(num → num, num → num). "+
							"        z ∈ «powerSlice»(p, q) ⇒ M₀(z) ∈ K.carrier ∧ (M₀(z) = K.zero ∨ ν(M₀(z)) ≤ &0)) ∧ "+
							"    (∀u η:rational_function(complex). ∀c w:(num → rational_function(complex)). "+
							"        u ∈ K.carrier ∧ "+
							"        η ∈ K.carrier ∧ "+
							"        (∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier) ∧ "+
							"        (∀j:num. "+
							"            j < 2 * k - 1 ⇒ "+
							"            w(j) = "+
							"            module_sum(K.add, "+
							"                K.zero, "+
							"                {i₀:num | i₀ < k ∧ i₀ ≤ j ∧ j - i₀ < k}, "+
							"                λi:num. u * c(i) * (u * c(k + (j - i)))) * "+
							"            γ) ⇒ "+
							"        monoid_pow(K.mul, K.one, γ, min(Σ_{i<k} p(i), Σ_{i<k} p(k + i)) - B) * "+
							"        module_sum(K.mul, "+
							"            K.one, "+
							"            {r₀:num | r₀ < 2 * k}, "+
							"            λi:num. power_query_entry(K, u, η, c(i), p(i), q(i))) = "+
							"        module_sum(K.add, "+
							"            K.zero, "+
							"            «powerSlice»(p, q), "+
							"            λz:prod(num → num, num → num). "+
							"                M₀(z) * "+
							"                (monomial_eval(field_ring(K), w, fst(z)) * "+
							"                    monomial_eval(field_ring(K), λi:num. u * c(i), snd(z)) * "+
							"                    module_sum(K.mul, "+
							"                        K.one, "+
							"                        {r₀:num | r₀ < 2 * k}, "+
							"                        λi:num. power_query_entry(K, u * γ, η, K.zero, q(i), q(i))))))",
						At(integral, K, ν, γ, p, q),
						nonzero,
						nonnegative,
						gammaIn,
						supported,
						logAbs,
						admissible)
					a.Show(
						"Read the chosen coefficients as the matrix entries",
						matrix.Rw(),
						By(chosen))
				}))
			valid := a.Have(
				"The rows are finite and use integral weights at admissible labels",
				Statement{
					Binders:    "∀v:(num → num).",
					Hypotheses: []string{"v ∈ L"},
					Conclusion: "finite(R(v)) ∧ " +
						"(∀a:prod(num → num, prod(num → num, num → num)). " +
						"    a ∈ R(v) ⇒ " +
						"    M(P(v), fst(a), snd(a)) ∈ " +
						"    {r:rational_function(complex) | r ∈ K.carrier ∧ (r = K.zero ∨ ν(r) ≤ &0)} ∧ " +
						"    (∀e:(num → num). e ∈ E ⇒ φ(v, fst(a), snd(a)) ∈ Y(e).labels(s)))",
				},
				Derive(func(a *Argument) {
					v := a.Fix("v")
					label := a.Assume()
					a.Do(SplitConj(
						Case(
							"Bound the row by a finite dependent product",
							Derive(func(a *Argument) {
								fibers := a.Have(
									"Each exponent has finitely many degree pairs",
									"∀h:(num → num). finite(«degrees»(«difference»(P(v), h)))",
									Derive(func(a *Argument) {
										a.Fix("h")
										a.Show(
											"Take the product of the two finite degree sets",
											By(
												At(
													weak_compositions.WeakCompositionsFinite,
													a.Term("2 * k - 1"),
													a.Term("nat_min(Σ_{r<k} (P(v)(r) - h(r)), Σ_{r<k} (P(v)(k + r) - h(k + r))) - B")),
												At(
													polynomial_convolution.ConvolutionBidegreeFinite,
													k,
													a.Term(
														"Σ_{r<k} (P(v)(r) - h(r)) - "+
															"(nat_min(Σ_{r<k} (P(v)(r) - h(r)), Σ_{r<k} (P(v)(k + r) - h(k + r))) - B)"),
													a.Term(
														"Σ_{r<k} (P(v)(k + r) - h(k + r)) - "+
															"(nat_min(Σ_{r<k} (P(v)(r) - h(r)), Σ_{r<k} (P(v)(k + r) - h(k + r))) - B)")),
												At(
													finite_set.FiniteProduct,
													a.Term(
														"weak_compositions(2 * k - 1, "+
															"    nat_min(Σ_{r<k} (P(v)(r) - h(r)), Σ_{r<k} (P(v)(k + r) - h(k + r))) - B)"),
													a.Term(
														"{μ:num → num | "+
															"    μ ∈ monomials({i:num | i < 2 * k}) ∧ "+
															"    Σ_{i<k} μ(i) = "+
															"    Σ_{r<k} (P(v)(r) - h(r)) - "+
															"    (nat_min(Σ_{r<k} (P(v)(r) - h(r)), Σ_{r<k} (P(v)(k + r) - h(k + r))) - B) ∧ "+
															"    Σ_{i<k} μ(k + i) = "+
															"    Σ_{r<k} (P(v)(k + r) - h(k + r)) - "+
															"    (nat_min(Σ_{r<k} (P(v)(r) - h(r)), Σ_{r<k} (P(v)(k + r) - h(k + r))) - B)}"))))
									}))
								ambient := a.Have(
									"Sum the finite fibers over the allowed exponents",
									"finite({(h, z) | "+
										"        h:num → num, "+
										"        z:prod(num → num, num → num) | "+
										"        h ∈ H ∧ z ∈ «degrees»(«difference»(P(v), h))})",
									By(
										finiteExponents,
										fibers,
										At(
											finite_set.FiniteProductDependent,
											a.Term("λx:(num → num). λz:prod(num → num, num → num). (x, z)"),
											H,
											a.Term("λh:(num → num). «degrees»(«difference»(P(v), h))"))))
								included := a.Have(
									"The degree constraints only shrink this set",
									"R(v) ⊆ "+
										"{(h, z) | "+
										"    h:num → num, "+
										"    z:prod(num → num, num → num) | "+
										"    h ∈ H ∧ z ∈ «degrees»(«difference»(P(v), h))}",
									Derive(func(a *Argument) {
										insert := a.Have(
											"Admit each pair of an exponent and its degree data",
											Statement{
												Binders:    "∀h:(num → num). ∀z:prod(num → num, num → num).",
												Hypotheses: []string{"h ∈ H", "z ∈ «degrees»(«difference»(P(v), h))"},
												Conclusion: "(h, z) ∈ " +
													"{(h, z) | " +
													"    h:num → num, " +
													"    z:prod(num → num, num → num) | " +
													"    h ∈ H ∧ z ∈ «degrees»(«difference»(P(v), h))}",
											},
											BySets())
										member := a.Have(
											"Every row element is such a pair",
											Statement{
												Binders:    "∀a:prod(num → num, prod(num → num, num → num)).",
												Hypotheses: []string{"a ∈ R(v)"},
												Conclusion: "a ∈ " +
													"{(h, z) | " +
													"    h:num → num, " +
													"    z:prod(num → num, num → num) | " +
													"    h ∈ H ∧ z ∈ «degrees»(«difference»(P(v), h))}",
											},
											Derive(func(a *Argument) {
												row := a.Fix("a")
												entry := a.Assume()
												data := a.Have(
													"Read both projections of the row",
													"fst(a) ∈ H ∧ "+
														"(∀i:num. i < 2 * k ⇒ fst(a)(i) ≤ P(v)(i)) ∧ "+
														"snd(a) ∈ «degrees»(«difference»(P(v), fst(a)))",
													BySets(entry, rows))
												a.Show(
													"Recombine them into the given row element",
													By(At(insert, a.Term("fst(a)"), a.Term("snd(a)")), data, At(pairs.PairEta, row)))
											}))
										a.Show(
											"Conclude the inclusion",
											BySets(member))
									}))
								a.Show(
									"Pass to the subset",
									By(
										ambient,
										included,
										At(
											finite_set.FiniteSubset,
											a.Term("R(v)"),
											a.Term(
												"{(h, z) | "+
													"    h:num → num, "+
													"    z:prod(num → num, num → num) | "+
													"    h ∈ H ∧ z ∈ «degrees»(«difference»(P(v), h))}"))))
							})),
						Case(
							"Read the weight and the target label",
							Derive(func(a *Argument) {
								a.Fix("a")
								entry := a.Assume()
								data := a.Have(
									"The row index meets the exponent and degree constraints",
									"fst(a) ∈ H ∧ "+
										"(∀i:num. i < 2 * k ⇒ fst(a)(i) ≤ P(v)(i)) ∧ "+
										"snd(a) ∈ «degrees»(«difference»(P(v), fst(a)))",
									BySets(entry, rows))
								a.Do(SplitConj(
									Case(
										"The chosen coefficient lies in the valuation ring",
										BySets(At(expansion, a.Term("P(v)"), a.Term("fst(a)")), At(powersOn, v), label, data)),
									Case(
										"Its label occurs for every assignment",
										Derive(func(a *Argument) {
											e := a.Fix("e")
											assignment := a.Assume()
											a.Show(
												"Apply the label hypothesis at the projected index",
												By(At(labels, e, v, a.Term("fst(a)"), a.Term("snd(a)")), label, data, assignment))
										}))))
							}))))
				}))
			fieldOn := Read(ultrametric_log_abs.LogAbsField, logAbs)
			identity := a.Have(
				"Each row recovers the coefficient of its input tensor",
				Statement{
					Binders:    "∀e:(num → num). ∀y:((num → real) → num → num).",
					Hypotheses: []string{"e ∈ E", "y ∈ «coordinates»(e)"},
					Conclusion: "X(e).coeff(y) = " +
						"module_sum(K.add, " +
						"    K.zero, " +
						"    R(y(s)), " +
						"    λa:prod(num → num, prod(num → num, num → num)). " +
						"        K.mul(M(P(y(s)), fst(a), snd(a)), " +
						"            Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ)))))",
				},
				Derive(func(a *Argument) {
					e := a.Fix("e")
					y := a.Fix("y")
					admissible := a.Assume()
					q, c, w, β, factors := a.Obtain4(
						"Read the exponent, letters and common scalar at this coordinate",
						"∃q:(num → num). ∃c w:(num → rational_function(complex)). ∃β:rational_function(complex). "+
							"    q ∈ H ∧ "+
							"    β ∈ K.carrier ∧ "+
							"    (∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier) ∧ "+
							"    (∀j:num. "+
							"        j < 2 * k - 1 ⇒ "+
							"        w(j) = "+
							"        K.mul((λv:(num → rational_function(complex)). λj:num. "+
							"                module_sum(K.add, "+
							"                    K.zero, "+
							"                    {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
							"                    λi:num. K.mul(v(i), v(k + (j - i)))))( "+
							"                (λc:(num → rational_function(complex)). λi:num. K.mul(u, c(i)))(c), j), "+
							"            γ)) ∧ "+
							"    X(e).coeff(y) = "+
							"    K.mul(β, "+
							"        (λp:(num → num). λq:(num → num). λc:(num → rational_function(complex)). "+
							"            K.mul(monoid_pow(K.mul, K.one, γ, «extract»(p)), "+
							"                (λf:(num → rational_function(complex)). "+
							"                    module_sum(K.mul, K.one, {i:num | i < 2 * k}, f))( "+
							"                    λi:num. power_query_entry(K, u, η, c(i), p(i), q(i)))))( "+
							"            (λy:((num → real) → num → num). P(y(s)))(y), q, c)) ∧ "+
							"    (∀h:(num → num). ∀z:prod(num → num, num → num). "+
							"        h ∈ H ∧ "+
							"        (λp:(num → num). λh:(num → num). ∀i:num. i < 2 * k ⇒ h(i) ≤ p(i))( "+
							"            (λy:((num → real) → num → num). P(y(s)))(y), h) ∧ "+
							"        z ∈ «degrees»(«difference»((λy:((num → real) → num → num). P(y(s)))(y), h)) ⇒ "+
							"        Y(e).coeff((λy:((num → real) → num → num). "+
							"            λh:(num → num). "+
							"            λz:prod(num → num, num → num). "+
							"            λt:(num → real). "+
							"                COND(t = s, φ(y(s), h, z), y(t)))(y, h, z)) = "+
							"        K.mul(β, "+
							"            K.mul((λv:(num → rational_function(complex)). "+
							"                λw:(num → rational_function(complex)). "+
							"                λz:prod(num → num, num → num). "+
							"                    K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
							"                        monomial_eval(field_ring(K), v, snd(z))))( "+
							"                    (λc:(num → rational_function(complex)). λi:num. K.mul(u, c(i)))(c), w, z), "+
							"                (λh:(num → num). λq:(num → num). "+
							"                    (λf:(num → rational_function(complex)). "+
							"                        module_sum(K.mul, K.one, {i:num | i < 2 * k}, f))( "+
							"                        λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, h(i), q(i))))(h, "+
							"                    q))))",
						By(At(factorization, e, y), admissible))
					values := a.Conjuncts(
						factors,
						"The exponent occurs in the table",
						"The common scalar belongs to the field",
						"The input letters belong to the field",
						"The output letters are their scaled convolution",
						"The input coefficient is the prescribed power product",
						"Every candidate label has the stated output coefficient")
					label := a.Have(
						"The distinguished input label occurs in the row table",
						"y(s) ∈ L",
						Derive(func(a *Argument) {
							coordinate := a.Have(
								"Read the coordinate at the distinguished site",
								"y(s) ∈ X(e).labels(s)",
								By(

									admissible,
									site,
									At(
										indexed_functions.IndexedFunctionsCoordinate,
										S,
										a.Term("λt:(num → real). λr:num. 0"),
										a.Term("X(e).labels"),
										s,
										y)))
							format := a.Have(
								"At this site the label set is exactly the row table",
								"∀τ:(num → real). X(e).labels(τ) = COND(τ = s, L, Y(e).labels(τ))",
								By(coordinate, At(formats, e), admissible))
							a.Show(
								"Substitute the distinguished site",
								By(Normalized, At(format, s), coordinate))
						}))
					finite := a.Have(
						"This row is finite",
						"finite(R(y(s)))",
						By(At(valid, a.Term("y(s)")), label))
					typed := a.Have(
						"Every weighted coefficient belongs to the field",
						Statement{
							Binders:    "∀a:prod(num → num, prod(num → num, num → num)).",
							Hypotheses: []string{"a ∈ R(y(s))"},
							Conclusion: "K.mul(M(P(y(s)), fst(a), snd(a)), " +
								"    Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ)))) ∈ " +
								"K.carrier",
						},
						Derive(func(a *Argument) {
							a.Fix("a")
							entry := a.Assume()
							weight := a.Have(
								"The integral weight belongs to the field",
								"M(P(y(s)), fst(a), snd(a)) ∈ K.carrier",
								BySets(At(valid, a.Term("y(s)")), label, entry))
							coefficient := a.Have(
								"The output tensor is defined over this field",
								"Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ))) ∈ K.carrier",
								By(
									At(formats, e),
									admissible,
									At(
										Read(site_tensor.OnCoeffIn, Read(field.RingOn, fieldOn)),
										S,
										a.Term("Y(e)"),
										a.Term("λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ))"))))
							a.Show(
								"Multiply the weight by the coefficient",
								By(
									weight,
									coefficient,
									At(
										Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)),
										a.Term("M(P(y(s)), fst(a), snd(a))"),
										a.Term("Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ)))"))))
						}))
					vanishing := a.Have(
						"All slices with the wrong exponent vanish",
						Statement{
							Binders:    "∀a:prod(num → num, prod(num → num, num → num)).",
							Hypotheses: []string{"a ∈ R(y(s))", "fst(a) ≠ q"},
							Conclusion: "K.mul(M(P(y(s)), fst(a), snd(a)), " +
								"    Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ)))) = " +
								"K.zero",
						},
						Derive(func(a *Argument) {
							a.Fix("a")
							different := a.Assume()
							data := a.Have(
								"Project this row index to its exponent and degrees",
								"fst(a) ∈ H ∧ "+
									"(∀i:num. i < 2 * k ⇒ fst(a)(i) ≤ P(y(s))(i)) ∧ "+
									"snd(a) ∈ «degrees»(«difference»(P(y(s)), fst(a)))",
								BySets(different, rows))
							weight := a.Have(
								"Its weight lies in the field",
								"M(P(y(s)), fst(a), snd(a)) ∈ K.carrier",
								BySets(At(valid, a.Term("y(s)")), label, different))
							product := a.Have(
								"Both monomials evaluate in the field",
								"K.mul(monomial_eval(field_ring(K), w, fst(snd(a))), "+
									"    monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(snd(a)))) ∈ "+
									"K.carrier",
								By(
									At(evaluations, k, B, K, u, γ, c, w, a.Term("P(y(s))"), a.Term("fst(a)"), a.Term("snd(a)")),
									fieldOn,
									uIn,
									gammaIn,
									data,
									factors))
							i, mismatch := a.Obtain(
								"Choose a letter where the two exponents differ",
								"∃i:num. i < 2 * k ∧ fst(a)(i) ≠ q(i)",
								Derive(func(a *Argument) {
									support := a.Have(
										"Both exponents vanish beyond the input indices",
										"fst(a) ≠ q ∧ "+
											"fun_support(0, fst(a)) ⊆ {i:num | i < 2 * k} ∧ "+
											"fun_support(0, q) ⊆ {i:num | i < 2 * k}",
										By(different, data, factors, At(tableOn, a.Term("fst(a)")), At(tableOn, q)))
									a.Show(
										"It must be an input coordinate",
										BySets(support))
								}))
							entries := a.Have(
								"Each entry with zero seed belongs to the field",
								"∀i:num. i < 2 * k ⇒ power_query_entry(K, K.mul(u, γ), η, K.zero, fst(a)(i), q(i)) ∈ K.carrier",
								Simp(Fwd(power_query.PowerQueryEntryDef)),
								By(
									uIn,
									gammaIn,
									etaIn,
									Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)),
									Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
									Read(characteristic_zero.IntegerMapInCarrier, Read(field.RingOn, fieldOn)),
									Read(comm_ring.ZeroIn, Read(field.RingOn, fieldOn))))
							zero := a.Have(
								"The zero seed kills the differing coordinate",
								"power_query_entry(K, K.mul(u, γ), η, K.zero, fst(a)(i), q(i)) = K.zero",
								By(
									fieldOn,
									uIn,
									gammaIn,
									etaIn,
									mismatch,
									At(SeedEntry, K, u, γ, η, u, a.Term("fst(a, i)"), a.Term("q(i)"))))
							absorbed := a.Have(
								"This factor kills the product",
								"module_sum(K.mul, "+
									"    K.one, "+
									"    {i:num | i < 2 * k}, "+
									"    λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, fst(a)(i), q(i))) = "+
									"K.zero",
								BySets(
									mismatch,
									entries,
									zero,
									At(
										Read(finite_sum.ModuleSumAbsorbing, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
										a.Term("λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, fst(a)(i), q(i))"),
										a.Term("{i:num | i < 2 * k}"),
										i,
										a.Term("K.zero")),
									Read(comm_ring.MulLeftZeroOn, Read(field.RingOn, fieldOn)),
									num_segment.FiniteBelowStrict))
							formula := a.Have(
								"Read the output coefficient with that product",
								"Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ))) = "+
									"K.mul(β, "+
									"    K.mul(K.mul(monomial_eval(field_ring(K), w, fst(snd(a))), "+
									"            monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(snd(a)))), "+
									"        module_sum(K.mul, "+
									"            K.one, "+
									"            {i:num | i < 2 * k}, "+
									"            λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, fst(a)(i), q(i)))))",
								By(At(values[5], a.Term("fst(a)"), a.Term("snd(a)")), data))
							absent := a.Have(
								"Thus the output coefficient vanishes",
								"Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ))) = K.zero",
								By(
									formula,
									values[1],
									product,
									absorbed,
									Read(comm_ring.MulRightZeroOn, Read(field.RingOn, fieldOn))))
							a.Show(
								"Multiplying by the weight preserves zero",
								By(weight, absent, formula, Read(comm_ring.MulRightZeroOn, Read(field.RingOn, fieldOn))))
						}))
					a.Cases(a.Term("∀i:num. i < 2 * k ⇒ q(i) ≤ P(y(s))(i)"))
					a.When(
						"The exponent fits the prescribed powers",
						func(a *Argument, fits Fact) {
							finiteDegrees := a.Have(
								"The matching degree set is finite",
								"finite(«degrees»(«difference»(P(y(s)), q)))",
								By(
									At(
										weak_compositions.WeakCompositionsFinite,
										a.Term("2 * k - 1"),
										a.Term("nat_min(Σ_{r<k} (P(y(s))(r) - q(r)), Σ_{r<k} (P(y(s))(k + r) - q(k + r))) - B")),
									At(
										polynomial_convolution.ConvolutionBidegreeFinite,
										k,
										a.Term(
											"Σ_{r<k} (P(y(s))(r) - q(r)) - "+
												"(nat_min(Σ_{r<k} (P(y(s))(r) - q(r)), Σ_{r<k} (P(y(s))(k + r) - q(k + r))) - B)"),
										a.Term(
											"Σ_{r<k} (P(y(s))(k + r) - q(k + r)) - "+
												"(nat_min(Σ_{r<k} (P(y(s))(r) - q(r)), Σ_{r<k} (P(y(s))(k + r) - q(k + r))) - B)")),
									At(
										finite_set.FiniteProduct,
										a.Term(
											"weak_compositions(2 * k - 1, "+
												"    nat_min(Σ_{r<k} (P(y(s))(r) - q(r)), Σ_{r<k} (P(y(s))(k + r) - q(k + r))) - B)"),
										a.Term(
											"{μ:num → num | "+
												"    μ ∈ monomials({i:num | i < 2 * k}) ∧ "+
												"    Σ_{i<k} μ(i) = "+
												"    Σ_{r<k} (P(y(s))(r) - q(r)) - "+
												"    (nat_min(Σ_{r<k} (P(y(s))(r) - q(r)), Σ_{r<k} (P(y(s))(k + r) - q(k + r))) - B) ∧ "+
												"    Σ_{i<k} μ(k + i) = "+
												"    Σ_{r<k} (P(y(s))(k + r) - q(k + r)) - "+
												"    (nat_min(Σ_{r<k} (P(y(s))(r) - q(r)), Σ_{r<k} (P(y(s))(k + r) - q(k + r))) - B)}"))))
							diagonal := a.Have(
								"Restrict the weighted sum to the matching exponent",
								"module_sum(K.add, "+
									"    K.zero, "+
									"    R(y(s)), "+
									"    λa:prod(num → num, prod(num → num, num → num)). "+
									"        K.mul(M(P(y(s)), fst(a), snd(a)), "+
									"            Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ))))) = "+
									"module_sum(K.add, "+
									"    K.zero, "+
									"    «degrees»(«difference»(P(y(s)), q)), "+
									"    λz:prod(num → num, num → num). "+
									"        K.mul(M(P(y(s)), q, z), Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), q, z), y(τ)))))",
								Derive(func(a *Argument) {
									subset := a.Have(
										"The entire matching slice belongs to the row",
										"image(λz:prod(num → num, num → num). (q, z), «degrees»(«difference»(P(y(s)), q))) ⊆ R(y(s))",
										Derive(func(a *Argument) {
											insert := a.Have(
												"Pair each degree with the matching exponent",
												"∀z:prod(num → num, num → num). z ∈ «degrees»(«difference»(P(y(s)), q)) ⇒ (q, z) ∈ R(y(s))",
												Derive(func(a *Argument) {
													a.Fix("z")
													degree := a.Assume()
													a.Do(rows.Rw(), Basic(), Simp(
														Fwd(set_basic.SetMemberDef),
														Fwd(set_basic.SetComprehensionDef),
														Fwd(pairs.Fst),
														Fwd(pairs.Snd)))
													a.Take(a.Term("(q, z)"))
													a.Show(
														"The selected pair has the required projections",
														Simp(Fwd(set_basic.ComprehensionSpecDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
														By(
															a.Simplified(
																values[0],
																Fwd(set_basic.SetMemberDef),
																Fwd(set_basic.SetComprehensionDef),
																Fwd(set_basic.ComprehensionSpecDef),
																Fwd(pairs.Fst),
																Fwd(pairs.Snd)),
															fits,
															a.Simplified(
																degree,
																Fwd(set_basic.SetMemberDef),
																Fwd(set_basic.SetComprehensionDef),
																Fwd(set_basic.ComprehensionSpecDef),
																Fwd(pairs.Fst),
																Fwd(pairs.Snd))))
												}))
											a.Show(
												"Include its image",
												By(
													insert,
													At(
														set_image.ImageSubsetIff,
														a.Term("λz:prod(num → num, num → num). (q, z)"),
														a.Term("«degrees»(«difference»(P(y(s)), q))"),
														a.Term("R(y(s))"))))
										}))
									injective := a.Have(
										"Pairing with a fixed exponent is injective",
										"injective_on(«degrees»(«difference»(P(y(s)), q)), λz:prod(num → num, num → num). (q, z))",
										BySets(functions.InjectiveOnDef, pairs.PairEq))
									outside := a.Have(
										"Every row entry outside the image vanishes",
										Statement{
											Binders: "∀a:prod(num → num, prod(num → num, num → num)).",
											Hypotheses: []string{
												"a ∈ R(y(s))",
												"a ∉ image(λz:prod(num → num, num → num). (q, z), «degrees»(«difference»(P(y(s)), q)))",
											},
											Conclusion: "K.mul(M(P(y(s)), fst(a), snd(a)), " +
												"    Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ)))) = " +
												"K.zero",
										},
										Derive(func(a *Argument) {
											row := a.Fix("a")
											off := a.Assume()
											data := a.Have(
												"Read its projected exponent and degree",
												"fst(a) ∈ H ∧ "+
													"(∀i:num. i < 2 * k ⇒ fst(a)(i) ≤ P(y(s))(i)) ∧ "+
													"snd(a) ∈ «degrees»(«difference»(P(y(s)), fst(a)))",
												BySets(rows, off))
											candidate := a.Have(
												"The pair with that projected exponent belongs to the corresponding image",
												"(q, snd(a)) ∈ "+
													"image(λz:prod(num → num, num → num). (q, z), «degrees»(«difference»(P(y(s)), q))) ∨ "+
													"fst(a) ≠ q",
												By(
													data,
													At(
														set_image.FunInImage,
														a.Term("λz:prod(num → num, num → num). (q, z)"),
														a.Term("«degrees»(«difference»(P(y(s)), q))"),
														a.Term("snd(a)"))))
											a.Show(
												"The exponent must differ from the selected one",
												By(vanishing, rows, off, data, candidate, At(pairs.PairEta, row)))
										}))
									reindexed := a.Have(
										"Sum over the injective image supporting the row",
										"module_sum(K.add, "+
											"    K.zero, "+
											"    R(y(s)), "+
											"    λa:prod(num → num, prod(num → num, num → num)). "+
											"        K.mul(M(P(y(s)), fst(a), snd(a)), "+
											"            Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ))))) = "+
											"module_sum(K.add, "+
											"    K.zero, "+
											"    «degrees»(«difference»(P(y(s)), q)), "+
											"    λz:prod(num → num, num → num). "+
											"        K.mul(M(P(y(s)), fst((q, z)), snd((q, z))), "+
											"            Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst((q, z)), snd((q, z))), y(τ)))))",
										By(
											finiteDegrees,
											finite,
											typed,
											outside,
											injective,
											subset,
											At(
												Read(finite_sum.ModuleSumSupportedImage, Read(comm_ring.AddMonoidOn, Read(field.RingOn, fieldOn))),
												a.Term(
													"λa:prod(num → num, prod(num → num, num → num)). "+
														"    K.mul(M(P(y(s)), fst(a), snd(a)), "+
														"        Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ))))"),
												a.Term("λz:prod(num → num, num → num). (q, z)"),
												a.Term("«degrees»(«difference»(P(y(s)), q))"),
												a.Term("R(y(s))"))))
									a.Show(
										"Evaluate both projections of a pair",
										By(a.Simplified(reindexed, Fwd(pairs.Fst), Fwd(pairs.Snd))))
								}))
							evaluated := a.Have(
								"The matching slice gives the input coefficient",
								"X(e).coeff(y) = "+
									"module_sum(K.add, "+
									"    K.zero, "+
									"    «degrees»(«difference»(P(y(s)), q)), "+
									"    λz:prod(num → num, num → num). "+
									"        K.mul(M(P(y(s)), q, z), Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), q, z), y(τ)))))",
								Derive(func(a *Argument) {
									factored := a.Have(
										"Expand the power product while retaining its common scalar",
										"X(e).coeff(y) = "+
											"K.mul(β, "+
											"    module_sum(K.add, "+
											"        K.zero, "+
											"        «degrees»(«difference»(P(y(s)), q)), "+
											"        λz:prod(num → num, num → num). "+
											"            K.mul(M(P(y(s)), q, z), "+
											"                K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
											"                        monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), "+
											"                    module_sum(K.mul, "+
											"                        K.one, "+
											"                        {i:num | i < 2 * k}, "+
											"                        λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)))))))",
										Derive(func(a *Argument) {
											computed := a.Have(
												"Apply the chosen expansion at these letters",
												"K.mul(monoid_pow(K.mul, K.one, γ, «extract»(P(y(s)))), "+
													"    module_sum(K.mul, "+
													"        K.one, "+
													"        {i:num | i < 2 * k}, "+
													"        λi:num. power_query_entry(K, u, η, c(i), P(y(s), i), q(i)))) = "+
													"module_sum(K.add, "+
													"    K.zero, "+
													"    «degrees»(«difference»(P(y(s)), q)), "+
													"    λz:prod(num → num, num → num). "+
													"        K.mul(M(P(y(s)), q, z), "+
													"            K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
													"                    monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), "+
													"                module_sum(K.mul, "+
													"                    K.one, "+
													"                    {i:num | i < 2 * k}, "+
													"                    λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i))))))",
												By(
													At(expansion, a.Term("P(y(s))"), q),
													At(powersOn, a.Term("y(s)")),
													label,
													uIn,
													etaIn,
													values[3],
													fits,
													values[2]))
											a.Show(
												"Substitute the input coefficient formula",
												By(computed, values[4]))
										}))
									weights := a.Have(
										"Every weight for these degrees belongs to the field",
										Statement{
											Binders:    "∀z:prod(num → num, num → num).",
											Hypotheses: []string{"z ∈ «degrees»(«difference»(P(y(s)), q))"},
											Conclusion: "M(P(y(s)), q, z) ∈ K.carrier",
										},
										By(At(expansion, a.Term("P(y(s))"), q), At(powersOn, a.Term("y(s)")), fits, label))
									products := a.Have(
										"Every product in the expansion belongs to the field",
										Statement{
											Binders:    "∀z:prod(num → num, num → num).",
											Hypotheses: []string{"z ∈ «degrees»(«difference»(P(y(s)), q))"},
											Conclusion: "K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), " +
												"        monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), " +
												"    module_sum(K.mul, " +
												"        K.one, " +
												"        {i:num | i < 2 * k}, " +
												"        λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)))) ∈ " +
												"K.carrier",
										},
										Derive(func(a *Argument) {
											entries := a.Have(
												"Each matching seed entry belongs to the field",
												"∀i:num. i < 2 * k ⇒ power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)) ∈ K.carrier",
												Simp(Fwd(power_query.PowerQueryEntryDef)),
												By(
													values[2],
													uIn,
													gammaIn,
													etaIn,
													Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)),
													Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
													Read(characteristic_zero.IntegerMapInCarrier, Read(field.RingOn, fieldOn)),
													Read(comm_ring.ZeroIn, Read(field.RingOn, fieldOn))))
											seed := a.Have(
												"Take their finite product",
												"module_sum(K.mul, "+
													"    K.one, "+
													"    {i:num | i < 2 * k}, "+
													"    λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i))) ∈ "+
													"K.carrier",
												BySets(
													entries,
													At(
														Read(finite_sum.ModuleSumIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
														a.Term("λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i))"),
														a.Term("{i:num | i < 2 * k}")),
													num_segment.FiniteBelowStrict))
											z := a.Fix("z")
											degree := a.Assume()
											a.Show(
												"Multiply the evaluations by the seed product",
												By(
													At(evaluations, k, B, K, u, γ, c, w, a.Term("P(y(s))"), q, z),
													fieldOn,
													degree,
													uIn,
													gammaIn,
													values[3],
													seed,
													values[2],
													At(
														Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)),
														a.Term(
															"K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
																"    monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z)))"),
														a.Term(
															"module_sum(K.mul, "+
																"    K.one, "+
																"    {i:num | i < 2 * k}, "+
																"    λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)))"))))
										}))
									formulas := a.Have(
										"Read the output coefficients on the matching slice",
										Statement{
											Binders:    "∀z:prod(num → num, num → num).",
											Hypotheses: []string{"z ∈ «degrees»(«difference»(P(y(s)), q))"},
											Conclusion: "Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), q, z), y(τ))) = " +
												"K.mul(β, " +
												"    K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), " +
												"            monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), " +
												"        module_sum(K.mul, " +
												"            K.one, " +
												"            {i:num | i < 2 * k}, " +
												"            λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)))))",
										},
										By(At(values[5], q), fits, values[0]))
									expanded := a.Have(
										"Distribute the common scalar over the finite sum",
										"X(e).coeff(y) = "+
											"module_sum(K.add, "+
											"    K.zero, "+
											"    «degrees»(«difference»(P(y(s)), q)), "+
											"    λz:prod(num → num, num → num). "+
											"        K.mul(β, "+
											"            K.mul(M(P(y(s)), q, z), "+
											"                K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
											"                        monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), "+
											"                    module_sum(K.mul, "+
											"                        K.one, "+
											"                        {i:num | i < 2 * k}, "+
											"                        λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)))))))",
										Derive(func(a *Argument) {
											summands := a.Have(
												"All weighted products belong to the field",
												Statement{
													Binders:    "∀z:prod(num → num, num → num).",
													Hypotheses: []string{"z ∈ «degrees»(«difference»(P(y(s)), q))"},
													Conclusion: "K.mul(M(P(y(s)), q, z), " +
														"    K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), " +
														"            monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), " +
														"        module_sum(K.mul, " +
														"            K.one, " +
														"            {i:num | i < 2 * k}, " +
														"            λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i))))) ∈ " +
														"K.carrier",
												},
												By(weights, products, Read(comm_ring.MulIn, Read(field.RingOn, fieldOn))))
											a.Show(
												"Use distributivity in the field",
												By(
													finiteDegrees,
													values[1],
													factored,
													summands,
													At(
														Read(ring.LeftDistribSumOn, Read(comm_ring.RingOn, Read(field.RingOn, fieldOn))),
														a.Term(
															"λz:prod(num → num, num → num). "+
																"    K.mul(M(P(y(s)), q, z), "+
																"        K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
																"                monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), "+
																"            module_sum(K.mul, "+
																"                K.one, "+
																"                {i:num | i < 2 * k}, "+
																"                λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)))))"),
														β,
														a.Term("«degrees»(«difference»(P(y(s)), q))"))))
										}))
									same := a.Have(
										"The resulting summands are the weighted output coefficients",
										Statement{
											Binders:    "∀z:prod(num → num, num → num).",
											Hypotheses: []string{"z ∈ «degrees»(«difference»(P(y(s)), q))"},
											Conclusion: "K.mul(β, " +
												"    K.mul(M(P(y(s)), q, z), " +
												"        K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), " +
												"                monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), " +
												"            module_sum(K.mul, " +
												"                K.one, " +
												"                {i:num | i < 2 * k}, " +
												"                λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)))))) = " +
												"K.mul(M(P(y(s)), q, z), Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), q, z), y(τ))))",
										},
										Derive(func(a *Argument) {
											z := a.Fix("z")
											degree := a.Assume()
											coefficient := a.Have(
												"Read the coefficient at this degree",
												"Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), q, z), y(τ))) = "+
													"K.mul(β, "+
													"    K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
													"            monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), "+
													"        module_sum(K.mul, "+
													"            K.one, "+
													"            {i:num | i < 2 * k}, "+
													"            λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i)))))",
												By(At(formulas, z), degree))
											a.Do(coefficient.Rw())
											a.Show(
												"Commute the scalar past the weight",
												By(
													values[1],
													degree,
													At(weights, z),
													At(products, z),
													At(
														Read(comm_monoid.LeftCommOn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
														β,
														a.Term("M(P(y(s)), q, z)"),
														a.Term(
															"K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
																"        monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), "+
																"    module_sum(K.mul, "+
																"        K.one, "+
																"        {i:num | i < 2 * k}, "+
																"        λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i))))"))))
										}))
									a.Show(
										"Replace every summand by its weighted output coefficient",
										By(
											expanded,
											same,
											At(
												finite_sum.ModuleSumCongruence,
												a.Term("K.add"),
												a.Term("K.zero"),
												a.Term("«degrees»(«difference»(P(y(s)), q))"),
												a.Term(
													"λz:prod(num → num, num → num). "+
														"    K.mul(β, "+
														"        K.mul(M(P(y(s)), q, z), "+
														"            K.mul(K.mul(monomial_eval(field_ring(K), w, fst(z)), "+
														"                    monomial_eval(field_ring(K), λi:num. K.mul(u, c(i)), snd(z))), "+
														"                module_sum(K.mul, "+
														"                    K.one, "+
														"                    {i:num | i < 2 * k}, "+
														"                    λi:num. power_query_entry(K, K.mul(u, γ), η, K.zero, q(i), q(i))))))"),
												a.Term(
													"λz:prod(num → num, num → num). "+
														"    K.mul(M(P(y(s)), q, z), Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), q, z), y(τ))))"))))
								}))
							a.Show(
								"Identify the matching sum with the row sum",
								By(diagonal, evaluated))
						})
					a.Otherwise(
						"Some letter asks for too high a power",
						func(a *Argument, tooLarge Fact) {
							absent := a.Have(
								"The input coefficient vanishes",
								"X(e).coeff(y) = K.zero",
								Derive(func(a *Argument) {
									i, above := a.Obtain(
										"Select such a letter",
										"∃i:num. i < 2 * k ∧ ¬(q(i) ≤ P(y(s), i))",
										By(tooLarge))
									entries := a.Have(
										"Each input entry lies in the field",
										"∀i:num. i < 2 * k ⇒ power_query_entry(K, u, η, c(i), P(y(s), i), q(i)) ∈ K.carrier",
										Simp(Fwd(power_query.PowerQueryEntryDef)),
										By(
											values[2],
											values[0],
											uIn,
											gammaIn,
											etaIn,
											Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)),
											Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
											Read(characteristic_zero.IntegerMapInCarrier, Read(field.RingOn, fieldOn)),
											Read(comm_ring.ZeroIn, Read(field.RingOn, fieldOn))))
									zero := a.Have(
										"The selected entry is zero",
										"power_query_entry(K, u, η, c(i), P(y(s), i), q(i)) = K.zero",
										By(
											above,
											At(power_query.PowerQueryEntryDef, K, u, η, a.Term("c(i)"), a.Term("P(y(s), i)"), a.Term("q(i)"))))
									absorbed := a.Have(
										"The product vanishes",
										"module_sum(K.mul, "+
											"    K.one, "+
											"    {i:num | i < 2 * k}, "+
											"    λi:num. power_query_entry(K, u, η, c(i), P(y(s), i), q(i))) = "+
											"K.zero",
										BySets(
											above,
											entries,
											zero,
											At(
												Read(finite_sum.ModuleSumAbsorbing, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
												a.Term("λi:num. power_query_entry(K, u, η, c(i), P(y(s), i), q(i))"),
												a.Term("{i:num | i < 2 * k}"),
												i,
												a.Term("K.zero")),
											Read(comm_ring.MulLeftZeroOn, Read(field.RingOn, fieldOn)),
											num_segment.FiniteBelowStrict))
									a.Show(
										"Substitute the vanishing product",
										By(
											values[4],
											absorbed,
											values[1],
											gammaIn,
											Read(comm_ring.MulRightZeroOn, Read(field.RingOn, fieldOn)),
											Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn)))))
								}))
							missing := a.Have(
								"The row contains no matching exponent",
								"∀a:prod(num → num, prod(num → num, num → num)). a ∈ R(y(s)) ⇒ fst(a) ≠ q",
								Derive(func(a *Argument) {
									a.Fix("a")
									entry := a.Assume()
									data := a.Have(
										"Every exponent in the row fits",
										"fst(a) ∈ H ∧ "+
											"(∀i:num. i < 2 * k ⇒ fst(a)(i) ≤ P(y(s))(i)) ∧ "+
											"snd(a) ∈ «degrees»(«difference»(P(y(s)), fst(a)))",
										BySets(rows, entry))
									a.Show(
										"Exclude the given exponent",
										By(tooLarge, data))
								}))
							empty := a.Have(
								"Every weighted output coefficient vanishes",
								Statement{
									Binders:    "∀a:prod(num → num, prod(num → num, num → num)).",
									Hypotheses: []string{"a ∈ R(y(s))"},
									Conclusion: "K.mul(M(P(y(s)), fst(a), snd(a)), " +
										"    Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ)))) = " +
										"K.zero",
								},
								By(missing, typed, vanishing))
							a.Show(
								"The row sum and the input coefficient are both zero",
								By(
									empty,
									finite,
									absent,
									At(
										Read(finite_sum.ModuleSumIdentity, Read(comm_ring.AddMonoidOn, Read(field.RingOn, fieldOn))),
										a.Term(
											"λa:prod(num → num, prod(num → num, num → num)). "+
												"    K.mul(M(P(y(s)), fst(a), snd(a)), "+
												"        Y(e).coeff(λτ:(num → real). COND(τ = s, φ(y(s), fst(a), snd(a)), y(τ))))"),
										a.Term("R(y(s))"))))
						})
				}))
			a.Show(
				"Apply the restriction at this site with these common integral rows",
				By(

					logAbs,
					site,
					finiteLabels,
					formats,
					valid,
					identity,
					At(
						simultaneous_restriction.SimultaneousRestrictionRows,
						K,
						ν,
						S,
						E,
						s,
						L,
						X,
						Y,
						a.Term("R"),
						a.Term("λv:(num → num). λa:prod(num → num, prod(num → num, num → num)). φ(v, fst(a), snd(a))"),
						a.Term("λv:(num → num). λa:prod(num → num, prod(num → num, num → num)). M(P(v), fst(a), snd(a))"))))
		})
	}),
})}
