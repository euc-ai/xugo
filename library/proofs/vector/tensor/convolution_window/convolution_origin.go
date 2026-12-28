package convolution_window

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/registry"
)

// OriginEvaluation recovers powers of a corrected lift by
// evaluating the error leg at a single integral scalar. The scalar is
// fixed before choosing the truncation or the output exponent.
var OriginEvaluation = originEvaluationThm{family.Add(registry.ProofEntry{
	Name: "OriginEvaluation",
	Key:  "prop_67ee9bdae753af5b",
	Reading: "The error leg of the query with the multiplier v, the precision η and the " +
		"lift c sums the powers of a scalar δ against the entries at (w, r) over the r below " +
		"the truncation L; the correction δ = (d − c) / η is one field element, chosen " +
		"before L and w. The hypothesis on d − c, zero or of log-absolute value at most " +
		"ν(η), is what makes δ integral, and η ≠ 0 is what lets it be divided by; no sign of " +
		"ν(η) is needed, and w < L keeps every binomial term of the expansion inside the leg.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀ν:(rational_function(complex) → real). " +
			"∀η v c d:rational_function(complex).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"η ∈ K.carrier",
			"v ∈ K.carrier",
			"c ∈ K.carrier",
			"d ∈ K.carrier",
			"η ≠ K.zero",
			"d - c = K.zero ∨ ν(d - c) ≤ ν(η)",
		},
		Conclusion: "∃δ:rational_function(complex). " +
			"    δ ∈ K.carrier ∧ " +
			"    (δ = K.zero ∨ ν(δ) ≤ &0) ∧ " +
			"    (∀L w:num. w < L ⇒ «sumOf»(«below»(L), «terms»(δ, w)) = «power»(v * d, w))",
		Abbrev: Abbrev{
			{Name: "power", Text: "λx:rational_function(complex). λn:num. monoid_pow(K.mul, K.one, x, n)"},
			{Name: "terms", Text: "λz:rational_function(complex). λn r:num. " +
				"    K.mul(«power»(z, r), power_query_entry(K, v, η, c, n, r))"},
			{Name: "below", Text: "λm:num. {i:num | i < m}"},
			{Name: "binom", Text: "λr:num. monoid_pow(K.add, K.zero, K.one, binomial(w, r))"},
			{Name: "binomialTerm", Text: "λr:num. " +
				"    K.mul(K.mul(«binom»(r), «power»(K.mul(η, δ), r)), «power»(c, w - r))"},
			{Name: "sumOf", Text: "λs:set(num). λf:(num → rational_function(complex)). " +
				"    module_sum(K.add, K.zero, s, f)"},
			{Name: "quotient", Text: "K.mul(K.inv(η), K.sub(d, c))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			evaluate := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(rational_function(complex)). " +
					"∀η v c δ:rational_function(complex). " +
					"∀L w:num.",
				Hypotheses: []string{
					"field_on(K)",
					"η ∈ K.carrier",
					"v ∈ K.carrier",
					"c ∈ K.carrier",
					"δ ∈ K.carrier",
					"w < L",
				},
				Conclusion: "«sumOf»(«below»(L), «terms»(δ, w)) = «power»(v * (η * δ + c), w)",
			}, func(
				a *Argument,
				K *Expr[FieldOps[blockScalar]],
				η, v, c, δ *Expr[blockScalar],
				L, w *Expr[Nat],
				isField field.FieldFact[on.K],
				ηIn, vIn, cIn, δIn, retained Fact,
			) {
				R := field.RingOn.Read(isField)
				sums := comm_ring.AddMonoidOn.Read(R)
				products := comm_ring.MulMonoidOn.Read(R)
				mulIn := comm_ring.MulIn.Read(R)
				powIn := comm_monoid.PowIn.Read(products)
				mulPow := comm_monoid.MulPowOn.Read(products)
				ringFact := comm_ring.RingOn.Read(R)

				support := a.Have(
					"All degrees through w lie inside the truncation",
					"0 .. w ⊆ «below»(L)",
					Simp(Fwd(set_basic.SubsetDef)),
					ByArith(retained))
				active := a.Have(
					"The r error factors pair with r copies of δ",
					"∀r:num. r ≤ w ⇒ «terms»(δ, w, r) = «power»(v, w) * «binomialTerm»(r)",
					Derive(func(b *Argument) {
						r := b.FixAs[Nat]("r")
						b.Assume()
						opened := b.Have(
							"At degree r below w the entry is the binomial coefficient times the three powers",
							"power_query_entry(K, v, η, c, w, r) = "+
								"«binom»(r) * «power»(v, w) * «power»(c, w - r) * «power»(η, r)",
							Simp(Fwd(power_query.PowerQueryEntryDef), Fwd(characteristic_zero.IntegerMapOfNum.Read(R))),
							Basic())
						b.Show(
							"Separate the common power of v and pair the powers of η and δ",
							ByArith(isField, cIn, vIn, δIn, ηIn, opened, mulPow.AsFact().At(η, δ, r)))
					}))
				vanish := a.Have(
					"The query has no coefficients above degree w",
					"∀r:num. ¬(r ≤ w) ⇒ «terms»(δ, w, r) = K.zero",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("r")
						b.Assume()
						opened := b.Have(
							"Above degree w the entry is zero by its defining cutoff",
							"power_query_entry(K, v, η, c, w, r) = K.zero",
							Simp(Fwd(power_query.PowerQueryEntryDef)),
							Basic())
						b.Show(
							"The zero entry kills the term",
							ByArith(isField, δIn, opened))
					}))
				factors := a.Have(
					"The correction and the common power lie in the field",
					"η * δ ∈ K.carrier ∧ «power»(v, w) ∈ K.carrier",
					By(vIn, δIn, ηIn, mulIn, powIn))
				binomialIn := a.Have(
					"Every binomial term belongs to the field",
					"∀r:num. «binomialTerm»(r) ∈ K.carrier",
					By(cIn, factors, mulIn, powIn, comm_ring.OneIn.Read(R), comm_monoid.PowIn.Read(sums)))
				power := a.TermAs[blockScalar]("«power»(v, w)")
				termsIn := a.Have(
					"Each evaluated entry is a scaled binomial term or zero",
					"∀r:num. «terms»(δ, w, r) ∈ K.carrier",
					Derive(func(b *Argument) {
						r := b.FixAs[Nat]("r")
						b.Show(
							"Both possibilities give field elements",
							By(
								binomialIn.At(r),
								vanish.At(r),
								active.At(r),
								factors,
								mulIn.AsFact().At(power, b.TermAs[blockScalar]("«binomialTerm»(r)")),
								comm_ring.ZeroIn.Read(R)))
					}))
				outside := a.Have(
					"Only the initial segment contributes",
					"∀r:num. r ∈ «below»(L) ∧ r ∉ 0 .. w ⇒ «terms»(δ, w, r) = K.zero",
					ByArith(vanish))
				indices := a.TermAs[Set[Nat]]("0 .. w")
				correction := a.TermAs[blockScalar]("η * δ")
				expansion := a.Have(
					"The binomial sum evaluates the corrected lift",
					"«power»(η * δ + c, w) = «sumOf»(0 .. w, «binomialTerm»)",
					By(
						cIn,
						factors,
						comm_ring.MulCommOn.Read(R).AsFact().At(correction, c),
						ring.BinomialTheoremCommuting.Read(ringFact).AsFact().At(correction, c, w)))
				a.Show(
					"Evaluate the finite error leg",
					CalcEq(
						Leg(
							a.TermAs[blockScalar]("«sumOf»(0 .. w, «terms»(δ, w))"),
							"Discard degrees above w",
							By(
								termsIn,
								outside,
								support,
								num_segment.FiniteBelowStrict.At(L),
								finite_sum.ModuleSumSupport.Read(sums).At(
									a.TermAs[Set[Nat]]("«below»(L)"), indices, a.TermAs[Fun[Nat, blockScalar]]("«terms»(δ, w)")))),
						Leg(
							a.TermAs[blockScalar]("«sumOf»(0 .. w, λr:num. «power»(v, w) * «binomialTerm»(r))"),
							"Read the remaining coefficients",
							By(active, num_segment.MembershipFromZero, finite_sum.ModuleSumCongruence)),
						Leg(
							a.TermAs[blockScalar]("«power»(v, w) * «sumOf»(0 .. w, «binomialTerm»)"),
							"Take the common power of v outside the sum",
							Symm(),
							By(
								binomialIn,
								factors,
								num_segment.Finite,
								ring.LeftDistribSumOn.Read(ringFact).AsFact().At(
									indices, power, a.TermAs[Fun[Nat, blockScalar]]("«binomialTerm»")))),
						FinalLeg(
							"Combine the two powers after binomial expansion",
							By(
								expansion,
								cIn,
								vIn,
								factors,
								comm_ring.AddIn.Read(R).AsFact().At(correction, c),
								mulPow.AsFact().At(v, a.TermAs[blockScalar]("η * δ + c"), w)))))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[blockScalar]],
				ν *Arrow[blockScalar, Real],
				η, v, c, d *Expr[blockScalar],
				valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
				ηIn, vIn, cIn, dIn, nonzero, close Fact,
			) {
				isField := ultrametric_log_abs.LogAbsField.Read(valuation)
				R := field.RingOn.Read(isField)
				δ := a.TermAs[blockScalar]("«quotient»")
				difference := a.Have(
					"Dividing the discrepancy by η gives an exact correction",
					"«quotient» ∈ K.carrier ∧ η * «quotient» = d - c",
					SplitConj(
						Case(
							"Take the quotient in the field",
							By(cIn, dIn, ηIn, comm_ring.MulIn.Read(R), field.InvIn.Read(isField), comm_ring.SubIn.Read(R))),
						Case(
							"Multiplication by the nonzero precision recovers the discrepancy",
							ByArith(isField, nonzero, cIn, dIn, ηIn))))
				integral := a.Have(
					"For nonzero discrepancy, ν(δ) = ν(d − c) − ν(η) ≤ 0",
					"«quotient» = K.zero ∨ ν(«quotient») ≤ &0",
					ByArith(
						nonzero,
						ηIn,
						difference,
						close,
						field.MulEqZeroOn.Read(isField).AsFact().At(η, δ),
						ultrametric_log_abs.LogAbsProduct.Read(valuation).AsFact().At(η, δ)))
				lift := a.Have(
					"The corrected lift is d",
					"η * «quotient» + c = d",
					ByArith(isField, nonzero, cIn, dIn, ηIn))
				a.Take(δ)
				a.Show(
					"One integral correction works for every truncation",
					SplitConj(
						Case(
							"The evaluation point is integral",
							By(difference, integral)),
						Case(
							"Every retained power evaluates at d",
							Derive(func(b *Argument) {
								L, w := b.FixAs[Nat]("L"), b.FixAs[Nat]("w")
								retained := b.Assume()
								b.Show(
									"Use the binomial identity at the chosen correction",
									By(isField, retained, lift, cIn, vIn, ηIn, difference, At(evaluate, K, η, v, c, δ, L, w)))
							}))))
			})
		}),
})}
