package convolution_window

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/registry"
)

// SeedEntry computes the diagonal seed at the zero lift.
// The q factors that supply the error contribute the seed, leaving
// p − q raw factors and the choice of their positions.
var SeedEntry = seedEntryThm{family.Add(registry.ProofEntry{
	Name: "SeedEntry",
	Key:  "prop_9c7cd11c4f1a96d9",
	Reading: "The entry at the zero lift is diagonal: it vanishes off p = q and is " +
		"(uγη)^q on the diagonal. No order between p and q is assumed: where q exceeds p the " +
		"query entry and the binomial coefficient both vanish and the identity holds with " +
		"both sides zero. Nothing is asked of u, γ, η and c beyond membership in the field.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀u γ η c:rational_function(complex). " +
			"∀p q:num.",
		Hypotheses: []string{
			"field_on(K)",
			"u ∈ K.carrier",
			"γ ∈ K.carrier",
			"η ∈ K.carrier",
			"c ∈ K.carrier",
		},
		Conclusion: "«seed»(p, q) = COND(p = q, «power»(u * γ * η, q), K.zero) ∧ " +
			"«power»(γ, q) * power_query_entry(K, u, η, c, p, q) = " +
			"integer_map(field_ring(K), int_of_num(binomial(p, q))) * «power»(u * c, p - q) * «seed»(q, q)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λz:rational_function(complex). λn:num. monoid_pow(K.mul, K.one, z, n)"},
			{Name: "seed", Text: "λi j:num. power_query_entry(K, u * γ, η, K.zero, i, j)"},
			{Name: "binom", Text: "integer_map(field_ring(K), int_of_num(binomial(p, q)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[blockScalar]],
		u, γ, η, c *Expr[blockScalar],
		p, q *Expr[Nat],
		isField field.FieldFact[on.K],
		uIn, γIn, ηIn, cIn Fact,
	) {
		ring := field.RingOn.Read(isField)
		product := comm_ring.MulMonoidOn.Read(ring)
		coefficient := characteristic_zero.IntegerMapOfNum.Read(ring)
		mulPow := comm_monoid.MulPowOn.Read(product)
		scaled := a.Have(
			"The scaled input lies in the field",
			"u * γ ∈ K.carrier",
			By(comm_ring.MulIn.Read(ring), uIn, γIn))
		diagonal := a.Have(
			"On the diagonal the binomial coefficient and the zeroth power of the lift are both one",
			"«seed»(q, q) = «power»(u * γ * η, q)",
			Simp(
				Fwd(power_query.PowerQueryEntryDef),
				Fwd(binomial.Diagonal),
				Fwd(coefficient),
				Fwd(mulPow),
				Fwd(scaled)),
			ByArith(isField, uIn, γIn, ηIn))
		gap := a.TermAs[Nat]("p - q")
		inRange := a.TermAs[Bool]("q ≤ p")
		a.Show(
			"The seed selects equal indices and supplies the error factors",
			SplitConj(
				Case(
					"Only the diagonal survives at the zero lift",
					Derive(func(b *Argument) {
						off := b.Unless(
							b.TermAs[Bool]("p = q"),
							"Equal indices give the diagonal power",
							Given(func(d *Argument, equal Fact) {
								d.Show(
									"Substitute the common index",
									By(diagonal, equal))
							}))
						below := b.Assuming(
							inRange,
							"There are no terms of degree higher than p",
							Given(func(d *Argument, above Fact) {
								d.Show(
									"Both sides vanish by the definition of the entry",
									Simp(Fwd(power_query.PowerQueryEntryDef)),
									Basic())
							}))
						opened := b.Have(
							"Below the diagonal the zero lift enters the entry as a positive power",
							"«seed»(p, q) = "+
								"monoid_pow(K.add, K.zero, K.one, binomial(p, q)) * "+
								"«power»(u * γ, p) * "+
								"«power»(K.zero, p - q) * "+
								"«power»(η, q)",
							Simp(Fwd(power_query.PowerQueryEntryDef), Fwd(coefficient)),
							Basic())
						positive := b.Have(
							"Off the diagonal a positive number of lift factors remains",
							"0 < p - q",
							ByArith(off, below))
						b.Show(
							"The positive power of zero kills the entry",
							ByArith(isField, positive, uIn, γIn, ηIn, opened, comm_ring.ZeroPowOn.Read(ring).At(gap)))
					})),
				Case(
					"Separate the q error factors from the raw power",
					Derive(func(b *Argument) {
						below := b.Assuming(
							inRange,
							"Beyond degree p both expressions vanish",
							Given(func(d *Argument, above Fact) {
								zero := d.Have(
									"There is no choice of q positions among p",
									"binomial(p, q) = 0",
									ByArith(above, binomial.EqZero.At(p, q)))
								vanish := d.Have(
									"The entry has no coefficient above degree p",
									"power_query_entry(K, u, η, c, p, q) = K.zero",
									Simp(Fwd(power_query.PowerQueryEntryDef)),
									Basic())
								d.Show(
									"The zero coefficient matches the zero entry",
									ByArith(
										isField,
										zero,
										vanish,
										diagonal,
										cIn,
										uIn,
										γIn,
										ηIn,
										coefficient.AsFact().At(d.TermAs[Nat]("0"))))
							}))
						total := b.Have(
							"The two groups exhaust the p factors",
							"p - q + q = p",
							ByArith(below))
						powers := b.Have(
							"Split the input power between the two groups",
							"«power»(u, p) = «power»(u, p - q) * «power»(u, q)",
							By(total, uIn, comm_monoid.PowAddOn.Read(product).AsFact().At(u, gap, q)))
						opened := b.Have(
							"At or below degree p the entry is the binomial coefficient times the three powers",
							"power_query_entry(K, u, η, c, p, q) = «binom» * «power»(u, p) * «power»(c, p - q) * «power»(η, q)",
							Simp(Fwd(power_query.PowerQueryEntryDef)),
							Basic())
						binomialIn := b.Have(
							"The binomial coefficient lies in the field",
							"«binom» ∈ K.carrier",
							By(characteristic_zero.IntegerMapInCarrier.Read(ring)))
						seedIn := b.Have(
							"The diagonal seed lies in the field",
							"«seed»(q, q) ∈ K.carrier",
							By(scaled, ηIn, diagonal, comm_ring.MulIn.Read(ring), comm_monoid.PowIn.Read(product)))
						seedSplit := b.Have(
							"The diagonal seed splits into one power of each factor",
							"«seed»(q, q) = «power»(u, q) * «power»(γ, q) * «power»(η, q)",
							ByArith(
								isField,
								uIn,
								γIn,
								ηIn,
								scaled,
								diagonal,
								mulPow.AsFact().At(b.TermAs[blockScalar]("u * γ"), η, q),
								mulPow.AsFact().At(u, γ, q)))
						b.Show(
							"Pair the residual inputs with c and the others with γ and η",
							CalcEq(
								Leg(
									b.TermAs[blockScalar](
										"«binom» * "+
											"«power»(u, p - q) * "+
											"«power»(c, p - q) * "+
											"(«power»(u, q) * «power»(γ, q) * «power»(η, q))"),
									"Open the entry and split the input power at q",
									ByArith(isField, cIn, uIn, γIn, ηIn, binomialIn, opened, powers)),
								FinalLeg(
									"Regroup the residual inputs with c and the correction factors into the seed",
									ByArith(
										isField,
										cIn,
										uIn,
										γIn,
										ηIn,
										binomialIn,
										seedIn,
										seedSplit,
										mulPow.AsFact().At(u, c, gap)))))
					}))))
	}),
})}

// SeedColumn factors a scaled query column through the diagonal
// seed. Multiplying the entry identities collects the binomial coefficients
// and evaluates the residual monomial at the scaled lifts.
var SeedColumn = seedColumnThm{family.Add(registry.ProofEntry{
	Name: "SeedColumn",
	Key:  "prop_d2465422989769b5",
	Reading: "The column runs over the 2k input variables «convVars»; the support hypothesis " +
		"says the residual exponents p − q vanish off them, which is what lets the residual " +
		"monomial be read as the product of the residual powers over the variables. The entries " +
		"are taken at (p(i), q(i)) with the lift c(i) and the seeds at (q(i), q(i)) with the " +
		"multiplier u · γ and the zero lift; no order between p(i) and q(i) is assumed, since " +
		"where q(i) exceeds p(i) the entry and its binomial coefficient both vanish.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀k:num. " +
			"∀u γ η:rational_function(complex). " +
			"∀c:(num → rational_function(complex)). " +
			"∀p q:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"u ∈ K.carrier",
			"γ ∈ K.carrier",
			"η ∈ K.carrier",
			"∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier",
			"fun_support(0, «gap») ⊆ «convVars»",
		},
		Conclusion: "«power»(γ, Σ_{i<2 * k} q(i)) * «prod»(«entry») = " +
			"«prod»(«choose») * monomial_eval(field_ring(K), λi:num. u * c(i), «gap») * «prod»(«seed»)",
		Abbrev: Abbrev{
			{Name: "prod", Text: "λf:(num → rational_function(complex)). " +
				"    module_sum(K.mul, K.one, «convVars», f)"},
			{Name: "power", Text: "λx:rational_function(complex). λn:num. monoid_pow(K.mul, K.one, x, n)"},
			{Name: "scale", Text: "λi:num. «power»(γ, q(i))"},
			{Name: "entry", Text: "λi:num. power_query_entry(K, u, η, c(i), p(i), q(i))"},
			{Name: "choose", Text: "λi:num. integer_map(field_ring(K), int_of_num(binomial(p(i), q(i))))"},
			{Name: "gap", Text: "λi:num. p(i) - q(i)"},
			{Name: "raw", Text: "λi:num. «power»(u * c(i), «gap»(i))"},
			{Name: "seed", Text: "λi:num. power_query_entry(K, u * γ, η, K.zero, q(i), q(i))"},
			{Name: "weight", Text: "λi:num. «choose»(i) * «raw»(i)"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[blockScalar]],
			k *Expr[Nat],
			u, γ, η *Expr[blockScalar],
			c *Arrow[Nat, blockScalar],
			p, q *Arrow[Nat, Nat],
			isField field.FieldFact[on.K],
			uIn, γIn, ηIn, lifts, supported Fact,
		) {
			ring := field.RingOn.Read(isField)
			product := comm_ring.MulMonoidOn.Read(ring)
			mulIn := comm_ring.MulIn.Read(ring)
			powIn := comm_monoid.PowIn.Read(product)
			integerIn := characteristic_zero.IntegerMapInCarrier.Read(ring)
			zeroIn := comm_ring.ZeroIn.Read(ring)
			inputs := a.Have(
				"The scale and the query entry are field elements at every coordinate",
				"∀i:num. i < 2 * k ⇒ «scale»(i) ∈ K.carrier ∧ «entry»(i) ∈ K.carrier",
				Simp(Fwd(power_query.PowerQueryEntryDef)),
				By(mulIn, powIn, integerIn, zeroIn, lifts, uIn, γIn, ηIn))
			factors := a.Have(
				"The binomial coefficient and the residual power lie in the field",
				"∀i:num. i < 2 * k ⇒ «choose»(i) ∈ K.carrier ∧ «raw»(i) ∈ K.carrier",
				By(mulIn, powIn, integerIn, lifts, uIn))
			outputs := a.Have(
				"Their product and the diagonal seed also lie in the field",
				"∀i:num. i < 2 * k ⇒ «weight»(i) ∈ K.carrier ∧ «seed»(i) ∈ K.carrier",
				Simp(Fwd(power_query.PowerQueryEntryDef)),
				By(mulIn, powIn, integerIn, zeroIn, factors, uIn, γIn, ηIn))

			variables := a.TermAs[Set[Nat]]("«convVars»")
			raw := a.TermAs[Fun[Nat, blockScalar]]("«raw»")
			units := a.Have(
				"The residual exponent vanishes at every omitted position",
				"∀i:num. i ∈ «convVars» ∧ i ∉ fun_support(0, «gap») ⇒ «raw»(i) = K.one",
				BySets(comm_monoid.MonoidPowDef))
			residual := a.Have(
				"Inserting the unit factors gives the product over all variables",
				"monomial_eval(field_ring(K), λi:num. u * c(i), «gap») = «prod»(«raw»)",
				Simp(Fwd(polynomial_algebra_evaluation.MonomialEvalDef)),
				By(
					factors,
					supported,
					units,
					num_segment.FiniteBelowStrict,
					finite_sum.ModuleSumSupport.Read(product).At(
						variables, a.TermAs[Set[Nat]]("fun_support(0, «gap»)"), raw)))

			pointwise := a.Have(
				"Each scaled entry is the diagonal seed times its weight",
				"∀i:num. i < 2 * k ⇒ «scale»(i) * «entry»(i) = «weight»(i) * «seed»(i)",
				By(isField, lifts, uIn, γIn, ηIn, SeedEntry))
			column := a.Have(
				"Multiply the entry identities over both blocks",
				"«prod»(λi:num. «scale»(i) * «entry»(i)) = «prod»(λi:num. «weight»(i) * «seed»(i))",
				By(pointwise, finite_sum.ModuleSumCongruence))
			split := finite_sum.ModuleSumAdd.Read(product)
			scale := a.TermAs[Fun[Nat, blockScalar]]("«scale»")
			entry := a.TermAs[Fun[Nat, blockScalar]]("«entry»")
			weight := a.TermAs[Fun[Nat, blockScalar]]("«weight»")
			seed := a.TermAs[Fun[Nat, blockScalar]]("«seed»")
			choose := a.TermAs[Fun[Nat, blockScalar]]("«choose»")
			a.Show(
				"Add the exponents of γ and separate the coefficients, residual powers and seeds",
				CalcEq(
					Leg(
						a.TermAs[blockScalar]("«prod»(«scale») * «prod»(«entry»)"),
						"The power of γ at the total correction is the product of the scales",
						By(
							γIn,
							num_segment.FiniteBelowStrict,
							finite_sum.PowNatSum.Read(product).AsFact().At(γ, variables, q))),
					Leg(
						a.TermAs[blockScalar]("«prod»(λi:num. «scale»(i) * «entry»(i))"),
						"Merge the scales and the entries into one column",
						By(inputs, num_segment.FiniteBelowStrict, split.At(variables, scale, entry))),
					Leg(
						a.TermAs[blockScalar]("«prod»(λi:num. «weight»(i) * «seed»(i))"),
						"Apply the entry identities",
						By(column)),
					Leg(
						a.TermAs[blockScalar]("«prod»(«weight») * «prod»(«seed»)"),
						"Separate the seeds from their weights",
						By(outputs, num_segment.FiniteBelowStrict, split.At(variables, weight, seed))),
					Leg(
						a.TermAs[blockScalar]("«prod»(«choose») * «prod»(«raw») * «prod»(«seed»)"),
						"Separate the binomial coefficients from the residual powers",
						By(factors, num_segment.FiniteBelowStrict, split.At(variables, choose, raw))),
					FinalLeg(
						"The residual powers multiply to the residual monomial",
						By(residual))))
		}),
})}
