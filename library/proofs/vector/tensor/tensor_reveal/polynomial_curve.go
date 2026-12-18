// polynomial_curve.go — the borrowed diagonal curve: a family of monomials whose value at zero keeps
// the selected degree-zero coefficients and whose every nonzero value is a weighted restriction of
// the source with a borrowed numbered diagonal.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// borrowedDiagonalCurve builds a coordinatewise polynomial family from a projection,
// a Fourier phase, and local positive and negative degree contributions. The degree need
// only be nonnegative on the selected nonzero coefficients of the source tensor.
var borrowedDiagonalCurve = borrowedDiagonalCurveThm{family.Add(registry.ProofEntry{
	Name: "borrowedDiagonalCurve",
	Key:  "prop_db1c33f156b142b0",
	Build: family.Sections(Statement{
		Binders: "∀R:field_on(A). " +
			"∀J S:set(B). " +
			"∀s₀:B. " +
			"∀U V:site_tensor(A, B). " +
			"∀p:(B → (num → num) → num → num). " +
			"∀plus minus alpha:(B → (num → num) → num). " +
			"∀L N:num. " +
			"∀ω k:A.",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"s₀ ∈ S",
			"site_tensor_on(field_ring(R), J, U)",
			"site_tensor_on(field_ring(R), J, V)",
			"L ≤ N",
			"ω ∈ R.carrier",
			"k ∈ R.carrier",
			"k ≠ R.zero",
			"∀s:B. ∀l:(num → num). s ∉ S ⇒ alpha(s, l) = 0",
			"∀y:(B → num → num). " +
				"    y ∈ «curveOutputWords» ⇒ " +
				"    «curveProjectedWord»(y) ∈ «curveInputWords» ∧ " +
				"    («curveMask»(y) ∧ «curveProjectedCoeff»(y) ≠ R.zero ⇒ " +
				"        Σ_{s∈J} minus(s, y(s)) ≤ Σ_{s∈J} plus(s, y(s))) ∧ " +
				"    V.coeff(y) = " +
				"    COND(«curveMask»(y) ∧ «curveDegree»(y) = 0, «curveProjectedCoeff»(y), R.zero) ∧ " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        {j:num | j < L}, " +
				"        λj:num. «curvePower»(ω, j * Σ_{s∈J} alpha(s, y(s)))) = " +
				"    COND(«curveMask»(y), k, R.zero)",
		},
		Conclusion: "(∀y:(B → num → num). " +
			"    polynomial_over(R.carrier, «curvePolynomial»(y)) ∧ " +
			"    polynomial_eval(«curvePolynomial»(y), R.zero) = V.coeff(y)) ∧ " +
			"(∀t:A. " +
			"    t ∈ R.carrier ∧ t ≠ R.zero ⇒ " +
			"    site_restriction(field_ring(R), " +
			"        J, " +
			"        «curveAt»(t), " +
			"        site_product(field_ring(R), U, site_diagonal(field_ring(R), S, number_labels(N)))))",
		Abbrev: Abbrev{
			{Name: "curveInputWords", Text: "indexed_functions(J, λs:B. λi:num. 0, U.labels)"},
			{Name: "curveOutputWords", Text: "indexed_functions(J, λs:B. λi:num. 0, V.labels)"},
			{Name: "curveProjectedWord", Text: "λy:(B → num → num). λs:B. p(s, y(s))"},
			{Name: "curveProjectedCoeff", Text: "λy:(B → num → num). U.coeff(«curveProjectedWord»(y))"},
			{Name: "curveDegree", Text: "λy:(B → num → num). Σ_{s∈J} plus(s, y(s)) - (Σ_{s∈J} minus(s, y(s)))"},
			{Name: "curveMask", Text: "λy:(B → num → num). Σ_{s∈J} alpha(s, y(s)) = L"},
			{Name: "curveScale", Text: "λy:(B → num → num). " +
				"    COND(y ∈ «curveOutputWords» ∧ «curveMask»(y), «curveProjectedCoeff»(y), R.zero)"},
			{Name: "curvePolynomial", Text: "λy:(B → num → num). " +
				"    vec_scalar_mul(R.mul, «curveScale»(y), basis_vector(R.zero, R.one, «curveDegree»(y)))"},
			{Name: "curveEvaluation", Text: "λt:A. λy:(B → num → num). " +
				"    polynomial_eval(«curvePolynomial»(y), t)"},
			{Name: "curveAt", Text: "λt:A. site_tensor_of(V.labels, «curveEvaluation»(t))"},
			{Name: "curvePower", Text: "λu:A. λn:num. monoid_pow(R.mul, R.one, u, n)"},
			// The factor at the pivot s₀ is k⁻¹ for j < L and zero from L on: it scales the Fourier
			// sum, which is k at a selected word, to one, and cuts the borrowed index j < N down to
			// the Fourier length.
			{Name: "curveLocalWeight", Text: "λt:A. λs:B. λl:(num → num). λj:num. " +
				"    «curvePower»(t, plus(s, l)) * " +
				"    «curvePower»(R.inv(t), minus(s, l)) * " +
				"    «curvePower»(ω, j * alpha(s, l)) * " +
				"    COND(s = s₀, COND(j < L, R.inv(k), R.zero), R.one)"},
			{Name: "curveContraction", Text: "λt:A. λy:(B → num → num). " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        {j:num | j < N}, " +
				"        λj:num. " +
				"            module_sum(R.mul, R.one, J, λs:B. «curveLocalWeight»(t, s, y(s), j)) * " +
				"            «curveProjectedCoeff»(y))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		weightedRestriction := weightedBorrowedDiagonal(ctx)
		normalizedWeights := normalizedLocalWeights(ctx)
		monomial := coordinateMonomial(ctx)
		withCoordinates := tensorWithCoordinates(ctx)
		return ctx.Theorem(headline, func(a *Argument, R field.FieldFact[on.R], J, S *Expr[Set[B]], s0 *Expr[B], U, V *Expr[SiteTensor[A, B]],
			p *Expr[Fun3[B, Fun[Nat, Nat], Nat, Nat]], plus, minus, alpha *Arrow2[B, Fun[Nat, Nat], Nat],
			L, N *Expr[Nat], ω, k *Expr[A], finiteSites, sharedSites, pivotShared, sourceFormat,
			targetFormat, lengthBound, rootIn, numeralIn, nonzeroNumeral, phaseSupport, wordData Fact,
		) {
			ops := a.TermAs[RingOps[A]]("field_ring(R)")
			ringLaw := field.RingOn.Read(R)
			multiplicative := comm_ring.MulMonoidOn.Read(ringLaw)
			normalizer := a.TermAs[A]("R.inv(k)")
			normalizerLaw := a.Have(
				"the inverse of the nonzero numeral lies in the field and cancels it",
				"R.inv(k) ∈ R.carrier ∧ k * R.inv(k) = R.one",
				By(numeralIn, nonzeroNumeral, field.InvIn.Read(R), field.MulRightInverseOn.Read(R)))
			pivotInSites := a.Have(
				"the distinguished site is among J",
				"s₀ ∈ J",
				BySets(sharedSites, pivotShared))
			nonemptyShared := a.Have(
				"the borrowed diagonal has a shared site",
				"S ≠ ∅",
				BySets(pivotShared))
			scaleIn := a.Have(
				"the selected coefficients belong to the ring",
				"∀y:(B → num → num). «curveScale»(y) ∈ R.carrier",
				By(ringLaw, sourceFormat, comm_ring.ZeroIn.Read(ringLaw), At(site_tensor.OnCoeffIn, ops, J, U)))
			monomialEvaluation := a.Have(
				"each coordinate is a monomial with its declared coefficient and degree",
				"∀y:(B → num → num). "+
					"    polynomial_over(R.carrier, «curvePolynomial»(y)) ∧ "+
					"    polynomial_eval(«curvePolynomial»(y), R.zero) = "+
					"    COND(«curveDegree»(y) = 0, «curveScale»(y), R.zero) ∧ "+
					"    (∀t:A. "+
					"        t ∈ R.carrier ⇒ "+
					"        «curveEvaluation»(t, y) = «curveScale»(y) * «curvePower»(t, «curveDegree»(y)))",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					scale := b.TermAs[A]("«curveScale»(y)")
					degree := b.TermAs[Nat]("«curveDegree»(y)")
					b.Show(
						"the coordinate is the monomial of its scale and degree",
						By(ringLaw, scaleIn.At(y), At(monomial, ops, scale, degree)))
				}))
			a.Show(
				"the curve starts at V and every nonzero value is a weighted restriction",
				SplitConj(
					Case(
						"at zero, only the selected degree-zero coefficients survive",
						Derive(func(b *Argument) {
							y := b.FixAs[Fun2[B, Nat, Nat]]("y")
							b.Cases(b.TermAs[Bool]("y ∈ «curveOutputWords»"))
							b.When(
								"an indexed word reads its specified coefficient",
								func(c *Argument, inFormat Fact) {
									c.Show(
										"the phase and zero-degree tests yield the target entry",
										By(inFormat, wordData.At(y), monomialEvaluation.At(y)))
								})
							b.Otherwise(
								"all other words have coefficient zero",
								func(c *Argument, offFormat Fact) {
									c.Show(
										"the constant term and the target coefficient both vanish",
										By(offFormat, targetFormat, monomialEvaluation.At(y), site_tensor.OnOffChoiceZero.At(ops, J, V, y)))
								})
						})),
					Case(
						"at a nonzero parameter, contract against the borrowed diagonal",
						Derive(func(b *Argument) {
							t := b.FixAs[A]("t")
							parameter := b.Assume()
							inverse := b.TermAs[A]("R.inv(t)")
							inverseLaw := b.Have(
								"the inverse parameter lies in the ring and cancels the parameter",
								"R.inv(t) ∈ R.carrier ∧ t * R.inv(t) = R.one",
								By(parameter, field.InvIn.Read(R), field.MulRightInverseOn.Read(R)))
							evaluate := b.TermAs[Fun[Fun2[B, Nat, Nat], A]]("«curveEvaluation»(t)")
							value := b.TermAs[SiteTensor[A, B]]("«curveAt»(t)")
							labels := b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("V.labels")
							coordinates := b.Have(
								"evaluated coordinates belong to the ring and vanish off the target format",
								"∀y:(B → num → num). "+
									"    «curveEvaluation»(t, y) ∈ R.carrier ∧ "+
									"    (y ∉ «curveOutputWords» ⇒ «curveEvaluation»(t, y) = R.zero)",
								Derive(func(c *Argument) {
									y := c.FixAs[Fun2[B, Nat, Nat]]("y")
									degree := c.TermAs[Nat]("«curveDegree»(y)")
									power := c.TermAs[A]("«curvePower»(t, «curveDegree»(y))")
									c.Show(
										"evaluate the monomial and use the zero coefficient outside the format",
										By(
											parameter,
											monomialEvaluation.At(y),
											scaleIn.At(y),
											At(comm_monoid.PowIn.Read(multiplicative), t, degree),
											comm_ring.MulIn.Read(ringLaw),
											At(comm_ring.MulLeftZeroOn.Read(ringLaw), power)))
								}))
							valueFormat := b.Have(
								"the evaluated tensor keeps the target format",
								"site_tensor_on(field_ring(R), J, «curveAt»(t))",
								By(targetFormat, coordinates, At(withCoordinates, ops, J, V, evaluate)))
							weights := b.Have(
								"the local weights are ring elements and are independent of the borrowed index away from S",
								"∀s:B. ∀l:(num → num). ∀j:num. "+
									"    «curveLocalWeight»(t, s, l, j) ∈ R.carrier ∧ "+
									"    (s ∉ S ⇒ «curveLocalWeight»(t, s, l, j) = «curveLocalWeight»(t, s, l, 0))",
								Derive(func(c *Argument) {
									s := c.FixAs[B]("s")
									l := c.FixAs[Fun[Nat, Nat]]("l")
									c.FixAs[Nat]("j")
									pivotFactorIn := c.Have(
										"the correction at the distinguished site uses only ring elements",
										"COND(s = s₀, COND(j < L, R.inv(k), R.zero), R.one) ∈ R.carrier",
										By(normalizerLaw, comm_ring.ZeroIn.Read(ringLaw), comm_ring.OneIn.Read(ringLaw)))
									c.Show(
										"multiply the degree factors, phase, and correction",
										SplitConj(
											Case(
												"each factor is a ring element",
												By(
													parameter,
													inverseLaw,
													rootIn,
													pivotFactorIn,
													At(comm_monoid.PowIn.Read(multiplicative), t, plus.Apply(s, l)),
													At(comm_monoid.PowIn.Read(multiplicative), inverse, minus.Apply(s, l)),
													At(comm_monoid.PowIn.Read(multiplicative), ω, c.TermAs[Nat]("j * alpha(s, l)")),
													comm_ring.MulIn.Read(ringLaw))),
											Case(
												"off S the phase and correction contribute no dependence on j",
												Derive(func(d *Argument) {
													offShared := d.Assume()
													d.Show(
														"the phase exponent is zero for every borrowed label",
														By(phaseSupport.At(s, l), offShared, pivotShared, nat_arith.MulZero))
												})),
										))
								}))
							contraction := b.Have(
								"each output word projects to an input word and has the contracted entry",
								Statement{
									Binders: "∀y:(B → num → num).",
									Hypotheses: []string{
										"y ∈ «curveOutputWords»",
									},
									Conclusion: "«curveProjectedWord»(y) ∈ «curveInputWords» ∧ " +
										"«curveAt»(t).coeff(y) = «curveContraction»(t, y)",
								},
								Derive(func(c *Argument) {
									y := c.FixAs[Fun2[B, Nat, Nat]]("y")
									inFormat := c.Assume()
									coefficient := c.TermAs[A]("«curveProjectedCoeff»(y)")
									degree := c.TermAs[Nat]("«curveDegree»(y)")
									power := c.TermAs[A]("«curvePower»(t, «curveDegree»(y))")
									coefficientIn := c.Have(
										"the projected source coefficient belongs to the ring",
										"«curveProjectedCoeff»(y) ∈ R.carrier",
										By(
											ringLaw,
											sourceFormat,
											site_tensor.OnCoeffIn.At(ops, J, U, c.TermAs[Fun2[B, Nat, Nat]]("«curveProjectedWord»(y)"))))
									degreeLaw := c.Have(
										"on nonzero selected coefficients the signed degree is the actual difference",
										Statement{
											Hypotheses: []string{
												"«curveMask»(y)",
												"«curveProjectedCoeff»(y) ≠ R.zero",
											},
											Conclusion: "Σ_{s∈J} plus(s, y(s)) = «curveDegree»(y) + Σ_{s∈J} minus(s, y(s))",
										},
										ByArith(inFormat, wordData.At(y)))
									folded := c.Have(
										"the weighted contraction is the selected monomial value",
										"«curveContraction»(t, y) = "+
											"COND(«curveMask»(y), «curvePower»(t, «curveDegree»(y)) * «curveProjectedCoeff»(y), R.zero)",
										By(
											ringLaw,
											finiteSites,
											pivotInSites,
											parameter,
											inverseLaw,
											rootIn,
											normalizerLaw,
											numeralIn,
											coefficientIn,
											lengthBound,
											inFormat,
											wordData.At(y),
											degreeLaw,
											At(normalizedWeights, ops, J, s0, t, inverse, ω, normalizer, k, coefficient,
												c.TermAs[Fun[B, Nat]]("λs:B. plus(s, y(s))"), c.TermAs[Fun[B, Nat]]("λs:B. minus(s, y(s))"),
												c.TermAs[Fun[B, Nat]]("λs:B. alpha(s, y(s))"), L, N, degree, c.TermAs[Bool]("«curveMask»(y)"))))
									c.Show(
										"retain the projected word and identify the two coordinate readings",
										SplitConj(
											Case(
												"the projected word is in the source format",
												By(inFormat, wordData.At(y))),
											Case(
												"the contraction gives the evaluated coordinate",
												By(
													inFormat,
													folded,
													coefficientIn,
													parameter,
													monomialEvaluation.At(y),
													site_tensor.SiteCoeffDef,
													At(comm_monoid.PowIn.Read(multiplicative), t, degree),
													At(comm_ring.MulCommOn.Read(ringLaw), coefficient, power),
													At(comm_ring.MulLeftZeroOn.Read(ringLaw), power))),
										))
								}))
							sameLabels := b.Have(
								"the evaluated tensor uses V's labels",
								"«curveAt»(t).labels = V.labels",
								By(site_tensor.SiteLabelsDef.At(labels, evaluate)))
							b.Show(
								"apply the weighted diagonal restriction in the target format",
								By(
									ringLaw,
									finiteSites,
									sharedSites,
									nonemptyShared,
									valueFormat,
									sourceFormat,
									weights,
									contraction,
									sameLabels,
									At(weightedRestriction, ops, J, S, value, U, N, p,
										b.TermAs[Fun3[B, Fun[Nat, Nat], Nat, A]]("«curveLocalWeight»(t)"))))
						})),
				))
		})
	}),
})}

// restrictionOnMatrixSupport reindexes a matrix contraction by the words that can contribute.
func restrictionOnMatrixSupport(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀N:num. " +
			"∀M:(B → (num → num) → (num → num) → A). " +
			"∀p:((B → num → num) → num → B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀s:B. ∀v u:(num → num). M(s, v, u) ∈ R.carrier",
			"∀y:(B → num → num). " +
				"    y ∈ «words»(T) ⇒ " +
				"    injective_on(«matrixRestrictionIndices», p(y)) ∧ " +
				"    image(p(y), «matrixRestrictionIndices») ⊆ «words»(U) ∧ " +
				"    (∀z:(B → num → num). " +
				"        z ∈ «words»(U) ∧ z ∉ image(p(y), «matrixRestrictionIndices») ⇒ " +
				"        «matrixRestrictionSummand»(y, z) = R.zero) ∧ " +
				"    T.coeff(y) = " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        «matrixRestrictionIndices», " +
				"        λn:num. «matrixRestrictionSummand»(y, p(y, n)))",
		},
		Conclusion: "site_restriction(R, J, T, U)",
		Abbrev: Abbrev{
			{Name: "matrixRestrictionIndices", Text: "{n:num | n < N}"},
			{Name: "matrixRestrictionSummand", Text: "λy z:(B → num → num). " +
				"    module_sum(R.mul, R.one, J, λs:B. M(s, y(s), z(s))) * U.coeff(z)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		N *Expr[Nat],
		M *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
		p *Expr[Fun[Fun2[B, Nat, Nat], Fun3[Nat, B, Nat, Nat]]],
		targetFormat, sourceFormat, matrixEntries, supportData Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		additive := comm_ring.AddMonoidOn.Read(R)
		multiplicative := comm_ring.MulMonoidOn.Read(R)
		indices := a.TermAs[Set[Nat]]("«matrixRestrictionIndices»")
		inputWords := a.TermAs[Set[Fun2[B, Nat, Nat]]]("«words»(U)")
		finiteSites := site_tensor.OnFinite.Read(sourceFormat)
		finiteWords := a.Have(
			"the source has finitely many words",
			"finite(«words»(U))",
			By(sourceFormat, site_tensor.WordsOfFormat.At(ops, J, U)))
		summandsIn := a.Have(
			"all matrix-weighted summands lie in the coefficient ring",
			"∀y z:(B → num → num). z ∈ «words»(U) ⇒ «matrixRestrictionSummand»(y, z) ∈ R.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				z := b.FixAs[Fun2[B, Nat, Nat]]("z")
				zIn := b.Assume()
				product := b.TermAs[A]("module_sum(R.mul, R.one, J, λs:B. M(s, y(s), z(s)))")
				coefficient := b.TermAs[A]("U.coeff(z)")
				productIn := b.Have(
					"the matrix-entry product lies in the ring",
					"module_sum(R.mul, R.one, J, λs:B. M(s, y(s), z(s))) ∈ R.carrier",
					By(
						finiteSites,
						matrixEntries,
						At(finite_sum.ModuleSumIn.Read(multiplicative), J, b.TermAs[Fun[B, A]]("λs:B. M(s, y(s), z(s))"))))
				b.Show(
					"multiply the matrix product by the source coefficient",
					By(
						R,
						sourceFormat,
						zIn,
						productIn,
						site_tensor.OnChoiceCoeff.At(ops, J, U, z),
						At(comm_ring.MulIn.Read(R), product, coefficient)))
			}))
		formula := a.Have(
			"the full matrix contraction equals each target coefficient",
			Statement{
				Binders:    "∀y:(B → num → num).",
				Hypotheses: []string{"y ∈ «words»(T)"},
				Conclusion: "T.coeff(y) = " +
					"module_sum(R.add, R.zero, «words»(U), λz:(B → num → num). «matrixRestrictionSummand»(y, z))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				yIn := b.Assume()
				image := b.TermAs[Set[Fun2[B, Nat, Nat]]]("image(p(y), «matrixRestrictionIndices»)")
				indexMap := b.TermAs[Fun3[Nat, B, Nat, Nat]]("p(y)")
				summand := b.TermAs[Fun[Fun2[B, Nat, Nat], A]](
					"λz:(B → num → num). «matrixRestrictionSummand»(y, z)")
				shrink := b.Have(
					"only the indexed image contributes to the contraction",
					"module_sum(R.add, R.zero, «words»(U), λz:(B → num → num). «matrixRestrictionSummand»(y, z)) = "+
						"module_sum(R.add, "+
						"    R.zero, "+
						"    image(p(y), «matrixRestrictionIndices»), "+
						"    λz:(B → num → num). «matrixRestrictionSummand»(y, z))",
					By(
						finiteWords,
						summandsIn.At(y),
						yIn,
						supportData.At(y),
						At(finite_sum.ModuleSumSupport.Read(additive), inputWords, image, summand)))
				reindex := b.Have(
					"the contributing words are indexed injectively",
					"module_sum(R.add, "+
						"    R.zero, "+
						"    image(p(y), «matrixRestrictionIndices»), "+
						"    λz:(B → num → num). «matrixRestrictionSummand»(y, z)) = "+
						"module_sum(R.add, "+
						"    R.zero, "+
						"    «matrixRestrictionIndices», "+
						"    λn:num. «matrixRestrictionSummand»(y, p(y, n)))",
					By(
						Normalized,
						summandsIn.At(y),
						yIn,
						supportData.At(y),
						At(finite_sum.ModuleSumImage.Read(additive), indices, indexMap, summand),
						num_segment.FiniteBelowStrict.At(N),
						At(
							set_image.FunInImage.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun2[B, Nat, Nat]]()),
							indexMap,
							indices),
						set_basic.SubsetDef))
				b.Show(
					"the restricted sum is the prescribed target coefficient",
					By(shrink, reindex, yIn, supportData.At(y)))
			}))
		a.Show(
			"the matrices realize the declared restriction",
			By(
				R,
				targetFormat,
				sourceFormat,
				matrixEntries,
				formula,
				site_tensor.RestrictionByMatricesEverySite.At(ops, J, T, U, M)))
	})
}

// numberedDiagonalCoefficient — the numbered diagonal on S has coefficient one at each word that
// carries one numbered label j < N on S and the padding label elsewhere, and zero at every other word.
func numberedDiagonalCoefficient(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀S:set(B). ∀N:num. ∀z:(B → num → num).",
		Conclusion: "site_diagonal(R, S, number_labels(N)).coeff(z) = " +
			"COND((∃j:num. j < N ∧ z = «borrowedWord»(j)), R.one, R.zero)",
		Abbrev: Abbrev{
			{Name: "borrowedWord", Text: "λj:num. λs:B. COND(s ∈ S, number_label(j), λi:num. 0)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[Set[B]],
		N *Expr[Nat],
		z *Expr[Fun2[B, Nat, Nat]],
	) {
		a.Show(
			"read the diagonal coefficient and number its shared label",
			Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
			BySets(Normalized))
	})
}

// pairedWordInjective — at a site s₀ of S the paired word of y carries the numbered label of its
// borrowed index, so distinct borrowed indices give distinct paired words.
func pairedWordInjective(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(B). ∀s₀:B. ∀N:num. ∀p:(B → (num → num) → num → num). ∀y:(B → num → num).",
		Hypotheses: []string{"s₀ ∈ S"},
		Conclusion: "injective_on({j:num | j < N}, «pairedBorrowedWord»(y))",
		Abbrev: Abbrev{
			{Name: "borrowedWord", Text: "λj:num. λs:B. COND(s ∈ S, number_label(j), λi:num. 0)"},
			{Name: "pairedBorrowedWord", Text: "λy:(B → num → num). λj:num. λs:B. " +
				"    label_pair(p(s, y(s)), «borrowedWord»(j, s))"},
		},
	}, func(
		a *Argument,
		S *Expr[Set[B]],
		s0 *Expr[B],
		N *Expr[Nat],
		p *Expr[Fun3[B, Fun[Nat, Nat], Nat, Nat]],
		y *Expr[Fun2[B, Nat, Nat]],
		pivotIn Fact,
	) {
		a.Do(Simp(Fwd(functions.InjectiveOnDef)))
		i := a.FixAs[Nat]("i")
		j := a.FixAs[Nat]("j")
		same := a.Assume()
		wordsEqual := a.Have(
			"the two paired words agree",
			"«pairedBorrowedWord»(y, i) = «pairedBorrowedWord»(y, j)",
			By(same))
		atPivot := a.Have(
			"equal words give equal paired labels at the shared site",
			"«pairedBorrowedWord»(y, i, s₀) = «pairedBorrowedWord»(y, j, s₀)",
			wordsEqual.CongrArg(
				a.TermAs[Fun[Fun2[B, Nat, Nat], Fun[Nat, Nat]]]("λv:(B → num → num). v(s₀)")),
			Basic())
		pairsEqual := a.Have(
			"the words agree in both components at the shared site",
			"label_pair(p(s₀, y(s₀)), number_label(i)) = label_pair(p(s₀, y(s₀)), number_label(j))",
			By(Normalized, atPivot, pivotIn))
		coreLabel := a.TermAs[Fun[Nat, Nat]]("p(s₀, y(s₀))")
		oddEqual := a.Have(
			"the odd components of the two labels agree",
			"number_label(i) = number_label(j)",
			By(
				pairsEqual,
				site_tensor.LabelPairInjective.At(coreLabel, a.TermAs[Fun[Nat, Nat]]("number_label(i)"),
					coreLabel, a.TermAs[Fun[Nat, Nat]]("number_label(j)"))))
		a.Show(
			"injectivity of the numbered labels recovers the borrowed index",
			By(oddEqual, labelNumberInjective.At(i, j)))
	})
}

// noncanonicalSummandZero — a word z of the source with the borrowed diagonal that is no paired word
// of y adds nothing to the contraction: where its coefficient is nonzero, its odd half is a numbered
// diagonal word, so its even half differs from the projection of y at some site of J, and the local
// matrix entry there is zero.
func noncanonicalSummandZero(ctx *Script, diagonalCoefficient *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀U:site_tensor(A, B). " +
			"∀N:num. " +
			"∀p:(B → (num → num) → num → num). " +
			"∀w:(B → (num → num) → num → A). " +
			"∀y z:(B → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"site_tensor_on(R, J, U)",
			"site_tensor_on(R, J, «borrowedDiagonal»)",
			"site_tensor_on(R, J, «borrowedProduct»)",
			"∀s:B. ∀v u:(num → num). «borrowedMatrix»(s, v, u) ∈ R.carrier",
			"«borrowedProjection»(y) ∈ «words»(U)",
			"z ∈ «words»(«borrowedProduct»)",
			"z ∉ image(«pairedBorrowedWord»(y), «borrowedIndices»)",
		},
		Conclusion: "«borrowedMatrixProduct»(y, z) * «borrowedProduct».coeff(z) = R.zero",
		Abbrev: Abbrev{
			{Name: "borrowedProjection", Text: "λy:(B → num → num). λs:B. p(s, y(s))"},
			{Name: "borrowedIndices", Text: "{j:num | j < N}"},
			{Name: "borrowedDiagonal", Text: "site_diagonal(R, S, number_labels(N))"},
			{Name: "borrowedProduct", Text: "site_product(R, U, «borrowedDiagonal»)"},
			{Name: "borrowedWord", Text: "λj:num. λs:B. COND(s ∈ S, number_label(j), λi:num. 0)"},
			{Name: "pairedBorrowedWord", Text: "λy:(B → num → num). λj:num. λs:B. " +
				"    label_pair(p(s, y(s)), «borrowedWord»(j, s))"},
			{Name: "borrowedMatrix", Text: "λs:B. λv u:(num → num). " +
				"    COND(p(s, v) = (λi:num. u(2 * i)), w(s, v, u(1)), R.zero)"},
			{Name: "borrowedMatrixProduct", Text: "λy z:(B → num → num). " +
				"    module_sum(R.mul, R.one, J, λs:B. «borrowedMatrix»(s, y(s), z(s)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		U *Expr[SiteTensor[A, B]],
		N *Expr[Nat],
		p *Expr[Fun3[B, Fun[Nat, Nat], Nat, Nat]],
		w *Expr[Fun3[B, Fun[Nat, Nat], Nat, A]],
		y, z *Expr[Fun2[B, Nat, Nat]],
		finiteSites, sourceFormat, diagonalFormat, productFormat, entries, projectedFormat, wordIn, notPaired Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		monoid := comm_ring.MulMonoidOn.Read(R)
		diagonal := a.TermAs[SiteTensor[A, B]]("«borrowedDiagonal»")
		product := a.TermAs[SiteTensor[A, B]]("«borrowedProduct»")
		projected := a.TermAs[Fun2[B, Nat, Nat]]("«borrowedProjection»(y)")
		zero := a.TermAs[A]("R.zero")
		pad := a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. 0")
		matrixProduct := a.TermAs[A]("«borrowedMatrixProduct»(y, z)")
		matrixRow := a.TermAs[Fun[B, A]]("λs:B. «borrowedMatrix»(s, y(s), z(s))")
		productIn := a.Have(
			"the matrix product lies in the ring",
			"«borrowedMatrixProduct»(y, z) ∈ R.carrier",
			By(finiteSites, entries, At(finite_sum.ModuleSumIn.Read(monoid), J, matrixRow)))
		a.Cases(a.TermAs[Bool]("«borrowedProduct».coeff(z) = R.zero"))
		a.When(
			"a zero source coefficient gives a zero summand",
			func(b *Argument, coefficientZero Fact) {
				b.Show(
					"multiply the zero coefficient",
					By(coefficientZero, productIn, At(comm_ring.MulRightZeroOn.Read(R), matrixProduct)))
			})
		a.Otherwise(
			"a nonzero source coefficient requires a shared diagonal label",
			func(b *Argument, coefficientNonzero Fact) {
				even := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. z(s, 2 * i)")
				odd := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. z(s, 2 * i + 1)")
				coefficient := b.TermAs[A]("«borrowedProduct».coeff(z)")
				parts := b.Have(
					"split z into its original and borrowed halves",
					"(λs:B. λi:num. z(s, 2 * i)) ∈ «words»(U) ∧ "+
						"(λs:B. λi:num. z(s, 2 * i + 1)) ∈ «words»(«borrowedDiagonal») ∧ "+
						"(∀s:B. z(s) = label_pair(λi:num. z(s, 2 * i), λi:num. z(s, 2 * i + 1))) ∧ "+
						"«borrowedProduct».coeff(z) = "+
						"U.coeff(λs:B. λi:num. z(s, 2 * i)) * «borrowedDiagonal».coeff(λs:B. λi:num. z(s, 2 * i + 1))",
					By(R, wordIn, sourceFormat, diagonalFormat, productWordHalves.At(ops, J, U, diagonal, z)))
				j, constantOdd := b.ObtainAs[Nat](
					"the nonzero coefficient identifies a shared borrowed label",
					"∃j:num. j < N ∧ (λs:B. λi:num. z(s, 2 * i + 1)) = «borrowedWord»(j)",
					By(
						R,
						sourceFormat,
						parts,
						coefficientNonzero,
						At(diagonalCoefficient, ops, S, N, odd),
						site_tensor.OnCoeffIn.At(ops, J, U, even),
						At(comm_ring.MulRightZeroOn.Read(R), b.TermAs[A]("U.coeff(λs:B. λi:num. z(s, 2 * i))"))))
				s, mismatch := b.ObtainAs[B](
					"a noncanonical word has a mismatching original label on J",
					"∃s:B. s ∈ J ∧ p(s, y(s)) ≠ (λi:num. z(s, 2 * i))",
					Derive(func(c *Argument) {
						noMismatch := c.SupposeNot()
						sameEven := c.Have(
							"agreement on J would identify the two original words",
							"(λs:B. λi:num. z(s, 2 * i)) = «borrowedProjection»(y)",
							By(
								noMismatch,
								projectedFormat,
								parts,
								indexed_functions.IndexedFunctionsExtensional.At(J, pad,
									c.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("U.labels"), even, projected)))
						sameOdd := c.Have(
							"the odd half is the shared word at the recovered index",
							"(λs:B. λi:num. z(s, 2 * i + 1)) = «borrowedWord»(j)",
							By(constantOdd))
						reconstruct := c.Have(
							"pairing the recovered halves gives the source word at each site",
							"∀s:B. z(s) = label_pair(λi:num. z(s, 2 * i), λi:num. z(s, 2 * i + 1))",
							By(parts))
						canonical := c.Have(
							"the source word is the canonical pair at the recovered index",
							"z = «pairedBorrowedWord»(y, j)",
							Funext(),
							Derive(func(d *Argument) {
								site := d.FixAs[B]("s")
								atSite := d.TermAs[Fun[Fun2[B, Nat, Nat], Fun[Nat, Nat]]]("λv:(B → num → num). v(s)")
								evenAtSite := d.Have(
									"the even component agrees with the projected source label",
									"(λi:num. z(s, 2 * i)) = p(s, y(s))",
									sameEven.CongrArg(atSite),
									Basic())
								oddAtSite := d.Have(
									"the odd component is the recovered borrowed label at this site",
									"(λi:num. z(s, 2 * i + 1)) = «borrowedWord»(j, s)",
									sameOdd.CongrArg(atSite),
									Basic())
								d.Show(
									"substitute the two recovered labels into the pair",
									By(reconstruct.At(site), evenAtSite, oddAtSite))
							}))
						indices := c.TermAs[Set[Nat]]("«borrowedIndices»")
						wordAt := c.TermAs[Fun3[Nat, B, Nat, Nat]]("«pairedBorrowedWord»(y)")
						inImage := c.Have(
							"the canonical pair is in the image of the borrowed indices",
							"«pairedBorrowedWord»(y, j) ∈ image(«pairedBorrowedWord»(y), «borrowedIndices»)",
							BySets(constantOdd, set_image.FunInImage.At(wordAt, indices, j)))
						c.Show(
							"this contradicts the exclusion of the canonical image",
							By(canonical, inImage, notPaired))
					}))
				zeroProduct := b.Have(
					"the mismatching local matrix entry annihilates the full product",
					"«borrowedMatrixProduct»(y, z) = R.zero",
					By(
						finiteSites,
						mismatch,
						entries,
						comm_ring.ZeroIn.Read(R),
						comm_ring.MulLeftZeroOn.Read(R),
						At(finite_sum.ModuleSumAbsorbing.Read(monoid), J, s, zero, matrixRow)))
				b.Show(
					"the zero weight annihilates the coefficient",
					By(
						R,
						productFormat,
						zeroProduct,
						site_tensor.OnCoeffIn.At(ops, J, product, z),
						At(comm_ring.MulLeftZeroOn.Read(R), coefficient)))
			})
	})
}

// weightedBorrowedDiagonal realizes a projected, weighted contraction by local matrices.
func weightedBorrowedDiagonal(ctx *Script) *GoalStackNode {
	matrixSupport := restrictionOnMatrixSupport(ctx)
	diagonalCoefficient := numberedDiagonalCoefficient(ctx)
	injective := pairedWordInjective(ctx)
	vanishing := noncanonicalSummandZero(ctx, diagonalCoefficient)
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀N:num. " +
			"∀p:(B → (num → num) → num → num). " +
			"∀w:(B → (num → num) → num → A).",
		Hypotheses: []string{
			"finite(J)", "S ⊆ J", "S ≠ ∅", "site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)",
			"∀s:B. ∀u:(num → num). ∀j:num. w(s, u, j) ∈ R.carrier ∧ (s ∉ S ⇒ w(s, u, j) = w(s, u, 0))",
			"∀y:(B → num → num). " +
				"    y ∈ «words»(T) ⇒ " +
				"    «borrowedProjection»(y) ∈ «words»(U) ∧ " +
				"    T.coeff(y) = " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        «borrowedIndices», " +
				"        λj:num. " +
				"            module_sum(R.mul, R.one, J, λs:B. w(s, y(s), j)) * U.coeff(«borrowedProjection»(y)))",
		},
		Conclusion: "site_restriction(R, J, T, «borrowedProduct»)",
		Abbrev: Abbrev{
			{Name: "borrowedProjection", Text: "λy:(B → num → num). λs:B. p(s, y(s))"},
			{Name: "borrowedIndices", Text: "{j:num | j < N}"},
			{Name: "borrowedDiagonal", Text: "site_diagonal(R, S, number_labels(N))"},
			{Name: "borrowedProduct", Text: "site_product(R, U, «borrowedDiagonal»)"},
			{Name: "borrowedWord", Text: "λj:num. λs:B. COND(s ∈ S, number_label(j), λi:num. 0)"},
			{Name: "pairedBorrowedWord", Text: "λy:(B → num → num). λj:num. λs:B. " +
				"    label_pair(p(s, y(s)), «borrowedWord»(j, s))"},
			{Name: "borrowedMatrix", Text: "λs:B. λv u:(num → num). " +
				"    COND(p(s, v) = (λi:num. u(2 * i)), w(s, v, u(1)), R.zero)"},
			{Name: "borrowedMatrixProduct", Text: "λy z:(B → num → num). " +
				"    module_sum(R.mul, R.one, J, λs:B. «borrowedMatrix»(s, y(s), z(s)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		N *Expr[Nat],
		p *Expr[Fun3[B, Fun[Nat, Nat], Nat, Nat]],
		w *Expr[Fun3[B, Fun[Nat, Nat], Nat, A]],
		finiteSites, diagonalSites, hasDiagonalSite, targetFormat, sourceFormat, weights, outputData Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(N)")
		diagonal := a.TermAs[SiteTensor[A, B]]("«borrowedDiagonal»")
		product := a.TermAs[SiteTensor[A, B]]("«borrowedProduct»")
		matrix := a.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]("«borrowedMatrix»")
		indexMap := a.TermAs[Fun[Fun2[B, Nat, Nat], Fun3[Nat, B, Nat, Nat]]]("«pairedBorrowedWord»")
		zero := a.TermAs[A]("R.zero")
		add := a.TermAs[Op[A]]("R.add")
		diagonalFormat := a.Have(
			"the borrowed diagonal lives on J",
			"site_tensor_on(R, J, «borrowedDiagonal»)",
			By(
				R,
				finiteSites,
				diagonalSites,
				site_tensor.NumberLabelsCard.At(N),
				site_tensor.DiagonalOn.At(ops, J, S, labels)))
		productFormat := a.Have(
			"the source with the borrowed diagonal lives on J",
			"site_tensor_on(R, J, «borrowedProduct»)",
			By(R, sourceFormat, diagonalFormat, site_tensor.ProductOn.At(ops, J, U, diagonal)))
		entries := a.Have(
			"the proposed local matrix entries belong to the ring",
			"∀s:B. ∀v u:(num → num). «borrowedMatrix»(s, v, u) ∈ R.carrier",
			By(comm_ring.ZeroIn.Read(R), weights))
		pivot, pivotIn := a.ObtainAs[B](
			"take a site carrying the shared diagonal",
			"∃pivot:B. pivot ∈ S",
			BySets(hasDiagonalSite))
		diagonalLabels := a.Have(
			"each numbered diagonal word is legal site by site",
			"∀j:num. ∀s:B. j < N ⇒ «borrowedWord»(j, s) ∈ «borrowedDiagonal».labels(s)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[B]("s")
				within := b.Assume()
				b.Show(
					"the diagonal uses its chosen label on S and padding elsewhere",
					Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteLabelsDef)),
					Derive(func(c *Argument) {
						c.Cases(c.TermAs[Bool]("s ∈ S"))
						c.When(
							"on the shared sites the chosen number labels the diagonal",
							func(d *Argument, shared Fact) {
								d.Show(
									"j is a permitted number label",
									BySets(Normalized, shared, within))
							})
						c.Otherwise(
							"the remaining sites use the padding label",
							func(d *Argument, unshared Fact) {
								d.Show(
									"the padding label belongs to its singleton format",
									BySets(Normalized, unshared))
							})
					}))
			}))
		support := a.Have(
			"the paired words give precisely the possibly contributing terms",
			Statement{
				Binders: "∀y:(B → num → num).", Hypotheses: []string{"y ∈ «words»(T)"},
				Conclusion: "injective_on(«borrowedIndices», «pairedBorrowedWord»(y)) ∧ " +
					"image(«pairedBorrowedWord»(y), «borrowedIndices») ⊆ «words»(«borrowedProduct») ∧ " +
					"(∀z:(B → num → num). " +
					"    z ∈ «words»(«borrowedProduct») ∧ z ∉ image(«pairedBorrowedWord»(y), «borrowedIndices») ⇒ " +
					"    «borrowedMatrixProduct»(y, z) * «borrowedProduct».coeff(z) = R.zero) ∧ " +
					"T.coeff(y) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    «borrowedIndices», " +
					"    λj:num. " +
					"        «borrowedMatrixProduct»(y, «pairedBorrowedWord»(y, j)) * " +
					"        «borrowedProduct».coeff(«pairedBorrowedWord»(y, j)))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				yIn := b.Assume()
				projected := b.TermAs[Fun2[B, Nat, Nat]]("«borrowedProjection»(y)")
				projectedFormat := b.Have(
					"the projected word is in the source format",
					"«borrowedProjection»(y) ∈ «words»(U)",
					By(yIn, outputData.At(y)))
				projectedLabels := b.Have(
					"the projection chooses original labels",
					"∀s:B. p(s, y(s)) ∈ U.labels(s)",
					By(sourceFormat, projectedFormat, site_tensor.WordsOfFormat.At(ops, J, U)))
				projectedIn := b.Have(
					"the projected coefficient belongs to the ring",
					"U.coeff(«borrowedProjection»(y)) ∈ R.carrier",
					By(R, sourceFormat, site_tensor.OnCoeffIn.At(ops, J, U, projected)))
				b.Show(
					"an indexed contraction has distinct, valid words, with zero terms off them",
					SplitConjAll(
						Case(
							"the borrowed index is recoverable at the shared site",
							By(pivotIn, At(injective, S, pivot, N, p, y))),
						Case(
							"each paired word chooses a valid source label",
							Derive(func(c *Argument) {
								inside := c.Have(
									"the paired words are valid at every borrowed index",
									"∀j:num. j < N ⇒ «pairedBorrowedWord»(y, j) ∈ «words»(«borrowedProduct»)",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										inRange := d.Assume()
										word := d.TermAs[Fun2[B, Nat, Nat]]("«pairedBorrowedWord»(y, j)")
										allLabels := d.Have(
											"pair the original label and the diagonal label at each site",
											"∀s:B. «pairedBorrowedWord»(y, j, s) ∈ «borrowedProduct».labels(s)",
											Derive(func(e *Argument) {
												s := e.FixAs[B]("s")
												e.Show(
													"the product labels consist of all such pairs",
													By(
														inRange,
														projectedLabels.At(s),
														diagonalLabels.At(j, s),
														productLabelPair.At(ops, U, diagonal, s,
															e.TermAs[Fun[Nat, Nat]]("p(s, y(s))"), e.TermAs[Fun[Nat, Nat]]("«borrowedWord»(j, s)"))))
											}))
										d.Show(
											"these pointwise choices form an indexed product word",
											By(
												productFormat,
												allLabels,
												tensor_spectrum_geometry.LabelledWordOnSites.At(ops, J, product, word)))
									}))
								c.Show(
									"the image of the index map is within the source format",
									BySets(
										inside,
										set_image.ImageSubsetIff.At(
											c.TermAs[Fun3[Nat, B, Nat, Nat]]("«pairedBorrowedWord»(y)"),
											c.TermAs[Set[Nat]]("«borrowedIndices»"),
											c.TermAs[Set[Fun2[B, Nat, Nat]]]("«words»(«borrowedProduct»)"))))
							})),
						Case(
							"every other summand is zero",
							Derive(func(c *Argument) {
								z := c.FixAs[Fun2[B, Nat, Nat]]("z")
								noncanonical := c.Assume()
								c.Show(
									"a word off the paired image contributes nothing",
									By(
										R,
										finiteSites,
										sourceFormat,
										diagonalFormat,
										productFormat,
										entries,
										projectedFormat,
										noncanonical,
										At(vanishing, ops, J, S, U, N, p, w, y, z)))
							})),
						Case(
							"the matrix contraction sums the requested weights on the canonical words",
							Derive(func(c *Argument) {
								summands := c.Have(
									"at a canonical word both the projected coefficient and the declared weights are read back",
									Statement{
										Binders: "∀j:num.", Hypotheses: []string{"j ∈ «borrowedIndices»"},
										Conclusion: "«borrowedMatrixProduct»(y, «pairedBorrowedWord»(y, j)) * " +
											"«borrowedProduct».coeff(«pairedBorrowedWord»(y, j)) = " +
											"module_sum(R.mul, R.one, J, λs:B. w(s, y(s), j)) * U.coeff(«borrowedProjection»(y))",
									},
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										within := d.Assume()
										borrowed := d.TermAs[Fun2[B, Nat, Nat]]("«borrowedWord»(j)")
										local := d.Have(
											"the matrix entries at the canonical word read the weight for the same label",
											"∀s:B. s ∈ J ⇒ «borrowedMatrix»(s, y(s), «pairedBorrowedWord»(y, j, s)) = w(s, y(s), j)",
											Derive(func(e *Argument) {
												s := e.FixAs[B]("s")
												e.Assume()
												original := e.TermAs[Fun[Nat, Nat]]("p(s, y(s))")
												borrowedLabel := e.TermAs[Fun[Nat, Nat]]("«borrowedWord»(j, s)")
												evenMatches := e.Have(
													"the even half is the projected original label",
													"(λi:num. «pairedBorrowedWord»(y, j, s, 2 * i)) = p(s, y(s))",
													Funext(),
													Derive(func(f *Argument) {
														i := f.FixAs[Nat]("i")
														f.Show(
															"read the even coordinate",
															By(site_tensor.LabelPairEval.At(original, borrowedLabel, i)))
													}))
												zerothOdd := site_tensor.LabelPairEval.At(original, borrowedLabel, e.TermAs[Nat]("0"))
												e.Cases(e.TermAs[Bool]("s ∈ S"))
												e.When(
													"on a shared site the odd label records j",
													func(f *Argument, shared Fact) {
														f.Show(
															"read the weight at the decoded borrowed index",
															ByArith(shared, evenMatches, zerothOdd, site_tensor.NumberLabelDef.At(j, f.TermAs[Nat]("0"))))
													})
												e.Otherwise(
													"away from S the weight is independent of j",
													func(f *Argument, unshared Fact) {
														f.Show(
															"the weight at the padding index equals the weight at j",
															ByArith(unshared, evenMatches, zerothOdd, weights.At(s, f.TermAs[Fun[Nat, Nat]]("y(s)"), j)))
													})
											}))
										coefficient := d.Have(
											"the canonical word has the projected coefficient, since its diagonal factor is one",
											"«borrowedProduct».coeff(«pairedBorrowedWord»(y, j)) = U.coeff(«borrowedProjection»(y))",
											By(
												within,
												projectedLabels,
												projectedIn,
												diagonalLabels.At(j),
												At(diagonalCoefficient, ops, S, N, borrowed),
												site_tensor.ProductCoeffPairing.At(ops, U, diagonal, projected, borrowed),
												At(
													ring.MulOneOn.Read(comm_ring.RingOn.Read(R)),
													d.TermAs[A]("U.coeff(«borrowedProjection»(y))"))))
										d.Show(
											"multiply the recovered coefficient by the recovered weights",
											By(
												local,
												coefficient,
												finite_sum.ModuleSumCongruence.At(d.TermAs[Op[A]]("R.mul"), d.TermAs[A]("R.one"), J,
													d.TermAs[Fun[B, A]]("λs:B. «borrowedMatrix»(s, y(s), «pairedBorrowedWord»(y, j, s))"),
													d.TermAs[Fun[B, A]]("λs:B. w(s, y(s), j)"))))
									}))
								c.Show(
									"sum the canonical contractions using the output formula",
									By(
										yIn,
										outputData.At(y),
										summands,
										finite_sum.ModuleSumCongruence.At(add, zero, c.TermAs[Set[Nat]]("«borrowedIndices»"),
											c.TermAs[Fun[Nat, A]](
												"λj:num. "+
													"    «borrowedMatrixProduct»(y, «pairedBorrowedWord»(y, j)) * "+
													"    «borrowedProduct».coeff(«pairedBorrowedWord»(y, j))"),
											c.TermAs[Fun[Nat, A]](
												"λj:num. module_sum(R.mul, R.one, J, λs:B. w(s, y(s), j)) * U.coeff(«borrowedProjection»(y))"))))
							})),
					))
			}))
		a.Show(
			"the assembled matrices realize the weighted restriction",
			By(
				R,
				targetFormat,
				productFormat,
				entries,
				support,
				At(matrixSupport, ops, J, T, product, N, matrix, indexMap)))
	})
}

// foldedLocalPowers multiplies out a finite product of powers in a commutative ring: the product
// over J of u to the p(s), v to the m(s) and ω to the j·r(s) is u, v and ω raised to the summed
// exponents.
func foldedLocalPowers(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀u v ω:A. ∀p m r:(B → num). ∀j:num.",
		Hypotheses: []string{"finite(J)", "u ∈ R.carrier", "v ∈ R.carrier", "ω ∈ R.carrier"},
		Conclusion: "module_sum(R.mul, " +
			"    R.one, " +
			"    J, " +
			"    λs:B. «foldPower»(u, p(s)) * «foldPower»(v, m(s)) * «foldPower»(ω, j * r(s))) = " +
			"«foldPower»(u, sum(J, p)) * «foldPower»(v, sum(J, m)) * «foldPower»(ω, j * sum(J, r))",
		Abbrev: Abbrev{{Name: "foldPower", Text: "λx:A. λn:num. monoid_pow(R.mul, R.one, x, n)"}},
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], u, v, ω *Expr[A],
		p, m, r *Arrow[B, Nat], j *Expr[Nat], finiteSites, positiveIn, negativeIn, rootIn Fact,
	) {
		monoid := comm_ring.MulMonoidOn.Read(R)
		positive := a.TermAs[Fun[B, A]]("λs:B. «foldPower»(u, p(s))")
		negative := a.TermAs[Fun[B, A]]("λs:B. «foldPower»(v, m(s))")
		phase := a.TermAs[Fun[B, A]]("λs:B. «foldPower»(ω, j * r(s))")
		degree := a.TermAs[Fun[B, A]]("λs:B. «foldPower»(u, p(s)) * «foldPower»(v, m(s))")
		factorsIn := a.Have(
			"every factor, and the product of the powers of u and v, is a ring element",
			"∀s:B. "+
				"    «foldPower»(u, p(s)) ∈ R.carrier ∧ "+
				"    «foldPower»(v, m(s)) ∈ R.carrier ∧ "+
				"    «foldPower»(ω, j * r(s)) ∈ R.carrier ∧ "+
				"    «foldPower»(u, p(s)) * «foldPower»(v, m(s)) ∈ R.carrier",
			By(comm_monoid.PowIn.Read(monoid), comm_ring.MulIn.Read(R), positiveIn, negativeIn, rootIn))
		phaseSplit := a.Have(
			"split off the powers of ω",
			"module_sum(R.mul, "+
				"    R.one, "+
				"    J, "+
				"    λs:B. «foldPower»(u, p(s)) * «foldPower»(v, m(s)) * «foldPower»(ω, j * r(s))) = "+
				"module_sum(R.mul, R.one, J, λs:B. «foldPower»(u, p(s)) * «foldPower»(v, m(s))) * "+
				"module_sum(R.mul, R.one, J, λs:B. «foldPower»(ω, j * r(s)))",
			By(finiteSites, factorsIn, At(finite_sum.ModuleSumAdd.Read(monoid), J, degree, phase)))
		degreeSplit := a.Have(
			"split the powers of u from those of v",
			"module_sum(R.mul, R.one, J, λs:B. «foldPower»(u, p(s)) * «foldPower»(v, m(s))) = "+
				"module_sum(R.mul, R.one, J, λs:B. «foldPower»(u, p(s))) * "+
				"module_sum(R.mul, R.one, J, λs:B. «foldPower»(v, m(s)))",
			By(finiteSites, factorsIn, At(finite_sum.ModuleSumAdd.Read(monoid), J, positive, negative)))
		a.Show(
			"a product of powers of one element is its power at the summed exponent",
			By(
				phaseSplit,
				degreeSplit,
				finiteSites,
				positiveIn,
				negativeIn,
				rootIn,
				At(finite_sum.PowNatSum.Read(monoid), u, J, p),
				At(finite_sum.PowNatSum.Read(monoid), v, J, m),
				At(finite_sum.PowNatSum.Read(monoid), ω, J, a.TermAs[Fun[B, Nat]]("λs:B. j * r(s)")),
				nat_sum.ScalarLeft))
	})
}

// markedLocalProduct — a finite product over J of f(s), each factor multiplied by c at the single
// index s₀ of J and by one elsewhere, is the product of f times c.
func markedLocalProduct(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀s₀:B. ∀c:A. ∀f:(B → A).",
		Hypotheses: []string{"finite(J)", "s₀ ∈ J", "c ∈ R.carrier", "∀s:B. s ∈ J ⇒ f(s) ∈ R.carrier"},
		Conclusion: "module_sum(R.mul, R.one, J, λs:B. f(s) * COND(s = s₀, c, R.one)) = " +
			"module_sum(R.mul, R.one, J, f) * c",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		s0 *Expr[B],
		c *Expr[A],
		f *Arrow[B, A],
		finiteSites, pivotIn, correctionIn, factorIn Fact,
	) {
		monoid := comm_ring.MulMonoidOn.Read(R)
		correction := a.TermAs[Fun[B, A]]("λs:B. COND(s = s₀, c, R.one)")
		correctionValues := a.Have(
			"the correction takes only ring values",
			"∀s:B. COND(s = s₀, c, R.one) ∈ R.carrier",
			By(comm_ring.OneIn.Read(R), correctionIn))
		correctionProduct := a.Have(
			"the correction contributes c exactly once",
			"module_sum(R.mul, R.one, J, λs:B. COND(s = s₀, c, R.one)) = c",
			By(
				Normalized,
				finiteSites,
				pivotIn,
				correctionIn,
				correctionValues,
				At(finite_sum.ModuleSumAtOneIndex.Read(monoid), J, s0, correction)))
		a.Show(
			"distribute the finite product over the local correction",
			By(
				correctionValues,
				correctionProduct,
				finiteSites,
				factorIn,
				At(finite_sum.ModuleSumAdd.Read(monoid), J, f, correction)))
	})
}

// scaledFourierSum — if the sum of f over j < L is k where M holds and zero where it fails, and
// k·η = 1, then for L ≤ N the sum over j < N of x·f(j)·η·y, its terms from L on replaced by zero,
// is x·y where M holds and zero where it fails.
func scaledFourierSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L N:num. ∀x y η k:A. ∀f:(num → A). ∀M:bool.",
		Hypotheses: []string{
			"L ≤ N", "x ∈ R.carrier", "y ∈ R.carrier", "η ∈ R.carrier", "k ∈ R.carrier", "k * η = R.one",
			"∀j:num. f(j) ∈ R.carrier", "module_sum(R.add, R.zero, {j:num | j < L}, f) = COND(M, k, R.zero)",
		},
		Conclusion: "module_sum(R.add, " +
			"    R.zero, " +
			"    {j:num | j < N}, " +
			"    λj:num. COND(j < L, x * f(j) * η * y, R.zero)) = " +
			"COND(M, x * y, R.zero)",
		Abbrev: Abbrev{
			{Name: "selectorSupport", Text: "{j:num | j < L}"},
			{Name: "selectorIndices", Text: "{j:num | j < N}"},
			{Name: "scaledSelectorTerm", Text: "λj:num. x * f(j) * η * y"},
			{Name: "truncatedSelectorTerm", Text: "λj:num. COND(j < L, «scaledSelectorTerm»(j), R.zero)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L, N *Expr[Nat],
		x, y, η, k *Expr[A],
		f *Arrow[Nat, A],
		M *Expr[Bool],
		lengthBound, leftIn, rightIn, reciprocalIn, selectedValueIn, inverseLaw, phaseIn, selector Fact,
	) {
		additive := comm_ring.AddMonoidOn.Read(R)
		ringLaw := comm_ring.RingOn.Read(R)
		support := a.TermAs[Set[Nat]]("«selectorSupport»")
		indices := a.TermAs[Set[Nat]]("«selectorIndices»")
		truncated := a.TermAs[Fun[Nat, A]]("«truncatedSelectorTerm»")
		untruncated := a.TermAs[Fun[Nat, A]]("«scaledSelectorTerm»")
		summandsIn := a.Have(
			"the scaled and truncated summands lie in the ring",
			"∀j:num. "+
				"    «scaledSelectorTerm»(j) ∈ R.carrier ∧ "+
				"    x * f(j) * η ∈ R.carrier ∧ "+
				"    x * f(j) ∈ R.carrier ∧ "+
				"    «truncatedSelectorTerm»(j) ∈ R.carrier",
			By(comm_ring.MulIn.Read(R), comm_ring.ZeroIn.Read(R), leftIn, rightIn, reciprocalIn, phaseIn))
		shrink := a.Have(
			"discard the zero terms from L on",
			"module_sum(R.add, R.zero, «selectorIndices», «truncatedSelectorTerm») = "+
				"module_sum(R.add, R.zero, «selectorSupport», «truncatedSelectorTerm»)",
			ByArith(
				lengthBound,
				summandsIn,
				At(finite_sum.ModuleSumSupport.Read(additive), indices, support, truncated),
				num_segment.FiniteBelowStrict.At(N),
				set_basic.SubsetDef.At(support, indices)))
		full := a.Have(
			"every summand on the smaller interval is active",
			"module_sum(R.add, R.zero, «selectorSupport», «truncatedSelectorTerm») = "+
				"module_sum(R.add, R.zero, «selectorSupport», «scaledSelectorTerm»)",
			BySets(
				Normalized,
				finite_sum.ModuleSumCongruence.At(a.TermAs[Op[A]]("R.add"), a.TermAs[A]("R.zero"),
					support, truncated, untruncated)))
		linearity := a.Have(
			"factor a, η and b out of the sum",
			"module_sum(R.add, R.zero, «selectorSupport», «scaledSelectorTerm») = "+
				"x * module_sum(R.add, R.zero, «selectorSupport», f) * η * y",
			By(
				leftIn,
				rightIn,
				reciprocalIn,
				phaseIn,
				summandsIn,
				num_segment.FiniteBelowStrict.At(L),
				At(ring.LeftDistribSumOn.Read(ringLaw), support, x, f),
				At(ring.RightDistribSumOn.Read(ringLaw), support, η, a.TermAs[Fun[Nat, A]]("λj:num. x * f(j)")),
				At(
					ring.RightDistribSumOn.Read(ringLaw), support, y, a.TermAs[Fun[Nat, A]]("λj:num. x * f(j) * η"))))
		a.Cases(M)
		a.When(
			"where M holds the sum is k, which η cancels",
			func(b *Argument, selected Fact) {
				b.Show(
					"only the two outside factors remain",
					By(
						selected,
						shrink,
						full,
						linearity,
						selector,
						leftIn,
						selectedValueIn,
						reciprocalIn,
						inverseLaw,
						At(ring.MulAssocOn.Read(ringLaw), x, k, η),
						At(ring.MulOneOn.Read(ringLaw), x)))
			})
		a.Otherwise(
			"where M fails the sum is zero",
			func(b *Argument, rejected Fact) {
				b.Show(
					"multiplying the zero sum leaves zero",
					By(
						rejected,
						shrink,
						full,
						linearity,
						selector,
						leftIn,
						reciprocalIn,
						rightIn,
						At(comm_ring.MulRightZeroOn.Read(R), x),
						At(comm_ring.MulLeftZeroOn.Read(R), η),
						At(comm_ring.MulLeftZeroOn.Read(R), y)))
			})
	})
}

// cancelInversePowers — in a commutative ring, if u·v = 1 and p = e + m, then u to the p times v to
// the m is u to the e.
func cancelInversePowers(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀u v:A. ∀e p m:num.",
		Hypotheses: []string{"u ∈ R.carrier", "v ∈ R.carrier", "u * v = R.one", "p = e + m"},
		Conclusion: "«foldPower»(u, p) * «foldPower»(v, m) = «foldPower»(u, e)",
		Abbrev:     Abbrev{{Name: "foldPower", Text: "λx:A. λn:num. monoid_pow(R.mul, R.one, x, n)"}},
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], u, v *Expr[A], e, p, m *Expr[Nat],
		positiveIn, inverseIn, inverseLaw, difference Fact,
	) {
		monoid := comm_ring.MulMonoidOn.Read(R)
		remaining := a.TermAs[A]("«foldPower»(u, e)")
		canceling := a.TermAs[A]("«foldPower»(u, m)")
		inverse := a.TermAs[A]("«foldPower»(v, m)")
		a.Show(
			"separate m factors from the positive power and pair them with the inverse factors",
			By(
				positiveIn,
				inverseIn,
				inverseLaw,
				difference,
				At(comm_monoid.PowAddOn.Read(monoid), u, e, m),
				At(comm_monoid.PowInverseOn.Read(monoid), u, v, m),
				At(comm_monoid.AssocOn.Read(monoid), remaining, canceling, inverse),
				At(comm_monoid.RightIdentityOn.Read(monoid), remaining),
				At(comm_monoid.PowIn.Read(monoid), u, e),
				At(comm_monoid.PowIn.Read(monoid), u, m),
				At(comm_monoid.PowIn.Read(monoid), v, m)))
	})
}

// normalizedLocalWeights contracts the degree and phase factors of a coordinate.
// Cancellation of inverse powers is needed only when the sampled coefficient survives.
func normalizedLocalWeights(ctx *Script) *GoalStackNode {
	powers := foldedLocalPowers(ctx)
	markedProduct := markedLocalProduct(ctx)
	selectorSum := scaledFourierSum(ctx)
	cancelPowers := cancelInversePowers(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀s₀:B. " +
			"∀u v ω η k c:A. " +
			"∀p m r:(B → num). " +
			"∀L N e:num. " +
			"∀M:bool.",
		Hypotheses: []string{
			"finite(J)", "s₀ ∈ J", "u ∈ R.carrier", "v ∈ R.carrier", "ω ∈ R.carrier", "η ∈ R.carrier",
			"k ∈ R.carrier", "c ∈ R.carrier", "u * v = R.one", "k * η = R.one", "L ≤ N",
			"module_sum(R.add, R.zero, {j:num | j < L}, «foldPhase») = COND(M, k, R.zero)",
			"M ∧ c ≠ R.zero ⇒ sum(J, p) = e + sum(J, m)",
		},
		Conclusion: "module_sum(R.add, " +
			"    R.zero, " +
			"    {j:num | j < N}, " +
			"    λj:num. module_sum(R.mul, R.one, J, λs:B. «foldWeight»(s, j)) * c) = " +
			"COND(M, «foldPower»(u, e) * c, R.zero)",
		Abbrev: Abbrev{
			{Name: "foldPower", Text: "λx:A. λn:num. monoid_pow(R.mul, R.one, x, n)"},
			{Name: "foldPhase", Text: "λj:num. «foldPower»(ω, j * sum(J, r))"},
			{Name: "foldDegrees", Text: "«foldPower»(u, sum(J, p)) * «foldPower»(v, sum(J, m))"},
			{Name: "foldFactors", Text: "λs:B. λj:num. " +
				"    «foldPower»(u, p(s)) * «foldPower»(v, m(s)) * «foldPower»(ω, j * r(s))"},
			{Name: "foldWeight", Text: "λs:B. λj:num. " +
				"    «foldFactors»(s, j) * COND(s = s₀, COND(j < L, η, R.zero), R.one)"},
			{Name: "foldSummand", Text: "λj:num. module_sum(R.mul, R.one, J, λs:B. «foldWeight»(s, j)) * c"},
			{Name: "foldTruncated", Text: "λj:num. " +
				"    COND(j < L, «foldDegrees» * «foldPhase»(j) * η * c, R.zero)"},
		},
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], s0 *Expr[B], u, v, ω, η, k, c *Expr[A],
		p, m, r *Arrow[B, Nat], L, N, e *Expr[Nat], M *Expr[Bool], finiteSites, pivotIn, positiveIn, inverseIn,
		rootIn, reciprocalIn, numeralIn, coefficientIn, inverseParameter, inverseNumeral, lengthBound, fourierSum, degreeOnSupport Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		monoid := comm_ring.MulMonoidOn.Read(R)
		degreeProduct := a.TermAs[A]("«foldDegrees»")
		phase := a.TermAs[Fun[Nat, A]]("«foldPhase»")
		degreesAndPhaseIn := a.Have(
			"the folded degree factors and phases belong to the ring",
			"«foldDegrees» ∈ R.carrier ∧ (∀j:num. «foldPhase»(j) ∈ R.carrier)",
			By(positiveIn, inverseIn, rootIn, comm_monoid.PowIn.Read(monoid), comm_ring.MulIn.Read(R)))
		foldedProduct := a.Have(
			"fold each site's powers and extract the correction at the distinguished site",
			"∀j:num. "+
				"    module_sum(R.mul, R.one, J, λs:B. «foldWeight»(s, j)) = "+
				"    «foldDegrees» * «foldPhase»(j) * COND(j < L, η, R.zero)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				correction := b.TermAs[A]("COND(j < L, η, R.zero)")
				localFactors := b.TermAs[Fun[B, A]]("λs:B. «foldFactors»(s, j)")
				localValues := b.Have(
					"the local products and the correction are ring elements",
					"(∀s:B. «foldFactors»(s, j) ∈ R.carrier) ∧ COND(j < L, η, R.zero) ∈ R.carrier",
					By(
						positiveIn,
						inverseIn,
						rootIn,
						reciprocalIn,
						comm_ring.ZeroIn.Read(R),
						comm_monoid.PowIn.Read(monoid),
						comm_ring.MulIn.Read(R)))
				b.Show(
					"the folded phase and degree factors multiply by the single correction",
					By(
						R,
						finiteSites,
						pivotIn,
						positiveIn,
						inverseIn,
						rootIn,
						localValues,
						At(markedProduct, ops, J, s0, correction, localFactors),
						At(powers, ops, J, u, v, ω, p, m, r, j)))
			}))
		activeSummands := a.Have(
			"borrowed labels outside the Fourier length carry zero weight",
			"∀j:num. «foldSummand»(j) = «foldTruncated»(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("j < L"))
				b.When(
					"inside the length the correction is the reciprocal",
					func(d *Argument, inside Fact) {
						d.Show(
							"read the active weight",
							By(inside, foldedProduct.At(j)))
					})
				b.Otherwise(
					"outside the length the correction is zero",
					func(d *Argument, outside Fact) {
						value := d.TermAs[A]("«foldDegrees» * «foldPhase»(j)")
						valueIn := d.Have(
							"the degree and phase product lies in the ring",
							"«foldDegrees» * «foldPhase»(j) ∈ R.carrier",
							By(degreesAndPhaseIn, comm_ring.MulIn.Read(R)))
						d.Show(
							"the zero correction annihilates the term",
							By(
								outside,
								foldedProduct.At(j),
								valueIn,
								coefficientIn,
								At(comm_ring.MulRightZeroOn.Read(R), value),
								At(comm_ring.MulLeftZeroOn.Read(R), c)))
					})
			}))
		truncated := a.TermAs[Fun[Nat, A]]("«foldTruncated»")
		contraction := a.Have(
			"sum the active Fourier terms before canceling inverse powers",
			"module_sum(R.add, R.zero, {j:num | j < N}, «foldSummand») = COND(M, «foldDegrees» * c, R.zero)",
			By(
				R,
				lengthBound,
				reciprocalIn,
				numeralIn,
				coefficientIn,
				inverseNumeral,
				fourierSum,
				degreesAndPhaseIn,
				activeSummands,
				finite_sum.ModuleSumCongruence.At(a.TermAs[Op[A]]("R.add"), a.TermAs[A]("R.zero"),
					a.TermAs[Set[Nat]]("{j:num | j < N}"), a.TermAs[Fun[Nat, A]]("«foldSummand»"), truncated),
				At(selectorSum, ops, L, N, degreeProduct, c, η, k, phase, M)))
		a.Cases(a.TermAs[Bool]("M ∧ c ≠ R.zero"))
		a.When(
			"the selected nonzero coefficient has a nonnegative total degree",
			func(b *Argument, onSupport Fact) {
				b.Show(
					"cancel the inverse powers to leave the actual total degree",
					By(
						contraction,
						onSupport,
						degreeOnSupport,
						R,
						positiveIn,
						inverseIn,
						inverseParameter,
						At(cancelPowers, ops, u, v, e, b.TermAs[Nat]("sum(J, p)"), b.TermAs[Nat]("sum(J, m)"))))
			})
		a.Otherwise(
			"outside the selected support both coefficients are zero",
			func(b *Argument, offSupport Fact) {
				power := b.TermAs[A]("«foldPower»(u, e)")
				b.Show(
					"the two readings both vanish when unselected or multiplied by zero",
					By(
						contraction,
						offSupport,
						degreesAndPhaseIn,
						positiveIn,
						At(comm_monoid.PowIn.Read(monoid), u, e),
						At(comm_ring.MulRightZeroOn.Read(R), degreeProduct),
						At(comm_ring.MulRightZeroOn.Read(R), power)))
			})
	})
}

// coordinateMonomial evaluates a single polynomial coordinate at zero and at a ring element.
func coordinateMonomial(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀c:A. ∀n:num.",
		Hypotheses: []string{"c ∈ R.carrier"},
		Conclusion: "polynomial_over(R.carrier, «monomial») ∧ " +
			"polynomial_eval(«monomial», R.zero) = COND(n = 0, c, R.zero) ∧ " +
			"(∀t:A. t ∈ R.carrier ⇒ polynomial_eval(«monomial», t) = c * monoid_pow(R.mul, R.one, t, n))",
		Abbrev: Abbrev{
			{Name: "monomial", Text: "vec_scalar_mul(R.mul, c, basis_vector(R.zero, R.one, n))"},
		},
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], c *Expr[A], n *Expr[Nat], coefficientIn Fact) {
		zero := a.TermAs[A]("R.zero")
		one := a.TermAs[A]("R.one")
		multiply := a.TermAs[Op[A]]("R.mul")
		carrier := a.TermAs[Set[A]]("R.carrier")
		degreeZero := a.TermAs[Nat]("0")
		basis := a.TermAs[Fun[Nat, A]]("basis_vector(R.zero, R.one, n)")
		monomial := a.TermAs[Fun[Nat, A]]("«monomial»")
		nextIndex := a.TermAs[Nat]("suc(n)")
		basisDegree := a.Have(
			"the basis polynomial vanishes from the next index on",
			"vec⟨suc(n)⟩(basis_vector(R.zero, R.one, n))",
			ByArith(vec_space.VecBasisVector.At(zero, one, nextIndex, n)))
		finiteDegree := a.Have(
			"the scalar multiple vanishes beyond the same index",
			"vec⟨suc(n)⟩(«monomial»)",
			By(coefficientIn, basisDegree, At(vec_space.VecSmulOn.Read(R), nextIndex, c, basis)))
		coefficients := a.Have(
			"every coefficient is the product of c with a ring element",
			"∀i:num. «monomial»(i) ∈ R.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				basisEntry := b.TermAs[A]("basis_vector(R.zero, R.one, n, i)")
				b.Show(
					"the basis entries are zero or one and multiplication stays in the ring",
					By(
						coefficientIn,
						comm_ring.ZeroIn.Read(R),
						comm_ring.OneIn.Read(R),
						vec_space.BasisVectorDef.At(zero, one, n, i),
						vec_space.VecScalarMulDef.At(multiply, c, basis, i),
						At(comm_ring.MulIn.Read(R), c, basisEntry)))
			}))
		isPolynomial := a.Have(
			"finite degree and coefficients in the ring give a polynomial",
			"polynomial_over(R.carrier, «monomial»)",
			By(finiteDegree, coefficients, polynomial.PolynomialOverDef.At(zero, carrier, monomial)))
		a.Show(
			"read the constant term and evaluate the monomial",
			SplitConjAll(
				Case(
					"the monomial has coefficients in the ring",
					By(isPolynomial)),
				Case(
					"the constant term is the coefficient exactly in degree zero",
					By(
						coefficientIn,
						isPolynomial,
						At(polynomial_evaluation.EvalAtZero.Read(R), monomial),
						vec_space.VecScalarMulDef.At(multiply, c, basis, degreeZero),
						vec_space.BasisVectorDef.At(zero, one, n, degreeZero),
						At(ring.MulOneOn.Read(comm_ring.RingOn.Read(R)), c),
						At(comm_ring.MulRightZeroOn.Read(R), c))),
				Case(
					"at a ring element the monomial is the coefficient times its power",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						parameterIn := b.Assume()
						b.Show(
							"evaluation commutes with the scalar multiple",
							By(
								coefficientIn,
								parameterIn,
								At(polynomial_evaluation.EvalScalar.Read(R), c, t, basis),
								At(polynomial_evaluation.EvalBasisVector.Read(R), n, t),
								At(polynomial.BasisVectorOver.Read(R), n)))
					})),
			))
	})
}

// tensorWithCoordinates keeps the format of a tensor when its new coefficients obey that format.
func tensorWithCoordinates(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀V:site_tensor(A, B). ∀c:((B → num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, J, V)",
			"∀y:(B → num → num). " +
				"    c(y) ∈ R.carrier ∧ (y ∉ indexed_functions(J, λs:B. λi:num. 0, V.labels) ⇒ c(y) = R.zero)",
		},
		Conclusion: "site_tensor_on(R, J, site_tensor_of(V.labels, c))",
	}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], V *Expr[SiteTensor[A, B]],
		c *Arrow[Fun2[B, Nat, Nat], A], format, coordinates Fact,
	) {
		a.Show(
			"the labels and site set are unchanged, and the new coordinates respect both",
			Simp(
				Fwd(site_tensor.SiteTensorOnDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(site_tensor.SiteLabelsDef)),
			By(format, coordinates, site_tensor.SiteTensorOnDef.At(R, J, V)))
	})
}
