// convolution_initial_basis.go — the bookkeeping the first stage of the
// restriction of a block rests on: the attached list of a block has the
// assignments of its input list, the truncated terms of the two lists share
// one basis at the origin and are tensors on the sites of the block, the
// stage tensor before the first active line is the transformed tensor, and
// the depth site of a line lies apart from the origin.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// Assignments — the attached list of a block has the assignments
// of its input list: the output and power queries it attaches are unary
// probes, which add no variable, and the assignments of a context are read
// off its variables.
var Assignments = assignmentsThm{family.Add(registry.ProofEntry{
	Name: "Assignments",
	Key:  "prop_1c60903f50eddf6c",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g:real.",
		Conclusion: "cone_assignments(conv_attached(S, z, U, W, I₁, I₂, k, s, g)) = " +
			"cone_assignments(conv_inputs(S, z, U, I₁, I₂, k, s, g))",
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g *Expr[Real],
	) {
		inputs := a.TermAs[ConeContext[blockScalar]]("conv_inputs(S, z, U, I₁, I₂, k, s, g)")
		attached := a.TermAs[ConeContext[blockScalar]]("conv_attached(S, z, U, W, I₁, I₂, k, s, g)")
		same := a.Have(
			"The attached list keeps the variables of the input list",
			"cone_same_variables(conv_inputs(S, z, U, I₁, I₂, k, s, g), "+
				"    conv_attached(S, z, U, W, I₁, I₂, k, s, g))",
			By(QueryVariables.At(
				S, z, U, W, I1, I2, k, s, g, a.TermAs[Nat]("0"), a.TermAs[Nat]("0"),
				a.TermAs[Fun2[Nat, Nat, Nat]]("λi j:num. 0"))))
		a.Show(
			"Contexts with the same variables have the same assignments",
			By(
				same,
				cone_context.ConeSameVariablesDef,
				cone_context.ConeAssignmentsSameVariables.At(inputs, attached)))
	}),
})}

// SiteBasis — on an assignment of the input list, the truncated
// input term has the origin basis the chosen assignment fixes, and the
// truncated attached term is a tensor on the sites of the block: both lists
// have one format on their common assignments, grouped onto those sites.
var SiteBasis = siteBasisThm{family.Add(registry.ProofEntry{
	Name: "SiteBasis",
	Key:  "prop_e2a1ddd912ca2a41",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀r:real. " +
			"∀A:set(num → real). " +
			"∀V H:cone_context(rational_function(complex)). " +
			"∀l L:num. " +
			"∀Lz:set(num → num). " +
			"∀Xz Yz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀e:(num → num).",
		Hypotheses: []string{
			"field_on(window_field(S, z))",
			"cone_context_on(window_field(S, z), window_valuation(S, z), V)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), H)",
			"cone_sites(V, r) ⊆ A",
			"cone_sites(H, r) ⊆ A",
			"finite(A)",
			"cone_assignments(H) = cone_assignments(V)",
			"Lz = «inputTerm»(εx:(num → num). x ∈ cone_assignments(V)).labels(depth_site(&0))",
			"Yz = λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), x)",
			"e ∈ cone_assignments(V)",
			"Xz(e).labels = «inputTerm»(e).labels",
		},
		Conclusion: "Xz(e).labels(depth_site(&0)) = Lz ∧ " +
			"site_tensor_on(field_ring(window_field(S, z)), A, Yz(e))",
		Abbrev: Abbrev{
			{Name: "inputTerm", Text: "λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), x)"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		r *Expr[Real],
		A *Expr[Set[Fun[Nat, Real]]],
		V, H *Expr[ConeContext[blockScalar]],
		l, L *Expr[Nat],
		Lz *Expr[Set[Fun[Nat, Nat]]],
		Xz, Yz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
		e *Arrow[Nat, Nat],
		fieldOn, onV, onH, sitesV, sitesH, finiteA, sameAssignments Fact,
		originBasis, targetTerms, inV, inputLabels Fact,
	) {
		K := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
		ν := a.TermAs[Fun[blockScalar, Real]]("window_valuation(S, z)")
		inH := a.Have(
			"The assignment is one of the attached list",
			"e ∈ cone_assignments(H)",
			By(Normalized, inV, sameAssignments))
		labels := a.Have(
			"The truncated input term at e carries the labels of the term at the chosen assignment",
			"«inputTerm»(e).labels = «inputTerm»(εx:(num → num). x ∈ cone_assignments(V)).labels",
			By(fieldOn, onV, finiteA, sitesV, inV, QueryTensor.At(K, ν, V, A, r, l)))
		tensor := a.Have(
			"The truncated attached term at e is a tensor on the sites of the block",
			"site_tensor_on(field_ring(window_field(S, z)), "+
				"    A, "+
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), e))",
			By(fieldOn, onH, finiteA, sitesH, inH, QueryTensor.At(K, ν, H, A, r, L)))
		a.Show(
			"Read the origin basis and the format through the two definitions",
			By(Normalized, inputLabels, originBasis, targetTerms, labels, tensor))
	}),
})}

// InitialEquality — before the first active line the stage tensor
// is the transformed tensor: at stage zero only the origin carries the new
// basis, and on every word of that basis the product of the line factors
// is the sum over the replacements of the origin letter the coefficient
// identity states.
var InitialEquality = initialEqualityThm{family.Add(registry.ProofEntry{
	Name: "InitialEquality",
	Key:  "prop_bbd2aae181d83b85",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀s:num. " +
			"∀g:real. " +
			"∀A:set(num → real). " +
			"∀Lz:set(num → num). " +
			"∀Rz:((num → num) → set(num → num)). " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀wz:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Xz Yz Zz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
			"∀Dg:(num → (num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀e:(num → num).",
		Hypotheses: []string{
			"depth_site(&0) ∈ A",
			"Dg = " +
				"λt:num. λe:(num → num). " +
				"    site_tensor_of(«stageLabels»(t, e), " +
				"        λy:((num → real) → num → num). " +
				"            COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «stageLabels»(t, e)), " +
				"                «stageCoeff»(t, e, y), " +
				"                window_field(S, z).zero))",
			"Zz = " +
				"λe:(num → num). " +
				"    site_tensor_of(«originLabels»(e), " +
				"        λy:((num → real) → num → num). " +
				"            COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e)), " +
				"                «transformed»(e, y), " +
				"                window_field(S, z).zero))",
			"Xz(e).labels(depth_site(&0)) = Lz",
			"site_tensor_on(field_ring(window_field(S, z)), A, Yz(e))",
			"∀y:((num → real) → num → num). " +
				"    y(depth_site(&0)) ∈ Lz ∧ (∀v:(num → real). v ≠ depth_site(&0) ⇒ y(v) ∈ Yz(e).labels(v)) ⇒ " +
				"    «stageCoeff»(0, e, y) = «transformed»(e, y)",
		},
		Conclusion: "Dg(0, e) = Zz(e)",
		Abbrev: Abbrev{
			// The labels of the stage tensor: the new basis at the origin and
			// the active sites of the first t lines, the old basis elsewhere.
			{Name: "stageLabels", Text: "λt:num. λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0) ∨ v ∈ conv_active(t, g), Xz(e).labels(v), Yz(e).labels(v))"},
			{Name: "originLabels", Text: "λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0), Lz, Yz(e).labels(v))"},
			// The coefficient of a word at stage t: the origin part times the
			// factors of the s + 1 lines.
			{Name: "stageCoeff", Text: "λt:num. λe:(num → num). λy:((num → real) → num → num). " +
				"    window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {j:num | j < s + 1}, " +
				"            λj:num. Fc(t, e, y, j)))"},
			// The coefficient of the transformed tensor: the weighted sum over
			// the replacements of the origin letter of the old coefficients.
			{Name: "transformed", Text: "λe:(num → num). λy:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        Rz(y(depth_site(&0))), " +
				"        λa:(num → num). " +
				"            window_field(S, z).mul(wz(y(depth_site(&0)), a), " +
				"                Yz(e).coeff( " +
				"                    λv:(num → real). COND(v = depth_site(&0), Φ(y(depth_site(&0)), a), y(v)))))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		s *Expr[Nat],
		g *Expr[Real],
		A *Expr[Set[Fun[Nat, Real]]],
		Lz *Expr[Set[Fun[Nat, Nat]]],
		Rz *Arrow[Fun[Nat, Nat], Set[Fun[Nat, Nat]]],
		Φ *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]],
		wz *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
		Xz, Yz, Zz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
		originPart *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
		Fc *Expr[Fun3[Nat, Fun[Nat, Nat], Fun2[Fun[Nat, Real], Nat, Nat], Fun[Nat, blockScalar]]],
		Dg *Arrow2[Nat, Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
		e *Arrow[Nat, Nat],
		origin, stages, transformed, originBasis, format, coefficients Fact,
	) {
		type word = Fun2[Fun[Nat, Real], Nat, Nat]
		type basis = Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]
		zeroLabels := a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λv:(num → real). λi:num. 0")
		originLabels := a.TermAs[basis]("«originLabels»(e)")
		originSite := a.TermAs[Fun[Nat, Real]]("depth_site(&0)")
		inactive := a.Have(
			"No line is active before the first stage",
			"∀v:(num → real). v ∉ conv_active(0, g)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("v")
				b.Do(Simp(Fwd(ConvActiveDef)))
				b.Show(
					"No line index lies below zero",
					ByArith())
			}))
		basisAtZero := a.Have(
			"Before the first stage only the origin carries the new basis",
			"«stageLabels»(0, e) = «originLabels»(e)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				v := b.FixAs[Fun[Nat, Real]]("v")
				b.Fix("x")
				b.Show(
					"At the origin the new basis is Lz, elsewhere nothing has changed",
					By(originBasis, inactive.At(v)))
			}))
		identity := a.Have(
			"A word on the origin basis satisfies the coefficient identity",
			Statement{
				Binders: "∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e))",
				},
				Conclusion: "«stageCoeff»(0, e, y) = «transformed»(e, y)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[word]("y")
				onBasis := b.Assume()
				atOrigin := b.Have(
					"The letter at the origin lies in the origin basis",
					"y(depth_site(&0)) ∈ Lz",
					By(
						onBasis,
						origin,
						indexed_functions.IndexedFunctionsCoordinate.At(A, zeroLabels, originLabels, originSite, y)))
				away := b.Have(
					"Every other letter lies in the basis of the augmented tensor",
					"∀v:(num → real). v ≠ depth_site(&0) ⇒ y(v) ∈ Yz(e).labels(v)",
					Derive(func(c *Argument) {
						v := c.FixAs[Fun[Nat, Real]]("v")
						offOrigin := c.Assume()
						c.Cases(c.TermAs[Bool]("v ∈ A"))
						c.When(
							"On a site of the block the word reads the basis there",
							func(d *Argument, onSite Fact) {
								d.Show(
									"The basis off the origin is the augmented one",
									By(
										Normalized,
										onBasis,
										onSite,
										offOrigin,
										indexed_functions.IndexedFunctionsCoordinate.At(A, zeroLabels, originLabels, v, y)))
							})
						c.Otherwise(
							"Off the sites of the block both the word and the basis are trivial",
							func(d *Argument, offSite Fact) {
								trivialBasis := d.Have(
									"The augmented tensor has the trivial basis off its sites",
									"Yz(e).labels(v) = {λi:num. 0}",
									By(
										format,
										offSite,
										site_tensor.SiteTensorOnDef.At(
											d.TermAs[RingOps[blockScalar]]("field_ring(window_field(S, z))"), A, Yz.Apply(e))))
								zeroLetter := d.Have(
									"The word reads the zero letter off the sites",
									"y(v) = λi:num. 0",
									BySets(offSite, onBasis, indexed_functions.IndexedFunctionsDef.At(A, zeroLabels, originLabels)))
								d.Show(
									"The zero letter is the one element of the trivial basis",
									BySets(trivialBasis, zeroLetter))
							})
					}))
				b.Show(
					"Apply the coefficient identity to the word",
					By(atOrigin, coefficients.At(y), away))
			}))
		masked := a.Have(
			"On the origin basis the masked coefficient functions agree",
			"(λy:((num → real) → num → num). "+
				"    COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e)), "+
				"        «stageCoeff»(0, e, y), "+
				"        window_field(S, z).zero)) = "+
				"(λy:((num → real) → num → num). "+
				"    COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e)), "+
				"        «transformed»(e, y), "+
				"        window_field(S, z).zero))",
			Derive(func(b *Argument) {
				b.Do(Funext())
				y := b.FixAs[word]("y")
				b.Fix("x")
				vertical := b.Have(
					"A site is the origin exactly when all its coordinates are",
					"∀v:(num → real). (∀n:num. v(n) = depth_site(&0)(n)) ⇔ v = depth_site(&0)",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("v")
						c.Do(Funext())
						c.Do(Refl())
					}))
				b.Show(
					"Both masks vanish off the basis and agree on it",
					By(vertical, identity.At(y)))
			}))
		a.Do(stages.Rw())
		a.Do(transformed.Rw())
		a.Do(basisAtZero.Rw())
		a.Show(
			"The two tensors have the same labels and the same coefficients",
			By(masked))
	}),
})}

// PositiveSites — at a positive spacing the depth site of every
// line lies apart from the origin: its second coordinate is positive.
var PositiveSites = positiveSitesThm{family.Add(registry.ProofEntry{
	Name: "PositiveSites",
	Key:  "prop_e4cb297b8156e7aa",
	Build: family.Theorem(Statement{
		Binders:    "∀g:real. ∀j:num.",
		Hypotheses: []string{"&0 < g"},
		Conclusion: "depth_site(&(j + 1) * g) ≠ depth_site(&0)",
	}, func(a *Argument, g *Expr[Real], j *Expr[Nat], positive Fact) {
		distinct := a.Have(
			"The second coordinate of the depth site is positive",
			"depth_site(&(j + 1) * g)(1) ≠ depth_site(&0)(1)",
			Simp(Fwd(plane_sector.DepthSiteDef)),
			ByArith(positive))
		a.Show(
			"Sites that differ in a coordinate differ",
			By(distinct))
	}),
})}
