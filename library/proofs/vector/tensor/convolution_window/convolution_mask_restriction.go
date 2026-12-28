package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/registry"
)

// MaskRestriction — the weighted terms of the block T, the n
// copies of the input list projected to the degrees d and truncated at l,
// restrict simultaneously to the weighted terms of the truncated copies:
// the weighted terms of the copies are tensors on conv_sites with labels
// common to all words, since the copies have their legs on conv_sites and
// the weights are scalars, and the degree projection then applies.
var MaskRestriction = maskRestrictionThm{family.Add(registry.ProofEntry{
	Name: "MaskRestriction",
	Key:  "prop_30e0db95f2f20b77",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s n l:num. " +
			"∀g:real. " +
			"∀d:(num → num → num). " +
			"∀r:real. " +
			"∀ι:((num → real) → num). " +
			"∀A J:set(num → real). " +
			"∀T:cone_context(rational_function(complex)). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀B:num. " +
			"∀ω:((num → real) → (num → num) → rational_function(complex)).",
		Hypotheses: []string{
			"0 < k",
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"cone_context_on(window_field(S, z), " +
				"    window_valuation(S, z), " +
				"    conv_inputs(S, z, U, I₁, I₂, k, s, g))",
			"T = " +
				"cone_truncate(window_field(S, z), " +
				"    l, " +
				"    multidegree_block(window_field(S, z), " +
				"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"        λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"        λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"        conv_query_count(k, s)))",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"ω = " +
				"λv:(num → real). λα:(num → num). " +
				"    monoid_pow(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        γ(v), " +
				"        Σ_{c<n} conv_gain(k, B, λi:num. α(num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0))))",
			"finite(A)",
			"J ⊆ A",
			"∀v:(num → real). v ∈ J ⇒ γ(v) ∈ window_field(S, z).carrier",
		},
		Conclusion: "simultaneous_restriction(window_field(S, z), " +
			"    window_valuation(S, z), " +
			"    A, " +
			"    cone_assignments(T), " +
			"    λe:(num → num). " +
			"        site_tensor_of(cone_term(window_field(S, z), T, e).labels, " +
			"            λy:((num → real) → num → num). " +
			"                window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
			"                        window_field(S, z).one, " +
			"                        J, " +
			"                        λv:(num → real). ω(v, y(v))), " +
			"                    cone_term(window_field(S, z), T, e).coeff(y))), " +
			"    «weighted»)",
		Abbrev: Abbrev{
			{Name: "weighted", Text: "λe:(num → num). " +
				"    site_tensor_of(cone_term(window_field(S, z), " +
				"            cone_truncate(window_field(S, z), " +
				"                l, " +
				"                cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)), " +
				"            e).labels, " +
				"        λy:((num → real) → num → num). " +
				"            window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    J, " +
				"                    λv:(num → real). ω(v, y(v))), " +
				"                cone_term(window_field(S, z), " +
				"                    cone_truncate(window_field(S, z), " +
				"                        l, " +
				"                        cone_copies(window_field(S, z), " +
				"                            conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"                            n)), " +
				"                    e).coeff(y)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		uniform := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀ν:(rational_function(complex) → real). " +
				"∀C:cone_context(rational_function(complex)). " +
				"∀l:num. " +
				"∀A:set(num → real). " +
				"∀F:(((num → real) → num → num) → rational_function(complex)).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"finite(A)",
				"image(C.site, {j:num | j < C.legs}) ⊆ A",
				"∀y:((num → real) → num → num). F(y) ∈ K.carrier",
			},
			Conclusion: "(∀e:(num → num). " +
				"    e ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on(field_ring(K), " +
				"        A, " +
				"        (λe:(num → num). " +
				"            (λT:site_tensor(rational_function(complex), num → real). " +
				"                site_tensor_of(T.labels, " +
				"                    λy:((num → real) → num → num). K.mul((F)(y), T.coeff(y))))( " +
				"                cone_term(K, cone_truncate(K, l, C), e)))(e))) ∧ " +
				"(∀e f:(num → num). " +
				"    e ∈ cone_assignments(C) ∧ f ∈ cone_assignments(C) ⇒ " +
				"    (λe:(num → num). " +
				"        (λT:site_tensor(rational_function(complex), num → real). " +
				"            site_tensor_of(T.labels, " +
				"                λy:((num → real) → num → num). K.mul((F)(y), T.coeff(y))))( " +
				"            cone_term(K, cone_truncate(K, l, C), e)))(e).labels = " +
				"    (λe:(num → num). " +
				"        (λT:site_tensor(rational_function(complex), num → real). " +
				"            site_tensor_of(T.labels, " +
				"                λy:((num → real) → num → num). K.mul((F)(y), T.coeff(y))))( " +
				"            cone_term(K, cone_truncate(K, l, C), e)))(f).labels)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			ν *Arrow[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real],
			C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			l *Expr[Nat],
			A *Expr[Set[Fun[Nat, Real]]],
			F *Arrow[Fun[Fun[Nat, Real], Fun[Nat, Nat]], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			scalar, valid, bounded, legs, values Fact,
		) {
			weight := a.Have(
				"Multiplication by a scalar function preserves a tensor on the ambient set",
				Statement{
					Binders:    "∀Y:site_tensor(rational_function(complex), num → real).",
					Hypotheses: []string{"site_tensor_on(field_ring(K), A, Y)"},
					Conclusion: "site_tensor_on(field_ring(K), " +
						"    A, " +
						"    (λT:site_tensor(rational_function(complex), num → real). " +
						"        site_tensor_of(T.labels, λy:((num → real) → num → num). K.mul((F)(y), T.coeff(y))))(Y))",
				},
				Derive(func(a *Argument) {
					a.Fix()
					tensorOn := a.Assume()
					a.Do(Simp(
						Fwd(site_tensor.SiteTensorOnDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)))
					tensor := a.Conjuncts(
						a.Unfolded(tensorOn, site_tensor.SiteTensorOnDef),
						"The sites are finite",
						"The labels are finite",
						"Labels outside the support are trivial",
						"Valid coefficients are scalars",
						"Invalid labels have zero coefficient")
					a.Fix()
					a.Fix()
					a.Fix()
					a.Fix()
					a.Do(By(
						tensor[0],
						At(values, a.Term("y")),
						At(tensor[4], a.Term("y")),
						At(tensor[3], a.Term("y")),
						At(tensor[1], a.Term("s")),
						At(tensor[2], a.Term("s")),
						At(comm_ring.MulRightZeroOn.Read(field.RingOn.Read(scalar)), a.Term("F(y)")),
						At(comm_ring.MulIn.Read(field.RingOn.Read(scalar)), a.Term("F(y)"), a.Term("Y.coeff(y)"))))
				}))
			a.Do(SplitConj(Case(
				"The weighted terms are valid",
				Derive(func(a *Argument) {
					a.Fix()
					word := a.Assume()
					cut := a.Have(
						"The truncated body is a tensor on its legs",
						"site_tensor_on(field_ring(K), {j:num | j < C.legs}, site_truncate(field_ring(K), l, C.body(e)))",
						By(word, valid, At(cone_context.ConeTruncateOnLegs, K, ν, C, l, a.Term("e"))))
					grouped := a.Have(
						"Grouping places the tensor on the image of its site map",
						"site_tensor_on(field_ring(K), "+
							"    image(C.site, {j:num|j < C.legs}), "+
							"    site_group(field_ring(K), site_truncate(field_ring(K), l, C.body(e)), C.site))",
						By(
							cut,
							At(
								index_placement.GroupOn.Read(field.RingOn.Read(scalar)),
								a.Term("{j:num|j < C.legs}"),
								a.Term("site_truncate(field_ring(K), l, C.body(e))"),
								a.Term("C.site"))))
					term := a.Have(
						"The truncated term is supported on the ambient set",
						"site_tensor_on(field_ring(K), A, cone_term(K, cone_truncate(K, l, C), e))",
						Derive(func(a *Argument) {
							extend := a.Have(
								"Enlarge the site set to the ambient grid",
								"site_tensor_on(field_ring(K), "+
									"    A, "+
									"    site_group(field_ring(K), site_truncate(field_ring(K), l, C.body(e)), C.site))",
								By(
									bounded,
									legs,
									grouped,
									At(
										site_tensor.OnMono,
										a.Term("field_ring(K)"),
										a.Term("image(C.site, {j:num|j < C.legs})"),
										A,
										a.Term("site_group(field_ring(K), site_truncate(field_ring(K), l, C.body(e)), C.site)"))))
							a.Do(Simp(
								Fwd(cone_context.ConeTermDef),
								Fwd(cone_context.ConeTruncateDef),
								Fwd(cone_context.ConeBodyDef),
								Fwd(cone_context.ConeSiteDef)))
							a.Do(By(extend))
						}))
					a.Do(By(At(weight, a.Term("cone_term(K, cone_truncate(K, l, C), e)")), term))
				})), Case(
				"The weighted terms have uniform labels",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					words := a.Assume()
					labels := a.Have(
						"The body labels do not depend on the chosen assignment",
						"C.body(e).labels = C.body(f).labels",
						By(words, At(cone_context.ConeOneFormat.Read(valid), a.Term("e"), a.Term("f"))))
					a.Do(Simp(
						Fwd(cone_context.ConeTermDef),
						Fwd(cone_context.ConeTruncateDef),
						Fwd(cone_context.ConeBodyDef),
						Fwd(cone_context.ConeSiteDef),
						Fwd(index_placement.SiteGroupDef),
						Fwd(tensor_family.SiteTruncateDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)))
					a.Do(By(Normalized, labels))
				}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U *Arrow2[Nat, D, Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, n, l *Expr[Nat],
			g *Expr[Real],
			d *Arrow2[Nat, Nat, Nat],
			r *Expr[Real],
			ι *Arrow[Fun[Nat, Real], Nat],
			A, J *Expr[Set[Fun[Nat, Real]]],
			T *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			γ *Arrow[Fun[Nat, Real], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			B *Expr[Nat],
			ω *Arrow2[Fun[Nat, Real], Fun[Nat, Nat], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
			inputVariables, price, valid, identify, grid, definition, bounded, subset, bases Fact,
		) {
			absolute := a.Have(
				"Read the logarithmic absolute value from the functional",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(price)))
			scalar := a.Have(
				"Read the underlying field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			finite := a.Have(
				"The active grid is finite",
				"finite(J)",
				By(bounded, subset, At(finite_set.FiniteSubset, J, A)))
			weights := a.Have(
				"Every diagonal product is a scalar",
				"∀y:((num → real) → num → num). "+
					"    module_sum(window_field(S, z).mul, "+
					"        window_field(S, z).one, "+
					"        J, "+
					"        λv:(num → real). ω(v, y(v))) ∈ "+
					"    window_field(S, z).carrier",
				Derive(func(a *Argument) {
					a.Fix()
					power := a.Have(
						"Each factor is a power of a scalar",
						"∀v:(num → real). v ∈ J ⇒ ω(v, y(v)) ∈ window_field(S, z).carrier",
						Derive(func(a *Argument) {
							a.Fix()
							active := a.Assume()
							a.Do(By(
								active,
								At(bases, a.Term("v")),
								definition,
								At(
									comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalar))),
									a.Term("γ(v)"),
									a.Term(
										"Σ_{c<n} conv_gain(k, B, λi:num. y(v, num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))"))))
						}))
					a.Do(By(
						finite,
						power,
						At(
							finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalar))),
							J,
							a.Term("λv:(num → real). ω(v, y(v))"))))
				}))
			inputSites := a.Simplified(
				GroupPremises(inputVariables, At(SitesBase, S, z, U, I1, I2, k, s, g, r)))
			inputs := a.Have(
				"The sites of the input list lie in the ambient grid",
				"cone_sites(conv_inputs(S, z, U, I₁, I₂, k, s, g), r) ⊆ A",
				BySets(grid, inputSites))
			copies := a.Have(
				"The copies use no sites outside the grid",
				"cone_sites(cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), r) ⊆ A",
				BySets(
					inputs,
					At(
						cone_copies.ConeCopiesSitesWithin,
						a.Term("window_field(S, z)"),
						a.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)"),
						n,
						r)))
			legs := a.Have(
				"Every leg of the copies lands in the grid",
				"image(cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n).site, "+
					"    {j:num | "+
					"        j < cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n).legs}) ⊆ "+
					"A",
				BySets(
					copies,
					At(
						cone_value.ConeSitesDef,
						a.Term("cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)"),
						r)))
			context := a.Have(
				"The copies form a context",
				"cone_context_on(window_field(S, z), "+
					"    window_valuation(S, z), "+
					"    cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n))",
				By(
					price,
					valid,
					At(
						cone_copies.ConeCopiesValue,
						a.Term("window_field(S, z)"),
						a.Term("window_valuation(S, z)"),
						a.Term("window_price(S, z)"),
						a.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)"),
						n)))
			domain := a.Have(
				"Neither a degree mask nor truncation changes the assignment domain",
				"∀C:cone_context(rational_function(complex)). ∀M:(num → set(num)). ∀β:(num → num). ∀t:num. "+
					"    cone_assignments(cone_truncate(window_field(S, z), "+
					"            l, "+
					"            multidegree_block(window_field(S, z), C, M, β, t))) = "+
					"    cone_assignments(C)",
				Derive(func(a *Argument) {
					a.Fix()
					a.Fix()
					a.Fix()
					a.Fix()
					a.Induct("t")
					a.Base(
						"Cut the unprojected context",
						func(a *Argument) {
							a.Do(Simp(
								Fwd(window_penalty.MultidegreeBlockDef),
								Fwd(window_penalty.DegreeBlockDef),
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(cone_context.ConeArityDef),
								Fwd(cone_context.ConeAlphabetDef),
								Fwd(cone_context.ConeTruncateDef)))
							a.Do(Basic())
						})
					a.Step(
						"A further mask leaves assignments unchanged",
						func(a *Argument, previous Fact) {
							a.Do(Simp(
								Fwd(window_penalty.MultidegreeBlockDef),
								Fwd(window_penalty.DegreeBlockDef),
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(cone_context.ConeArityDef),
								Fwd(cone_context.ConeAlphabetDef),
								Fwd(cone_context.ConeTruncateDef)))
							reduced := a.Simplified(
								previous,
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(cone_context.ConeArityDef),
								Fwd(cone_context.ConeAlphabetDef),
								Fwd(cone_context.ConeTruncateDef))
							a.Do(By(reduced))
						})
				}))
			assignments := a.Have(
				"The chosen block uses the same words as the full tensor power",
				"cone_assignments(T) = "+
					"cone_assignments(cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n))",
				By(
					Normalized,
					identify,
					At(
						domain,
						a.Term("cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)"),
						a.Term("λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}"),
						a.Term("λq:num. d(div(q, s + 1), rem(q, s + 1))"),
						a.Term("conv_query_count(k, s)"))))
			weighted := a.Simplified(GroupPremises(
				scalar,
				bounded,
				weights,
				legs,
				context,
				At(
					uniform,
					a.Term("window_field(S, z)"),
					a.Term("window_valuation(S, z)"),
					a.Term("cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)"),
					l,
					A,
					a.Term(
						"λy:((num → real) → num → num). "+
							"    module_sum(window_field(S, z).mul, window_field(S, z).one, J, λv:(num → real). ω(v, y(v)))"))))
			format := a.Conjuncts(
				weighted,
				"The weighted terms of the copies are tensors on the grid",
				"Their labels are common to all words")
			weightedValid := a.Have(
				"The weighted terms are tensors on the grid at every word of the block",
				Statement{
					Binders:    "∀e:(num → num).",
					Hypotheses: []string{"e ∈ cone_assignments(T)"},
					Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, «weighted»(e))",
				},
				Derive(func(a *Argument) {
					a.Do(assignments.Rw())
					a.Do(By(format[0]))
				}))
			weightedLabels := a.Have(
				"The weighted terms have the same labels at every word of the block",
				Statement{
					Binders:    "∀e f:(num → num).",
					Hypotheses: []string{"e ∈ cone_assignments(T)", "f ∈ cone_assignments(T)"},
					Conclusion: "«weighted»(e).labels = «weighted»(f).labels",
				},
				Derive(func(a *Argument) {
					a.Do(assignments.Rw())
					a.Do(By(format[1]))
				}))
			projection := a.Simplified(GroupPremises(
				price,
				identify,
				grid,
				bounded,
				subset,
				definition,
				bases,
				weightedValid,
				weightedLabels,
				At(DegreeProjection, S, z, U, I1, I2, k, s, n, l, g, d, r, ι, A, J, T, γ, B, ω)))
			a.Do(By(projection))
		})
	}),
})}
