package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// StageFormat — the stage tensor of a block at stage t is a
// tensor on the sites of the block: its labels are the corrected input
// labels at the origin and the first t active depths and the attached
// labels elsewhere, its coefficient on a word of those labels is the origin
// part times the product of the line factors, and the origin part and every
// line factor are scalars of the window field. The labels come from the
// truncated input and attached terms, which are tensors on the sites; the
// factors are products of power query entries and powers of the multipliers
// and of the lifted letters, all in the field.
var StageFormat = stageFormatThm{family.Add(registry.ProofEntry{
	Name: "StageFormat",
	Key:  "prop_5c553a88819888d6",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s m b:num. " +
			"∀h g ρ r:real. " +
			"∀B l:num. " +
			"∀ι:((num → real) → num). " +
			"∀A:set(num → real). " +
			"∀V H:cone_context(rational_function(complex)). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀L:num. " +
			"∀Yz Xz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa Fz Fx:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
			"∀Dg:(num → (num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀t:num. " +
			"∀e:(num → num).",
		Hypotheses: []string{
			"0 < k",
			"0 < s",
			"window_block_on(S, z)",
			"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
			"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			"V = conv_inputs(S, z, U, I₁, I₂, k, s, g)",
			"H = conv_attached(S, z, U, W, I₁, I₂, k, s, g)",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"γ = conv_ratio(S, z, U, W, ι)",
			"finite(A)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), V)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), H)",
			"Yz = λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), x)",
			"Xz = " +
				"λx:(num → num). " +
				"    site_tensor_of( " +
				"        cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), x).labels, " +
				"        λy:((num → real) → num → num). " +
				"            window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    conv_active(s, g), " +
				"                    λv:(num → real). " +
				"                        monoid_pow(window_field(S, z).mul, " +
				"                            window_field(S, z).one, " +
				"                            γ(v), " +
				"                            conv_gain(k, " +
				"                                B, " +
				"                                λi:num. y(v, num_pair(conv_leg(k, s, i, ι(v)) + 1, 0))))), " +
				"                cone_term(window_field(S, z), " +
				"                    cone_truncate(window_field(S, z), l, V), " +
				"                    x).coeff(y)))",
			"originPart = " +
				"λe:(num → num). λq:(num → num). " +
				"    COND((∀i:num. i < 2 * k ⇒ q(num_pair(i, 0)) = e(i)) ∧ " +
				"        (∀i j:num. i < 2 * k ∧ j < s + 1 ⇒ q(num_pair(conv_leg(k, s, i, j), 0)) = e(i)), " +
				"        window_field(S, z).one, " +
				"        window_field(S, z).zero)",
			"Fa = " +
				"λe:(num → num). λq:(num → num). λp:(num → num). λj:num. " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {i:num | i < 2 * k}, " +
				"        λi:num. " +
				"            power_query_entry(window_field(S, z), " +
				"                U(j, z), " +
				"                S.modulus(z), " +
				"                S.lift(z, e(i)), " +
				"                p(num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
				"                q(num_pair(conv_leg(k, s, i, j) + 2, 0))))",
			"Fz = " +
				"λe:(num → num). λq:(num → num). λp:(num → num). λj:num. " +
				"    window_field(S, z).mul(window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {a:num | a < 2 * k - 1}, " +
				"                λa:num. " +
				"                    monoid_pow(window_field(S, z).mul, " +
				"                        window_field(S, z).one, " +
				"                        window_field(S, z).mul(W(j, z), " +
				"                            module_sum(window_field(S, z).add, " +
				"                                window_field(S, z).zero, " +
				"                                conv_diag(k, a), " +
				"                                λi:num. " +
				"                                    window_field(S, z).mul(S.lift(z, e(i)), " +
				"                                        S.lift(z, e(k + (a - i)))))), " +
				"                        p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0)))), " +
				"            module_sum(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                {i:num | i < 2 * k}, " +
				"                λi:num. " +
				"                    monoid_pow(window_field(S, z).mul, " +
				"                        window_field(S, z).one, " +
				"                        window_field(S, z).mul(U(j, z), S.lift(z, e(i))), " +
				"                        p(num_pair(conv_leg(k, s, i, j) + 1, 0))))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {i:num | i < 2 * k}, " +
				"            λi:num. " +
				"                power_query_entry(window_field(S, z), " +
				"                    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), " +
				"                    S.modulus(z), " +
				"                    window_field(S, z).zero, " +
				"                    p(num_pair(conv_leg_count(k, s) + " +
				"                            3 * conv_output_count(k, s) + " +
				"                            3 * (i * s + j) + " +
				"                            1, " +
				"                            0)), " +
				"                    q(num_pair(conv_leg(k, s, i, j) + 2, 0)))))",
			"Fx = " +
				"λe:(num → num). λq:(num → num). λp:(num → num). λj:num. " +
				"    window_field(S, z).mul(monoid_pow(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            γ(conv_depth(g, j)), " +
				"            conv_gain(k, B, λi:num. p(num_pair(conv_leg(k, s, i, j) + 1, 0)))), " +
				"        Fa(e, q, p, j))",
			"Fc = " +
				"λt:num. λe:(num → num). λy:((num → real) → num → num). λj:num. " +
				"    COND(j < s, " +
				"        COND(j < t, " +
				"            Fx(e, y(depth_site(&0)), y(conv_depth(g, j)), j), " +
				"            Fz(e, y(depth_site(&0)), y(conv_depth(g, j)), j)), " +
				"        Fa(e, y(depth_site(&0)), y(conv_depth(g, j)), j))",
			"Dg = " +
				"λt:num. λe:(num → num). " +
				"    site_tensor_of(«stageLabels»(t, e), " +
				"        λy:((num → real) → num → num). " +
				"            COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «stageLabels»(t, e)), " +
				"                «stageCoeff»(t, e, y), " +
				"                window_field(S, z).zero))",
			"e ∈ cone_assignments(V)",
		},
		Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Dg(t, e)) ∧ " +
			"Dg(t, e).labels = «stageLabels»(t, e) ∧ " +
			"(∀y:((num → real) → num → num). " +
			"    y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(t, e).labels) ⇒ " +
			"    Dg(t, e).coeff(y) = «stageCoeff»(t, e, y)) ∧ " +
			"(∀y:((num → real) → num → num). " +
			"    originPart(e, y(depth_site(&0))) ∈ window_field(S, z).carrier ∧ " +
			"    (∀j:num. j < s + 1 ⇒ Fc(t, e, y, j) ∈ window_field(S, z).carrier))",
		Abbrev: Abbrev{
			// The labels of the stage tensor: the corrected input labels at
			// the origin and the active sites of the first t lines, the
			// attached labels elsewhere.
			{Name: "stageLabels", Text: "λt:num. λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0) ∨ v ∈ conv_active(t, g), Xz(e).labels(v), Yz(e).labels(v))"},
			// The coefficient of a word at stage t: the origin part times the
			// factors of the s + 1 lines.
			{Name: "stageCoeff", Text: "λt:num. λe:(num → num). λy:((num → real) → num → num). " +
				"    window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
				"        module_sum(window_field(S, z).mul, " +
				"            window_field(S, z).one, " +
				"            {j:num | j < s + 1}, " +
				"            λj:num. Fc(t, e, y, j)))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow[Nat, Fun[D, blockScalar]],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s, m, b *Expr[Nat],
		h, g, ρ, r *Expr[Real],
		B, l *Expr[Nat],
		ι *Arrow[Fun[Nat, Real], Nat],
		A *Expr[Set[Fun[Nat, Real]]],
		V, H *Expr[ConeContext[blockScalar]],
		γ *Arrow[Fun[Nat, Real], blockScalar],
		L *Expr[Nat],
		Yz, Xz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
		originPart *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], blockScalar]],
		Fa, Fz, Fx *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, blockScalar]]]],
		Fc *Arrow[Nat, Fun[Fun[Nat, Nat], Fun[Fun[Fun[Nat, Real], Fun[Nat, Nat]], Fun[Nat, blockScalar]]]],
		Dg *Arrow[Nat, Fun[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]]],
		t *Expr[Nat],
		e *Arrow[Nat, Nat],
		positive, active, block, levels, index Fact,
		inputsDef, attachedDef, sitesDef, ratioDef Fact,
		finiteSites, inputsOn, attachedOn Fact,
		augmentedDef, correctedDef, originDef, retainedDef, outputDef, scaledDef, factorDef, stageDef Fact,
		assigned Fact,
	) {
		F := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
		ν := a.TermAs[Fun[blockScalar, Real]]("window_valuation(S, z)")
		blockData := a.Conjuncts(
			a.Unfolded(block, WindowBlockOnDef),
			"The price is a tensor functional",
			"The residue ring is a window ring",
			"The residue group is finite",
			"The residue group is abelian",
			"The lifts carry the letters into the field")
		levelData := a.Conjuncts(
			a.Unfolded(levels, BlockLevelsDef),
			"The input multipliers are nonzero scalars of negative valuation",
			"The input multipliers have the scores of their lines",
			"The output multipliers are nonzero scalars of the prescribed valuations")
		ratioAt := a.Unfolded(ratioDef, ConvRatioDef)
		scalarField := a.Have(
			"Work over the local field",
			"field_on(window_field(S, z))",
			By(blockData[0], tensor_functional.TensorFunctionalValuation, ultrametric_log_abs.LogAbsField))
		baseSites := a.Simplified(GroupPremises(positive, At(SitesBase, S, z, U, I1, I2, k, s, g, r)))
		inputSites := a.Have(
			"The input list uses only the sites of the block",
			"cone_sites(conv_inputs(S, z, U, I₁, I₂, k, s, g), r) ⊆ A",
			BySets(baseSites, sitesDef))
		inputSitesV := a.Have(
			"So does the input context V",
			"cone_sites(V, r) ⊆ A",
			Derive(func(a *Argument) {
				a.Do(inputsDef.Rw())
				a.Do(By(inputSites))
			}))
		depths := a.Have(
			"The depth of the line of every query is a site of the block",
			"∀i:num. depth_site(&(rem(i, s) + 1) * g) ∈ A",
			Derive(func(a *Argument) {
				a.Fix()
				remainder := a.Have(
					"The remainder is a line below the guard",
					"rem(i, s) < s + 1",
					ByArith(active, At(nat_div_mod.ModLessThan, a.Term("i"), s)))
				witness := a.Have(
					"The line indexed by the remainder has this depth",
					"∃j:num. j < s + 1 ∧ depth_site(&(rem(i, s) + 1) * g) = depth_site(&(j + 1) * g)",
					BySets(remainder))
				a.Do(sitesDef.Rw())
				a.Do(Simp(Fwd(ConvSitesDef), Fwd(ConvDepthDef)))
				a.Do(BySets(witness))
			}))
		outputSites := a.Simplified(GroupPremises(
			depths,
			inputSites,
			At(
				SitesAttach,
				S,
				z,
				r,
				A,
				a.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)"),
				a.Term("λi:num. conv_hull(I₁, I₂)"),
				a.Term("λi:num. S.lift(z)"),
				a.Term("λi:num. W(rem(i, s), z)"),
				a.Term("λi:num. depth_site(&(rem(i, s) + 1) * g)"),
				a.Term("λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y)"))))
		outputList := a.Have(
			"The output queries add no site",
			"cone_sites(probe_list_attach(window_field(S, z), "+
				"        conv_inputs(S, z, U, I₁, I₂, k, s, g), "+
				"        λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), "+
				"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), "+
				"        conv_output_count(k, s)), "+
				"    r) ⊆ "+
				"A",
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(ConvQueryDef), Fwd(tensor_window.WindowQueryDef), Fwd(ConvDepthDef)))
				a.Do(By(At(outputSites, a.Term("conv_output_count(k, s)"))))
			}))
		auxiliarySites := a.Simplified(GroupPremises(
			depths,
			outputList,
			At(
				SitesAttach,
				S,
				z,
				r,
				A,
				a.Term(
					"probe_list_attach(window_field(S, z), "+
						"    conv_inputs(S, z, U, I₁, I₂, k, s, g), "+
						"    λr:num. conv_query(S, z, W, I₁, I₂, s, g, r), "+
						"    λr:num. λy:(num → num). conv_coeff(S.ring(z), k, div(r, s), y), "+
						"    conv_output_count(k, s))"),
				a.Term("λi:num. COND(div(i, s) < k, I₁, I₂)"),
				a.Term("λi:num. λx:num. window_field(S, z).zero"),
				a.Term("λi:num. window_field(S, z).mul(W(rem(i, s), z), window_field(S, z).inv(U(rem(i, s), z)))"),
				a.Term("λi:num. depth_site(&(rem(i, s) + 1) * g)"),
				a.Term("λr:num. λy:(num → num). S.ring(z).zero"))))
		attachedSites := a.Have(
			"The attached list uses only the sites of the block",
			"cone_sites(H, r) ⊆ A",
			Derive(func(a *Argument) {
				a.Do(attachedDef.Rw())
				a.Do(Simp(Fwd(ConvAttachedDef)))
				a.Do(By(At(auxiliarySites, a.Term("2 * k * s"))))
			}))
		inputFormat := a.Simplified(GroupPremises(
			scalarField, finiteSites, inputSitesV, inputsOn, At(QueryTensor, F, ν, V, A, r, l)))
		outputFormat := a.Simplified(GroupPremises(
			scalarField, finiteSites, attachedSites, attachedOn, At(QueryTensor, F, ν, H, A, r, L)))
		inInputs := a.Have(
			"The assignment is one of the input list",
			"e ∈ cone_assignments(conv_inputs(S, z, U, I₁, I₂, k, s, g))",
			By(Normalized, assigned, inputsDef))
		lifts := a.Simplified(GroupPremises(
			blockData[4], inInputs, At(MultiplierUnits, S, z, U, I1, I2, k, s, g, e)))
		diagonals := a.Have(
			"Every convolution coefficient of the lifted letters belongs to the field",
			"∀a:num. "+
				"    module_sum(window_field(S, z).add, "+
				"        window_field(S, z).zero, "+
				"        conv_diag(k, a), "+
				"        λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i))))) ∈ "+
				"    window_field(S, z).carrier",
			Derive(func(a *Argument) {
				a.Fix()
				a.Do(Simp(Fwd(ConvDiagDef)))
				finiteDiagonal := a.Have(
					"The diagonal is finite",
					"finite({i:num | i < k ∧ i ≤ a ∧ a - i < k})",
					BySets(
						At(num_segment.FiniteBelowStrict, k),
						At(
							finite_set.FiniteSubset,
							a.Term("{i:num | i < k ∧ i ≤ a ∧ a - i < k}"),
							a.Term("{i:num | i < k}"))))
				products := a.Have(
					"The product of two lifted letters on the diagonal lies in the field",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < k", "i ≤ a", "a - i < k"},
						Conclusion: "window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i)))) ∈ " +
							"window_field(S, z).carrier",
					},
					Derive(func(a *Argument) {
						a.Fix()
						onDiagonal := a.Assume()
						indices := a.Have(
							"Both indices are input letters",
							"i < 2 * k ∧ k + (a - i) < 2 * k",
							ByArith(onDiagonal))
						letters := a.Have(
							"Lift both letters",
							"S.lift(z, e(i)) ∈ window_field(S, z).carrier ∧ "+
								"S.lift(z, e(k + (a - i))) ∈ window_field(S, z).carrier",
							By(lifts, indices))
						a.Show(
							"Multiply the two lifts",
							By(
								letters,
								At(
									Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
									a.Term("S.lift(z, e(i))"),
									a.Term("S.lift(z, e(k + (a - i)))"))))
					}))
				a.Show(
					"Sum the products over the diagonal",
					BySets(
						products,
						finiteDiagonal,
						At(
							Read(finite_sum.ModuleSumIn, Read(comm_ring.AddMonoidOn, Read(field.RingOn, scalarField))),
							a.Term("{i:num | i < k ∧ i ≤ a ∧ a - i < k}"),
							a.Term("λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i))))"))))
			}))
		factors := a.Have(
			"The origin part and each line factor are field elements",
			"∀y:((num → real) → num → num). "+
				"    originPart(e, y(depth_site(&0))) ∈ window_field(S, z).carrier ∧ "+
				"    (∀j:num. j < s + 1 ⇒ Fc(t, e, y, j) ∈ window_field(S, z).carrier)",
			Derive(func(a *Argument) {
				a.Fix()
				a.Do(SplitConj(Case(
					"The origin part is one or zero",
					Derive(func(a *Argument) {
						units := a.Have(
							"Zero and one are field elements",
							"window_field(S, z).zero ∈ window_field(S, z).carrier ∧ "+
								"window_field(S, z).one ∈ window_field(S, z).carrier",
							By(
								Read(comm_ring.ZeroIn, Read(field.RingOn, scalarField)),
								Read(comm_ring.OneIn, Read(field.RingOn, scalarField))))
						a.Do(originDef.Rw())
						a.Do(By(units))
					})), Case(
					"Each line factor is a field element",
					Derive(func(a *Argument) {
						a.Fix()
						within := a.Assume()
						columnDef := a.Let("q", a.Term("y(depth_site(&0))"))
						powerDef := a.Let("p", a.Term("y(conv_depth(g, j))"))
						selection := a.Have(
							"The factor of the line is the one its stage selects",
							"Fc(t, e, y, j) = COND(j < s, COND(j < t, Fx(e, q, p, j), Fz(e, q, p, j)), Fa(e, q, p, j))",
							By(factorDef, powerDef, columnDef))
						input := a.Have(
							"The input multiplier of the line belongs to the field",
							"U(j, z) ∈ window_field(S, z).carrier",
							ByArith(At(levelData[0], a.Term("0"), a.Term("j")), within, positive))
						retained := a.Have(
							"The retained input product belongs to the field",
							"Fa(e, q, p, j) ∈ window_field(S, z).carrier",
							Derive(func(a *Argument) {
								a.Do(retainedDef.Rw())
								entries := a.Have(
									"The input power entries lie in the field",
									Statement{
										Binders:    "∀i:num.",
										Hypotheses: []string{"i < 2 * k"},
										Conclusion: "power_query_entry(window_field(S, z), " +
											"    U(j, z), " +
											"    S.modulus(z), " +
											"    S.lift(z, e(i)), " +
											"    p(num_pair(conv_leg(k, s, i, j) + 1, 0)), " +
											"    q(num_pair(conv_leg(k, s, i, j) + 2, 0))) ∈ " +
											"window_field(S, z).carrier",
									},
									Derive(func(a *Argument) {
										a.Fix()
										inputLetter := a.Assume()
										letter := a.Have(
											"Lift the letter of the input",
											"S.lift(z, e(i)) ∈ window_field(S, z).carrier",
											By(lifts, inputLetter))
										inputEntry := a.Simplified(GroupPremises(
											scalarField,
											input,
											letter,
											lifts,
											At(
												EntryField,
												F,
												a.Term("U(j, z)"),
												a.Term("S.modulus(z)"),
												a.Term("S.lift(z, e(i))"),
												a.Term("p(num_pair(conv_leg(k, s, i, j) + 1, 0))"),
												a.Term("q(num_pair(conv_leg(k, s, i, j) + 2, 0))"))))
										a.Do(By(inputEntry))
									}))
								a.Show(
									"Multiply the entries over the inputs",
									BySets(
										entries,
										At(
											Read(finite_sum.ModuleSumIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, scalarField))),
											a.Term("{i:num | i < 2 * k}"),
											a.Term(
												"λi:num. "+
													"    power_query_entry(window_field(S, z), "+
													"        U(j, z), "+
													"        S.modulus(z), "+
													"        S.lift(z, e(i)), "+
													"        p(num_pair(conv_leg(k, s, i, j) + 1, 0)), "+
													"        q(num_pair(conv_leg(k, s, i, j) + 2, 0)))")),
										At(num_segment.FiniteBelowStrict, a.Term("2 * k"))))
							}))
						outputValue := a.Have(
							"The output multiplier of an active line belongs to the field",
							"j < s ⇒ W(j, z) ∈ window_field(S, z).carrier",
							By(levelData[2]))
						activeFactors := a.Have(
							"On an active line both the corrected and the output factor lie in the field",
							"j < s ⇒ Fx(e, q, p, j) ∈ window_field(S, z).carrier ∧ Fz(e, q, p, j) ∈ window_field(S, z).carrier",
							Derive(func(a *Argument) {
								onLine := a.Assume()
								multiplier := a.Have(
									"Read the output multiplier",
									"W(j, z) ∈ window_field(S, z).carrier",
									By(outputValue, onLine))
								inverse := a.Have(
									"Invert the input multiplier",
									"window_field(S, z).inv(U(j, z)) ∈ window_field(S, z).carrier",
									By(input, At(Read(field.InvIn, scalarField), a.Term("U(j, z)"))))
								quotient := a.Have(
									"Divide the output multiplier by the input multiplier",
									"window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))) ∈ window_field(S, z).carrier",
									By(
										inverse,
										multiplier,
										At(
											Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
											a.Term("W(j, z)"),
											a.Term("window_field(S, z).inv(U(j, z))"))))
								a.Do(SplitConj(Case(
									"The corrected factor is a power of the ratio times the retained product",
									Derive(func(a *Argument) {
										correction := a.Have(
											"Divide by the input multiplier once more",
											"window_field(S, z).mul(window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), "+
												"    window_field(S, z).inv(U(j, z))) ∈ "+
												"window_field(S, z).carrier",
											By(
												inverse,
												quotient,
												At(
													Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
													a.Term("window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z)))"),
													a.Term("window_field(S, z).inv(U(j, z))"))))
										ratio := a.Have(
											"The ratio at the depth of the line is this quotient",
											"γ(conv_depth(g, j)) ∈ window_field(S, z).carrier",
											By(ratioAt, index, onLine, correction))
										scalar := a.Have(
											"Raise the ratio to the gain of the line",
											"monoid_pow(window_field(S, z).mul, "+
												"    window_field(S, z).one, "+
												"    γ(conv_depth(g, j)), "+
												"    conv_gain(k, B, λi:num. p(num_pair(conv_leg(k, s, i, j) + 1, 0)))) ∈ "+
												"window_field(S, z).carrier",
											By(
												ratio,
												At(
													Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, scalarField))),
													a.Term("γ(conv_depth(g, j))"),
													a.Term("conv_gain(k, B, λi:num. p(num_pair(conv_leg(k, s, i, j) + 1, 0)))"))))
										a.Do(scaledDef.Rw())
										a.Show(
											"Multiply the power by the retained product",
											By(
												scalar,
												retained,
												At(
													Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
													a.Term(
														"monoid_pow(window_field(S, z).mul, "+
															"    window_field(S, z).one, "+
															"    γ(conv_depth(g, j)), "+
															"    conv_gain(k, B, λi:num. p(num_pair(conv_leg(k, s, i, j) + 1, 0))))"),
													a.Term("Fa(e, q, p, j)"))))
									})), Case(
									"The output factor is a product of powers and entries in the field",
									Derive(func(a *Argument) {
										convolution := a.Have(
											"Each scaled convolution coefficient raised to its power lies in the field",
											Statement{
												Binders:    "∀a:num.",
												Hypotheses: []string{"a < 2 * k - 1"},
												Conclusion: "monoid_pow(window_field(S, z).mul, " +
													"    window_field(S, z).one, " +
													"    window_field(S, z).mul(W(j, z), " +
													"        module_sum(window_field(S, z).add, " +
													"            window_field(S, z).zero, " +
													"            conv_diag(k, a), " +
													"            λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i)))))), " +
													"    p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0))) ∈ " +
													"window_field(S, z).carrier",
											},
											Derive(func(a *Argument) {
												a.Fix()
												a.Assume()
												scaled := a.Have(
													"Scale the coefficient by the output multiplier",
													"window_field(S, z).mul(W(j, z), "+
														"    module_sum(window_field(S, z).add, "+
														"        window_field(S, z).zero, "+
														"        conv_diag(k, a), "+
														"        λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i)))))) ∈ "+
														"window_field(S, z).carrier",
													By(
														multiplier,
														At(diagonals, a.Term("a")),
														At(
															Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
															a.Term("W(j, z)"),
															a.Term(
																"module_sum(window_field(S, z).add, "+
																	"    window_field(S, z).zero, "+
																	"    conv_diag(k, a), "+
																	"    λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i)))))"))))
												a.Show(
													"Raise the scaled coefficient to its power",
													By(
														scaled,
														At(
															Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, scalarField))),
															a.Term(
																"window_field(S, z).mul(W(j, z), "+
																	"    module_sum(window_field(S, z).add, "+
																	"        window_field(S, z).zero, "+
																	"        conv_diag(k, a), "+
																	"        λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i))))))"),
															a.Term("p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0))"))))
											}))
										outputProduct := a.Have(
											"Multiply over the output coefficients",
											"module_sum(window_field(S, z).mul, "+
												"    window_field(S, z).one, "+
												"    {a:num | a < 2 * k - 1}, "+
												"    λa:num. "+
												"        monoid_pow(window_field(S, z).mul, "+
												"            window_field(S, z).one, "+
												"            window_field(S, z).mul(W(j, z), "+
												"                module_sum(window_field(S, z).add, "+
												"                    window_field(S, z).zero, "+
												"                    conv_diag(k, a), "+
												"                    λi:num. "+
												"                        window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i)))))), "+
												"            p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0)))) ∈ "+
												"window_field(S, z).carrier",
											BySets(
												convolution,
												At(
													Read(finite_sum.ModuleSumIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, scalarField))),
													a.Term("{a:num | a < 2 * k - 1}"),
													a.Term(
														"λa:num. "+
															"    monoid_pow(window_field(S, z).mul, "+
															"        window_field(S, z).one, "+
															"        window_field(S, z).mul(W(j, z), "+
															"            module_sum(window_field(S, z).add, "+
															"                window_field(S, z).zero, "+
															"                conv_diag(k, a), "+
															"                λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i)))))), "+
															"        p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0)))")),
												At(num_segment.FiniteBelowStrict, a.Term("2 * k - 1"))))
										monomials := a.Have(
											"Each scaled input letter raised to its power lies in the field",
											Statement{
												Binders:    "∀i:num.",
												Hypotheses: []string{"i < 2 * k"},
												Conclusion: "monoid_pow(window_field(S, z).mul, " +
													"    window_field(S, z).one, " +
													"    window_field(S, z).mul(U(j, z), S.lift(z, e(i))), " +
													"    p(num_pair(conv_leg(k, s, i, j) + 1, 0))) ∈ " +
													"window_field(S, z).carrier",
											},
											Derive(func(a *Argument) {
												a.Fix()
												original := a.Assume()
												base := a.Have(
													"Scale the lifted input letter",
													"window_field(S, z).mul(U(j, z), S.lift(z, e(i))) ∈ window_field(S, z).carrier",
													By(
														input,
														lifts,
														original,
														At(
															Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
															a.Term("U(j, z)"),
															a.Term("S.lift(z, e(i))"))))
												a.Show(
													"Raise the scaled letter to its power",
													By(
														base,
														At(
															Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, scalarField))),
															a.Term("window_field(S, z).mul(U(j, z), S.lift(z, e(i)))"),
															a.Term("p(num_pair(conv_leg(k, s, i, j) + 1, 0))"))))
											}))
										inputProduct := a.Have(
											"Multiply over the input powers",
											"module_sum(window_field(S, z).mul, "+
												"    window_field(S, z).one, "+
												"    {i:num | i < 2 * k}, "+
												"    λi:num. "+
												"        monoid_pow(window_field(S, z).mul, "+
												"            window_field(S, z).one, "+
												"            window_field(S, z).mul(U(j, z), S.lift(z, e(i))), "+
												"            p(num_pair(conv_leg(k, s, i, j) + 1, 0)))) ∈ "+
												"window_field(S, z).carrier",
											BySets(
												monomials,
												At(
													Read(finite_sum.ModuleSumIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, scalarField))),
													a.Term("{i:num | i < 2 * k}"),
													a.Term(
														"λi:num. "+
															"    monoid_pow(window_field(S, z).mul, "+
															"        window_field(S, z).one, "+
															"        window_field(S, z).mul(U(j, z), S.lift(z, e(i))), "+
															"        p(num_pair(conv_leg(k, s, i, j) + 1, 0)))")),
												At(num_segment.FiniteBelowStrict, a.Term("2 * k"))))
										seedEntries := a.Have(
											"Each auxiliary power entry belongs to the field",
											Statement{
												Binders:    "∀i:num.",
												Hypotheses: []string{"i < 2 * k"},
												Conclusion: "power_query_entry(window_field(S, z), " +
													"    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), " +
													"    S.modulus(z), " +
													"    window_field(S, z).zero, " +
													"    p(num_pair(conv_leg_count(k, s) + 3 * conv_output_count(k, s) + 3 * (i * s + j) + 1, 0)), " +
													"    q(num_pair(conv_leg(k, s, i, j) + 2, 0))) ∈ " +
													"window_field(S, z).carrier",
											},
											Derive(func(a *Argument) {
												a.Fix()
												a.Assume()
												zero := a.Have(
													"The zero seed belongs to the field",
													"window_field(S, z).zero ∈ window_field(S, z).carrier",
													By(Read(comm_ring.ZeroIn, Read(field.RingOn, scalarField))))
												seedEntry := a.Simplified(GroupPremises(
													scalarField,
													zero,
													quotient,
													lifts,
													At(
														EntryField,
														F,
														a.Term("window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z)))"),
														a.Term("S.modulus(z)"),
														a.Term("window_field(S, z).zero"),
														a.Term(
															"p(num_pair(conv_leg_count(k, s) + 3 * conv_output_count(k, s) + 3 * (i * s + j) + 1, 0))"),
														a.Term("q(num_pair(conv_leg(k, s, i, j) + 2, 0))"))))
												a.Do(By(seedEntry))
											}))
										seedProduct := a.Have(
											"Multiply the auxiliary entries",
											"module_sum(window_field(S, z).mul, "+
												"    window_field(S, z).one, "+
												"    {i:num | i < 2 * k}, "+
												"    λi:num. "+
												"        power_query_entry(window_field(S, z), "+
												"            window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), "+
												"            S.modulus(z), "+
												"            window_field(S, z).zero, "+
												"            p(num_pair( "+
												"                    conv_leg_count(k, s) + 3 * conv_output_count(k, s) + 3 * (i * s + j) + 1, "+
												"                    0)), "+
												"            q(num_pair(conv_leg(k, s, i, j) + 2, 0)))) ∈ "+
												"window_field(S, z).carrier",
											BySets(
												seedEntries,
												At(
													Read(finite_sum.ModuleSumIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, scalarField))),
													a.Term("{i:num | i < 2 * k}"),
													a.Term(
														"λi:num. "+
															"    power_query_entry(window_field(S, z), "+
															"        window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), "+
															"        S.modulus(z), "+
															"        window_field(S, z).zero, "+
															"        p(num_pair(conv_leg_count(k, s) + 3 * conv_output_count(k, s) + 3 * (i * s + j) + 1, "+
															"                0)), "+
															"        q(num_pair(conv_leg(k, s, i, j) + 2, 0)))")),
												At(num_segment.FiniteBelowStrict, a.Term("2 * k"))))
										mixed := a.Have(
											"Combine the output and the input products",
											"window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
												"        window_field(S, z).one, "+
												"        {a:num | a < 2 * k - 1}, "+
												"        λa:num. "+
												"            monoid_pow(window_field(S, z).mul, "+
												"                window_field(S, z).one, "+
												"                window_field(S, z).mul(W(j, z), "+
												"                    module_sum(window_field(S, z).add, "+
												"                        window_field(S, z).zero, "+
												"                        conv_diag(k, a), "+
												"                        λi:num. "+
												"                            window_field(S, z).mul(S.lift(z, e(i)), "+
												"                                S.lift(z, e(k + (a - i)))))), "+
												"                p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0)))), "+
												"    module_sum(window_field(S, z).mul, "+
												"        window_field(S, z).one, "+
												"        {i:num | i < 2 * k}, "+
												"        λi:num. "+
												"            monoid_pow(window_field(S, z).mul, "+
												"                window_field(S, z).one, "+
												"                window_field(S, z).mul(U(j, z), S.lift(z, e(i))), "+
												"                p(num_pair(conv_leg(k, s, i, j) + 1, 0))))) ∈ "+
												"window_field(S, z).carrier",
											By(
												inputProduct,
												outputProduct,
												At(
													Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
													a.Term(
														"module_sum(window_field(S, z).mul, "+
															"    window_field(S, z).one, "+
															"    {a:num | a < 2 * k - 1}, "+
															"    λa:num. "+
															"        monoid_pow(window_field(S, z).mul, "+
															"            window_field(S, z).one, "+
															"            window_field(S, z).mul(W(j, z), "+
															"                module_sum(window_field(S, z).add, "+
															"                    window_field(S, z).zero, "+
															"                    conv_diag(k, a), "+
															"                    λi:num. "+
															"                        window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i)))))), "+
															"            p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0))))"),
													a.Term(
														"module_sum(window_field(S, z).mul, "+
															"    window_field(S, z).one, "+
															"    {i:num | i < 2 * k}, "+
															"    λi:num. "+
															"        monoid_pow(window_field(S, z).mul, "+
															"            window_field(S, z).one, "+
															"            window_field(S, z).mul(U(j, z), S.lift(z, e(i))), "+
															"            p(num_pair(conv_leg(k, s, i, j) + 1, 0))))"))))
										a.Do(outputDef.Rw())
										a.Show(
											"Multiply by the product of the auxiliary entries",
											By(
												mixed,
												seedProduct,
												At(
													Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
													a.Term(
														"window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
															"        window_field(S, z).one, "+
															"        {a:num | a < 2 * k - 1}, "+
															"        λa:num. "+
															"            monoid_pow(window_field(S, z).mul, "+
															"                window_field(S, z).one, "+
															"                window_field(S, z).mul(W(j, z), "+
															"                    module_sum(window_field(S, z).add, "+
															"                        window_field(S, z).zero, "+
															"                        conv_diag(k, a), "+
															"                        λi:num. "+
															"                            window_field(S, z).mul(S.lift(z, e(i)), "+
															"                                S.lift(z, e(k + (a - i)))))), "+
															"                p(num_pair(conv_leg_count(k, s) + 3 * (a * s + j) + 1, 0)))), "+
															"    module_sum(window_field(S, z).mul, "+
															"        window_field(S, z).one, "+
															"        {i:num | i < 2 * k}, "+
															"        λi:num. "+
															"            monoid_pow(window_field(S, z).mul, "+
															"                window_field(S, z).one, "+
															"                window_field(S, z).mul(U(j, z), S.lift(z, e(i))), "+
															"                p(num_pair(conv_leg(k, s, i, j) + 1, 0)))))"),
													a.Term(
														"module_sum(window_field(S, z).mul, "+
															"    window_field(S, z).one, "+
															"    {i:num | i < 2 * k}, "+
															"    λi:num. "+
															"        power_query_entry(window_field(S, z), "+
															"            window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), "+
															"            S.modulus(z), "+
															"            window_field(S, z).zero, "+
															"            p(num_pair( "+
															"                    conv_leg_count(k, s) + 3 * conv_output_count(k, s) + 3 * (i * s + j) + 1, "+
															"                    0)), "+
															"            q(num_pair(conv_leg(k, s, i, j) + 2, 0))))"))))
									}))))
							}))
						a.Cases(a.Term("j < s"))
						a.When(
							"On an active line the stage selects a corrected or an output factor",
							func(a *Argument, onLine Fact) {
								a.Do(By(onLine, selection, activeFactors))
							})
						a.Otherwise(
							"On the guard line the stage keeps the retained input product",
							func(a *Argument, onGuard Fact) {
								a.Do(ByArith(onGuard, within, selection, retained))
							})
					}))))
			}))
		sameVariables := a.Simplified(At(
			QueryVariables,
			S,
			z,
			U,
			W,
			I1,
			I2,
			k,
			s,
			g,
			a.Term("0"),
			l,
			a.Term("λa:num. λb:num. 0")))
		variables := a.Have(
			"The input and the attached list have the same variables",
			"cone_same_variables(V, H)",
			By(Normalized, inputsDef, attachedDef, sameVariables))
		both := a.Have(
			"The assignment is therefore one of the attached list",
			"e ∈ cone_assignments(H)",
			By(
				assigned,
				variables,
				At(cone_context.ConeSameVariablesDef, V, H),
				At(cone_context.ConeAssignmentsSameVariables, V, H)))
		truncated := a.Have(
			"The truncated input and attached terms at e are tensors on the sites of the block",
			"site_tensor_on(field_ring(window_field(S, z)), "+
				"    A, "+
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), e)) ∧ "+
				"site_tensor_on(field_ring(window_field(S, z)), "+
				"    A, "+
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), e))",
			By(both, assigned, outputFormat, inputFormat))
		unchanged := a.Have(
			"The corrected and the attached tensors carry the labels of the truncated terms",
			"Xz(e).labels = "+
				"cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), e).labels ∧ "+
				"Yz(e).labels = cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), e).labels",
			Derive(func(a *Argument) {
				a.Do(correctedDef.Rw())
				a.Do(augmentedDef.Rw())
				a.Do(Simp(Fwd(site_tensor.SiteLabelsDef)))
				a.Do(Basic())
			}))
		formats := a.Have(
			"The corrected and the attached labels are finite and trivial off the sites",
			"(∀v:(num → real). finite(Xz(e).labels(v))) ∧ "+
				"(∀v:(num → real). v ∉ A ⇒ Xz(e).labels(v) = {λk:num. 0}) ∧ "+
				"(∀v:(num → real). finite(Yz(e).labels(v))) ∧ "+
				"(∀v:(num → real). v ∉ A ⇒ Yz(e).labels(v) = {λk:num. 0})",
			Derive(func(a *Argument) {
				labelsAt := a.Conjuncts(
					unchanged,
					"The corrected labels are those of the truncated input term",
					"The attached labels are those of the truncated attached term")
				a.Do(labelsAt[0].Rw())
				a.Do(labelsAt[1].Rw())
				a.Do(By(
					truncated,
					At(
						site_tensor.SiteTensorOnDef,
						a.Term("field_ring(window_field(S, z))"),
						A,
						a.Term("cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), e)")),
					At(
						site_tensor.SiteTensorOnDef,
						a.Term("field_ring(window_field(S, z))"),
						A,
						a.Term("cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), e)"))))
			}))
		mask := a.Have(
			"The stage labels are finite and trivial off the sites",
			"(∀v:(num → real). finite(«stageLabels»(t, e, v))) ∧ "+
				"(∀v:(num → real). v ∉ A ⇒ «stageLabels»(t, e, v) = {λk:num. 0})",
			Derive(func(a *Argument) {
				a.Do(SplitConj(Case(
					"At every site the stage reads one of two finite label sets",
					Derive(func(a *Argument) {
						a.Fix()
						a.Cases(a.Term("v = depth_site(&0) ∨ v ∈ conv_active(t, g)"))
						a.When(
							"At the origin or an active depth the corrected labels are read",
							func(a *Argument, inMask Fact) {
								a.Do(By(inMask, formats))
							})
						a.Otherwise(
							"Elsewhere the attached labels are read",
							func(a *Argument, offMask Fact) {
								a.Do(By(offMask, formats))
							})
					})), Case(
					"Off the sites of the block both label sets are trivial",
					Derive(func(a *Argument) {
						a.Fix()
						offSites := a.Assume()
						a.Cases(a.Term("v = depth_site(&0) ∨ v ∈ conv_active(t, g)"))
						a.When(
							"At the origin or an active depth the corrected labels are trivial there",
							func(a *Argument, inMask Fact) {
								a.Do(By(inMask, offSites, formats))
							})
						a.Otherwise(
							"Elsewhere the attached labels are trivial there",
							func(a *Argument, offMask Fact) {
								a.Do(By(offMask, offSites, formats))
							})
					}))))
			}))
		values := a.Have(
			"The stage coefficient of a word of the stage labels is a field element",
			Statement{
				Binders:    "∀y:((num → real) → num → num).",
				Hypotheses: []string{"y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «stageLabels»(t, e))"},
				Conclusion: "«stageCoeff»(t, e, y) ∈ window_field(S, z).carrier",
			},
			Derive(func(a *Argument) {
				a.Fix()
				a.Assume()
				product := a.Have(
					"The product of the line factors is a field element",
					"module_sum(window_field(S, z).mul, "+
						"    window_field(S, z).one, "+
						"    {j:num | j < s + 1}, "+
						"    λj:num. Fc(t, e, y, j)) ∈ "+
						"window_field(S, z).carrier",
					BySets(
						At(factors, a.Term("y")),
						At(
							Read(finite_sum.ModuleSumIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, scalarField))),
							a.Term("{j:num | j < s + 1}"),
							a.Term("λj:num. Fc(t, e, y, j)")),
						At(num_segment.FiniteBelowStrict, a.Term("s + 1"))))
				a.Show(
					"Multiply the origin part by the product",
					By(
						At(factors, a.Term("y")),
						product,
						At(
							Read(comm_ring.MulIn, Read(field.RingOn, scalarField)),
							a.Term("originPart(e, y(depth_site(&0)))"),
							a.Term(
								"module_sum(window_field(S, z).mul, "+
									"    window_field(S, z).one, "+
									"    {j:num | j < s + 1}, "+
									"    λj:num. Fc(t, e, y, j))"))))
			}))
		formula := a.Have(
			"The stage tensor is the tensor of the stage labels and the stage coefficient",
			"Dg(t, e) = "+
				"site_tensor_of(«stageLabels»(t, e), "+
				"    λy:((num → real) → num → num). "+
				"        COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «stageLabels»(t, e)), "+
				"            «stageCoeff»(t, e, y), "+
				"            window_field(S, z).zero))",
			By(stageDef))
		maskedTensor := a.Simplified(GroupPremises(
			scalarField,
			finiteSites,
			values,
			formula,
			mask,
			At(
				MaskedTensor,
				F,
				A,
				a.Term("«stageLabels»(t, e)"),
				a.Term("λy:((num → real) → num → num). «stageCoeff»(t, e, y)"),
				a.Term("Dg(t, e)"))))
		a.Show(
			"Read the format, the labels and the coefficient off the masked tensor",
			By(maskedTensor, factors))
	}),
})}
