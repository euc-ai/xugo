package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerFormat — two consecutive stage tensors of a block are
// tensors on its sites and differ in their labels at one site only: at the
// depth of the line the later stage switches on, the later tensor carries
// the label table of that line, and everywhere else it carries the labels
// of the earlier tensor. The label table is the corrected input label set
// at that depth, which every assignment shares.
var PowerFormat = powerFormatThm{family.Add(registry.ProofEntry{
	Name: "PowerFormat",
	Key:  "prop_17da04d04c47d170",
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
			"∀LP:set(num → num). " +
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
			"LP = Xz(εe:(num → num). e ∈ cone_assignments(V)).labels(conv_depth(g, t))",
			"e ∈ cone_assignments(V)",
		},
		Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Dg(suc(t), e)) ∧ " +
			"site_tensor_on(field_ring(window_field(S, z)), A, Dg(t, e)) ∧ " +
			"(∀τ:(num → real). Dg(suc(t), e).labels(τ) = COND(τ = conv_depth(g, t), LP, Dg(t, e).labels(τ)))",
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
		LP *Expr[Set[Fun[Nat, Nat]]],
		e *Arrow[Nat, Nat],
		positive, active, block, levels, index Fact,
		inputsDef, attachedDef, sitesDef, ratioDef Fact,
		finiteSites, inputsOn, attachedOn Fact,
		augmentedDef, correctedDef, originDef, retainedDef, outputDef, scaledDef, factorDef, stageDef Fact,
		tableDef, assigned Fact,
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
		intermediate := a.Have(
			"Every stage tensor has the stage format",
			Statement{
				Binders:    "∀u:num. ∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(V)"},
				Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Dg(u, x)) ∧ " +
					"Dg(u, x).labels = «stageLabels»(u, x) ∧ " +
					"(∀y:((num → real) → num → num). " +
					"    y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(u, x).labels) ⇒ " +
					"    Dg(u, x).coeff(y) = «stageCoeff»(u, x, y)) ∧ " +
					"(∀y:((num → real) → num → num). " +
					"    originPart(x, y(depth_site(&0))) ∈ window_field(S, z).carrier ∧ " +
					"    (∀j:num. j < s + 1 ⇒ Fc(u, x, y, j) ∈ window_field(S, z).carrier))",
			},
			Derive(func(a *Argument) {
				stage := a.FixAs[Nat]("u")
				word := a.FixAs[Fun[Nat, Nat]]("x")
				onInput := a.Assume()
				format := a.Simplified(GroupPremises(
					positive,
					active,
					block,
					levels,
					index,
					inputsDef,
					attachedDef,
					sitesDef,
					ratioDef,
					finiteSites,
					inputsOn,
					attachedOn,
					augmentedDef,
					correctedDef,
					originDef,
					retainedDef,
					outputDef,
					scaledDef,
					factorDef,
					stageDef,
					onInput,
					At(
						StageFormat,
						S,
						z,
						U,
						W,
						I1,
						I2,
						k,
						s,
						m,
						b,
						h,
						g,
						ρ,
						r,
						B,
						l,
						ι,
						A,
						V,
						H,
						γ,
						L,
						Yz,
						Xz,
						originPart,
						Fa,
						Fz,
						Fx,
						Fc,
						Dg,
						stage,
						word)))
				a.Do(By(format))
			}))
		valuation := a.Have(
			"The functional supplies an ultrametric log-absolute value",
			"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
			By(Read(tensor_functional.TensorFunctionalValuation, blockData[0])))
		scalarField := a.Have(
			"Work over the local field",
			"field_on(window_field(S, z))",
			By(Read(ultrametric_log_abs.LogAbsField, valuation)))
		baseSites := a.Simplified(GroupPremises(positive, At(SitesBase, S, z, U, I1, I2, k, s, g, r)))
		included := a.Have(
			"The input context uses only the sites of the block",
			"cone_sites(V, r) ⊆ A",
			Derive(func(a *Argument) {
				a.Do(inputsDef.Rw())
				a.Do(BySets(baseSites, sitesDef))
			}))
		terms := a.Conjuncts(
			a.Simplified(GroupPremises(
				scalarField, finiteSites, included, inputsOn, At(QueryTensor, F, ν, V, A, r, l))),
			"The truncated term at the chosen assignment is a tensor on the sites",
			"Every assignment's truncated term is a tensor on the sites with the same labels")
		unchanged := a.Have(
			"The corrected tensor carries the labels of the truncated input term",
			"∀x:(num → num). "+
				"    Xz(x).labels = "+
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), x).labels",
			Derive(func(a *Argument) {
				a.Fix()
				a.Do(correctedDef.Rw())
				a.Do(Simp(Fwd(site_tensor.SiteLabelsDef)))
				a.Do(Basic())
			}))
		activeLabels := a.Have(
			"At the depth of the line the corrected labels are the label table",
			"Xz(e).labels(conv_depth(g, t)) = LP",
			By(
				tableDef,
				assigned,
				At(unchanged, e),
				At(unchanged, a.Term("εe:(num → num). e ∈ cone_assignments(V)")),
				At(terms[1], e)))
		pair := a.Have(
			"Both consecutive stage tensors are tensors on the sites with the stage labels",
			"site_tensor_on(field_ring(window_field(S, z)), A, Dg(suc(t), e)) ∧ "+
				"site_tensor_on(field_ring(window_field(S, z)), A, Dg(t, e)) ∧ "+
				"Dg(suc(t), e).labels = «stageLabels»(suc(t), e) ∧ "+
				"Dg(t, e).labels = «stageLabels»(t, e)",
			By(assigned, At(intermediate, a.Term("suc(t)"), e), At(intermediate, t, e)))
		a.Do(SplitConjAll(Case(
			"The later stage tensor is a tensor on the sites",
			By(pair)), Case(
			"The earlier stage tensor is a tensor on the sites",
			By(pair)), Case(
			"Only the depth of the line switched on changes its labels",
			Derive(func(a *Argument) {
				τ := a.FixAs[Fun[Nat, Real]]("τ")
				next := a.Have(
					"A successor adds exactly its last index",
					"∀j:num. j < suc(t) ⇔ j = t ∨ j < t",
					ByArith())
				activeStep := a.Have(
					"The active sites after the line are those before it and the depth of the line",
					"∀v:(num → real). v ∈ conv_active(suc(t), g) ⇔ v = conv_depth(g, t) ∨ v ∈ conv_active(t, g)",
					Derive(func(a *Argument) {
						a.Fix()
						a.Do(Simp(Fwd(ConvActiveDef)))
						a.Do(BySets(next))
					}))
				consecutive := a.Conjuncts(
					pair,
					"The later tensor is a tensor on the sites",
					"The earlier tensor is a tensor on the sites",
					"The later labels are the stage labels after the line",
					"The earlier labels are the stage labels before the line")
				a.Do(consecutive[2].Rw())
				a.Do(consecutive[3].Rw())
				a.Do(At(activeStep, τ).Rw())
				a.Cases(a.Term("τ = conv_depth(g, t)"))
				a.When(
					"At the depth of the line the later labels are the label table",
					func(a *Argument, atDepth Fact) {
						a.Do(By(Normalized, activeLabels, atDepth))
					})
				a.Otherwise(
					"Elsewhere the two stages read the same labels",
					func(a *Argument, offDepth Fact) {
						a.Do(By(Normalized, offDepth, activeLabels))
					})
			}))))
	}),
})}
