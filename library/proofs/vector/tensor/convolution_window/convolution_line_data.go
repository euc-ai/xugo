package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// LineData — the data the power restriction at an active line
// of a block reads: the correction ratio at the depth of the line is an
// integral valued scalar of the window field, the input multiplier of the
// line and the modulus of the block are scalars of the field, the depth is
// a site of the block, the label table of the line and the table of
// residual exponents are finite, and the powers read on the line and the
// residual exponents are supported on the 2k inputs. The ratio is the
// multiplier ratio of the line, the label table is a label set of the
// truncated input term, and the residual table is a finite product of
// segments.
var LineData = lineDataThm{family.Add(registry.ProofEntry{
	Name: "LineData",
	Key:  "prop_5df3bf365414a893",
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
			"∀V:cone_context(rational_function(complex)). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀Xz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀t:num. " +
			"∀HP LP:set(num → num). " +
			"∀PP:((num → num) → num → num).",
		Hypotheses: []string{
			"0 < k",
			"0 < b",
			"0 < m",
			"&0 < h",
			"&0 < ρ",
			"window_block_on(S, z)",
			"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
			"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			"V = conv_inputs(S, z, U, I₁, I₂, k, s, g)",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"γ = conv_ratio(S, z, U, W, ι)",
			"finite(A)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), V)",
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
			"t < s",
			"HP = {q:num → num | fun_support(0, q) ⊆ {a:num | a < 2 * k} ∧ (∀a:num. a < 2 * k ⇒ q(a) < l)}",
			"PP = λp:(num → num). λi:num. COND(i < 2 * k, p(num_pair(conv_leg(k, s, i, t) + 1, 0)), 0)",
			"LP = Xz(εe:(num → num). e ∈ cone_assignments(V)).labels(conv_depth(g, t))",
		},
		Conclusion: "integral_valued(window_field(S, z), window_valuation(S, z), γ(conv_depth(g, t))) ∧ " +
			"U(t, z) ∈ window_field(S, z).carrier ∧ " +
			"S.modulus(z) ∈ window_field(S, z).carrier ∧ " +
			"conv_depth(g, t) ∈ A ∧ " +
			"finite(LP) ∧ " +
			"finite(HP) ∧ " +
			"(∀v:(num → num). v ∈ LP ⇒ fun_support(0, PP(v)) ⊆ {i:num | i < 2 * k}) ∧ " +
			"(∀q:(num → num). q ∈ HP ⇒ fun_support(0, q) ⊆ {i:num | i < 2 * k})",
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
		V *Expr[ConeContext[blockScalar]],
		γ *Arrow[Fun[Nat, Real], blockScalar],
		Xz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
		t *Expr[Nat],
		HP, LP *Expr[Set[Fun[Nat, Nat]]],
		PP *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
		positive, scale, first, height, step, block, levels, index Fact,
		inputsDef, sitesDef, ratioDef, finiteSites, inputsOn, correctedDef Fact,
		line, residualDef, powersDef, tableDef Fact,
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
		lineIndex := a.Have(
			"The depth of the line is indexed below the active lines",
			"ι(conv_depth(g, t)) < s",
			ByArith(At(index, t), line))
		valuation := a.Have(
			"The functional supplies an ultrametric log-absolute value",
			"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
			By(Read(tensor_functional.TensorFunctionalValuation, blockData[0])))
		scalarField := a.Have(
			"Work over the local field",
			"field_on(window_field(S, z))",
			By(Read(ultrametric_log_abs.LogAbsField, valuation)))
		correction := a.Simplified(GroupPremises(
			blockData[0],
			levels,
			positive,
			scale,
			first,
			height,
			step,
			lineIndex,
			At(MultiplierRatio, S, z, U, W, k, s, m, b, h, g, ρ, ι, a.Term("conv_depth(g, t)"))))
		ratio := a.Have(
			"The correction ratio at the depth of the line is integral valued",
			"integral_valued(window_field(S, z), window_valuation(S, z), γ(conv_depth(g, t)))",
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(IntegralValuedDef)))
				a.Do(By(valuation, ratioDef, correction))
			}))
		input := a.Have(
			"The input multiplier of the line lies in the field",
			"U(t, z) ∈ window_field(S, z).carrier",
			ByArith(positive, line, At(levelData[0], a.Term("0"), t)))
		modulus := a.Have(
			"The modulus lies in the field",
			"S.modulus(z) ∈ window_field(S, z).carrier",
			By(
				blockData[4],
				At(
					power_query.PowerLiftOnDef,
					F,
					ν,
					a.Term("window_group(S, z)"),
					a.Term("S.modulus(z)"),
					a.Term("S.lift(z)"))))
		inputSites := a.Simplified(GroupPremises(positive, At(SitesBase, S, z, U, I1, I2, k, s, g, r)))
		included := a.Have(
			"The input context uses only the sites of the block",
			"cone_sites(V, r) ⊆ A",
			Derive(func(a *Argument) {
				a.Do(inputsDef.Rw())
				a.Do(BySets(inputSites, sitesDef))
			}))
		inputFormat := a.Simplified(GroupPremises(
			scalarField, finiteSites, included, inputsOn, At(QueryTensor, F, ν, V, A, r, l)))
		representative := a.Have(
			"The truncated term at the chosen assignment is a tensor on the sites of the block",
			"site_tensor_on(field_ring(window_field(S, z)), "+
				"    A, "+
				"    cone_term(window_field(S, z), "+
				"        cone_truncate(window_field(S, z), l, V), "+
				"        εe:(num → num). e ∈ cone_assignments(V)))",
			By(inputFormat))
		labels := a.Have(
			"The label table of the line is a label set of that term",
			"LP = "+
				"cone_term(window_field(S, z), "+
				"    cone_truncate(window_field(S, z), l, V), "+
				"    εe:(num → num). e ∈ cone_assignments(V)).labels(conv_depth(g, t))",
			Derive(func(a *Argument) {
				a.Do(tableDef.Rw())
				a.Do(correctedDef.Rw())
				a.Do(Simp(Fwd(site_tensor.SiteLabelsDef)))
				a.Do(Basic())
			}))
		finite := a.Have(
			"The label table is finite",
			"finite(LP)",
			Derive(func(a *Argument) {
				a.Do(labels.Rw())
				a.Do(By(
					representative,
					At(
						site_tensor.SiteTensorOnDef,
						a.Term("field_ring(window_field(S, z))"),
						A,
						a.Term(
							"cone_term(window_field(S, z), "+
								"    cone_truncate(window_field(S, z), l, V), "+
								"    εe:(num → num). e ∈ cone_assignments(V))"))))
			}))
		below := a.Have(
			"The line is below the guard",
			"t < s + 1",
			ByArith(line))
		site := a.Have(
			"The depth of the line is a site of the block",
			"conv_depth(g, t) ∈ A",
			Derive(func(a *Argument) {
				witness := a.Have(
					"The line itself indexes this depth",
					"∃j:num. j < s + 1 ∧ conv_depth(g, t) = conv_depth(g, j)",
					BySets(below))
				a.Do(sitesDef.Rw())
				a.Do(Simp(Fwd(ConvSitesDef)))
				a.Do(BySets(witness))
			}))
		bounded := a.Have(
			"The residual exponents are supported on the inputs",
			"∀q:(num → num). q ∈ HP ⇒ fun_support(0, q) ⊆ {i:num | i < 2 * k}",
			BySets(residualDef))
		supported := a.Have(
			"Reading the powers of the line keeps the support on the inputs",
			"∀v:(num → num). v ∈ LP ⇒ fun_support(0, PP(v)) ⊆ {i:num | i < 2 * k}",
			Derive(func(a *Argument) {
				a.Fix()
				a.Assume()
				a.Do(powersDef.Rw())
				a.Do(Simp(Fwd(functions.FunSupportDef)))
				a.Do(BySets())
			}))
		table := a.Have(
			"The residual exponents form a finite dependent product of segments",
			"HP = indexed_functions({i:num | i < 2 * k}, λi:num. 0, λi:num. {j:num | j < l})",
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(indexed_functions.IndexedFunctionsDef)))
				a.Do(BySets(a.Unfolded(residualDef, functions.FunSupportDef)))
			}))
		finiteTable := a.Have(
			"The table of residual exponents is finite",
			"finite(HP)",
			By(
				table,
				At(
					indexed_functions.IndexedFunctionsFinite,
					a.Term("{i:num | i < 2 * k}"),
					a.Term("λi:num. 0"),
					a.Term("λi:num. {j:num | j < l}")),
				num_segment.FiniteBelowStrict))
		a.Show(
			"Collect the data of the line",
			By(ratio, input, modulus, site, finite, finiteTable, supported, bounded))
	}),
})}
