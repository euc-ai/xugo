// convolution_origin_tensor.go — the tensor of a block after the change of
// basis at the origin: a masked array over prescribed labels is a tensor on
// its sites, and the transformed tensor of a block, whose origin labels are
// the origin basis and whose coefficients are the integral row sums of the
// attached term, is a tensor on the sites of the block.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// MaskedTensor — an array over finitely many sites, read on the
// words of prescribed finite label sets and extended by zero off them, is a
// tensor on those sites with those labels, and reads the array on the words.
var MaskedTensor = maskedTensorThm{family.Add(registry.ProofEntry{
	Name: "MaskedTensor",
	Key:  "prop_40411dcad84479bb",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀A:set(num → real). " +
			"∀Q:((num → real) → set(num → num)). " +
			"∀f:(((num → real) → num → num) → rational_function(complex)). " +
			"∀T:site_tensor(rational_function(complex), num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"finite(A)",
			"(∀v:(num → real). finite(Q(v))) ∧ (∀v:(num → real). v ∉ A ⇒ Q(v) = {λk:num. 0})",
			"∀y:((num → real) → num → num). " +
				"    y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Q) ⇒ f(y) ∈ K.carrier",
			"T = " +
				"site_tensor_of(Q, " +
				"    λy:((num → real) → num → num). " +
				"        COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Q), f(y), K.zero))",
		},
		Conclusion: "site_tensor_on(field_ring(K), A, T) ∧ " +
			"T.labels = Q ∧ " +
			"(∀y:((num → real) → num → num). " +
			"    y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Q) ⇒ T.coeff(y) = f(y))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[blockScalar]],
		A *Expr[Set[Fun[Nat, Real]]],
		Q *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
		f *Arrow[Fun2[Fun[Nat, Real], Nat, Nat], blockScalar],
		T *Expr[SiteTensor[blockScalar, Fun[Nat, Real]]],
		fieldOn, finiteSites, labels, entries, masked Fact,
	) {
		read := a.Have(
			"The labels of the masked tensor are the prescribed ones and its coefficients the masked array",
			"T.labels = Q ∧ "+
				"T.coeff = "+
				"λy:((num → real) → num → num). "+
				"    COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Q), f(y), K.zero)",
			By(
				Normalized,
				masked,
				At(
					site_tensor.SiteLabelsDef,
					Q,
					a.Term(
						"λy:((num → real) → num → num). "+
							"    COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Q), f(y), K.zero)")),
				At(
					site_tensor.SiteCoeffDef,
					Q,
					a.Term(
						"λy:((num → real) → num → num). "+
							"    COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Q), f(y), K.zero)"))))
		a.Show(
			"Finite labels, the default off the sites and scalar entries on the words make a tensor",
			By(
				fieldOn,
				finiteSites,
				entries,
				labels,
				read,
				At(site_tensor.SiteTensorOnDef, a.Term("field_ring(K)"), A, T)))
	}),
})}

// OriginTensor — the transformed tensor of a block at an
// assignment is a tensor on the sites of the block, as is the truncated
// attached term, and its labels are the origin basis at the origin and
// those of the attached term elsewhere: its coefficient at a word is the
// weighted sum over the row of the word's origin label of the coefficients
// of the attached term at the columns of the row, each a scalar.
var OriginTensor = originTensorThm{family.Add(registry.ProofEntry{
	Name: "OriginTensor",
	Key:  "prop_a20e0801f6994510",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s:num. " +
			"∀g r:real. " +
			"∀l L:num. " +
			"∀A:set(num → real). " +
			"∀Lz:set(num → num). " +
			"∀Δ:((num → num) → num → rational_function(complex)). " +
			"∀Rz:((num → num) → set(num → num)). " +
			"∀Φ:((num → num) → (num → num) → num → num). " +
			"∀wz:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Yz Zz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀e:(num → num).",
		Hypotheses: []string{
			"window_block_on(S, z)",
			"0 < k",
			"0 < s",
			"&0 < g",
			"k * l < L",
			"A = conv_sites(k, s, g, r, I₁, I₂)",
			"finite(A)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «attached»)",
			"Lz = " +
				"cone_term(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «inputs»), " +
				"    εx:(num → num). x ∈ cone_assignments(«inputs»)).labels(depth_site(&0))",
			"finite(Lz)",
			"∀u:(num → num). ∀j:num. " +
				"    u ∈ Lz ∧ j < conv_output_count(k, s) ⇒ " +
				"    Δ(u, j) ∈ window_field(S, z).carrier ∧ " +
				"    (Δ(u, j) = window_field(S, z).zero ∨ window_valuation(S, z)(Δ(u, j)) ≤ &0)",
			"Rz = " +
				"λu:(num → num). " +
				"    indexed_functions({j:num | j < conv_output_count(k, s)}, λj:num. 0, λj:num. {i:num | i < L})",
			"Φ = «column»",
			"wz = " +
				"λu d:(num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {j:num | j < conv_output_count(k, s)}, " +
				"        λj:num. monoid_pow(window_field(S, z).mul, window_field(S, z).one, Δ(u, j), d(j)))",
			"Yz = " +
				"λx:(num → num). " +
				"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), x)",
			"Zz = " +
				"λe:(num → num). " +
				"    site_tensor_of(«originLabels»(e), " +
				"        λy:((num → real) → num → num). " +
				"            COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e)), " +
				"                «transformed»(e, y), " +
				"                window_field(S, z).zero))",
			"e ∈ cone_assignments(«inputs»)",
		},
		Conclusion: "site_tensor_on(field_ring(window_field(S, z)), A, Zz(e)) ∧ " +
			"site_tensor_on(field_ring(window_field(S, z)), A, Yz(e)) ∧ " +
			"(∀t:(num → real). Zz(e).labels(t) = «originLabels»(e, t))",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
			{Name: "attachedLegs", Text: "«auxiliaryStart» + 3 * (2 * k * s)"},
			// The labels of the transformed tensor: the origin basis at the
			// origin, the labels of the attached term elsewhere.
			{Name: "originLabels", Text: "λe:(num → num). λv:(num → real). " +
				"    COND(v = depth_site(&0), Lz, Yz(e).labels(v))"},
			// The coefficient of the transformed tensor: the weighted sum over
			// the row of the origin label of the coefficients of the attached
			// term at the columns of the row.
			{Name: "transformed", Text: "λe:(num → num). λy:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).add, " +
				"        window_field(S, z).zero, " +
				"        Rz(y(depth_site(&0))), " +
				"        λa:(num → num). " +
				"            window_field(S, z).mul(wz(y(depth_site(&0)), a), " +
				"                Yz(e).coeff( " +
				"                    λv:(num → real). COND(v = depth_site(&0), Φ(y(depth_site(&0)), a), y(v)))))"},
			{Name: "column", Text: "λu exponents:(num → num). " +
				"    label_pack(λi:num. " +
				"            number_label(COND(i < 2 * k, " +
				"                    u(num_pair(i, 0)), " +
				"                    COND(i < conv_leg_count(k, s), " +
				"                        COND(rem(i - 2 * k, 3) = 2 ∧ rem(div(i - 2 * k, 3), s + 1) < s, " +
				"                            0, " +
				"                            u(num_pair(i, 0))), " +
				"                        COND(i < «auxiliaryStart», " +
				"                            COND(rem(i - conv_leg_count(k, s), 3) = 0, " +
				"                                conv_coeff(S.ring(z), " +
				"                                    k, " +
				"                                    div(div(i - conv_leg_count(k, s), 3), s), " +
				"                                    λa:num. u(num_pair(a, 0))), " +
				"                                COND(rem(i - conv_leg_count(k, s), 3) = 2, " +
				"                                    exponents(div(i - conv_leg_count(k, s), 3)), " +
				"                                    0)), " +
				"                            COND(i < «attachedLegs», " +
				"                                COND(rem(i - «auxiliaryStart», 3) = 0, " +
				"                                    S.ring(z).zero, " +
				"                                    COND(rem(i - «auxiliaryStart», 3) = 2, " +
				"                                        u(num_pair(conv_leg(k, " +
				"                                                    s, " +
				"                                                    div(div(i - «auxiliaryStart», 3), s), " +
				"                                                    rem(div(i - «auxiliaryStart», 3), s)) + " +
				"                                                2, " +
				"                                                0)), " +
				"                                        0)), " +
				"                                0))))))"},
		},
	}, func(
		a *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s *Expr[Nat],
		g, r *Expr[Real],
		l, L *Expr[Nat],
		A *Expr[Set[Fun[Nat, Real]]],
		Lz *Expr[Set[Fun[Nat, Nat]]],
		Δ *Arrow2[Fun[Nat, Nat], Nat, blockScalar],
		Rz *Arrow[Fun[Nat, Nat], Set[Fun[Nat, Nat]]],
		Φ *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]],
		wz *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], blockScalar],
		Yz, Zz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
		e *Arrow[Nat, Nat],
		block, positiveK, lines, positiveG, truncation, sites, finiteSites, contextOn, originBasis, finiteBasis Fact,
		integral, rows, column, weights, targetTerms, transformedTensor, assignment Fact,
	) {
		K := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
		ν := a.TermAs[Fun[blockScalar, Real]]("window_valuation(S, z)")
		attached := a.TermAs[ConeContext[blockScalar]]("«attached»")
		origin := a.TermAs[Fun[Nat, Real]]("depth_site(&0)")
		local := a.Conjuncts(
			a.Unfolded(block, WindowBlockOnDef),
			"The price of the block is a tensor functional",
			"The ring of the block is a window ring",
			"The group of the block is finite",
			"The group of the block is abelian",
			"The lifts of the block lift its letters at the valuation")
		absolute := a.Have(
			"The valuation of the block is an ultrametric log-absolute value",
			"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
			By(tensor_functional.TensorFunctionalValuation.Read(local[0])))
		scalarField := a.Have(
			"The operations of the block form a field",
			"field_on(window_field(S, z))",
			By(ultrametric_log_abs.LogAbsField.Read(absolute)))
		blockSites := a.Conjuncts(
			GroupPremises(positiveK, lines, At(QuerySites, S, z, U, W, I1, I2, k, s, g, r)),
			"The sites of the attached list lie among the sites of the block",
			"The sites of the input list lie among the sites of the block")
		ambient := a.Have(
			"The sites of the attached list lie in A",
			"cone_sites(«attached», r) ⊆ A",
			Derive(func(b *Argument) {
				b.Do(sites.Rw())
				b.Show(
					"A is the set of sites of the block",
					By(blockSites[0]))
			}))
		tensors := a.Conjuncts(
			GroupPremises(
				scalarField,
				contextOn,
				finiteSites,
				ambient,
				At(QueryTensor, K, ν, attached, A, r, L)),
			"The truncated attached term at the chosen assignment is a tensor on A",
			"At every assignment the truncated attached term is a tensor on A with the same labels")
		inAttached := a.Have(
			"The assignment is one of the attached list",
			"e ∈ cone_assignments(«attached»)",
			By(assignment, At(Assignments, S, z, U, W, I1, I2, k, s, g)))
		format := a.Have(
			"The truncated attached term at the assignment is a tensor on A",
			"site_tensor_on(field_ring(window_field(S, z)), A, Yz(e))",
			By(targetTerms, inAttached, tensors[1].At(e)))
		originSite := a.Have(
			"The origin is a site of the block",
			"depth_site(&0) ∈ A",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(sites), Fwd(ConvSitesDef)))
				b.Show(
					"It is the first of the sites",
					BySets())
			}))
		shape := a.Have(
			"Replacing the labels at the origin keeps them finite, and the default off the sites",
			"(∀v:(num → real). finite(«originLabels»(e, v))) ∧ "+
				"(∀v:(num → real). v ∉ A ⇒ «originLabels»(e, v) = {λc:num. 0})",
			By(
				finiteBasis,
				originSite,
				format,
				At(site_tensor.SiteTensorOnDef, a.Term("field_ring(window_field(S, z))"), A, a.Term("Yz(e)"))))
		coefficients := a.Have(
			"The coefficient of the transformed tensor at a word on its labels is a scalar",
			Statement{
				Binders:    "∀y:((num → real) → num → num).",
				Hypotheses: []string{"y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e))"},
				Conclusion: "«transformed»(e, y) ∈ window_field(S, z).carrier",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
				word := b.Assume()
				label := b.Have(
					"The word's letter at the origin is an origin label",
					"y(depth_site(&0)) ∈ Lz",
					By(
						word,
						originSite,
						At(
							indexed_functions.IndexedFunctionsCoordinate,
							A,
							a.Term("λv:(num → real). λi:num. 0"),
							a.Term("«originLabels»(e)"),
							origin,
							y)))
				row := b.Conjuncts(
					GroupPremises(
						block,
						positiveK,
						lines,
						positiveG,
						truncation,
						originBasis,
						integral,
						rows,
						column,
						weights,
						targetTerms,
						label,
						At(
							OriginRows,
							S,
							z,
							U,
							W,
							I1,
							I2,
							k,
							s,
							g,
							l,
							L,
							Lz,
							Δ,
							Rz,
							Φ,
							wz,
							Yz,
							b.Term("y(depth_site(&0))"))),
					"The row of the origin label is finite",
					"Each weight of the row is integral and each column an origin label")
				support := b.Have(
					"The row is finite and its weights are scalars",
					"finite(Rz(y(depth_site(&0)))) ∧ "+
						"(∀a:(num → num). "+
						"    a ∈ Rz(y(depth_site(&0))) ⇒ wz(y(depth_site(&0)), a) ∈ window_field(S, z).carrier)",
					BySets(Normalized, row[0], row[1]))
				summands := b.Have(
					"Each weighted coefficient of the attached term is a scalar",
					Statement{
						Binders:    "∀a:(num → num).",
						Hypotheses: []string{"a ∈ Rz(y(depth_site(&0)))"},
						Conclusion: "window_field(S, z).mul(wz(y(depth_site(&0)), a), " +
							"    Yz(e).coeff(λv:(num → real). COND(v = depth_site(&0), Φ(y(depth_site(&0)), a), y(v)))) ∈ " +
							"window_field(S, z).carrier",
					},
					By(
						support,
						format,
						At(site_tensor.OnCoeffIn.Read(field.RingOn.Read(scalarField)), A, a.Term("Yz(e)")),
						comm_ring.MulIn.Read(field.RingOn.Read(scalarField))))
				b.Show(
					"A finite sum of scalars is a scalar",
					By(
						support,
						summands,
						At(
							finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(scalarField))),
							b.Term("Rz(y(depth_site(&0)))"),
							b.Term(
								"λa:(num → num). "+
									"    window_field(S, z).mul(wz(y(depth_site(&0)), a), "+
									"        Yz(e).coeff(λv:(num → real). COND(v = depth_site(&0), Φ(y(depth_site(&0)), a), y(v))))"))))
			}))
		masked := a.Have(
			"The transformed tensor at the assignment is the "+
				"masked array of its coefficients over the origin labels",
			"Zz(e) = "+
				"site_tensor_of(«originLabels»(e), "+
				"    λy:((num → real) → num → num). "+
				"        COND(y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, «originLabels»(e)), "+
				"            «transformed»(e, y), "+
				"            window_field(S, z).zero))",
			Derive(func(b *Argument) {
				b.Do(transformedTensor.Rw())
				b.Do(Basic())
			}))
		tensor := a.Conjuncts(
			GroupPremises(
				scalarField,
				finiteSites,
				shape,
				coefficients,
				masked,
				At(
					MaskedTensor,
					K,
					A,
					a.Term("«originLabels»(e)"),
					a.Term("«transformed»(e)"),
					a.Term("Zz(e)"))),
			"The transformed tensor is a tensor on the sites of the block",
			"Its labels are the origin labels",
			"On a word of its labels it reads the transformed coefficient")
		a.Do(SplitConjAll(
			Case(
				"The transformed tensor is a tensor on A",
				By(tensor[0])),
			Case(
				"The truncated attached term at the assignment is a tensor on A",
				By(format)),
			Case(
				"The labels of the transformed tensor are the origin basis "+
					"at the origin and those of the attached term elsewhere",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("t")
					b.Do(tensor[1].Rw())
					b.Do(Basic())
				}))))
	}),
})}
