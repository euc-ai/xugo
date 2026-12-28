// convolution_block_restriction.go — the restriction of a block of copies:
// the backed tensor of a truncation of n weighted copies of the attached
// list restricts, on the sites of the block and over the one index, to
// the diagonal action on the labels of the active lines of the backed
// tensor of the block, each label acted on by the power of the ratio of
// its line to the sum over the copies of the gains of its exponents. The
// single-copy restriction is taken on each copy, the copies are multiplied,
// the product is projected to the prescribed multidegree, and the
// restriction passes through the sum against the rear words.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/registry"
)

// BlockRestriction — the backed tensor of a block of copies
// restricts to the diagonal action on the backed tensor of the block: at
// an index z of the window system carrying the window data and the levels
// of the block, with the integral power correction B of the rows of k
// inputs, a block of n copies of the input list with the degrees d on the
// power legs, cut at a level l that holds them, whose backed tensor at the
// radius r is nonzero and whose labels Q at the depth of each line are
// finite and decoded by ψ, there is a level L of the n copies of the
// attached list such that the diagonal action on the labels of the active
// lines, by the ratio of the line to the sum over the copies of the gains
// of the decoded exponents, is a nonzero tensor and a simultaneous
// restriction of the backed tensor of the copies cut at L, with the same
// rear reference. The single-copy restriction is taken on each of the n
// copies and the copies are multiplied, the product is projected onto the
// prescribed multidegree, and the restriction of the terms passes through
// the sum against the rear words; the weight of a word on the active lines
// is read off its decoded exponents.
var BlockRestriction = blockRestrictionThm{family.Add(registry.ProofEntry{
	Name: "BlockRestriction",
	Key:  "prop_ec4943d37b3a724b",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s m b:num. " +
			"∀h g ρ r:real. " +
			"∀B n l:num. " +
			"∀d:(num → num → num). " +
			"∀Q:((num → real) → set(num → num)). " +
			"∀ψ:((num → real) → (num → num) → num → num → num). " +
			"∀ι:((num → real) → num).",
		Hypotheses: []string{
			"power_correction(k, B)",
			"window_block_on(S, z)",
			"block_levels(S, z, U, W, k, s, m, g, ρ, h, b)",
			"0 < k",
			"0 < s",
			"0 < m",
			"0 < b",
			"&0 < h",
			"&0 < g",
			"&0 < ρ",
			"fst(I₁) < snd(I₁)",
			"fst(I₂) < snd(I₂)",
			"0 < n",
			"&0 < r",
			"∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «inputs»)",
			"cone_context_on(window_field(S, z), window_valuation(S, z), «attached»)",
			"cone_level(window_field(S, z), «block», l)",
			"site_nonzero(field_ring(window_field(S, z)), «backed»)",
			"∀j:num. j < s + 1 ⇒ finite(Q(conv_depth(g, j)))",
			"∀j:num. " +
				"    j < s + 1 ⇒ " +
				"    ∀α:(num → num). ∀a c:num. " +
				"        α ∈ Q(conv_depth(g, j)) ∧ a < 2 * k ∧ c < n ⇒ " +
				"        ψ(conv_depth(g, j), α, a, c) = " +
				"        label_unpack(α, c * conv_leg_count(k, s) + conv_leg(k, s, a, j) + 1, 0)",
			"∀y:((num → real) → num → num). ∀j:num. " +
				"    «backed».coeff(y) ≠ window_field(S, z).zero ∧ j < s + 1 ⇒ " +
				"    y(conv_depth(g, j)) ∈ Q(conv_depth(g, j))",
		},
		Conclusion: "∃L:num. " +
			"    cone_level(window_field(S, z), «copies», L) ∧ " +
			"    site_nonzero(field_ring(window_field(S, z)), «action») ∧ " +
			"    simultaneous_restriction(window_field(S, z), " +
			"        window_valuation(S, z), " +
			"        conv_sites(k, s, g, r, I₁, I₂), " +
			"        {0}, " +
			"        λi:num. «action», " +
			"        λi:num. " +
			"            cone_backed(window_field(S, z), " +
			"                cone_truncate(window_field(S, z), L, «copies»), " +
			"                r)) ∧ " +
			"    cone_rear_reference(cone_truncate(window_field(S, z), L, «copies»), r) = " +
			"    cone_rear_reference(cone_truncate(window_field(S, z), l, «block»), r)",
		Abbrev: Abbrev{
			{Name: "inputs", Text: "conv_inputs(S, z, U, I₁, I₂, k, s, g)"},
			{Name: "attached", Text: "conv_attached(S, z, U, W, I₁, I₂, k, s, g)"},
			// The block of n copies of the input list with the degrees d on the
			// power legs of each input and line, its backed tensor at the cut l,
			// and the n copies of the attached list.
			{Name: "block", Text: "multidegree_block(window_field(S, z), " +
				"    cone_copies(window_field(S, z), «inputs», n), " +
				"    λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"    λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"    conv_query_count(k, s))"},
			{Name: "backed", Text: "cone_backed(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «block»), " +
				"    r)"},
			{Name: "copies", Text: "cone_copies(window_field(S, z), «attached», n)"},
			// The diagonal action on the labels of the active lines: a label is
			// scaled by the ratio of its line to the sum over the copies of the
			// gains of its decoded exponents.
			{Name: "action", Text: "site_act(field_ring(window_field(S, z)), " +
				"    conv_active(s, g), " +
				"    Q, " +
				"    λv:(num → real). λα β:(num → num). " +
				"        COND(α = β, " +
				"            monoid_pow(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                conv_ratio(S, z, U, W, ι, v), " +
				"                Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, α, i, c))), " +
				"            window_field(S, z).zero), " +
				"    «backed»)"},
			// A tensor scaled by a weight on its words.
			{Name: "scaled", Text: "λX:site_tensor(rational_function(complex), num → real). " +
				"λw:(((num → real) → num → num) → rational_function(complex)). " +
				"    site_tensor_of(X.labels, " +
				"        λy:((num → real) → num → num). window_field(S, z).mul(w(y), X.coeff(y)))"},
			// The weight of a word of t copies on the active lines, and the weight
			// of a word of one copy.
			{Name: "weight", Text: "λt:num. λy:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                γ(v), " +
				"                Σ_{c<t} conv_gain(k, B, λi:num. y(v, num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))))"},
			{Name: "singleWeight", Text: "λy:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                γ(v), " +
				"                conv_gain(k, B, λi:num. y(v, num_pair(conv_leg(k, s, i, ι(v)) + 1, 0)))))"},
			// The truncated term of t copies of the input list V, and of the
			// attached list H at a level, V and H naming the two lists in the proof.
			{Name: "inputTerm", Text: "λt:num. λx:(num → num). " +
				"    cone_term(window_field(S, z), " +
				"        cone_truncate(window_field(S, z), l, cone_copies(window_field(S, z), V, t)), " +
				"        x)"},
			{Name: "attachedTerm", Text: "λt lev:num. λx:(num → num). " +
				"    cone_term(window_field(S, z), " +
				"        cone_truncate(window_field(S, z), lev, cone_copies(window_field(S, z), H, t)), " +
				"        x)"},
			// The two parts of an assignment of t + 1 copies: the first t copies
			// and the last.
			{Name: "firstPart", Text: "λt:num. λe:(num → num). λi:num. " +
				"    COND(i < cone_copies(window_field(S, z), V, t).arity, e(i), 0)"},
			{Name: "lastPart", Text: "λt:num. λe:(num → num). λi:num. " +
				"    e(cone_copies(window_field(S, z), V, t).arity + i)"},
			// The term of the cut block at an assignment, its rear word, and the
			// sum against the rear words of a family of tensors.
			{Name: "term", Text: "λx:(num → num). cone_term(window_field(S, z), T, x)"},
			{Name: "rearWord", Text: "λx:(num → num). " +
				"    site_word(field_ring(window_field(S, z)), " +
				"        λw:(num → real). {cone_rear_word(T, r, y, w) | y:num → num | y ∈ cone_assignments(T)}, " +
				"        cone_rear_word(T, r, x))"},
			{Name: "summed", Text: "λX:((num → num) → site_tensor(rational_function(complex), num → real)). " +
				"    site_family_sum(field_ring(window_field(S, z)), " +
				"        cone_assignments(T), " +
				"        λe:(num → num). site_product(field_ring(window_field(S, z)), X(e), «rearWord»(e)))"},
			// The term of the cut block weighted by ω on the active lines, and
			// the weighted term of the cut copies of the input list.
			{Name: "projected", Text: "λe:(num → num). " +
				"    site_tensor_of(«term»(e).labels, " +
				"        λy:((num → real) → num → num). " +
				"            window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    J, " +
				"                    λv:(num → real). ω(v, y(v))), " +
				"                «term»(e).coeff(y)))"},
			{Name: "weightedCopies", Text: "λe:(num → num). " +
				"    site_tensor_of(cone_term(window_field(S, z), " +
				"            cone_truncate(window_field(S, z), l, cone_copies(window_field(S, z), «inputs», n)), " +
				"            e).labels, " +
				"        λy:((num → real) → num → num). " +
				"            window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    J, " +
				"                    λv:(num → real). ω(v, y(v))), " +
				"                cone_term(window_field(S, z), " +
				"                    cone_truncate(window_field(S, z), " +
				"                        l, " +
				"                        cone_copies(window_field(S, z), «inputs», n)), " +
				"                    e).coeff(y)))"},
			// The diagonal multiplier of a label read through its packed
			// exponents.
			{Name: "diagonal", Text: "λv:(num → real). λα β:(num → num). " +
				"    COND(α = β, ω(v, λi:num. α(2 * i)), window_field(S, z).zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// With no copies the exponent of every weight is a sum over an empty
		// range, so the weight is one at each active site, and the product of
		// the weights over the finite set of active sites is one.
		emptyWeight := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀J:set(num → real). " +
				"∀γ:((num → real) → rational_function(complex)). " +
				"∀k s B:num. " +
				"∀ι:((num → real) → num).",
			Hypotheses: []string{
				"field_on(window_field(S, z))",
				"finite(J)",
			},
			Conclusion: "∀y:((num → real) → num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        J, " +
				"        λv:(num → real). " +
				"            monoid_pow(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                γ(v), " +
				"                Σ_{c<0} conv_gain(k, B, λi:num. y(v, num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0))))) = " +
				"    window_field(S, z).one",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			J *Expr[Set[Fun[Nat, Real]]],
			γ *Arrow[Fun[Nat, Real], blockScalar],
			k, s, B *Expr[Nat],
			ι *Arrow[Fun[Nat, Real], Nat],
			scalar, activeFinite Fact,
		) {
			a.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
			emptyFactor := a.Have(
				"At each active site the weight of no copies is one",
				Statement{
					Binders:    "∀v:(num → real).",
					Hypotheses: []string{"v ∈ J"},
					Conclusion: "monoid_pow(window_field(S, z).mul, " +
						"    window_field(S, z).one, " +
						"    γ(v), " +
						"    Σ_{c<0} conv_gain(k, B, λi:num. y(v, num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))) = " +
						"window_field(S, z).one",
				},
				Derive(func(sub *Argument) {
					sub.Do(Simp(Fwd(nat_sum.BelowClauses), Fwd(comm_monoid.MonoidPowDef)))
					sub.Show(
						"The exponent is a sum over an empty range",
						By(activeFinite))
				}))
			a.Show(
				"A product of ones over a finite set is one",
				By(
					activeFinite,
					emptyFactor,
					At(
						finite_sum.ModuleSumIdentity.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalar))),
						J,
						a.Term(
							"λv:(num → real). "+
								"    monoid_pow(window_field(S, z).mul, "+
								"        window_field(S, z).one, "+
								"        γ(v), "+
								"        Σ_{c<0} conv_gain(k, B, λi:num. y(v, num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0))))"))))
		})
		// The two factors of the product restriction at one more copy are read
		// through truncations of contexts that share their variables with the
		// factors' own, and the two parts of an assignment of the enlarged
		// product are assignments of those factors; so the label sets of both
		// factors do not depend on the assignment.
		uniformFormats := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). ∀z:D. ∀V H:cone_context(rational_function(complex)). ∀t L:num.",
			Hypotheses: []string{
				"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
				"cone_context_on(window_field(S, z), window_valuation(S, z), H)",
				"cone_same_variables(V, H)",
				"cone_same_variables(cone_copies(window_field(S, z), V, t), cone_copies(window_field(S, z), H, t))",
				"∀e:(num → num). " +
					"    e ∈ cone_assignments(cone_copies(window_field(S, z), V, suc(t))) ⇒ " +
					"    (λi:num. COND(i < cone_copies(window_field(S, z), V, t).arity, e(i), 0)) ∈ " +
					"    cone_assignments(cone_copies(window_field(S, z), V, t))",
				"∀e:(num → num). " +
					"    e ∈ cone_assignments(cone_copies(window_field(S, z), V, suc(t))) ⇒ " +
					"    (λi:num. e(cone_copies(window_field(S, z), V, t).arity + i)) ∈ cone_assignments(V)",
			},
			Conclusion: "∀x e:(num → num). " +
				"    x ∈ cone_assignments(cone_copies(window_field(S, z), V, suc(t))) ∧ " +
				"    e ∈ cone_assignments(cone_copies(window_field(S, z), V, suc(t))) ⇒ " +
				"    cone_term(window_field(S, z), " +
				"        cone_truncate(window_field(S, z), L, cone_copies(window_field(S, z), H, t)), " +
				"        λi:num. COND(i < cone_copies(window_field(S, z), V, t).arity, x(i), 0)).labels = " +
				"    cone_term(window_field(S, z), " +
				"        cone_truncate(window_field(S, z), L, cone_copies(window_field(S, z), H, t)), " +
				"        λi:num. COND(i < cone_copies(window_field(S, z), V, t).arity, e(i), 0)).labels ∧ " +
				"    cone_term(window_field(S, z), " +
				"        cone_truncate(window_field(S, z), L, H), " +
				"        λi:num. x(cone_copies(window_field(S, z), V, t).arity + i)).labels = " +
				"    cone_term(window_field(S, z), " +
				"        cone_truncate(window_field(S, z), L, H), " +
				"        λi:num. e(cone_copies(window_field(S, z), V, t).arity + i)).labels",
		}, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			V, H *Expr[ConeContext[blockScalar]],
			t, L *Expr[Nat],
			functional, context, same, sameCopies, firstBody, lastBody Fact,
		) {
			F := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
			ν := a.TermAs[Fun[blockScalar, Real]]("window_valuation(S, z)")
			lastContext := a.Have(
				"The t copies of the attached list form a context",
				"cone_context_on(window_field(S, z), "+
					"    window_valuation(S, z), "+
					"    cone_copies(window_field(S, z), H, t))",
				By(functional, context, At(cone_copies.ConeCopiesValue, F, ν, a.Term("window_price(S, z)"), H, t)))
			earlier := a.Simplified(GroupPremises(
				sameCopies,
				lastContext,
				At(
					TruncatedLabels,
					F,
					ν,
					a.Term("cone_copies(window_field(S, z), V, t)"),
					a.Term("cone_copies(window_field(S, z), H, t)"),
					L)))
			last := a.Simplified(GroupPremises(same, context, At(TruncatedLabels, F, ν, V, H, L)))
			a.FixAs[Fun[Nat, Nat]]("x")
			a.FixAs[Fun[Nat, Nat]]("e")
			words := a.Assume()
			a.Show(
				"Both parts of either assignment are assignments of the "+
					"factors, whose truncated terms have the labels of their contexts",
				By(words, firstBody, lastBody, earlier, last))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow2[Nat, D, blockScalar],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, m, b *Expr[Nat],
			h, g, ρ, r *Expr[Real],
			B, n, l *Expr[Nat],
			d *Arrow2[Nat, Nat, Nat],
			Q *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
			ψ *Expr[Fun[Fun[Nat, Real], Fun3[Fun[Nat, Nat], Nat, Nat, Nat]]],
			ι *Arrow[Fun[Nat, Real], Nat],
			correction, block, levels, positiveK, lines, positiveM, positiveB, positiveH, positiveG, positiveStep Fact,
			leftSector, rightSector, copies, radius, index, inputContext, attachedContext Fact,
			level, nonzero, finiteLabels, decoding, support Fact,
		) {
			F := a.TermAs[FieldOps[blockScalar]]("window_field(S, z)")
			ν := a.TermAs[Fun[blockScalar, Real]]("window_valuation(S, z)")

			attached := a.TermAs[ConeContext[blockScalar]]("«attached»")
			blockContext := a.TermAs[ConeContext[blockScalar]]("«block»")
			variables := a.Conjuncts(
				At(QueryVariables, S, z, U, W, I1, I2, k, s, g, n, l, d),
				"Attaching the queries keeps the variables of the input list",
				"The cut block has the variables of the copies of the attached list",
				"Copies of the input list have the variables of copies of the attached list")
			local := a.Conjuncts(
				a.Unfolded(block, WindowBlockOnDef),
				"The price of the block is a tensor functional",
				"The ring of the block is a window ring",
				"The group of the block is finite",
				"The group of the block is abelian",
				"The lifts of the block lift its letters at the valuation")
			functional := local[0]
			multipliers := a.Conjuncts(
				a.Unfolded(levels, BlockLevelsDef),
				"Each input multiplier is a nonzero scalar of negative valuation",
				"The valuation of each input multiplier is minus the score of its line over 2b",
				"Each output multiplier is a nonzero scalar at the valuation of its line")
			absolute := a.Have(
				"The valuation of the block is an ultrametric log-absolute value",
				"ultrametric_log_abs(window_field(S, z), window_valuation(S, z))",
				By(tensor_functional.TensorFunctionalValuation.Read(functional)))
			scalarField := a.Have(
				"The operations of the block form a field",
				"field_on(window_field(S, z))",
				By(ultrametric_log_abs.LogAbsField.Read(absolute)))
			T, cutDef := a.LetAs[ConeContext[blockScalar]](
				"T",
				"cone_truncate(window_field(S, z), l, «block»)")
			Y, sourceDef := a.LetAs[ConeContext[blockScalar]]("Y", "«copies»")
			A, siteDef := a.LetAs[Set[Fun[Nat, Real]]]("A", "conv_sites(k, s, g, r, I₁, I₂)")
			J, activeDef := a.LetAs[Set[Fun[Nat, Real]]]("J", "conv_active(s, g)")
			γ, ratioDef := a.LetAs[Fun[Fun[Nat, Real], blockScalar]]("γ", "conv_ratio(S, z, U, W, ι)")
			ω, weightDef := a.LetAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], blockScalar]](
				"ω",
				"λv:(num → real). λα:(num → num). "+
					"    monoid_pow(window_field(S, z).mul, "+
					"        window_field(S, z).one, "+
					"        γ(v), "+
					"        Σ_{c<n} conv_gain(k, B, λi:num. α(num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0))))")
			_, diagonalDef := a.LetAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat], blockScalar]](
				"Diag",
				"λv:(num → real). λα β:(num → num). "+
					"    COND(α = β, "+
					"        monoid_pow(window_field(S, z).mul, "+
					"            window_field(S, z).one, "+
					"            γ(v), "+
					"            Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, α, i, c))), "+
					"        window_field(S, z).zero)")
			blockData := a.Have(
				"The block is a context whose sites at the radius are the sites of the block",
				"cone_context_on(window_field(S, z), window_valuation(S, z), «block») ∧ cone_sites(«block», r) = A",
				By(
					siteDef,
					a.Simplified(GroupPremises(
						block,
						multipliers[0],
						leftSector,
						rightSector,
						copies,
						radius,
						positiveK,
						At(BlockSites, S, z, U, I1, I2, k, s, n, d, g, r)))))
			blockParts := a.Conjuncts(
				blockData,
				"The block is a context",
				"The sites of the block at the radius are A")
			truncated := a.Have(
				"The cut block is a context",
				"cone_context_on(window_field(S, z), window_valuation(S, z), T)",
				By(cutDef, blockParts[0], level, At(cone_context.ConeTruncateContext, F, ν, l, blockContext)))
			sites := a.Have(
				"The cut keeps the sites of the block",
				"cone_sites(T, r) = A",
				Derive(func(sub *Argument) {
					sub.Do(cutDef.Rw())
					sub.Do(Simp(
						Fwd(cone_value.ConeSitesDef),
						Fwd(cone_value.ConeRearSitesDef),
						Fwd(cone_context.ConeTruncateFields)))
					sub.Do(blockParts[1].Simp(Fwd(cone_value.ConeSitesDef), Fwd(cone_value.ConeRearSitesDef)))
					sub.Show(
						"The cut keeps the legs, the sites and the sectors of the block",
						By(blockParts[1]))
				}))
			finiteSites := a.Have(
				"The block has finitely many sites",
				"finite(A)",
				By(Normalized, sites, truncated, At(cone_value.ConeSitesFinite, F, ν, T, r)))
			activeIndex := a.Have(
				"Every active line is a line of the full grid",
				"∀j:num. j < s ⇒ j < s + 1",
				ByArith())
			subset := a.Have(
				"The active sites lie among the sites of the block",
				"J ⊆ A",
				Derive(func(sub *Argument) {
					sub.Do(activeDef.Rw())
					sub.Do(siteDef.Rw())
					sub.Do(Simp(Fwd(ConvActiveDef), Fwd(ConvSitesDef)))
					sub.Show(
						"The depth of each active line is a depth site of the block",
						BySets(activeIndex))
				}))
			words := a.Conjuncts(
				a.Have(
					"The cut block has finitely many assignments, and at least one",
					"finite(cone_assignments(T)) ∧ cone_assignments(T) ≠ ∅",
					By(truncated, Where(cone_context.ConeAssignmentsFinite, "C", T).Where("K", F).Where("ν", ν))),
				"The cut block has finitely many assignments",
				"The cut block has an assignment")
			copiesContext := a.Have(
				"The n copies of the attached list form a context",
				"cone_context_on(window_field(S, z), window_valuation(S, z), Y)",
				By(
					sourceDef,
					functional,
					attachedContext,
					At(cone_copies.ConeCopiesValue, F, ν, a.Term("window_price(S, z)"), attached, n)))
			sameVariables := variables[1]
			ratio := a.Have(
				"At each active site the ratio of the line is a nonzero scalar",
				"∀v:(num → real). v ∈ J ⇒ γ(v) ∈ window_field(S, z).carrier ∧ γ(v) ≠ window_field(S, z).zero",
				Derive(func(sub *Argument) {
					v := sub.FixAs[Fun[Nat, Real]]("v")
					active := sub.Assume()
					j, line := sub.Unpack(sub.Simplified(active, Fwd(activeDef), Fwd(ConvActiveDef)), "j")
					lineParts := sub.Conjuncts(
						line,
						"The line is active",
						"The site is the depth of the line")
					lineIndex := sub.Have(
						"The line of the site is active",
						"ι(v) < s",
						ByArith(lineParts[0], lineParts[1], index.At(j)))
					ratioAtLine := sub.Simplified(GroupPremises(
						functional,
						levels,
						positiveK,
						positiveB,
						positiveM,
						positiveH,
						positiveStep,
						lineIndex,
						At(MultiplierRatio, S, z, U, W, k, s, m, b, h, g, ρ, ι, v)))
					sub.Show(
						"The ratio of the line is the correction ratio at the site",
						By(ratioDef, ratioAtLine))
				}))
			integral := a.Have(
				"At each active site the ratio of the line is a scalar",
				"∀v:(num → real). v ∈ J ⇒ γ(v) ∈ window_field(S, z).carrier",
				By(ratio))
			project := a.Simplified(GroupPremises(
				positiveK,
				functional,
				inputContext,
				cutDef,
				siteDef,
				weightDef,
				finiteSites,
				subset,
				integral,
				At(MaskRestriction, S, z, U, I1, I2, k, s, n, l, g, d, r, ι, A, J, T, γ, B, ω)))
			blockSites := a.Conjuncts(
				GroupPremises(positiveK, lines, At(QuerySites, S, z, U, W, I1, I2, k, s, g, r)),
				"The sites of the attached list lie among the sites of the block",
				"The sites of the input list lie among the sites of the block")
			inputSites := a.Have(
				"The sites of the input list lie in A",
				"cone_sites(«inputs», r) ⊆ A",
				Derive(func(sub *Argument) {
					sub.Do(siteDef.Rw())
					sub.Show(
						"A is the set of sites of the block",
						By(blockSites[1]))
				}))
			attachedSites := a.Have(
				"The sites of the attached list lie in A",
				"cone_sites(«attached», r) ⊆ A",
				Derive(func(sub *Argument) {
					sub.Do(siteDef.Rw())
					sub.Show(
						"A is the set of sites of the block",
						By(blockSites[0]))
				}))
			assignments := a.Have(
				"The cut block and the copies of the input list have the same assignments",
				"cone_assignments(T) = cone_assignments(cone_copies(window_field(S, z), «inputs», n))",
				Derive(func(sub *Argument) {
					copyDomain := sub.Have(
						"Prescribing degrees on any number of queries keeps the assignments of the copies",
						"∀q:num. "+
							"    cone_assignments(multidegree_block(window_field(S, z), "+
							"            cone_copies(window_field(S, z), «inputs», n), "+
							"            λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, "+
							"            λq:num. d(div(q, s + 1), rem(q, s + 1)), "+
							"            q)) = "+
							"    cone_assignments(cone_copies(window_field(S, z), «inputs», n))",
						Derive(func(ind *Argument) {
							ind.Induct("q")
							ind.Base(
								"With no query prescribed the block is the copies",
								func(base *Argument) {
									base.Do(Simp(
										Fwd(window_penalty.MultidegreeBlockDef),
										Fwd(window_penalty.DegreeBlockDef),
										Fwd(cone_context.ConeAssignmentsDef),
										Fwd(cone_context.ConeArityDef),
										Fwd(cone_context.ConeAlphabetDef)))
									base.Do(Basic())
								})
							ind.Step(
								"Prescribing one more degree keeps the arity and the alphabets",
								func(step *Argument, previous Fact) {
									step.Do(Simp(
										Fwd(window_penalty.MultidegreeBlockDef),
										Fwd(window_penalty.DegreeBlockDef),
										Fwd(cone_context.ConeAssignmentsDef),
										Fwd(cone_context.ConeArityDef),
										Fwd(cone_context.ConeAlphabetDef)))
									step.Show(
										"The degree block of a context has its assignments",
										By(previous, cone_context.ConeAssignmentsDef))
								})
						}))
					sub.Do(cutDef.Rw())
					sub.Show(
						"The cut keeps the assignments of the block",
						By(
							copyDomain.At(sub.Term("conv_query_count(k, s)")),
							At(cone_context.ConeTruncateFields, F, l, blockContext)))
				}))
			single := a.Have(
				"One copy of the attached list restricts to the weighted input term at every level above k · l",
				Statement{
					Binders:    "∀L:num.",
					Hypotheses: []string{"k * l < L"},
					Conclusion: "simultaneous_restriction(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    A, " +
						"    cone_assignments(«inputs»), " +
						"    λe:(num → num). " +
						"        «scaled»( " +
						"            cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, «inputs»), e), " +
						"            «singleWeight»), " +
						"    λx:(num → num). " +
						"        cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, «attached»), x))",
				},
				Derive(func(sub *Argument) {
					L := sub.FixAs[Nat]("L")
					large := sub.Assume()
					one := sub.Simplified(GroupPremises(
						correction,
						block,
						levels,
						positiveK,
						lines,
						positiveM,
						positiveB,
						positiveH,
						positiveG,
						positiveStep,
						index,
						siteDef,
						finiteSites,
						ratioDef,
						inputContext,
						attachedContext,
						large,
						At(SingleRestriction, S, z, U, W, I1, I2, k, s, m, b, h, g, ρ, r, B, l, ι, A, γ, L)))
					sub.Do(activeDef.Rw())
					sub.Show(
						"The active sites of the restriction are the active sites of the block",
						By(one))
				}))
			weightedCopies := a.Have(
				"The weighted term of the cut copies of the input list "+
					"restricts the truncated copies of the attached list above k · l",
				Statement{
					Binders: "∀L:num.",
					Hypotheses: []string{
						"k * l < L",
						"cone_level(window_field(S, z), Y, L)",
					},
					Conclusion: "simultaneous_restriction(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    A, " +
						"    cone_assignments(T), " +
						"    «weightedCopies», " +
						"    λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x))",
				},
				Derive(func(sub *Argument) {
					// Inside this argument the two lists are named: V the input list
					// and H the attached list, so the copies and their truncations
					// read as one letter.
					V, inputsDef := sub.LetAs[ConeContext[blockScalar]]("V", "«inputs»")
					H, _ := sub.LetAs[ConeContext[blockScalar]]("H", "«attached»")
					induction := sub.Have(
						"The weighted term of t cut copies of the input list restricts "+
							"the truncated t copies of the attached list above k · l",
						Statement{
							Binders:    "∀t L:num.",
							Hypotheses: []string{"k * l < L"},
							Conclusion: "simultaneous_restriction(window_field(S, z), " +
								"    window_valuation(S, z), " +
								"    A, " +
								"    cone_assignments(cone_copies(window_field(S, z), V, t)), " +
								"    λe:(num → num). «scaled»(«inputTerm»(t, e), «weight»(t)), " +
								"    λx:(num → num). «attachedTerm»(t, L, x))",
						},
						Derive(func(leaf *Argument) {
							leaf.Induct("t")
							leaf.Base(
								"With no copies both terms are the unit tensor",
								func(base *Argument) {
									base.FixAs[Nat]("L")
									base.Assume()
									activeFinite := base.Have(
										"The set of active sites is finite",
										"finite(J)",
										By(finiteSites, subset, At(finite_set.FiniteSubset, J, A)))
									finiteWord := base.Have(
										"The truncated term of no copies of a context is the unit tensor",
										"∀C:cone_context(rational_function(complex)). ∀level:num. ∀e:(num → num). "+
											"    cone_term(window_field(S, z), "+
											"        cone_truncate(window_field(S, z), level, cone_copies(window_field(S, z), C, 0)), "+
											"        e) = "+
											"    site_unit(field_ring(window_field(S, z)))",
										Derive(func(unit *Argument) {
											unit.FixAs[ConeContext[blockScalar]]("C")
											unit.FixAs[Nat]("level")
											unit.FixAs[Fun[Nat, Nat]]("e")
											unit.Do(Simp(
												Fwd(cone_context.ConeTermDef),
												Fwd(cone_context.ConeTruncateFields),
												Fwd(cone_copies.ConeCopiesDef),
												Fwd(cone_context.ConeBodyDef)))
											unitLabels := unit.Have(
												"The unit tensor has finite label sets",
												"∀i:num. "+
													"    finite( "+
													"        site_unit⟨A:rational_function(complex), B:num⟩(field_ring(window_field(S, z))).labels(i))",
												By(site_tensor.SiteUnitDef, site_tensor.SiteLabelsDef, finite_set.FiniteSing))
											unit.Show(
												"Truncating and grouping the unit tensor leaves it unchanged",
												By(
													unitLabels,
													At(
														tensor_family.SiteTruncateFinite,
														unit.Term("field_ring(window_field(S, z))"),
														unit.Term("level"),
														unit.Term("site_unit⟨A:rational_function(complex), B:num⟩(field_ring(window_field(S, z)))")),
													At(index_placement.GroupUnit, unit.Term("field_ring(window_field(S, z))"), unit.Term("C.site"))))
										}))
									empty := base.Have(
										"With no copies the weighted term is the unit tensor at every assignment",
										"∀e:(num → num). "+
											"    «scaled»(«inputTerm»(0, e), «weight»(0)) = site_unit(field_ring(window_field(S, z)))",
										Derive(func(unit *Argument) {
											unit.FixAs[Fun[Nat, Nat]]("e")
											unitBody := unit.Have(
												"The term of no copies is the unit tensor",
												"«inputTerm»(0, e) = site_unit(field_ring(window_field(S, z)))",
												By(finiteWord.At(V, l, unit.Term("e"))))
											unit.Do(unitBody.Rw())
											initialProduct := unit.Have(
												"Every weight of no copies is one",
												"∀y:((num → real) → num → num). «weight»(0, y) = window_field(S, z).one",
												By(At(emptyWeight, S, z, J, γ, k, s, B, ι), scalarField, activeFinite))
											unitTensor := unit.Have(
												"The unit tensor is a tensor on the active sites",
												"site_tensor_on(field_ring(window_field(S, z)), J, site_unit(field_ring(window_field(S, z))))",
												By(activeFinite, At(site_tensor.UnitOn.Read(field.RingOn.Read(scalarField)), J)))
											initialCoefficient := unit.Have(
												"Scaling by one leaves each coefficient of the unit tensor unchanged",
												"∀y:((num → real) → num → num). "+
													"    window_field(S, z).mul(«weight»(0, y), "+
													"        site_unit(field_ring(window_field(S, z))).coeff(y)) = "+
													"    site_unit(field_ring(window_field(S, z))).coeff(y)",
												Derive(func(entry *Argument) {
													y := entry.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
													unitEntry := entry.Have(
														"The coefficient of the unit tensor is a scalar",
														"site_unit(field_ring(window_field(S, z))).coeff(y) ∈ window_field(S, z).carrier",
														By(
															unitTensor,
															At(
																site_tensor.OnCoeffIn.Read(field.RingOn.Read(scalarField)),
																J,
																entry.Term("site_unit(field_ring(window_field(S, z)))"),
																y)))
													entry.Show(
														"One is the identity of the multiplication",
														By(
															initialProduct.At(y),
															unitEntry,
															comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalarField)))))
												}))
											unit.Show(
												"A tensor with the labels and the coefficients of the unit tensor is the unit tensor",
												By(
													initialCoefficient,
													At(
														site_tensor.SiteTensorData.Ext,
														unit.Term(
															"site_unit⟨A:rational_function(complex), B:(num → real)⟩(field_ring(window_field(S, z)))"),
														unit.Term(
															"«scaled»( "+
																"    site_unit⟨A:rational_function(complex), B:(num → real)⟩(field_ring(window_field(S, z))), "+
																"    «weight»(0))")),
													At(
														site_tensor.SiteCoeffDef,
														unit.Term(
															"site_unit⟨A:rational_function(complex), B:(num → real)⟩(field_ring(window_field(S, z))).labels"),
														unit.Term(
															"λy:((num → real) → num → num). "+
																"    window_field(S, z).mul(«weight»(0, y), "+
																"        site_unit⟨A:rational_function(complex), B:(num → real)⟩( "+
																"            field_ring(window_field(S, z))).coeff(y))")),
													At(
														site_tensor.SiteLabelsDef,
														unit.Term(
															"site_unit⟨A:rational_function(complex), B:(num → real)⟩(field_ring(window_field(S, z))).labels"),
														unit.Term(
															"λy:((num → real) → num → num). "+
																"    window_field(S, z).mul(«weight»(0, y), "+
																"        site_unit⟨A:rational_function(complex), B:(num → real)⟩( "+
																"            field_ring(window_field(S, z))).coeff(y))"))))
										}))
									base.Show(
										"Both terms are the unit tensor, a tensor on the sites of the block",
										By(
											scalarField,
											finiteWord,
											empty,
											finiteSites,
											At(
												simultaneous_restriction.SimultaneousRestrictionRefl,
												F,
												ν,
												A,
												base.Term("cone_assignments(cone_copies(window_field(S, z), V, 0))"),
												base.Term("λe:(num → num). «scaled»(«inputTerm»(0, e), «weight»(0))"),
												base.Term("λx:(num → num). «attachedTerm»(0, L, x)")),
											At(site_tensor.UnitOn.Read(field.RingOn.Read(scalarField)), A)))
								})
							leaf.Step(
								"One more copy multiplies the single-copy restriction onto the product",
								func(step *Argument, previous Fact) {
									L := step.FixAs[Nat]("L")
									large := step.Assume()
									t := step.Term("t")
									next := step.TermAs[Set[Fun[Nat, Nat]]](
										"cone_assignments(cone_copies(window_field(S, z), V, suc(t)))")
									successor := step.Simplified(GroupPremises(
										functional,
										finiteSites,
										inputContext,
										inputSites,
										inputsDef,
										activeDef,
										subset,
										index,
										integral,
										At(WeightProduct, S, z, A, r, U, I1, I2, k, s, B, l, g, ι, J, V, γ, t)))
									couple := step.Simplified(GroupPremises(
										functional,
										finiteSites,
										attachedContext,
										attachedSites,
										variables[2].At(t),
										variables[2].At(step.Term("suc(t)")),
										At(CopyProduct, S, z, A, r, V, H, t, L)))
									appendCopy := step.Have(
										"The copies of the input list grow by a product with one more copy",
										"cone_copies(window_field(S, z), V, suc(t)) = "+
											"cone_product(window_field(S, z), cone_copies(window_field(S, z), V, t), V)",
										By(cone_copies.ConeCopiesDef))
									firstBody := step.Have(
										"The first t copies of an assignment of t + 1 copies assign the first t copies",
										Statement{
											Binders:    "∀e:(num → num).",
											Hypotheses: []string{"e ∈ cone_assignments(cone_copies(window_field(S, z), V, suc(t)))"},
											Conclusion: "«firstPart»(t, e) ∈ cone_assignments(cone_copies(window_field(S, z), V, t))",
										},
										By(
											appendCopy,
											At(
												cone_product.ConeProductAssignmentParts,
												F,
												step.Term("cone_copies(window_field(S, z), V, t)"),
												V)))
									lastBody := step.Have(
										"The last copy of an assignment of t + 1 copies assigns the input list",
										Statement{
											Binders:    "∀e:(num → num).",
											Hypotheses: []string{"e ∈ cone_assignments(cone_copies(window_field(S, z), V, suc(t)))"},
											Conclusion: "«lastPart»(t, e) ∈ cone_assignments(V)",
										},
										By(
											appendCopy,
											At(
												cone_product.ConeProductAssignmentParts,
												F,
												step.Term("cone_copies(window_field(S, z), V, t)"),
												V)))
									pair := step.Simplified(GroupPremises(
										firstBody,
										GroupPremises(large, previous.At(L)),
										At(
											simultaneous_restriction.SimultaneousRestrictionReindex,
											F,
											ν,
											A,
											next,
											step.Term("cone_assignments(cone_copies(window_field(S, z), V, t))"),
											step.Term("«firstPart»(t)"),
											step.Term("λe:(num → num). «scaled»(«inputTerm»(t, e), «weight»(t))"),
											step.Term("λx:(num → num). «attachedTerm»(t, L, x)"))))
									combine := step.Simplified(GroupPremises(
										lastBody,
										GroupPremises(large, single.At(L)),
										At(
											simultaneous_restriction.SimultaneousRestrictionReindex,
											F,
											ν,
											A,
											next,
											step.Term("cone_assignments(V)"),
											step.Term("«lastPart»(t)"),
											step.Term(
												"λe:(num → num). "+
													"    «scaled»(cone_term(window_field(S, z), cone_truncate(window_field(S, z), l, V), e), "+
													"        «singleWeight»)"),
											step.Term(
												"λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), x)"))))
									oneBound := step.Have(
										"The multiplicative identity is integral",
										"window_valuation(S, z)(window_field(S, z).one) ≤ &0",
										ByArith(ultrametric_log_abs.LogAbsOne.Read(absolute)))
									formats := step.Simplified(GroupPremises(
										functional,
										attachedContext,
										variables[0],
										variables[2].At(t),
										firstBody,
										lastBody,
										At(uniformFormats, S, z, V, H, t, L)))
									product := step.Simplified(GroupPremises(
										scalarField,
										oneBound,
										pair,
										combine,
										formats,
										At(
											simultaneous_restriction.SimultaneousRestrictionProduct,
											F,
											ν,
											A,
											next,
											step.Term("λe:(num → num). «scaled»(«inputTerm»(t, «firstPart»(t, e)), «weight»(t))"),
											step.Term("λe:(num → num). «attachedTerm»(t, L, «firstPart»(t, e))"),
											step.Term(
												"λe:(num → num). "+
													"    «scaled»(cone_term(window_field(S, z), "+
													"            cone_truncate(window_field(S, z), l, V), "+
													"            «lastPart»(t, e)), "+
													"        «singleWeight»)"),
											step.Term(
												"λe:(num → num). "+
													"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, H), «lastPart»(t, e))"))))
									together := step.Simplified(GroupPremises(
										successor,
										product,
										At(
											simultaneous_restriction.SimultaneousRestrictionCompose,
											F,
											ν,
											A,
											next,
											step.Term("λe:(num → num). «scaled»(«inputTerm»(suc(t), e), «weight»(suc(t)))"),
											step.Term(
												"λe:(num → num). "+
													"    site_product(field_ring(window_field(S, z)), "+
													"        «scaled»(«inputTerm»(t, «firstPart»(t, e)), «weight»(t)), "+
													"        «scaled»(cone_term(window_field(S, z), "+
													"                cone_truncate(window_field(S, z), l, V), "+
													"                «lastPart»(t, e)), "+
													"            «singleWeight»))"),
											step.Term(
												"λe:(num → num). "+
													"    site_product(field_ring(window_field(S, z)), "+
													"        «attachedTerm»(t, L, «firstPart»(t, e)), "+
													"        cone_term(window_field(S, z), "+
													"            cone_truncate(window_field(S, z), L, H), "+
													"            «lastPart»(t, e)))"))))
									step.Show(
										"The product of the two restrictions composes with the product of the copies",
										By(
											together,
											couple,
											At(
												simultaneous_restriction.SimultaneousRestrictionCompose,
												F,
												ν,
												A,
												next,
												step.Term("λe:(num → num). «scaled»(«inputTerm»(suc(t), e), «weight»(suc(t)))"),
												step.Term(
													"λe:(num → num). "+
														"    site_product(field_ring(window_field(S, z)), "+
														"        «attachedTerm»(t, L, «firstPart»(t, e)), "+
														"        cone_term(window_field(S, z), "+
														"            cone_truncate(window_field(S, z), L, H), "+
														"            «lastPart»(t, e)))"),
												step.Term("λx:(num → num). «attachedTerm»(suc(t), L, x)"))))
								})
						}))
					sub.FixAs[Nat]("L")
					levels := sub.Conjuncts(
						sub.Assume(),
						"The level is above k · l",
						"The level holds the copies of the attached list")
					sub.Do(sourceDef.Rw())
					sub.Do(weightDef.Rw())
					sub.Do(assignments.Rw())
					sub.Show(
						"Take the n copies at the level",
						By(induction.At(n, sub.Term("L")), levels[0]))
				}))
			uniform := a.Have(
				"The weighted term of the cut block is a restriction of the "+
					"truncated copies of the attached list at every level above k · l",
				Statement{
					Binders: "∀L:num.",
					Hypotheses: []string{
						"k * l < L",
						"cone_level(window_field(S, z), Y, L)",
					},
					Conclusion: "simultaneous_restriction(window_field(S, z), " +
						"    window_valuation(S, z), " +
						"    A, " +
						"    cone_assignments(T), " +
						"    «projected», " +
						"    λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x))",
				},
				Derive(func(sub *Argument) {
					L := sub.FixAs[Nat]("L")
					levels := sub.Conjuncts(
						sub.Assume(),
						"The level is above k · l",
						"The level holds the copies of the attached list")
					sub.Show(
						"Compose the projection onto the multidegree with the restriction of the copies",
						By(
							project,
							GroupPremises(levels[0], levels[1], weightedCopies.At(L)),
							At(
								simultaneous_restriction.SimultaneousRestrictionCompose,
								F,
								ν,
								A,
								sub.Term("cone_assignments(T)"),
								sub.Term("«projected»"),
								sub.Term("«weightedCopies»"),
								sub.Term(
									"λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x)"))))
				}))
			cut := a.Have(
				"Some level of the copies above k · l carries the variables, the "+
					"formats, the weights, the support and the restriction of the sum",
				"∃L:num. "+
					"    cone_level(window_field(S, z), Y, L) ∧ "+
					"    (cone_truncate(window_field(S, z), L, Y).arity = T.arity ∧ "+
					"        (∀i:num. "+
					"            i < T.arity ⇒ "+
					"            cone_truncate(window_field(S, z), L, Y).alphabet(i) = T.alphabet(i) ∧ "+
					"            cone_truncate(window_field(S, z), L, Y).sector(i) = T.sector(i))) ∧ "+
					"    (field_on(window_field(S, z)) ∧ "+
					"        finite(A) ∧ "+
					"        J ⊆ A ∧ "+
					"        finite(cone_assignments(T)) ∧ "+
					"        cone_assignments(T) ≠ ∅ ∧ "+
					"        (∀e:(num → num). "+
					"            e ∈ cone_assignments(T) ⇒ "+
					"            site_tensor_on(field_ring(window_field(S, z)), A, «term»(e)) ∧ "+
					"            site_tensor_on(field_ring(window_field(S, z)), A, «rearWord»(e))) ∧ "+
					"        (∀x e:(num → num). "+
					"            x ∈ cone_assignments(T) ∧ e ∈ cone_assignments(T) ⇒ "+
					"            cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x).labels = "+
					"            cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), e).labels ∧ "+
					"            «rearWord»(x).labels = «rearWord»(e).labels) ∧ "+
					"        (∀v:(num → real). "+
					"            v ∈ J ⇒ "+
					"            finite(Q(v)) ∧ "+
					"            (∀u:(num → num). "+
					"                ω(v, u) ∈ window_field(S, z).carrier ∧ ω(v, u) ≠ window_field(S, z).zero)) ∧ "+
					"        (∀y:((num → real) → num → num). ∀v:(num → real). "+
					"            «summed»(«term»).coeff(y) ≠ window_field(S, z).zero ∧ v ∈ J ⇒ y(v) ∈ Q(v)) ∧ "+
					"        site_nonzero(field_ring(window_field(S, z)), «summed»(«term»)) ∧ "+
					"        simultaneous_restriction(window_field(S, z), "+
					"            window_valuation(S, z), "+
					"            A, "+
					"            cone_assignments(T), "+
					"            «projected», "+
					"            λx:(num → num). "+
					"                cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x)))",
				Derive(func(sub *Argument) {
					transport := sub.Have(
						"At a level of the copies the truncated copies share the "+
							"variables of the cut block and their labels are uniform",
						Statement{
							Binders:    "∀L:num.",
							Hypotheses: []string{"cone_level(window_field(S, z), Y, L)"},
							Conclusion: "cone_truncate(window_field(S, z), L, Y).arity = T.arity ∧ " +
								"(∀i:num. " +
								"    i < T.arity ⇒ " +
								"    cone_truncate(window_field(S, z), L, Y).alphabet(i) = T.alphabet(i) ∧ " +
								"    cone_truncate(window_field(S, z), L, Y).sector(i) = T.sector(i)) ∧ " +
								"(∀x e:(num → num). " +
								"    x ∈ cone_assignments(T) ∧ e ∈ cone_assignments(T) ⇒ " +
								"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x).labels = " +
								"    cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), e).labels ∧ " +
								"    «rearWord»(x).labels = «rearWord»(e).labels)",
						},
						Derive(func(leaf *Argument) {
							L := leaf.FixAs[Nat]("L")
							atLevel := leaf.Assume()
							truncatedCopies := leaf.Have(
								"The truncated copies form a context",
								"cone_context_on(window_field(S, z), "+
									"    window_valuation(S, z), "+
									"    cone_truncate(window_field(S, z), L, Y))",
								By(copiesContext, atLevel, At(cone_context.ConeTruncateContext, F, ν, L, Y)))
							width := leaf.Have(
								"The truncated copies have the arity, alphabets and sectors of the cut block",
								"cone_truncate(window_field(S, z), L, Y).arity = T.arity ∧ "+
									"(∀i:num. "+
									"    i < T.arity ⇒ "+
									"    cone_truncate(window_field(S, z), L, Y).alphabet(i) = T.alphabet(i) ∧ "+
									"    cone_truncate(window_field(S, z), L, Y).sector(i) = T.sector(i))",
								By(
									sameVariables,
									At(cone_context.ConeSameVariablesDef, T, Y),
									At(cone_context.ConeTruncateFields, F, L, Y)))
							sameDomain := leaf.Have(
								"The truncated copies have the assignments of the cut block",
								"cone_assignments(cone_truncate(window_field(S, z), L, Y)) = cone_assignments(T)",
								By(
									width,
									At(cone_value.ConeSameVariables, T, leaf.Term("cone_truncate(window_field(S, z), L, Y)"))))
							leaf.Do(SplitConj(Case(
								"The arity, alphabets and sectors agree",
								By(width)), Case(
								"The labels of the terms and of the rear words do not depend on the assignment",
								Derive(func(labels *Argument) {
									labels.FixAs[Fun[Nat, Nat]]("x")
									labels.FixAs[Fun[Nat, Nat]]("e")
									words := labels.Assume()
									labels.Do(SplitConj(Case(
										"The bodies of the truncated copies have the same labels at both assignments",
										Derive(func(body *Argument) {
											equalLabels := body.Have(
												"The bodies of a context have the same labels at any two assignments",
												"cone_truncate(window_field(S, z), L, Y).body(x).labels = "+
													"cone_truncate(window_field(S, z), L, Y).body(e).labels",
												Derive(func(inner *Argument) {
													assigned := inner.Have(
														"Both assignments assign the truncated copies",
														"x ∈ cone_assignments(cone_truncate(window_field(S, z), L, Y)) ∧ "+
															"e ∈ cone_assignments(cone_truncate(window_field(S, z), L, Y))",
														By(Normalized, sameDomain, words))
													inner.Show(
														"A context has uniform body labels",
														By(
															truncatedCopies,
															assigned,
															At(cone_context.ConeContextOn, F, ν, inner.Term("cone_truncate(window_field(S, z), L, Y)"))))
												}))
											body.Show(
												"Grouping bodies with the same labels gives the same labels",
												By(
													equalLabels,
													At(
														index_placement.GroupSameLabels,
														body.Term("field_ring(window_field(S, z))"),
														body.Term("cone_truncate(window_field(S, z), L, Y).body(x)"),
														body.Term("cone_truncate(window_field(S, z), L, Y).body(e)"),
														body.Term("cone_truncate(window_field(S, z), L, Y).site")),
													At(cone_context.ConeTermDef, F, body.Term("cone_truncate(window_field(S, z), L, Y)"))))
										})), Case(
										"The rear words carry the same labels",
										By(site_tensor.SiteWordDef))))
								}))))
						}))
					summands := sub.Have(
						"The summands are tensors on A, the weights are nonzero scalars "+
							"on the finite labels, and the sum is supported there and nonzero",
						"(∀e:(num → num). "+
							"    e ∈ cone_assignments(T) ⇒ "+
							"    site_tensor_on(field_ring(window_field(S, z)), A, «term»(e)) ∧ "+
							"    site_tensor_on(field_ring(window_field(S, z)), A, «rearWord»(e))) ∧ "+
							"(∀v:(num → real). "+
							"    v ∈ J ⇒ "+
							"    finite(Q(v)) ∧ "+
							"    (∀u:(num → num). "+
							"        ω(v, u) ∈ window_field(S, z).carrier ∧ ω(v, u) ≠ window_field(S, z).zero)) ∧ "+
							"(∀y:((num → real) → num → num). ∀v:(num → real). "+
							"    «summed»(«term»).coeff(y) ≠ window_field(S, z).zero ∧ v ∈ J ⇒ y(v) ∈ Q(v)) ∧ "+
							"site_nonzero(field_ring(window_field(S, z)), «summed»(«term»))",
						Derive(func(leaf *Argument) {
							leaf.Do(SplitConjAll(Case(
								"Each summand is a tensor on A",
								Derive(func(summand *Argument) {
									e := summand.FixAs[Fun[Nat, Nat]]("e")
									word := summand.Assume()
									summand.Do(SplitConj(Case(
										"The term of the cut block is a tensor on A",
										Derive(func(term *Argument) {
											image := term.Have(
												"The sites of the legs of the block lie in A",
												"image(«block».site, {i:num | i < «block».legs}) ⊆ A",
												BySets(blockParts[1], At(cone_value.ConeSitesDef, blockContext, r)))
											term.Do(cutDef.Rw())
											domain := term.Have(
												"The assignment assigns the block",
												"e ∈ cone_assignments(«block»)",
												By(word, At(cone_context.ConeTruncateFields, F, l, blockContext)))
											tensor := term.Have(
												"The truncated body of the block, grouped at its sites, is a tensor on A",
												"site_tensor_on(field_ring(window_field(S, z)), "+
													"    A, "+
													"    site_group(field_ring(window_field(S, z)), "+
													"        site_truncate(field_ring(window_field(S, z)), l, «block».body(e)), "+
													"        «block».site))",
												By(
													domain,
													image,
													scalarField,
													blockParts[0],
													level,
													finiteSites,
													At(cone_context.ConeGroupedBodyFormat, F, ν, blockContext, l, A)))
											term.Show(
												"The term of the cut block is the grouped truncated body",
												By(
													tensor,
													At(cone_context.ConeTruncateFields, F, l, blockContext),
													At(cone_context.ConeTermDef, F, term.Term("cone_truncate(window_field(S, z), l, «block»)"), e)))
										})), Case(
										"The rear word is a tensor on A",
										Derive(func(rearTerm *Argument) {
											rear := rearTerm.Have(
												"The rear sites of the cut block lie in A",
												"cone_rear_sites(T, r) ⊆ A",
												BySets(sites, At(cone_value.ConeSitesDef, T, r)))
											rearTerm.Show(
												"A tensor on the rear sites is a tensor on the larger finite set A",
												By(
													word,
													scalarField,
													truncated,
													finiteSites,
													rear,
													At(cone_value.ConeRearWordOnSites, F, ν, T, r, e),
													At(
														site_tensor.OnMono,
														rearTerm.Term("field_ring(window_field(S, z))"),
														rearTerm.Term("cone_rear_sites(T, r)"),
														A,
														rearTerm.Term("«rearWord»(e)"))))
										}))))
								})), Case(
								"The diagonal weights are nonzero scalars on the finite labels of each active line",
								Derive(func(diag *Argument) {
									v := diag.FixAs[Fun[Nat, Real]]("v")
									active := diag.Assume()
									unit := diag.Conjuncts(
										GroupPremises(active, ratio.At(v)),
										"The ratio of the line is a scalar",
										"The ratio of the line is nonzero")
									j, line := diag.Unpack(diag.Simplified(active, Fwd(activeDef), Fwd(ConvActiveDef)), "j")
									lineParts := diag.Conjuncts(
										line,
										"The line is active",
										"The site is the depth of the line")
									diag.Do(SplitConj(Case(
										"The labels of the line are finite",
										ByArith(lineParts[0], lineParts[1], finiteLabels.At(j))), Case(
										"The power of the ratio to the total gain is a nonzero scalar",
										Derive(func(power *Argument) {
											power.Do(weightDef.Rw())
											power.FixAs[Fun[Nat, Nat]]("u")
											power.Do(SplitConj(Case(
												"The power lies in the field",
												By(
													unit[0],
													At(
														comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(scalarField))),
														power.Term("γ(v)"),
														power.Term(
															"Σ_{c<n} conv_gain(k, B, λi:num. u(num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))")))), Case(
												"The power does not vanish",
												By(
													unit[0],
													unit[1],
													At(
														field.PowEqZeroOn.Read(scalarField),
														power.Term("γ(v)"),
														power.Term(
															"Σ_{c<n} conv_gain(k, B, λi:num. u(num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))"))))))
										}))))
								})), Case(
								"A word with a nonzero coefficient takes its label "+
									"at each active site among the labels of the line",
								Derive(func(supp *Argument) {
									y := supp.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
									supp.FixAs[Fun[Nat, Real]]("v")
									data := supp.Conjuncts(
										supp.Assume(),
										"The coefficient of the word is nonzero",
										"The site is active")
									j, line := supp.Unpack(supp.Simplified(data[1], Fwd(activeDef), Fwd(ConvActiveDef)), "j")
									lineParts := supp.Conjuncts(
										line,
										"The line is active",
										"The site is the depth of the line")
									coefficient := supp.Have(
										"The coefficient of the word in the backed tensor is nonzero",
										"cone_backed(window_field(S, z), T, r).coeff(y) ≠ window_field(S, z).zero",
										By(data[0], At(cone_value.ConeBackedDef, F, T, r)))
									supp.Show(
										"The support hypothesis reads the label of the line",
										ByArith(coefficient, lineParts[0], lineParts[1], support.At(y, j)))
								})), Case(
								"The sum against the rear words is the nonzero backed tensor",
								By(nonzero, At(cone_value.ConeBackedDef, F, T, r)))))
						}))
					_, largeLevels := sub.Unpack(
						sub.Have(
							"Beyond some threshold every level holds the copies of the attached list",
							"∃N:num. ∀n:num. N ≤ n ⇒ cone_level(window_field(S, z), Y, n)",
							By(copiesContext, Where(cone_context.ConeEventualLevel, "C", Y).Where("K", F).Where("ν", ν))),
						"N")
					sub.Take(sub.Term("N + k * l + 1"))
					admissible := sub.Have(
						"A level above the threshold and above k · l holds the copies",
						"cone_level(window_field(S, z), Y, N + k * l + 1) ∧ k * l < N + k * l + 1",
						ByArith(largeLevels.At(sub.Term("N + k * l + 1"))))
					admissibleParts := sub.Conjuncts(
						admissible,
						"The level holds the copies",
						"The level is above k · l")
					restrict := sub.Have(
						"At that level the weighted term of the cut block restricts to the truncated copies",
						"simultaneous_restriction(window_field(S, z), "+
							"    window_valuation(S, z), "+
							"    A, "+
							"    cone_assignments(T), "+
							"    «projected», "+
							"    λx:(num → num). "+
							"        cone_term(window_field(S, z), cone_truncate(window_field(S, z), N + k * l + 1, Y), x))",
						By(GroupPremises(admissibleParts[1], admissibleParts[0], uniform.At(sub.Term("N + k * l + 1")))))
					letters := sub.Conjuncts(
						GroupPremises(admissibleParts[0], transport.At(sub.Term("N + k * l + 1"))),
						"The arities agree",
						"The alphabets and sectors agree",
						"The labels of the terms and of the rear words do not depend on the assignment")
					sub.Show(
						"Collect the data at the chosen level",
						By(
							admissibleParts[0],
							letters[0],
							letters[1],
							letters[2],
							scalarField,
							finiteSites,
							subset,
							words[0],
							words[1],
							summands,
							restrict))
				}))
			L, cutData := a.Unpack(cut, "L")
			a.Take(L)
			transfer := a.Have(
				"The diagonal action on the sum of the weighted terms "+
					"is nonzero and restricts the sum of the truncated copies",
				"simultaneous_restriction(window_field(S, z), "+
					"    window_valuation(S, z), "+
					"    A, "+
					"    {0}, "+
					"    λi:num. site_act(field_ring(window_field(S, z)), J, Q, «diagonal», «summed»(«term»)), "+
					"    λi:num. "+
					"        «summed»(λx:(num → num). "+
					"                cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x))) ∧ "+
					"site_nonzero(field_ring(window_field(S, z)), "+
					"    site_act(field_ring(window_field(S, z)), J, Q, «diagonal», «summed»(«term»)))",
				By(
					cutData,
					At(
						BackedRestriction,
						F,
						ν,
						A,
						J,
						a.Term("cone_assignments(T)"),
						a.Term("«term»"),
						a.Term("λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x)"),
						a.Term("«rearWord»"),
						Q,
						ω)))
			sameDomain := a.Have(
				"The truncated copies have the assignments, the rear words and the rear reference of the cut block",
				"cone_assignments(cone_truncate(window_field(S, z), L, Y)) = cone_assignments(T) ∧ "+
					"cone_rear_word(cone_truncate(window_field(S, z), L, Y), r) = cone_rear_word(T, r) ∧ "+
					"cone_rear_reference(cone_truncate(window_field(S, z), L, Y), r) = cone_rear_reference(T, r)",
				By(cutData, At(cone_value.ConeSameVariables, T, a.Term("cone_truncate(window_field(S, z), L, Y)"))))
			a.Do(diagonalDef.Rw())
			equalAction := a.Have(
				"The diagonal action read through the decoded exponents is the diagonal action by the weights",
				"site_act(field_ring(window_field(S, z)), "+
					"    J, "+
					"    Q, "+
					"    λv:(num → real). λα β:(num → num). "+
					"        COND(α = β, "+
					"            monoid_pow(window_field(S, z).mul, "+
					"                window_field(S, z).one, "+
					"                γ(v), "+
					"                Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, α, i, c))), "+
					"            window_field(S, z).zero), "+
					"    cone_backed(window_field(S, z), T, r)) = "+
					"site_act(field_ring(window_field(S, z)), J, Q, «diagonal», cone_backed(window_field(S, z), T, r))",
				Derive(func(sub *Argument) {
					packed := sub.Have(
						"At an active site the decoded exponent of a label is its "+
							"packed exponent on the power leg of the input in the copy",
						Statement{
							Binders: "∀v:(num → real). ∀α:(num → num). ∀a c:num.",
							Hypotheses: []string{
								"v ∈ J",
								"α ∈ Q(v)",
								"a < 2 * k",
								"c < n",
							},
							Conclusion: "ψ(v, α, a, c) = " +
								"α(2 * num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, a, ι(v)) + 1, 0))",
						},
						Derive(func(leaf *Argument) {
							leaf.FixAs[Fun[Nat, Real]]("v")
							leaf.FixAs[Fun[Nat, Nat]]("α")
							leaf.FixAs[Nat]("a")
							leaf.FixAs[Nat]("c")
							indices := leaf.Conjuncts(
								leaf.Assume(),
								"The site is active",
								"The label is a label of the line",
								"The input is one of the 2k inputs",
								"The copy is one of the n copies")
							j, line := leaf.Unpack(leaf.Simplified(indices[0], Fwd(activeDef), Fwd(ConvActiveDef)), "j")
							lineParts := leaf.Conjuncts(
								line,
								"The line is active",
								"The site is the depth of the line")
							leaf.Show(
								"The decoding reads the packed label at the leg of the input on the line",
								ByArith(
									lineParts[0],
									lineParts[1],
									indices[1],
									indices[2],
									indices[3],
									decoding.At(j),
									index.At(j),
									index_placement.LabelUnpackDef))
						}))
					equalEntry := sub.Have(
						"At an active site the two diagonal multipliers agree on the labels of the line",
						Statement{
							Binders: "∀v:(num → real). ∀α β:(num → num).",
							Hypotheses: []string{
								"v ∈ J",
								"α ∈ Q(v)",
							},
							Conclusion: "COND(α = β, " +
								"    monoid_pow(window_field(S, z).mul, " +
								"        window_field(S, z).one, " +
								"        γ(v), " +
								"        Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, α, i, c))), " +
								"    window_field(S, z).zero) = " +
								"«diagonal»(v, α, β)",
						},
						Derive(func(leaf *Argument) {
							leaf.FixAs[Fun[Nat, Real]]("v")
							leaf.FixAs[Fun[Nat, Nat]]("α")
							leaf.FixAs[Fun[Nat, Nat]]("β")
							label := leaf.Conjuncts(
								leaf.Assume(),
								"The site is active",
								"The label is a label of the line")
							exponents := leaf.Have(
								"In each copy the decoded exponents of the label are its packed exponents",
								Statement{
									Binders:    "∀c i:num.",
									Hypotheses: []string{"c < n", "i < 2 * k"},
									Conclusion: "ψ(v, α, i, c) = " +
										"α(2 * num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0))",
								},
								By(label[0], label[1], packed))
							gains := leaf.Have(
								"In each copy the gain of the decoded exponents is the gain of the packed exponents",
								Statement{
									Binders:    "∀c:num.",
									Hypotheses: []string{"c < n"},
									Conclusion: "conv_gain(k, B, λi:num. ψ(v, α, i, c)) = " +
										"conv_gain(k, " +
										"    B, " +
										"    λi:num. α(2 * num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))",
								},
								Derive(func(gain *Argument) {
									gain.FixAs[Nat]("c")
									copy := gain.Assume()
									gain.Do(Simp(Fwd(ConvGainDef)))
									firstBlock := gain.Have(
										"The total degree of the first block agrees",
										"Σ_{i<k} ψ(v, α, i, c) = "+
											"Σ_{i<k} α(2 * num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0))",
										Derive(func(block *Argument) {
											terms := block.Have(
												"Each exponent of the first block is decoded",
												Statement{
													Binders:    "∀i:num.",
													Hypotheses: []string{"i < k"},
													Conclusion: "ψ(v, α, i, c) = " +
														"α(2 * num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0))",
												},
												ByArith(copy, exponents))
											block.Show(
												"Sum the decoded exponents",
												BySets(terms, nat_sum.Congruence))
										}))
									secondBlock := gain.Have(
										"The total degree of the second block agrees",
										"Σ_{i<k} ψ(v, α, k + i, c) = "+
											"Σ_{i<k} α(2 * num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, k + i, ι(v)) + 1, 0))",
										Derive(func(block *Argument) {
											terms := block.Have(
												"Each exponent of the second block is decoded",
												Statement{
													Binders:    "∀i:num.",
													Hypotheses: []string{"i < k"},
													Conclusion: "ψ(v, α, k + i, c) = " +
														"α(2 * num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, k + i, ι(v)) + 1, 0))",
												},
												ByArith(copy, exponents))
											block.Show(
												"Sum the decoded exponents",
												BySets(terms, nat_sum.Congruence))
										}))
									gain.Show(
										"The smaller total degree less the correction agrees",
										By(firstBlock, secondBlock))
								}))
							total := leaf.Have(
								"The total gain over the copies agrees",
								"Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, α, i, c)) = "+
									"Σ_{c<n} conv_gain(k, B, λi:num. α(2 * num_pair(c * conv_leg_count(k, s) + conv_leg(k, s, i, ι(v)) + 1, 0)))",
								BySets(gains, nat_sum.Congruence))
							leaf.Do(weightDef.Rw())
							leaf.Show(
								"The powers of the ratio agree",
								By(total))
						}))
					sub.Do(Simp(Fwd(window_penalty.SiteActDef)))
					products := sub.Have(
						"On a word with labels of the lines the products of the multipliers over the active sites agree",
						Statement{
							Binders:    "∀y u:((num → real) → num → num).",
							Hypotheses: []string{"∀v:(num → real). v ∈ J ⇒ y(v) ∈ Q(v)"},
							Conclusion: "module_sum(window_field(S, z).mul, " +
								"    window_field(S, z).one, " +
								"    J, " +
								"    λv:(num → real). " +
								"        COND(y(v) = u(v), " +
								"            monoid_pow(window_field(S, z).mul, " +
								"                window_field(S, z).one, " +
								"                γ(v), " +
								"                Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, y(v), i, c))), " +
								"            window_field(S, z).zero)) = " +
								"module_sum(window_field(S, z).mul, " +
								"    window_field(S, z).one, " +
								"    J, " +
								"    λv:(num → real). «diagonal»(v, y(v), u(v)))",
						},
						By(equalEntry, finite_sum.ModuleSumCongruence))
					entry := sub.Have(
						"On a word with labels of the lines the two actions have the same coefficient",
						Statement{
							Binders:    "∀y:((num → real) → num → num).",
							Hypotheses: []string{"∀v:(num → real). v ∈ J ⇒ y(v) ∈ Q(v)"},
							Conclusion: "module_sum(window_field(S, z).add, " +
								"    window_field(S, z).zero, " +
								"    indexed_functions(J, y, Q), " +
								"    λu:((num → real) → num → num). " +
								"        window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
								"                window_field(S, z).one, " +
								"                J, " +
								"                λv:(num → real). " +
								"                    COND(y(v) = u(v), " +
								"                        monoid_pow(window_field(S, z).mul, " +
								"                            window_field(S, z).one, " +
								"                            γ(v), " +
								"                            Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, y(v), i, c))), " +
								"                        window_field(S, z).zero)), " +
								"            cone_backed(window_field(S, z), T, r).coeff(u))) = " +
								"module_sum(window_field(S, z).add, " +
								"    window_field(S, z).zero, " +
								"    indexed_functions(J, y, Q), " +
								"    λu:((num → real) → num → num). " +
								"        window_field(S, z).mul(module_sum(window_field(S, z).mul, " +
								"                window_field(S, z).one, " +
								"                J, " +
								"                λv:(num → real). «diagonal»(v, y(v), u(v))), " +
								"            cone_backed(window_field(S, z), T, r).coeff(u)))",
						},
						Derive(func(leaf *Argument) {
							y := leaf.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
							onLabels := leaf.Assume()
							allowed := leaf.Have(
								"Each summand agrees",
								"∀u:((num → real) → num → num). "+
									"    window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
									"            window_field(S, z).one, "+
									"            J, "+
									"            λv:(num → real). "+
									"                COND(y(v) = u(v), "+
									"                    monoid_pow(window_field(S, z).mul, "+
									"                        window_field(S, z).one, "+
									"                        γ(v), "+
									"                        Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, y(v), i, c))), "+
									"                    window_field(S, z).zero)), "+
									"        cone_backed(window_field(S, z), T, r).coeff(u)) = "+
									"    window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
									"            window_field(S, z).one, "+
									"            J, "+
									"            λv:(num → real). «diagonal»(v, y(v), u(v))), "+
									"        cone_backed(window_field(S, z), T, r).coeff(u))",
								Derive(func(inner *Argument) {
									u := inner.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("u")
									inner.Show(
										"The products of the multipliers agree",
										By(products.At(y, u), onLabels))
								}))
							leaf.Show(
								"Sum the agreeing summands",
								By(
									allowed,
									At(
										finite_sum.ModuleSumCongruence,
										leaf.Term("window_field(S, z).add"),
										leaf.Term("window_field(S, z).zero"),
										leaf.Term("indexed_functions(J, y, Q)"),
										leaf.Term(
											"λu:((num → real) → num → num). "+
												"    window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
												"            window_field(S, z).one, "+
												"            J, "+
												"            λv:(num → real). "+
												"                COND(y(v) = u(v), "+
												"                    monoid_pow(window_field(S, z).mul, "+
												"                        window_field(S, z).one, "+
												"                        γ(v), "+
												"                        Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, y(v), i, c))), "+
												"                    window_field(S, z).zero)), "+
												"        cone_backed(window_field(S, z), T, r).coeff(u))"),
										leaf.Term(
											"λu:((num → real) → num → num). "+
												"    window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
												"            window_field(S, z).one, "+
												"            J, "+
												"            λv:(num → real). «diagonal»(v, y(v), u(v))), "+
												"        cone_backed(window_field(S, z), T, r).coeff(u))"))))
						}))
					allEntries := sub.Have(
						"On every word the two actions have the same coefficient",
						"∀y:((num → real) → num → num). "+
							"    COND((∀v:(num → real). v ∈ J ⇒ y(v) ∈ Q(v)), "+
							"        module_sum(window_field(S, z).add, "+
							"            window_field(S, z).zero, "+
							"            indexed_functions(J, y, Q), "+
							"            λu:((num → real) → num → num). "+
							"                window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
							"                        window_field(S, z).one, "+
							"                        J, "+
							"                        λv:(num → real). "+
							"                            COND(y(v) = u(v), "+
							"                                monoid_pow(window_field(S, z).mul, "+
							"                                    window_field(S, z).one, "+
							"                                    γ(v), "+
							"                                    Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, y(v), i, c))), "+
							"                                window_field(S, z).zero)), "+
							"                    cone_backed(window_field(S, z), T, r).coeff(u))), "+
							"        window_field(S, z).zero) = "+
							"    COND((∀v:(num → real). v ∈ J ⇒ y(v) ∈ Q(v)), "+
							"        module_sum(window_field(S, z).add, "+
							"            window_field(S, z).zero, "+
							"            indexed_functions(J, y, Q), "+
							"            λu:((num → real) → num → num). "+
							"                window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
							"                        window_field(S, z).one, "+
							"                        J, "+
							"                        λv:(num → real). «diagonal»(v, y(v), u(v))), "+
							"                    cone_backed(window_field(S, z), T, r).coeff(u))), "+
							"        window_field(S, z).zero)",
						Derive(func(leaf *Argument) {
							y := leaf.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
							leaf.Cases(leaf.TermAs[Bool]("∀v:(num → real). v ∈ J ⇒ y(v) ∈ Q(v)"))
							leaf.When(
								"On a word with labels of the lines the sums agree",
								func(inner *Argument, onLabels Fact) {
									inner.Show(
										"Read the agreeing sums",
										By(entry.At(y), onLabels))
								})
							leaf.Otherwise(
								"Off the labels of the lines both coefficients are zero",
								func(inner *Argument, offLabels Fact) {
									inner.Show(
										"Both conditionals take their second branch",
										By(offLabels))
								})
						}))
					coefficients := sub.Have(
						"The two coefficient functions agree",
						"(λy:((num → real) → num → num). "+
							"    COND((∀v:(num → real). v ∈ J ⇒ y(v) ∈ Q(v)), "+
							"        module_sum(window_field(S, z).add, "+
							"            window_field(S, z).zero, "+
							"            indexed_functions(J, y, Q), "+
							"            λu:((num → real) → num → num). "+
							"                window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
							"                        window_field(S, z).one, "+
							"                        J, "+
							"                        λv:(num → real). "+
							"                            COND(y(v) = u(v), "+
							"                                monoid_pow(window_field(S, z).mul, "+
							"                                    window_field(S, z).one, "+
							"                                    γ(v), "+
							"                                    Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, y(v), i, c))), "+
							"                                window_field(S, z).zero)), "+
							"                    cone_backed(window_field(S, z), T, r).coeff(u))), "+
							"        window_field(S, z).zero)) = "+
							"(λy:((num → real) → num → num). "+
							"    COND((∀v:(num → real). v ∈ J ⇒ y(v) ∈ Q(v)), "+
							"        module_sum(window_field(S, z).add, "+
							"            window_field(S, z).zero, "+
							"            indexed_functions(J, y, Q), "+
							"            λu:((num → real) → num → num). "+
							"                window_field(S, z).mul(module_sum(window_field(S, z).mul, "+
							"                        window_field(S, z).one, "+
							"                        J, "+
							"                        λv:(num → real). «diagonal»(v, y(v), u(v))), "+
							"                    cone_backed(window_field(S, z), T, r).coeff(u))), "+
							"        window_field(S, z).zero))",
						By(allEntries))
					sub.Show(
						"Tensors with the same labels and the same coefficients are equal",
						By(coefficients))
				}))
			target := a.Have(
				"The backed tensor of the cut block is the sum of its terms against the rear words",
				"cone_backed(window_field(S, z), T, r) = «summed»(«term»)",
				By(At(cone_value.ConeBackedDef, F, T, r)))
			source := a.Have(
				"The backed tensor of the truncated copies is the sum of their terms against the same rear words",
				"cone_backed(window_field(S, z), cone_truncate(window_field(S, z), L, Y), r) = "+
					"«summed»( "+
					"    λx:(num → num). cone_term(window_field(S, z), cone_truncate(window_field(S, z), L, Y), x))",
				By(
					sameDomain,
					At(cone_value.ConeBackedDef, F, a.Term("cone_truncate(window_field(S, z), L, Y)"), r)))
			a.Show(
				"The level holds the copies, and the two backed tensors are the two sums",
				By(target, source, equalAction, sameDomain, cutData, transfer))
		})
	}),
})}
