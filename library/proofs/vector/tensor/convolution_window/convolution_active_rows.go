package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/weak_compositions"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// A positive spacing separates every active depth from the origin and
// from all other active depths.
var DistinctDepths = distinctDepthsThm{family.Add(registry.ProofEntry{
	Name: "DistinctDepths",
	Key:  "prop_dc7dea804ea41124",
	Build: family.Theorem(Statement{
		Binders:    "∀g:real.",
		Hypotheses: []string{"&0 < g"},
		Conclusion: "(∀i:num. depth_site(&(i + 1) * g) ≠ depth_site(&0)) ∧ " +
			"(∀i j:num. depth_site(&(i + 1) * g) = depth_site(&(j + 1) * g) ⇒ i = j)",
	}, func(arg *Argument, g *Expr[Real], positive Fact) {
		arg.Do(SplitConj(Case(
			"Each positive depth gives a nonzero site",
			Derive(func(arg *Argument) {
				arg.Fix("i")
				distinct := arg.Have(
					"The radial coordinate differs from the one at the origin",
					"depth_site(&(i + 1) * g)(1) ≠ depth_site(&0)(1)",
					Derive(func(arg *Argument) {
						arg.Do(Simp(Fwd(plane_sector.DepthSiteDef)))
						arg.Do(ByArith(positive))
					}))
				arg.Do(By(distinct))
			})), Case(
			"The sites recover their indices",
			Derive(func(arg *Argument) {
				arg.Fix("i")
				arg.Fix("j")
				same := arg.Assume()
				slopes := arg.Have(
					"Equality of sites forces equality of the positive multiples",
					"&(i + 1) * g = &(j + 1) * g",
					Derive(func(arg *Argument) {
						coordinate := arg.Have(
							"Compare the two radial coordinates",
							"depth_site(&(i + 1) * g)(1) = depth_site(&(j + 1) * g)(1)",
							By(same, positive))
						simplified := arg.Simplified(coordinate, Fwd(plane_sector.DepthSiteDef))
						arg.Do(By(same, simplified, positive))
					}))
				arg.Do(ByArith(same, slopes, positive))
			}))))
	}),
})}

// Removing the offset and dividing by three unpacks the middle
// coordinate of a slot. Divide once more to read its row and column.
var SlotIndex = slotIndexThm{family.Add(registry.ProofEntry{
	Name: "SlotIndex",
	Key:  "prop_c3bf554566cc5d59",
	Build: family.Theorem(Statement{
		Binders:    "∀d n m a t:num.",
		Hypotheses: []string{"a < n ∧ t < m"},
		Conclusion: "d ≤ d + 3 * (a * m + t) + 1 ∧ " +
			"d + 3 * (a * m + t) + 1 < d + 3 * (n * m) ∧ " +
			"rem(d + 3 * (a * m + t) + 1 - d, 3) = 1 ∧ " +
			"rem(div(d + 3 * (a * m + t) + 1 - d, 3), m) = t ∧ " +
			"div(div(d + 3 * (a * m + t) + 1 - d, 3), m) = a",
	}, func(arg *Argument, d, n, m, a, t *Expr[Nat], indices Fact) {
		offset := arg.Have(
			"Removing the initial block leaves one plus three times the flattened index",
			"d + 3 * (a * m + t) + 1 - d = (a * m + t) * 3 + 1",
			ByArith(indices))
		position := arg.Have(
			"Divide by three to recover that index and its position within the slot",
			"div(d + 3 * (a * m + t) + 1 - d, 3) = a * m + t ∧ rem(d + 3 * (a * m + t) + 1 - d, 3) = 1",
			ByArith(
				offset,
				indices,
				At(
					nat_div_mod.DivModUniq,
					arg.Term("d + 3 * (a * m + t) + 1 - d"),
					arg.Term("3"),
					arg.Term("a * m + t"),
					arg.Term("1"))))
		address := arg.Have(
			"Division by the row length recovers both coordinates",
			"rem(a * m + t, m) = t ∧ div(a * m + t, m) = a",
			By(offset, indices, position, At(nat_div_mod.DivModUniq, arg.Term("a * m + t"), m, a, t)))
		upper := arg.Have(
			"The next row starts within the allocated block",
			"(a + 1) * m ≤ n * m",
			ByArith(offset, indices, position, address))
		arg.Do(ByArith(upper, offset, indices, position, address))
	}),
})}

// ActiveRows — the row substitution at the depth of an active
// line of a block: a word y of the stage tensor after the line has, at the
// origin, the exponents of the input queries of the line, an exponent q of
// the residual table; the letters c are the lifted inputs and the letters w
// the output multiplier times the convolution coefficients of the lifts; and
// β, the origin factor times the factors of the other lines, is the common
// scalar. The coefficient of y is β times the power of the correction ratio
// at the gain of the powers of the line times the column of power query
// entries of the lifted inputs at (powers, q), and the coefficient of the
// stage before the line at y relabelled by the packing of a residual
// exponent h and a word ζ of the row is β times the monomials of ζ at the
// convolution letters and the scaled inputs times the column of entries of
// the ratio-scaled input multiplier at (h, q). It is the row data the power
// restriction at the depth of the line reads.
var ActiveRows = activeRowsThm{family.Add(registry.ProofEntry{
	Name: "ActiveRows",
	Key:  "prop_9fdd1a6985109b86",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀k s:num. " +
			"∀g:real. " +
			"∀B l:num. " +
			"∀A:set(num → real). " +
			"∀V:cone_context(rational_function(complex)). " +
			"∀γ:((num → real) → rational_function(complex)). " +
			"∀Lz:set(num → num). " +
			"∀Yz Xz:((num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀originPart:((num → num) → (num → num) → rational_function(complex)). " +
			"∀Fa Fz Fx:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
			"∀Fc:(num → (num → num) → ((num → real) → num → num) → num → rational_function(complex)). " +
			"∀Dg:(num → (num → num) → site_tensor(rational_function(complex), num → real)). " +
			"∀t:num. " +
			"∀HP LP:set(num → num). " +
			"∀PP:((num → num) → num → num). " +
			"∀Φp:((num → num) → (num → num) → prod(num → num, num → num) → num → num). " +
			"∀e:(num → num). " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{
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
			"t < s",
			"HP = {q:num → num | fun_support(0, q) ⊆ {a:num | a < 2 * k} ∧ (∀a:num. a < 2 * k ⇒ q(a) < l)}",
			"PP = λp:(num → num). λi:num. COND(i < 2 * k, p(num_pair(conv_leg(k, s, i, t) + 1, 0)), 0)",
			"Φp = " +
				"λv:(num → num). λh:(num → num). λr:prod(num → num, num → num). " +
				"    label_pack(λi:num. " +
				"            number_label(COND(i < 2 * k, " +
				"                    0, " +
				"                    COND(i < conv_leg_count(k, s), " +
				"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, " +
				"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), " +
				"                            0), " +
				"                        COND(i < «auxiliaryStart», " +
				"                            COND(rem(i - conv_leg_count(k, s), 3) = 1 ∧ " +
				"                                rem(div(i - conv_leg_count(k, s), 3), s) = t, " +
				"                                fst(r)(div(div(i - conv_leg_count(k, s), 3), s)), " +
				"                                0), " +
				"                            COND(i < «auxiliaryStart» + 3 * (2 * k * s), " +
				"                                COND(rem(i - «auxiliaryStart», 3) = 1 ∧ " +
				"                                    rem(div(i - «auxiliaryStart», 3), s) = t, " +
				"                                    h(div(div(i - «auxiliaryStart», 3), s)), " +
				"                                    0), " +
				"                                0))))))",
			"0 < k",
			"&0 < g",
			"depth_site(&0) ∈ A",
			"conv_depth(g, t) ∈ A",
			"field_on(window_field(S, z))",
			"U(t, z) ∈ window_field(S, z).carrier",
			"U(t, z) ≠ window_field(S, z).zero",
			"W(t, z) ∈ window_field(S, z).carrier",
			"«ratio» = " +
				"window_field(S, z).mul(window_field(S, z).mul(W(t, z), window_field(S, z).inv(U(t, z))), " +
				"    window_field(S, z).inv(U(t, z)))",
			"∀u:(num → num). u ∈ cone_assignments(V) ⇒ Xz(u).labels(depth_site(&0)) = Lz",
			"∀u:(num → num). " +
				"    u ∈ cone_assignments(V) ⇒ " +
				"    S.modulus(z) ∈ window_field(S, z).carrier ∧ " +
				"    (∀i:num. i < 2 * k ⇒ S.lift(z, u(i)) ∈ window_field(S, z).carrier)",
			"∀u:(num → num). " +
				"    u ∈ Lz ⇒ " +
				"    ∀i:num. " +
				"        2 * k ≤ i ∧ i < conv_leg_count(k, s) ⇒ " +
				"        (rem(i - 2 * k, 3) = 0 ⇒ u(num_pair(i, 0)) ∈ S.ring(z).carrier) ∧ " +
				"        (rem(i - 2 * k, 3) = 2 ⇒ u(num_pair(i, 0)) < l) ∧ " +
				"        (rem(i - 2 * k, 3) = 1 ⇒ u(num_pair(i, 0)) = 0)",
			"∀u:(num → num). " +
				"    u ∈ cone_assignments(V) ⇒ " +
				"    site_tensor_on(field_ring(window_field(S, z)), A, Dg(suc(t), u)) ∧ " +
				"    site_tensor_on(field_ring(window_field(S, z)), A, Dg(t, u)) ∧ " +
				"    (∀τ:(num → real). " +
				"        Dg(suc(t), u).labels(τ) = COND(τ = conv_depth(g, t), LP, Dg(t, u).labels(τ)))",
			"∀u v h:(num → num). ∀ζ:prod(num → num, num → num). " +
				"    u ∈ cone_assignments(V) ∧ v ∈ LP ∧ h ∈ HP ∧ ζ ∈ conv_words(k, B, PP(v), h) ⇒ " +
				"    Φp(v, h, ζ) ∈ Dg(t, u).labels(conv_depth(g, t))",
			"∀u:num. ∀x:(num → num). " +
				"    x ∈ cone_assignments(V) ⇒ " +
				"    site_tensor_on(field_ring(window_field(S, z)), A, Dg(u, x)) ∧ " +
				"    Dg(u, x).labels = «stageLabels»(u, x) ∧ " +
				"    (∀w:((num → real) → num → num). " +
				"        w ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(u, x).labels) ⇒ " +
				"        Dg(u, x).coeff(w) = «stageCoeff»(u, x, w)) ∧ " +
				"    (∀w:((num → real) → num → num). " +
				"        originPart(x, w(depth_site(&0))) ∈ window_field(S, z).carrier ∧ " +
				"        (∀j:num. j < s + 1 ⇒ Fc(u, x, w, j) ∈ window_field(S, z).carrier))",
			"e ∈ cone_assignments(V)",
			"y ∈ indexed_functions(A, λτ:(num → real). λr:num. 0, Dg(suc(t), e).labels)",
		},
		Conclusion: "∃q:(num → num). " +
			"∃c w:(num → rational_function(complex)). " +
			"∃β:rational_function(complex). " +
			"    q ∈ HP ∧ " +
			"    β ∈ window_field(S, z).carrier ∧ " +
			"    (∀i:num. i < 2 * k ⇒ c(i) ∈ window_field(S, z).carrier) ∧ " +
			"    (∀j:num. " +
			"        j < 2 * k - 1 ⇒ " +
			"        w(j) = " +
			"        window_field(S, z).mul(module_sum(window_field(S, z).add, " +
			"                window_field(S, z).zero, " +
			"                conv_diag(k, j), " +
			"                λi:num. " +
			"                    window_field(S, z).mul(window_field(S, z).mul(U(t, z), c(i)), " +
			"                        window_field(S, z).mul(U(t, z), c(k + (j - i))))), " +
			"            «ratio»)) ∧ " +
			"    Dg(suc(t), e).coeff(y) = " +
			"    window_field(S, z).mul(β, " +
			"        window_field(S, z).mul(monoid_pow(window_field(S, z).mul, " +
			"                window_field(S, z).one, " +
			"                «ratio», " +
			"                conv_gain(k, B, «powers»)), " +
			"            module_sum(window_field(S, z).mul, " +
			"                window_field(S, z).one, " +
			"                {i:num | i < 2 * k}, " +
			"                λi:num. " +
			"                    power_query_entry(window_field(S, z), " +
			"                        U(t, z), " +
			"                        S.modulus(z), " +
			"                        c(i), " +
			"                        «powers»(i), " +
			"                        q(i))))) ∧ " +
			"    (∀h:(num → num). ∀ζ:prod(num → num, num → num). " +
			"        h ∈ HP ∧ (∀i:num. i < 2 * k ⇒ h(i) ≤ «powers»(i)) ∧ ζ ∈ conv_words(k, B, «powers», h) ⇒ " +
			"        Dg(t, e).coeff( " +
			"            λτ:(num → real). COND(τ = conv_depth(g, t), Φp(y(conv_depth(g, t)), h, ζ), y(τ))) = " +
			"        window_field(S, z).mul(β, " +
			"            window_field(S, z).mul(window_field(S, z).mul( " +
			"                    monomial_eval(field_ring(window_field(S, z)), w, fst(ζ)), " +
			"                    monomial_eval(field_ring(window_field(S, z)), " +
			"                        λi:num. window_field(S, z).mul(U(t, z), c(i)), " +
			"                        snd(ζ))), " +
			"                module_sum(window_field(S, z).mul, " +
			"                    window_field(S, z).one, " +
			"                    {i:num | i < 2 * k}, " +
			"                    λi:num. " +
			"                        power_query_entry(window_field(S, z), " +
			"                            window_field(S, z).mul(U(t, z), «ratio»), " +
			"                            S.modulus(z), " +
			"                            window_field(S, z).zero, " +
			"                            h(i), " +
			"                            q(i))))))",
		Abbrev: Abbrev{
			// The correction ratio at the depth of the line.
			{Name: "ratio", Text: "γ(conv_depth(g, t))"},
			// The powers of the input queries of the line read off the word y.
			{Name: "powers", Text: "PP(y(conv_depth(g, t)))"},
			// The first leg of the auxiliary power queries of the attached list.
			{Name: "auxiliaryStart", Text: "conv_leg_count(k, s) + 3 * conv_output_count(k, s)"},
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
	}, func(ctx *Script, headline string) *GoalStackNode {
		factor := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀s t:num. " +
				"∀a:rational_function(complex). " +
				"∀f d:(num → rational_function(complex)).",
			Hypotheses: []string{
				"field_on(K)",
				"t < s",
				"a ∈ K.carrier",
				"∀j:num. j < s + 1 ⇒ f(j) ∈ K.carrier",
				"∀j:num. j < s + 1 ∧ j ≠ t ⇒ f(j) = d(j)",
			},
			Conclusion: "K.mul(a, module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, d)) ∈ K.carrier ∧ " +
				"K.mul(a, module_sum(K.mul, K.one, {j:num | j < s + 1}, f)) = " +
				"K.mul(K.mul(a, module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, d)), f(t))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[blockScalar]],
			s, t *Expr[Nat],
			a *Expr[blockScalar],
			f, d *Arrow[Nat, blockScalar],
			fieldOn, active, unit, values, agree Fact,
		) {
			indices := arg.Have(
				"The active position belongs to the finite product",
				"finite({j:num | j < s + 1}) ∧ t ∈ {j:num | j < s + 1}",
				Derive(func(arg *Argument) {
					included := arg.Have(
						"It lies in the guarded range",
						"t < s + 1",
						ByArith(active))
					arg.Do(BySets(included, num_segment.FiniteBelowStrict))
				}))
			entries := arg.Have(
				"Each included factor lies in the field",
				"∀j:num. j ∈ {j:num | j < s + 1} ⇒ f(j) ∈ K.carrier",
				BySets(values))
			remove := arg.Have(
				"Deleting the active position keeps exactly the other factors",
				"delete({j:num | j < s + 1}, t) = {j:num | j < s + 1 ∧ j ≠ t}",
				BySets())
			subset := arg.Have(
				"These positions lie in the original range",
				"{j:num | j < s + 1 ∧ j ≠ t} ⊆ {j:num | j < s + 1}",
				BySets())
			remaining := arg.Have(
				"The remaining product is finite with factors in the field",
				"finite({j:num | j < s + 1 ∧ j ≠ t}) ∧ "+
					"(∀j:num. j ∈ {j:num | j < s + 1 ∧ j ≠ t} ⇒ f(j) ∈ K.carrier)",
				BySets(indices, entries, subset, finite_set.FiniteSubset))
			value := arg.Have(
				"Its value lies in the field",
				"module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, f) ∈ K.carrier",
				By(
					remaining,
					At(
						Read(finite_sum.ModuleSumIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
						arg.Term("{j:num | j < s + 1 ∧ j ≠ t}"),
						f)))
			split := arg.Have(
				"Separate the active factor",
				"f(t) ∈ K.carrier ∧ "+
					"module_sum(K.mul, K.one, {j:num | j < s + 1}, f) = "+
					"K.mul(f(t), module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, f))",
				By(
					indices,
					remove,
					entries,
					At(
						Read(finite_sum.ModuleSumDelete, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
						arg.Term("{j:num | j < s + 1}"),
						t,
						f)))
			unchanged := arg.Have(
				"The remaining product agrees with the reference product",
				"module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, f) = "+
					"module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, d)",
				BySets(
					agree,
					At(
						finite_sum.ModuleSumCongruence,
						arg.Term("K.mul"),
						arg.Term("K.one"),
						arg.Term("{j:num | j < s + 1 ∧ j ≠ t}"),
						f,
						d)))
			arg.Do(By(
				unit,
				split,
				unchanged,
				value,
				At(
					Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)),
					a,
					arg.Term("module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, f)")),
				At(
					Read(comm_monoid.AssocOn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
					a,
					arg.Term("module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, f)"),
					arg.Term("f(t)")),
				At(
					Read(comm_ring.MulCommOn, Read(field.RingOn, fieldOn)),
					arg.Term("f(t)"),
					arg.Term("module_sum(K.mul, K.one, {j:num | j < s + 1 ∧ j ≠ t}, f)"))))
		})
		shift := ctx.Lemma(Statement{
			Binders: "∀A:set(num → real). " +
				"∀s:(num → real). " +
				"∀P Q:((num → real) → set(num → num)). " +
				"∀L:set(num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀b:(num → num).",
			Hypotheses: []string{
				"s ∈ A",
				"y ∈ indexed_functions(A, λs:(num → real). λk:num. 0, P)",
				"∀a:(num → real). P(a) = COND(a = s, L, Q(a))",
				"b ∈ Q(s)",
			},
			Conclusion: "(λv:(num → real). COND(v = s, b, y(v))) ∈ " +
				"indexed_functions(A, λs:(num → real). λk:num. 0, Q)",
		}, func(
			arg *Argument,
			A *Expr[Set[Fun[Nat, Real]]],
			s *Arrow[Nat, Real],
			P, Q *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
			L *Expr[Set[Fun[Nat, Nat]]],
			y *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
			b *Arrow[Nat, Nat],
			site, current, labels, replacement Fact,
		) {
			conditions := arg.Have(
				"Read the allowed labels and the default outside the index set",
				"(∀a:(num → real). a ∈ A ⇒ y(a) ∈ P(a)) ∧ (∀a:(num → real). a ∉ A ⇒ y(a) = λk:num. 0)",
				BySets(
					current,
					At(indexed_functions.IndexedFunctionsDef, A, arg.Term("λs:(num → real). λk:num. 0"), P)))
			currentData := arg.Conjuncts(
				conditions,
				"Every site has an allowed label",
				"The assignment is the default outside the sites")
			inside := arg.Have(
				"The new label is allowed at every site",
				"∀a:(num → real). a ∈ A ⇒ (λv:(num → real). COND(v = s, b, y(v)))(a) ∈ Q(a)",
				Derive(func(arg *Argument) {
					arg.Fix("a")
					member := arg.Assume()
					arg.Cases(arg.Term("a = s"))
					arg.When(
						"Use the replacement at the selected site",
						func(arg *Argument, holds Fact) {
							arg.Do(By(Normalized, holds, replacement))
						})
					arg.Otherwise(
						"Retain the previous label at every other site",
						func(arg *Argument, fails Fact) {
							arg.Do(By(Normalized, fails, member, currentData[0], labels))
						})
				}))
			outside := arg.Have(
				"Changing this site preserves the default elsewhere",
				"∀a:(num → real). a ∉ A ⇒ (λv:(num → real). COND(v = s, b, y(v)))(a) = λk:num. 0",
				Derive(func(arg *Argument) {
					arg.Fix("a")
					absent := arg.Assume()
					arg.Do(By(absent, site, currentData[1]))
				}))
			arg.Do(BySets(
				inside,
				outside,
				At(indexed_functions.IndexedFunctionsDef, A, arg.Term("λs:(num → real). λk:num. 0"), Q)))
		})
		decode := ctx.Lemma(Statement{
			Binders:    "∀k s t:num. ∀h:(num → num). ∀r:prod(num → num, num → num).",
			Hypotheses: []string{"t < s"},
			Conclusion: "(∀a:num. " +
				"    a < 2 * k ⇒ " +
				"    label_pack(λi:num. " +
				"            number_label(COND(i < 2 * k, " +
				"                    0, " +
				"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
				"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, " +
				"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), " +
				"                            0), " +
				"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), " +
				"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ " +
				"                                rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, " +
				"                                fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), " +
				"                                0), " +
				"                            COND(i < " +
				"                                2 * k + " +
				"                                3 * (2 * k * (s + 1)) + " +
				"                                3 * ((2 * k - 1) * s) + " +
				"                                3 * (2 * k * s), " +
				"                                COND(rem(i - " +
				"                                        (2 * k + " +
				"                                            3 * (2 * k * (s + 1)) + " +
				"                                            3 * ((2 * k - 1) * s)), " +
				"                                        3) = " +
				"                                    1 ∧ " +
				"                                    rem(div(i - " +
				"                                            (2 * k + " +
				"                                                3 * (2 * k * (s + 1)) + " +
				"                                                3 * ((2 * k - 1) * s)), " +
				"                                            3), " +
				"                                        s) = " +
				"                                    t, " +
				"                                    h(div(div(i - " +
				"                                                (2 * k + " +
				"                                                    3 * (2 * k * (s + 1)) + " +
				"                                                    3 * ((2 * k - 1) * s)), " +
				"                                                3), " +
				"                                            s)), " +
				"                                    0), " +
				"                                0))))), " +
				"        num_pair(2 * k + 3 * (a * (s + 1) + t) + 1, 0)) = " +
				"    snd(r)(a)) ∧ " +
				"(∀a:num. " +
				"    a < 2 * k - 1 ⇒ " +
				"    label_pack(λi:num. " +
				"            number_label(COND(i < 2 * k, " +
				"                    0, " +
				"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
				"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, " +
				"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), " +
				"                            0), " +
				"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), " +
				"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ " +
				"                                rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, " +
				"                                fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), " +
				"                                0), " +
				"                            COND(i < " +
				"                                2 * k + " +
				"                                3 * (2 * k * (s + 1)) + " +
				"                                3 * ((2 * k - 1) * s) + " +
				"                                3 * (2 * k * s), " +
				"                                COND(rem(i - " +
				"                                        (2 * k + " +
				"                                            3 * (2 * k * (s + 1)) + " +
				"                                            3 * ((2 * k - 1) * s)), " +
				"                                        3) = " +
				"                                    1 ∧ " +
				"                                    rem(div(i - " +
				"                                            (2 * k + " +
				"                                                3 * (2 * k * (s + 1)) + " +
				"                                                3 * ((2 * k - 1) * s)), " +
				"                                            3), " +
				"                                        s) = " +
				"                                    t, " +
				"                                    h(div(div(i - " +
				"                                                (2 * k + " +
				"                                                    3 * (2 * k * (s + 1)) + " +
				"                                                    3 * ((2 * k - 1) * s)), " +
				"                                                3), " +
				"                                            s)), " +
				"                                    0), " +
				"                                0))))), " +
				"        num_pair(2 * k + 3 * (2 * k * (s + 1)) + 3 * (a * s + t) + 1, 0)) = " +
				"    fst(r)(a)) ∧ " +
				"(∀a:num. " +
				"    a < 2 * k ⇒ " +
				"    label_pack(λi:num. " +
				"            number_label(COND(i < 2 * k, " +
				"                    0, " +
				"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
				"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, " +
				"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), " +
				"                            0), " +
				"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), " +
				"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ " +
				"                                rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, " +
				"                                fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), " +
				"                                0), " +
				"                            COND(i < " +
				"                                2 * k + " +
				"                                3 * (2 * k * (s + 1)) + " +
				"                                3 * ((2 * k - 1) * s) + " +
				"                                3 * (2 * k * s), " +
				"                                COND(rem(i - " +
				"                                        (2 * k + " +
				"                                            3 * (2 * k * (s + 1)) + " +
				"                                            3 * ((2 * k - 1) * s)), " +
				"                                        3) = " +
				"                                    1 ∧ " +
				"                                    rem(div(i - " +
				"                                            (2 * k + " +
				"                                                3 * (2 * k * (s + 1)) + " +
				"                                                3 * ((2 * k - 1) * s)), " +
				"                                            3), " +
				"                                        s) = " +
				"                                    t, " +
				"                                    h(div(div(i - " +
				"                                                (2 * k + " +
				"                                                    3 * (2 * k * (s + 1)) + " +
				"                                                    3 * ((2 * k - 1) * s)), " +
				"                                                3), " +
				"                                            s)), " +
				"                                    0), " +
				"                                0))))), " +
				"        num_pair(2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (a * s + t) + 1, " +
				"            0)) = " +
				"    h(a))",
		}, func(
			arg *Argument,
			k, s, t *Expr[Nat],
			h *Arrow[Nat, Nat],
			r *Expr[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]],
			active Fact,
		) {
			arg.Do(SplitConj(Case(
				"Decode both multiplier blocks",
				Derive(func(arg *Argument) {
					arg.Do(SplitConj(Case(
						"Recover the input labels",
						Derive(func(arg *Argument) {
							arg.Fix("a")
							input := arg.Assume()
							guarded := arg.Have(
								"The active position lies in the guarded range",
								"t < s + 1",
								ByArith(input, active))
							inputSlot := arg.Simplified(GroupPremises(
								input,
								guarded,
								At(
									SlotIndex, arg.Term("2 * k"), arg.Term("2 * k"), arg.Term("s + 1"), arg.Term("a"), t)))
							identify := arg.Have(
								"Read the second label of the selected input pair",
								"(λi:num. "+
									"    COND(i < 2 * k, "+
									"        0, "+
									"        COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
									"            COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
									"                snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
									"                0), "+
									"            COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
									"                COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
									"                    rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
									"                    fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
									"                    0), "+
									"                COND(i < "+
									"                    2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (2 * k * s), "+
									"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3) = "+
									"                        1 ∧ "+
									"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
									"                                3), "+
									"                            s) = "+
									"                        t, "+
									"                        h(div(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
									"                                    3), "+
									"                                s)), "+
									"                        0), "+
									"                    0)))))(2 * k + 3 * (a * (s + 1) + t) + 1) = "+
									"snd(r)(a)",
								ByArith(input, active, guarded, inputSlot))
							arg.Do(By(
								input,
								active,
								guarded,
								identify,
								inputSlot,
								At(
									index_placement.LabelPackEval,
									arg.Term(
										"λi:num. "+
											"    number_label(COND(i < 2 * k, "+
											"            0, "+
											"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
											"                COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
											"                    snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
											"                    0), "+
											"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
											"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
											"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
											"                        fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
											"                        0), "+
											"                    COND(i < "+
											"                        2 * k + "+
											"                        3 * (2 * k * (s + 1)) + "+
											"                        3 * ((2 * k - 1) * s) + "+
											"                        3 * (2 * k * s), "+
											"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
											"                                3) = "+
											"                            1 ∧ "+
											"                            rem(div(i - "+
											"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
											"                                    3), "+
											"                                s) = "+
											"                            t, "+
											"                            h(div(div(i - "+
											"                                        (2 * k + "+
											"                                            3 * (2 * k * (s + 1)) + "+
											"                                            3 * ((2 * k - 1) * s)), "+
											"                                        3), "+
											"                                    s)), "+
											"                            0), "+
											"                        0)))))"),
									arg.Term("2 * k + 3 * (a * (s + 1) + t) + 1"),
									arg.Term("0")),
								At(site_tensor.NumberLabelDef, arg.Term("snd(r)(a)"), arg.Term("0"))))
						})), Case(
						"Recover the convolution labels",
						Derive(func(arg *Argument) {
							arg.Fix("a")
							output := arg.Assume()
							outputSlot := arg.Simplified(GroupPremises(
								output,
								active,
								At(
									SlotIndex,
									arg.Term("2 * k + 3 * (2 * k * (s + 1))"),
									arg.Term("2 * k - 1"),
									s,
									arg.Term("a"),
									t)))
							identify := arg.Have(
								"Read the first label of the convolution pair",
								"(λi:num. "+
									"    COND(i < 2 * k, "+
									"        0, "+
									"        COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
									"            COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
									"                snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
									"                0), "+
									"            COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
									"                COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
									"                    rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
									"                    fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
									"                    0), "+
									"                COND(i < "+
									"                    2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (2 * k * s), "+
									"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3) = "+
									"                        1 ∧ "+
									"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
									"                                3), "+
									"                            s) = "+
									"                        t, "+
									"                        h(div(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
									"                                    3), "+
									"                                s)), "+
									"                        0), "+
									"                    0)))))(2 * k + 3 * (2 * k * (s + 1)) + 3 * (a * s + t) + 1) = "+
									"fst(r)(a)",
								ByArith(output, active, outputSlot))
							arg.Do(By(
								output,
								active,
								identify,
								outputSlot,
								At(
									index_placement.LabelPackEval,
									arg.Term(
										"λi:num. "+
											"    number_label(COND(i < 2 * k, "+
											"            0, "+
											"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
											"                COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
											"                    snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
											"                    0), "+
											"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
											"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
											"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
											"                        fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
											"                        0), "+
											"                    COND(i < "+
											"                        2 * k + "+
											"                        3 * (2 * k * (s + 1)) + "+
											"                        3 * ((2 * k - 1) * s) + "+
											"                        3 * (2 * k * s), "+
											"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
											"                                3) = "+
											"                            1 ∧ "+
											"                            rem(div(i - "+
											"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
											"                                    3), "+
											"                                s) = "+
											"                            t, "+
											"                            h(div(div(i - "+
											"                                        (2 * k + "+
											"                                            3 * (2 * k * (s + 1)) + "+
											"                                            3 * ((2 * k - 1) * s)), "+
											"                                        3), "+
											"                                    s)), "+
											"                            0), "+
											"                        0)))))"),
									arg.Term("2 * k + 3 * (2 * k * (s + 1)) + 3 * (a * s + t) + 1"),
									arg.Term("0")),
								At(site_tensor.NumberLabelDef, arg.Term("fst(r)(a)"), arg.Term("0"))))
						}))))
				})), Case(
				"Read the selected exponent",
				Derive(func(arg *Argument) {
					arg.Fix("a")
					input := arg.Assume()
					secondSlot := arg.Simplified(GroupPremises(
						input,
						active,
						At(
							SlotIndex,
							arg.Term("2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)"),
							arg.Term("2 * k"),
							s,
							arg.Term("a"),
							t)))
					identify := arg.Have(
						"Read the exponent in the final block",
						"(λi:num. "+
							"    COND(i < 2 * k, "+
							"        0, "+
							"        COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
							"            COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
							"                snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
							"                0), "+
							"            COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
							"                COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
							"                    rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
							"                    fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
							"                    0), "+
							"                COND(i < "+
							"                    2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (2 * k * s), "+
							"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), 3) = "+
							"                        1 ∧ "+
							"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
							"                                3), "+
							"                            s) = "+
							"                        t, "+
							"                        h(div(div(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
							"                                    3), "+
							"                                s)), "+
							"                        0), "+
							"                    0)))))( "+
							"    2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (a * s + t) + 1) = "+
							"h(a)",
						ByArith(input, active, secondSlot))
					arg.Do(By(
						input,
						active,
						identify,
						secondSlot,
						At(
							index_placement.LabelPackEval,
							arg.Term(
								"λi:num. "+
									"    number_label(COND(i < 2 * k, "+
									"            0, "+
									"            COND(i < 2 * k + 3 * (2 * k * (s + 1)), "+
									"                COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, "+
									"                    snd(r)(div(div(i - 2 * k, 3), s + 1)), "+
									"                    0), "+
									"                COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), "+
									"                    COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ "+
									"                        rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, "+
									"                        fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), "+
									"                        0), "+
									"                    COND(i < "+
									"                        2 * k + "+
									"                        3 * (2 * k * (s + 1)) + "+
									"                        3 * ((2 * k - 1) * s) + "+
									"                        3 * (2 * k * s), "+
									"                        COND(rem(i - (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
									"                                3) = "+
									"                            1 ∧ "+
									"                            rem(div(i - "+
									"                                    (2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s)), "+
									"                                    3), "+
									"                                s) = "+
									"                            t, "+
									"                            h(div(div(i - "+
									"                                        (2 * k + "+
									"                                            3 * (2 * k * (s + 1)) + "+
									"                                            3 * ((2 * k - 1) * s)), "+
									"                                        3), "+
									"                                    s)), "+
									"                            0), "+
									"                        0)))))"),
							arg.Term("2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (a * s + t) + 1"),
							arg.Term("0")),
						At(site_tensor.NumberLabelDef, arg.Term("h(a)"), arg.Term("0"))))
				}))))
		})
		weights := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀u w g:rational_function(complex). " +
				"∀c:(num → rational_function(complex)). " +
				"∀k:num.",
			Hypotheses: []string{
				"field_on(K)",
				"u ∈ K.carrier",
				"u ≠ K.zero",
				"w ∈ K.carrier",
				"g = K.mul(K.mul(w, K.inv(u)), K.inv(u))",
				"∀i:num. i < 2 * k ⇒ c(i) ∈ K.carrier",
			},
			Conclusion: "K.mul(u, g) = K.mul(w, K.inv(u)) ∧ " +
				"(∀i:num. i < 2 * k ⇒ K.mul(u, c(i)) ∈ K.carrier) ∧ " +
				"(∀j:num. " +
				"    K.mul(w, " +
				"        module_sum(K.add, " +
				"            K.zero, " +
				"            {i:num | i < k ∧ i ≤ j ∧ j - i < k}, " +
				"            λi:num. K.mul(c(i), c(k + (j - i))))) ∈ " +
				"    K.carrier ∧ " +
				"    K.mul(w, " +
				"        module_sum(K.add, " +
				"            K.zero, " +
				"            {i:num | i < k ∧ i ≤ j ∧ j - i < k}, " +
				"            λi:num. K.mul(c(i), c(k + (j - i))))) = " +
				"    K.mul(module_sum(K.add, " +
				"            K.zero, " +
				"            {i:num | i < k ∧ i ≤ j ∧ j - i < k}, " +
				"            λi:num. K.mul(K.mul(u, c(i)), K.mul(u, c(k + (j - i))))), " +
				"        g))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[blockScalar]],
			u, w, g *Expr[blockScalar],
			c *Arrow[Nat, blockScalar],
			k *Expr[Nat],
			fieldOn, inputMultiplier, nonzero, outputMultiplier, scaling, coefficients Fact,
		) {
			inverse := arg.Have(
				"The input multiplier is invertible",
				"K.inv(u) ∈ K.carrier ∧ K.mul(u, K.inv(u)) = K.one",
				By(
					inputMultiplier,
					nonzero,
					At(Read(field.InvIn, fieldOn), u),
					At(Read(field.MulRightInverseOn, fieldOn), u)))
			cancellation := arg.Have(
				"Cancel one inverse in the scale assigned to this site",
				"K.mul(u, g) = K.mul(w, K.inv(u))",
				ByArith(fieldOn, nonzero, coefficients, scaling, inputMultiplier, outputMultiplier, inverse))
			scaled := arg.Have(
				"Each scaled input belongs to the field",
				"∀i:num. i < 2 * k ⇒ K.mul(u, c(i)) ∈ K.carrier",
				Derive(func(arg *Argument) {
					arg.Fix("i")
					index := arg.Assume()
					arg.Do(By(
						index,
						inputMultiplier,
						At(coefficients, arg.Term("i")),
						At(Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)), u, arg.Term("c(i)"))))
				}))
			arg.Do(SplitConjAll(Case(
				"Retain the cancellation identity",
				Derive(func(arg *Argument) {
					arg.Do(By(cancellation))
				})), Case(
				"Keep the scaled inputs",
				Derive(func(arg *Argument) {
					arg.Do(By(scaled))
				})), Case(
				"Compute the scaled convolution coefficient",
				Derive(func(arg *Argument) {
					arg.Fix("j")
					finite := arg.Have(
						"The summation diagonal is finite",
						"finite({i:num | i < k ∧ i ≤ j ∧ j - i < k})",
						BySets(
							At(
								finite_set.FiniteSubset,
								arg.Term("{i:num | i < k ∧ i ≤ j ∧ j - i < k}"),
								arg.Term("{j:num | j < k}")),
							num_segment.FiniteBelowStrict))
					entries := arg.Have(
						"Both inputs in each pair lie in the field",
						"∀i:num. i ∈ {i:num | i < k ∧ i ≤ j ∧ j - i < k} ⇒ c(i) ∈ K.carrier ∧ c(k + (j - i)) ∈ K.carrier",
						Derive(func(arg *Argument) {
							arg.Fix("i")
							pair := arg.Assume()
							indices := arg.Have(
								"Recover both input positions",
								"i < k ∧ i ≤ j ∧ j - i < k",
								BySets(pair))
							arg.Do(ByArith(At(coefficients, arg.Term("i")), At(coefficients, arg.Term("k + (j - i)")), indices))
						}))
					products := arg.Have(
						"The products lie in the field",
						"∀i:num. i ∈ {i:num | i < k ∧ i ≤ j ∧ j - i < k} ⇒ K.mul(c(i), c(k + (j - i))) ∈ K.carrier",
						Derive(func(arg *Argument) {
							arg.Fix("i")
							pair := arg.Assume()
							arg.Do(By(
								pair,
								At(entries, arg.Term("i")),
								At(
									Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)), arg.Term("c(i)"), arg.Term("c(k + (j - i))"))))
						}))
					weighted := arg.Have(
						"Scaling both factors multiplies their product by the square of the input weight",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < k ∧ i ≤ j ∧ j - i < k}"},
							Conclusion: "K.mul(K.mul(u, u), K.mul(c(i), c(k + (j - i)))) = " +
								"K.mul(K.mul(u, c(i)), K.mul(u, c(k + (j - i))))",
						},
						Derive(func(arg *Argument) {
							arg.Fix("i")
							pair := arg.Assume()
							arg.Do(ByArith(fieldOn, At(entries, arg.Term("i")), pair, inputMultiplier))
						}))
					square := arg.Have(
						"This square belongs to the field",
						"K.mul(u, u) ∈ K.carrier",
						By(inputMultiplier, At(Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)), u, u)))
					distributes := arg.Have(
						"Multiplication by the square respects addition",
						Statement{
							Binders:    "∀x y:rational_function(complex).",
							Hypotheses: []string{"x ∈ K.carrier", "y ∈ K.carrier"},
							Conclusion: "K.mul(K.mul(u, u), K.add(x, y)) = K.add(K.mul(K.mul(u, u), x), K.mul(K.mul(u, u), y))",
						},
						By(square, Read(comm_ring.LeftDistribOn, Read(field.RingOn, fieldOn))))
					zero := arg.Have(
						"It preserves zero",
						"K.mul(K.mul(u, u), K.zero) = K.zero",
						By(
							square,
							At(Read(comm_ring.MulRightZeroOn, Read(field.RingOn, fieldOn)), arg.Term("K.mul(u, u)"))))
					sum := arg.Have(
						"Replace every pair by its weighted product",
						"module_sum(K.add, "+
							"    K.zero, "+
							"    {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
							"    λi:num. K.mul(c(i), c(k + (j - i)))) ∈ "+
							"K.carrier",
						By(
							finite,
							products,
							At(
								Read(finite_sum.ModuleSumIn, Read(comm_ring.AddMonoidOn, Read(field.RingOn, fieldOn))),
								arg.Term("{i:num | i < k ∧ i ≤ j ∧ j - i < k}"),
								arg.Term("λi:num. K.mul(c(i), c(k + (j - i)))"))))
					outside := arg.Have(
						"Pull the square out of the finite sum",
						"module_sum(K.add, "+
							"    K.zero, "+
							"    {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
							"    λi:num. K.mul(K.mul(u, c(i)), K.mul(u, c(k + (j - i))))) = "+
							"K.mul(K.mul(u, u), "+
							"    module_sum(K.add, "+
							"        K.zero, "+
							"        {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
							"        λi:num. K.mul(c(i), c(k + (j - i)))))",
						By(
							finite,
							distributes,
							weighted,
							products,
							zero,
							At(
								Read(
									finite_sum.ModuleSumMonoidHomomorphism, Read(comm_ring.AddMonoidOn, Read(field.RingOn, fieldOn))),
								arg.Term("K.add"),
								arg.Term("K.zero"),
								arg.Term("λx:rational_function(complex). K.mul(K.mul(u, u), x)"),
								arg.Term("{i:num | i < k ∧ i ≤ j ∧ j - i < k}"),
								arg.Term("λi:num. K.mul(c(i), c(k + (j - i)))")),
							At(
								finite_sum.ModuleSumCongruence,
								arg.Term("K.add"),
								arg.Term("K.zero"),
								arg.Term("{i:num | i < k ∧ i ≤ j ∧ j - i < k}"),
								arg.Term("λi:num. K.mul(K.mul(u, u), K.mul(c(i), c(k + (j - i))))"),
								arg.Term("λi:num. K.mul(K.mul(u, c(i)), K.mul(u, c(k + (j - i))))"))))
					arg.Do(SplitConj(Case(
						"Keep the resulting coefficient in the field",
						Derive(func(arg *Argument) {
							arg.Do(By(
								outputMultiplier,
								sum,
								At(
									Read(comm_ring.MulIn, Read(field.RingOn, fieldOn)),
									w,
									arg.Term(
										"module_sum(K.add, "+
											"    K.zero, "+
											"    {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
											"    λi:num. K.mul(c(i), c(k + (j - i))))"))))
						})), Case(
						"Use the cancellation identity to recover the output weight",
						Derive(func(arg *Argument) {
							arg.Do(outside.Rw())
							arg.Do(scaling.Rw())
							arg.Do(ByArith(fieldOn, inverse, inputMultiplier, outputMultiplier, sum))
						}))))
				}))))
		})
		monomial := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(rational_function(complex)). " +
				"∀m x:(num → num). " +
				"∀F:(num → rational_function(complex)). " +
				"∀n:num.",
			Hypotheses: []string{
				"field_on(K)",
				"∀i:num. i < n ⇒ F(i) ∈ K.carrier",
				"∀i:num. n ≤ i ⇒ m(i) = 0",
				"∀i:num. i < n ⇒ x(i) = m(i)",
			},
			Conclusion: "module_sum(K.mul, " +
				"    K.one, " +
				"    {i:num | i < n}, " +
				"    λi:num. monoid_pow(K.mul, K.one, F(i), x(i))) = " +
				"monomial_eval(field_ring(K), F, m)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[blockScalar]],
			m, x *Arrow[Nat, Nat],
			F *Arrow[Nat, blockScalar],
			n *Expr[Nat],
			fieldOn, coefficients, tail, matching Fact,
		) {
			replace := arg.Have(
				"The two exponent functions give identical products on the prefix",
				"module_sum(K.mul, K.one, {i:num | i < n}, λi:num. monoid_pow(K.mul, K.one, F(i), x(i))) = "+
					"module_sum(K.mul, K.one, {i:num | i < n}, λi:num. monoid_pow(K.mul, K.one, F(i), m(i)))",
				BySets(
					matching,
					At(
						finite_sum.ModuleSumCongruence,
						arg.Term("K.mul"),
						arg.Term("K.one"),
						arg.Term("{j:num | j < n}"),
						arg.Term("λi:num. monoid_pow(K.mul, K.one, F(i), x(i))"),
						arg.Term("λi:num. monoid_pow(K.mul, K.one, F(i), m(i))"))))
			support := arg.Have(
				"The monomial is supported in this prefix",
				"fun_support(0, m) ⊆ {j:num | j < n}",
				Derive(func(arg *Argument) {
					indices := arg.Have(
						"Every nonzero exponent has an index in range",
						"∀i:num. m(i) ≠ 0 ⇒ i < n",
						Derive(func(arg *Argument) {
							arg.Fix("i")
							nonzero := arg.Assume()
							arg.Do(ByArith(nonzero, At(tail, arg.Term("i"))))
						}))
					arg.Do(BySets(indices))
				}))
			powers := arg.Have(
				"Each power belongs to the field",
				"∀i:num. i ∈ {j:num | j < n} ⇒ monoid_pow(K.mul, K.one, F(i), m(i)) ∈ K.carrier",
				Derive(func(arg *Argument) {
					arg.Fix("i")
					index := arg.Assume()
					arg.Do(BySets(
						At(coefficients, arg.Term("i")),
						index,
						At(
							Read(comm_monoid.PowIn, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
							arg.Term("F(i)"),
							arg.Term("m(i)"))))
				}))
			units := arg.Have(
				"Off the support every factor is one",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ∈ {j:num | j < n}", "i ∉ fun_support(0, m)"},
					Conclusion: "monoid_pow(K.mul, K.one, F(i), m(i)) = K.one",
				},
				Derive(func(arg *Argument) {
					arg.Fix("i")
					outside := arg.Assume()
					zero := arg.Have(
						"Read the zero exponent",
						"m(i) = 0",
						BySets(outside))
					arg.Do(By(zero, comm_monoid.MonoidPowDef))
				}))
			arg.Do(replace.Rw())
			arg.Do(Unfold(polynomial_algebra_evaluation.MonomialEvalDef))
			arg.Do(By(
				support,
				powers,
				units,
				At(
					Read(finite_sum.ModuleSumSupport, Read(comm_ring.MulMonoidOn, Read(field.RingOn, fieldOn))),
					arg.Term("{j:num | j < n}"),
					arg.Term("fun_support(0, m)"),
					arg.Term("λi:num. monoid_pow(K.mul, K.one, F(i), m(i))")),
				num_segment.FiniteBelowStrict))
		})
		row := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀U W:(num → D → rational_function(complex)). " +
				"∀I₁ I₂:prod(real, real). " +
				"∀k s m b:num. " +
				"∀h g ρ r:real. " +
				"∀B l:num. " +
				"∀ι:((num → real) → num). " +
				"∀A J:set(num → real). " +
				"∀V H:cone_context(rational_function(complex)). " +
				"∀γ:((num → real) → rational_function(complex)). " +
				"∀Fz:((num → num) → (num → num) → (num → num) → num → rational_function(complex)). " +
				"∀t:num. " +
				"∀e:(num → num). " +
				"∀y:((num → real) → num → num). " +
				"∀Φp:((num → num) → (num → num) → prod(num → num, num → num) → num → num).",
			Hypotheses: []string{
				"t < s",
				"0 < k",
				"field_on(window_field(S, z))",
				"U(t, z) ∈ window_field(S, z).carrier",
				"U(t, z) ≠ window_field(S, z).zero",
				"W(t, z) ∈ window_field(S, z).carrier",
				"γ(depth_site(&(t + 1) * g)) = " +
					"window_field(S, z).mul(window_field(S, z).mul(W(t, z), window_field(S, z).inv(U(t, z))), " +
					"    window_field(S, z).inv(U(t, z)))",
				"∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier",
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
					"                                {i:num | i < k ∧ i ≤ a ∧ a - i < k}, " +
					"                                λi:num. " +
					"                                    window_field(S, z).mul(S.lift(z, e(i)), " +
					"                                        S.lift(z, e(k + (a - i)))))), " +
					"                        p(num_pair(2 * k + 3 * (2 * k * (s + 1)) + 3 * (a * s + j) + 1, 0)))), " +
					"            module_sum(window_field(S, z).mul, " +
					"                window_field(S, z).one, " +
					"                {i:num | i < 2 * k}, " +
					"                λi:num. " +
					"                    monoid_pow(window_field(S, z).mul, " +
					"                        window_field(S, z).one, " +
					"                        window_field(S, z).mul(U(j, z), S.lift(z, e(i))), " +
					"                        p(num_pair(2 * k + 3 * (i * (s + 1) + j) + 1, 0))))), " +
					"        module_sum(window_field(S, z).mul, " +
					"            window_field(S, z).one, " +
					"            {i:num | i < 2 * k}, " +
					"            λi:num. " +
					"                power_query_entry(window_field(S, z), " +
					"                    window_field(S, z).mul(W(j, z), window_field(S, z).inv(U(j, z))), " +
					"                    S.modulus(z), " +
					"                    window_field(S, z).zero, " +
					"                    p(num_pair(2 * k + " +
					"                            3 * (2 * k * (s + 1)) + " +
					"                            3 * ((2 * k - 1) * s) + " +
					"                            3 * (i * s + j) + " +
					"                            1, " +
					"                            0)), " +
					"                    q(num_pair(2 * k + 3 * (i * (s + 1) + j) + 2, 0)))))",
				"Φp = " +
					"λv:(num → num). λh:(num → num). λr:prod(num → num, num → num). " +
					"    label_pack(λi:num. " +
					"            number_label(COND(i < 2 * k, " +
					"                    0, " +
					"                    COND(i < 2 * k + 3 * (2 * k * (s + 1)), " +
					"                        COND(rem(i - 2 * k, 3) = 1 ∧ rem(div(i - 2 * k, 3), s + 1) = t, " +
					"                            snd(r)(div(div(i - 2 * k, 3), s + 1)), " +
					"                            0), " +
					"                        COND(i < 2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s), " +
					"                            COND(rem(i - (2 * k + 3 * (2 * k * (s + 1))), 3) = 1 ∧ " +
					"                                rem(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s) = t, " +
					"                                fst(r)(div(div(i - (2 * k + 3 * (2 * k * (s + 1))), 3), s)), " +
					"                                0), " +
					"                            COND(i < " +
					"                                2 * k + " +
					"                                3 * (2 * k * (s + 1)) + " +
					"                                3 * ((2 * k - 1) * s) + " +
					"                                3 * (2 * k * s), " +
					"                                COND(rem(i - " +
					"                                        (2 * k + " +
					"                                            3 * (2 * k * (s + 1)) + " +
					"                                            3 * ((2 * k - 1) * s)), " +
					"                                        3) = " +
					"                                    1 ∧ " +
					"                                    rem(div(i - " +
					"                                            (2 * k + " +
					"                                                3 * (2 * k * (s + 1)) + " +
					"                                                3 * ((2 * k - 1) * s)), " +
					"                                            3), " +
					"                                        s) = " +
					"                                    t, " +
					"                                    h(div(div(i - " +
					"                                                (2 * k + " +
					"                                                    3 * (2 * k * (s + 1)) + " +
					"                                                    3 * ((2 * k - 1) * s)), " +
					"                                                3), " +
					"                                            s)), " +
					"                                    0), " +
					"                                0))))))",
			},
			Conclusion: "(∀j:num. " +
				"    j < 2 * k - 1 ⇒ " +
				"    (λa:num. " +
				"        window_field(S, z).mul(W(t, z), " +
				"            module_sum(window_field(S, z).add, " +
				"                window_field(S, z).zero, " +
				"                {i:num | i < k ∧ i ≤ a ∧ a - i < k}, " +
				"                λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i)))))))( " +
				"        j) = " +
				"    window_field(S, z).mul((λv:(num → rational_function(complex)). λj:num. " +
				"            module_sum(window_field(S, z).add, " +
				"                window_field(S, z).zero, " +
				"                {i:num | i < k ∧ i ≤ j ∧ j - i < k}, " +
				"                λi:num. window_field(S, z).mul(v(i), v(k + (j - i)))))((λc:(num → " +
				"                    rational_function(complex)). " +
				"            λi:num. " +
				"                window_field(S, z).mul(U(t, z), c(i)))(λi:num. S.lift(z, e(i))), " +
				"            j), " +
				"        γ(depth_site(&(t + 1) * g)))) ∧ " +
				"(∀p a:(num → num). ∀ζ:prod(num → num, num → num). " +
				"    ζ ∈ " +
				"    (λd:(num → num). " +
				"        set_cross(weak_compositions(2 * k - 1, " +
				"                (λp:(num → num). " +
				"                    nat_min((λf:(num → num). Σ_{i<k} f(i))(p), " +
				"                        (λf:(num → num). Σ_{i<k} f(k + i))(p)) - " +
				"                    B)(d)), " +
				"            {μ:num → num | " +
				"                μ ∈ monomials({i:num | i < 2 * k}) ∧ " +
				"                (λf:(num → num). Σ_{i<k} f(i))(μ) = " +
				"                (λf:(num → num). Σ_{i<k} f(i))(d) - " +
				"                (λp:(num → num). " +
				"                    nat_min((λf:(num → num). Σ_{i<k} f(i))(p), " +
				"                        (λf:(num → num). Σ_{i<k} f(k + i))(p)) - " +
				"                    B)(d) ∧ " +
				"                (λf:(num → num). Σ_{i<k} f(k + i))(μ) = " +
				"                (λf:(num → num). Σ_{i<k} f(k + i))(d) - " +
				"                (λp:(num → num). " +
				"                    nat_min((λf:(num → num). Σ_{i<k} f(i))(p), " +
				"                        (λf:(num → num). Σ_{i<k} f(k + i))(p)) - " +
				"                    B)(d)}))((λp:(num → num). λa:(num → num). λi:num. p(i) - a(i))(p, a)) ⇒ " +
				"    Fz(e, y(depth_site(&0)), Φp(y(depth_site(&(t + 1) * g)), a, ζ), t) = " +
				"    window_field(S, z).mul((λv:(num → rational_function(complex)). " +
				"        λw:(num → rational_function(complex)). " +
				"        λζ:prod(num → num, num → num). " +
				"            window_field(S, z).mul(monomial_eval(field_ring(window_field(S, z)), w, fst(ζ)), " +
				"                monomial_eval(field_ring(window_field(S, z)), v, snd(ζ))))((λc:(num → " +
				"                    rational_function(complex)). " +
				"            λi:num. " +
				"                window_field(S, z).mul(U(t, z), c(i)))(λi:num. S.lift(z, e(i))), " +
				"            λa:num. " +
				"                window_field(S, z).mul(W(t, z), " +
				"                    module_sum(window_field(S, z).add, " +
				"                        window_field(S, z).zero, " +
				"                        {i:num | i < k ∧ i ≤ a ∧ a - i < k}, " +
				"                        λi:num. " +
				"                            window_field(S, z).mul(S.lift(z, e(i)), " +
				"                                S.lift(z, e(k + (a - i)))))), " +
				"            ζ), " +
				"        (λh:(num → num). λq:(num → num). " +
				"            (λf:(num → rational_function(complex)). " +
				"                module_sum(window_field(S, z).mul, " +
				"                    window_field(S, z).one, " +
				"                    {i:num | i < 2 * k}, " +
				"                    f))(λi:num. " +
				"                    power_query_entry(window_field(S, z), " +
				"                        window_field(S, z).mul(U(t, z), γ(depth_site(&(t + 1) * g))), " +
				"                        S.modulus(z), " +
				"                        window_field(S, z).zero, " +
				"                        h(i), " +
				"                        q(i))))(a, " +
				"            λi:num. " +
				"                COND(i < 2 * k, " +
				"                    y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), " +
				"                    0))))",
		}, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow[Nat, Fun[D, blockScalar]],
			I1, I2 *Expr[Prod[Real, Real]],
			k, s, m, b *Expr[Nat],
			h, g, ρ, r *Expr[Real],
			B, l *Expr[Nat],
			ι *Arrow[Fun[Nat, Real], Nat],
			A, J *Expr[Set[Fun[Nat, Real]]],
			V, H *Expr[ConeContext[blockScalar]],
			γ *Arrow[Fun[Nat, Real], blockScalar],
			Fz *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, blockScalar]]]],
			t *Expr[Nat],
			e *Arrow[Nat, Nat],
			y *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
			Φp *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]]],
			active, positive, fieldOn, inputMultiplier, nonzero, outputMultiplier, scaling, coefficients, unshifted, reindex Fact,
		) {
			arg.Do(SplitConj(Case(
				"Scale the convolution coefficients",
				Derive(func(arg *Argument) {
					arg.Fix("j")
					arg.Assume()
					weightIdentity := arg.Simplified(GroupPremises(
						fieldOn,
						inputMultiplier,
						nonzero,
						outputMultiplier,
						scaling,
						coefficients,
						At(
							weights,
							arg.Term("window_field(S, z)"),
							arg.Term("U(t, z)"),
							arg.Term("W(t, z)"),
							arg.Term("γ(depth_site(&(t + 1) * g))"),
							arg.Term("λi:num. S.lift(z, e(i))"),
							k)))
					arg.Do(By(weightIdentity))
				})), Case(
				"Read the monomials and the restricted power row",
				Derive(func(arg *Argument) {
					arg.Fix("p")
					arg.Fix("a")
					arg.Fix("ζ")
					pair := arg.Assume()
					labelData := arg.Simplified(
						GroupPremises(active, At(decode, k, s, t, arg.Term("a"), arg.Term("ζ"))))
					decodeLabels := arg.Have(
						"Read both monomial labels and the shifted exponent from the packed row",
						"(∀i:num. "+
							"    i < 2 * k - 1 ⇒ "+
							"    (λi:num. "+
							"        Φp(y(depth_site(&(t + 1) * g)), a, ζ)( "+
							"            num_pair(2 * k + 3 * (2 * k * (s + 1)) + 3 * (i * s + t) + 1, 0)))(i) = "+
							"    fst(ζ)(i)) ∧ "+
							"(∀i:num. "+
							"    i < 2 * k ⇒ "+
							"    (λi:num. "+
							"        Φp(y(depth_site(&(t + 1) * g)), a, ζ)(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0)))( "+
							"        i) = "+
							"    snd(ζ)(i)) ∧ "+
							"(∀i:num. "+
							"    i < 2 * k ⇒ "+
							"    (λi:num. "+
							"        Φp(y(depth_site(&(t + 1) * g)), a, ζ)(num_pair( "+
							"                2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (i * s + t) + 1, "+
							"                0)))(i) = "+
							"    a(i))",
						Derive(func(arg *Argument) {
							arg.Do(reindex.Rw())
							arg.Do(By(labelData))
						}))
					data := arg.Have(
						"The label pair consists of a weak composition and a monomial",
						"fst(ζ) ∈ "+
							"weak_compositions(2 * k - 1, "+
							"    nat_min(Σ_{i<k} (p(i) - a(i)), Σ_{i<k} (p(k + i) - a(k + i))) - B) ∧ "+
							"snd(ζ) ∈ "+
							"{μ:num → num | "+
							"    μ ∈ monomials({i:num | i < 2 * k}) ∧ "+
							"    Σ_{i<k} μ(i) = "+
							"    Σ_{i<k} (p(i) - a(i)) - "+
							"    (nat_min(Σ_{i<k} (p(i) - a(i)), Σ_{i<k} (p(k + i) - a(k + i))) - B) ∧ "+
							"    Σ_{i<k} μ(k + i) = "+
							"    Σ_{i<k} (p(k + i) - a(k + i)) - "+
							"    (nat_min(Σ_{i<k} (p(i) - a(i)), Σ_{i<k} (p(k + i) - a(k + i))) - B)}",
						By(
							pair,
							At(
								set_product.InCrossProjections,
								arg.Term(
									"weak_compositions(2 * k - 1, nat_min(Σ_{i<k} (p(i) - a(i)), Σ_{i<k} (p(k + i) - a(k + i))) - B)"),
								arg.Term(
									"{μ:num → num | "+
										"    μ ∈ monomials({i:num | i < 2 * k}) ∧ "+
										"    Σ_{i<k} μ(i) = "+
										"    Σ_{i<k} (p(i) - a(i)) - "+
										"    (nat_min(Σ_{i<k} (p(i) - a(i)), Σ_{i<k} (p(k + i) - a(k + i))) - B) ∧ "+
										"    Σ_{i<k} μ(k + i) = "+
										"    Σ_{i<k} (p(k + i) - a(k + i)) - "+
										"    (nat_min(Σ_{i<k} (p(i) - a(i)), Σ_{i<k} (p(k + i) - a(k + i))) - B)}"),
								arg.Term("ζ"))))
					leftTail := arg.Have(
						"The weak composition vanishes beyond the output positions",
						"∀i:num. 2 * k - 1 ≤ i ⇒ fst(ζ)(i) = 0",
						BySets(
							data,
							At(
								weak_compositions.WeakCompositionsDef,
								arg.Term("2 * k - 1"),
								arg.Term("nat_min(Σ_{i<k} (p(i) - a(i)), Σ_{i<k} (p(k + i) - a(k + i))) - B"))))
					right := arg.Have(
						"The second label is an input monomial",
						"snd(ζ) ∈ monomials({j:num | j < 2 * k})",
						BySets(data))
					rightSupport := arg.Have(
						"Every nonzero input exponent has a valid index",
						"∀i:num. snd(ζ)(i) ≠ 0 ⇒ i < 2 * k",
						BySets(right, At(polynomial_algebra.MonomialsDef, arg.Term("{j:num | j < 2 * k}"))))
					rightTail := arg.Have(
						"The input monomial vanishes beyond the input positions",
						"∀i:num. 2 * k ≤ i ⇒ snd(ζ)(i) = 0",
						Derive(func(arg *Argument) {
							arg.Fix("i")
							outside := arg.Assume()
							arg.Do(ByArith(At(rightSupport, arg.Term("i")), outside))
						}))
					decoded := arg.Conjuncts(
						decodeLabels,
						"Read the output exponents",
						"Read the input exponents",
						"Read the restriction exponents")
					weighted := arg.Simplified(GroupPremises(
						fieldOn,
						inputMultiplier,
						nonzero,
						outputMultiplier,
						scaling,
						coefficients,
						At(
							weights,
							arg.Term("window_field(S, z)"),
							arg.Term("U(t, z)"),
							arg.Term("W(t, z)"),
							arg.Term("γ(depth_site(&(t + 1) * g))"),
							arg.Term("λi:num. S.lift(z, e(i))"),
							k)))
					scalingIdentity := arg.Have(
						"Cancel one inverse at the active site",
						"window_field(S, z).mul(U(t, z), γ(depth_site(&(t + 1) * g))) = "+
							"window_field(S, z).mul(W(t, z), window_field(S, z).inv(U(t, z)))",
						By(weighted))
					scaledInputs := arg.Have(
						"Each scaled lift belongs to the field",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < 2 * k"},
							Conclusion: "window_field(S, z).mul(U(t, z), (λi:num. S.lift(z, e(i)))(i)) ∈ " +
								"window_field(S, z).carrier",
						},
						By(weighted))
					scaledOutputs := arg.Have(
						"Each scaled convolution has the prescribed output weight",
						"∀j:num. "+
							"    window_field(S, z).mul(W(t, z), "+
							"        module_sum(window_field(S, z).add, "+
							"            window_field(S, z).zero, "+
							"            {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
							"            λi:num. "+
							"                window_field(S, z).mul((λi:num. S.lift(z, e(i)))(i), "+
							"                    (λi:num. S.lift(z, e(i)))(k + (j - i))))) ∈ "+
							"    window_field(S, z).carrier ∧ "+
							"    window_field(S, z).mul(W(t, z), "+
							"        module_sum(window_field(S, z).add, "+
							"            window_field(S, z).zero, "+
							"            {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
							"            λi:num. "+
							"                window_field(S, z).mul((λi:num. S.lift(z, e(i)))(i), "+
							"                    (λi:num. S.lift(z, e(i)))(k + (j - i))))) = "+
							"    window_field(S, z).mul(module_sum(window_field(S, z).add, "+
							"            window_field(S, z).zero, "+
							"            {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
							"            λi:num. "+
							"                window_field(S, z).mul( "+
							"                    window_field(S, z).mul(U(t, z), (λi:num. S.lift(z, e(i)))(i)), "+
							"                    window_field(S, z).mul(U(t, z), (λi:num. S.lift(z, e(i)))(k + (j - i))))), "+
							"        γ(depth_site(&(t + 1) * g)))",
						By(weighted))
					entries := arg.Have(
						"Compute the power entries of the packed label",
						"module_sum(window_field(S, z).mul, "+
							"    window_field(S, z).one, "+
							"    {i:num | i < 2 * k}, "+
							"    λi:num. "+
							"        power_query_entry(window_field(S, z), "+
							"            window_field(S, z).mul(W(t, z), window_field(S, z).inv(U(t, z))), "+
							"            S.modulus(z), "+
							"            window_field(S, z).zero, "+
							"            (λi:num. "+
							"                Φp(y(depth_site(&(t + 1) * g)), a, ζ)(num_pair(2 * k + "+
							"                        3 * (2 * k * (s + 1)) + "+
							"                        3 * ((2 * k - 1) * s) + "+
							"                        3 * (i * s + t) + "+
							"                        1, "+
							"                        0)))(i), "+
							"            y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)))) = "+
							"module_sum(window_field(S, z).mul, "+
							"    window_field(S, z).one, "+
							"    {i:num | i < 2 * k}, "+
							"    λi:num. "+
							"        power_query_entry(window_field(S, z), "+
							"            window_field(S, z).mul(U(t, z), γ(depth_site(&(t + 1) * g))), "+
							"            S.modulus(z), "+
							"            window_field(S, z).zero, "+
							"            a(i), "+
							"            COND(i < 2 * k, "+
							"                y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), "+
							"                0)))",
						Derive(func(arg *Argument) {
							powers := arg.Have(
								"The selected exponent determines each entry",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i ∈ {j:num | j < 2 * k}"},
									Conclusion: "power_query_entry(window_field(S, z), " +
										"    window_field(S, z).mul(W(t, z), window_field(S, z).inv(U(t, z))), " +
										"    S.modulus(z), " +
										"    window_field(S, z).zero, " +
										"    (λi:num. " +
										"        Φp(y(depth_site(&(t + 1) * g)), a, ζ)(num_pair( " +
										"                2 * k + 3 * (2 * k * (s + 1)) + 3 * ((2 * k - 1) * s) + 3 * (i * s + t) + 1, " +
										"                0)))(i), " +
										"    y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0))) = " +
										"power_query_entry(window_field(S, z), " +
										"    window_field(S, z).mul(U(t, z), γ(depth_site(&(t + 1) * g))), " +
										"    S.modulus(z), " +
										"    window_field(S, z).zero, " +
										"    a(i), " +
										"    COND(i < 2 * k, y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), 0))",
								},
								Derive(func(arg *Argument) {
									arg.Fix("i")
									member := arg.Assume()
									index := arg.Have(
										"Read the input position",
										"i < 2 * k",
										BySets(member))
									arg.Do(By(At(decoded[2], arg.Term("i")), scalingIdentity, index))
								}))
							arg.Do(By(
								powers,
								At(
									finite_sum.ModuleSumCongruence,
									arg.Term("window_field(S, z).mul"),
									arg.Term("window_field(S, z).one"),
									arg.Term("{j:num | j < 2 * k}"),
									arg.Term(
										"λi:num. "+
											"    power_query_entry(window_field(S, z), "+
											"        window_field(S, z).mul(W(t, z), window_field(S, z).inv(U(t, z))), "+
											"        S.modulus(z), "+
											"        window_field(S, z).zero, "+
											"        (λi:num. "+
											"            Φp(y(depth_site(&(t + 1) * g)), a, ζ)(num_pair(2 * k + "+
											"                    3 * (2 * k * (s + 1)) + "+
											"                    3 * ((2 * k - 1) * s) + "+
											"                    3 * (i * s + t) + "+
											"                    1, "+
											"                    0)))(i), "+
											"        y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)))"),
									arg.Term(
										"λi:num. "+
											"    power_query_entry(window_field(S, z), "+
											"        window_field(S, z).mul(U(t, z), γ(depth_site(&(t + 1) * g))), "+
											"        S.modulus(z), "+
											"        window_field(S, z).zero, "+
											"        a(i), "+
											"        COND(i < 2 * k, y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), 0))"))))
						}))
					coefficientsOn := arg.Have(
						"The weighted convolution coefficients belong to the field",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < 2 * k - 1"},
							Conclusion: "window_field(S, z).mul(W(t, z), " +
								"    module_sum(window_field(S, z).add, " +
								"        window_field(S, z).zero, " +
								"        {i:num | i < k ∧ i ≤ j ∧ j - i < k}, " +
								"        λi:num. " +
								"            window_field(S, z).mul((λi:num. S.lift(z, e(i)))(i), " +
								"                (λi:num. S.lift(z, e(i)))(k + (j - i))))) ∈ " +
								"window_field(S, z).carrier",
						},
						By(scaledOutputs))
					leftProduct := arg.Simplified(GroupPremises(
						fieldOn,
						coefficientsOn,
						leftTail,
						decoded[0],
						At(
							monomial,
							arg.Term("window_field(S, z)"),
							arg.Term("fst(ζ)"),
							arg.Term(
								"λi:num. "+
									"    Φp(y(depth_site(&(t + 1) * g)), a, ζ)( "+
									"        num_pair(2 * k + 3 * (2 * k * (s + 1)) + 3 * (i * s + t) + 1, 0))"),
							arg.Term(
								"λj:num. "+
									"    window_field(S, z).mul(W(t, z), "+
									"        module_sum(window_field(S, z).add, "+
									"            window_field(S, z).zero, "+
									"            {i:num | i < k ∧ i ≤ j ∧ j - i < k}, "+
									"            λi:num. "+
									"                window_field(S, z).mul((λi:num. S.lift(z, e(i)))(i), "+
									"                    (λi:num. S.lift(z, e(i)))(k + (j - i)))))"),
							arg.Term("2 * k - 1"))))
					rightProduct := arg.Simplified(GroupPremises(
						fieldOn,
						scaledInputs,
						rightTail,
						decoded[1],
						At(
							monomial,
							arg.Term("window_field(S, z)"),
							arg.Term("snd(ζ)"),
							arg.Term(
								"λi:num. Φp(y(depth_site(&(t + 1) * g)), a, ζ)(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0))"),
							arg.Term("λi:num. window_field(S, z).mul(U(t, z), (λi:num. S.lift(z, e(i)))(i))"),
							arg.Term("2 * k"))))
					arg.Do(unshifted.Rw())
					arg.Do(By(entries, rightProduct, leftProduct))
				}))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			U, W *Arrow[Nat, Fun[D, blockScalar]],
			k, s *Expr[Nat],
			g *Expr[Real],
			B, l *Expr[Nat],
			A *Expr[Set[Fun[Nat, Real]]],
			V *Expr[ConeContext[blockScalar]],
			γ *Arrow[Fun[Nat, Real], blockScalar],
			Lz *Expr[Set[Fun[Nat, Nat]]],
			Yz, Xz *Arrow[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]],
			originPart *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], blockScalar]],
			Fa, Fz, Fx *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, blockScalar]]]],
			Fc *Arrow[Nat, Fun[Fun[Nat, Nat], Fun[Fun[Fun[Nat, Real], Fun[Nat, Nat]], Fun[Nat, blockScalar]]]],
			Dg *Arrow[Nat, Fun[Fun[Nat, Nat], SiteTensor[blockScalar, Fun[Nat, Real]]]],
			t *Expr[Nat],
			HP, LP *Expr[Set[Fun[Nat, Nat]]],
			PP *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
			Φp *Arrow[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]]],
			e *Arrow[Nat, Nat],
			y *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
			sourceDef, outputDef, scaledDef, factorDef, active, powers, powersDef, packDef Fact,
			positive, jump, origin, siteIn, fieldOn, inputMultiplier, nonzero, outputMultiplier, ratioDef Fact,
			originLabels, coefficients, tapsIn, formatIn, packedIn, stages, assigned, inputs Fact,
		) {
			// The legs, the depths, the counts, the diagonals and the words of
			// the rows written out, as the lemmas above read them.
			source := arg.Simplified(sourceDef, Fwd(ConvLegDef))
			unshifted := arg.Simplified(
				outputDef,
				Fwd(ConvDiagDef),
				Fwd(ConvLegCountDef),
				Fwd(ConvOutputCountDef),
				Fwd(ConvLegDef))
			shifted := arg.Simplified(scaledDef, Fwd(ConvDepthDef), Fwd(ConvGainDef), Fwd(ConvLegDef))
			factors := arg.Simplified(factorDef, Fwd(ConvDepthDef))
			projected := arg.Simplified(powersDef, Fwd(ConvLegDef))
			reindex := arg.Simplified(packDef, Fwd(ConvLegCountDef), Fwd(ConvOutputCountDef))
			site := arg.Simplified(siteIn, Fwd(ConvDepthDef))
			scaling := arg.Simplified(ratioDef, Fwd(ConvDepthDef))
			slots := arg.Simplified(tapsIn, Fwd(ConvLegCountDef))
			sourceOn := arg.Simplified(formatIn, Fwd(ConvDepthDef))
			shiftedLabels := arg.Simplified(
				packedIn,
				Fwd(ConvDepthDef),
				Fwd(ConvWordsDef),
				Fwd(ConvGainDef),
				Fwd(ConvBigradeDef))
			arg.Do(Simp(
				Fwd(ConvDepthDef),
				Fwd(ConvDiagDef),
				Fwd(ConvGainDef),
				Fwd(ConvWordsDef),
				Fwd(ConvBigradeDef)))
			arg.Take(arg.Term(
				"λi:num. COND(i < 2 * k, y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), 0)"))
			arg.Take(arg.Term("λi:num. S.lift(z, e(i))"))
			arg.Take(arg.Term(
				"λa:num. " +
					"    window_field(S, z).mul(W(t, z), " +
					"        module_sum(window_field(S, z).add, " +
					"            window_field(S, z).zero, " +
					"            {i:num | i < k ∧ i ≤ a ∧ a - i < k}, " +
					"            λi:num. window_field(S, z).mul(S.lift(z, e(i)), S.lift(z, e(k + (a - i))))))"))
			arg.Take(arg.Term(
				"window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
					"    module_sum(window_field(S, z).mul, " +
					"        window_field(S, z).one, " +
					"        {j:num | j < s + 1 ∧ j ≠ t}, " +
					"        λj:num. Fc(t, e, y, j)))"))
			arg.Do(SplitConjAll(Case(
				"Recover the exponent vector from the origin label",
				Derive(func(arg *Argument) {
					originLabel := arg.Have(
						"Read the label at the origin",
						"y(depth_site(&0)) ∈ Dg(suc(t))(e).labels(depth_site(&0))",
						By(
							inputs,
							origin,
							At(
								indexed_functions.IndexedFunctionsCoordinate,
								A,
								arg.Term("λj:(num → real). λk:num. 0"),
								arg.Term("Dg(suc(t))(e).labels"),
								arg.Term("depth_site(&0)"),
								arg.Term("y"))))
					originSet := arg.Have(
						"The stage preserves the original label set at the origin",
						"Dg(suc(t))(e).labels(depth_site(&0)) = Lz",
						By(At(stages, arg.Term("suc(t)"), arg.Term("e")), At(originLabels, arg.Term("e")), assigned))
					label := arg.Have(
						"The origin label belongs to that set",
						"y(depth_site(&0)) ∈ Lz",
						By(Normalized, originSet, originLabel))
					bounds := arg.Have(
						"Each exponent read from the active slot is bounded",
						"∀i:num. i < 2 * k ⇒ y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)) < l",
						Derive(func(arg *Argument) {
							arg.Fix("i")
							index := arg.Assume()
							guarded := arg.Have(
								"Include this position in the guarded grid",
								"t < s + 1",
								ByArith(active))
							slot := arg.Simplified(GroupPremises(
								index,
								guarded,
								At(
									SlotIndex, arg.Term("2 * k"), arg.Term("2 * k"), arg.Term("s + 1"), arg.Term("i"), t)))
							address := arg.Have(
								"Locate its exponent coordinate in the input block",
								"2 * k + 3 * (i * (s + 1) + t) + 2 - 2 * k = 3 * (i * (s + 1) + t) + 2 ∧ "+
									"2 * k ≤ 2 * k + 3 * (i * (s + 1) + t) + 2 ∧ "+
									"2 * k + 3 * (i * (s + 1) + t) + 2 < 2 * k + 3 * (2 * k * (s + 1))",
								ByArith(slot))
							position := arg.Have(
								"This coordinate is the third in its triple",
								"rem(2 * k + 3 * (i * (s + 1) + t) + 2 - 2 * k, 3) = 2",
								ByArith(
									address,
									At(
										nat_div_mod.DivModUniq,
										arg.Term("2 * k + 3 * (i * (s + 1) + t) + 2 - 2 * k"),
										arg.Term("3"),
										arg.Term("i * (s + 1) + t"),
										arg.Term("2"))))
							arg.Do(By(
								At(slots, arg.Term("y(depth_site(&0))"), arg.Term("2 * k + 3 * (i * (s + 1) + t) + 2")),
								label,
								address,
								position))
						}))
					support := arg.Have(
						"The extension by zero has support in the input block",
						"fun_support(0, "+
							"    λi:num. "+
							"        COND(i < 2 * k, "+
							"            y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), "+
							"            0)) ⊆ "+
							"{i:num | i < 2 * k}",
						BySets())
					entries := arg.Have(
						"Every entry there has the required bound",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < 2 * k"},
							Conclusion: "(λi:num. " +
								"    COND(i < 2 * k, y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), 0))(i) < " +
								"l",
						},
						By(bounds))
					arg.Do(BySets(entries, powers, support))
				})), Case(
				"Remove the active factor to obtain the common scalar",
				Derive(func(arg *Argument) {
					products := arg.Have(
						"The initial factor and reference factors lie in the field",
						"originPart(e, y(depth_site(&0))) ∈ window_field(S, z).carrier ∧ "+
							"(∀j:num. j < s + 1 ⇒ Fc(t, e, y, j) ∈ window_field(S, z).carrier)",
						By(At(stages, t, arg.Term("e")), assigned))
					agree := arg.Have(
						"Keep the reference factors at all other sites",
						"∀j:num. j < s + 1 ∧ j ≠ t ⇒ Fc(t, e, y, j) = Fc(t, e, y, j)",
						By(fieldOn))
					partial := arg.Simplified(GroupPremises(
						fieldOn,
						agree,
						active,
						products,
						At(
							factor,
							arg.Term("window_field(S, z)"),
							s,
							t,
							arg.Term("originPart(e, y(depth_site(&0)))"),
							arg.Term("Fc(t, e, y)"),
							arg.Term("Fc(t, e, y)"))))
					arg.Do(By(partial))
				})), Case(
				"Read the lifted inputs",
				Derive(func(arg *Argument) {
					arg.Do(By(At(coefficients, arg.Term("e")), assigned))
				})), Case(
				"Compute the scaled convolution coefficients",
				Derive(func(arg *Argument) {
					lifts := arg.Have(
						"Every lifted input is a field element",
						"∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier",
						By(At(coefficients, arg.Term("e")), assigned))
					diagonal := arg.Simplified(GroupPremises(
						fieldOn,
						active,
						positive,
						reindex,
						inputMultiplier,
						nonzero,
						outputMultiplier,
						scaling,
						lifts,
						unshifted,
						At(
							row,
							S,
							z,
							U,
							W,
							arg.Term("(&0, &1)"),
							arg.Term("(&0, &1)"),
							k,
							s,
							arg.Term("0"),
							arg.Term("0"),
							arg.Term("&0"),
							g,
							arg.Term("&0"),
							arg.Term("&0"),
							B,
							arg.Term("0"),
							arg.Term("λv:(num → real). 0"),
							arg.Term("{depth_site(&0)}"),
							arg.Term("{depth_site(&0)}"),
							V,
							V,
							γ,
							Fz,
							t,
							arg.Term("e"),
							arg.Term("y"),
							Φp)))
					arg.Do(By(diagonal))
				})), Case(
				"Evaluate the source coefficient",
				Derive(func(arg *Argument) {
					products := arg.Have(
						"The initial and source factors lie in the field",
						"originPart(e, y(depth_site(&0))) ∈ window_field(S, z).carrier ∧ "+
							"(∀j:num. j < s + 1 ⇒ Fc(suc(t), e, y, j) ∈ window_field(S, z).carrier)",
						By(At(stages, arg.Term("suc(t)"), arg.Term("e")), assigned))
					coefficient := arg.Have(
						"The source coefficient is the product of its site factors",
						"Dg(suc(t))(e).coeff(y) = "+
							"window_field(S, z).mul(originPart(e, y(depth_site(&0))), "+
							"    module_sum(window_field(S, z).mul, "+
							"        window_field(S, z).one, "+
							"        {j:num | j < s + 1}, "+
							"        λj:num. Fc(suc(t), e, y, j)))",
						By(At(stages, arg.Term("suc(t)"), arg.Term("e")), assigned, inputs))
					unchanged := arg.Have(
						"All factors outside the active site agree with the reference stage",
						"∀j:num. j < s + 1 ∧ j ≠ t ⇒ Fc(suc(t), e, y, j) = Fc(t, e, y, j)",
						ByArith(factors))
					decomposition := arg.Simplified(GroupPremises(
						fieldOn,
						unchanged,
						active,
						products,
						At(
							factor,
							arg.Term("window_field(S, z)"),
							s,
							t,
							arg.Term("originPart(e, y(depth_site(&0)))"),
							arg.Term("Fc(suc(t), e, y)"),
							arg.Term("Fc(t, e, y)"))))
					separate := arg.Have(
						"Separate the active factor from the common scalar",
						"Dg(suc(t))(e).coeff(y) = "+
							"window_field(S, z).mul(window_field(S, z).mul(originPart(e, y(depth_site(&0))), "+
							"        module_sum(window_field(S, z).mul, "+
							"            window_field(S, z).one, "+
							"            {j:num | j < s + 1 ∧ j ≠ t}, "+
							"            λj:num. Fc(t, e, y, j))), "+
							"    Fc(suc(t), e, y, t))",
						By(coefficient, decomposition))
					selected := arg.Have(
						"The new stage uses the shifted row at this site",
						"Fc(suc(t), e, y, t) = Fx(e, y(depth_site(&0)), y(depth_site(&(t + 1) * g)), t)",
						ByArith(active, factors))
					first := arg.Have(
						"Read the exponents on the first input block",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < k"},
							Conclusion: "PP(y(depth_site(&(t + 1) * g)), i) = " +
								"y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0))",
						},
						ByArith(projected))
					firstSum := arg.Have(
						"Sum these exponents",
						"Σ_{i<k} PP(y(depth_site(&(t + 1) * g)), i) = "+
							"Σ_{i<k} y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0))",
						BySets(
							first,
							At(
								nat_sum.Congruence,
								arg.Term("{i:num | i < k}"),
								arg.Term("λi:num. PP(y(depth_site(&(t + 1) * g)), i)"),
								arg.Term("λi:num. y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0))"))))
					second := arg.Have(
						"Read the exponents on the second input block",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < k"},
							Conclusion: "PP(y(depth_site(&(t + 1) * g)), k + i) = " +
								"y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * ((k + i) * (s + 1) + t) + 1, 0))",
						},
						ByArith(projected))
					secondSum := arg.Have(
						"Sum the second block",
						"Σ_{i<k} PP(y(depth_site(&(t + 1) * g)), k + i) = "+
							"Σ_{i<k} y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * ((k + i) * (s + 1) + t) + 1, 0))",
						BySets(
							second,
							At(
								nat_sum.Congruence,
								arg.Term("{i:num | i < k}"),
								arg.Term("λi:num. PP(y(depth_site(&(t + 1) * g)), k + i)"),
								arg.Term(
									"λi:num. y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * ((k + i) * (s + 1) + t) + 1, 0))"))))
					entries := arg.Have(
						"Read each power entry from the active label",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < 2 * k"},
							Conclusion: "power_query_entry(window_field(S, z), " +
								"    U(t, z), " +
								"    S.modulus(z), " +
								"    S.lift(z, e(i)), " +
								"    PP(y(depth_site(&(t + 1) * g)), i), " +
								"    (λi:num. " +
								"        COND(i < 2 * k, y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), 0))( " +
								"        i)) = " +
								"power_query_entry(window_field(S, z), " +
								"    U(t, z), " +
								"    S.modulus(z), " +
								"    S.lift(z, e(i)), " +
								"    y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0)), " +
								"    y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)))",
						},
						ByArith(projected))
					product := arg.Have(
						"Combine all the power entries",
						"module_sum(window_field(S, z).mul, "+
							"    window_field(S, z).one, "+
							"    {i:num | i < 2 * k}, "+
							"    λi:num. "+
							"        power_query_entry(window_field(S, z), "+
							"            U(t, z), "+
							"            S.modulus(z), "+
							"            S.lift(z, e(i)), "+
							"            PP(y(depth_site(&(t + 1) * g)), i), "+
							"            (λi:num. "+
							"                COND(i < 2 * k, "+
							"                    y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), "+
							"                    0))(i))) = "+
							"module_sum(window_field(S, z).mul, "+
							"    window_field(S, z).one, "+
							"    {i:num | i < 2 * k}, "+
							"    λi:num. "+
							"        power_query_entry(window_field(S, z), "+
							"            U(t, z), "+
							"            S.modulus(z), "+
							"            S.lift(z, e(i)), "+
							"            y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0)), "+
							"            y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0))))",
						BySets(
							entries,
							At(
								finite_sum.ModuleSumCongruence,
								arg.Term("window_field(S, z).mul"),
								arg.Term("window_field(S, z).one"),
								arg.Term("{i:num | i < 2 * k}"),
								arg.Term(
									"λi:num. "+
										"    power_query_entry(window_field(S, z), "+
										"        U(t, z), "+
										"        S.modulus(z), "+
										"        S.lift(z, e(i)), "+
										"        PP(y(depth_site(&(t + 1) * g)), i), "+
										"        (λi:num. "+
										"            COND(i < 2 * k, "+
										"                y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)), "+
										"                0))(i))"),
								arg.Term(
									"λi:num. "+
										"    power_query_entry(window_field(S, z), "+
										"        U(t, z), "+
										"        S.modulus(z), "+
										"        S.lift(z, e(i)), "+
										"        y(depth_site(&(t + 1) * g))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 1, 0)), "+
										"        y(depth_site(&0))(num_pair(2 * k + 3 * (i * (s + 1) + t) + 2, 0)))"))))
					arg.Do(separate.Rw())
					arg.Do(selected.Rw())
					arg.Do(shifted.Rw())
					arg.Do(source.Rw())
					arg.Do(By(product, firstSum, secondSum))
				})), Case(
				"Recover every restricted coefficient after relabelling",
				Derive(func(arg *Argument) {
					arg.Fix("exponent")
					arg.Fix("ζ")
					admissible := arg.Assume()
					choice := arg.Conjuncts(
						admissible,
						"The exponent vector lies in the finite range",
						"Each exponent is bounded by the assigned value",
						"The coefficient labels form an admissible pair")
					activeLabel := arg.Have(
						"Read the active label in the new stage",
						"y(depth_site(&(t + 1) * g)) ∈ Dg(suc(t))(e).labels(depth_site(&(t + 1) * g))",
						By(
							inputs,
							site,
							At(
								indexed_functions.IndexedFunctionsCoordinate,
								A,
								arg.Term("λj:(num → real). λk:num. 0"),
								arg.Term("Dg(suc(t))(e).labels"),
								arg.Term("depth_site(&(t + 1) * g)"),
								arg.Term("y"))))
					labels := arg.Have(
						"Only the active site changes its label set",
						"∀a:(num → real). "+
							"    Dg(suc(t))(e).labels(a) = COND(a = depth_site(&(t + 1) * g), LP, Dg(t)(e).labels(a))",
						By(At(sourceOn, arg.Term("e")), assigned))
					allowed := arg.Have(
						"The selected label lies in the prescribed power label set",
						"y(depth_site(&(t + 1) * g)) ∈ LP",
						By(activeLabel, labels))
					replacement := arg.Have(
						"The packed row gives a valid label in the preceding stage",
						"Φp(y(depth_site(&(t + 1) * g)), exponent, ζ) ∈ Dg(t)(e).labels(depth_site(&(t + 1) * g))",
						By(
							At(
								shiftedLabels,
								arg.Term("e"),
								arg.Term("y(depth_site(&(t + 1) * g))"),
								arg.Term("exponent"),
								arg.Term("ζ")),
							assigned,
							admissible,
							allowed))
					replaced := arg.Simplified(GroupPremises(
						labels,
						inputs,
						replacement,
						site,
						At(
							shift,
							A,
							arg.Term("depth_site(&(t + 1) * g)"),
							arg.Term("Dg(suc(t))(e).labels"),
							arg.Term("Dg(t)(e).labels"),
							LP,
							arg.Term("y"),
							arg.Term("Φp(y(depth_site(&(t + 1) * g)), exponent, ζ)"))))
					sites := arg.Simplified(GroupPremises(jump, At(DistinctDepths, g)))
					separation := arg.Conjuncts(
						sites,
						"Each chosen site differs from the origin",
						"The depth sites distinguish the indices")
					activeDistinct := arg.Have(
						"The active site is distinct from the origin",
						"depth_site(&(t + 1) * g) ≠ depth_site(&0)",
						By(At(separation[0], t)))
					originPreserved := arg.Have(
						"The replacement therefore preserves the origin label",
						"(λv:(num → real). "+
							"    COND(v = depth_site(&(t + 1) * g), Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), y(v)))( "+
							"    depth_site(&0)) = "+
							"y(depth_site(&0))",
						By(activeDistinct))
					products := arg.Have(
						"The relabelled factors all lie in the field",
						"originPart(e, y(depth_site(&0))) ∈ window_field(S, z).carrier ∧ "+
							"(∀j:num. "+
							"    j < s + 1 ⇒ "+
							"    Fc(t, "+
							"        e, "+
							"        λv:(num → real). "+
							"            COND(v = depth_site(&(t + 1) * g), "+
							"                Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), "+
							"                y(v)), "+
							"        j) ∈ "+
							"    window_field(S, z).carrier)",
						By(At(stages, t, arg.Term("e")), assigned, activeDistinct))
					same := arg.Have(
						"All other depth labels are unchanged",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j ≠ t"},
							Conclusion: "(λv:(num → real). " +
								"    COND(v = depth_site(&(t + 1) * g), Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), y(v)))( " +
								"    depth_site(&(j + 1) * g)) = " +
								"y(depth_site(&(j + 1) * g))",
						},
						By(separation[1]))
					unchanged := arg.Have(
						"Every other factor agrees with the reference factor",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < s + 1", "j ≠ t"},
							Conclusion: "Fc(t, " +
								"    e, " +
								"    λv:(num → real). " +
								"        COND(v = depth_site(&(t + 1) * g), Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), y(v)), " +
								"    j) = " +
								"Fc(t, e, y, j)",
						},
						Derive(func(arg *Argument) {
							arg.Fix("j")
							other := arg.Assume()
							arg.Do(factors.Rw())
							arg.Do(By(At(same, arg.Term("j")), other, originPreserved))
						}))
					factored := arg.Simplified(GroupPremises(
						fieldOn,
						unchanged,
						active,
						products,
						At(
							factor,
							arg.Term("window_field(S, z)"),
							s,
							t,
							arg.Term("originPart(e, y(depth_site(&0)))"),
							arg.Term(
								"Fc(t, "+
									"    e, "+
									"    λv:(num → real). "+
									"        COND(v = depth_site(&(t + 1) * g), Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), y(v)))"),
							arg.Term("Fc(t, e, y)"))))
					lifts := arg.Have(
						"Every lifted input belongs to the field",
						"∀i:num. i < 2 * k ⇒ S.lift(z, e(i)) ∈ window_field(S, z).carrier",
						By(At(coefficients, arg.Term("e")), assigned))
					diagonal := arg.Simplified(GroupPremises(
						fieldOn,
						active,
						positive,
						reindex,
						inputMultiplier,
						nonzero,
						outputMultiplier,
						scaling,
						lifts,
						unshifted,
						At(
							row,
							S,
							z,
							U,
							W,
							arg.Term("(&0, &1)"),
							arg.Term("(&0, &1)"),
							k,
							s,
							arg.Term("0"),
							arg.Term("0"),
							arg.Term("&0"),
							g,
							arg.Term("&0"),
							arg.Term("&0"),
							B,
							arg.Term("0"),
							arg.Term("λv:(num → real). 0"),
							arg.Term("{depth_site(&0)}"),
							arg.Term("{depth_site(&0)}"),
							V,
							V,
							γ,
							Fz,
							t,
							arg.Term("e"),
							arg.Term("y"),
							Φp)))
					rowData := arg.Conjuncts(
						diagonal,
						"Read the weighted convolution identity",
						"Read the packed coefficient formula")
					coefficient := arg.Have(
						"Evaluate the preceding stage at the relabelled assignment",
						"Dg(t)(e).coeff(λv:(num → real). "+
							"        COND(v = depth_site(&(t + 1) * g), "+
							"            Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), "+
							"            y(v))) = "+
							"window_field(S, z).mul(originPart(e, y(depth_site(&0))), "+
							"    module_sum(window_field(S, z).mul, "+
							"        window_field(S, z).one, "+
							"        {j:num | j < s + 1}, "+
							"        λj:num. "+
							"            Fc(t, "+
							"                e, "+
							"                λv:(num → real). "+
							"                    COND(v = depth_site(&(t + 1) * g), "+
							"                        Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), "+
							"                        y(v)), "+
							"                j)))",
						Derive(func(arg *Argument) {
							formula := arg.Have(
								"Read its coefficient formula for any valid assignment",
								Statement{
									Binders:    "∀y:((num → real) → num → num).",
									Hypotheses: []string{"y ∈ indexed_functions(A, λv:(num → real). λi:num. 0, Dg(t)(e).labels)"},
									Conclusion: "Dg(t)(e).coeff(y) = " +
										"window_field(S, z).mul(originPart(e, y(depth_site(&0))), " +
										"    module_sum(window_field(S, z).mul, " +
										"        window_field(S, z).one, " +
										"        {j:num | j < s + 1}, " +
										"        λj:num. Fc(t, e, y, j)))",
								},
								By(At(stages, t, arg.Term("e")), assigned))
							arg.Do(By(
								At(
									formula,
									arg.Term(
										"λv:(num → real). "+
											"    COND(v = depth_site(&(t + 1) * g), Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), y(v))")),
								originPreserved,
								replaced))
						}))
					common := arg.Have(
						"The relabelling preserves the common scalar",
						"window_field(S, z).mul(originPart(e, y(depth_site(&0))), "+
							"    module_sum(window_field(S, z).mul, "+
							"        window_field(S, z).one, "+
							"        {j:num | j < s + 1}, "+
							"        λj:num. "+
							"            Fc(t, "+
							"                e, "+
							"                λv:(num → real). "+
							"                    COND(v = depth_site(&(t + 1) * g), "+
							"                        Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), "+
							"                        y(v)), "+
							"                j))) = "+
							"window_field(S, z).mul(window_field(S, z).mul(originPart(e, y(depth_site(&0))), "+
							"        module_sum(window_field(S, z).mul, "+
							"            window_field(S, z).one, "+
							"            {j:num | j < s + 1 ∧ j ≠ t}, "+
							"            λj:num. Fc(t, e, y, j))), "+
							"    Fc(t, "+
							"        e, "+
							"        λv:(num → real). "+
							"            COND(v = depth_site(&(t + 1) * g), "+
							"                Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), "+
							"                y(v)), "+
							"        t))",
						By(factored))
					selected := arg.Have(
						"The active factor now uses the unshifted row",
						"Fc(t, "+
							"    e, "+
							"    λv:(num → real). "+
							"        COND(v = depth_site(&(t + 1) * g), Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), y(v)), "+
							"    t) = "+
							"Fz(e, y(depth_site(&0)), Φp(y(depth_site(&(t + 1) * g)), exponent, ζ), t)",
						ByArith(factors, active, originPreserved))
					arg.Do(By(
						coefficient,
						common,
						selected,
						At(rowData[1], arg.Term("PP(y(depth_site(&(t + 1) * g)))"), arg.Term("exponent"), arg.Term("ζ")),
						choice[2]))
				}))))
		})
	}),
})}
