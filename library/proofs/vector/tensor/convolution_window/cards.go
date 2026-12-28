// cards.go — the chapter's open statements: the blocks of a multidegree and
// the compensated action on the power indices of the copies of the inputs.

package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/registry"
)

var MultidegreeBlockActionCompensated = multidegreeBlockActionCompensatedThm{family.Add(registry.ProofEntry{
	Name: "MultidegreeBlockActionCompensated",
	Key:  "prop_c3e0d44d84fc96b4",
	Reading: "In a window system fix the input sectors and query lines. On one large set " +
		"of indices, take any positive number of copies, any block of total degrees, a cut " +
		"above all the degrees and a rear radius above all the depths. At each depth a finite " +
		"set Q contains every label supporting a nonzero coefficient. Unpacking the power " +
		"legs in copy order identifies Q bijectively with the tuples of weak compositions of " +
		"the input degrees. Integral changes of the copies of each input act by isometries on " +
		"every line. Using the same changes on all lines, integral maps at the remaining " +
		"sites compensate the action at any selection of lines in both directions.",
	Deps: []registry.EntryLike{
		index_placement.LabelUnpackPair,
		window_penalty.MonomialActionSpan,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowResidueRing,
		power_query.PowerQueryLinearChange,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀S:window_system(D). " +
			"∀I:(num → prod(real, real)). " +
			"∀u:(num → num → D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀σ:(num → num → real). " +
			"∀t:(num → real). " +
			"∀N s:num.",
		Hypotheses: []string{
			"window_system_on(H, p, S)",
			"∀a:num. a < N ⇒ fst(I(a)) < snd(I(a))",
			"∀j:num. j < s ⇒ &0 < t(j)",
			"∀j₁ j₂:num. j₁ < j₂ ∧ j₂ < s ⇒ t(j₁) ≠ t(j₂)",
			"∀a j:num. a < N ∧ j < s ⇒ &0 < σ(a, j) ∧ window_multiplier(S, u(a, j), σ(a, j))",
		},
		Conclusion: "{i:D | " +
			"    ∀n l:num. ∀m:(num → num → num). ∀r:real. " +
			"        0 < n ∧ (∀a j:num. a < N ∧ j < s ⇒ m(a, j) < l) ∧ (∀j:num. j < s ⇒ t(j) < r) ⇒ " +
			"        ∃Q:((num → real) → set(num → num)). ∃ψ:((num → real) → (num → num) → num → num → num). " +
			"            (∀j:num. " +
			"                j < s ⇒ " +
			"                finite(Q(depth_site(t(j)))) ∧ " +
			"                Q(depth_site(t(j))) ⊆ «cut»(i, n, m, l, r).labels(depth_site(t(j))) ∧ " +
			"                injective_on(Q(depth_site(t(j))), ψ(depth_site(t(j)))) ∧ " +
			"                image(ψ(depth_site(t(j))), Q(depth_site(t(j)))) = " +
			"                indexed_functions({a:num | a < N}, " +
			"                    λa:num. λc:num. 0, " +
			"                    λa:num. weak_compositions(n, m(a, j))) ∧ " +
			"                (∀α:(num → num). ∀a c:num. " +
			"                    α ∈ Q(depth_site(t(j))) ∧ a < N ∧ c < n ⇒ " +
			"                    ψ(depth_site(t(j)), α, a, c) = " +
			"                    label_unpack(α, c * (N + 3 * (N * s)) + N + 3 * (a * s + j) + 1, 0))) ∧ " +
			"            (∀y:((num → real) → num → num). ∀j:num. " +
			"                «cut»(i, n, m, l, r).coeff(y) ≠ window_field(S, i).zero ∧ j < s ⇒ " +
			"                y(depth_site(t(j))) ∈ Q(depth_site(t(j)))) ∧ " +
			"            (∀g:(num → num → num → set(prod((num → num) → complex, (num → num) → complex))). " +
			"                (∀a:num. " +
			"                    a < N ⇒ " +
			"                    g(a) ∈ " +
			"                    integral_changes(S.base(i), " +
			"                        tensor_valuation_ring(S.base(i), " +
			"                            fst(S.point(i)) ∩ S.base(i).carrier).carrier, " +
			"                        S.variables(i), " +
			"                        n)) ⇒ " +
			"                (∀j:num. " +
			"                    j < s ⇒ " +
			"                    valued_isometry(window_field(S, i), " +
			"                        window_valuation(S, i), " +
			"                        Q(depth_site(t(j))), " +
			"                        «action»(i, n, ψ, g, depth_site(t(j))))) ∧ " +
			"                (∀L:set(num). " +
			"                    L ⊆ {j:num | j < s} ⇒ " +
			"                    site_compensated(window_field(S, i), " +
			"                        window_valuation(S, i), " +
			"                        «sites»(r) ∖ «selected»(L), " +
			"                        site_act(field_ring(window_field(S, i)), " +
			"                            «selected»(L), " +
			"                            Q, " +
			"                            «action»(i, n, ψ, g), " +
			"                            «cut»(i, n, m, l, r)), " +
			"                        «cut»(i, n, m, l, r)) ∧ " +
			"                    site_compensated(window_field(S, i), " +
			"                        window_valuation(S, i), " +
			"                        «sites»(r) ∖ «selected»(L), " +
			"                        «cut»(i, n, m, l, r), " +
			"                        site_act(field_ring(window_field(S, i)), " +
			"                            «selected»(L), " +
			"                            Q, " +
			"                            «action»(i, n, ψ, g), " +
			"                            «cut»(i, n, m, l, r)))))} ∈ " +
			"S.filter",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λi:D. λn:num. λm:(num → num → num). λl:num. λr:real. " +
				"    cone_backed(window_field(S, i), " +
				"        cone_truncate(window_field(S, i), " +
				"            l, " +
				"            multidegree_block(window_field(S, i), " +
				"                cone_copies(window_field(S, i), " +
				"                    fresh_queries(window_field(S, i), " +
				"                        window_group(S, i), " +
				"                        I, " +
				"                        S.lift(i), " +
				"                        λb:num. λk:num. u(b, k, i), " +
				"                        S.modulus(i), " +
				"                        t, " +
				"                        N, " +
				"                        s), " +
				"                    n), " +
				"                λq:num. {c * (N + 3 * (N * s)) + N + 3 * q + 1 | c:num | c < n}, " +
				"                λq:num. m(div(q, s), rem(q, s)), " +
				"                N * s)), " +
				"        r)"},
			{Name: "sites", Text: "λr:real. " +
				"    {depth_site(&0)} ∪ " +
				"    {depth_site(t(j)) | j:num | j < s} ∪ " +
				"    {v:num → real | ∃a:num. a < N ∧ v ∈ sector_rear_points(I(a), r)}"},
			{Name: "selected", Text: "λL:set(num). {depth_site(t(j)) | j:num | j ∈ L}"},
			{Name: "action", Text: "λi:D. " +
				"λn:num. " +
				"λψ:((num → real) → (num → num) → num → num → num). " +
				"λg:(num → num → num → set(prod((num → num) → complex, (num → num) → complex))). " +
				"λv:(num → real). " +
				"λα:(num → num). " +
				"λγ:(num → num). " +
				"    module_sum(window_field(S, i).mul, " +
				"        window_field(S, i).one, " +
				"        {a:num | a < N}, " +
				"        λa:num. monomial_action(window_field(S, i), n, g(a), ψ(v, α, a), ψ(v, γ, a)))"},
		},
	},
		"The power legs of a line sit together at its depth, apart from the origin, from the other "+
			"depths and from the rear points on the square, and a label there with a nonzero coefficient "+
			"packs, for each input, n power indices whose sum is the degree of that input on the line, "+
			"below the level of the cut. LabelUnpackPair reads the power of each copy at its original "+
			"leg. Every tuple occurs by choosing the same indices on the error legs as on the power legs, "+
			"making every query entry a nonzero power of its multiplier times the modulus. The change g_a "+
			"of an input reduces to an invertible matrix over the ring of the index, so x ↦ g_a · x "+
			"permutes the assignments of its n copies, for all the inputs at once. Acting at every line "+
			"by the product over the inputs of the actions on monomials changes the arguments of the "+
			"powers of the input a to its multiplier times g_a applied to the lifts plus the modulus "+
			"times the error variables. At the origin substitute, for the error variables of each input "+
			"on each line, g_a⁻¹ applied to them plus the lifts of g_a · x less g_a applied to the lifts "+
			"of x, over the modulus: an integral substitution, determined by the taps there, that keeps "+
			"each total error degree at most the degree and so stays below the cut. Rename the taps at "+
			"the origin and at the rear points, each of which records all the copies of every input it "+
			"records. The result is the block again, reindexed. So the action at the selected lines, "+
			"followed by the action at the other lines, an integral map there, and by these maps, gives "+
			"back the block; the changes g_a⁻¹ give the other direction, the maps commuting with the "+
			"action. Each factor is an isometry by MonomialActionSpan, with the root of order one, and "+
			"the bijection carries the product of the inverses to the inverse of the product."),
})}

var MonomialActionProductSpan = monomialActionProductSpanThm{family.Add(registry.ProofEntry{
	Name: "MonomialActionProductSpan",
	Key:  "prop_ee45f4f4d703ed08",
	Reading: "At a price system above p, over a number field that contains a root of p of order " +
		"e, index the labels of a finite set by the tuples, over N inputs, of weak compositions into " +
		"n parts of a degree for each input. The integral changes of the n variables of each input, " +
		"chosen independently, act on these labels by the product of their actions on monomials, and " +
		"every matrix unit is a linear combination of these actions with coefficients of scalar value " +
		"at most the sum over the inputs of the bound for one input on the monomials of its degree.",
	Deps: []registry.EntryLike{
		window_penalty.MonomialActionSpan,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num.",
		Hypotheses: []string{
			"nat_prime(p)",
		},
		Conclusion: "∃B:real. " +
			"    &0 < B ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀t:real. " +
			"    ∀z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"    ∀E:field_ops(complex). " +
			"    ∀d:num. " +
			"    ∀w:(num → real). " +
			"    ∀e:num. " +
			"    ∀π:complex. " +
			"    ∀n N:num. " +
			"    ∀m:(num → num). " +
			"    ∀Q:set(num → num). " +
			"    ∀ψ:((num → num) → num → num → num). " +
			"        adelic_comparison(H) ∧ " +
			"        &0 < t ∧ " +
			"        z ∈ price_system(H, t, p) ∧ " +
			"        nf_host(E) ∧ " +
			"        0 < e ∧ " +
			"        π ∈ E.carrier ∧ " +
			"        monoid_pow(complex_mul, complex_of_real(&1), π, e) = complex_of_real(&p) ∧ " +
			"        0 < n ∧ " +
			"        finite(Q) ∧ " +
			"        injective_on(Q, ψ) ∧ " +
			"        image(ψ, Q) = " +
			"        indexed_functions({a:num | a < N}, " +
			"            λa:num. λc:num. 0, " +
			"            λa:num. weak_compositions(n, m(a))) ⇒ " +
			"        matrix_unit_span(multivariate_rational_field(E, d), " +
			"            gauss_valuation(E, d, snd(z), w), " +
			"            Q, " +
			"            {(λα:(num → num). λγ:(num → num). " +
			"                    module_sum(multivariate_rational_field(E, d).mul, " +
			"                        multivariate_rational_field(E, d).one, " +
			"                        {a:num | a < N}, " +
			"                        λa:num. " +
			"                            monomial_action(multivariate_rational_field(E, d), " +
			"                                n, " +
			"                                g(a), " +
			"                                ψ(α, a), " +
			"                                ψ(γ, a)))) | " +
			"                g:(num → num → num → set(prod((num → num) → complex, (num → num) → complex))) | " +
			"                ∀a:num. " +
			"                    a < N ⇒ " +
			"                    g(a) ∈ " +
			"                    integral_changes(E, " +
			"                        tensor_valuation_ring(E, fst(z) ∩ E.carrier).carrier, " +
			"                        d, " +
			"                        n)}, " +
			"            B * (t * log(&p)) * (Σ_{a<N} (&n * (&1 + log(&1 + &m(a) / &n)) + &m(a) / &e))))",
	},
		"Take the constant of MonomialActionSpan. For labels α and γ, write the matrix unit of each "+
			"input a at its compositions ψ(α, a) and ψ(γ, a) as a combination of actions of integral "+
			"changes, and choose one change for each action. Expanding the product over the inputs gives "+
			"a combination of the product actions of the tuples of chosen changes whose coefficients are "+
			"the products of the coefficients of the factors, of value at most the sum of the bounds; "+
			"group the tuples that give one action, the value being ultrametric. The product of the "+
			"matrix units is the matrix unit at α and γ, ψ being injective on the labels and every tuple "+
			"of compositions being the image of a label. With no input the unit is the one action."),
})}

var MultidegreeBlockNearValue = multidegreeBlockNearValueThm{family.Add(registry.ProofEntry{
	Name: "MultidegreeBlockNearValue",
	Key:  "prop_5b696febc65d7b47",
	Reading: "Take n copies of N fresh inputs with their queries from the origin on s lines, " +
		"and keep a total degree for each input and line on its n power legs. The block of every " +
		"choice of degrees is a context whose value at a radius is at most n times that of one " +
		"copy, and at a fixed radius, for every large n, the block of some choice of degrees " +
		"keeps n times the value of one copy up to an error that is small for each copy.",
	Deps: []registry.EntryLike{
		power_query.PowerQueryProbe,
		cone_product.ConeValueProduct,
		cone_restriction.ConeValueRestriction,
		cone_value.ConeTruncationLevels,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:(num → prod(real, real)). " +
			"∀τ:(num → A). " +
			"∀u:(num → num → A). " +
			"∀η:A. " +
			"∀t:(num → real). " +
			"∀N s:num. " +
			"∀r e:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"∀a:num. a < N ⇒ fst(I(a)) < snd(I(a))",
			"∀a j:num. a < N ∧ j < s ⇒ u(a, j) ∈ K.carrier ∧ u(a, j) ≠ K.zero ∧ ν(u(a, j)) < &0",
			"power_lift_on(K, ν, X, η, τ)",
			"&0 < r",
			"&0 < e",
		},
		Conclusion: "(∀n:num. ∀m:(num → num → num). " +
			"    0 < n ⇒ " +
			"    cone_context_on(K, ν, «block»(n, m)) ∧ " +
			"    cone_rear_value(K, p, «block»(n, m), r) ≤ &n * cone_rear_value(K, p, «queries», r)) ∧ " +
			"(∃n₀:num. ∀n:num. " +
			"    n₀ ≤ n ⇒ " +
			"    ∃m:(num → num → num). " +
			"        &n * (cone_rear_value(K, p, «queries», r) - e) ≤ cone_rear_value(K, p, «block»(n, m), r))",
		Abbrev: Abbrev{
			{Name: "queries", Text: "fresh_queries(K, X, I, τ, u, η, t, N, s)"},
			{Name: "block", Text: "λn:num. λm:(num → num → num). " +
				"    multidegree_block(K, " +
				"        cone_copies(K, «queries», n), " +
				"        λq:num. {c * (N + 3 * (N * s)) + N + 3 * q + 1 | c:num | c < n}, " +
				"        λq:num. m(div(q, s), rem(q, s)), " +
				"        N * s)"},
		},
	},
		"In the first copy take, for every input and line, the entry of its query at the power index "+
			"and the coefficient index both equal to the degree, and in the other copies the entries (0, "+
			"0): their product is a nonzero entry of the block at every assignment, and the taps and the "+
			"decay are those of the copies. A block is a coordinate projection of the copies, whose "+
			"value at a radius is n times that of one copy. For the last claim cut the context at a "+
			"level D that keeps its value at the radius up to a third of e. The n-th power of the cut is "+
			"the sum of its blocks over at most (n · D + 1) to the N · s choices of degrees, so by the "+
			"law of the soft maximum one of them has the value of the power up to the width of the sites "+
			"times N · s · log(n · D + 1), and the full block of those degrees dominates it."),
})}

var MultidegreeBlockDensity = multidegreeBlockDensityThm{family.Add(registry.ProofEntry{
	Name: "MultidegreeBlockDensity",
	Key:  "prop_21705cb524f626dc",
	Reading: "In a local limit system take n copies of N fresh inputs with their queries from the " +
		"origin on s lines of distinct positive depths, each at a positive score. The blocks that keep " +
		"nearly n times the value of one copy have, for every input and line, a total degree per copy " +
		"near the degree density of that line for that input: the negative of the derivative, in the " +
		"score of the line, of the capacity of the join of the queries of the input, the integral of the " +
		"inverse radius over the momenta of its sector at which that line is the highest and positive. " +
		"The closeness holds at all large radii on a large set of indices, for every number of copies.",
	Deps: []registry.EntryLike{
		MultidegreeBlockNearValue,
		momentum_profile.QueryBoseLaw,
		momentum_profile.VerticalExpressionCapacity,
		momentum_profile.CapacityMeasureDensity,
		tensor_window.WindowSystemLimit,
		tensor_window.WindowQueryProbe,
		cone_product.ConeValueProduct,
		cone_value.ConeValueLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t₀:real. " +
			"∀S:window_system(D). " +
			"∀I:(num → prod(real, real)). " +
			"∀u:(num → num → D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀σ:(num → num → real). " +
			"∀t:(num → real). " +
			"∀N s:num. " +
			"∀e:real.",
		Hypotheses: []string{
			"local_limit_system(H, p, t₀, S)",
			"∀a:num. a < N ⇒ fst(I(a)) < snd(I(a))",
			"∀j:num. j < s ⇒ &0 < t(j)",
			"∀j₁ j₂:num. j₁ < j₂ ∧ j₂ < s ⇒ t(j₁) ≠ t(j₂)",
			"∀a j:num. a < N ∧ j < s ⇒ &0 < σ(a, j) ∧ window_multiplier(S, u(a, j), σ(a, j))",
			"&0 < e",
		},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    {i:D | " +
			"        ∃r₀:real. ∀r:real. ∀n:num. ∀m:(num → num → num). " +
			"            r₀ ≤ r ∧ " +
			"            0 < n ∧ " +
			"            &n * " +
			"            (cone_rear_value(window_field(S, i), window_price(S, i), «queries»(i), r) - δ) ≤ " +
			"            cone_rear_value(window_field(S, i), " +
			"                window_price(S, i), " +
			"                multidegree_block(window_field(S, i), " +
			"                    cone_copies(window_field(S, i), «queries»(i), n), " +
			"                    λq:num. {c * (N + 3 * (N * s)) + N + 3 * q + 1 | c:num | c < n}, " +
			"                    λq:num. m(div(q, s), rem(q, s)), " +
			"                    N * s), " +
			"                r) ⇒ " +
			"            (∀a j:num. " +
			"                a < N ∧ j < s ⇒ " +
			"                «density»(a, j) - e ≤ &m(a, j) / &n ∧ &m(a, j) / &n ≤ «density»(a, j) + e)} ∈ " +
			"    S.filter",
		Abbrev: Abbrev{
			{Name: "queries", Text: "λi:D. " +
				"    fresh_queries(window_field(S, i), " +
				"        window_group(S, i), " +
				"        I, " +
				"        S.lift(i), " +
				"        λb:num. λk:num. u(b, k, i), " +
				"        S.modulus(i), " +
				"        t, " +
				"        N, " +
				"        s)"},
			{Name: "density", Text: "λa:num. λj:num. " +
				"    capacity_integral(I(a), " +
				"        λξ:(num → real). " +
				"            COND(σ(a, j) < t(j) * ξ(1) ∧ " +
				"                (∀k:num. k < s ∧ k ≠ j ⇒ t(k) * ξ(1) - σ(a, k) < t(j) * ξ(1) - σ(a, j)), " +
				"                &1 / ξ(1), " +
				"                &0))"},
		},
	},
		"Change the score of one line of one input by τ, multiplying its multiplier by a scalar of "+
			"valuation τ. Every entry of a block is multiplied by that scalar to the degree of the line "+
			"and input, so its value changes by exactly −τ times that degree, while it stays at most n "+
			"times the value of the changed context. Hence the value of the changed context less that of "+
			"the context is at least −τ · m(a, j) / n less δ for each copy. The inputs are independent, so "+
			"only the input a changes; as the radius grows its value becomes the capacity of the join of "+
			"its queries, the integral of the greatest of their profiles, up to seed values that vanish "+
			"along the ultrafilter. Taking τ of both signs bounds m(a, j) / n between two difference "+
			"quotients of that capacity, which tend to the density: the lines cross at single radii, which "+
			"the capacity measure does not charge. Take δ for the finitely many pairs at once."),
})}
