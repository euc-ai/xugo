// definitions.go — the chapter's definitional layer: the words of assignments
// of one empirical law in a tensor power of a context with its rear taps; a
// penalty on a leg indexed by the natural numbers and the loss of cone value
// it causes; the block of one total degree on several such legs, and the
// degree a copy of a query holds; matrices acting at sites of a tensor,
// compensation by integral maps at other sites, isometries, the span of the
// matrix units, and the action of a linear change of variables on the
// monomials of one degree; weak compositions with the mean at their first
// part, the geometric and the exponential law, and the penalty function of
// the marker.

package window_penalty

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// EmpiricalWordDef — the tensor of the first n assignments of the word w, for
// the context C with its rear taps at the radius r: the tensor product, over
// the copies i < n, of the term of C at the assignment w(i) times the basis
// tensor recording, at the rear points of each variable's sector, the letter
// w(i) gives that variable.
var EmpiricalWordDef = empiricalWordDefThm{family.Define(registry.DefEntry{
	Name:  "EmpiricalWordDef",
	Key:   "prop_fec598c5c4043cd0",
	Const: "empirical_word",
	Type: "ring_ops(A) → " +
		"cone_context(A) → " +
		"real → " +
		"(num → num → num) → " +
		"num → " +
		"site_tensor(A, num → real)",
	Equations: []string{
		"∀R:ring_ops(A). ∀C:cone_context(A). ∀r:real. ∀w:(num → num → num). " +
			"    empirical_word(R, C, r, w, 0) = site_unit⟨A:A, B:num → real⟩(R)",
		"∀R:ring_ops(A). ∀C:cone_context(A). ∀r:real. ∀w:(num → num → num). ∀m:num. " +
			"    empirical_word(R, C, r, w, suc(m)) = " +
			"    site_product(R, " +
			"        empirical_word(R, C, r, w, m), " +
			"        site_product(R, " +
			"            site_group(R, C.body(w(m)), C.site), " +
			"            site_word(R, " +
			"                λv:(num → real). {cone_rear_word(C, r, y, v) | y | y ∈ cone_assignments(C)}, " +
			"                cone_rear_word(C, r, w(m)))))",
	},
	Reading: "The scalars are those of a ring, so that the entries of a context may be " +
		"polynomials. The sum of these tensors over all the words of n assignments is, up to a " +
		"renaming of labels, the n-th tensor power of the tensor of the context with its rear taps.",
})}

// EmpiricalBlockDef — the part of the n-th tensor power of a context with its
// rear taps that the empirical law q keeps: the sum of the tensors of the
// words of n assignments in which each assignment y occurs q(y) times.
var EmpiricalBlockDef = empiricalBlockDefThm{family.Define(registry.DefEntry{
	Name:  "EmpiricalBlockDef",
	Key:   "prop_f079a6e8ae44806d",
	Const: "empirical_block",
	Type: "ring_ops(A) → " +
		"cone_context(A) → " +
		"real → " +
		"num → " +
		"((num → num) → num) → " +
		"site_tensor(A, num → real)",
	Equations: []string{
		"∀R:ring_ops(A). ∀C:cone_context(A). ∀r:real. ∀n:num. ∀q:((num → num) → num). " +
			"    empirical_block(R, C, r, n, q) = " +
			"    site_family_sum(R, " +
			"        {w:num → num → num | " +
			"            (∀i:num. i < n ⇒ w(i) ∈ cone_assignments(C)) ∧ " +
			"            (∀i:num. n ≤ i ⇒ w(i) = (λk:num. 0)) ∧ " +
			"            (∀y:(num → num). " +
			"                y ∈ cone_assignments(C) ⇒ card({i:num | i < n ∧ w(i) = y}) = q(y))}, " +
			"        λw:(num → num → num). empirical_word(R, C, r, w, n))",
	},
	Deps: []registry.EntryLike{EmpiricalWordDef},
	Reading: "It is read where the numbers q(y) of the assignments sum to n, and is then " +
		"a nonzero tensor: the rear taps tell the words apart. The law of the block is q(y) / " +
		"n. The block is defined by the context alone, so one block is read by every functional.",
})}

// PenaltyScaleDef — the context C with the penalty c on the leg j: the entry
// at the index i of that leg is multiplied by the scalar c(i).
var PenaltyScaleDef = penaltyScaleDefThm{family.Define(registry.DefEntry{
	Name:  "PenaltyScaleDef",
	Key:   "prop_707cc2d63342161",
	Const: "penalty_scale",
	Type:  "field_ops(A) → cone_context(A) → num → (num → A) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀j:num. ∀c:(num → A). " +
			"    penalty_scale(K, C, j, c) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs, " +
			"        C.site, " +
			"        λx:(num → num). " +
			"            site_tensor_of(C.body(x).labels, " +
			"                λy:(num → num → num). K.mul(c(y(j, 0)), C.body(x).coeff(y))))",
	},
	Reading: "The leg j carries the labels of numbers, and the index of a choice y of labels " +
		"on it is y(j, 0). The penalty does not depend on the assignment. With nonzero integral " +
		"scalars c(i) the penalized context is a context and its values are at most those of C.",
})}

// PenaltyLossDef — the loss of cone value, for the functional p, from the
// penalty c on the leg j of the context C.
var PenaltyLossDef = penaltyLossDefThm{family.Define(registry.DefEntry{
	Name:  "PenaltyLossDef",
	Key:   "prop_d999443539eaa6b4",
	Const: "penalty_loss",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_context(A) → " +
		"num → " +
		"(num → A) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀j:num. " +
			"∀c:(num → A). " +
			"    penalty_loss(K, p, C, j, c) = " +
			"    cone_value(K, p, C) - cone_value(K, p, penalty_scale(K, C, j, c))",
	},
	Deps: []registry.EntryLike{PenaltyScaleDef},
})}

// DegreeBlockDef — the block of total degree D of the context C on the legs
// of J: the entries whose indices on those legs have the sum D are kept and
// every other entry is zero.
var DegreeBlockDef = degreeBlockDefThm{family.Define(registry.DefEntry{
	Name:  "DegreeBlockDef",
	Key:   "prop_ff29f29a7728e6c0",
	Const: "degree_block",
	Type:  "field_ops(A) → cone_context(A) → set(num) → num → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀J:set(num). ∀D:num. " +
			"    degree_block(K, C, J, D) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs, " +
			"        C.site, " +
			"        λx:(num → num). " +
			"            site_tensor_of(C.body(x).labels, " +
			"                λy:(num → num → num). " +
			"                    COND(nat_sum(J, λj:num. y(j, 0)) = D, C.body(x).coeff(y), K.zero)))",
	},
	Reading: "J is a finite set of legs indexed by the natural numbers. For n copies of a " +
		"query side by side and J their power legs, the block keeps the products of powers of " +
		"total degree D: its power legs are indexed by the weak compositions of D into n parts.",
})}

// QueryDegreeDensityDef — the degree a copy of the query of height h at the
// score s holds on the sector I: the integral of 1 / r against the capacity
// measure over the momenta of the cone of radius r above s / h, which is the
// Bose measure of those momenta.
var QueryDegreeDensityDef = queryDegreeDensityDefThm{family.Define(registry.DefEntry{
	Name:  "QueryDegreeDensityDef",
	Key:   "prop_df2d0020f9c0bcd9",
	Const: "query_degree_density",
	Type:  "prod(real, real) → real → real → real",
	Equations: []string{
		"∀I:prod(real, real). ∀h s:real. " +
			"    query_degree_density(I, h, s) = " +
			"    capacity_integral(I, λξ:(num → real). COND(s < h * ξ(1), &1 / ξ(1), &0))",
	},
	Reading: "It is read at h > 0 and s > 0. The capacity of the query from a " +
		"floor to the height h above it at the score s is the integral of the positive " +
		"part of h − s / r, and this is the negative of its derivative in the score.",
})}

// SiteActDef — the tensor T with the matrices M(s) applied at the sites s of
// J, on the labels Q(s): the coefficient at a choice y of labels is the sum,
// over the choices u that agree with y off J and take labels of Q on J, of
// the product of the entries M(s, y(s), u(s)) times the coefficient of T at
// u; it is zero where y leaves Q at a site of J.
var SiteActDef = siteActDefThm{family.Define(registry.DefEntry{
	Name:  "SiteActDef",
	Key:   "prop_89264d6d428f18d",
	Const: "site_act",
	Type: "ring_ops(A) → " +
		"set(B) → " +
		"(B → set(num → num)) → " +
		"(B → (num → num) → (num → num) → A) → " +
		"site_tensor(A, B) → " +
		"site_tensor(A, B)",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀Q:(B → set(num → num)). " +
			"∀M:(B → (num → num) → (num → num) → A). " +
			"∀T:site_tensor(A, B). " +
			"    site_act(R, J, Q, M, T) = " +
			"    site_tensor_of(T.labels, " +
			"        λy:(B → num → num). " +
			"            COND(∀s:B. s ∈ J ⇒ y(s) ∈ Q(s), " +
			"                module_sum(R.add, " +
			"                    R.zero, " +
			"                    indexed_functions(J, y, Q), " +
			"                    λu:(B → num → num). " +
			"                        R.mul(module_sum(R.mul, R.one, J, λs:B. M(s, y(s), u(s))), " +
			"                            T.coeff(u))), " +
			"                R.zero))",
	},
	Reading: "J is a finite set of sites and each Q(s) a finite set of labels of T at s " +
		"outside which the coefficients of T vanish. The rows of a matrix index the result. A " +
		"diagonal rescaling by scalars c(s, u) is the action of λs u v. COND(u = v, c(s, u), R.zero).",
})}

// SiteCompensatedDef — the tensor X arises from the tensor Y by finitely
// many linear maps, each at one site of S with finitely many new labels and
// entries of K that are zero or have ν at most zero.
var SiteCompensatedDef = siteCompensatedDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCompensatedDef",
	Key:   "prop_25a5460e0e45fda6",
	Const: "site_compensated",
	Type:  "field_ops(A) → (A → real) → set(B) → site_tensor(A, B) → site_tensor(A, B) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀X Y:site_tensor(A, B). " +
			"    site_compensated(K, ν, S, X, Y) ⇔ " +
			"    reflexive_transitive_closure(λU:site_tensor(A, B). " +
			"        λV:site_tensor(A, B). " +
			"        ∃s:B. " +
			"        ∃L:set(num → num). " +
			"        ∃M:((num → num) → (num → num) → A). " +
			"            s ∈ S ∧ " +
			"            finite(L) ∧ " +
			"            (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
			"            U = site_map(field_ring(K), s, L, M, V), " +
			"        X, " +
			"        Y)",
	},
	Reading: "The maps sit at sites of S only. A matrix acting at a site outside S commutes " +
		"with them, so an action at distinguished sites that is compensated at the other sites " +
		"changes no value of a tensor functional, whatever is applied at the distinguished sites.",
})}

// ValuedIsometryDef — M is an isometry on the finite set Q of labels, for the
// field K with the valuation -ν: its entries on Q are integral, and some
// matrix with integral entries on Q is its inverse on both sides.
var ValuedIsometryDef = valuedIsometryDefThm{family.Define(registry.DefEntry{
	Name:  "ValuedIsometryDef",
	Key:   "prop_375991494ea8aca4",
	Const: "valued_isometry",
	Type:  "field_ops(A) → (A → real) → set(num → num) → ((num → num) → (num → num) → A) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀Q:set(num → num). ∀M:((num → num) → (num → num) → A). " +
			"    valued_isometry(K, ν, Q, M) ⇔ " +
			"    finite(Q) ∧ " +
			"    (∃N:((num → num) → (num → num) → A). ∀u v:(num → num). " +
			"        u ∈ Q ∧ v ∈ Q ⇒ " +
			"        M(u, v) ∈ K.carrier ∧ " +
			"        (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0) ∧ " +
			"        N(u, v) ∈ K.carrier ∧ " +
			"        (N(u, v) = K.zero ∨ ν(N(u, v)) ≤ &0) ∧ " +
			"        module_sum(K.add, K.zero, Q, λx:(num → num). K.mul(M(u, x), N(x, v))) = " +
			"        COND(u = v, K.one, K.zero) ∧ " +
			"        module_sum(K.add, K.zero, Q, λx:(num → num). K.mul(N(u, x), M(x, v))) = " +
			"        COND(u = v, K.one, K.zero))",
	},
})}

// MatrixUnitSpanDef — every matrix unit on the labels Q is a linear
// combination of finitely many matrices of the set W with coefficients of K
// that are zero or have ν at most e.
var MatrixUnitSpanDef = matrixUnitSpanDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixUnitSpanDef",
	Key:   "prop_a25850e57d32be34",
	Const: "matrix_unit_span",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"set(num → num) → " +
		"set((num → num) → (num → num) → A) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀Q:set(num → num). " +
			"∀W:set((num → num) → (num → num) → A). " +
			"∀e:real. " +
			"    matrix_unit_span(K, ν, Q, W, e) ⇔ " +
			"    ∀α γ:(num → num). " +
			"        α ∈ Q ∧ γ ∈ Q ⇒ " +
			"        ∃F:set((num → num) → (num → num) → A). ∃a:(((num → num) → (num → num) → A) → A). " +
			"            finite(F) ∧ " +
			"            F ⊆ W ∧ " +
			"            (∀M:((num → num) → (num → num) → A). " +
			"                M ∈ F ⇒ a(M) ∈ K.carrier ∧ (a(M) = K.zero ∨ ν(a(M)) ≤ e)) ∧ " +
			"            (∀u v:(num → num). " +
			"                u ∈ Q ∧ v ∈ Q ⇒ " +
			"                module_sum(K.add, " +
			"                    K.zero, " +
			"                    F, " +
			"                    λM:((num → num) → (num → num) → A). K.mul(a(M), M(u, v))) = " +
			"                COND(u = α ∧ v = γ, K.one, K.zero))",
	},
	Reading: "ν is the negative of the valuation, so e bounds the scalar values of " +
		"the coefficients: the valuations of the denominators the combination divides by.",
})}

// MonomialActionDef — the action of the matrix g, a linear change of n
// variables, on monomials: the entry at the exponent vectors α and γ is the
// coefficient of the monomial X^γ in the product of the powers α(r) of the
// linear forms Σ_s g(r, s) · X_s.
var MonomialActionDef = monomialActionDefThm{family.Define(registry.DefEntry{
	Name:  "MonomialActionDef",
	Key:   "prop_b28937a1414057f2",
	Const: "monomial_action",
	Type:  "field_ops(A) → num → (num → num → A) → (num → num) → (num → num) → A",
	Equations: []string{
		"∀K:field_ops(A). ∀n:num. ∀g:(num → num → A). ∀α γ:(num → num). " +
			"    monomial_action(K, n, g, α, γ) = " +
			"    monomial_eval(«polys», " +
			"        λr:num. " +
			"            module_sum(«polys».add, " +
			"                «polys».zero, " +
			"                {s:num | s < n}, " +
			"                λs:num. " +
			"                    «polys».mul(polynomial_algebra_const(field_ring(K), g(r, s)), " +
			"                        polynomial_algebra_var(field_ring(K), s))), " +
			"        α)(γ)",
	},
	Abbrev: Abbrev{
		{Name: "polys", Text: "polynomial_algebra_ring(field_ring(K), {i:num | i < n})"},
	},
	Reading: "On the exponent vectors of one total degree d, the weak compositions of d " +
		"into n parts, it is the matrix that sends the column of the monomials of degree d in a " +
		"vector v to the column of the same monomials in g · v. The matrices of a product are " +
		"multiplied, and the entries are polynomials with integer coefficients in those of g.",
})}

// WeakCompositionsDef — the weak compositions of D into n parts: the
// exponent vectors on the first n indices with the sum D.
var WeakCompositionsDef = weakCompositionsDefThm{family.Define(registry.DefEntry{
	Name:  "WeakCompositionsDef",
	Key:   "prop_5709e32a374bd313",
	Const: "weak_compositions",
	Type:  "num → num → set(num → num)",
	Equations: []string{
		"∀n D:num. " +
			"    weak_compositions(n, D) = " +
			"    {k:num → num | (∀l:num. n ≤ l ⇒ k(l) = 0) ∧ nat_sum({l:num | l < n}, k) = D}",
	},
	Reading: "They are the monomials of total degree D in n variables. " +
		"For n ≥ 1 there are binomial(D + n − 1, n − 1) of them, and with no " +
		"part there is one composition of zero and none of a positive number.",
})}

// CompositionMeanDef — the mean of the function h at the first part of a
// weak composition of D into n parts, every composition equally likely.
var CompositionMeanDef = compositionMeanDefThm{family.Define(registry.DefEntry{
	Name:  "CompositionMeanDef",
	Key:   "prop_35a80d41f91b6397",
	Const: "composition_mean",
	Type:  "num → num → (num → real) → real",
	Equations: []string{
		"∀n D:num. ∀h:(num → real). " +
			"    composition_mean(n, D, h) = " +
			"    real_sum(weak_compositions(n, D), λk:(num → num). h(k(0))) / &card(weak_compositions(n, D))",
	},
	Deps: []registry.EntryLike{WeakCompositionsDef},
	Reading: "The parts are exchangeable, so the mean over the " +
		"compositions of the sum of h over all the n parts is n times this number.",
})}

// GeometricLawMeanDef — the mean of the function h under the geometric law
// of mean a on the natural numbers, which gives k the mass (a / (1 + a))^k /
// (1 + a).
var GeometricLawMeanDef = geometricLawMeanDefThm{family.Define(registry.DefEntry{
	Name:  "GeometricLawMeanDef",
	Key:   "prop_d4edd39ff6de4cee",
	Const: "geometric_law_mean",
	Type:  "real → (num → real) → real",
	Equations: []string{
		"∀a:real. ∀h:(num → real). " +
			"    geometric_law_mean(a, h) = " +
			"    εs:real. real_sums(λk:num. h(k) * (a / (&1 + a)) ^ k / (&1 + a), s)",
	},
	Reading: "It is read at a ≥ 0 and a function of at most polynomial growth, where " +
		"the series converges. The law gives the numbers from k on the mass (a / (1 + a))^k.",
})}

// ExponentialLawMeanDef — the mean of the function h under the exponential
// law of mean one: the integral of h(y) · exp(−y) over the half line y ≥ 0.
var ExponentialLawMeanDef = exponentialLawMeanDefThm{family.Define(registry.DefEntry{
	Name:  "ExponentialLawMeanDef",
	Key:   "prop_88da53555be2e4fd",
	Const: "exponential_law_mean",
	Type:  "(real → real) → real",
	Equations: []string{
		"∀h:(real → real). " +
			"    exponential_law_mean(h) = lebesgue_integral(λy:real. COND(&0 ≤ y, h(y) * exp(-y), &0))",
	},
	Reading: "For a variable X of this law and m > 0 the " +
		"mean of f(m · X) is exponential_law_mean(λy. f(m * y)).",
})}

// PenaltyProfileDef — the penalty function of a marker with the mean degree
// m and the constant c: the positive part of τ · (log(τ / m) / 2 + c) at τ.
var PenaltyProfileDef = penaltyProfileDefThm{family.Define(registry.DefEntry{
	Name:  "PenaltyProfileDef",
	Key:   "prop_7b774effb3a8b8e3",
	Const: "penalty_profile",
	Type:  "real → real → real → real",
	Equations: []string{
		"∀m c τ:real. penalty_profile(m, c, τ) = max(τ * (log(τ / m) / &2 + c), &0)",
	},
	Reading: "It is read at m > 0 and τ ≥ 0 and vanishes at zero. The term τ " +
		"· log τ is what bounds the logarithm of every penalized power of an input " +
		"by a multiple of the square of the input, whatever the index of the power.",
})}

// IntegralChangesDef — the integral changes of n variables over the number
// field E at the valuation ring O, as matrices of constants of the field of
// rational functions in d variables over E: the matrices whose entries are
// elements of O and that have, on the first n indices, an inverse with
// entries in O.
var IntegralChangesDef = integralChangesDefThm{family.Define(registry.DefEntry{
	Name:  "IntegralChangesDef",
	Key:   "prop_b8958472f78b3f95",
	Const: "integral_changes",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"num → " +
		"num → " +
		"set(num → num → set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀E:field_ops(complex). ∀O:set(complex). ∀d n:num. " +
			"    integral_changes(E, O, d, n) = " +
			"    {g:num → num → set(prod((num → num) → complex, (num → num) → complex)) | " +
			"        ∃a b:(num → num → complex). " +
			"            (∀r s:num. a(r, s) ∈ O ∧ b(r, s) ∈ O) ∧ " +
			"            (∀r s:num. " +
			"                r < n ∧ s < n ⇒ " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {l:num | l < n}, " +
			"                    λl:num. a(r, l) * b(l, s)) = " +
			"                COND(r = s, complex_of_real(&1), complex_of_real(&0)) ∧ " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {l:num | l < n}, " +
			"                    λl:num. b(r, l) * a(l, s)) = " +
			"                COND(r = s, complex_of_real(&1), complex_of_real(&0))) ∧ " +
			"            (∀r s:num. " +
			"                g(r, s) = " +
			"                polynomial_fraction(E, d, polynomial_algebra_const(field_ring(E), a(r, s))))}",
	},
	Reading: "O is the ring of the elements of E integral at a place. These are " +
		"the changes of variables among n copies of an input that reduce to invertible " +
		"matrices over a ring of residues, and their actions on monomials are isometries.",
})}

// MultidegreeBlockDef — the block of the context C of the total degrees
// D(q) on the sets J(q) of legs, for the numbers q below k: the entries whose
// indices on the legs of each J(q) have the sum D(q) are kept and every other
// entry is zero.
var MultidegreeBlockDef = multidegreeBlockDefThm{family.Define(registry.DefEntry{
	Name:  "MultidegreeBlockDef",
	Key:   "prop_e278b7efa12e6fce",
	Const: "multidegree_block",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"(num → set(num)) → " +
		"(num → num) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀J:(num → set(num)). ∀D:(num → num). " +
			"    multidegree_block(K, C, J, D, 0) = C",
		"∀K:field_ops(A). ∀C:cone_context(A). ∀J:(num → set(num)). ∀D:(num → num). ∀k:num. " +
			"    multidegree_block(K, C, J, D, suc(k)) = " +
			"    degree_block(K, multidegree_block(K, C, J, D, k), J(k), D(k))",
	},
	Reading: "For n copies of the queries of several inputs on several lines, with J(q) " +
		"the n power legs of one input on one line, the block keeps the products of powers of a " +
		"fixed total degree for each input and line: the power legs of a line are then indexed " +
		"by the tuples, over the inputs, of weak compositions of those degrees into n parts.",
})}
