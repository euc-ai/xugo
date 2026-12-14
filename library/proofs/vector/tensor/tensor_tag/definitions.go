package tensor_tag

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TagConvolutionDef = tagConvolutionDefThm{family.Define(registry.DefEntry{
	Name:  "TagConvolutionDef",
	Key:   "prop_5865b53d1a4b5743",
	Deps:  []registry.EntryLike{},
	Const: "tag_convolution",
	Type:  "((num → real) → real) → ((num → real) → real) → ((num → real) → real) → bool",
	Equations: []string{
		"∀f:((num → real) → real). ∀g:((num → real) → real). ∀h:((num → real) → real). " +
			"    tag_convolution(f, g, h) ⇔ " +
			"    ∀P:(num → real). " +
			"        real_has_inf( " +
			"            {a:real | ∃Q R:(num → real). (∀i:num. Q(i) + R(i) = P(i)) ∧ a = f(Q) + g(R)}, h(P))",
	},
})}

var TagRulesDef = tagRulesDefThm{family.Define(registry.DefEntry{
	Name: "TagRulesDef",
	Key:  "prop_f519f3cfc80383ef",
	Deps: []registry.EntryLike{
		TagConvolutionDef,
	},
	Const: "tag_rules",
	Type: "ring_ops(A) → " +
		"num → " +
		"num → " +
		"(A → ((num → real) → real) → bool) → " +
		"(A → ((num → real) → real) → bool) → " +
		"(A → num → ((num → real) → real) → bool) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀p:num. " +
			"∀read:(A → ((num → real) → real) → bool). " +
			"∀tap:(A → ((num → real) → real) → bool). " +
			"∀C:(A → num → ((num → real) → real) → bool). " +
			"    tag_rules(R, m, p, read, tap, C) ⇔ " +
			"    (∀x:A. ∀i:num. ∀f:((num → real) → real). i ≤ m ∧ read(x, f) ⇒ C(x, i, f)) ∧ " +
			"    (∀x:A. ∀f:((num → real) → real). " +
			"        x ∈ R.carrier ∧ read(monoid_pow(R.mul, R.one, x, p), f) ⇒ " +
			"        C(x, 1, λP:(num → real). f(λj:num. &p * P(j)) / &p)) ∧ " +
			"    (∀x y:A. ∀i:num. ∀f g:((num → real) → real). " +
			"        C(x, i, f) ∧ C(y, i, g) ⇒ C(R.add(x, y), i, λP:(num → real). min(f(P), g(P)))) ∧ " +
			"    (∀x y:A. ∀i:num. ∀f g h:((num → real) → real). " +
			"        C(x, i, f) ∧ tap(y, g) ∧ tag_convolution(f, g, h) ⇒ C(R.mul(x, y), i, h)) ∧ " +
			"    (∀x y:A. ∀i j:num. ∀f g h u v w:((num → real) → real). " +
			"        C(x, i, f) ∧ " +
			"        C(y, j, g) ∧ " +
			"        i + j ≤ m ∧ " +
			"        tap(x, u) ∧ " +
			"        tap(y, v) ∧ " +
			"        tag_convolution(f, v, h) ∧ " +
			"        tag_convolution(u, g, w) ⇒ " +
			"        C(R.mul(x, y), " +
			"            i + j, " +
			"            λP:(num → real). min(h(P), min(w(P), u(λl:num. real_of_num(0)) + v(P))))) ∧ " +
			"    (∀x:A. ∀i:num. ∀f g:((num → real) → real). " +
			"        C(x, i, f) ∧ C(x, i, g) ⇒ C(x, i, λP:(num → real). max(f(P), g(P)))) ∧ " +
			"    (∀x:A. ∀i:num. ∀f g:((num → real) → real). " +
			"        C(x, i, f) ∧ (∀P:(num → real). g(P) ≤ f(P)) ⇒ C(x, i, g))",
	},
})}

var TagCertificateDef = tagCertificateDefThm{family.Define(registry.DefEntry{
	Name: "TagCertificateDef",
	Key:  "prop_8c55d0cf327dd297",
	Deps: []registry.EntryLike{
		TagRulesDef,
	},
	Const: "tag_certificate",
	Type: "ring_ops(A) → " +
		"num → " +
		"num → " +
		"(A → ((num → real) → real) → bool) → " +
		"(A → ((num → real) → real) → bool) → " +
		"A → " +
		"num → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀p:num. " +
			"∀read:(A → ((num → real) → real) → bool). " +
			"∀tap:(A → ((num → real) → real) → bool). " +
			"∀x:A. " +
			"∀i:num. " +
			"∀f:((num → real) → real). " +
			"    tag_certificate(R, m, p, read, tap, x, i, f) ⇔ " +
			"    ∀C:(A → num → ((num → real) → real) → bool). tag_rules(R, m, p, read, tap, C) ⇒ C(x, i, f)",
	},
})}

var VirtualProgramDef = virtualProgramDefThm{family.Define(registry.DefEntry{
	Name:  "VirtualProgramDef",
	Key:   "prop_e3bb894fb3e9f9d2",
	Deps:  []registry.EntryLike{},
	Const: "virtual_program",
	Type: "num → " +
		"(num → ((num → real) → real)) → " +
		"(num → ((num → real) → real)) → " +
		"(num → ((num → real) → real) → bool) → " +
		"bool",
	Equations: []string{
		"∀n:num. " +
			"∀f:(num → ((num → real) → real)). " +
			"∀g:(num → ((num → real) → real)). " +
			"∀read:(num → ((num → real) → real) → bool). " +
			"    virtual_program(n, f, g, read) ⇔ " +
			"    ∀i:num. i < n ⇒ read(i, g(i)) ∧ f(i, λj:num. real_of_num(0)) < g(i, λj:num. real_of_num(0))",
	},
})}

var TagCoeffDef = tagCoeffDefThm{family.Define(registry.DefEntry{
	Name:  "TagCoeffDef",
	Key:   "prop_c3e9d8ef5e0ac270",
	Deps:  []registry.EntryLike{},
	Const: "tag_coeff",
	Type:  "complex → num → complex",
	Equations: []string{
		"∀u:complex. ∀j:num. " +
			"    tag_coeff(u, j) = " +
			"    monoid_pow(complex_mul, complex_of_real(&1), u, j) / complex_of_real(&factorial(j))",
	},
})}

var TagSlopeDef = tagSlopeDefThm{family.Define(registry.DefEntry{
	Name:  "TagSlopeDef",
	Key:   "prop_82b1df0ecd90eea8",
	Deps:  []registry.EntryLike{},
	Const: "tag_slope",
	Type:  "field_ops(complex) → set(complex) → num → num → ((num → num) → complex) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀v:set(complex). ∀p:num. ∀s:num. ∀Z:((num → num) → complex). " +
			"    tag_slope(K, v, p, s, Z) ⇔ " +
			"    ∀a:(num → num). " +
			"        Z(a) ≠ complex_of_real(&0) ⇒ " +
			"        Z(a) ∈ K.carrier ∧ &a(s) * (&p - &1) * log(&p) / &p ^ 2 ≤ -nf_log_abs(K, v, Z(a))",
	},
})}

var TagPlaceDef = tagPlaceDefThm{family.Define(registry.DefEntry{
	Name:  "TagPlaceDef",
	Key:   "prop_68808dc81a0a23de",
	Deps:  []registry.EntryLike{},
	Const: "tag_place",
	Type:  "field_ops(complex) → set(complex) → num → complex → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀v:set(complex). ∀p:num. ∀u:complex. " +
			"    tag_place(K, v, p, u) ⇔ " +
			"    nf_host(K) ∧ " +
			"    nat_prime(p) ∧ " +
			"    v ∈ nf_above(K, p) ∧ " +
			"    u ∈ K.carrier ∧ " +
			"    monoid_pow(complex_mul, complex_of_real(&1), u, p - 1) = -complex_of_real(&p)",
	},
})}

var TagSignalsDef = tagSignalsDefThm{family.Define(registry.DefEntry{
	Name:  "TagSignalsDef",
	Key:   "prop_aa605557a3ed8c79",
	Deps:  []registry.EntryLike{},
	Const: "tag_signals",
	Type:  "ring_ops(complex) → set(num) → set(num) → ring_ops((num → (num → num) → complex))",
	Equations: []string{
		"∀R:ring_ops(complex). ∀E:set(num). ∀I:set(num). " +
			"    tag_signals(R, E, I) = " +
			"    mk_ring(fun_add(polynomial_algebra_ring(R, I).add), " +
			"        (λe:num. polynomial_algebra_ring(R, I).zero), " +
			"        fun_neg(polynomial_algebra_ring(R, I).neg), " +
			"        (λx y:(num → (num → num) → complex). λe:num. " +
			"            polynomial_algebra_ring(R, I).mul(x(e), y(e))), " +
			"        (λe:num. polynomial_algebra_const(R, COND(e ∈ E, R.one, R.zero))), " +
			"        fun_add(polynomial_algebra_ring(R, I).sub), " +
			"        {x:(num → (num → num) → complex) | " +
			"            (∀e:num. " +
			"                x(e) ∈ polynomial_algebra_ring(R, I).carrier ∧ " +
			"                (e ∉ E ⇒ x(e) = polynomial_algebra_ring(R, I).zero))})",
	},
})}

var TagLabelDef = tagLabelDefThm{family.Define(registry.DefEntry{
	Name:  "TagLabelDef",
	Key:   "prop_c7370c8579d30813",
	Deps:  []registry.EntryLike{},
	Const: "tag_label",
	Type:  "set(num) → (num → complex) → (num → (num → num) → complex)",
	Equations: []string{
		"∀E:set(num). ∀x:(num → complex). " +
			"    tag_label(E, x) = " +
			"    λe:num. polynomial_algebra_const(complex_ring, COND(e ∈ E, x(e), complex_of_real(&0)))",
	},
})}

var TagRowDef = tagRowDefThm{family.Define(registry.DefEntry{
	Name:  "TagRowDef",
	Key:   "prop_2f52bb97d6995995",
	Deps:  []registry.EntryLike{},
	Const: "tag_row",
	Type:  "set(num) → num → (num → (num → num) → complex)",
	Equations: []string{
		"∀E:set(num). ∀i:num. " +
			"    tag_row(E, i) = " +
			"    λe:num. " +
			"        COND(e ∈ E, polynomial_algebra_var(complex_ring, i), λa:(num → num). complex_of_real(&0))",
	},
})}

var TagRowsDef = tagRowsDefThm{family.Define(registry.DefEntry{
	Name:  "TagRowsDef",
	Key:   "prop_3f9a1f2d2f851c46",
	Deps:  []registry.EntryLike{},
	Const: "tag_rows",
	Type: "prod(set(prod(num, (num → real))), " +
		"    set(prod((num → (num → num) → complex), (num → real)))) → " +
		"set(num)",
	Equations: []string{
		"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"    tag_rows(T) = image(fst, fst(T))",
	},
})}

var TagFormDef = tagFormDefThm{family.Define(registry.DefEntry{
	Name:  "TagFormDef",
	Key:   "prop_ee7b778cfa7f3413",
	Deps:  []registry.EntryLike{},
	Const: "tag_form",
	Type:  "(num → real) → (num → real) → real",
	Equations: []string{
		"∀a:(num → real). ∀X:(num → real). tag_form(a, X) = a(0) * X(0) + a(1) * X(1) + a(2)",
	},
})}

var TagIncludedDef = tagIncludedDefThm{family.Define(registry.DefEntry{
	Name:  "TagIncludedDef",
	Key:   "prop_7b6d85b92dbf0bda",
	Deps:  []registry.EntryLike{},
	Const: "tag_included",
	Type: "prod(set(prod(num, (num → real))), " +
		"    set(prod((num → (num → num) → complex), (num → real)))) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"bool",
	Equations: []string{
		"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀U:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"    tag_included(T, U) ⇔ fst(T) ⊆ fst(U) ∧ snd(T) ⊆ snd(U)",
	},
})}

var TagTableDef = tagTableDefThm{family.Define(registry.DefEntry{
	Name:  "TagTableDef",
	Key:   "prop_ff650965cabe68dd",
	Deps:  []registry.EntryLike{},
	Const: "tag_table",
	Type: "prod(set(prod(num, (num → real))), " +
		"    set(prod((num → (num → num) → complex), (num → real)))) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → (num → (num → num) → complex)) → " +
		"(num → (num → real)) → " +
		"bool",
	Equations: []string{
		"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀A:(num → (num → (num → num) → complex)). " +
			"∀u:(num → (num → real)). " +
			"    tag_table(T, I, J, A, u) ⇔ " +
			"    finite(I) ∧ " +
			"    finite(J) ∧ " +
			"    I ∩ J = ∅ ∧ " +
			"    fst(T) = image(λi:num. (i, u(i)), I) ∧ " +
			"    snd(T) = image(λj:num. (A(j), u(j)), J)",
	},
})}

var TagCoefficientsDef = tagCoefficientsDefThm{family.Define(registry.DefEntry{
	Name:  "TagCoefficientsDef",
	Key:   "prop_5a57ab1f7ffc581f",
	Deps:  []registry.EntryLike{},
	Const: "tag_coefficients",
	Type: "set(num) → " +
		"set(num) → " +
		"(num → (num → (num → num) → complex)) → " +
		"(num → ((num → num) → complex)) → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"site_tensor(complex, num)",
	Equations: []string{
		"∀I:set(num). " +
			"∀J:set(num). " +
			"∀A:(num → (num → (num → num) → complex)). " +
			"∀W:(num → ((num → num) → complex)). " +
			"∀N:num. " +
			"∀d:(num → num). " +
			"∀e:(num → num). " +
			"    tag_coefficients(I, J, A, W, N, d, e) = " +
			"    site_tensor_of(λi:num. COND(i ∈ I ∪ J, sector_labels(N, d, i), {λk:num. 0}), " +
			"        λy:(num → num → num). " +
			"            COND(y ∈ indexed_functions(I ∪ J, λi:num. λk:num. 0, sector_labels(N, d)), " +
			"                module_sum(complex_mul, " +
			"                    complex_of_real(&1), " +
			"                    {k:num | k < N}, " +
			"                    λk:num. " +
			"                        formal_series_ring(complex_ring, I).mul(W(e(k)), " +
			"                            module_sum(formal_series_ring(complex_ring, I).mul, " +
			"                                formal_series_ring(complex_ring, I).one, " +
			"                                J, " +
			"                                λj:num. " +
			"                                    monoid_pow(formal_series_ring(complex_ring, I).mul, " +
			"                                        formal_series_ring(complex_ring, I).one, " +
			"                                        A(j, e(k)), " +
			"                                        y(j, k))), " +
			"                            λi:num. COND(i ∈ I, y(i, k), 0))), " +
			"                complex_of_real(&0)))",
	},
})}

var TagUnitDef = tagUnitDefThm{family.Define(registry.DefEntry{
	Name:  "TagUnitDef",
	Key:   "prop_117418786092ec5f",
	Deps:  []registry.EntryLike{},
	Const: "tag_unit",
	Type:  "num → real",
	Equations: []string{
		"∀p:num. tag_unit(p) = (&p - &1) * log(&p) / &p ^ 2",
	},
})}

var TagEnvelopeDef = tagEnvelopeDefThm{family.Define(registry.DefEntry{
	Name:  "TagEnvelopeDef",
	Key:   "prop_1722a731709c4811",
	Deps:  []registry.EntryLike{},
	Const: "tag_envelope",
	Type: "num → " +
		"(num → (num → (num → num) → complex)) → " +
		"(num → ((num → real) → real)) → " +
		"(num → (num → num) → complex) → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀N:num. " +
			"∀x:(num → (num → (num → num) → complex)). " +
			"∀f:(num → ((num → real) → real)). " +
			"∀y:(num → (num → num) → complex). " +
			"∀X:(num → real). " +
			"    tag_envelope(N, x, f, y, X) = " +
			"    sup({real_of_num(0)} ∪ image(λi:num. f(i, X), {i:num | i < N ∧ x(i) = y}))",
	},
})}

var TagPhaseDef = tagPhaseDefThm{family.Define(registry.DefEntry{
	Name: "TagPhaseDef",
	Key:  "prop_eb4dec16e503dbd7",
	Deps: []registry.EntryLike{
		TagCoeffDef,
	},
	Const: "tag_phase",
	Type:  "set(num) → complex → ((num → num) → complex) → (num → num) → complex",
	Equations: []string{
		"∀I:set(num). ∀u:complex. ∀X:((num → num) → complex). ∀a:(num → num). " +
			"    tag_phase(I, u, X, a) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {j:num | j ≤ iterated_op((λi k:num. i + k), I, a)}, " +
			"        λj:num. " +
			"            tag_coeff(u, j) * " +
			"            monoid_pow(formal_series_ring(complex_ring, I).mul, " +
			"                formal_series_ring(complex_ring, I).one, " +
			"                X, " +
			"                j, " +
			"                a))",
	},
})}

var TagDiagonalDef = tagDiagonalDefThm{family.Define(registry.DefEntry{
	Name: "TagDiagonalDef",
	Key:  "prop_4271038952ed032",
	Deps: []registry.EntryLike{
		TagCoeffDef,
	},
	Const: "tag_diagonal",
	Type: "complex → " +
		"num → " +
		"site_tensor(complex, num → real) → " +
		"(num → real) → " +
		"site_tensor(complex, num → real)",
	Equations: []string{
		"∀w:complex. ∀N:num. ∀X:site_tensor(complex, num → real). ∀a:(num → real). " +
			"    tag_diagonal(w, N, X, a) = " +
			"    site_map(complex_ring, " +
			"        a, " +
			"        X.labels(a), " +
			"        λi j:(num → num). " +
			"            COND(i = j, " +
			"                module_sum(complex_mul, " +
			"                    complex_of_real(&1), " +
			"                    {s:num | s < N}, " +
			"                    λs:num. tag_coeff(w, i(s))), " +
			"                complex_of_real(&0)), " +
			"        X)",
	},
})}

var TagPairDef = tagPairDefThm{family.Define(registry.DefEntry{
	Name: "TagPairDef",
	Key:  "prop_e03e42671bcfae3a",
	Deps: []registry.EntryLike{
		TagRowDef,
	},
	Const: "tag_pair",
	Type: "set(num) → " +
		"set(num) → " +
		"(num → (num → real)) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"bool",
	Equations: []string{
		"∀I:set(num). " +
			"∀J:set(num). " +
			"∀u:(num → (num → real)). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"    tag_pair(I, J, u, T) ⇔ " +
			"    finite(I) ∧ " +
			"    finite(J) ∧ " +
			"    I ∩ J = ∅ ∧ " +
			"    0 ∉ I ∪ J ∧ " +
			"    1 ∉ I ∪ J ∧ " +
			"    &0 < u(0, 2) + u(1, 2) ∧ " +
			"    (∀i:num. (i ∈ I ⇒ u(i, 2) < u(0, 2)) ∧ (i ∈ J ⇒ u(i, 2) < u(1, 2))) ∧ " +
			"    fst(T) = {(0, u(0)), (1, u(1))} ∧ " +
			"    snd(T) = image(λi:num. (tag_row({0}, COND(i ∈ I, 0, 1)), u(i)), I ∪ J)",
	},
})}

var TagSystemDef = tagSystemDefThm{family.Define(registry.DefEntry{
	Name: "TagSystemDef",
	Key:  "prop_9583034f435aa6d",
	Deps: []registry.EntryLike{
		TagRowsDef,
		TagSignalsDef,
	},
	Const: "tag_system",
	Type: "ring_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"    tag_system(R, E, V, T) ⇔ " +
			"    centered_labels(E, V) ∧ " +
			"    finite(fst(T)) ∧ " +
			"    finite(snd(T)) ∧ " +
			"    (∀i:num. ∀a b:(num → real). (i, a) ∈ fst(T) ∧ (i, b) ∈ fst(T) ⇒ a = b) ∧ " +
			"    (∀x:(num → (num → num) → complex). ∀a:(num → real). " +
			"        (x, a) ∈ snd(T) ⇒ x ∈ tag_signals(R, E, tag_rows(T)).carrier)",
	},
})}

var TagAtDef = tagAtDefThm{family.Define(registry.DefEntry{
	Name: "TagAtDef",
	Key:  "prop_93322cd56f191185",
	Deps: []registry.EntryLike{
		TagFormDef,
		TagLabelDef,
		TagRowDef,
		TagRowsDef,
		TagSignalsDef,
	},
	Const: "tag_at",
	Type: "ring_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"(num → (num → num) → complex) → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀x:(num → (num → num) → complex). " +
			"∀a:(num → real). " +
			"    tag_at(R, E, V, T, x, a) ⇔ " +
			"    ∀C:((num → (num → num) → complex) → (num → real) → bool). " +
			"        (∀y:(num → (num → num) → complex). ∀u:(num → real). (y, u) ∈ snd(T) ⇒ C(y, u)) ∧ " +
			"        (∀i:num. ∀u:(num → real). (i, u) ∈ fst(T) ⇒ C(tag_row(E, i), u)) ∧ " +
			"        (∀w:(num → complex). ∀u:(num → real). " +
			"            image(w, E) ⊆ R.carrier ∧ " +
			"            u(2) = &0 ∧ " +
			"            label_holds(E, V, (λi:num. COND(i < 2, u(i), &0)), w) ⇒ " +
			"            C(tag_label(E, w), u)) ∧ " +
			"        (∀y:(num → (num → num) → complex). ∀u:(num → real). ∀A:set(num → real). " +
			"            finite(A) ∧ " +
			"            A ≠ ∅ ∧ " +
			"            (∀b:(num → real). b ∈ A ⇒ C(y, b)) ∧ " +
			"            (∀X:(num → real). tag_form(u, X) ≤ tap_maximum(A, X)) ⇒ " +
			"            C(y, u)) ∧ " +
			"        (∀y z:(num → (num → num) → complex). ∀u b d:(num → real). " +
			"            C(y, u) ∧ C(z, b) ∧ u(0) = b(0) ∧ u(1) = b(1) ∧ d(0) = u(0) ∧ d(1) = u(1) ⇒ " +
			"            (u(2) = b(2) ⇒ C(tag_signals(R, E, tag_rows(T)).add(y, z), u)) ∧ " +
			"            (d(2) = u(2) + b(2) ⇒ C(tag_signals(R, E, tag_rows(T)).mul(y, z), d))) ⇒ " +
			"        C(x, a)",
	},
})}

var TagMaskDef = tagMaskDefThm{family.Define(registry.DefEntry{
	Name: "TagMaskDef",
	Key:  "prop_47d13d67ea487b59",
	Deps: []registry.EntryLike{
		TagFormDef,
		TagRowDef,
		TagRowsDef,
		TagSignalsDef,
	},
	Const: "tag_mask",
	Type: "set(num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"(num → (num → num) → complex) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → (num → real)) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀E:set(num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀x:(num → (num → num) → complex). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀u:(num → (num → real)). " +
			"∀U:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀f:((num → real) → real). " +
			"    tag_mask(E, T, x, I, J, a, u, U, f) ⇔ " +
			"    finite(I) ∧ " +
			"    finite(J) ∧ " +
			"    I ∩ tag_rows(T) = ∅ ∧ " +
			"    0 ∉ I ∧ " +
			"    image(a, J) ⊆ I ∪ {0} ∧ " +
			"    0 ∈ image(a, J) ∧ " +
			"    (∀j:num. " +
			"        j ∈ J ⇒ " +
			"        (a(j) = 0 ⇒ ∀i:num. i ∈ I ⇒ u(j, 2) < u(i, 2)) ∧ (a(j) ∈ I ⇒ u(j, 2) < u(a(j), 2))) ∧ " +
			"    I ∩ J = ∅ ∧ " +
			"    fst(U) = fst(T) ∪ image(λi:num. (i, u(i)), I) ∧ " +
			"    snd(U) = " +
			"    snd(T) ∪ " +
			"    image(λj:num. " +
			"            (COND(a(j) = 0, " +
			"                    tag_signals(complex_ring, E, I).sub(x, " +
			"                        module_sum(tag_signals(complex_ring, E, I).add, " +
			"                            tag_signals(complex_ring, E, I).zero, " +
			"                            I, " +
			"                            tag_row(E))), " +
			"                    tag_row(E, a(j))), " +
			"                u(j)), " +
			"        J) ∧ " +
			"    (∀X:(num → real). " +
			"        f(X) = " +
			"        inf({y:real | " +
			"                ∃i:num. " +
			"                    i ∈ I ∪ {0} ∧ " +
			"                    y = " +
			"                    sup(image(λj:num. tag_form(u(j), X), " +
			"                            {j:num | j ∈ J ∧ a(j) = i} ∪ {j:num | j = i ∧ i ∈ I}))}))",
	},
})}

var TagSectorDef = tagSectorDefThm{family.Define(registry.DefEntry{
	Name: "TagSectorDef",
	Key:  "prop_23af1b3ce06c2dc4",
	Deps: []registry.EntryLike{
		TagCoefficientsDef,
	},
	Const: "tag_sector",
	Type: "set(num) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"set(num) → " +
		"(num → (num → (num → num) → complex)) → " +
		"(num → (num → real)) → " +
		"(num → ((num → num) → complex)) → " +
		"num → " +
		"(num → num) → " +
		"site_tensor(complex, num → real)",
	Equations: []string{
		"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀I:set(num). " +
			"∀J:set(num). " +
			"∀A:(num → (num → (num → num) → complex)). " +
			"∀u:(num → (num → real)). " +
			"∀W:(num → ((num → num) → complex)). " +
			"∀N:num. " +
			"∀d:(num → num). " +
			"    tag_sector(E, V, I, J, A, u, W, N, d) = " +
			"    site_tensor_of(site_product(complex_ring, " +
			"            site_tensor_of(λx:(num → real). " +
			"                    image(λw:(num → num). label_word(E, V, N, w, x), " +
			"                        indexed_functions({i:num | i < N}, λi:num. 0, λi:num. E)), " +
			"                λy:((num → real) → num → num). " +
			"                    COND(y = label_word(E, V, N, λe:num. 0), " +
			"                        complex_of_real(&1), " +
			"                        complex_of_real(&0))), " +
			"            site_group(complex_ring, " +
			"                tag_coefficients(I, J, A, W, N, d, λe:num. 0), " +
			"                (λj:num. λi:num. COND(i < 2, u(j, i), &0)))).labels, " +
			"        λx:((num → real) → num → num). " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                indexed_functions({i:num | i < N}, λi:num. 0, λi:num. E), " +
			"                λe:(num → num). " +
			"                    site_product(complex_ring, " +
			"                        site_tensor_of(λx:(num → real). " +
			"                                image(λw:(num → num). label_word(E, V, N, w, x), " +
			"                                    indexed_functions({i:num | i < N}, λi:num. 0, λi:num. E)), " +
			"                            λy:((num → real) → num → num). " +
			"                                COND(y = label_word(E, V, N, e), " +
			"                                    complex_of_real(&1), " +
			"                                    complex_of_real(&0))), " +
			"                        site_group(complex_ring, " +
			"                            tag_coefficients(I, J, A, W, N, d, e), " +
			"                            (λj:num. λi:num. COND(i < 2, u(j, i), &0)))).coeff(x)))",
	},
})}

var TagTapsDef = tagTapsDefThm{family.Define(registry.DefEntry{
	Name: "TagTapsDef",
	Key:  "prop_3fe479e03c0d25d0",
	Deps: []registry.EntryLike{
		TagAtDef,
	},
	Const: "tag_taps",
	Type: "ring_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"(num → (num → num) → complex) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀x:(num → (num → num) → complex). " +
			"∀f:((num → real) → real). " +
			"    tag_taps(R, E, V, T, x, f) ⇔ " +
			"    ∃A:set(num → real). " +
			"        finite(A) ∧ " +
			"        A ≠ ∅ ∧ " +
			"        (∀a:(num → real). a ∈ A ⇒ tag_at(R, E, V, T, x, a)) ∧ " +
			"        f = tap_maximum(A)",
	},
})}

var TagScoresDef = tagScoresDefThm{family.Define(registry.DefEntry{
	Name: "TagScoresDef",
	Key:  "prop_86ca380ac484ebe5",
	Deps: []registry.EntryLike{
		TagSectorDef,
		TagTableDef,
	},
	Const: "tag_scores",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"(num → ((num → num) → complex)) → " +
		"real → " +
		"set(real)",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀W:(num → ((num → num) → complex)). " +
			"∀t:real. " +
			"    tag_scores(H, E, V, T, W, t) = " +
			"    {x:real | " +
			"        ∃I:set(num). " +
			"        ∃J:set(num). " +
			"        ∃A:(num → (num → (num → num) → complex)). " +
			"        ∃u:(num → (num → real)). " +
			"        ∃N:num. " +
			"        ∃d:(num → num). " +
			"            tag_table(T, I, J, A, u) ∧ " +
			"            0 < N ∧ " +
			"            site_nonzero(complex_ring, tag_sector(E, V, I, J, A, u, W, N, d)) ∧ " +
			"            x = " +
			"            (H(tag_sector(E, V, I, J, A, u, W, N, d)) + " +
			"                (real_sum(J, λj:num. &d(j) * u(j, 2)) - real_sum(I, λi:num. &d(i) * u(i, 2))) / " +
			"                t) / " +
			"            &N}",
	},
})}

var TagReadDef = tagReadDefThm{family.Define(registry.DefEntry{
	Name: "TagReadDef",
	Key:  "prop_36642bce8a9eab31",
	Deps: []registry.EntryLike{
		TagRowsDef,
		TagSignalsDef,
		TagTapsDef,
	},
	Const: "tag_read",
	Type: "ring_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"(num → (num → num) → complex) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀x:(num → (num → num) → complex). " +
			"∀f:((num → real) → real). " +
			"    tag_read(R, E, V, T, x, f) ⇔ " +
			"    pl_profile(f) ∧ " +
			"    (∀C:((num → (num → num) → complex) → ((num → real) → real) → bool). " +
			"        (∀y:(num → (num → num) → complex). ∀g:((num → real) → real). " +
			"            tag_taps(R, E, V, T, y, g) ⇒ C(y, g)) ∧ " +
			"        (∀y z:(num → (num → num) → complex). ∀g h:((num → real) → real). " +
			"            C(y, g) ∧ C(z, h) ⇒ " +
			"            C(tag_signals(R, E, tag_rows(T)).add(y, z), λX:(num → real). min(g(X), h(X))) ∧ " +
			"            (y = z ⇒ C(y, λX:(num → real). max(g(X), h(X))))) ⇒ " +
			"        ∃g:((num → real) → real). C(x, g) ∧ (∀X:(num → real). digit_plane(X) ⇒ f(X) ≤ g(X)))",
	},
})}

var TagFiniteDef = tagFiniteDefThm{family.Define(registry.DefEntry{
	Name: "TagFiniteDef",
	Key:  "prop_e44e782ca73ff195",
	Deps: []registry.EntryLike{
		TagScoresDef,
	},
	Const: "tag_finite",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"    tag_finite(H, E, V, T) ⇔ " +
			"    ∀t:num. " +
			"        0 < t ⇒ " +
			"        ∃M:real. ∀x:real. " +
			"            x ∈ tag_scores(H, E, V, T, (λe:num. formal_series_ring(complex_ring, ∅).one), &t) ⇒ " +
			"            x ≤ M",
	},
})}

var TagExtraDef = tagExtraDefThm{family.Define(registry.DefEntry{
	Name: "TagExtraDef",
	Key:  "prop_2c455597d405e7f",
	Deps: []registry.EntryLike{
		TagMaskDef,
		TagScoresDef,
		TagSignalsDef,
	},
	Const: "tag_extra",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"((num → real) → num → num → num) → " +
		"set(num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"num → " +
		"(num → (num → (num → num) → complex)) → " +
		"(num → ((num → real) → real)) → " +
		"(num → real) → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:((num → real) → num → num → num). " +
			"∀E:set(num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀U:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀N:num. " +
			"∀x:(num → (num → (num → num) → complex)). " +
			"∀f:(num → ((num → real) → real)). " +
			"∀D:(num → real). " +
			"    tag_extra(H, V, E, T, U, N, x, f, D) ⇔ " +
			"    ∃L:(num → " +
			"            prod(set(prod(num, (num → real))), " +
			"                set(prod((num → (num → num) → complex), (num → real))))). " +
			"    ∃M:(num → " +
			"            prod(set(prod(num, (num → real))), " +
			"                set(prod((num → (num → num) → complex), (num → real))))). " +
			"        L(0) = T ∧ " +
			"        L(N) = U ∧ " +
			"        (∀i:num. " +
			"            i < N ⇒ " +
			"            ∃I:set(num). ∃J:set(num). ∃a:(num → num). ∃u:(num → (num → real)). " +
			"                tag_mask(E, L(i), x(i), I, J, a, u, L(i + 1), f(i)) ∧ " +
			"                tag_mask(E, " +
			"                    (∅, ∅), " +
			"                    tag_signals(complex_ring, E, ∅).zero, " +
			"                    I, " +
			"                    J, " +
			"                    a, " +
			"                    u, " +
			"                    M(i), " +
			"                    f(i))) ∧ " +
			"        (∀t:num. " +
			"            0 < t ⇒ " +
			"            D(t) = " +
			"            real_sum({i:num | i < N}, " +
			"                λi:num. " +
			"                    sup(tag_scores(H, " +
			"                            E, " +
			"                            V, " +
			"                            M(i), " +
			"                            (λe:num. formal_series_ring(complex_ring, ∅).one), " +
			"                            &t)) - " +
			"                    H(label_tensor(complex_ring, E, V))))",
	},
})}

var TagModReadDef = tagModReadDefThm{family.Define(registry.DefEntry{
	Name: "TagModReadDef",
	Key:  "prop_15eb7f924f6c2a0c",
	Deps: []registry.EntryLike{
		TagLabelDef,
		TagReadDef,
		TagRowsDef,
		TagSignalsDef,
	},
	Const: "tag_mod_read",
	Type: "ring_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"num → " +
		"(num → (num → num) → complex) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀p:num. " +
			"∀x:(num → (num → num) → complex). " +
			"∀f:((num → real) → real). " +
			"    tag_mod_read(R, E, V, T, p, x, f) ⇔ " +
			"    ∃y z:(num → (num → num) → complex). " +
			"        y ∈ tag_signals(R, E, tag_rows(T)).carrier ∧ " +
			"        z ∈ tag_signals(R, E, tag_rows(T)).carrier ∧ " +
			"        x = " +
			"        tag_signals(R, E, tag_rows(T)).add(y, " +
			"            tag_signals(R, E, tag_rows(T)).mul(tag_label(E, λi:num. complex_of_real(&p)), z)) ∧ " +
			"        (y = tag_signals(R, E, tag_rows(T)).zero ∨ tag_read(R, E, V, T, y, f))",
	},
})}

var TagPathDef = tagPathDefThm{family.Define(registry.DefEntry{
	Name: "TagPathDef",
	Key:  "prop_1f7d20bc0bbe6146",
	Deps: []registry.EntryLike{
		TagMaskDef,
		TagReadDef,
		VirtualProgramDef,
	},
	Const: "tag_path",
	Type: "ring_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀U:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀d:real. " +
			"    tag_path(R, E, V, T, U, d) ⇔ " +
			"    ∃N:num. " +
			"    ∃L:(num → " +
			"            prod(set(prod(num, (num → real))), " +
			"                set(prod((num → (num → num) → complex), (num → real))))). " +
			"    ∃f:(num → ((num → real) → real)). " +
			"    ∃g:(num → ((num → real) → real)). " +
			"    ∃X:(num → (num → (num → num) → complex)). " +
			"        L(0) = T ∧ " +
			"        L(N) = U ∧ " +
			"        virtual_program(N, f, g, λi:num. tag_read(R, E, V, L(i), X(i))) ∧ " +
			"        (∀i:num. " +
			"            i < N ⇒ " +
			"            ∃I:set(num). ∃J:set(num). ∃a:(num → num). ∃u:(num → (num → real)). " +
			"                tag_mask(E, L(i), X(i), I, J, a, u, L(i + 1), f(i))) ∧ " +
			"        (∃C:real. ∀t:num. " +
			"            0 < t ⇒ " +
			"            real_sum({i:num | i < N}, " +
			"                λi:num. " +
			"                    scaled_bose(&t, λY:(num → real). max(f(i, Y) - g(i, Y), real_of_num(0)))) ≤ " +
			"            C) ∧ " +
			"        d = " +
			"        real_limsup(λt:num. " +
			"                real_sum({i:num | i < N}, " +
			"                    λi:num. " +
			"                        scaled_bose(&t, " +
			"                            λY:(num → real). max(f(i, Y) - g(i, Y), real_of_num(0)))))",
	},
})}

var TagValidDef = tagValidDefThm{family.Define(registry.DefEntry{
	Name: "TagValidDef",
	Key:  "prop_b001b87bf0e5430",
	Deps: []registry.EntryLike{
		TagCertificateDef,
		TagModReadDef,
		TagRowsDef,
		TagSignalsDef,
		TagTapsDef,
	},
	Const: "tag_valid",
	Type: "ring_ops(complex) → " +
		"set(num) → " +
		"((num → real) → num → num → num) → " +
		"prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))) → " +
		"num → " +
		"num → " +
		"(num → (num → num) → complex) → " +
		"num → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(complex). " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, (num → real))), set(prod((num → (num → num) → complex), (num → real)))). " +
			"∀m:num. " +
			"∀p:num. " +
			"∀x:(num → (num → num) → complex). " +
			"∀j:num. " +
			"∀f:((num → real) → real). " +
			"    tag_valid(R, E, V, T, m, p, x, j, f) ⇔ " +
			"    1 ≤ j ∧ " +
			"    j ≤ m ∧ " +
			"    x ∈ tag_signals(R, E, tag_rows(T)).carrier ∧ " +
			"    pl_profile(f) ∧ " +
			"    tag_certificate(tag_signals(R, E, tag_rows(T)), " +
			"        m, " +
			"        p, " +
			"        tag_mod_read(R, E, V, T, p), " +
			"        tag_taps(R, E, V, T), " +
			"        x, " +
			"        j, " +
			"        λX:(num → real). f((λi:num. COND(i < 2, X(i), &0))))",
	},
})}
