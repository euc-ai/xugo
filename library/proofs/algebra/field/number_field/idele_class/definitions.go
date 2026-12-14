package idele_class

import (
	"github.com/euc-ai/xugo/library/registry"
)

var IdeleCarrierDef = ideleCarrierDefThm{family.Define(registry.DefEntry{
	Name:  "IdeleCarrierDef",
	Key:   "prop_912dc2c395da0064",
	Deps:  []registry.EntryLike{},
	Const: "idele_carrier",
	Type:  "field_ops(complex) → set(prod(set(complex) → complex, (complex → complex) → complex))",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"    idele_carrier(K) = " +
			"    {x:prod(set(complex) → complex, (complex → complex) → complex) | " +
			"        (∀P:set(complex). " +
			"            (nf_prime(K, P) ⇒ fst(x, P) ∈ field_units(adic_field(K, P)).carrier) ∧ " +
			"            (¬nf_prime(K, P) ⇒ fst(x, P) = &0)) ∧ " +
			"        finite({P:set(complex) | nf_prime(K, P) ∧ fst(x, P) ∉ adic_units(K, P)}) ∧ " +
			"        (∀u:(complex → complex). " +
			"            (u ∈ nf_embeddings(K) ⇒ " +
			"                snd(x, u) ≠ &0 ∧ " +
			"                snd(x, λa:complex. complex_conj(u(a))) = complex_conj(snd(x, u))) ∧ " +
			"            (u ∉ nf_embeddings(K) ⇒ snd(x, u) = &0))}",
	},
})}

var IdeleDiagonalDef = ideleDiagonalDefThm{family.Define(registry.DefEntry{
	Name:  "IdeleDiagonalDef",
	Key:   "prop_fb949e3f3b6ca854",
	Deps:  []registry.EntryLike{},
	Const: "idele_diagonal",
	Type: "field_ops(complex) → " +
		"complex → " +
		"prod(set(complex) → complex, (complex → complex) → complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀a:complex. " +
			"    idele_diagonal(K, a) = " +
			"    (λP:set(complex). COND(nf_prime(K, P), adic_map(K, P, a), complex_of_real(&0)), " +
			"    λu:(complex → complex). COND(u ∈ nf_embeddings(K), u(a), complex_of_real(&0)))",
	},
})}

var IdeleGroupDef = ideleGroupDefThm{family.Define(registry.DefEntry{
	Name: "IdeleGroupDef",
	Key:  "prop_6f79162f82465682",
	Deps: []registry.EntryLike{
		IdeleCarrierDef,
		IdeleDiagonalDef,
	},
	Const: "idele_group",
	Type: "field_ops(complex) → " +
		"group_ops(prod(set(complex) → complex, (complex → complex) → complex))",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"    idele_group(K) = " +
			"    mk_group(λx y:prod(set(complex) → complex, (complex → complex) → complex). " +
			"            (λP:set(complex). " +
			"                COND(nf_prime(K, P), " +
			"                    adic_field(K, P).mul(fst(x, P), fst(y, P)), " +
			"                    complex_of_real(&0)), " +
			"            λu:(complex → complex). " +
			"                COND(u ∈ nf_embeddings(K), snd(x, u) * snd(y, u), complex_of_real(&0))), " +
			"        idele_diagonal(K, &1), " +
			"        λx:prod(set(complex) → complex, (complex → complex) → complex). " +
			"            (λP:set(complex). " +
			"                COND(nf_prime(K, P), adic_field(K, P).inv(fst(x, P)), complex_of_real(&0)), " +
			"            λu:(complex → complex). " +
			"                COND(u ∈ nf_embeddings(K), complex_inv(snd(x, u)), complex_of_real(&0))), " +
			"        idele_carrier(K))",
	},
})}

var IdelePrincipalDef = idelePrincipalDefThm{family.Define(registry.DefEntry{
	Name: "IdelePrincipalDef",
	Key:  "prop_37ff1c2927c30cea",
	Deps: []registry.EntryLike{
		IdeleDiagonalDef,
	},
	Const: "idele_principal",
	Type:  "field_ops(complex) → set(prod(set(complex) → complex, (complex → complex) → complex))",
	Equations: []string{
		"∀K:field_ops(complex). idele_principal(K) = image(idele_diagonal(K), field_units(K).carrier)",
	},
})}

var IdeleNormDef = ideleNormDefThm{family.Define(registry.DefEntry{
	Name:  "IdeleNormDef",
	Key:   "prop_8d381b47fa35425f",
	Deps:  []registry.EntryLike{},
	Const: "idele_norm",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"prod(set(complex) → complex, (complex → complex) → complex) → " +
		"prod(set(complex) → complex, (complex → complex) → complex)",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀E:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"    idele_norm(K, E, x) = " +
			"    (λP:set(complex). " +
			"        COND(nf_prime(K, P), " +
			"            module_sum(adic_field(K, P).mul, " +
			"                adic_field(K, P).one, " +
			"                nf_fibre(K, E, P), " +
			"                λW:set(complex). adic_norm(K, E, P, W, fst(x, W))), " +
			"            complex_of_real(&0)), " +
			"    λu:(complex → complex). " +
			"        COND(u ∈ nf_embeddings(K), " +
			"            complex_product({w:complex → complex | " +
			"                    w ∈ nf_embeddings(E) ∧ (∀a:complex. a ∈ K.carrier ⇒ w(a) = u(a))}, " +
			"                snd(x)), " +
			"            complex_of_real(&0)))",
	},
})}

var IdeleLevelDef = ideleLevelDefThm{family.Define(registry.DefEntry{
	Name: "IdeleLevelDef",
	Key:  "prop_ba73b64e7bceb4ba",
	Deps: []registry.EntryLike{
		IdeleCarrierDef,
	},
	Const: "idele_level",
	Type: "field_ops(complex) → " +
		"(set(complex) → num) → " +
		"set(prod(set(complex) → complex, (complex → complex) → complex))",
	Equations: []string{
		"∀K:field_ops(complex). ∀T:(set(complex) → num). " +
			"    idele_level(K, T) = " +
			"    {x:prod(set(complex) → complex, (complex → complex) → complex) | " +
			"        x ∈ idele_carrier(K) ∧ " +
			"        (∀P:set(complex). " +
			"            nf_prime(K, P) ⇒ " +
			"            fst(x, P) ∈ adic_units(K, P) ∧ " +
			"            adic_field(K, P).sub(fst(x, P), adic_field(K, P).one) ∈ adic_ideal(K, P, T(P))) ∧ " +
			"        (∀u:(complex → complex). u ∈ nf_real_places(K) ⇒ &0 < re(snd(x, u)))}",
	},
})}

var IdeleRayDef = ideleRayDefThm{family.Define(registry.DefEntry{
	Name: "IdeleRayDef",
	Key:  "prop_19b19f524791a7f1",
	Deps: []registry.EntryLike{
		IdeleGroupDef,
		IdeleLevelDef,
		IdelePrincipalDef,
	},
	Const: "idele_ray",
	Type: "field_ops(complex) → " +
		"(set(complex) → num) → " +
		"set(prod(set(complex) → complex, (complex → complex) → complex))",
	Equations: []string{
		"∀K:field_ops(complex). ∀T:(set(complex) → num). " +
			"    idele_ray(K, T) = set_mul(idele_group(K).mul, idele_principal(K), idele_level(K, T))",
	},
})}

var IdeleNormGroupDef = ideleNormGroupDefThm{family.Define(registry.DefEntry{
	Name: "IdeleNormGroupDef",
	Key:  "prop_68f0d837bb2ab64d",
	Deps: []registry.EntryLike{
		IdeleCarrierDef,
		IdeleGroupDef,
		IdeleNormDef,
		IdelePrincipalDef,
	},
	Const: "idele_norm_group",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"set(prod(set(complex) → complex, (complex → complex) → complex))",
	Equations: []string{
		"∀F:field_ops(complex). ∀E:field_ops(complex). " +
			"    idele_norm_group(F, E) = " +
			"    set_mul(idele_group(F).mul, idele_principal(F), image(idele_norm(F, E), idele_carrier(E)))",
	},
})}

var FiniteHeckeDef = finiteHeckeDefThm{family.Define(registry.DefEntry{
	Name: "FiniteHeckeDef",
	Key:  "prop_31c9a6acb01fb92e",
	Deps: []registry.EntryLike{
		IdeleCarrierDef,
		IdeleGroupDef,
		IdeleLevelDef,
		IdelePrincipalDef,
	},
	Const: "finite_hecke",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    finite_hecke(K, χ) ⇔ " +
			"    group_character(idele_group(K), χ) ∧ " +
			"    idele_principal(K) ⊆ group_kernel(complex_of_real(&1), idele_carrier(K), χ) ∧ " +
			"    finite(image(χ, idele_carrier(K))) ∧ " +
			"    (∃T:(set(complex) → num). " +
			"        finite(fun_support(0, T)) ∧ " +
			"        idele_level(K, T) ⊆ group_kernel(complex_of_real(&1), idele_carrier(K), χ))",
	},
})}

var IdelePlaceDef = idelePlaceDefThm{family.Define(registry.DefEntry{
	Name: "IdelePlaceDef",
	Key:  "prop_fcd8099052b6e65",
	Deps: []registry.EntryLike{
		IdeleGroupDef,
	},
	Const: "idele_place",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"complex → " +
		"prod(set(complex) → complex, (complex → complex) → complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀a:complex. " +
			"    idele_place(K, P, a) = " +
			"    (λW:set(complex). COND(P = W, a, fst(idele_group(K).one, W)), snd(idele_group(K).one))",
	},
})}

var HeckeUnramifiedDef = heckeUnramifiedDefThm{family.Define(registry.DefEntry{
	Name: "HeckeUnramifiedDef",
	Key:  "prop_832eb9f4995ec961",
	Deps: []registry.EntryLike{
		IdelePlaceDef,
	},
	Const: "hecke_unramified",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"set(complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀P:set(complex). " +
			"    hecke_unramified(K, χ, P) ⇔ ∀x:complex. x ∈ adic_units(K, P) ⇒ χ(idele_place(K, P, x)) = &1",
	},
})}

var IdeleUniformizerDef = ideleUniformizerDefThm{family.Define(registry.DefEntry{
	Name: "IdeleUniformizerDef",
	Key:  "prop_d98e8b9bc539b20b",
	Deps: []registry.EntryLike{
		IdelePlaceDef,
	},
	Const: "idele_uniformizer",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"prod(set(complex) → complex, (complex → complex) → complex)",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). " +
			"    idele_uniformizer(K, P) = " +
			"    idele_place(K, " +
			"        P, " +
			"        εa:complex. " +
			"            a ∈ field_units(adic_field(K, P)).carrier ∧ adic_order(K, P, a) = int_of_num(1))",
	},
})}

var HeckeValueDef = heckeValueDefThm{family.Define(registry.DefEntry{
	Name: "HeckeValueDef",
	Key:  "prop_87cd76a1cbb28d5b",
	Deps: []registry.EntryLike{
		HeckeUnramifiedDef,
		IdeleUniformizerDef,
	},
	Const: "hecke_value",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"set(complex) → " +
		"complex",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀P:set(complex). " +
			"    hecke_value(K, χ, P) = COND(hecke_unramified(K, χ, P), χ(idele_uniformizer(K, P)), &0)",
	},
})}

var HeckeTrivialDef = heckeTrivialDefThm{family.Define(registry.DefEntry{
	Name: "HeckeTrivialDef",
	Key:  "prop_72c57cefc3f3a4e",
	Deps: []registry.EntryLike{
		IdeleCarrierDef,
	},
	Const: "hecke_trivial",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"    hecke_trivial(K, χ) ⇔ " +
			"    ∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"        x ∈ idele_carrier(K) ⇒ χ(x) = &1",
	},
})}

var HeckeDepthDef = heckeDepthDefThm{family.Define(registry.DefEntry{
	Name: "HeckeDepthDef",
	Key:  "prop_c1d8b8ea5cd15f37",
	Deps: []registry.EntryLike{
		IdelePlaceDef,
	},
	Const: "hecke_depth",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"set(complex) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀P:set(complex). " +
			"∀n:num. " +
			"    hecke_depth(K, χ, P, n) ⇔ " +
			"    ∀a:complex. " +
			"        a ∈ adic_units(K, P) ∧ " +
			"        adic_field(K, P).sub(a, adic_field(K, P).one) ∈ adic_ideal(K, P, n) ⇒ " +
			"        χ(idele_place(K, P, a)) = &1",
	},
})}

var HeckeConductorDef = heckeConductorDefThm{family.Define(registry.DefEntry{
	Name: "HeckeConductorDef",
	Key:  "prop_43e54dd504d93a3",
	Deps: []registry.EntryLike{
		HeckeDepthDef,
	},
	Const: "hecke_conductor",
	Type: "field_ops(complex) → " +
		"(prod(set(complex) → complex, (complex → complex) → complex) → complex) → " +
		"set(complex) → " +
		"num",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀P:set(complex). " +
			"    hecke_conductor(K, χ, P) = " +
			"    COND(nf_prime(K, P), " +
			"        εn:num. hecke_depth(K, χ, P, n) ∧ (∀m:num. hecke_depth(K, χ, P, m) ⇒ n ≤ m), " +
			"        0)",
	},
})}
