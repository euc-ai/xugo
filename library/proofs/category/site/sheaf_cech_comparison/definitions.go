// definitions.go — the comparison from the first cohomology of a sheaf to
// its first Čech cohomology, and Leray's comparison from the Čech cohomology
// of a sheaf on a covering family to its cohomology, in every degree.

package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SheafCechComparisonDef — The comparison from the first cohomology of a sheaf
// to its first Čech cohomology.
var SheafCechComparisonDef = sheafCechComparisonDefThm{family.Define(registry.DefEntry{
	Name:  "SheafCechComparisonDef",
	Key:   "prop_40ad20248a0a4a94",
	Const: "sheaf_cech_comparison",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))) → " +
		"set(prod(set(M), prod(num, num → prod(M, M)) → D))",
	Abbrev: Abbrev{
		{Name: "germs", Text: "λW:A. godement_module(R, C, X, P, a, F, res, 0, W)"},
		{Name: "cechOfGerms", Text: "λS:set(M). " +
			"    site_cech_complex(R, C, «germs», godement_restriction(R, C, X, P, a, F, res, 0), S)"},
	},
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"    sheaf_cech_comparison(R, C, J, X, P, a, F, res, U, κ) = " +
			"    ⋃{site_cech_class(R, C, J, F, res, U, S, c):set( " +
			"            prod(set(M), prod(num, num → prod(M, M)) → D)) | " +
			"        S:set(M), " +
			"        c:prod(num, num → prod(M, M)) → D | " +
			"        S ∈ J(U) ∧ " +
			"        c ∈ cocycles(site_cech_complex(R, C, F, res, S), 1) ∧ " +
			"        (∃β:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"        ∃b:(prod(num, num → prod(M, M)) → " +
			"                set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"            β ∈ κ ∧ " +
			"            b ∈ «cechOfGerms»(S).terms(0) ∧ " +
			"            (∀t:prod(num, num → prod(M, M)). " +
			"                t ∈ overlap_tuples(C, S, 0) ⇒ " +
			"                godement_differential(R, C, X, P, a, F, res, 0, overlap_source(C, t), b(t)) = " +
			"                godement_restriction(R, " +
			"                    C, " +
			"                    X, " +
			"                    P, " +
			"                    a, " +
			"                    F, " +
			"                    res, " +
			"                    1, " +
			"                    C.compose(fst(snd(t, 0)), snd(snd(t, 0))), " +
			"                    β(1))) ∧ " +
			"            (∀t:prod(num, num → prod(M, M)). " +
			"                t ∈ overlap_tuples(C, S, 1) ⇒ " +
			"                godement_unit(R, C, X, P, a, F, res, overlap_source(C, t), c(t)) = " +
			"                «germs»(overlap_source(C, t)).neg(«cechOfGerms»(S).d(0, b, t))))}",
	},
	Reading: "A class κ of 1-cocycles of the complex of sections over U goes to the classes " +
		"of the Čech 1-cocycles c found as follows. A cocycle β in κ has its class of degree 1 the " +
		"differential, over the members of a covering family S, of a Čech 0-cochain b of the sheaf " +
		"of families of germs; the Čech differential of b is then annihilated by the differential " +
		"of the resolution, so it is the family of germs of a Čech 1-cochain of the sheaf itself, " +
		"and c is the opposite of that cochain. The sign is the one that makes the comparison carry " +
		"the connecting map of the long exact sequence to first_cech_sequence's connecting map.",
})}

// LerayComparisonDef — `leray_comparison(R, C, X, P, a, F, res, U, S, k)`: the map
// from the degree-k Čech cohomology of F on the covering family S of U to the
// degree-k Godement cohomology of F over U. For k ≥ 1 it is the Godement tower
// after a preimage under the Čech tower, read on the sections of Z^k over U;
// for k = 0 the Godement class of a section after a preimage under its Čech
// class.
var LerayComparisonDef = lerayComparisonDefThm{family.Define(registry.DefEntry{
	Name:  "LerayComparisonDef",
	Key:   "prop_4498db7202c2c378",
	Const: "leray_comparison",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"set(M) → " +
		"num → " +
		"set(prod(num, num → prod(M, M)) → D) → " +
		"set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀k:num. " +
			"    leray_comparison(R, C, X, P, a, F, res, U, S, k) = " +
			"    COND(k = 0, " +
			"        godement_section_class(R, C, X, P, a, F, res, U) ∘ " +
			"        inverse_on(F(U).carrier, cech_section_class(R, C, F, res, S)), " +
			"        («lerayGodementTower»(k - 1) ∘ " +
			"            godement_section_class(R, " +
			"                C, " +
			"                X, " +
			"                P, " +
			"                a, " +
			"                «godementCycleSheaf»(k), " +
			"                «godementRestriction»(k), " +
			"                U)) ∘ " +
			"        inverse_on(«godementCycleSheaf»(k, U).carrier, " +
			"            «lerayCechTower»(k - 1) ∘ " +
			"            cech_section_class(R, C, «godementCycleSheaf»(k), «godementRestriction»(k), S)))",
	},
	Reading: "Both towers run on the rows of the Godement resolution of F, so they share " +
		"their degree-0 end, the sections of the kernel sheaf Z^k over U. A Čech class of degree " +
		"k ≥ 1 is the image of such a section under the Čech tower; the same section goes down " +
		"the Godement tower. In degree 0 a Čech class is the class of the augmentation of a " +
		"section of F. The section is a chosen preimage (inverse_on), and nothing is read about S " +
		"or F: that the choice does not matter and the map is an isomorphism is Leray's theorem, " +
		"where the Čech rows are exact on S, F being acyclic on the components of its overlaps.",
})}
