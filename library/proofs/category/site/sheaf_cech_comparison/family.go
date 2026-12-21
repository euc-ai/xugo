// family.go — the sheaf_cech_comparison family manifest: the registry handle every member registers
// into, the chapter's table of the terms its statements share, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY=sheaf_cech_comparison.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/sheaf_cech_comparison go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package sheaf_cech_comparison

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed sheaf_cech_comparison.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// sheaf_cech_comparison/sheaf_cech_comparison.cnf.pb from the name's basename, and the registered
// entry prefix is `sheaf_cech_comparison.<Member>`. The chapter reads godement_complex's table
// under its own. The table names the witness of the first Godement–Čech comparison, and Leray's
// vocabulary: the Godement and Čech complexes of the rows of the Godement resolution with their
// towers of connecting maps, and «acyclicOverlaps», Leray's hypothesis on a covering family.
var family = registry.NewFamily("category/site/sheaf_cech_comparison", familyCNF).WithOuterAbbrev(
	godement_complex.ChapterAbbrev).WithAbbrev(Abbrev{
	// Leray's comparison runs two towers on the rows of the Godement resolution of F,
	// 0 → Z^k → G^k → Z^(k+1) → 0 with G^k its sheaf of degree k and Z^k the kernel of
	// its differential: their Godement complexes over U, and their Čech complexes on S,
	// each with its tower of connecting maps from the classes of degree 0 of Z^(n+1).
	{Name: "lerayGodementF", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
	{Name: "lerayGodementZ", Text: "λk:num. " +
		"    godement_complex(R, C, X, P, a, «godementCycleSheaf»(k), «godementRestriction»(k), U)"},
	{Name: "lerayGodementG", Text: "λk:num. " +
		"    godement_complex(R, C, X, P, a, «godementTerm»(k), «godementRestriction»(k), U)"},
	{Name: "lerayGodementIncl", Text: "λk:num. λm:num. " +
		"    godement_complex_map(R, " +
		"        C, " +
		"        X, " +
		"        P, " +
		"        a, " +
		"        «godementTerm»(k), " +
		"        «godementRestriction»(k), " +
		"        U, " +
		"        «include»)"},
	{Name: "lerayGodementProj", Text: "λk:num. λm:num. " +
		"    godement_complex_map(R, " +
		"        C, " +
		"        X, " +
		"        P, " +
		"        a, " +
		"        «godementCycleSheaf»(k + 1), " +
		"        «godementRestriction»(k + 1), " +
		"        U, " +
		"        «godementDifferential»(k))"},
	{Name: "lerayGodementUnit", Text: "λm:num. " +
		"    godement_complex_map(R, " +
		"        C, " +
		"        X, " +
		"        P, " +
		"        a, " +
		"        «godementTerm»(0), " +
		"        «godementRestriction»(0), " +
		"        U, " +
		"        godement_unit(R, C, X, P, a, F, res))"},
	{Name: "lerayGodementTower", Text: "λn:num. " +
		"    coconnecting_tower(«lerayGodementF», " +
		"        «lerayGodementZ», " +
		"        «lerayGodementG», " +
		"        «lerayGodementIncl», " +
		"        «lerayGodementProj», " +
		"        «lerayGodementUnit», " +
		"        n, " +
		"        0)"},
	{Name: "lerayCechF", Text: "site_cech_complex(R, C, F, res, S)"},
	{Name: "lerayCechZ", Text: "λk:num. " +
		"    site_cech_complex(R, C, «godementCycleSheaf»(k), «godementRestriction»(k), S)"},
	{Name: "lerayCechG", Text: "λk:num. " +
		"    site_cech_complex(R, C, «godementTerm»(k), «godementRestriction»(k), S)"},
	{Name: "lerayCechIncl", Text: "λk:num. λm:num. site_cech_map(C, «godementTerm»(k), S, «include»)"},
	{Name: "lerayCechProj", Text: "λk:num. λm:num. " +
		"    site_cech_map(C, «godementCycleSheaf»(k + 1), S, «godementDifferential»(k))"},
	{Name: "lerayCechUnit", Text: "λm:num. " +
		"    site_cech_map(C, «godementTerm»(0), S, godement_unit(R, C, X, P, a, F, res))"},
	{Name: "lerayCechTower", Text: "λn:num. " +
		"    coconnecting_tower(«lerayCechF», " +
		"        «lerayCechZ», " +
		"        «lerayCechG», " +
		"        «lerayCechIncl», " +
		"        «lerayCechProj», " +
		"        «lerayCechUnit», " +
		"        n, " +
		"        0)"},
	{Name: "cechZClass", Text: "λk:num. " +
		"    cech_section_class(R, C, «godementCycleSheaf»(k), «godementRestriction»(k), S)"},
	{Name: "GodementClassOfCycle", Text: "λk:num. " +
		"    godement_section_class(R, C, X, P, a, «godementCycleSheaf»(k), «godementRestriction»(k), U)"},
	{Name: "cechLift", Text: "λn:num. «lerayCechTower»(n) ∘ «cechZClass»(n + 1)"},
	{Name: "godementLift", Text: "λn:num. «lerayGodementTower»(n) ∘ «GodementClassOfCycle»(n + 1)"},
	{Name: "comparisonWitness", Text: "λβ:(num → " +
		"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
		"λS:set(M). " +
		"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
		"λc:(prod(num, num → prod(M, M)) → D). " +
		"    b ∈ site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0), S).terms(0) ∧ " +
		"    (∀t:prod(num, num → prod(M, M)). " +
		"        t ∈ overlap_tuples(C, S, 0) ⇒ " +
		"        «godementDifferential»(0, overlap_source(C, t), b(t)) = " +
		"        «godementRestriction»(1, C.compose(fst(snd(t, 0)), snd(snd(t, 0))), β(1))) ∧ " +
		"    (∀t:prod(num, num → prod(M, M)). " +
		"        t ∈ overlap_tuples(C, S, 1) ⇒ " +
		"        godement_unit(R, C, X, P, a, F, res, overlap_source(C, t), c(t)) = " +
		"        «godementTerm»(0, overlap_source(C, t)).neg( " +
		"            site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0), S).d(0, b, t)))"},
	// A covering family whose overlaps, in a decomposition of each degree into
	// components, carry no Godement cohomology of F in positive degrees: Leray's hypothesis.
	{Name: "acyclicOverlaps", Text: "λT:set(M). ∀q:num. ∃N:set(prod(num, num → prod(M, M))). " +
		"    overlap_decomposition(C, T, q, N) ∧ " +
		"    (∀t:prod(num, num → prod(M, M)). ∀n:num. " +
		"        t ∈ N ∧ 0 < n ⇒ " +
		"        cocycles(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n) = " +
		"        coboundaries(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n))"},
})
