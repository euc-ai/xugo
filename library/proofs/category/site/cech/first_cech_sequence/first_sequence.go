// first_sequence.go — the exact sequence of first Čech cohomology of a short
// exact sequence 0 → F' → F → F'' → 0 of sheaves of modules over an object U.
// Degreewise the Čech cochains form a left exact sequence, and a cochain of F
// that p kills comes from F'. A section s of F'' lifts locally: on some
// covering family a 0-cochain b of F maps to the augmentation of s, and
// d(b) comes from a 1-cocycle c of F', whose class δ(s) does not depend on
// the choices. The sequence F'(U) → F(U) → F''(U) → Ȟ¹(F') → Ȟ¹(F) → Ȟ¹(F'')
// is exact, δ is linear, and the sequence is natural in maps of short exact
// sequences.

package first_cech_sequence

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CechFirstSequence — a short exact sequence 0 → F' → F → F” → 0 of
// sheaves of modules gives the exact sequence F(U) → F”(U) → Ȟ¹(U, F') →
// Ȟ¹(U, F) → Ȟ¹(U, F”), natural in the sequence. The connecting map sends
// a section s of F” to the class of the 1-cocycle of F' that d(b) comes
// from, where b is a local lift of s to F; it is well defined and linear
// because any two lifts become comparable on a common refinement.
var CechFirstSequence = cechFirstSequenceThm{family.Add(registry.ProofEntry{
	Name: "CechFirstSequence",
	Key:  "prop_f1febed7cb4f91da",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"U ∈ C.objects",
		},
		Conclusion: "module_homomorphism(R, F''(U), «firstKernel», «connecting») ∧ " +
			"module_homomorphism(R, «firstKernel», «first», «firstI») ∧ " +
			"module_homomorphism(R, «first», «firstQuotient», «firstP») ∧ " +
			"exact_at(«firstKernel».zero, F(U).carrier, F''(U).carrier, p(U), «connecting») ∧ " +
			"exact_at(«first».zero, F''(U).carrier, «firstKernel».carrier, «connecting», «firstI») ∧ " +
			"exact_at(«firstQuotient».zero, «firstKernel».carrier, «first».carrier, «firstI», «firstP») ∧ " +
			"(∀G':(A → module_ops(B, I)). " +
			"∀r':(M → I → I). " +
			"∀G:(A → module_ops(B, N)). " +
			"∀r:(M → N → N). " +
			"∀G'':(A → module_ops(B, Z)). " +
			"∀r'':(M → Z → Z). " +
			"∀j:(A → I → N). " +
			"∀q:(A → N → Z). " +
			"∀a:(A → D → I). " +
			"∀b:(A → E → N). " +
			"∀c:(A → H → Z). " +
			"    site_short_exact(R, C, J, G', r', G, r, G'', r'', j, q) ∧ " +
			"    site_sheaf_map(R, C, F', res', G', r', a) ∧ " +
			"    site_sheaf_map(R, C, F, res, G, r, b) ∧ " +
			"    site_sheaf_map(R, C, F'', res'', G'', r'', c) ∧ " +
			"    (∀W:A. ∀x:D. W ∈ C.objects ∧ x ∈ F'(W).carrier ⇒ b(W, i(W, x)) = j(W, a(W, x))) ∧ " +
			"    (∀W:A. ∀x:E. W ∈ C.objects ∧ x ∈ F(W).carrier ⇒ c(W, p(W, x)) = q(W, b(W, x))) ⇒ " +
			"    (∀x:H. " +
			"        x ∈ F''(U).carrier ⇒ " +
			"        site_first_cohomology_map(R, C, J, G', r', U, a, «connecting»(x)) = " +
			"        site_connecting_map(R, C, J, G', r', G, r, G'', r'', j, q, U, c(U, x))))",
		Abbrev: Abbrev{
			{Name: "firstKernel", Text: "site_first_cohomology(R, C, J, F', res', U)"},
			{Name: "firstQuotient", Text: "site_first_cohomology(R, C, J, F'', res'', U)"},
			{Name: "connecting", Text: "site_connecting_map(R, C, J, F', res', F, res, F'', res'', i, p, U)"},
			{Name: "firstI", Text: "site_first_cohomology_map(R, C, J, F, res, U, i)"},
			{Name: "firstP", Text: "site_first_cohomology_map(R, C, J, F'', res'', U, p)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence of sheaves",
			"the base object")
		shortExactSequence := hypotheses[1]
		seq := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the quotient map",
			"sectionwise injectivity and exactness",
			"local surjectivity")
		b.Show(
			"the connecting and coefficient maps give the natural exact sequence",
			SplitConjAll(
				Case(
					"the connecting map is linear",
					By(
						given,
						At(
							cechConnectingLinear, R, C, J, FPrime, resPrime, F, res, FDoublePrime, resDoublePrime, i, p, U))),
				Case(
					"the map on first classes of the kernel is linear",
					By(
						given,
						seq[0],
						seq[1],
						seq[3],
						site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
						site.ModuleSiteSheafDef.At(R, C, J, F, res),
						At(first_cech.FirstCohomologyMapLinear, R, C, J, FPrime, resPrime, U, F, res, i))),
				Case(
					"the map on first classes of the middle sheaf is linear",
					By(
						given,
						seq[1],
						seq[2],
						seq[4],
						site.ModuleSiteSheafDef.At(R, C, J, F, res),
						site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime),
						At(first_cech.FirstCohomologyMapLinear, R, C, J, F, res, U, FDoublePrime, resDoublePrime, p))),
				Case(
					"the sequence is exact at the quotient sections",
					By(
						given,
						At(
							cechFirstSequenceSections,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							U))),
				Case(
					"the sequence is exact at first classes of the kernel",
					By(
						given,
						At(
							cechFirstSequenceKernel,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							U))),
				Case(
					"the sequence is exact at first classes of the middle sheaf",
					By(
						given,
						At(
							cechFirstSequenceMiddle,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							U))),
				Case(
					"maps of short exact sequences commute with the connection",
					Derive(func(e *Argument) {
						K2, rK2 := e.FixAs[Fun[A, ModuleOps[B, I]]]("G'"), e.FixAs[Fun2[M, I, I]]("r'")
						M2, rM2 := e.FixAs[Fun[A, ModuleOps[B, N]]]("G"), e.FixAs[Fun2[M, N, N]]("r")
						Q2, rQ2 := e.FixAs[Fun[A, ModuleOps[B, Z]]]("G''"), e.FixAs[Fun2[M, Z, Z]]("r''")
						j, q := e.FixAs[Fun2[A, I, N]]("j"), e.FixAs[Fun2[A, N, Z]]("q")
						a, m, c := e.FixAs[Fun2[A, D, I]]("a"), e.FixAs[Fun2[A, E, N]]("b"), e.FixAs[Fun2[A, H, Z]]("c")
						square := e.Assume()
						x := e.FixAs[H]("x")
						e.Show(
							"apply the comparison of connecting witnesses to the section",
							By(
								given,
								square,
								e.Assume(),
								At(
									cechFirstSequenceNaturality,
									R,
									C,
									J,
									FPrime,
									resPrime,
									F,
									res,
									FDoublePrime,
									resDoublePrime,
									i,
									p,
									U,
									K2,
									rK2,
									M2,
									rM2,
									Q2,
									rQ2,
									j,
									q,
									a,
									m,
									c,
									x)))
					}))))
	}),
	Reading: "With the injectivity of i and the exactness at F(U), which are in " +
		"site_short_exact, this is the exact sequence 0 → F'(U) → F(U) → F''(U) → H¹(U, F') → H¹(U, " +
		"F) → H¹(U, F''). It reads no decomposition of overlaps: in degrees 0 and 1 the cochains of " +
		"all common refinements suffice, and the sequence stops at H¹(U, F'') because the next term " +
		"is not a Čech group. The three sheaves of the second sequence may sit on other host types.",
})}

// cechFirstSequenceCochains — over a covering family, the Čech complexes of
// a short exact sequence of sheaves of modules form cochain complexes and
// cochain maps, left exact in every degree, and a cochain of F that p kills
// comes from F'.
var cechFirstSequenceCochains = cechFirstSequenceCochainsThm{family.Add(registry.ProofEntry{
	Name: "cechFirstSequenceCochains",
	Key:  "prop_f9157d21e12ae5bb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀S:set(M).",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"S∈J(U)",
		},
		Conclusion: "S⊆C.morphisms ∧ " +
			"cochain_complex(R,«kernel cech»(S)) ∧ " +
			"cochain_complex(R,«cech»(S)) ∧ " +
			"cochain_complex(R,«quotient cech»(S)) ∧ " +
			"cochain_map(R,«kernel cech»(S),«cech»(S),λn:num. «I»(S)) ∧ " +
			"cochain_map(R,«cech»(S),«quotient cech»(S),λn:num. «P»(S)) ∧ " +
			"(∀n:num. injective_on(«kernel cech»(S).terms(n),«I»(S))) ∧ " +
			"(∀n:num. ∀c:(prod(num,num→prod(M,M))→D). " +
			"    c∈«kernel cech»(S).terms(n) ⇒ «P»(S,«I»(S,c))=«quotient cech»(S).zero) ∧ " +
			"(∀n:num. ∀b:(prod(num,num→prod(M,M))→E). " +
			"    b∈«cech»(S).terms(n) ∧ «P»(S,b)=«quotient cech»(S).zero ⇒ " +
			"    ∃c:(prod(num,num→prod(M,M))→D). c∈«kernel cech»(S).terms(n) ∧ «I»(S,c)=b)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		S *Expr[Set[M]],
		given Fact,
	) {
		type MC = Fun[overlapTuple, E]
		type QC = Fun[overlapTuple, H]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the base object",
			"the covering family")
		coverage, shortExactSequence, baseObject, coveringFamily :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		seq := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the quotient map",
			"objectwise injectivity and exactness",
			"local surjectivity")
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		cat := siteCategory
		arrows := b.Have(
			"the covering family consists of morphisms",
			"S⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"the coverage gives the morphism",
					By(coverage, baseObject, coveringFamily, e.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
			}))
		pres := b.Have(
			"the short exact sequence consists of module presheaves",
			"module_site_presheaf(R,C,F',res') ∧ "+
				"module_site_presheaf(R,C,F,res) ∧ "+
				"module_site_presheaf(R,C,F'',res'')",
			By(
				seq[0],
				seq[1],
				seq[2],
				site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime)))
		complexes := b.Have(
			"the three Čech complexes are cochain complexes",
			"cochain_complex(R,«kernel cech»(S)) ∧ "+
				"cochain_complex(R,«cech»(S)) ∧ "+
				"cochain_complex(R,«quotient cech»(S))",
			By(
				pres,
				arrows,
				cech_complex.SiteCechComplex.At(R, C, FPrime, resPrime, S),
				cech_complex.SiteCechComplex.At(R, C, F, res, S),
				cech_complex.SiteCechComplex.At(R, C, FDoublePrime, resDoublePrime, S)))
		maps := b.Have(
			"the coefficient inclusion and quotient induce cochain maps",
			"cochain_map(R,«kernel cech»(S),«cech»(S),λn:num. «I»(S)) ∧ "+
				"cochain_map(R,«cech»(S),«quotient cech»(S),λn:num. «P»(S))",
			By(
				pres,
				arrows,
				seq[3],
				seq[4],
				cech_complex.CechCochainMap.At(R, C, FPrime, resPrime, F, res, S, i),
				cech_complex.CechCochainMap.At(R, C, F, res, FDoublePrime, resDoublePrime, S, p)))
		b.Show(
			"the short exact sequence is left exact in each cochain degree",
			SplitConjAll(
				Case(
					"the cover consists of morphisms",
					By(arrows)),
				Case(
					"the kernel complex",
					By(complexes)),
				Case(
					"the middle complex",
					By(complexes)),
				Case(
					"the quotient complex",
					By(complexes)),
				Case(
					"the inclusion map of complexes",
					By(maps)),
				Case(
					"the quotient map of complexes",
					By(maps)),
				Case(
					"the inclusion is injective in every degree",
					Derive(func(e *Argument) {
						n := e.FixAs[Nat]("n")
						e.Show(
							"read the left exact half in degree n",
							By(
								cat,
								arrows,
								seq[3],
								seq[4],
								seq[5],
								cech_complex.CechLeftExactDegree.At(
									R, C, FPrime, resPrime, F, res, FDoublePrime, resDoublePrime, i, p, S, n)))
					})),
				Case(
					"the quotient kills the inclusion in every degree",
					Derive(func(e *Argument) {
						n := e.FixAs[Nat]("n")
						e.Show(
							"read the left exact half in degree n",
							By(
								cat,
								arrows,
								seq[3],
								seq[4],
								seq[5],
								cech_complex.CechLeftExactDegree.At(
									R, C, FPrime, resPrime, F, res, FDoublePrime, resDoublePrime, i, p, S, n)))
					})),
				Case(
					"every cochain killed by the quotient lifts",
					Derive(func(e *Argument) {
						n := e.FixAs[Nat]("n")
						v := e.FixAs[MC]("b")
						e.Show(
							"the unique pointwise lifts form a natural cochain",
							By(
								given,
								arrows,
								e.Assume(),
								At(
									CechTermKernelPreimage,
									R,
									C,
									J,
									FPrime,
									resPrime,
									F,
									res,
									FDoublePrime,
									resDoublePrime,
									i,
									p,
									S,
									n,
									v)))
					}))))
	}),
})}

// cechFirstSequenceKernel — F”(U) → Ȟ¹(F') → Ȟ¹(F) is exact: the classes
// the map induced by i kills are the connecting classes.
var cechFirstSequenceKernel = cechFirstSequenceKernelThm{family.Add(registry.ProofEntry{
	Name: "cechFirstSequenceKernel",
	Key:  "prop_9ae55cd5a5280b9d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
		},
		Conclusion: "exact_at(«first».zero,F''(U).carrier,«firstKernel».carrier,«connecting»,«firstI»)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
			{Name: "augQ", Text: "λS:set(M). site_cech_augmentation(C,F'',res'',S)"},
			{Name: "classK", Text: "site_cech_class(R,C,J,F',res',U)"},
			{Name: "classM", Text: "site_cech_class(R,C,J,F,res,U)"},
			{Name: "firstKernel", Text: "site_first_cohomology(R,C,J,F',res',U)"},
			{Name: "firstI", Text: "site_first_cohomology_map(R,C,J,F,res,U,i)"},
			{Name: "connecting", Text: "site_connecting_map(R,C,J,F',res',F,res,F'',res'',i,p,U)"},
			{Name: "witness", Text: "λs:H. λS:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    S∈J(U) ∧ " +
				"    c∈cocycles(«kernel cech»(S),1) ∧ " +
				"    (∃b:(prod(num,num→prod(M,M))→E). " +
				"        b∈«cech»(S).terms(0) ∧ «P»(S,b)=«augQ»(S,s) ∧ «I»(S,c)=«cech»(S).d(0,b))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		given Fact,
	) {
		type KC = Fun[overlapTuple, D]
		type MC = Fun[overlapTuple, E]
		type QC = Fun[overlapTuple, H]
		type KClass = firstCechClass[D]
		type MClass = firstCechClass[E]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sheaf sequence",
			"the base object")
		shortExactSheaf := hypotheses[1]
		seq := b.Conjuncts(
			b.Unfolded(shortExactSheaf, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion",
			"the quotient",
			"objectwise exactness",
			"local surjectivity")
		pres := b.Have(
			"the three sheaves are module presheaves",
			"module_site_presheaf(R,C,F',res') ∧ "+
				"module_site_presheaf(R,C,F,res) ∧ "+
				"module_site_presheaf(R,C,F'',res'')",
			By(
				seq[0],
				seq[1],
				seq[2],
				site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime)))
		succ := b.Have(
			"one is the successor of zero",
			"0+1=1",
			ByArith())
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		rows := func(e *Argument, S *Expr[Set[M]], cover Fact) []Fact {
			return e.Conjuncts(
				GroupPremises(
					given,
					cover,
					At(
						cechFirstSequenceCochains,
						R,
						C,
						J,
						FPrime,
						resPrime,
						F,
						res,
						FDoublePrime,
						resDoublePrime,
						i,
						p,
						U,
						S)),
				"the cover arrows",
				"the kernel complex",
				"the middle complex",
				"the quotient complex",
				"the cochain inclusion",
				"the cochain quotient",
				"injectivity in every degree",
				"the inclusion maps to zero",
				"the degreewise preimage rule")
		}
		imageCycle := func(e *Argument, S *Expr[Set[M]], c *Expr[KC], local []Fact, in Fact) Fact {
			return e.Have(
				"the inclusion of the representative is a first cocycle",
				"«I»(S,c)∈cocycles(«cech»(S),1)",
				By(
					in,
					local[1],
					local[2],
					local[4],
					cochain_complex.CochainMapCocycles.At(
						R,
						e.TermAs[chain_complex.ComplexOps[B, KC]]("«kernel cech»(S)"),
						e.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»(S)"),
						e.TermAs[Fun2[Nat, KC, MC]]("λn:num. «I»(S)"),
						one)))
		}
		represent := func(S *Expr[Set[M]], s *Expr[H], c *Expr[KC]) Fact {
			return At(
				CechConnectingWitnessValue,
				R,
				C,
				J,
				FPrime,
				resPrime,
				F,
				res,
				FDoublePrime,
				resDoublePrime,
				i,
				p,
				U,
				s,
				S,
				c)
		}
		at := At(
			module_homomorphism.ExactAtElementwise,
			b.TermAs[MClass]("«first».zero"),
			b.TermAs[Set[H]]("F''(U).carrier"),
			b.TermAs[Set[KClass]]("«firstKernel».carrier"),
			b.TermAs[Fun[H, KClass]]("«connecting»"),
			b.TermAs[Fun[KClass, MClass]]("«firstI»"))
		vanish := b.Have(
			"a connecting class is represented in the kernel and becomes zero in the middle sheaf",
			Statement{
				Binders: "∀s:H.",
				Hypotheses: []string{
					"s ∈ F''(U).carrier",
				},
				Conclusion: "«connecting»(s) ∈ «firstKernel».carrier ∧ «firstI»(«connecting»(s)) = «first».zero",
			},
			Derive(func(e *Argument) {
				s := e.FixAs[H]("s")
				in := e.Assume()
				S, c, rep := e.Obtain2As[Set[M], KC](
					"choose a connecting witness",
					"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). «witness»(s,S,c)",
					By(
						given,
						in,
						At(
							CechConnectingWitnessExists,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							U,
							s)))
				parts := e.Conjuncts(
					rep,
					"the cover",
					"the first cocycle",
					"the lift")
				_, lift := e.UnpackAs[MC](parts[2], "b")
				local := rows(e, S, parts[0])
				mapped := e.TermAs[MC]("«I»(S,c)")
				member := imageCycle(e, S, c, local, parts[1])
				mappedBound := e.Have(
					"the inclusion of the representative is a first coboundary",
					"«I»(S,c)∈coboundaries(«cech»(S),1)",
					By(
						lift,
						succ,
						cochain_complex.CoboundariesSucc.Read(local[2]).AsFact().At(zero),
						set_basic.InImage.At(
							e.TermAs[Fun[MC, MC]]("«cech»(S).d(0)"), e.TermAs[Set[MC]]("«cech»(S).terms(0)"), mapped)))
				conn := e.Have(
					"the chosen witness computes the connecting map",
					"«connecting»(s)=«classK»(S,c)",
					By(given, in, rep, represent(S, s, c)))
				imgClass := e.Have(
					"the class of the included cochain is zero",
					"«classM»(S,«I»(S,c))=«first».zero",
					By(
						given,
						seq[1],
						parts[0],
						member,
						mappedBound,
						first_cech.FirstCechClassBoundary.At(R, C, J, F, res, U, S, mapped)))
				e.Show(
					"the connecting class is represented and the inclusion maps it to zero",
					By(
						given,
						pres,
						seq[3],
						conn,
						rep,
						imgClass,
						first_cech.FirstCechRepresented.At(
							R, C, J, FPrime, resPrime, U, e.TermAs[KClass]("«connecting»(s)")),
						first_cech.FirstCohomologyMapClass.At(R, C, J, FPrime, resPrime, U, F, res, i, S, c)))
			}))
		preimage := b.Have(
			"a first class in the kernel of the inclusion comes from a quotient section",
			Statement{
				Binders: "∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
				Hypotheses: []string{
					"γ ∈ «firstKernel».carrier",
					"«firstI»(γ) = «first».zero",
				},
				Conclusion: "∃s:H. s ∈ F''(U).carrier ∧ «connecting»(s) = γ",
			},
			Derive(func(e *Argument) {
				gamma := e.FixAs[KClass]("γ")
				in := e.Assume()
				S, c, rep := e.Obtain2As[Set[M], KC](
					"represent the class with a covering cocycle",
					"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). "+
						"    S∈J(U) ∧ c∈cocycles(«kernel cech»(S),1) ∧ γ=«classK»(S,c)",
					By(in, first_cech.FirstCechRepresented.At(R, C, J, FPrime, resPrime, U, gamma)))
				z := e.Conjuncts(
					rep,
					"the cover",
					"the cocycle",
					"the class of the cocycle")
				local := rows(e, S, z[0])
				mapped := e.TermAs[MC]("«I»(S,c)")
				cycle := imageCycle(e, S, c, local, z[1])
				bound := e.Have(
					"the inclusion of the cocycle is a boundary",
					"«I»(S,c)∈coboundaries(«cech»(S),1)",
					By(
						given,
						pres,
						seq[1],
						seq[3],
						in,
						rep,
						cycle,
						first_cech.FirstCohomologyMapClass.At(R, C, J, FPrime, resPrime, U, F, res, i, S, c),
						first_cech.FirstCechClassBoundary.At(R, C, J, F, res, U, S, mapped)))
				v, lift := e.ObtainAs[MC](
					"write the middle boundary as a differential",
					"∃b:(prod(num,num→prod(M,M))→E). b∈«cech»(S).terms(0) ∧ «I»(S,c)=«cech»(S).d(0,b)",
					By(
						bound,
						succ,
						cochain_complex.CoboundariesSucc.Read(local[2]).AsFact().At(zero),
						set_basic.InImage.At(
							e.TermAs[Fun[MC, MC]]("«cech»(S).d(0)"), e.TermAs[Set[MC]]("«cech»(S).terms(0)"), mapped)))
				qv := e.TermAs[QC]("«P»(S,b)")
				Qs := e.TermAs[chain_complex.ComplexOps[B, QC]]("«quotient cech»(S)")
				sourceTerm := e.Have(
					"the kernel cocycle belongs to degree one",
					"c∈«kernel cech»(S).terms(1)",
					BySets(
						z[1],
						cochain_complex.CocyclesDef.At(e.TermAs[chain_complex.ComplexOps[B, KC]]("«kernel cech»(S)"), one)))
				hom := e.Have(
					"the degree-zero quotient is linear",
					"module_homomorphism(R,complex_module(«cech»(S),0),complex_module(«quotient cech»(S),0),«P»(S))",
					By(cochain_complex.CochainMapHom.Read(local[5]).AsFact().At(zero)))
				qTerm := e.Have(
					"the image of the middle primitive is a degree-zero term",
					"«P»(S,b)∈«quotient cech»(S).terms(0)",
					By(
						lift,
						chain_complex.ComplexModuleDef.At(e.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»(S)"), zero),
						chain_complex.ComplexModuleDef.At(Qs, zero),
						module_homomorphism.HomIn.Read(hom).AsFact().At(v)))
				kills := e.Have(
					"the differential of the image is zero",
					"«quotient cech»(S).d(0,«P»(S,b))=«quotient cech»(S).zero",
					By(
						lift,
						sourceTerm,
						succ,
						local[7].At(one, c),
						cochain_complex.CochainMapSquare.Read(local[5]).AsFact().At(zero, v)))
				pcycle := e.Have(
					"the quotient of the middle primitive is closed in degree zero",
					"«P»(S,b)∈cocycles(«quotient cech»(S),0)",
					BySets(qTerm, kills, cochain_complex.CocyclesDef.At(Qs, zero)))
				s, global := e.ObtainAs[H](
					"glue the closed quotient cochain to a section",
					"∃s:H. s∈F''(U).carrier ∧ «augQ»(S,s)=«P»(S,b)",
					By(
						given,
						seq[2],
						z[0],
						pcycle,
						cech_complex.CechZeroGlue.At(R, C, J, FDoublePrime, resDoublePrime, U, S, qv)))
				w := e.Have(
					"the original cocycle is a connecting witness for the quotient section",
					"«witness»(s,S,c)",
					SplitConjAll(Case(
						"the cover",
						By(z[0])), Case(
						"the first cocycle",
						By(z[1])), Case(
						"the middle cochain is the lift",
						Derive(func(f *Argument) {
							f.Take(v)
							f.Show(
								"the quotient section and the boundary have the required equations",
								By(global, lift))
						}))))
				e.Take(s)
				e.Show(
					"the resulting connecting class is the given one",
					By(given, global, rep, w, represent(S, s, c)))
			}))
		b.Show(
			"the connecting image equals the kernel of the inclusion on first classes",
			By(at, vanish, preimage))
	}),
})}

// cechFirstSequenceMiddle — Ȟ¹(F') → Ȟ¹(F) → Ȟ¹(F”) is exact: the classes
// the map induced by p kills come from F'.
var cechFirstSequenceMiddle = cechFirstSequenceMiddleThm{family.Add(registry.ProofEntry{
	Name: "cechFirstSequenceMiddle",
	Key:  "prop_22936cf23cdcf201",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
		},
		Conclusion: "exact_at( " +
			"    «firstQuotient».zero,«firstKernel».carrier,«first».carrier,«firstI»,«firstP»)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
			{Name: "classK", Text: "site_cech_class(R,C,J,F',res',U)"},
			{Name: "classM", Text: "site_cech_class(R,C,J,F,res,U)"},
			{Name: "firstKernel", Text: "site_first_cohomology(R,C,J,F',res',U)"},
			{Name: "firstQuotient", Text: "site_first_cohomology(R,C,J,F'',res'',U)"},
			{Name: "firstI", Text: "site_first_cohomology_map(R,C,J,F,res,U,i)"},
			{Name: "firstP", Text: "site_first_cohomology_map(R,C,J,F'',res'',U,p)"},
			{Name: "correction", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→E). " +
				"λv:(prod(num,num→prod(M,M))→E). " +
				"    «cech»(S).add(c,«cech»(S).neg(«cech»(S).d(0,v)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		given Fact,
	) {
		type KC = Fun[overlapTuple, D]
		type MC = Fun[overlapTuple, E]
		type QC = Fun[overlapTuple, H]
		type Ref = Fun[M, Prod[M, M]]
		type KClass = firstCechClass[D]
		type MClass = firstCechClass[E]
		type QClass = firstCechClass[H]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the object")
		coverage, shortExactSequence := hypotheses[0], hypotheses[1]
		seq := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion",
			"the quotient",
			"section exactness",
			"local surjectivity")
		pres := b.Have(
			"the sheaves are module presheaves",
			"module_site_presheaf(R,C,F',res') ∧ "+
				"module_site_presheaf(R,C,F,res) ∧ "+
				"module_site_presheaf(R,C,F'',res'')",
			By(
				seq[0],
				seq[1],
				seq[2],
				site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime)))
		cat := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		zero, one, two := b.Ctx().Nat(0), b.Ctx().Nat(1), b.Ctx().Nat(2)
		succ := b.Have(
			"one is the successor of zero",
			"0+1=1",
			ByArith())
		rows := func(e *Argument, S *Expr[Set[M]], cover Fact) []Fact {
			return e.Conjuncts(
				GroupPremises(
					given,
					cover,
					At(
						cechFirstSequenceCochains,
						R,
						C,
						J,
						FPrime,
						resPrime,
						F,
						res,
						FDoublePrime,
						resDoublePrime,
						i,
						p,
						U,
						S)),
				"the cover arrows",
				"the kernel complex",
				"the middle complex",
				"the quotient complex",
				"the cochain inclusion",
				"the cochain quotient",
				"injectivity in every degree",
				"the inclusion maps to zero",
				"the preimage rule")
		}
		iHom := b.Have(
			"the induced inclusion map on first classes is linear",
			"module_homomorphism(R,«firstKernel»,«first»,«firstI»)",
			By(
				given,
				seq[0],
				seq[1],
				seq[3],
				site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				At(first_cech.FirstCohomologyMapLinear, R, C, J, FPrime, resPrime, U, F, res, i)))
		at := At(
			module_homomorphism.ExactAtElementwise,
			b.TermAs[QClass]("«firstQuotient».zero"),
			b.TermAs[Set[KClass]]("«firstKernel».carrier"),
			b.TermAs[Set[MClass]]("«first».carrier"),
			b.TermAs[Fun[KClass, MClass]]("«firstI»"),
			b.TermAs[Fun[MClass, QClass]]("«firstP»"))
		vanish := b.Have(
			"the inclusion of every kernel class lies in the kernel of the quotient on first classes",
			Statement{
				Binders: "∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
				Hypotheses: []string{
					"γ ∈ «firstKernel».carrier",
				},
				Conclusion: "«firstI»(γ) ∈ «first».carrier ∧ «firstP»(«firstI»(γ)) = «firstQuotient».zero",
			},
			Derive(func(e *Argument) {
				gamma := e.FixAs[KClass]("γ")
				in := e.Assume()
				S, c, rep := e.Obtain2As[Set[M], KC](
					"represent the class on a cover",
					"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). "+
						"    S∈J(U) ∧ c∈cocycles(«kernel cech»(S),1) ∧ γ=«classK»(S,c)",
					By(in, first_cech.FirstCechRepresented.At(R, C, J, FPrime, resPrime, U, gamma)))
				x := e.Conjuncts(
					rep,
					"the cover",
					"the first cocycle",
					"the represented class")
				row := rows(e, S, x[0])
				a := e.TermAs[MC]("«I»(S,c)")
				cc := e.TermAs[chain_complex.ComplexOps[B, KC]]("«kernel cech»(S)")
				image := e.Have(
					"the image representative is a cocycle",
					"«I»(S,c)∈cocycles(«cech»(S),1)",
					By(
						x[1],
						row[1],
						row[2],
						row[4],
						cochain_complex.CochainMapCocycles.At(R, cc, e.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»(S)"),
							e.TermAs[Fun2[Nat, KC, MC]]("λn:num. «I»(S)"), one)))
				term := e.Have(
					"the first cocycle belongs to its degree",
					"c∈«kernel cech»(S).terms(1)",
					BySets(x[1], cochain_complex.CocyclesDef.At(cc, one)))
				kill := e.Have(
					"the two coefficient maps compose to zero on this cocycle",
					"«P»(S,«I»(S,c))=«quotient cech»(S).zero",
					By(term, row[7].At(one, c)))
				e.Show(
					"the composite sends the represented class to zero",
					By(
						given,
						pres,
						rep,
						image,
						kill,
						seq[3],
						seq[4],
						in,
						module_homomorphism.HomIn.Read(iHom).AsFact().At(gamma),
						first_cech.FirstCohomologyMapClass.At(R, C, J, FPrime, resPrime, U, F, res, i, S, c),
						first_cech.FirstCohomologyMapClass.At(R, C, J, F, res, U, FDoublePrime, resDoublePrime, p, S, a),
						first_cech.FirstCechZeroValue.At(R, C, J, FDoublePrime, resDoublePrime, U, S)))
			}))
		preimage := b.Have(
			"a class killed by the quotient has a preimage under inclusion",
			Statement{
				Binders: "∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → E)).",
				Hypotheses: []string{
					"γ ∈ «first».carrier",
					"«firstP»(γ) = «firstQuotient».zero",
				},
				Conclusion: "∃η:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
					"    η ∈ «firstKernel».carrier ∧ «firstI»(η) = γ",
			},
			Derive(func(e *Argument) {
				gamma := e.FixAs[MClass]("γ")
				in := e.Assume()
				S, c, rep := e.Obtain2As[Set[M], MC](
					"represent the class by a covering cocycle",
					"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→E). S∈J(U) ∧ c∈cocycles(«cech»(S),1) ∧ γ=«classM»(S,c)",
					By(in, first_cech.FirstCechRepresented.At(R, C, J, F, res, U, gamma)))
				x := e.Conjuncts(
					rep,
					"the cover",
					"the cocycle",
					"the represented class")
				row := rows(e, S, x[0])
				ms := e.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»(S)")
				qs := e.TermAs[chain_complex.ComplexOps[B, QC]]("«quotient cech»(S)")
				img := e.TermAs[QC]("«P»(S,c)")
				image := e.Have(
					"the quotient of the representative is a cocycle",
					"«P»(S,c)∈cocycles(«quotient cech»(S),1)",
					By(
						x[1],
						row[2],
						row[3],
						row[5],
						cochain_complex.CochainMapCocycles.At(
							R, ms, qs, e.TermAs[Fun2[Nat, MC, QC]]("λn:num. «P»(S)"), one)))
				bound := e.Have(
					"the quotient cocycle is a boundary on the chosen cover",
					"«P»(S,c)∈coboundaries(«quotient cech»(S),1)",
					By(
						given,
						pres,
						seq[2],
						seq[4],
						rep,
						in,
						image,
						first_cech.FirstCohomologyMapClass.At(R, C, J, F, res, U, FDoublePrime, resDoublePrime, p, S, c),
						first_cech.FirstCechClassBoundary.At(R, C, J, FDoublePrime, resDoublePrime, U, S, img)))
				α, alpha := e.ObtainAs[QC](
					"write the quotient cocycle as a zero cochain differential",
					"∃α:(prod(num,num→prod(M,M))→H). "+
						"    α∈«quotient cech»(S).terms(0) ∧ «P»(S,c)=«quotient cech»(S).d(0,α)",
					By(
						bound,
						succ,
						cochain_complex.CoboundariesSucc.Read(row[3]).AsFact().At(zero),
						set_basic.InImage.At(
							e.TermAs[Fun[QC, QC]]("«quotient cech»(S).d(0)"),
							e.TermAs[Set[QC]]("«quotient cech»(S).terms(0)"),
							img)))
				T, rho, v, lift := e.Obtain3As[Set[M], Ref, MC](
					"lift the quotient primitive after refining its cover",
					"∃T:set(M). ∃ρ:(M→prod(M,M)). ∃v:(prod(num,num→prod(M,M))→E). "+
						"    T∈J(U) ∧ "+
						"    site_refinement(C,S,T,ρ) ∧ "+
						"    v∈«cech»(T).terms(0) ∧ "+
						"    «P»(T,v)=site_cech_refinement(C, F'', T,ρ,α)",
					By(
						given,
						x[0],
						alpha,
						At(
							cechRefineToLiftZeroCochain,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							U,
							S,
							α)))
				z := e.Conjuncts(
					lift,
					"the refining cover",
					"the refinement",
					"the middle zero cochain",
					"the lifted primitive")
				newRow := rows(e, T, z[0])
				mt := e.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»(T)")
				f := e.TermAs[MC]("site_cech_refinement(C, F, T,ρ,c)")
				df := e.TermAs[MC]("«cech»(T).d(0,v)")
				refined := e.Have(
					"the pulled cocycle represents the original class",
					"site_cech_refinement(C, F, T,ρ,c)∈cocycles(«cech»(T),1) ∧ "+
						"«classM»(T,site_cech_refinement(C, F, T,ρ,c))=γ",
					By(
						given,
						pres,
						rep,
						z[0],
						z[1],
						first_cech.FirstCechClassRefine.At(R, C, J, F, res, U, S, T, rho, c)))
				right := e.Have(
					"refinement commutes with the quotient of the cocycle",
					"«P»(T,site_cech_refinement(C, F, T,ρ,c))=site_cech_refinement(C, F'', T,ρ,«P»(S,c))",
					By(cat, row[0], z[1], first_cech.CechMapRefinement.At(C, F, FDoublePrime, S, T, rho, p, c)))
				pullMap := e.Have(
					"refinement is a cochain map of the quotient complexes",
					"cochain_map(R,«quotient cech»(S),«quotient cech»(T),λn:num. site_cech_refinement(C, F'', T,ρ))",
					By(
						pres,
						row[0],
						newRow[0],
						z[1],
						cech_refinement.CechRefinementCochainMap.At(R, C, FDoublePrime, resDoublePrime, S, T, rho)))
				diff := e.Have(
					"the quotient of the lifted differential equals the quotient of the pulled cocycle",
					"«P»(T,«cech»(T).d(0,v))=«P»(T,site_cech_refinement(C, F, T,ρ,c))",
					By(
						right,
						alpha,
						lift,
						succ,
						cochain_complex.CochainMapSquare.Read(pullMap).AsFact().At(zero, α),
						cochain_complex.CochainMapSquare.Read(newRow[5]).AsFact().At(zero, v)))
				previous := e.Have(
					"the differential of the lifted primitive is a boundary on the refinement",
					"«cech»(T).d(0,v)∈coboundaries(«cech»(T),1)",
					By(
						z[2],
						succ,
						cochain_complex.CoboundariesSucc.Read(newRow[2]).AsFact().At(zero),
						set_basic.InImage.At(
							e.TermAs[Fun[MC, MC]]("«cech»(T).d(0)"), e.TermAs[Set[MC]]("«cech»(T).terms(0)"), df)))
				corrected := e.TermAs[MC]("«correction»(T,site_cech_refinement(C, F, T,ρ,c),v)")
				correctedData := e.Have(
					"the corrected cocycle still represents the given class",
					"«correction»(T,site_cech_refinement(C, F, T,ρ,c),v)∈cocycles(«cech»(T),1) ∧ "+
						"«classM»(T,«correction»(T,site_cech_refinement(C, F, T,ρ,c),v))=γ",
					By(
						given,
						pres,
						z[0],
						refined,
						previous,
						first_cech.FirstCechSubtractBoundary.At(R, C, J, F, res, U, T, f, df)))
				p1 := e.Have(
					"the quotient component in degree one is linear",
					"module_homomorphism(R,complex_module(«cech»(T),1),complex_module(«quotient cech»(T),1),«P»(T))",
					By(cochain_complex.CochainMapHom.Read(newRow[5]).AsFact().At(one)))
				firstTerms := e.Have(
					"the pulled cocycle and correcting boundary lie in the first term",
					"site_cech_refinement(C, F, T,ρ,c)∈«cech»(T).terms(1) ∧ «cech»(T).d(0,v)∈«cech»(T).terms(1)",
					BySets(
						refined,
						previous,
						cochain_complex.CoboundariesSubsetCocycles.Read(newRow[2]).AsFact().At(one),
						cochain_complex.CocyclesDef.At(mt, one)))
				kill := e.Have(
					"the quotient kills the corrected cocycle",
					"«P»(T,«correction»(T,site_cech_refinement(C, F, T,ρ,c),v))=«quotient cech»(T).zero",
					By(
						p1,
						firstTerms,
						diff,
						chain_complex.ComplexModuleDef,
						At(
							module_homomorphism.HomSubEqualImages,
							R,
							e.TermAs[ModuleOps[B, MC]]("complex_module(«cech»(T),1)"),
							e.TermAs[ModuleOps[B, QC]]("complex_module(«quotient cech»(T),1)"),
							e.TermAs[Fun[MC, QC]]("«P»(T)"),
							f,
							df)))
				k, pre := e.ObtainAs[KC](
					"take a cochain preimage of the corrected cocycle",
					"∃k:(prod(num,num→prod(M,M))→D). "+
						"    k∈«kernel cech»(T).terms(1) ∧ «I»(T,k)=«correction»(T,site_cech_refinement(C, F, T,ρ,c),v)",
					BySets(correctedData, kill, cochain_complex.CocyclesDef.At(mt, one), newRow[8].At(one, corrected)))
				kernel := e.Have(
					"the inclusion has no kernel in degree two",
					Statement{
						Binders: "∀x:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{
							"x ∈ «kernel cech»(T).terms(2)",
							"«I»(T, x) = «cech»(T).zero",
						},
						Conclusion: "x = «kernel cech»(T).zero",
					},
					Derive(func(g *Argument) {
						x := g.FixAs[KC]("x")
						given := g.Assume()
						i2 := g.Have(
							"the inclusion is linear in degree two",
							"module_homomorphism(R,complex_module(«kernel cech»(T),2),complex_module(«cech»(T),2),«I»(T))",
							By(cochain_complex.CochainMapHom.Read(newRow[4]).AsFact().At(two)))
						origin := g.Have(
							"the zero cochain lies in degree two and maps to zero",
							"«kernel cech»(T).zero∈«kernel cech»(T).terms(2) ∧ «I»(T,«kernel cech»(T).zero)=«cech»(T).zero",
							By(
								chain_complex.ComplexModuleDef,
								module_record.ModCarrierDef,
								module_record.ModZeroDef,
								group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(i2))),
								module_homomorphism.HomZero.Read(i2)))
						g.Show(
							"injectivity in degree two identifies x with zero",
							By(
								given,
								origin,
								g.Unfolded(newRow[6].At(two), functions.InjectiveOnDef).At(
									x, g.TermAs[KC]("«kernel cech»(T).zero"))))
					}))
				imageCocycle := e.Have(
					"the image of k is a cocycle",
					"«I»(T,k)∈cocycles(«cech»(T),1)",
					By(pre, correctedData))
				cycle := e.Have(
					"the preimage is a first cocycle",
					"k∈cocycles(«kernel cech»(T),1)",
					By(
						pre,
						imageCocycle,
						newRow[4],
						kernel,
						cochain_complex.TrivialKernelReflectsCocycle.Read(newRow[1])))
				eta := e.TermAs[KClass]("«classK»(T,k)")
				e.Take(eta)
				e.Show(
					"the class of the preimage has the prescribed inclusion",
					By(
						given,
						pres,
						seq[3],
						z[0],
						pre,
						cycle,
						correctedData,
						first_cech.FirstCechRepresented.At(R, C, J, FPrime, resPrime, U, eta),
						first_cech.FirstCohomologyMapClass.At(R, C, J, FPrime, resPrime, U, F, res, i, T, k)))
			}))
		b.Show(
			"the inclusion image equals the quotient kernel",
			By(at, vanish, preimage))
	}),
})}

// cechFirstSequenceNaturality — the connecting map commutes with the maps a
// map of short exact sequences induces on sections and on first cohomology.
var cechFirstSequenceNaturality = cechFirstSequenceNaturalityThm{family.Add(registry.ProofEntry{
	Name: "cechFirstSequenceNaturality",
	Key:  "prop_460f6a38f791d538",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀G':(A→module_ops(B,I)). " +
			"∀r':(M→I→I). " +
			"∀G:(A→module_ops(B,N)). " +
			"∀r:(M→N→N). " +
			"∀G'':(A→module_ops(B,Z)). " +
			"∀r'':(M→Z→Z). " +
			"∀j:(A→I→N). " +
			"∀q:(A→N→Z). " +
			"∀a:(A→D→I). " +
			"∀b:(A→E→N). " +
			"∀c:(A→H→Z). " +
			"∀s:H.",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"site_short_exact(R,C,J,G',r',G,r,G'',r'',j,q)",
			"site_sheaf_map(R,C,F',res',G',r',a)",
			"site_sheaf_map(R,C,F,res,G,r,b)",
			"site_sheaf_map(R,C,F'',res'',G'',r'',c)",
			"∀W:A. ∀x:D. W∈C.objects ∧ x∈F'(W).carrier ⇒ b(W,i(W,x))=j(W,a(W,x))",
			"∀W:A. ∀x:E. W∈C.objects ∧ x∈F(W).carrier ⇒ c(W,p(W,x))=q(W,b(W,x))",
			"s∈F''(U).carrier",
		},
		Conclusion: "site_first_cohomology_map(R,C,J,G',r',U,a,«connecting»(s))=«target connection»( " +
			"    c(U,s))",
		Abbrev: Abbrev{
			{Name: "I", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
			{Name: "augQ", Text: "λS:set(M). site_cech_augmentation(C,F'',res'',S)"},
			{Name: "classK", Text: "site_cech_class(R,C,J,F',res',U)"},
			{Name: "connecting", Text: "site_connecting_map(R,C,J,F',res',F,res,F'',res'',i,p,U)"},
			{Name: "K₂", Text: "site_cech_complex(R,C,G',r')"},
			{Name: "M₂", Text: "site_cech_complex(R,C,G,r)"},
			{Name: "A", Text: "λS:set(M). site_cech_map(C,G',S,a)"},
			{Name: "B", Text: "λS:set(M). site_cech_map(C,G,S,b)"},
			{Name: "C", Text: "λS:set(M). site_cech_map(C,G'',S,c)"},
			{Name: "J", Text: "λS:set(M). site_cech_map(C,G,S,j)"},
			{Name: "Q₂", Text: "λS:set(M). site_cech_map(C,G'',S,q)"},
			{Name: "aug₂", Text: "λS:set(M). site_cech_augmentation(C,G'',r'',S)"},
			{Name: "target connection", Text: "site_connecting_map(R,C,J,G',r',G,r,G'',r'',j,q,U)"},
			{Name: "witness", Text: "λS:set(M). λk:(prod(num,num→prod(M,M))→D). " +
				"    S∈J(U) ∧ " +
				"    k∈cocycles(«kernel cech»(S),1) ∧ " +
				"    (∃v:(prod(num,num→prod(M,M))→E). " +
				"        v∈«cech»(S).terms(0) ∧ «P»(S,v)=«augQ»(S,s) ∧ «I»(S,k)=«cech»(S).d(0,v))"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		GPrime *Arrow[A, ModuleOps[B, I]],
		rPrime *Arrow2[M, I, I],
		G *Arrow[A, ModuleOps[B, N]],
		r *Arrow2[M, N, N],
		GDoublePrime *Arrow[A, ModuleOps[B, Z]],
		rDoublePrime *Arrow2[M, Z, Z],
		j *Arrow2[A, I, N],
		q *Arrow2[A, N, Z],
		a *Arrow2[A, D, I],
		b *Arrow2[A, E, N],
		c *Arrow2[A, H, Z],
		s *Expr[H],
		given Fact,
	) {
		type KC = Fun[overlapTuple, D]
		type MC = Fun[overlapTuple, E]
		type K2C = Fun[overlapTuple, I]
		type M2C = Fun[overlapTuple, N]
		hypotheses := arg.Conjuncts(
			given,
			"the coverage",
			"the source short exact sequence",
			"the base object",
			"the target short exact sequence",
			"the kernel comparison",
			"the middle comparison",
			"the quotient comparison",
			"the left section square",
			"the right section square",
			"the source quotient section")
		coverage, sourceShortExact, baseObject, targetShortExact, kernelComparison, middleComparison, quotientComparison, leftSectionSquare, rightSectionSquare, sourceQuotientSection :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9]
		l := arg.Conjuncts(
			arg.Unfolded(sourceShortExact, site.SiteShortExactDef),
			"the source kernel sheaf",
			"the source middle sheaf",
			"the source quotient sheaf",
			"the source inclusion",
			"the source quotient",
			"source section exactness",
			"source local surjectivity")
		targetRow := arg.Conjuncts(
			arg.Unfolded(targetShortExact, site.SiteShortExactDef),
			"the target kernel sheaf",
			"the target middle sheaf",
			"the target quotient sheaf",
			"the target inclusion",
			"the target quotient",
			"target section exactness",
			"target local surjectivity")
		pres := arg.Have(
			"the two rows consist of module presheaves",
			"module_site_presheaf(R,C,F',res') ∧ "+
				"module_site_presheaf(R,C,F,res) ∧ "+
				"module_site_presheaf(R,C,F'',res'') ∧ "+
				"module_site_presheaf(R,C,G',r') ∧ "+
				"module_site_presheaf(R,C,G,r) ∧ "+
				"module_site_presheaf(R,C,G'',r'')",
			By(
				l[0],
				l[1],
				l[2],
				targetRow[0],
				targetRow[1],
				targetRow[2],
				site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime),
				site.ModuleSiteSheafDef.At(R, C, J, GPrime, rPrime),
				site.ModuleSiteSheafDef.At(R, C, J, G, r),
				site.ModuleSiteSheafDef.At(R, C, J, GDoublePrime, rDoublePrime)))
		siteCategory := arg.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		zero, one := arg.Ctx().Nat(0), arg.Ctx().Nat(1)
		succ := arg.Have(
			"one is the successor of zero",
			"0+1=1",
			ByArith())
		z := arg.TermAs[Z]("c(U,s)")
		linear := arg.Have(
			"the quotient comparison is linear on sections",
			"module_homomorphism(R,F''(U),G''(U),c(U))",
			By(
				baseObject,
				quotientComparison,
				site.SiteSheafMapDef.At(R, C, FDoublePrime, resDoublePrime, GDoublePrime, rDoublePrime, c)))
		targetIn := arg.Have(
			"the mapped section belongs to the target quotient",
			"c(U,s)∈G''(U).carrier",
			By(sourceQuotientSection, module_homomorphism.HomIn.Read(linear).AsFact().At(s)))
		S, k, rep := arg.Obtain2As[Set[M], KC](
			"choose a connecting witness over a cover",
			"∃S:set(M). ∃k:(prod(num,num→prod(M,M))→D). «witness»(S,k)",
			By(
				given,
				At(
					CechConnectingWitnessExists,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					s)))
		w := arg.Conjuncts(
			rep,
			"the cover",
			"the kernel cocycle",
			"the source lift")
		v, lift := arg.UnpackAs[MC](w[2], "v")
		arrows := arg.Have(
			"the cover consists of morphisms",
			"S⊆C.morphisms",
			By(coverage, baseObject, w[0], site.CoveringFamilyArrows.At(C, J, U, S)))
		Ks := arg.TermAs[chain_complex.ComplexOps[B, KC]]("«kernel cech»(S)")
		Kt := arg.TermAs[chain_complex.ComplexOps[B, K2C]]("«K₂»(S)")
		aMap := arg.TermAs[Fun2[Nat, KC, K2C]]("λn:num. «A»(S)")
		bMap := arg.TermAs[Fun2[Nat, MC, M2C]]("λn:num. «B»(S)")
		cochains := arg.Have(
			"the comparisons induce cochain maps",
			"cochain_map(R,«kernel cech»(S),«K₂»(S),λn:num. «A»(S)) ∧ "+
				"cochain_map(R,«cech»(S),«M₂»(S),λn:num. «B»(S))",
			By(
				kernelComparison,
				middleComparison,
				pres,
				arrows,
				cech_complex.CechCochainMap.At(R, C, FPrime, resPrime, GPrime, rPrime, S, a),
				cech_complex.CechCochainMap.At(R, C, F, res, G, r, S, b)))
		complexes := arg.Have(
			"both kernel cochain complexes are complexes",
			"cochain_complex(R,«kernel cech»(S)) ∧ cochain_complex(R,«K₂»(S))",
			By(
				pres,
				arrows,
				cech_complex.SiteCechComplex.At(R, C, FPrime, resPrime, S),
				cech_complex.SiteCechComplex.At(R, C, GPrime, rPrime, S)))
		cycle := arg.Have(
			"the image of the kernel representative is a first cocycle",
			"«A»(S,k)∈cocycles(«K₂»(S),1)",
			By(w[1], complexes, cochains, cochain_complex.CochainMapCocycles.At(R, Ks, Kt, aMap, one)))
		term := arg.Have(
			"the original cocycle lies in the first kernel term",
			"k∈«kernel cech»(S).terms(1)",
			BySets(w[1], cochain_complex.CocyclesDef.At(Ks, one)))
		left := arg.Have(
			"the left diagram commutes in first cochains",
			"«B»(S,«I»(S,k))=«J»(S,«A»(S,k))",
			By(
				siteCategory,
				arrows,
				l[3],
				targetRow[3],
				kernelComparison,
				middleComparison,
				leftSectionSquare,
				term,
				CechCoefficientSquare.At(R, C, S, one,
					FPrime, resPrime, F, res, GPrime, rPrime, G, r, i, b, a, j, k)))
		right := arg.Have(
			"the right diagram commutes in zero cochains",
			"«C»(S,«P»(S,v))=«Q₂»(S,«B»(S,v))",
			By(
				siteCategory,
				arrows,
				l[4],
				targetRow[4],
				middleComparison,
				quotientComparison,
				rightSectionSquare,
				lift,
				CechCoefficientSquare.At(R, C, S, zero,
					F, res, FDoublePrime, resDoublePrime, G, r, GDoublePrime, rDoublePrime, p, c, b, q, v)))
		aug := arg.Have(
			"the quotient comparison commutes with augmentation",
			"«C»(S,«augQ»(S,s))=«aug₂»(S,c(U,s))",
			By(
				given,
				pres,
				w[0],
				At(
					cech_complex.CechAugmentationNaturality,
					R,
					C,
					J,
					FDoublePrime,
					resDoublePrime,
					GDoublePrime,
					rDoublePrime,
					c,
					U,
					S,
					s)))
		k2 := arg.TermAs[K2C]("«A»(S,k)")
		v2 := arg.TermAs[M2C]("«B»(S,v)")
		linear0 := arg.Have(
			"the middle comparison is linear in degree zero",
			"module_homomorphism(R,complex_module(«cech»(S),0),complex_module(«M₂»(S),0),«B»(S))",
			By(
				cochains,
				At(
					cochain_complex.CochainMapHom,
					R,
					arg.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»(S)"),
					arg.TermAs[chain_complex.ComplexOps[B, M2C]]("«M₂»(S)"),
					bMap,
					zero)))
		lift2 := arg.Have(
			"the mapped middle cochain is a lift with the required differential",
			"«B»(S,v)∈«M₂»(S).terms(0) ∧ "+
				"«Q₂»(S,«B»(S,v))=«aug₂»(S,c(U,s)) ∧ "+
				"«J»(S,«A»(S,k))=«M₂»(S).d(0,«B»(S,v))",
			By(
				lift,
				linear0,
				chain_complex.ComplexModuleDef,
				module_homomorphism.HomIn.Read(linear0).AsFact().At(v),
				left,
				right,
				aug,
				succ,
				cochain_complex.CochainMapSquare.At(R, arg.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»(S)"),
					arg.TermAs[chain_complex.ComplexOps[B, M2C]]("«M₂»(S)"), bMap, zero, v),
				cochains))
		target := arg.Have(
			"the mapped cochain gives a connecting witness in the target",
			"∃w:(prod(num,num→prod(M,M))→N). "+
				"    w∈«M₂»(S).terms(0) ∧ «Q₂»(S,w)=«aug₂»(S,c(U,s)) ∧ «J»(S,«A»(S,k))=«M₂»(S).d(0,w)",
			Derive(func(e *Argument) {
				e.Take(v2)
				e.Show(
					"use the image of the chosen lift",
					By(lift2))
			}))
		source := arg.Have(
			"the source connection is the class of the chosen witness",
			"«connecting»(s)=«classK»(S,k)",
			By(
				given,
				rep,
				At(
					CechConnectingWitnessValue,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					s,
					S,
					k)))
		arg.Show(
			"the two connections give the same class of the mapped cocycle",
			By(
				given,
				w[0],
				w[1],
				pres,
				source,
				cycle,
				targetIn,
				target,
				first_cech.FirstCohomologyMapClass.At(R, C, J, FPrime, resPrime, U, GPrime, rPrime, a, S, k),
				At(
					CechConnectingWitnessValue,
					R,
					C,
					J,
					GPrime,
					rPrime,
					G,
					r,
					GDoublePrime,
					rDoublePrime,
					j,
					q,
					U,
					z,
					S,
					k2)))
	}),
})}

// cechFirstSequenceSections — F(U) → F”(U) → Ȟ¹(F') is exact: a section of
// F” has zero connecting class exactly when it is the image of a section
// of F.
var cechFirstSequenceSections = cechFirstSequenceSectionsThm{family.Add(registry.ProofEntry{
	Name: "cechFirstSequenceSections",
	Key:  "prop_526be793a5a5f6f0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
		},
		Conclusion: "exact_at(«firstKernel».zero,F(U).carrier,F''(U).carrier,p(U),«connecting»)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
			{Name: "augM", Text: "λS:set(M). site_cech_augmentation(C,F,res,S)"},
			{Name: "augQ", Text: "λS:set(M). site_cech_augmentation(C,F'',res'',S)"},
			{Name: "firstKernel", Text: "site_first_cohomology(R,C,J,F',res',U)"},
			{Name: "connecting", Text: "site_connecting_map(R,C,J,F',res',F,res,F'',res'',i,p,U)"},
			{Name: "witness", Text: "λs:H. λS:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    S∈J(U) ∧ " +
				"    c∈cocycles(«kernel cech»(S),1) ∧ " +
				"    (∃b:(prod(num,num→prod(M,M))→E). " +
				"        b∈«cech»(S).terms(0) ∧ «P»(S,b)=«augQ»(S,s) ∧ «I»(S,c)=«cech»(S).d(0,b))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		given Fact,
	) {
		type KC = Fun[overlapTuple, D]
		type MC = Fun[overlapTuple, E]
		type QC = Fun[overlapTuple, H]
		type Cl = firstCechClass[D]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sheaf sequence",
			"the base object")
		coverage, shortExactSheaf, baseObject := hypotheses[0], hypotheses[1], hypotheses[2]
		seq := b.Conjuncts(
			b.Unfolded(shortExactSheaf, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion",
			"the quotient",
			"objectwise exactness",
			"local surjectivity")
		pres := b.Have(
			"the three sheaves are module presheaves",
			"module_site_presheaf(R,C,F',res') ∧ "+
				"module_site_presheaf(R,C,F,res) ∧ "+
				"module_site_presheaf(R,C,F'',res'')",
			By(
				seq[0],
				seq[1],
				seq[2],
				site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime)))
		cov := b.Conjuncts(
			b.Unfolded(coverage, site.CoverageDef),
			"the category",
			"covering arrows",
			"identity covers",
			"pullbacks",
			"composition")
		pU := b.Have(
			"the section quotient at the base object is linear",
			"module_homomorphism(R,F(U),F''(U),p(U))",
			By(baseObject, seq[4], site.SiteSheafMapDef.At(R, C, F, res, FDoublePrime, resDoublePrime, p)))
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		rows := func(e *Argument, S *Expr[Set[M]], cover Fact) []Fact {
			return e.Conjuncts(
				GroupPremises(
					given,
					cover,
					At(
						cechFirstSequenceCochains,
						R,
						C,
						J,
						FPrime,
						resPrime,
						F,
						res,
						FDoublePrime,
						resDoublePrime,
						i,
						p,
						U,
						S)),
				"the cover arrows",
				"the kernel complex",
				"the middle complex",
				"the quotient complex",
				"the cochain inclusion",
				"the cochain quotient",
				"injectivity in every degree",
				"the inclusion maps to zero",
				"the degreewise preimage rule")
		}
		value := func(S *Expr[Set[M]], s *Expr[H], c *Expr[KC]) Fact {
			return At(
				CechConnectingWitnessValue,
				R,
				C,
				J,
				FPrime,
				resPrime,
				F,
				res,
				FDoublePrime,
				resDoublePrime,
				i,
				p,
				U,
				s,
				S,
				c)
		}
		at := At(
			module_homomorphism.ExactAtElementwise,
			b.TermAs[Cl]("«firstKernel».zero"),
			b.TermAs[Set[E]]("F(U).carrier"),
			b.TermAs[Set[H]]("F''(U).carrier"),
			b.TermAs[Fun[E, H]]("p(U)"),
			b.TermAs[Fun[H, Cl]]("«connecting»"))
		vanish := b.Have(
			"a section in the image has zero connection",
			"∀x:E. x∈F(U).carrier ⇒ p(U,x)∈F''(U).carrier ∧ «connecting»(p(U,x))=«firstKernel».zero",
			Derive(func(e *Argument) {
				x := e.FixAs[E]("x")
				in := e.Assume()
				S := e.TermAs[Set[M]]("{C.identity(U)}")
				cover := e.Have(
					"the identity cover covers the object",
					"{C.identity(U)}∈J(U)",
					By(baseObject, cov[2].At(U)))
				local := rows(e, S, cover)
				px := e.TermAs[H]("p(U,x)")
				pxIn := e.Have(
					"the quotient is a section",
					"p(U,x)∈F''(U).carrier",
					By(in, module_homomorphism.HomIn.Read(pU).AsFact().At(x)))
				c := e.TermAs[KC]("«kernel cech»({C.identity(U)}).zero")
				sub := e.Have(
					"the kernel cocycles form a submodule",
					"submodule(R,complex_module(«kernel cech»({C.identity(U)}),1),cocycles( "+
						"        «kernel cech»({C.identity(U)}),1))",
					By(cochain_complex.CocyclesSubmodule.Read(local[1]).AsFact().At(one)))
				cycle := e.Have(
					"the zero cochain is a first cocycle",
					"«kernel cech»({C.identity(U)}).zero∈cocycles(«kernel cech»({C.identity(U)}),1)",
					By(submodule.SubmoduleZero.Read(sub)))
				i1 := e.Have(
					"the first cochain inclusion is linear",
					"module_homomorphism( "+
						"    R,complex_module(«kernel cech»({C.identity(U)}),1),complex_module(«cech»({C.identity(U)}),1),«I»( "+
						"        {C.identity(U)}))",
					By(cochain_complex.CochainMapHom.Read(local[4]).AsFact().At(one)))
				beta := e.TermAs[MC]("«augM»({C.identity(U)},x)")
				lift := e.Have(
					"the augmented original section is a zero cocycle",
					"«augM»({C.identity(U)},x)∈«cech»({C.identity(U)}).terms(0) ∧ "+
						"«cech»({C.identity(U)}).d(0,«augM»({C.identity(U)},x))=«cech»({C.identity(U)}).zero",
					BySets(
						given,
						pres,
						in,
						cover,
						site.CoveringFamilyArrows.At(C, J, U, S),

						cech_complex.CechAugmentationCocycle.At(R, C, F, res, U, S, x),
						cochain_complex.CocyclesDef.At(
							e.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»({C.identity(U)})"), zero)))
				square := e.Have(
					"augmentation commutes with the quotient",
					"«P»({C.identity(U)},«augM»({C.identity(U)},x))=«augQ»({C.identity(U)},p(U,x))",
					By(
						given,
						pres,
						seq[4],
						in,
						cover,
						cech_complex.CechAugmentationNaturality.At(
							R, C, J, F, res, FDoublePrime, resDoublePrime, p, U, S, x)))
				w := e.Have(
					"the global section and the zero cocycle give a connecting witness",
					"«witness»(p(U,x),{C.identity(U)},«kernel cech»({C.identity(U)}).zero)",
					SplitConjAll(Case(
						"the identity family covers the object",
						By(cover)), Case(
						"the zero cochain is a cocycle",
						By(cycle)),
						Case(
							"use the augmentation of the original section",
							Derive(func(f *Argument) {
								f.Take(beta)
								f.Show(
									"its image is the quotient augmentation and its differential is zero",
									By(lift, square, module_homomorphism.HomZero.Read(i1)))
							}))))
				e.Show(
					"the connecting class of this witness is zero",
					By(
						given,
						pres,
						cover,
						pxIn,
						w,
						value(S, px, c),
						first_cech.FirstCechZeroValue.At(R, C, J, FPrime, resPrime, U, S)))
			}))
		preimage := b.Have(
			"a section with zero connecting class has a global preimage",
			"∀s:H. s∈F''(U).carrier ∧ «connecting»(s)=«firstKernel».zero ⇒ ∃x:E. x∈F(U).carrier ∧ p(U,x)=s",
			Derive(func(e *Argument) {
				s := e.FixAs[H]("s")
				in := e.Assume()
				S, c, rep := e.Obtain2As[Set[M], KC](
					"choose the cover and cocycle computing the connection",
					"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). «witness»(s,S,c)",
					By(
						given,
						in,
						At(
							CechConnectingWitnessExists,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							U,
							s)))
				parts := e.Conjuncts(
					rep,
					"the cover",
					"the connecting cocycle",
					"the lift")
				beta, lift := e.UnpackAs[MC](parts[2], "b")
				local := rows(e, S, parts[0])
				bound := e.Have(
					"the connecting cocycle is a first coboundary",
					"c∈coboundaries(«kernel cech»(S),1)",
					By(
						given,
						seq[0],
						in,
						rep,
						value(S, s, c),
						first_cech.FirstCechClassBoundary.At(R, C, J, FPrime, resPrime, U, S, c)))
				p0 := e.Have(
					"the quotient is linear in degree zero",
					"module_homomorphism(R,complex_module(«cech»(S),0),complex_module(«quotient cech»(S),0),«P»(S))",
					By(cochain_complex.CochainMapHom.Read(local[5]).AsFact().At(zero)))
				kills := e.Have(
					"the degree-zero quotient kills the inclusion",
					Statement{
						Binders: "∀w:(prod(num, num → prod(M, M)) → D).",
						Hypotheses: []string{
							"w ∈ «kernel cech»(S).terms(0)",
						},
						Conclusion: "«P»(S, «I»(S, w)) = complex_module(«quotient cech»(S), 0).zero",
					},
					Derive(func(f *Argument) {
						w := f.FixAs[KC]("w")
						f.Show(
							"the quotient zero agrees with the cochain zero",
							By(f.Assume(), local[7].At(zero, w)))
					}))
				v, corrected := e.ObtainAs[MC](
					"subtract a cochain boundary lift to make the middle lift closed",
					"∃v:(prod(num,num→prod(M,M))→E). v∈cocycles(«cech»(S),0) ∧ «P»(S,v)=«augQ»(S,s)",
					By(
						local[1],
						local[2],
						local[4],
						p0,
						kills,
						bound,
						lift,
						At(
							cechConnectingCorrectedLift,
							R,
							e.TermAs[chain_complex.ComplexOps[B, KC]]("«kernel cech»(S)"),
							e.TermAs[chain_complex.ComplexOps[B, MC]]("«cech»(S)"),
							e.TermAs[ModuleOps[B, QC]]("complex_module(«quotient cech»(S),0)"),
							e.TermAs[Fun2[Nat, KC, MC]]("λn:num. «I»(S)"),
							e.TermAs[Fun[MC, QC]]("«P»(S)"),
							beta,
							c)))
				x, global := e.ObtainAs[E](
					"glue the corrected cocycle to a global section",
					"∃x:E. x∈F(U).carrier ∧ «augM»(S,x)=v",
					By(given, seq[1], parts[0], corrected, cech_complex.CechZeroGlue.At(R, C, J, F, res, U, S, v)))
				same := e.Have(
					"the two quotient sections have equal augmentations",
					"«augQ»(S,p(U,x))=«augQ»(S,s)",
					By(
						given,
						pres,
						seq[4],
						parts[0],
						global,
						corrected,
						cech_complex.CechAugmentationNaturality.At(
							R, C, J, F, res, FDoublePrime, resDoublePrime, p, U, S, x)))
				inject := e.Have(
					"the augmentation is injective on quotient sections",
					"injective_on(F''(U).carrier,«augQ»(S))",
					By(
						given,
						seq[2],
						parts[0],
						cech_complex.CechZero.At(R, C, J, FDoublePrime, resDoublePrime, U, S),
						module_homomorphism.ModuleIsomorphismDef))
				e.Take(x)
				e.Show(
					"the glued section maps to the original section",
					By(
						in,
						global,
						same,
						module_homomorphism.HomIn.Read(pU).AsFact().At(x),
						e.Unfolded(inject, functions.InjectiveOnDef).At(e.TermAs[H]("p(U,x)"), s)))
			}))
		b.Show(
			"images and kernel agree at the quotient sections",
			By(at, vanish, preimage))
	}),
})}

// cechConnectingLocalLift — a section of F” lifts, on some covering
// family, to a 0-cochain of F whose image is the augmentation of the
// section.
var cechConnectingLocalLift = cechConnectingLocalLiftThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingLocalLift",
	Key:  "prop_ef65add5df0d736b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀s:H.",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"s∈F''(U).carrier",
		},
		Conclusion: "∃S:set(M). ∃b:(prod(num,num→prod(M,M))→E). " +
			"    S∈J(U) ∧ " +
			"    b∈site_cech_terms(C,F,res,S,0) ∧ " +
			"    site_cech_map(C,F'',S,p,b)=site_cech_augmentation(C,F'',res'',S,s)",
		Abbrev: Abbrev{
			{Name: "lift", Text: "λf:M. εx:E. x∈F(C.source(f)).carrier ∧ p(C.source(f),x)=res''(f,s)"},
			{Name: "aug", Text: "λS:set(M). site_cech_augmentation(C,F'',res'',S,s)"},
			{Name: "b", Text: "λS:set(M). λt:prod(num,num→prod(M,M)). " +
				"    COND(t∈overlap_tuples(C,S,0), " +
				"        res(snd(snd(t,0)),«lift»(fst(snd(t,0)))),F(overlap_source(C,t)).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		_ *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		s *Expr[H],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the site object",
			"the quotient section")
		coverage, shortExactSequence, siteObject, quotientSection :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		seq := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the quotient map",
			"injectivity and objectwise exactness",
			"local surjectivity")
		square := site.SheafMapNatural.Read(seq[4]).AsFact()
		middle := b.Have(
			"the middle sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(seq[1], site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		targetPre := b.Have(
			"the quotient section carriers form a presheaf",
			"site_presheaf(C,λW:A. F''(W).carrier,res'')",
			By(
				seq[2],
				site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime),
				site.ModuleSitePresheafDef.At(R, C, FDoublePrime, resDoublePrime)))
		target := b.Conjuncts(
			b.Unfolded(targetPre, site.SitePresheafDef),
			"the category",
			"restriction preserves membership",
			"identity law",
			"composition law")
		S, cover := b.ObtainAs[Set[M]](
			"choose a cover over which the section lifts",
			"∃S:set(M). S∈J(U) ∧ (∀f:M. f∈S ⇒ ∃x:E. x∈F(C.source(f)).carrier ∧ p(C.source(f),x)=res''(f,s))",
			By(siteObject, quotientSection, seq[6].At(U, s)))
		coverParts := b.Conjuncts(
			cover,
			"the covering family",
			"local preimage existence")
		arrows := b.Have(
			"the cover consists of arrows to U",
			"∀f:M. f∈S ⇒ f∈C.morphisms ∧ C.target(f)=U",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				c.Show(
					"the coverage gives the arrow and target",
					By(coverage, siteObject, coverParts[0], c.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
			}))
		subset := b.Have(
			"the cover is a subset of the morphisms",
			"S⊆C.morphisms",
			BySets(arrows))
		choose := b.Have(
			"the chosen sections map to the restrictions of s",
			"∀f:M. f∈S ⇒ «lift»(f)∈F(C.source(f)).carrier ∧ p(C.source(f),«lift»(f))=res''(f,s)",
			Derive(func(c *Argument) {
				f := c.FixAs[M]("f")
				exists := c.Have(
					"s lifts at the cover member",
					"∃x:E. x∈F(C.source(f)).carrier ∧ p(C.source(f),x)=res''(f,s)",
					By(c.Assume(), coverParts[1].At(f)))
				c.Show(
					"use the chosen preimage",
					By(HilbertDenoted, exists))
			}))
		beta := b.TermAs[Fun[overlapTuple, E]]("«b»(S)")
		betaIn := b.Have(
			"the chosen values define a natural zero cochain",
			"«b»(S)∈site_cech_terms(C,F,res,S,0)",
			By(
				middle,
				subset,
				choose,
				cech_refinement.CechRefinementZeroFromSections.At(R, C, F, res, S, b.TermAs[Fun[M, E]]("«lift»"))))
		image := b.TermAs[Fun[overlapTuple, H]]("site_cech_map(C,F'',S,p,«b»(S))")
		imageIn := b.Have(
			"the image of the lift is a quotient zero cochain",
			"site_cech_map(C,F'',S,p,«b»(S))∈site_cech_terms(C,F'',res'',S,0)",
			By(
				siteCategory,
				subset,
				seq[4],
				betaIn,
				cech_complex.CechMapTerms.At(
					R, C, F, res, FDoublePrime, resDoublePrime, S, p, b.Ctx().Nat(0), beta)))
		zeroImage := b.Have(
			"the image is normalized outside degree zero",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∉ overlap_tuples(C, S, 0)",
				},
				Conclusion: "site_cech_map(C, F'', S, p, «b»(S), t) = F''(overlap_source(C, t)).zero",
			},
			By(
				imageIn,
				cech_complex.InSiteCechTerms.At(C, FDoublePrime, resDoublePrime, S, b.Ctx().Nat(0), image)))
		eq := b.Have(
			"the chosen cochain maps to the augmented section",
			"site_cech_map(C,F'',S,p,«b»(S))=«aug»(S)",
			Funext(),
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				c.Cases(c.Term("t∈overlap_tuples(C,S,0)"))
				c.When(
					"an active tuple",
					func(d *Argument, in Fact) {
						f, g := d.TermAs[M]("fst(snd(t,0))"), d.TermAs[M]("snd(snd(t,0))")
						shape := d.Have(
							"the zero tuple has one leg over its source",
							"fst(snd(t,0))∈S ∧ "+
								"snd(snd(t,0))∈C.morphisms ∧ "+
								"C.target(snd(snd(t,0)))=C.source(fst(snd(t,0))) ∧ "+
								"overlap_source(C,t)=C.source(snd(snd(t,0)))",
							By(in, cech_complex.OverlapZeroTupleCoordinates.At(C, S, t)))
						comp := d.Have(
							"the quotient restrictions compose along the leg",
							"res''(snd(snd(t,0)),res''(fst(snd(t,0)),s))=res''(C.compose(fst(snd(t,0)),snd(snd(t,0))),s)",
							By(quotientSection, shape, arrows.At(f), target[3].At(g, f, s)))
						section := d.TermAs[E]("«lift»(fst(snd(t,0)))")
						natural := d.Have(
							"linearity of the coefficient map is natural for restriction",
							"p(overlap_source(C,t),res(snd(snd(t,0)),«lift»(fst(snd(t,0)))))=res''(snd(snd(t,0)),res''( "+
								"        fst(snd(t,0)),s))",
							By(Normalized, shape, choose.At(f), square.At(g, section)))
						d.Show(
							"the image value is the composite restriction of the section",
							Simp(Fwd(cech_complex.SiteCechAugmentationDef), Fwd(in)),
							By(
								in,
								natural,
								comp,
								cech_complex.CechMapAtDegree.At(C, FDoublePrime, S, p, b.Ctx().Nat(0), beta, t)))
					})
				c.Otherwise(
					"outside degree zero",
					func(d *Argument, off Fact) {
						d.Show(
							"both cochains have the normalized zero value",
							Simp(Fwd(cech_complex.SiteCechAugmentationDef), Fwd(off)),
							By(off, zeroImage.At(t)))
					})
			}))
		b.Take(S)
		b.Take(beta)
		b.Show(
			"the chosen lifted cochain lies on the chosen cover",
			By(coverParts[0], betaIn, eq))
	}),
})}

// cechRefineToLiftSections — a family of sections of F” over the members
// of a covering family lifts to F after refining the family.
var cechRefineToLiftSections = cechRefineToLiftSectionsThm{family.Add(registry.ProofEntry{
	Name: "cechRefineToLiftSections",
	Key:  "prop_f8a30879aac894f3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀x:(M→H).",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"S∈J(U)",
			"∀f:M. f∈S ⇒ x(f)∈F''(C.source(f)).carrier",
		},
		Conclusion: "∃T:set(M). ∃ρ:(M→prod(M,M)). ∃v:(M→E). " +
			"    T∈J(U) ∧ " +
			"    site_refinement(C,S,T,ρ) ∧ " +
			"    (∀g:M. g∈T ⇒ v(g)∈F(C.source(g)).carrier ∧ p(C.source(g),v(g))=res''(snd(ρ(g)),x(fst(ρ(g)))))",
		Abbrev: Abbrev{
			{Name: "local cover", Text: "λf:M. λY:set(M). " +
				"    Y∈J(C.source(f)) ∧ " +
				"    (∀h:M. h∈Y ⇒ ∃b:E. b∈F(C.source(h)).carrier ∧ p(C.source(h),b)=res''(h,x(f)))"},
			{Name: "W", Text: "λf:M. εY:set(M). «local cover»(f,Y)"},
			{Name: "T", Text: "{C.compose(f,h):M | f:M,h:M | f∈S ∧ h∈«W»(f)}"},
			{Name: "lift condition", Text: "λg:M. λf:M. λh:M. λb:E. " +
				"    b∈F(C.source(g)).carrier ∧ p(C.source(g),b)=res''(h,x(f))"},
			{Name: "factor", Text: "λg:M. λq:prod(M,M). " +
				"    fst(q)∈S ∧ " +
				"    snd(q)∈C.morphisms ∧ " +
				"    C.source(snd(q))=C.source(g) ∧ " +
				"    C.target(snd(q))=C.source(fst(q)) ∧ " +
				"    C.compose(fst(q),snd(q))=g ∧ " +
				"    (∃b:E. «lift condition»(g,fst(q),snd(q),b))"},
			{Name: "ρ", Text: "λg:M. εq:prod(M,M). «factor»(g,q)"},
			{Name: "v", Text: "λg:M. εb:E. «lift condition»(g,fst(«ρ»(g)),snd(«ρ»(g)),b)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		S *Expr[Set[M]],
		x *Arrow[M, H],
		given Fact,
	) {
		type Ref = Fun[M, Prod[M, M]]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the base object",
			"the original cover",
			"the family of sections over cover members")
		coverage, shortExactSequence, baseObject, originalCover, familySectionsCover :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		seq := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion",
			"the quotient",
			"section exactness",
			"local surjectivity")
		cov := b.Conjuncts(
			b.Unfolded(coverage, site.CoverageDef),
			"the category",
			"covering arrows",
			"identity covers",
			"pullbacks",
			"composition")
		arrows := b.Have(
			"every original member is a morphism with source a site object",
			"∀f:M. f∈S ⇒ f∈C.morphisms ∧ C.source(f)∈C.objects",
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"use the covering arrow law and the source of a morphism",
					By(
						baseObject,
						originalCover,
						e.Assume(),
						cov[1].At(U, S, f),
						category.MorphismEnds.Read(cov[0]).AsFact().At(f)))
			}))
		W := b.TermAs[Fun[M, Set[M]]]("«W»")
		locals := b.Have(
			"the chosen local covers give lifts of the section restrictions",
			"∀f:M. f∈S ⇒ «local cover»(f,«W»(f))",
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				in := e.Assume()
				ex := e.Have(
					"local surjectivity gives a suitable cover",
					"∃Y:set(M). «local cover»(f,Y)",
					By(in, arrows.At(f), familySectionsCover.At(f), seq[6].At(e.TermAs[A]("C.source(f)"), x.Apply(f))))
				e.Show(
					"choose the cover with these lifts",
					By(HilbertDenoted, ex))
			}))
		cover := b.Have(
			"the composed families cover the base",
			"«T»∈J(U)",
			By(given, locals, cov[4].At(U, S, W)))
		chosen := b.Have(
			"each new member has the indicated factorization and section lift",
			"∀g:M. g∈«T» ⇒ «factor»(g,«ρ»(g))",
			Derive(func(e *Argument) {
				e.FixAs[M]("g")
				member := e.Assume()
				f, k, decomp := e.Obtain2As[M, M](
					"write this member as a composite",
					"∃f k:M. f∈S ∧ k∈«W»(f) ∧ g=C.compose(f,k)",
					BySets(member))
				ends := e.Have(
					"the second arrow is a member of a cover of the first arrow's source",
					"k∈C.morphisms ∧ C.target(k)=C.source(f) ∧ C.source(g)=C.source(k)",
					By(
						decomp,
						arrows.At(f),
						locals.At(f),
						cov[1].At(e.TermAs[A]("C.source(f)"), e.TermAs[Set[M]]("«W»(f)"), k),
						category.CompositeMorphism.Read(cov[0]).AsFact().At(k, f)))
				ex := e.Have(
					"the selected composite has a section lift through its factor",
					"∃q:prod(M,M). «factor»(g,q)",
					Derive(func(fa *Argument) {
						fa.Take(fa.TermAs[Prod[M, M]]("(f,k)"))
						fa.Show(
							"the admissible pair lifts the restriction by local surjectivity",
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(decomp, ends, locals.At(f)))
					}))
				e.Show(
					"choose the factorization with its local solution",
					By(HilbertDenoted, ex))
			}))
		T, rho, v := b.TermAs[Set[M]]("«T»"), b.TermAs[Ref]("«ρ»"), b.TermAs[Fun[M, E]]("«v»")
		ref := b.Have(
			"the chosen factors give a refinement",
			"site_refinement(C,S,«T»,«ρ»)",
			By(chosen, site.SiteRefinementDef.At(C, S, T, rho)))
		choice := b.Have(
			"a nonempty local fibre contains the selected lift",
			Statement{
				Binders: "∀g f h:M.",
				Hypotheses: []string{
					"∃b:E. «lift condition»(g, f, h, b)",
				},
				Conclusion: "«lift condition»(g, f, h, εb:E. «lift condition»(g, f, h, b))",
			},
			Derive(func(e *Argument) {
				e.FixAs[M]("g")
				e.FixAs[M]("f")
				e.FixAs[M]("h")
				e.Show(
					"choose an element of the fibre",
					By(HilbertDenoted, e.Assume()))
			}))
		lift := b.Have(
			"the chosen section over each arrow maps to the specified restriction",
			"∀g:M. g∈«T» ⇒ «lift condition»(g,fst(«ρ»(g)),snd(«ρ»(g)),«v»(g))",
			Derive(func(e *Argument) {
				g := e.FixAs[M]("g")
				ex := e.Have(
					"the factor has a local preimage",
					"∃b:E. «lift condition»(g,fst(«ρ»(g)),snd(«ρ»(g)),b)",
					By(e.Assume(), chosen.At(g)))
				e.Show(
					"read the value of the chosen local lift",
					By(ex, choice.At(g, e.TermAs[M]("fst(«ρ»(g))"), e.TermAs[M]("snd(«ρ»(g))"))))
			}))
		b.Take(T)
		b.Take(rho)
		b.Take(v)
		b.Show(
			"the composite cover and its lifts give the refinement data",
			By(cover, ref, lift))
	}),
})}

// cechRefineToLiftZeroCochain — a 0-cochain of F” on a covering family
// lifts to a 0-cochain of F on a refinement, with image the refined
// cochain.
var cechRefineToLiftZeroCochain = cechRefineToLiftZeroCochainThm{family.Add(registry.ProofEntry{
	Name: "cechRefineToLiftZeroCochain",
	Key:  "prop_8cd2f03382309df2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀α:(prod(num,num→prod(M,M))→H).",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"S∈J(U)",
			"α∈site_cech_terms(C,F'',res'',S,0)",
		},
		Conclusion: "∃T:set(M). ∃ρ:(M→prod(M,M)). ∃b:(prod(num,num→prod(M,M))→E). " +
			"    T∈J(U) ∧ " +
			"    site_refinement(C,S,T,ρ) ∧ " +
			"    b∈site_cech_terms(C,F,res,T,0) ∧ " +
			"    «P»(T,b)=site_cech_refinement(C,F'',T,ρ,α)",
		Abbrev: Abbrev{
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
			{Name: "tuple", Text: "λf:M. λg:M. (0,λj:num. COND(j=0,(f,g),junk))"},
			{Name: "identity tuple", Text: "λf:M. «tuple»(f,C.identity(C.source(f)))"},
			{Name: "sections", Text: "λf:M. α(«identity tuple»(f))"},
			{Name: "lift", Text: "λT:set(M). λv:(M→E). λt:prod(num,num→prod(M,M)). " +
				"    COND(t∈overlap_tuples(C,T,0), " +
				"        res(snd(snd(t,0)),v(fst(snd(t,0)))),F(overlap_source(C,t)).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		S *Expr[Set[M]],
		α *Arrow[overlapTuple, H],
		given Fact,
	) {
		type MC = Fun[overlapTuple, E]
		type QC = Fun[overlapTuple, H]
		type Ref = Fun[M, Prod[M, M]]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the base object",
			"the original cover",
			"the quotient zero cochain")
		coverage, shortExactSequence, baseObject, originalCover, quotientZeroCochain :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		seq := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion",
			"the quotient",
			"section exactness",
			"local surjectivity")
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		cat := siteCategory
		arrows := b.Have(
			"each cover consists of morphisms",
			"∀Y:set(M). Y∈J(U) ⇒ Y⊆C.morphisms",
			Derive(func(e *Argument) {
				Y := e.FixAs[Set[M]]("Y")
				in := e.Assume()
				e.Show(
					"apply the covering arrow law",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(f *Argument) {
						m := f.FixAs[M]("m")
						f.Show(
							"each listed member is a morphism",
							By(coverage, in, baseObject, f.Assume(), site.CoverageArrows.At(C, J, U, Y, m)))
					}))
			}))
		orig := b.Have(
			"the original covering family consists of arrows",
			"S⊆C.morphisms",
			By(originalCover, arrows.At(S)))
		pres := b.Have(
			"the middle and quotient sheaves are module presheaves",
			"module_site_presheaf(R,C,F,res) ∧ module_site_presheaf(R,C,F'',res'')",
			By(
				seq[1],
				seq[2],
				site.ModuleSiteSheafDef.At(R, C, J, F, res),
				site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime)))
		middle := b.Have(
			"the middle sheaf carriers form a presheaf",
			"site_presheaf(C,λW:A. F(W).carrier,res)",
			By(pres, site.ModuleSitePresheafDef.At(R, C, F, res)))
		rules := b.Conjuncts(
			b.Unfolded(middle, site.SitePresheafDef),
			"the category",
			"sections restrict",
			"identities restrict trivially",
			"restrictions compose")
		identities := b.Have(
			"the tuple of a member with the identity leg is active over the member's source",
			Statement{
				Binders: "∀Y:set(M). ∀g:M.",
				Hypotheses: []string{
					"Y ⊆ C.morphisms",
					"g ∈ Y",
				},
				Conclusion: "«identity tuple»(g) ∈ overlap_tuples(C, Y, 0) ∧ " +
					"overlap_source(C, «identity tuple»(g)) = C.source(g)",
			},
			Derive(func(e *Argument) {
				Y, g := e.FixAs[Set[M]]("Y"), e.FixAs[M]("g")
				in := e.Assume()
				geom := e.Have(
					"the identity on the source is a morphism with both ends there",
					"C.identity(C.source(g))∈C.morphisms ∧ "+
						"C.source(C.identity(C.source(g)))=C.source(g) ∧ "+
						"C.target(C.identity(C.source(g)))=C.source(g)",
					BySets(
						in,
						category.MorphismEnds.Read(cat).AsFact().At(g),
						category.IdentityMorphism.Read(cat).AsFact().At(e.TermAs[A]("C.source(g)"))))
				e.Show(
					"a single leg into a member is a tuple of degree zero",
					By(in, geom, cech_complex.ZeroOverlapTuple.At(C, Y, g, e.TermAs[M]("C.identity(C.source(g))"))))
			}))
		zero := b.Ctx().Nat(0)
		sections := b.Have(
			"the quotient cochain gives a section over the source of each original arrow",
			"∀f:M. f∈S ⇒ «sections»(f)∈F''(C.source(f)).carrier",
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				in := e.Assume()
				geom := GroupPremises(orig, in, identities.At(S, f))
				e.Show(
					"read the quotient cochain at the identity leg",
					By(
						quotientZeroCochain,
						geom,
						cech_complex.InSiteCechTerms.At(C, FDoublePrime, resDoublePrime, S, zero, α)))
			}))
		T, rho, v, data := b.Obtain3As[Set[M], Ref, Fun[M, E]](
			"refine the cover so these sections lift",
			"∃T:set(M). ∃ρ:(M→prod(M,M)). ∃v:(M→E). "+
				"    T∈J(U) ∧ "+
				"    site_refinement(C,S,T,ρ) ∧ "+
				"    (∀g:M. "+
				"        g∈T ⇒ "+
				"        v(g)∈F(C.source(g)).carrier ∧ p(C.source(g),v(g))=res''(snd(ρ(g)),«sections»(fst(ρ(g)))))",
			By(
				given,
				sections,
				At(
					cechRefineToLiftSections,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					S,
					b.TermAs[Fun[M, H]]("«sections»"))))
		r := b.Conjuncts(
			data,
			"the refining cover",
			"the refinement",
			"the lifted sections")
		refined := b.Have(
			"the refining covering family consists of arrows",
			"T⊆C.morphisms",
			By(r[0], arrows.At(T)))
		beta := b.TermAs[MC]("«lift»(T,v)")
		image := b.TermAs[QC]("«P»(T,«lift»(T,v))")
		pull := b.TermAs[QC]("site_cech_refinement(C,F'',T,ρ,α)")
		betaIn := b.Have(
			"the chosen lifts form a natural zero cochain",
			"«lift»(T,v)∈site_cech_terms(C,F,res,T,0)",
			By(pres, refined, r[2], cech_refinement.CechRefinementZeroFromSections.At(R, C, F, res, T, v)))
		terms := b.Have(
			"the image and the pullback are both quotient zero cochains",
			"«P»(T,«lift»(T,v))∈site_cech_terms(C,F'',res'',T,0) ∧ "+
				"site_cech_refinement(C,F'',T,ρ,α)∈site_cech_terms(C,F'',res'',T,0)",
			By(
				cat,
				pres,
				orig,
				refined,
				r[1],
				seq[4],
				quotientZeroCochain,
				betaIn,
				cech_complex.CechMapTerms.At(R, C, F, res, FDoublePrime, resDoublePrime, T, p, zero, beta),
				cech_refinement.CechRefinementTerms.At(C, FDoublePrime, resDoublePrime, S, T, rho, zero, α)))
		eq := b.Have(
			"the two quotient cochains agree at every identity tuple of the refinement",
			Statement{
				Binders: "∀g:M.",
				Hypotheses: []string{
					"g ∈ T",
				},
				Conclusion: "«P»(T, «lift»(T, v), «identity tuple»(g)) = " +
					"site_cech_refinement(C, F'', T, ρ, α, «identity tuple»(g))",
			},
			Derive(func(e *Argument) {
				g := e.FixAs[M]("g")
				in := e.Assume()
				t := e.TermAs[overlapTuple]("«identity tuple»(g)")
				geom := GroupPremises(refined, in, identities.At(T, g))
				f, k := e.TermAs[M]("fst(ρ(g))"), e.TermAs[M]("snd(ρ(g))")
				factors := e.Have(
					"the selected factor consists of a cover member and a leg",
					"fst(ρ(g))∈S ∧ snd(ρ(g))∈C.morphisms ∧ C.target(snd(ρ(g)))=C.source(fst(ρ(g)))",
					By(in, e.Unfolded(r[1], site.SiteRefinementDef).At(g)))
				obj := e.Have(
					"the source of a refining member is an object",
					"C.source(g)∈C.objects",
					BySets(in, refined, category.MorphismEnds.Read(cat).AsFact().At(g)))
				idValue := e.Have(
					"restriction along the identity fixes the section",
					"res(C.identity(C.source(g)),v(g))=v(g)",
					By(obj, in, r[2].At(g), rules[2].At(e.TermAs[A]("C.source(g)"), e.TermAs[E]("v(g)"))))
				liftValue := e.Have(
					"the chosen lift takes its section value at the identity leg",
					"«lift»(T,v,«identity tuple»(g))=v(g)",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(geom, idValue))
				left := e.Have(
					"the image of the lift reads the prescribed restriction",
					"«P»(T,«lift»(T,v),«identity tuple»(g))=res''(snd(ρ(g)),«sections»(fst(ρ(g))))",
					By(
						in,
						geom,
						liftValue,
						r[2].At(g),
						cech_complex.CechMapAtDegree.At(C, FDoublePrime, T, p, zero, beta, t)))
				right := e.Have(
					"the pullback of the original cochain reads that same restriction",
					"site_cech_refinement(C,F'',T,ρ,α,«identity tuple»(g))=res''(snd(ρ(g)),«sections»(fst(ρ(g))))",
					By(
						cat,
						orig,
						refined,
						r[1],
						geom,
						in,
						quotientZeroCochain,
						factors,
						cech_refinement.CechRefinementAtDegree.At(C, FDoublePrime, resDoublePrime, S, T, rho, zero, α, t),
						cechRefinedIdentityTuple.At(C, S, T, rho, g),
						cechZeroCochainCoordinates.At(C, FDoublePrime, resDoublePrime, S, α, f, k)))
				e.Show(
					"the two coefficient values agree",
					By(left, right))
			}))
		b.Take(T)
		b.Take(rho)
		b.Take(beta)
		b.Show(
			"the refinement carries a lift of the pulled zero cochain",
			By(
				r[0],
				r[1],
				betaIn,
				cat,
				refined,
				terms,
				eq,
				cechZeroCochainDetermined.At(C, FDoublePrime, resDoublePrime, T, image, pull)))
	}),
})}

// cechZeroCochainCoordinates — a 0-cochain is determined at each tuple of
// degree zero by its value at the single leg of that tuple.
var cechZeroCochainCoordinates = cechZeroCochainCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "cechZeroCochainCoordinates",
	Key:  "prop_138d47b66860895a",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S:set(M). " +
			"∀α:(prod(num,num→prod(M,M))→D). " +
			"∀f g:M.",
		Hypotheses: []string{
			"category(C)",
			"S⊆C.morphisms",
			"α∈site_cech_terms(C,F,res,S,0)",
			"f∈S",
			"g∈C.morphisms",
			"C.target(g)=C.source(f)",
		},
		Conclusion: "α(«tuple»(f,g))=res(g,α(«identity tuple»(f))) ∧ " +
			"α(«identity tuple»(f))∈F(C.source(f)).carrier",
		Abbrev: Abbrev{
			{Name: "tuple", Text: "λf:M. λg:M. (0,λj:num. COND(j=0,(f,g),junk))"},
			{Name: "identity tuple", Text: "λf:M. «tuple»(f,C.identity(C.source(f)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		α *Arrow[overlapTuple, D],
		f, g *Expr[M],
		given Fact,
	) {
		geometry := b.Have(
			"the basic tuple restricts to the chosen leg",
			"«identity tuple»(f)∈overlap_tuples(C,S,0) ∧ "+
				"overlap_source(C,«identity tuple»(f))=C.source(f) ∧ "+
				"overlap_pull(C,«identity tuple»(f),g)=«tuple»(f,g)",
			By(given, cech_complex.OverlapZeroTupleIdentityPull.At(C, S, f, g)))
		b.Show(
			"a natural cochain restricts its value at the identity tuple along the leg",
			By(given, geometry, cech_complex.InSiteCechTerms.At(C, F, res, S, b.Ctx().Nat(0), α)))
	}),
})}

// cechZeroCochainDetermined — two 0-cochains that agree at the identity
// tuple of every member agree everywhere.
var cechZeroCochainDetermined = cechZeroCochainDeterminedThm{family.Add(registry.ProofEntry{
	Name: "cechZeroCochainDetermined",
	Key:  "prop_1b212471990642",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀S:set(M). " +
			"∀α β:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"category(C)",
			"S⊆C.morphisms",
			"α∈site_cech_terms(C,F,res,S,0)",
			"β∈site_cech_terms(C,F,res,S,0)",
			"∀f:M. f∈S ⇒ α(«identity tuple»(f))=β(«identity tuple»(f))",
		},
		Conclusion: "α=β",
		Abbrev: Abbrev{
			{Name: "tuple", Text: "λf:M. λg:M. (0,λj:num. COND(j=0,(f,g),junk))"},
			{Name: "identity tuple", Text: "λf:M. «tuple»(f,C.identity(C.source(f)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Expr[Set[M]],
		α, β *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the category",
			"the cover arrows",
			"the first natural cochain",
			"the second natural cochain",
			"identity tuple agreement")
		firstNaturalCochain, secondNaturalCochain, identityTupleAgreement :=
			hypotheses[2], hypotheses[3], hypotheses[4]
		b.Show(
			"the cochain values are equal on every tuple",
			Funext(),
			Derive(func(e *Argument) {
				t := e.FixAs[overlapTuple]("t")
				e.Cases(e.Term("t∈overlap_tuples(C,S,0)"))
				e.When(
					"a degree-zero tuple",
					func(f *Argument, in Fact) {
						member, leg := f.TermAs[M]("fst(snd(t,0))"), f.TermAs[M]("snd(snd(t,0))")
						shape := f.Have(
							"the tuple is determined by the member and its single leg",
							"t=«tuple»(fst(snd(t,0)),snd(snd(t,0))) ∧ "+
								"fst(snd(t,0))∈S ∧ "+
								"snd(snd(t,0))∈C.morphisms ∧ "+
								"C.target(snd(snd(t,0)))=C.source(fst(snd(t,0)))",
							By(in, cech_complex.OverlapZeroTupleCoordinates.At(C, S, t)))
						f.Show(
							"the identity values and therefore their restrictions agree",
							By(
								given,
								shape,
								identityTupleAgreement.At(member),
								cechZeroCochainCoordinates.At(C, F, res, S, α, member, leg),
								cechZeroCochainCoordinates.At(C, F, res, S, β, member, leg)))
					})
				e.Otherwise(
					"outside degree zero",
					func(f *Argument, off Fact) {
						f.Show(
							"both cochains take the prescribed zero value",
							By(
								firstNaturalCochain,
								secondNaturalCochain,
								off,
								cech_complex.InSiteCechTerms.At(C, F, res, S, b.Ctx().Nat(0), α),
								cech_complex.InSiteCechTerms.At(C, F, res, S, b.Ctx().Nat(0), β)))
					})
			}))
	}),
})}

// cechRefinedIdentityTuple — refining the identity tuple of a member gives
// the single leg of the refined factorization.
var cechRefinedIdentityTuple = cechRefinedIdentityTupleThm{family.Add(registry.ProofEntry{
	Name: "cechRefinedIdentityTuple",
	Key:  "prop_cddec6c69abb0353",
	Build: family.Theorem(Statement{
		Binders:    "∀C:category_ops(A,M). ∀S T:set(M). ∀ρ:(M→prod(M,M)). ∀f:M.",
		Hypotheses: []string{"category(C)", "site_refinement(C,S,T,ρ)", "f∈T"},
		Conclusion: "overlap_refine(C,ρ,«identity tuple»(f))=«tuple»(fst(ρ(f)),snd(ρ(f)))",
		Abbrev: Abbrev{
			{Name: "tuple", Text: "λf:M. λg:M. (0,λj:num. COND(j=0,(f,g),junk))"},
			{Name: "identity tuple", Text: "λf:M. «tuple»(f,C.identity(C.source(f)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		f *Expr[M],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the category",
			"the refinement",
			"the refining family member")
		category2, refinement, refiningFamilyMember := hypotheses[0], hypotheses[1], hypotheses[2]
		k := b.TermAs[M]("snd(ρ(f))")
		unit := b.Have(
			"the refinement factor composes on the right with the identity of its source",
			"C.compose(snd(ρ(f)),C.identity(C.source(f)))=snd(ρ(f))",
			By(
				refiningFamilyMember,
				b.Unfolded(refinement, site.SiteRefinementDef).At(f),
				category.RightUnit.Read(category2).AsFact().At(k)))
		index := b.Have(
			"only the zero coordinate is at most zero",
			"∀j:num. j≤0 ⇔ j=0",
			ByArith())
		projection := pairs.Snd.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Nat, Prod[M, M]]]())
		b.Show(
			"refining the identity tuple leaves the selected factor as its leg",
			Simp(
				Fwd(cech_refinement.OverlapRefineDef),
				Fwd(pairs.Fst),
				Fwd(projection),
				Fwd(pairs.PairEq),
				Fwd(index)),
			SplitConj(Case(
				"the degree stays zero",
				Refl()), Case(
				"the only entry records the chosen factor",
				Funext(),
				Derive(func(e *Argument) {
					e.FixAs[Nat]("j")
					e.Cases(e.Term("j=0"))
					e.When(
						"the factor at zero",
						func(f *Argument, active Fact) {
							f.Show(
								"the chosen factor is composed with an identity",
								active.Rw(),
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(unit))
						})
					e.Otherwise(
						"the later indexes are padded",
						func(f *Argument, off Fact) {
							f.Show(
								"both sides take the padding value",
								By(off))
						})
				}))))
	}),
})}

// CechCoefficientSquare — the Čech cochain maps induced by maps of
// presheaves form a commuting square when the maps of presheaves do.
var CechCoefficientSquare = cechCoefficientSquareThm{family.Add(registry.ProofEntry{
	Name: "CechCoefficientSquare",
	Key:  "prop_b98eb99c21303663",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀r:(M→E→E). " +
			"∀K:(A→module_ops(B,H)). " +
			"∀s:(M→H→H). " +
			"∀L:(A→module_ops(B,I)). " +
			"∀t:(M→I→I). " +
			"∀f:(A→D→E). " +
			"∀g:(A→E→I). " +
			"∀h:(A→D→H). " +
			"∀k:(A→H→I). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"category(C)",
			"S⊆C.morphisms",
			"site_sheaf_map(R,C,F,res,G,r,f)",
			"site_sheaf_map(R,C,G,r,L,t,g)",
			"site_sheaf_map(R,C,F,res,K,s,h)",
			"site_sheaf_map(R,C,K,s,L,t,k)",
			"c∈site_cech_terms(C,F,res,S,n)",
			"∀U:A. ∀x:D. U∈C.objects ∧ x∈F(U).carrier ⇒ g(U,f(U,x))=k(U,h(U,x))",
		},
		Conclusion: "«g»(«f»(c))=«k»(«h»(c))",
		Abbrev: Abbrev{
			{Name: "f", Text: "site_cech_map(C,G,S,f)"},
			{Name: "g", Text: "site_cech_map(C,L,S,g)"},
			{Name: "h", Text: "site_cech_map(C,K,S,h)"},
			{Name: "k", Text: "site_cech_map(C,L,S,k)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		r *Arrow2[M, E, E],
		K *Arrow[A, ModuleOps[B, H]],
		s *Arrow2[M, H, H],
		L *Arrow[A, ModuleOps[B, I]],
		t *Arrow2[M, I, I],
		f *Arrow2[A, D, E],
		g *Arrow2[A, E, I],
		h *Arrow2[A, D, H],
		k *Arrow2[A, H, I],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		rules := b.Conjuncts(
			given,
			"the category",
			"the family of morphisms",
			"the top map",
			"the right map",
			"the left map",
			"the bottom map",
			"the source cochain",
			"the section squares")
		fc := b.TermAs[Fun[overlapTuple, E]]("«f»(c)")
		hc := b.TermAs[Fun[overlapTuple, H]]("«h»(c)")
		goF := b.TermAs[Fun[overlapTuple, I]]("«g»(«f»(c))")
		koH := b.TermAs[Fun[overlapTuple, I]]("«k»(«h»(c))")
		first := b.Have(
			"each first map gives a degree-n cochain",
			"«f»(c)∈site_cech_terms(C,G,r,S,n) ∧ «h»(c)∈site_cech_terms(C,K,s,S,n)",
			By(
				given,
				cech_complex.CechMapTerms.At(R, C, F, res, G, r, S, f, n, c),
				cech_complex.CechMapTerms.At(R, C, F, res, K, s, S, h, n, c)))
		second := b.Have(
			"both composites give degree-n cochains",
			"«g»(«f»(c))∈site_cech_terms(C,L,t,S,n) ∧ «k»(«h»(c))∈site_cech_terms(C,L,t,S,n)",
			By(
				given,
				first,
				cech_complex.CechMapTerms.At(R, C, G, r, L, t, S, g, n, fc),
				cech_complex.CechMapTerms.At(R, C, K, s, L, t, S, k, n, hc)))
		b.Show(
			"the two composites agree on all tuples",
			Funext(),
			Derive(func(e *Argument) {
				u := e.FixAs[overlapTuple]("u")
				e.Cases(e.Term("u∈overlap_tuples(C,S,n)"))
				e.When(
					"an active overlap tuple",
					func(d *Argument, in Fact) {
						W := d.TermAs[A]("overlap_source(C,u)")
						x := d.TermAs[D]("c(u)")
						section := d.Have(
							"the source value belongs to the module of sections on this overlap",
							"overlap_source(C,u)∈C.objects ∧ c(u)∈F(overlap_source(C,u)).carrier",
							By(
								rules[0],
								rules[6],
								in,
								cech_complex.OverlapSourceObject.At(C, S, n, u),
								cech_complex.InSiteCechTerms.At(C, F, res, S, n, c)))
						top := d.Have(
							"evaluate the top and right maps at this tuple",
							"«g»(«f»(c),u)=g(overlap_source(C,u),f(overlap_source(C,u),c(u)))",
							By(
								in,
								cech_complex.CechMapAtDegree.At(C, G, S, f, n, c, u),
								cech_complex.CechMapAtDegree.At(C, L, S, g, n, fc, u)))
						bottom := d.Have(
							"evaluate the left and bottom maps at this tuple",
							"«k»(«h»(c),u)=k(overlap_source(C,u),h(overlap_source(C,u),c(u)))",
							By(
								in,
								cech_complex.CechMapAtDegree.At(C, K, S, h, n, c, u),
								cech_complex.CechMapAtDegree.At(C, L, S, k, n, hc, u)))
						d.Show(
							"the section square commutes at the overlap source",
							By(section, top, bottom, rules[7].At(W, x)))
					})
				e.Otherwise(
					"a tuple outside the degree",
					func(d *Argument, off Fact) {
						d.Show(
							"both degree-n cochains have the normalized zero value",
							By(
								off,
								second,
								cech_complex.InSiteCechTerms.At(C, L, t, S, n, goF),
								cech_complex.InSiteCechTerms.At(C, L, t, S, n, koH)))
					})
			}))
	}),
})}

// CechTermKernelPreimage — for a short exact sequence 0 → F' → F → F” → 0
// of sheaves of modules, a Čech cochain of F killed by p is the image of a
// cochain of F': over each object the sequence is exact, so every value
// has a preimage section, and the preimages form a cochain.
var CechTermKernelPreimage = cechTermKernelPreimageThm{family.Add(registry.ProofEntry{
	Name: "CechTermKernelPreimage",
	Key:  "prop_e19a9a6a064150ec",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀b:(prod(num, num → prod(M, M)) → E).",
		Hypotheses: []string{
			"site_short_exact(R, C, J, F', res', F, res, F'', res'', i, p)",
			"S ⊆ C.morphisms",
			"b ∈ site_cech_terms(C, F, res, S, n)",
			"site_cech_map(C, F'', S, p, b) = site_cech_complex(R, C, F'', res'', S).zero",
		},
		Conclusion: "∃c:(prod(num, num → prod(M, M)) → D). " +
			"    c ∈ site_cech_terms(C, F', res', S, n) ∧ site_cech_map(C, F, S, i, c) = b",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		S *Expr[Set[M]],
		n *Expr[Nat],
		b *Arrow[overlapTuple, E],
		exact, arrows, cochain, killed Fact,
	) {
		sequence := a.Conjuncts(
			a.Unfolded(exact, site.SiteShortExactDef),
			"F' is a sheaf of modules",
			"F is a sheaf of modules",
			"F'' is a sheaf of modules",
			"i is a map of presheaves",
			"p is a map of presheaves",
			"over each object i is injective with image the kernel of p",
			"p is locally onto")
		kernel := a.Have(
			"F' is a presheaf of modules",
			"module_site_presheaf(R, C, F', res')",
			By(sequence[0], site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime)))
		category := a.Have(
			"the base is a category",
			"category(C)",
			By(site.ModulePresheafSets.Read(kernel), site.SitePresheafDef))
		objectwise := a.Have(
			"over the source of a tuple of degree n the sequence is exact",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "injective_on(F'(overlap_source(C, t)).carrier, i(overlap_source(C, t))) ∧ " +
					"exact_at(F''(overlap_source(C, t)).zero, " +
					"    F'(overlap_source(C, t)).carrier, " +
					"    F(overlap_source(C, t)).carrier, " +
					"    i(overlap_source(C, t)), " +
					"    p(overlap_source(C, t)))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				in := c.Assume()
				c.Show(
					"the source of the tuple is an object",
					By(
						category,
						in,
						cech_complex.OverlapSourceObject.At(C, S, n, t),
						sequence[5].At(c.TermAs[A]("overlap_source(C, t)"))))
			}))
		injective := a.Have(
			"i is injective over the sources of the tuples",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "injective_on(F'(overlap_source(C, t)).carrier, i(overlap_source(C, t)))",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				c.Show(
					"read the injective half",
					By(c.Assume(), objectwise.At(t)))
			}))
		preimages := a.Have(
			"every value of b has a preimage section",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "∃s:D. s ∈ F'(overlap_source(C, t)).carrier ∧ i(overlap_source(C, t), s) = b(t)",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[overlapTuple]("t")
				in := c.Assume()
				value := c.TermAs[E]("b(t)")
				section := c.Have(
					"the value of b is a section of F",
					"b(t) ∈ F(overlap_source(C, t)).carrier",
					By(in, cochain, cech_complex.InSiteCechTerms.At(C, F, res, S, n, b)))
				vanishes := c.Have(
					"the image of b is zero at t",
					"site_cech_map(C, F'', S, p, b, t) = F''(overlap_source(C, t)).zero",
					Simp(Fwd(killed), Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexZeroDef)),
					Basic())
				zero := c.Have(
					"p kills the value of b",
					"p(overlap_source(C, t), b(t)) = F''(overlap_source(C, t)).zero",
					By(Normalized, in, vanishes, cech_complex.CechMapAtDegree.At(C, FDoublePrime, S, p, n, b, t)))
				middle := c.Unfolded(GroupPremises(in, objectwise.At(t)), module_homomorphism.ExactAtDef)
				c.Show(
					"exactness puts the value in the image of i",
					By(
						section,
						zero,
						middle,
						group_homomorphism.InKernel.At(
							c.TermAs[H]("F''(overlap_source(C, t)).zero"),
							c.TermAs[Set[E]]("F(overlap_source(C, t)).carrier"),
							c.TermAs[Fun[E, H]]("p(overlap_source(C, t))"),
							value),
						set_basic.InImage.At(
							c.TermAs[Fun[D, E]]("i(overlap_source(C, t))"),
							c.TermAs[Set[D]]("F'(overlap_source(C, t)).carrier"),
							value)))
			}))
		a.Show(
			"the preimages form a cochain of F'",
			By(
				kernel,
				arrows,
				sequence[3],
				injective,
				cochain,
				preimages,
				cech_complex.CechDegreeUniqueLift.At(R, C, FPrime, resPrime, F, res, S, i, n, b)))
	}),
})}

// cechConnectingDifference — two connecting witnesses of one section of F”
// on one covering family have cocycles differing by a coboundary.
var cechConnectingDifference = cechConnectingDifferenceThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingDifference",
	Key:  "prop_f0331e5a4e6e7d54",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀Q:complex_ops(B,D). " +
			"∀T:complex_ops(B,E). " +
			"∀V:module_ops(B,H). " +
			"∀i:(num→D→E). " +
			"∀p:(E→H). " +
			"∀b b':E. " +
			"∀c c':D.",
		Hypotheses: []string{"cochain_complex(R,Q)", "cochain_complex(R,T)", "cochain_map(R,Q,T,i)",
			"module_homomorphism(R,complex_module(T,0),V,p)", "injective_on(Q.terms(1),i(1))",
			"∀x:E. x∈T.terms(0) ∧ p(x)=V.zero ⇒ ∃a:D. a∈Q.terms(0) ∧ i(0,a)=x",
			"b∈T.terms(0)", "b'∈T.terms(0)", "p(b)=p(b')", "c∈Q.terms(1)", "c'∈Q.terms(1)",
			"i(1,c)=T.d(0,b)", "i(1,c')=T.d(0,b')"},
		Conclusion: "«source difference»∈coboundaries(Q,1)",
		Abbrev: Abbrev{
			{Name: "source difference", Text: "Q.add(c,Q.neg(c'))"},
			{Name: "lift difference", Text: "T.add(b,T.neg(b'))"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		Q *Expr[chain_complex.ComplexOps[B, D]],
		T *Expr[chain_complex.ComplexOps[B, E]],
		V *Expr[ModuleOps[B, H]],
		i *Arrow2[Nat, D, E],
		p *Arrow[E, H],
		b, bPrime *Expr[E],
		c, cPrime *Expr[D],
		given Fact,
	) {
		hypotheses := arg.Conjuncts(
			given,
			"the source complex",
			"the middle complex",
			"the cochain inclusion",
			"the quotient in degree zero",
			"injectivity in degree one",
			"exactness in degree zero",
			"the first lift",
			"the second lift",
			"the lifts have the same quotient",
			"the first cocycle",
			"the second cocycle",
			"the first lift differential",
			"the second lift differential")
		sourceComplex, middleComplex, cochainInclusion, quotientDegreeZero, injectivityDegreeOne, exactnessDegreeZero, firstLift, secondLift, liftsHaveSame, firstCocycle, secondCocycle, firstLiftDifferential, secondLiftDifferential :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9],
			hypotheses[10],
			hypotheses[11],
			hypotheses[12]
		zero, one := arg.Ctx().Nat(0), arg.Ctx().Nat(1)
		T0 := arg.TermAs[ModuleOps[B, E]]("complex_module(T,0)")
		T1 := arg.TermAs[ModuleOps[B, E]]("complex_module(T,1)")
		Q1 := arg.TermAs[ModuleOps[B, D]]("complex_module(Q,1)")
		vDiff := arg.TermAs[E]("«lift difference»")
		cDiff := arg.TermAs[D]("«source difference»")
		succ := arg.Have(
			"the successor of zero is one",
			"0+1=1",
			ByArith())
		carriers := arg.Have(
			"the module carriers are the relevant complex degree sets",
			"complex_module(T,0).carrier=T.terms(0) ∧ "+
				"complex_module(T,1).carrier=T.terms(1) ∧ "+
				"complex_module(Q,1).carrier=Q.terms(1)",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		ops := arg.Have(
			"the degree modules use the complex operations",
			"complex_module(T,0).add=T.add ∧ "+
				"complex_module(T,0).neg=T.neg ∧ "+
				"complex_module(T,1).add=T.add ∧ "+
				"complex_module(T,1).neg=T.neg ∧ "+
				"complex_module(Q,1).add=Q.add ∧ "+
				"complex_module(Q,1).neg=Q.neg",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModNegDef)),
			Basic())
		quotient := arg.Have(
			"the difference of the two lifts maps to the difference of equal values",
			"«lift difference»∈T.terms(0) ∧ p(«lift difference»)=V.add(p(b),V.neg(p(b')))",
			By(
				quotientDegreeZero,
				firstLift,
				secondLift,
				carriers,
				ops,
				module_homomorphism.HomSub.At(R, T0, V, p, b, bPrime)))
		G := module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(quotientDegreeZero))
		killed := arg.Have(
			"the quotient kills the difference",
			"p(«lift difference»)=V.zero",
			By(
				quotient,
				liftsHaveSame,
				carriers,
				firstLift,
				module_homomorphism.HomIn.Read(quotientDegreeZero).AsFact().At(b),
				group.RightInverseOn.Read(G).AsFact().At(p.Apply(b))))
		a, pre := arg.ObtainAs[D](
			"lift the difference through the degree-zero inclusion",
			"∃a:D. a∈Q.terms(0) ∧ i(0,a)=«lift difference»",
			By(quotient, killed, exactnessDegreeZero.At(vDiff)))
		td := arg.TermAs[Fun[E, E]]("T.d(0)")
		i1 := arg.TermAs[Fun[D, E]]("i(1)")
		dT := arg.Have(
			"the middle differential is linear",
			"module_homomorphism(R,complex_module(T,0),complex_module(T,1),T.d(0))",
			By(succ, cochain_complex.CochainCoboundaryHom.Read(middleComplex).AsFact().At(zero)))
		difference := arg.Have(
			"the middle differential sends the difference to the difference of differentials",
			"T.d(0,«lift difference»)=T.add(T.d(0,b),T.neg(T.d(0,b')))",
			By(
				dT,
				carriers,
				ops,
				firstLift,
				secondLift,
				module_homomorphism.HomSub.At(R, T0, T1, td, b, bPrime)))
		inc := arg.Have(
			"the first inclusion component is linear",
			"module_homomorphism(R,complex_module(Q,1),complex_module(T,1),i(1))",
			By(cochain_complex.CochainMapHom.Read(cochainInclusion).AsFact().At(one)))
		pushed := arg.Have(
			"the first inclusion sends the cocycle difference to the differential of the lift difference",
			"«source difference»∈Q.terms(1) ∧ i(1,«source difference»)=T.d(0,«lift difference»)",
			By(
				firstCocycle,
				secondCocycle,
				firstLiftDifferential,
				secondLiftDifferential,
				inc,
				carriers,
				ops,
				difference,
				module_homomorphism.HomSub.At(R, Q1, T1, i1, c, cPrime)))
		square := arg.Have(
			"the differential of the lifted difference has the same image",
			"i(1,Q.d(0,a))=T.d(0,«lift difference»)",
			By(pre, succ, cochain_complex.CochainMapSquare.Read(cochainInclusion).AsFact().At(zero, a)))
		da := arg.TermAs[D]("Q.d(0,a)")
		main := arg.Have(
			"Q.d(0,a) is in the degree-one term",
			"Q.d(0,a)∈Q.terms(1)",
			By(
				pre,
				succ,
				cochain_complex.CochainCoboundaryHom.Read(sourceComplex).AsFact().At(zero),
				chain_complex.ComplexModuleDef.At(Q, zero),
				chain_complex.ComplexModuleDef.At(Q, one),
				module_homomorphism.HomIn))
		equal := arg.Have(
			"the differential of a equals the original difference",
			"Q.d(0,a)=«source difference»",
			By(
				main,
				pushed,
				square,
				arg.Unfolded(injectivityDegreeOne, functions.InjectiveOnDef).At(da, cDiff)))
		image := arg.Have(
			"the difference is an image of the preceding differential",
			"«source difference»∈image(Q.d(0),Q.terms(0))",
			By(
				pre,
				equal,
				set_basic.InImage.At(arg.TermAs[Fun[D, D]]("Q.d(0)"), arg.TermAs[Set[D]]("Q.terms(0)"), cDiff)))
		arg.Show(
			"the difference is a coboundary",
			By(image, succ, cochain_complex.CoboundariesSucc.Read(sourceComplex).AsFact().At(zero)))
	}),
})}

// cechConnectingCorrectedLift — when the cocycle of a connecting witness is
// a coboundary, the lift b corrects to a 0-cocycle with the same image
// under p.
var cechConnectingCorrectedLift = cechConnectingCorrectedLiftThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingCorrectedLift",
	Key:  "prop_1d5b800e30a2af2f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀Q:complex_ops(B,D). " +
			"∀T:complex_ops(B,E). " +
			"∀V:module_ops(B,H). " +
			"∀i:(num→D→E). " +
			"∀p:(E→H). " +
			"∀b:E. " +
			"∀c:D.",
		Hypotheses: []string{"cochain_complex(R,Q)", "cochain_complex(R,T)", "cochain_map(R,Q,T,i)",
			"module_homomorphism(R,complex_module(T,0),V,p)", "∀w:D. w∈Q.terms(0) ⇒ p(i(0,w))=V.zero",
			"b∈T.terms(0)", "c∈coboundaries(Q,1)", "i(1,c)=T.d(0,b)"},
		Conclusion: "∃v:E. v∈cocycles(T,0) ∧ p(v)=p(b)",
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		Q *Expr[chain_complex.ComplexOps[B, D]],
		T *Expr[chain_complex.ComplexOps[B, E]],
		V *Expr[ModuleOps[B, H]],
		i *Arrow2[Nat, D, E],
		p *Arrow[E, H],
		b *Expr[E],
		c *Expr[D],
		given Fact,
	) {
		hypotheses := a.Conjuncts(
			given,
			"the kernel complex",
			"the middle complex",
			"the cochain inclusion",
			"the linear quotient component",
			"the quotient kills the inclusion",
			"the local lift",
			"the kernel cocycle is a boundary",
			"the inclusion represents the lift differential")
		kernelComplex, middleComplex, cochainInclusion, linearQuotientComponent, quotientKillsInclusion, localLift, kernelCocycleBoundary, inclusionRepresentsLift :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7]
		zero := a.Ctx().Nat(0)
		succ := a.Have(
			"one is the successor of zero",
			"0+1=1",
			ByArith())
		dQ := a.TermAs[Fun[D, D]]("Q.d(0)")
		Q0 := a.TermAs[Set[D]]("Q.terms(0)")
		w, boundary := a.ObtainAs[D](
			"write the boundary as a differential",
			"∃w:D. w∈Q.terms(0) ∧ Q.d(0,w)=c",
			By(
				kernelCocycleBoundary,
				succ,
				cochain_complex.CoboundariesSucc.Read(kernelComplex).AsFact().At(zero),
				set_basic.InImage.At(dQ, Q0, c)))
		carriers := a.Have(
			"the module carriers are the degree sets",
			"complex_module(Q,0).carrier=Q.terms(0) ∧ complex_module(T,0).carrier=T.terms(0)",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		I0 := a.Have(
			"the degree-zero inclusion is linear",
			"module_homomorphism(R,complex_module(Q,0),complex_module(T,0),i(0))",
			By(cochain_complex.CochainMapHom.Read(cochainInclusion).AsFact().At(zero)))
		iw := a.TermAs[E]("i(0,w)")
		take := a.Have(
			"the image of the correcting cochain is in the middle degree",
			"i(0,w)∈T.terms(0)",
			By(boundary, carriers, module_homomorphism.HomIn.Read(I0).AsFact().At(w)))
		dT := a.TermAs[Fun[E, E]]("T.d(0)")
		T0 := a.TermAs[ModuleOps[B, E]]("complex_module(T,0)")
		T1 := a.TermAs[ModuleOps[B, E]]("complex_module(T,1)")
		ops := a.Have(
			"the degree modules inherit the operations of the complex",
			"complex_module(T,0).add=T.add ∧ "+
				"complex_module(T,0).neg=T.neg ∧ "+
				"complex_module(T,1).add=T.add ∧ "+
				"complex_module(T,1).neg=T.neg ∧ "+
				"complex_module(T,1).zero=T.zero",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModNegDef),
				Fwd(module_record.ModZeroDef)),
			Basic())
		hom := a.Have(
			"the middle differential is linear",
			"module_homomorphism(R,complex_module(T,0),complex_module(T,1),T.d(0))",
			By(succ, cochain_complex.CochainCoboundaryHom.Read(middleComplex).AsFact().At(zero)))
		diff := a.Have(
			"the corrected lift has the difference of the two differentials",
			"T.add(b,T.neg(i(0,w)))∈T.terms(0) ∧ "+
				"T.d(0,T.add(b,T.neg(i(0,w))))=T.add(T.d(0,b),T.neg(T.d(0,i(0,w))))",
			By(localLift, take, carriers, ops, hom, module_homomorphism.HomSub.At(R, T0, T1, dT, b, iw)))
		same := a.Have(
			"the correcting and original cochains have equal differential",
			"T.d(0,i(0,w))=T.d(0,b)",
			By(
				inclusionRepresentsLift,
				boundary,
				succ,
				cochain_complex.CochainMapSquare.Read(cochainInclusion).AsFact().At(zero, w)))
		target := module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(hom))
		dIn := a.Have(
			"the original differential belongs to the target module",
			"T.d(0,b)∈complex_module(T,1).carrier",
			By(localLift, carriers, module_homomorphism.HomIn.Read(hom).AsFact().At(b)))
		corrected := a.TermAs[E]("T.add(b,T.neg(i(0,w)))")
		cycle := a.Have(
			"the corrected lift is a zero cocycle",
			"T.add(b,T.neg(i(0,w)))∈cocycles(T,0)",
			BySets(
				diff,
				same,
				dIn,
				ops,
				group.RightInverseOn.Read(target).AsFact().At(a.TermAs[E]("T.d(0,b)")),
				cochain_complex.CocyclesDef.At(T, zero)))
		gV := module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(linearQuotientComponent))
		quotient := a.Have(
			"the corrected lift has the difference of the quotients",
			"p(T.add(b,T.neg(i(0,w))))=V.add(p(b),V.neg(p(i(0,w))))",
			By(
				linearQuotientComponent,
				localLift,
				take,
				carriers,
				ops,
				module_homomorphism.HomSub.At(R, T0, V, p, b, iw)))
		pbIn := a.Have(
			"the original quotient is in its target module",
			"p(b)∈V.carrier",
			By(localLift, carriers, module_homomorphism.HomIn.Read(linearQuotientComponent).AsFact().At(b)))
		a.Take(corrected)
		a.Show(
			"the correction does not change the quotient",
			By(
				cycle,
				boundary,
				quotient,
				pbIn,
				quotientKillsInclusion.At(w),
				group.InvOneOn.Read(gV),
				group.RightIdentityOn.Read(gV).AsFact().At(p.Apply(b))))
	}),
})}

// cechConnectingPullbackWitness — refining a connecting witness of a
// section of F” along a refinement of its family gives a connecting
// witness.
var cechConnectingPullbackWitness = cechConnectingPullbackWitnessThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingPullbackWitness",
	Key:  "prop_78e2366bb1bee099",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀s:H. " +
			"∀S T:set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀c:(prod(num,num→prod(M,M))→D). " +
			"∀b:(prod(num,num→prod(M,M))→E).",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"s∈F''(U).carrier",
			"S∈J(U)",
			"T∈J(U)",
			"S⊆C.morphisms",
			"T⊆C.morphisms",
			"site_refinement(C,S,T,ρ)",
			"c∈cocycles(«kernel cech»(S),1)",
			"«lift»(S,b)",
			"site_cech_map(C,F,S,i,c)=«cech»(S).d(0,b)",
		},
		Conclusion: "«pull k»(c)∈cocycles(«kernel cech»(T),1) ∧ " +
			"«lift»(T,«pull m»(b)) ∧ " +
			"site_cech_map(C,F,T,i,«pull k»(c))=«cech»(T).d(0,«pull m»(b))",
		Abbrev: Abbrev{
			{Name: "lift", Text: "λT:set(M). λb:(prod(num,num→prod(M,M))→E). " +
				"    b∈«cech»(T).terms(0) ∧ site_cech_map(C,F'',T,p,b)=site_cech_augmentation(C,F'',res'',T,s)"},
			{Name: "pull k", Text: "site_cech_refinement(C,F',T,ρ)"},
			{Name: "pull m", Text: "site_cech_refinement(C,F,T,ρ)"},
			{Name: "pull q", Text: "site_cech_refinement(C,F'',T,ρ)"},
			{Name: "augmentation", Text: "site_cech_augmentation(C,F'',res'',S)"},
			{Name: "quotient complex", Text: "site_cech_complex(R,C,F'',res'',S)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		s *Expr[H],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		c *Arrow[overlapTuple, D],
		b *Arrow[overlapTuple, E],
		given Fact,
	) {
		hypotheses := a.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the object",
			"the section",
			"the original cover",
			"the refining cover",
			"original cover arrows",
			"refining cover arrows",
			"the refinement",
			"the original first cocycle",
			"the original lift is a zero cochain",
			"the quotient of the lift",
			"the original differential identity")
		coverage, shortExactSequence, object, section, originalCover, originalCoverArrows, refiningCoverArrows, refinement, originalFirstCocycle, originalLiftZero, quotientLift, originalDifferentialIdentity :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9],
			hypotheses[10],
			hypotheses[11],
			hypotheses[12]
		exact := a.Conjuncts(
			a.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the quotient map",
			"objectwise injectivity and exactness",
			"local surjectivity")
		cat := a.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		presheaf := a.Conjuncts(
			a.Have(
				"the three coefficient sheaves are presheaves",
				"module_site_presheaf(R,C,F',res') ∧ "+
					"module_site_presheaf(R,C,F,res) ∧ "+
					"module_site_presheaf(R,C,F'',res'')",
				By(
					exact[0],
					exact[1],
					exact[2],
					site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
					site.ModuleSiteSheafDef.At(R, C, J, F, res),
					site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime))),
			"the kernel presheaf",
			"the middle presheaf",
			"the quotient presheaf")
		zero := a.Ctx().Nat(0)
		term0 := originalLiftZero
		pulled0 := a.Have(
			"the refined lift is supported in degree zero",
			"«pull m»(b)∈«cech»(T).terms(0)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(
				cat,
				originalCoverArrows,
				refiningCoverArrows,
				refinement,
				term0,
				cech_refinement.CechRefinementTerms.At(C, F, res, S, T, ρ, zero, b)))
		augIso := a.Have(
			"the quotient augmentation identifies sections with zero cocycles",
			"module_isomorphism( "+
				"    R,F''(U),restrict_module(complex_module(«quotient complex»,0),cocycles(«quotient complex»,0)),«augmentation»)",
			By(
				coverage,
				exact[2],
				object,
				originalCover,
				cech_complex.CechZero.At(R, C, J, FDoublePrime, resDoublePrime, U, S)))
		augHom := a.Have(
			"the quotient augmentation is linear into the cocycles",
			"module_homomorphism( "+
				"    R,F''(U),restrict_module(complex_module(«quotient complex»,0),cocycles(«quotient complex»,0)),«augmentation»)",
			By(a.Unfolded(augIso, module_homomorphism.ModuleIsomorphismDef)))
		augCycle := a.Have(
			"the augmented section is a zero cocycle",
			"«augmentation»(s)∈cocycles(«quotient complex»,0)",
			Derive(func(d *Argument) {
				raw := d.Have(
					"the augmented section lies in the restricted module carrier",
					"«augmentation»(s)∈restrict_module(complex_module(«quotient complex»,0),cocycles( "+
						"        «quotient complex»,0)).carrier",
					By(section, module_homomorphism.HomIn.Read(augHom).AsFact().At(s)))
				d.Show(
					"the restricted carrier is the cocycle set",
					By(d.Simplified(raw, Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef))))
			}))
		aug := a.TermAs[Fun[overlapTuple, H]]("«augmentation»(s)")
		augmentation := a.Have(
			"pullback respects the augmented quotient section",
			"«pull q»(«augmentation»(s))=site_cech_augmentation(C,F'',res'',T,s)",
			By(
				cat,
				originalCoverArrows,
				refiningCoverArrows,
				refinement,
				augCycle,
				cech_complex.CechCocycleTerms.At(R, C, FDoublePrime, resDoublePrime, S, zero, aug),
				first_cech.CechRefinementAugmentation.At(C, FDoublePrime, resDoublePrime, S, T, ρ, s)))
		pullP := a.Have(
			"the quotient of the pulled lift is the augmentation on the refining cover",
			"site_cech_map(C,F'',T,p,«pull m»(b))=site_cech_augmentation(C,F'',res'',T,s)",
			By(
				cat,
				originalCoverArrows,
				refinement,
				quotientLift,
				augmentation,
				first_cech.CechMapRefinement.At(C, F, FDoublePrime, S, T, ρ, p, b)))
		pullC := a.Have(
			"the first kernel cocycle pulls back to a first cocycle",
			"«pull k»(c)∈cocycles(«kernel cech»(T),1)",
			By(
				presheaf[0],
				originalCoverArrows,
				refiningCoverArrows,
				refinement,
				originalFirstCocycle,
				first_cech.CechRefinementCoset.At(R, C, FPrime, resPrime, S, T, ρ, c)))
		square := a.Have(
			"refinement commutes with the middle differential",
			"«pull m»(«cech»(S).d(0,b))=«cech»(T).d(0,«pull m»(b))",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
			By(
				presheaf[1],
				originalCoverArrows,
				refiningCoverArrows,
				refinement,
				term0,
				cech_refinement.CechRefinementDifferential.At(R, C, F, res, S, T, ρ, zero, b)))
		pullI := a.Have(
			"the inclusion of the pulled cocycle is the differential of the pulled lift",
			"site_cech_map(C,F,T,i,«pull k»(c))=«cech»(T).d(0,«pull m»(b))",
			By(
				cat,
				originalCoverArrows,
				refinement,
				originalDifferentialIdentity,
				square,
				first_cech.CechMapRefinement.At(C, FPrime, F, S, T, ρ, i, c)))
		a.Show(
			"the pulled cochains still give a connecting witness",
			By(pulled0, pullP, pullC, pullI))
	}),
})}

// cechConnectingValueFromAgreement — the connecting value of a section is
// the class of a witness cocycle when all witness cocycles have one class.
var cechConnectingValueFromAgreement = cechConnectingValueFromAgreementThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingValueFromAgreement",
	Key:  "prop_18db4ddbee1d11c2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀s:H. " +
			"∀S:set(M). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"«witness»(S,c)",
			"∀T:set(M). ∀d:(prod(num,num→prod(M,M))→D). " +
				"    «witness»(T,d) ⇒ «kernel class»(T,d)=«kernel class»(S,c)",
		},
		Conclusion: "«value»=«kernel class»(S,c)",
		Abbrev: Abbrev{
			{Name: "kernel class", Text: "site_cech_class(R,C,J,F',res',U)"},
			{Name: "lift", Text: "λT:set(M). λb:(prod(num,num→prod(M,M))→E). " +
				"    b∈«cech»(T).terms(0) ∧ site_cech_map(C,F'',T,p,b)=site_cech_augmentation(C,F'',res'',T,s)"},
			{Name: "witness", Text: "λT:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    T∈J(U) ∧ " +
				"    c∈cocycles(«kernel cech»(T),1) ∧ " +
				"    (∃b:(prod(num,num→prod(M,M))→E). «lift»(T,b) ∧ site_cech_map(C,F,T,i,c)=«cech»(T).d(0,b))"},
			{Name: "value", Text: "site_connecting_map(R,C,J,F',res',F,res,F'',res'',i,p,U,s)"},
		},
	}, func(
		b *Argument,
		_ *Expr[RingOps[B]],
		_ *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		_ *Arrow[A, ModuleOps[B, E]],
		_ *Arrow2[M, E, E],
		_ *Arrow[A, ModuleOps[B, H]],
		_ *Arrow2[M, H, H],
		_ *Arrow2[A, D, E],
		_ *Arrow2[A, E, H],
		_ *Expr[A],
		_ *Expr[H],
		S *Expr[Set[M]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the chosen cover",
			"the chosen cocycle",
			"the chosen lift exists",
			"all qualifying witnesses give the same class")
		chosenCover, chosenCocycle, chosenLiftExists, allQualifyingWitnesses :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		b.Show(
			"the union of the equal witness classes is the class of the chosen witness",
			Simp(Fwd(SiteConnectingMapDef), Fwd(set_basic.Extension)),
			Derive(func(d *Argument) {
				d.FixAs[Prod[Set[M], Fun[overlapTuple, D]]]("w")
				d.Iff()
				d.Forward(
					"an element of the union comes from a qualifying witness",
					func(e *Argument, in Fact) {
						read := e.Have(
							"a witness class supplies the element",
							"∃T:set(M). ∃d:(prod(num,num→prod(M,M))→D). «witness»(T,d) ∧ w∈«kernel class»(T,d)",
							BySets(in))
						T, v, chosen := e.Unpack2As[Set[M], Fun[overlapTuple, D]](read, "T", "d")
						e.Show(
							"all witness classes agree",
							By(chosen, allQualifyingWitnesses.At(T, v)))
					})
				d.Backward(
					"the chosen witness contributes its whole class",
					func(e *Argument, in Fact) {
						chosen := e.Have(
							"the chosen witnesses give an element of the defining union",
							"∃T:set(M). ∃d:(prod(num,num→prod(M,M))→D). «witness»(T,d) ∧ w∈«kernel class»(T,d)",
							Derive(func(f *Argument) {
								f.Take(S)
								f.Take(c)
								f.Show(
									"use the chosen representative",
									By(chosenCover, chosenCocycle, chosenLiftExists, in))
							}))
						e.Show(
							"include that witness class in the union",
							BySets(chosen))
					})
			}))
	}),
})}

// cechConnectingWitnessAgreement — the cocycles of any two connecting
// witnesses of one section of F” have the same class.
var cechConnectingWitnessAgreement = cechConnectingWitnessAgreementThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingWitnessAgreement",
	Key:  "prop_89ea7e1481573c90",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀s:H. " +
			"∀S T:set(M). " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"s∈F''(U).carrier",
			"«witness»(S,c)",
			"«witness»(T,d)",
		},
		Conclusion: "«kernel class»(S,c)=«kernel class»(T,d)",
		Abbrev: Abbrev{
			{Name: "kernel class", Text: "site_cech_class(R,C,J,F',res',U)"},
			{Name: "lift", Text: "λT:set(M). λb:(prod(num,num→prod(M,M))→E). " +
				"    b∈«cech»(T).terms(0) ∧ site_cech_map(C,F'',T,p,b)=site_cech_augmentation(C,F'',res'',T,s)"},
			{Name: "witness", Text: "λT:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    T∈J(U) ∧ " +
				"    c∈cocycles(«kernel cech»(T),1) ∧ " +
				"    (∃b:(prod(num,num→prod(M,M))→E). «lift»(T,b) ∧ site_cech_map(C,F,T,i,c)=«cech»(T).d(0,b))"},
			{Name: "quotient complex", Text: "site_cech_complex(R,C,F'',res'')"},
			{Name: "i map", Text: "λW:set(M). site_cech_map(C,F,W,i)"},
			{Name: "p map", Text: "λW:set(M). site_cech_map(C,F'',W,p)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		s *Expr[H],
		S, T *Expr[Set[M]],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		type KCo = Fun[overlapTuple, D]
		type MCo = Fun[overlapTuple, E]
		type QCo = Fun[overlapTuple, H]
		type Ref = Fun[M, Prod[M, M]]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the object",
			"the given section",
			"the first cover",
			"the first cocycle",
			"the first lift exists",
			"the second cover",
			"the second cocycle",
			"the second lift exists")
		coverage, shortExactSequence, object, givenSection, firstCover, firstCocycle, firstLiftExists, secondCover, secondCocycle, secondLiftExists :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9]
		laws := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the quotient map",
			"objectwise injectivity and exactness",
			"local surjectivity")
		kernelSheaf, middleSheaf, quotientSheaf, inclusionMap, quotientMap, objectwiseExact :=
			laws[0], laws[1], laws[2], laws[3], laws[4], laws[5]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		beta, first := b.UnpackAs[MCo](firstLiftExists, "b")
		gamma, second := b.UnpackAs[MCo](secondLiftExists, "e")
		W, rho, sigma, common := b.Obtain3As[Set[M], Ref, Ref](
			"choose a common refinement of the two witness covers",
			"∃W:set(M). ∃ρ σ:(M→prod(M,M)). W∈J(U) ∧ site_refinement(C,S,W,ρ) ∧ site_refinement(C,T,W,σ)",
			By(coverage, object, firstCover, secondCover, site.CommonCoverRefinement.At(C, J, U, S, T)))
		commonData := b.Conjuncts(
			common,
			"the common covering",
			"the first refinement",
			"the second refinement")
		arrows := b.Have(
			"each covering family of U consists of morphisms",
			"∀Y:set(M). Y∈J(U) ⇒ Y⊆C.morphisms",
			Derive(func(x *Argument) {
				Y := x.FixAs[Set[M]]("Y")
				in := x.Assume()
				x.Show(
					"use the covering arrow law",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(y *Argument) {
						f := y.FixAs[M]("f")
						y.Show(
							"each member is a morphism",
							By(coverage, in, object, y.Assume(), site.CoverageArrows.At(C, J, U, Y, f)))
					}))
			}))
		left := b.Have(
			"refined to W, the first witness is a witness",
			"site_cech_refinement(C, F', W,ρ,c)∈cocycles(«kernel cech»(W),1) ∧ "+
				"«lift»(W,site_cech_refinement(C, F, W,ρ,b)) ∧ "+
				"«i map»(W,site_cech_refinement(C, F', W,ρ,c))=«cech»(W).d(0,site_cech_refinement(C, F, W,ρ,b))",
			By(
				coverage,
				shortExactSequence,
				object,
				givenSection,
				firstCover,
				firstCocycle,
				commonData[0],
				arrows.At(S),
				arrows.At(W),
				first,
				commonData[1],
				At(
					cechConnectingPullbackWitness,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					s,
					S,
					W,
					rho,
					c,
					beta)))
		right := b.Have(
			"refined to W, the second witness is a witness",
			"site_cech_refinement(C, F', W,σ,d)∈cocycles(«kernel cech»(W),1) ∧ "+
				"«lift»(W,site_cech_refinement(C, F, W,σ,e)) ∧ "+
				"«i map»(W,site_cech_refinement(C, F', W,σ,d))=«cech»(W).d(0,site_cech_refinement(C, F, W,σ,e))",
			By(
				coverage,
				shortExactSequence,
				object,
				givenSection,
				secondCover,
				secondCocycle,
				commonData[0],
				arrows.At(T),
				arrows.At(W),
				second,
				commonData[2],
				At(
					cechConnectingPullbackWitness,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					s,
					T,
					W,
					sigma,
					d,
					gamma)))
		presheaves := b.Conjuncts(
			b.Have(
				"the coefficient sheaves are module presheaves",
				"module_site_presheaf(R,C,F',res') ∧ "+
					"module_site_presheaf(R,C,F,res) ∧ "+
					"module_site_presheaf(R,C,F'',res'')",
				By(
					kernelSheaf,
					middleSheaf,
					quotientSheaf,
					site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
					site.ModuleSiteSheafDef.At(R, C, J, F, res),
					site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime))),
			"the kernel presheaf",
			"the middle presheaf",
			"the quotient presheaf")
		complexes := b.Conjuncts(
			b.Have(
				"the three complexes on the common cover are cochain complexes",
				"cochain_complex(R,«kernel cech»(W)) ∧ "+
					"cochain_complex(R,«cech»(W)) ∧ "+
					"cochain_complex(R,«quotient complex»(W))",
				By(
					presheaves[0],
					presheaves[1],
					presheaves[2],
					commonData[0],
					arrows.At(W),
					cech_complex.SiteCechComplex.At(R, C, FPrime, resPrime, W),
					cech_complex.SiteCechComplex.At(R, C, F, res, W),
					cech_complex.SiteCechComplex.At(R, C, FDoublePrime, resDoublePrime, W))),
			"the kernel complex",
			"the middle complex",
			"the quotient complex")
		inc := b.Have(
			"the inclusion gives a cochain map",
			"cochain_map(R,«kernel cech»(W),«cech»(W),λm:num. «i map»(W))",
			By(
				presheaves[0],
				presheaves[1],
				commonData[0],
				arrows.At(W),
				inclusionMap,
				cech_complex.CechCochainMap.At(R, C, FPrime, resPrime, F, res, W, i)))
		qmap := b.Have(
			"the quotient gives a cochain map",
			"cochain_map(R,«cech»(W),«quotient complex»(W),λm:num. «p map»(W))",
			By(
				presheaves[1],
				presheaves[2],
				commonData[0],
				arrows.At(W),
				quotientMap,
				cech_complex.CechCochainMap.At(R, C, F, res, FDoublePrime, resDoublePrime, W, p)))
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		q0 := b.Have(
			"the quotient map is linear in degree zero",
			"module_homomorphism( "+
				"    R,complex_module(«cech»(W),0),complex_module(«quotient complex»(W),0),«p map»(W))",
			By(cochain_complex.CochainMapHom.Read(qmap).AsFact().At(zero)))
		injective := b.Have(
			"the section inclusion is objectwise injective",
			"∀V:A. V∈C.objects ⇒ injective_on(F'(V).carrier,i(V))",
			Derive(func(e *Argument) {
				V := e.FixAs[A]("V")
				e.Show(
					"use the objectwise part of short exactness",
					By(e.Assume(), objectwiseExact.At(V)))
			}))
		tuplewise := b.Have(
			"over the source of a tuple of degree one the inclusion is injective",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, W, 1)",
				},
				Conclusion: "injective_on(F'(overlap_source(C, t)).carrier, i(overlap_source(C, t)))",
			},
			Derive(func(e *Argument) {
				t := e.FixAs[overlapTuple]("t")
				in := e.Assume()
				e.Show(
					"the source of the tuple is an object",
					By(
						siteCategory,
						in,
						cech_complex.OverlapSourceObject.At(C, W, one, t),
						injective.At(e.TermAs[A]("overlap_source(C,t)"))))
			}))
		injectiveTerm := b.Have(
			"the inclusion of degree-one cochains is injective",
			"injective_on(«kernel cech»(W).terms(1),«i map»(W))",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(tuplewise, cech_complex.CechDegreeMapInjective.At(C, FPrime, resPrime, F, W, i, one)))
		exactZero := b.Have(
			"the quotient kernel in degree zero is in the image of the inclusion",
			Statement{
				Binders: "∀x:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"x ∈ «cech»(W).terms(0)",
					"«p map»(W, x) = complex_module(«quotient complex»(W), 0).zero",
				},
				Conclusion: "∃a:(prod(num, num → prod(M, M)) → D). " +
					"    a ∈ «kernel cech»(W).terms(0) ∧ «i map»(W, a) = x",
			},
			Derive(func(e *Argument) {
				x := e.FixAs[MCo]("x")
				raw := e.Assume()
				guard := e.Have(
					"the cochain is supported and killed by the quotient",
					"x∈site_cech_terms(C,F,res,W,0) ∧ «p map»(W,x)=«quotient complex»(W).zero",
					By(e.Simplified(
						raw,
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(module_record.ModZeroDef),
						Fwd(cech_complex.SiteCechComplexDef),
						Fwd(chain_complex.ComplexTermsDef))))
				e.Show(
					"lift the kernel cochain through the inclusion",
					Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
					By(
						shortExactSequence,
						commonData[0],
						arrows.At(W),
						guard,
						At(
							CechTermKernelPreimage,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							W,
							zero,
							x)))
			}))
		kW := b.TermAs[chain_complex.ComplexOps[B, KCo]]("«kernel cech»(W)")
		mW := b.TermAs[chain_complex.ComplexOps[B, MCo]]("«cech»(W)")
		qW := b.TermAs[ModuleOps[B, QCo]]("complex_module(«quotient complex»(W),0)")
		iW := b.TermAs[Fun2[Nat, KCo, MCo]]("λm:num. «i map»(W)")
		pW := b.TermAs[Fun[MCo, QCo]]("«p map»(W)")
		betaW, gammaW :=
			b.TermAs[MCo]("site_cech_refinement(C, F, W,ρ,b)"),
			b.TermAs[MCo]("site_cech_refinement(C, F, W,σ,e)")
		cW, dW :=
			b.TermAs[KCo]("site_cech_refinement(C, F', W,ρ,c)"),
			b.TermAs[KCo]("site_cech_refinement(C, F', W,σ,d)")
		cycles := b.Have(
			"both refined cocycles belong to the first kernel term",
			"site_cech_refinement(C, F', W,ρ,c)∈«kernel cech»(W).terms(1) ∧ "+
				"site_cech_refinement(C, F', W,σ,d)∈«kernel cech»(W).terms(1)",
			BySets(left, right, cochain_complex.CocyclesDef.At(kW, one)))
		diff := b.Have(
			"the cocycle difference on the common cover is a coboundary",
			"«kernel cech»(W).add(site_cech_refinement(C, F', W,ρ,c),«kernel cech»(W).neg(site_cech_refinement(C, F', W,σ,d)))∈coboundaries( "+
				"    «kernel cech»(W),1)",
			By(
				left,
				right,
				cycles,
				inc,
				q0,
				injectiveTerm,
				exactZero,
				complexes[0],
				complexes[1],
				cechConnectingDifference.At(R, kW, mW, qW, iW, pW, betaW, gammaW, cW, dW)))
		relation := b.Have(
			"the common refinement witnesses equivalence of the two cocycles",
			"∃W:set(M). ∃ρ σ:(M→prod(M,M)). "+
				"    W∈J(U) ∧ "+
				"    site_refinement(C,S,W,ρ) ∧ "+
				"    site_refinement(C,T,W,σ) ∧ "+
				"    «kernel cech»(W).add(site_cech_refinement(C, F', W,ρ,c),«kernel cech»(W).neg(site_cech_refinement(C, F', W,σ,d)))∈coboundaries( "+
				"        «kernel cech»(W),1)",
			Derive(func(e *Argument) {
				e.Take(W)
				e.Take(rho)
				e.Take(sigma)
				e.Show(
					"use the computed coboundary",
					By(common, diff))
			}))
		b.Show(
			"equivalent cocycles have the same class",
			By(
				coverage,
				object,
				firstCover,
				firstCocycle,
				secondCover,
				secondCocycle,
				presheaves[0],
				relation,
				first_cech.FirstCechClassEquality.At(R, C, J, FPrime, resPrime, U, S, T, c, d)))
	}),
})}

// CechConnectingWitnessValue — the connecting map sends a section of F” to
// the class of the cocycle of any of its connecting witnesses.
var CechConnectingWitnessValue = cechConnectingWitnessValueThm{family.Add(registry.ProofEntry{
	Name: "CechConnectingWitnessValue",
	Key:  "prop_1d2343d86bd712c3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀s:H. " +
			"∀S:set(M). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"s∈F''(U).carrier",
			"«witness»(S,c)",
		},
		Conclusion: "«value»=«kernel class»(S,c)",
		Abbrev: Abbrev{
			{Name: "kernel class", Text: "site_cech_class(R,C,J,F',res',U)"},
			{Name: "lift", Text: "λT:set(M). λb:(prod(num,num→prod(M,M))→E). " +
				"    b∈«cech»(T).terms(0) ∧ site_cech_map(C,F'',T,p,b)=site_cech_augmentation(C,F'',res'',T,s)"},
			{Name: "witness", Text: "λT:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    T∈J(U) ∧ " +
				"    c∈cocycles(«kernel cech»(T),1) ∧ " +
				"    (∃b:(prod(num,num→prod(M,M))→E). «lift»(T,b) ∧ site_cech_map(C,F,T,i,c)=«cech»(T).d(0,b))"},
			{Name: "value", Text: "site_connecting_map(R,C,J,F',res',F,res,F'',res'',i,p,U,s)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		s *Expr[H],
		S *Expr[Set[M]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		agrees := b.Have(
			"each qualifying witness gives the class of the chosen witness",
			Statement{
				Binders:    "∀T:set(M). ∀d:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{"«witness»(T, d)"},
				Conclusion: "«kernel class»(T, d) = «kernel class»(S, c)",
			},
			Derive(func(e *Argument) {
				T, d := e.FixAs[Set[M]]("T"), e.FixAs[Fun[overlapTuple, D]]("d")
				e.Show(
					"the two witnesses agree on a common refinement",
					By(
						given,
						e.Assume(),
						At(
							cechConnectingWitnessAgreement,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							U,
							s,
							T,
							S,
							d,
							c)))
			}))
		b.Show(
			"evaluate the connecting map using the chosen witness",
			By(
				given,
				agrees,
				At(
					cechConnectingValueFromAgreement,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					s,
					S,
					c)))
	}),
})}

// CechConnectingWitnessExists — every section of F” has a connecting
// witness: a covering family, a lift b to F of its augmentation, and a
// 1-cocycle of F' mapping to d(b).
var CechConnectingWitnessExists = cechConnectingWitnessExistsThm{family.Add(registry.ProofEntry{
	Name: "CechConnectingWitnessExists",
	Key:  "prop_9752b523ebb5e613",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀s:H.",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"s∈F''(U).carrier",
		},
		Conclusion: "∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). «witness»(S,c)",
		Abbrev: Abbrev{
			{Name: "lift", Text: "λT:set(M). λb:(prod(num,num→prod(M,M))→E). " +
				"    b∈«cech»(T).terms(0) ∧ site_cech_map(C,F'',T,p,b)=site_cech_augmentation(C,F'',res'',T,s)"},
			{Name: "witness", Text: "λT:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    T∈J(U) ∧ " +
				"    c∈cocycles(«kernel cech»(T),1) ∧ " +
				"    (∃b:(prod(num,num→prod(M,M))→E). «lift»(T,b) ∧ site_cech_map(C,F,T,i,c)=«cech»(T).d(0,b))"},
			{Name: "quotient complex", Text: "site_cech_complex(R,C,F'',res'')"},
			{Name: "i map", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "p map", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		s *Expr[H],
		given Fact,
	) {
		type KCo = Fun[overlapTuple, D]
		type MCo = Fun[overlapTuple, E]
		type QCo = Fun[overlapTuple, H]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the base object",
			"the quotient section")
		coverage, shortExactSequence, baseObject, quotientSection :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		laws := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion map",
			"the quotient map",
			"objectwise injectivity and exactness",
			"local surjectivity")
		kernelSheaf, middleSheaf, quotientSheaf, inclusionMap, quotientMap, objectwiseExact :=
			laws[0], laws[1], laws[2], laws[3], laws[4], laws[5]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		S, v, local := b.Obtain2As[Set[M], MCo](
			"choose a covering family and a local lift of the section",
			"∃S:set(M). ∃b:(prod(num,num→prod(M,M))→E). "+
				"    S∈J(U) ∧ "+
				"    b∈site_cech_terms(C,F,res,S,0) ∧ "+
				"    «p map»(S,b)=site_cech_augmentation(C,F'',res'',S,s)",
			By(
				given,
				At(
					cechConnectingLocalLift,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					s)))
		lift := b.Conjuncts(
			local,
			"the lift cover",
			"the lift is a degree-zero natural cochain",
			"the lift maps to the quotient section")
		arrows := b.Have(
			"the cover is a family of morphisms",
			"S⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"apply the covering arrow law",
					By(coverage, baseObject, lift[0], e.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
			}))
		pre := b.Conjuncts(
			b.Have(
				"the sequence terms are presheaves of modules",
				"module_site_presheaf(R,C,F',res') ∧ "+
					"module_site_presheaf(R,C,F,res) ∧ "+
					"module_site_presheaf(R,C,F'',res'')",
				By(
					kernelSheaf,
					middleSheaf,
					quotientSheaf,
					site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
					site.ModuleSiteSheafDef.At(R, C, J, F, res),
					site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime))),
			"the kernel presheaf",
			"the middle presheaf",
			"the quotient presheaf")
		complexes := b.Have(
			"the kernel and middle complexes are cochain complexes",
			"cochain_complex(R,«kernel cech»(S)) ∧ cochain_complex(R,«cech»(S))",
			By(
				arrows,
				pre[0],
				pre[1],
				cech_complex.SiteCechComplex.At(R, C, FPrime, resPrime, S),
				cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		qmap := b.Have(
			"the quotient is a cochain map",
			"cochain_map(R,«cech»(S),«quotient complex»(S),λm:num. «p map»(S))",
			By(
				arrows,
				quotientMap,
				pre[1],
				pre[2],
				cech_complex.CechCochainMap.At(R, C, F, res, FDoublePrime, resDoublePrime, S, p)))
		inc := b.Have(
			"the inclusion is a cochain map",
			"cochain_map(R,«kernel cech»(S),«cech»(S),λm:num. «i map»(S))",
			By(
				arrows,
				inclusionMap,
				pre[0],
				pre[1],
				cech_complex.CechCochainMap.At(R, C, FPrime, resPrime, F, res, S, i)))
		zero, one, two := b.Ctx().Nat(0), b.Ctx().Nat(1), b.Ctx().Nat(2)
		qs := b.TermAs[chain_complex.ComplexOps[B, QCo]]("«quotient complex»(S)")
		db := b.TermAs[MCo]("«cech»(S).d(0,b)")
		augCycle := b.Have(
			"the augmented section is a zero cocycle",
			"site_cech_augmentation(C,F'',res'',S,s)∈cocycles(«quotient complex»(S),0)",
			By(
				coverage,
				baseObject,
				quotientSection,
				pre[2],
				lift[0],
				site.CoveringFamilyArrows.At(C, J, U, S),
				cech_complex.CechAugmentationCocycle.At(R, C, FDoublePrime, resDoublePrime, U, S, s)))
		support := b.Have(
			"the lift is supported in degree zero",
			"b∈«cech»(S).terms(0)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(lift[1]))
		augKills := b.Have(
			"the quotient differential kills the augmented section",
			"«quotient complex»(S).d(0,site_cech_augmentation(C,F'',res'',S,s))=«quotient complex»(S).zero",
			BySets(augCycle, cochain_complex.CocyclesDef.At(qs, zero)))
		succ := b.Have(
			"one is the successor of zero",
			"0+1=1",
			ByArith())
		pKills := b.Have(
			"the quotient map kills the lift differential",
			"«p map»(S,«cech»(S).d(0,b))=«quotient complex»(S).zero",
			By(
				support,
				lift[2],
				augKills,
				succ,
				cochain_complex.CochainMapSquare.Read(qmap).AsFact().At(zero, v)))
		dbIn := b.Have(
			"the differential is a degree-one natural cochain",
			"«cech»(S).d(0,b)∈site_cech_terms(C,F,res,S,1)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
			By(
				arrows,
				pre[1],
				lift[1],
				succ,
				cech_complex.CechDifferentialCochain.At(R, C, F, res, S, zero, v)))
		c, from := b.ObtainAs[KCo](
			"lift the degree-one differential through the inclusion",
			"∃c:(prod(num,num→prod(M,M))→D). c∈site_cech_terms(C,F',res',S,1) ∧ «i map»(S,c)=«cech»(S).d(0,b)",
			By(
				shortExactSequence,
				arrows,
				pKills,
				dbIn,
				At(
					CechTermKernelPreimage,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					S,
					one,
					db)))
		term1 := b.Have(
			"the kernel preimage is supported in degree one",
			"c∈«kernel cech»(S).terms(1)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(from))
		tuplewise := b.Have(
			"over the source of a tuple of degree two the inclusion is injective",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, 2)",
				},
				Conclusion: "injective_on(F'(overlap_source(C, t)).carrier, i(overlap_source(C, t)))",
			},
			Derive(func(e *Argument) {
				t := e.FixAs[overlapTuple]("t")
				in := e.Assume()
				e.Show(
					"the source of the tuple is an object",
					By(
						siteCategory,
						in,
						cech_complex.OverlapSourceObject.At(C, S, two, t),
						objectwiseExact.At(e.TermAs[A]("overlap_source(C,t)"))))
			}))
		injective := b.Have(
			"the inclusion in degree two is injective",
			"injective_on(«kernel cech»(S).terms(2),«i map»(S))",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(tuplewise, cech_complex.CechDegreeMapInjective.At(C, FPrime, resPrime, F, S, i, two)))
		kernel := b.Have(
			"the inclusion has no kernel in degree two",
			Statement{
				Binders: "∀x:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"x ∈ «kernel cech»(S).terms(2)",
					"«i map»(S, x) = «cech»(S).zero",
				},
				Conclusion: "x = «kernel cech»(S).zero",
			},
			Derive(func(e *Argument) {
				x := e.FixAs[KCo]("x")
				given := e.Assume()
				i2 := e.Have(
					"the inclusion is linear in degree two",
					"module_homomorphism(R,complex_module(«kernel cech»(S),2),complex_module(«cech»(S),2),«i map»(S))",
					By(cochain_complex.CochainMapHom.Read(inc).AsFact().At(two)))
				origin := e.Have(
					"the zero cochain lies in degree two and maps to zero",
					"«kernel cech»(S).zero∈«kernel cech»(S).terms(2) ∧ «i map»(S,«kernel cech»(S).zero)=«cech»(S).zero",
					By(
						chain_complex.ComplexModuleDef,
						module_record.ModCarrierDef,
						module_record.ModZeroDef,
						group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(i2))),
						module_homomorphism.HomZero.Read(i2)))
				e.Show(
					"injectivity in degree two identifies x with zero",
					By(
						given,
						origin,
						e.Unfolded(injective, functions.InjectiveOnDef).At(x, e.TermAs[KCo]("«kernel cech»(S).zero"))))
			}))
		middle := b.Have(
			"the middle complex is a cochain complex",
			"cochain_complex(R,«cech»(S))",
			By(complexes))
		kernelComplex := b.Have(
			"the kernel complex is a cochain complex",
			"cochain_complex(R,«kernel cech»(S))",
			By(complexes))
		boundary := b.Have(
			"the coboundary of b is a coboundary of degree one",
			"«cech»(S).d(0,b)∈coboundaries(«cech»(S),1)",
			By(
				support,
				succ,
				cochain_complex.CoboundariesSucc.Read(middle).AsFact().At(zero),
				set_image.FunInImage.At(
					b.TermAs[Fun[MCo, MCo]]("«cech»(S).d(0)"),
					b.TermAs[Set[MCo]]("«cech»(S).terms(0)"),
					v)))
		image := b.Have(
			"the image of c is a coboundary, hence a cocycle",
			"«i map»(S,c)∈cocycles(«cech»(S),1)",
			BySets(from, boundary, cochain_complex.CoboundariesSubsetCocycles.Read(middle).AsFact().At(one)))
		cycle := b.Have(
			"the preimage is a cocycle since its image is a coboundary",
			"c∈cocycles(«kernel cech»(S),1)",
			By(inc, kernel, term1, image, cochain_complex.TrivialKernelReflectsCocycle.Read(kernelComplex)))
		witness := b.Have(
			"the cover and the chosen lift give the connecting witness",
			"∃w:(prod(num,num→prod(M,M))→E). «lift»(S,w) ∧ «i map»(S,c)=«cech»(S).d(0,w)",
			Derive(func(e *Argument) {
				e.Take(v)
				e.Show(
					"use the two lift equations",
					By(local, support, from))
			}))
		b.Take(S)
		b.Take(c)
		b.Show(
			"the section has the constructed witness",
			By(lift[0], cycle, witness))
	}),
})}

// cechConnectingSameCover — two sections of F” have connecting witnesses
// on one covering family.
var cechConnectingSameCover = cechConnectingSameCoverThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingSameCover",
	Key:  "prop_ce0edfff661f828a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀s t:H.",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"s∈F''(U).carrier",
			"t∈F''(U).carrier",
		},
		Conclusion: "∃W:set(M). ∃c d:(prod(num,num→prod(M,M))→D). ∃v w:(prod(num,num→prod(M,M))→E). " +
			"    W∈J(U) ∧ «lift witness»(W,s,c,v) ∧ «lift witness»(W,t,d,w)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
			{Name: "augQ", Text: "λS:set(M). site_cech_augmentation(C,F'',res'',S)"},
			{Name: "lift witness", Text: "λS:set(M). " +
				"λs:H. " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λv:(prod(num,num→prod(M,M))→E). " +
				"    c∈cocycles(«kernel cech»(S),1) ∧ " +
				"    v∈«cech»(S).terms(0) ∧ " +
				"    «P»(S,v)=«augQ»(S,s) ∧ " +
				"    «I»(S,c)=«cech»(S).d(0,v)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		s, t *Expr[H],
		given Fact,
	) {
		type KC = Fun[overlapTuple, D]
		type MC = Fun[overlapTuple, E]
		type Ref = Fun[M, Prod[M, M]]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the base object",
			"the first quotient section",
			"the second quotient section")
		coverage, baseObject := hypotheses[0], hypotheses[2]
		S, c, v, left := b.Obtain3As[Set[M], KC, MC](
			"choose a connecting witness for s",
			"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). ∃v:(prod(num,num→prod(M,M))→E). "+
				"    S∈J(U) ∧ «lift witness»(S,s,c,v)",
			By(
				given,
				At(
					CechConnectingWitnessExists,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					s)))
		T, d, w, right := b.Obtain3As[Set[M], KC, MC](
			"choose a connecting witness for t",
			"∃T:set(M). ∃d:(prod(num,num→prod(M,M))→D). ∃w:(prod(num,num→prod(M,M))→E). "+
				"    T∈J(U) ∧ «lift witness»(T,t,d,w)",
			By(
				given,
				At(
					CechConnectingWitnessExists,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					t)))
		W, rho, sigma, common := b.Obtain3As[Set[M], Ref, Ref](
			"choose a cover refining both witness covers",
			"∃W:set(M). ∃ρ σ:(M→prod(M,M)). W∈J(U) ∧ site_refinement(C,S,W,ρ) ∧ site_refinement(C,T,W,σ)",
			By(given, left, right, site.CommonCoverRefinement.At(C, J, U, S, T)))
		arrows := b.Have(
			"each cover consists of morphisms",
			"∀Y:set(M). Y∈J(U) ⇒ Y⊆C.morphisms",
			Derive(func(e *Argument) {
				Y := e.FixAs[Set[M]]("Y")
				e.Show(
					"use the covering arrow law",
					By(coverage, baseObject, e.Assume(), site.CoveringFamilyArrows.At(C, J, U, Y)))
			}))
		leftPulled := b.Have(
			"the first witness restricts to the common cover",
			"«lift witness»(W,s,site_cech_refinement(C, F', W,ρ,c),site_cech_refinement(C, F, W,ρ,v))",
			By(
				given,
				left,
				common,
				arrows.At(S),
				arrows.At(W),
				At(
					cechConnectingPullbackWitness,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					s,
					S,
					W,
					rho,
					c,
					v)))
		rightPulled := b.Have(
			"the second witness restricts to the common cover",
			"«lift witness»(W,t,site_cech_refinement(C, F', W,σ,d),site_cech_refinement(C, F, W,σ,w))",
			By(
				given,
				right,
				common,
				arrows.At(T),
				arrows.At(W),
				At(
					cechConnectingPullbackWitness,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					t,
					T,
					W,
					sigma,
					d,
					w)))
		b.Take(W)
		b.Take(b.TermAs[KC]("site_cech_refinement(C, F', W,ρ,c)"))
		b.Take(b.TermAs[KC]("site_cech_refinement(C, F', W,σ,d)"))
		b.Take(b.TermAs[MC]("site_cech_refinement(C, F, W,ρ,v)"))
		b.Take(b.TermAs[MC]("site_cech_refinement(C, F, W,σ,w)"))
		b.Show(
			"the pullbacks witness the connections on the common cover",
			By(common, leftPulled, rightPulled))
	}),
})}

// cechConnectingOperations — the sums and scalar multiples of connecting
// witnesses on one covering family are connecting witnesses of the sums and
// scalar multiples of the sections.
var cechConnectingOperations = cechConnectingOperationsThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingOperations",
	Key:  "prop_6423ac703afe73eb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀a:B. " +
			"∀s t:H. " +
			"∀c d:(prod(num,num→prod(M,M))→D). " +
			"∀v w:(prod(num,num→prod(M,M))→E).",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
			"S∈J(U)",
			"a∈R.carrier",
			"s∈F''(U).carrier",
			"t∈F''(U).carrier",
			"«lift witness»(S,s,c,v)",
			"«lift witness»(S,t,d,w)",
		},
		Conclusion: "F''(U).add(s,t)∈F''(U).carrier ∧ " +
			"F''(U).smul(a,s)∈F''(U).carrier ∧ " +
			"«lift witness»(S,F''(U).add(s,t),«kernel cech»(S).add(c,d),«cech»(S).add(v,w)) ∧ " +
			"«lift witness»(S,F''(U).smul(a,s),«kernel cech»(S).smul(a,c),«cech»(S).smul(a,v))",
		Abbrev: Abbrev{
			{Name: "I", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
			{Name: "augQ", Text: "λS:set(M). site_cech_augmentation(C,F'',res'',S)"},
			{Name: "lift witness", Text: "λS:set(M). " +
				"λs:H. " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λv:(prod(num,num→prod(M,M))→E). " +
				"    c∈cocycles(«kernel cech»(S),1) ∧ " +
				"    v∈«cech»(S).terms(0) ∧ " +
				"    «P»(S,v)=«augQ»(S,s) ∧ " +
				"    «I»(S,c)=«cech»(S).d(0,v)"},
			{Name: "aug target", Text: "restrict_module(complex_module(«quotient cech»(S),0),cocycles( " +
				"        «quotient cech»(S),0))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		S *Expr[Set[M]],
		a *Expr[B],
		s, t *Expr[H],
		c, d *Arrow[overlapTuple, D],
		v, w *Arrow[overlapTuple, E],
		given Fact,
	) {
		type KC = Fun[overlapTuple, D]
		type MC = Fun[overlapTuple, E]
		type QC = Fun[overlapTuple, H]
		// Keep the two groups of witness data as resident facts for the linearity applications.
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the base object",
			"the cover",
			"the scalar",
			"the first quotient section",
			"the second quotient section",
			"the first kernel cocycle",
			"the first middle primitive",
			"the first quotient lift equation",
			"the first differential equation",
			"the second kernel cocycle",
			"the second middle primitive",
			"the second quotient lift equation",
			"the second differential equation")
		coverage, shortExactSequence, baseObject, cover, scalar, firstQuotientSection, secondQuotientSection, firstKernelCocycle, firstMiddlePrimitive, firstQuotientLift, firstDifferentialEquation, secondKernelCocycle, secondMiddlePrimitive, secondQuotientLift, secondDifferentialEquation :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9],
			hypotheses[10],
			hypotheses[11],
			hypotheses[12],
			hypotheses[13],
			hypotheses[14]
		row := b.Conjuncts(
			GroupPremises(
				coverage,
				shortExactSequence,
				baseObject,
				cover,
				At(
					cechFirstSequenceCochains,
					R,
					C,
					J,
					FPrime,
					resPrime,
					F,
					res,
					FDoublePrime,
					resDoublePrime,
					i,
					p,
					U,
					S)),
			"the cover arrows",
			"the kernel complex",
			"the middle complex",
			"the quotient complex",
			"the cochain inclusion",
			"the cochain quotient",
			"injectivity in every degree",
			"the inclusion maps to zero",
			"the preimage rule")
		seq := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion",
			"the quotient",
			"section exactness",
			"local surjectivity")
		zero, one := b.Ctx().Nat(0), b.Ctx().Nat(1)
		succ := b.Have(
			"one is the successor of zero",
			"0+1=1",
			ByArith())
		aug := b.Have(
			"the augmentation is linear on quotient sections",
			"module_homomorphism(R,F''(U),«aug target»,«augQ»(S))",
			By(
				coverage,
				baseObject,
				cover,
				seq[2],
				cech_complex.CechZero.At(R, C, J, FDoublePrime, resDoublePrime, U, S),
				module_homomorphism.ModuleIsomorphismDef))
		p0 := b.Have(
			"the quotient is linear in degree zero",
			"module_homomorphism(R,complex_module(«cech»(S),0),complex_module(«quotient cech»(S),0),«P»(S))",
			By(cochain_complex.CochainMapHom.Read(row[5]).AsFact().At(zero)))
		i1 := b.Have(
			"the inclusion is linear in degree one",
			"module_homomorphism(R,complex_module(«kernel cech»(S),1),complex_module(«cech»(S),1),«I»(S))",
			By(cochain_complex.CochainMapHom.Read(row[4]).AsFact().At(one)))
		d0 := b.Have(
			"the differential is linear from degree zero to degree one",
			"module_homomorphism(R,complex_module(«cech»(S),0),complex_module(«cech»(S),1),«cech»(S).d(0))",
			By(succ, cochain_complex.CochainCoboundaryHom.Read(row[2]).AsFact().At(zero)))
		ks := b.TermAs[chain_complex.ComplexOps[B, KC]]("«kernel cech»(S)")
		carriers := b.Have(
			"the middle and kernel inputs belong to the required term modules",
			"v∈complex_module(«cech»(S),0).carrier ∧ "+
				"w∈complex_module(«cech»(S),0).carrier ∧ "+
				"c∈complex_module(«kernel cech»(S),1).carrier ∧ "+
				"d∈complex_module(«kernel cech»(S),1).carrier",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			BySets(
				firstKernelCocycle,
				firstMiddlePrimitive,
				secondKernelCocycle,
				secondMiddlePrimitive,
				cochain_complex.CocyclesDef.At(ks, one)))
		augOps := b.Have(
			"the augmentation target uses the quotient cochain operations",
			"«aug target».add=«quotient cech»(S).add ∧ «aug target».smul=«quotient cech»(S).smul",
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModSmulDef)),
			Basic())
		linAug := b.Have(
			"augmentation commutes with the section sum and scaling",
			"F''(U).add(s,t)∈F''(U).carrier ∧ "+
				"F''(U).smul(a,s)∈F''(U).carrier ∧ "+
				"«augQ»(S,F''(U).add(s,t))=«quotient cech»(S).add(«augQ»(S,s),«augQ»(S,t)) ∧ "+
				"«augQ»(S,F''(U).smul(a,s))=«quotient cech»(S).smul(a,«augQ»(S,s))",
			By(
				scalar,
				firstQuotientSection,
				secondQuotientSection,
				aug,
				augOps,
				module_homomorphism.HomAdd.Read(aug).AsFact().At(s, t),
				module_homomorphism.HomSmul.Read(aug).AsFact().At(a, s),
				group.MulIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(aug))).AsFact().At(s, t),
				module.SmulIn.Read(module_homomorphism.HomSource.Read(aug)).AsFact().At(a, s)))
		linP := b.Have(
			"the sum and scaling of the middle primitives lift the operated sections",
			"«cech»(S).add(v,w)∈«cech»(S).terms(0) ∧ "+
				"«cech»(S).smul(a,v)∈«cech»(S).terms(0) ∧ "+
				"«P»(S,«cech»(S).add(v,w))=«augQ»(S,F''(U).add(s,t)) ∧ "+
				"«P»(S,«cech»(S).smul(a,v))=«augQ»(S,F''(U).smul(a,s))",
			By(
				scalar,
				firstQuotientLift,
				secondQuotientLift,
				carriers,
				p0,
				linAug,
				chain_complex.ComplexModuleDef,
				module_homomorphism.HomAdd.Read(p0).AsFact().At(v, w),
				module_homomorphism.HomSmul.Read(p0).AsFact().At(a, v),
				group.MulIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(p0))).AsFact().At(v, w),
				module.SmulIn.Read(module_homomorphism.HomSource.Read(p0)).AsFact().At(a, v)))
		linD := b.Have(
			"the differential on the middle primitives preserves these operations",
			"«cech»(S).d(0,«cech»(S).add(v,w))=«cech»(S).add(«cech»(S).d(0,v),«cech»(S).d(0,w)) ∧ "+
				"«cech»(S).d(0,«cech»(S).smul(a,v))=«cech»(S).smul(a,«cech»(S).d(0,v))",
			By(
				scalar,
				carriers,
				d0,
				chain_complex.ComplexModuleDef,
				module_homomorphism.HomAdd.Read(d0).AsFact().At(v, w),
				module_homomorphism.HomSmul.Read(d0).AsFact().At(a, v)))
		linI := b.Have(
			"the operated kernel cocycles map to the required differentials",
			"«I»(S,«kernel cech»(S).add(c,d))=«cech»(S).d(0,«cech»(S).add(v,w)) ∧ "+
				"«I»(S,«kernel cech»(S).smul(a,c))=«cech»(S).d(0,«cech»(S).smul(a,v))",
			By(
				scalar,
				firstDifferentialEquation,
				secondDifferentialEquation,
				carriers,
				i1,
				linD,
				chain_complex.ComplexModuleDef,
				module_homomorphism.HomAdd.Read(i1).AsFact().At(c, d),
				module_homomorphism.HomSmul.Read(i1).AsFact().At(a, c)))
		b.Show(
			"the sums and scalar multiples give connecting witnesses",
			By(
				linAug,
				linP,
				linI,
				scalar,
				firstKernelCocycle,
				secondKernelCocycle,
				row[1],
				cochain_complex.CocycleOperations.At(R, ks, b.Ctx().Nat(1), a, c, d)))
	}),
})}

// cechConnectingLinear — the connecting map of a short exact sequence of
// sheaves of modules is linear: witnesses of two sections over one covering
// family add to a witness of the sum, and a witness scales.
var cechConnectingLinear = cechConnectingLinearThm{family.Add(registry.ProofEntry{
	Name: "cechConnectingLinear",
	Key:  "prop_c446f9190e2032b7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F':(A→module_ops(B,D)). " +
			"∀res':(M→D→D). " +
			"∀F:(A→module_ops(B,E)). " +
			"∀res:(M→E→E). " +
			"∀F'':(A→module_ops(B,H)). " +
			"∀res'':(M→H→H). " +
			"∀i:(A→D→E). " +
			"∀p:(A→E→H). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"site_short_exact(R,C,J,F',res',F,res,F'',res'',i,p)",
			"U∈C.objects",
		},
		Conclusion: "module_homomorphism(R,F''(U),«firstKernel»,«connecting»)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λS:set(M). site_cech_map(C,F,S,i)"},
			{Name: "P", Text: "λS:set(M). site_cech_map(C,F'',S,p)"},
			{Name: "augQ", Text: "λS:set(M). site_cech_augmentation(C,F'',res'',S)"},
			{Name: "classK", Text: "site_cech_class(R,C,J,F',res',U)"},
			{Name: "firstKernel", Text: "site_first_cohomology(R,C,J,F',res',U)"},
			{Name: "connecting", Text: "site_connecting_map(R,C,J,F',res',F,res,F'',res'',i,p,U)"},
			{Name: "lift witness", Text: "λS:set(M). " +
				"λs:H. " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λv:(prod(num,num→prod(M,M))→E). " +
				"    c∈cocycles(«kernel cech»(S),1) ∧ " +
				"    v∈«cech»(S).terms(0) ∧ " +
				"    «P»(S,v)=«augQ»(S,s) ∧ " +
				"    «I»(S,c)=«cech»(S).d(0,v)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		FPrime *Arrow[A, ModuleOps[B, D]],
		resPrime *Arrow2[M, D, D],
		F *Arrow[A, ModuleOps[B, E]],
		res *Arrow2[M, E, E],
		FDoublePrime *Arrow[A, ModuleOps[B, H]],
		resDoublePrime *Arrow2[M, H, H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, H],
		U *Expr[A],
		given Fact,
	) {
		type KC = Fun[overlapTuple, D]
		type MC = Fun[overlapTuple, E]
		type Cl = firstCechClass[D]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the short exact sequence",
			"the base object")
		shortExactSequence, baseObject := hypotheses[1], hypotheses[2]
		seq := b.Conjuncts(
			b.Unfolded(shortExactSequence, site.SiteShortExactDef),
			"the kernel sheaf",
			"the middle sheaf",
			"the quotient sheaf",
			"the inclusion",
			"the quotient",
			"section exactness",
			"local surjectivity")
		pres := b.Have(
			"the kernel and quotient are module presheaves",
			"module_site_presheaf(R,C,F',res') ∧ module_site_presheaf(R,C,F'',res'')",
			By(
				seq[0],
				seq[2],
				site.ModuleSiteSheafDef.At(R, C, J, FPrime, resPrime),
				site.ModuleSiteSheafDef.At(R, C, J, FDoublePrime, resDoublePrime)))
		source := b.Have(
			"the quotient sections at the base form a module",
			"module_on(R,F''(U))",
			By(pres, baseObject, site.ModuleSitePresheafDef.At(R, C, FDoublePrime, resDoublePrime)))
		ring := b.Have(
			"the scalar ring is commutative",
			"comm_ring_on(R)",
			By(pres, site.ModuleSitePresheafDef.At(R, C, FDoublePrime, resDoublePrime)))
		unit := b.Have(
			"one belongs to the scalar carrier",
			"R.one∈R.carrier",
			By(comm_ring.OneIn.Read(ring)))
		values := b.Have(
			"the connecting value of a section is the class of any connecting witness",
			Statement{
				Binders:    "∀S:set(M). ∀s:H. ∀c:(prod(num,num→prod(M,M))→D). ∀v:(prod(num,num→prod(M,M))→E).",
				Hypotheses: []string{"S∈J(U)", "s∈F''(U).carrier", "«lift witness»(S,s,c,v)"},
				Conclusion: "«connecting»(s)=«classK»(S,c)",
			},
			Derive(func(e *Argument) {
				S, s := e.FixAs[Set[M]]("S"), e.FixAs[H]("s")
				c, v := e.FixAs[KC]("c"), e.FixAs[MC]("v")
				witness := e.Assume()
				lifted := e.Have(
					"v is a lift whose coboundary is the image of c",
					"∃b:(prod(num,num→prod(M,M))→E). "+
						"    b∈«cech»(S).terms(0) ∧ «P»(S,b)=«augQ»(S,s) ∧ «I»(S,c)=«cech»(S).d(0,b)",
					Witness(v),
					By(witness))
				e.Show(
					"read the connecting value at the witness",
					By(
						given,
						witness,
						lifted,
						At(
							CechConnectingWitnessValue,
							R,
							C,
							J,
							FPrime,
							resPrime,
							F,
							res,
							FDoublePrime,
							resDoublePrime,
							i,
							p,
							U,
							s,
							S,
							c)))
			}))
		b.Show(
			"the connecting map is linear on quotient sections",
			Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
			SplitConjAll(
				Case(
					"the quotient sections form a module",
					By(source)),
				Case(
					"the kernel first Čech classes form a module",
					By(given, pres, first_cech.FirstCechModuleOn.At(R, C, J, FPrime, resPrime, U))),
				Case(
					"the connecting value belongs to the class carrier",
					Derive(func(e *Argument) {
						s := e.FixAs[H]("s")
						in := e.Assume()
						S, c, v, data := e.Obtain3As[Set[M], KC, MC](
							"choose a cover, cocycle and primitive",
							"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). ∃v:(prod(num,num→prod(M,M))→E). "+
								"    S∈J(U) ∧ «lift witness»(S,s,c,v)",
							By(
								given,
								in,
								At(
									CechConnectingWitnessExists,
									R,
									C,
									J,
									FPrime,
									resPrime,
									F,
									res,
									FDoublePrime,
									resDoublePrime,
									i,
									p,
									U,
									s)))
						e.Show(
							"the witness represents a class in the carrier",
							By(
								data,
								in,
								values.At(S, s, c, v),
								first_cech.FirstCechRepresented.At(R, C, J, FPrime, resPrime, U, e.TermAs[Cl]("«connecting»(s)"))))
					})),
				Case(
					"the connecting map preserves addition",
					Derive(func(e *Argument) {
						s, t := e.FixAs[H]("s"), e.FixAs[H]("t")
						in := e.Assume()
						S, c, d, v, w, data := e.Obtain5As[Set[M], KC, KC, MC, MC](
							"choose connecting witnesses of s and t over one cover",
							"∃S:set(M). ∃c d:(prod(num,num→prod(M,M))→D). ∃v w:(prod(num,num→prod(M,M))→E). "+
								"    S∈J(U) ∧ «lift witness»(S,s,c,v) ∧ «lift witness»(S,t,d,w)",
							By(
								given,
								in,
								At(
									cechConnectingSameCover,
									R,
									C,
									J,
									FPrime,
									resPrime,
									F,
									res,
									FDoublePrime,
									resDoublePrime,
									i,
									p,
									U,
									s,
									t)))
						sum := e.Have(
							"the sums of the witnesses witness the sum",
							"F''(U).add(s,t)∈F''(U).carrier ∧ "+
								"«lift witness»(S,F''(U).add(s,t),«kernel cech»(S).add(c,d),«cech»(S).add(v,w))",
							By(
								given,
								in,
								data,
								unit,
								At(
									cechConnectingOperations,
									R,
									C,
									J,
									FPrime,
									resPrime,
									F,
									res,
									FDoublePrime,
									resDoublePrime,
									i,
									p,
									U,
									S,
									e.TermAs[B]("R.one"),
									s,
									t,
									c,
									d,
									v,
									w)))
						e.Show(
							"the connecting classes add as their witnesses do",
							By(
								given,
								in,
								pres,
								data,
								unit,
								sum,
								values.At(S, s, c, v),
								values.At(S, t, d, w),
								values.At(
									S,
									e.TermAs[H]("F''(U).add(s,t)"),
									e.TermAs[KC]("«kernel cech»(S).add(c,d)"),
									e.TermAs[MC]("«cech»(S).add(v,w)")),
								first_cech.FirstCechAddition.At(R, C, J, FPrime, resPrime, U, S, e.TermAs[B]("R.one"), c, d)))
					})),
				Case(
					"the connecting map preserves scaling",
					Derive(func(e *Argument) {
						a, s := e.FixAs[B]("a"), e.FixAs[H]("s")
						in := e.Assume()
						S, c, v, data := e.Obtain3As[Set[M], KC, MC](
							"choose a connecting witness of s",
							"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). ∃v:(prod(num,num→prod(M,M))→E). "+
								"    S∈J(U) ∧ «lift witness»(S,s,c,v)",
							By(
								given,
								in,
								At(
									CechConnectingWitnessExists,
									R,
									C,
									J,
									FPrime,
									resPrime,
									F,
									res,
									FDoublePrime,
									resDoublePrime,
									i,
									p,
									U,
									s)))
						scaled := e.Have(
							"the scaled witness witnesses the scaled section",
							"F''(U).smul(a,s)∈F''(U).carrier ∧ "+
								"«lift witness»(S,F''(U).smul(a,s),«kernel cech»(S).smul(a,c),«cech»(S).smul(a,v))",
							By(
								given,
								in,
								data,
								At(
									cechConnectingOperations,
									R,
									C,
									J,
									FPrime,
									resPrime,
									F,
									res,
									FDoublePrime,
									resDoublePrime,
									i,
									p,
									U,
									S,
									a,
									s,
									s,
									c,
									c,
									v,
									v)))
						e.Show(
							"the connecting class scales as its witness does",
							By(
								given,
								in,
								pres,
								data,
								scaled,
								values.At(S, s, c, v),
								values.At(
									S,
									e.TermAs[H]("F''(U).smul(a,s)"),
									e.TermAs[KC]("«kernel cech»(S).smul(a,c)"),
									e.TermAs[MC]("«cech»(S).smul(a,v)")),
								first_cech.FirstCechUnaryOperations.At(R, C, J, FPrime, resPrime, U, S, a, c)))
					}))))
	}),
})}
