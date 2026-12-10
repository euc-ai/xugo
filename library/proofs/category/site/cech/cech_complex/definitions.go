// definitions.go — the common refinements of the members of a family of
// morphisms, their decomposition into components and their image under a
// functor, and the Čech complex of a presheaf of modules on them with its
// maps under a map of presheaves and its augmentation.

package cech_complex

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/category/yoneda"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// OverlapTuplesDef — The common refinements of p+1 members of a family of morphisms: a morphism into the source of each, with one composite.
var OverlapTuplesDef = overlapTuplesDefThm{family.Define(registry.DefEntry{
	Name:  "OverlapTuplesDef",
	Key:   "prop_c75da55835503707",
	Const: "overlap_tuples",
	Type:  "category_ops(A, M) → set(M) → num → set(prod(num, num → prod(M, M)))",
	Equations: []string{
		"∀C:category_ops(A, M). ∀S:set(M). ∀p:num. " +
			"    overlap_tuples(C, S, p) = " +
			"    {t:prod(num, num → prod(M, M)) | " +
			"        fst(t) = p ∧ " +
			"        (∀j:num. " +
			"            j ≤ p ⇒ " +
			"            fst(snd(t, j)) ∈ S ∧ " +
			"            snd(snd(t, j)) ∈ C.morphisms ∧ " +
			"            C.target(snd(snd(t, j))) = C.source(fst(snd(t, j))) ∧ " +
			"            C.source(snd(snd(t, j))) = C.source(snd(snd(t, 0))) ∧ " +
			"            C.compose(fst(snd(t, j)), snd(snd(t, j))) = " +
			"            C.compose(fst(snd(t, 0)), snd(snd(t, 0)))) ∧ " +
			"        (∀j:num. p < j ⇒ snd(t, j) = junk)}",
	},
	Reading: "A tuple is its degree p and a sequence of pairs (f, g): f a member of S and g a " +
		"morphism into the source of f. The g have one source, the object the tuple lives over, and " +
		"the composites f ∘ g are one morphism. The entries past p are junk, so a tuple has one degree " +
		"and the tuples of all degrees share one host type. The member f is kept beside g because two " +
		"members of S may have one source. Where the category has fibre products, the tuples of degree " +
		"p over W are the morphisms from W to the (p+1)-fold fibre products of sources of members.",
})}

// OverlapSourceDef — The object a tuple of common refinements lives over.
var OverlapSourceDef = overlapSourceDefThm{family.Define(registry.DefEntry{
	Name:  "OverlapSourceDef",
	Key:   "prop_71135a4217bdc2c3",
	Const: "overlap_source",
	Type:  "category_ops(A, M) → prod(num, num → prod(M, M)) → A",
	Equations: []string{
		"∀C:category_ops(A, M). ∀t:prod(num, num → prod(M, M)). " +
			"    overlap_source(C, t) = C.source(snd(snd(t, 0)))",
	},
	Reading: "The source of the first morphism, which for a tuple is the source of all of them.",
})}

// OverlapPullDef — A tuple of common refinements composed with a morphism into the object it lives over.
var OverlapPullDef = overlapPullDefThm{family.Define(registry.DefEntry{
	Name:  "OverlapPullDef",
	Key:   "prop_f4116c8d6241af45",
	Const: "overlap_pull",
	Type:  "category_ops(A, M) → prod(num, num → prod(M, M)) → M → prod(num, num → prod(M, M))",
	Equations: []string{
		"∀C:category_ops(A, M). ∀t:prod(num, num → prod(M, M)). ∀h:M. " +
			"    overlap_pull(C, t, h) = " +
			"    (fst(t), λj:num. COND(j ≤ fst(t), (fst(snd(t, j)), C.compose(snd(snd(t, j)), h)), junk))",
	},
	Reading: "Each g becomes g ∘ h and the members f stay. For a tuple over W " +
		"and h into W the result is a tuple of the same degree over the source of h.",
})}

// OverlapDeleteDef — A tuple with one entry deleted.
var OverlapDeleteDef = overlapDeleteDefThm{family.Define(registry.DefEntry{
	Name:  "OverlapDeleteDef",
	Key:   "prop_b8479b8378e80a5e",
	Const: "overlap_delete",
	Type:  "prod(num, num → prod(M, M)) → num → prod(num, num → prod(M, M))",
	Equations: []string{
		"∀t:prod(num, num → prod(M, M)). ∀i:num. " +
			"    overlap_delete(t, i) = (fst(t) - 1, tuple_take(fst(t), tuple_delete(i, snd(t))))",
	},
	Reading: "The entries are carrier's deletion of the i-th entry, cut to the fst(t) " +
		"entries of one degree less. Read at a tuple of positive degree and i at most the degree: " +
		"the result is a tuple of one degree less over the same object. It reads no category.",
})}

// OverlapDecompositionDef — A set of components of the common refinements of degree p: every tuple factors through exactly one, by exactly one morphism.
var OverlapDecompositionDef = overlapDecompositionDefThm{family.Define(registry.DefEntry{
	Name:  "OverlapDecompositionDef",
	Key:   "prop_2b36918046a5f445",
	Const: "overlap_decomposition",
	Type:  "category_ops(A, M) → set(M) → num → set(prod(num, num → prod(M, M))) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀S:set(M). ∀p:num. ∀N:set(prod(num, num → prod(M, M))). " +
			"    overlap_decomposition(C, S, p, N) ⇔ " +
			"    N ⊆ overlap_tuples(C, S, p) ∧ " +
			"    (∀t:prod(num, num → prod(M, M)). " +
			"        t ∈ overlap_tuples(C, S, p) ⇒ " +
			"        (∃c:prod(num, num → prod(M, M)). ∃k:M. " +
			"            c ∈ N ∧ " +
			"            k ∈ C.morphisms ∧ " +
			"            C.source(k) = overlap_source(C, t) ∧ " +
			"            C.target(k) = overlap_source(C, c) ∧ " +
			"            t = overlap_pull(C, c, k) ∧ " +
			"            (∀c':prod(num, num → prod(M, M)). ∀k':M. " +
			"                c' ∈ N ∧ " +
			"                k' ∈ C.morphisms ∧ " +
			"                C.source(k') = overlap_source(C, t) ∧ " +
			"                C.target(k') = overlap_source(C, c') ∧ " +
			"                t = overlap_pull(C, c', k') ⇒ " +
			"                c' = c ∧ k' = k)))",
	},
	Deps: []registry.EntryLike{OverlapTuplesDef, OverlapSourceDef, OverlapPullDef},
	Reading: "The presheaf of tuples of degree p is the coproduct of the representable " +
		"presheaves of the objects the components live over. A component is itself a tuple, so " +
		"it carries its members and its morphisms to their sources. In degree 0 the pairs of a " +
		"member and the identity of its source are a decomposition in every category; where " +
		"fibre products exist, the tuples of projections are one in every degree. The components " +
		"are a choice: another choice differs by isomorphisms of the objects they live over.",
})}

// DecomposableCoverageDef — A coverage whose covering families have a decomposition of their common refinements in every degree.
var DecomposableCoverageDef = decomposableCoverageDefThm{family.Define(registry.DefEntry{
	Name:  "DecomposableCoverageDef",
	Key:   "prop_c0a5ef24d8fbcc5c",
	Const: "decomposable_coverage",
	Type:  "category_ops(A, M) → (A → set(set(M))) → bool",
	Equations: []string{
		"∀C:category_ops(A, M). ∀J:(A → set(set(M))). " +
			"    decomposable_coverage(C, J) ⇔ " +
			"    coverage(C, J) ∧ " +
			"    (∀U:A. ∀S:set(M). ∀p:num. " +
			"        U ∈ C.objects ∧ S ∈ J(U) ⇒ " +
			"        (∃N:set(prod(num, num → prod(M, M))). overlap_decomposition(C, S, p, N)))",
	},
	Deps: []registry.EntryLike{OverlapDecompositionDef},
	Reading: "The decompositions are asked to exist, degree by degree, and " +
		"are not part of the structure: the Čech complex is built from all tuples " +
		"and reads no choice of components. Their compatibility with deleting a " +
		"member is automatic, a face of a component being a tuple of one degree less.",
})}

// DecomposableCoverageCoverage — a decomposable coverage is a coverage.
var DecomposableCoverageCoverage = decomposableCoverageCoverageThm{family.Add(registry.ProofEntry{
	Name:  "DecomposableCoverageCoverage",
	Key:   "prop_f45e9cd2413088e8",
	Build: DecomposableCoverageDef.Entry().Conjunct("coverage(C, J)"),
})}

// SiteCechTermsDef — The Čech cochains of degree p: a section over the object of every tuple, compatible with composing the tuple with a morphism.
var SiteCechTermsDef = siteCechTermsDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCechTermsDef",
	Key:   "prop_ea44d4ca15e020c9",
	Const: "site_cech_terms",
	Type: "category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"set(M) → " +
		"num → " +
		"set(prod(num, num → prod(M, M)) → D)",
	Equations: []string{
		"∀C:category_ops(A, M). ∀F:(A → module_ops(B, D)). ∀res:(M → D → D). ∀S:set(M). ∀p:num. " +
			"    site_cech_terms(C, F, res, S, p) = " +
			"    {α:prod(num, num → prod(M, M)) → D | " +
			"        α ∈ " +
			"        indexed_functions(overlap_tuples(C, S, p), " +
			"            λt:prod(num, num → prod(M, M)). F(overlap_source(C, t)).zero, " +
			"            λt:prod(num, num → prod(M, M)). F(overlap_source(C, t)).carrier) ∧ " +
			"        (∀t:prod(num, num → prod(M, M)). ∀h:M. " +
			"            t ∈ overlap_tuples(C, S, p) ∧ " +
			"            h ∈ C.morphisms ∧ " +
			"            C.target(h) = overlap_source(C, t) ⇒ " +
			"            α(overlap_pull(C, t, h)) = res(h, α(t)))}",
	},
	Deps: []registry.EntryLike{OverlapTuplesDef, OverlapSourceDef, OverlapPullDef},
	Reading: "A cochain is a map of presheaves from the tuples of degree p to F: off the tuples " +
		"of degree p it takes the zero of the coordinate, so cochains of all degrees are functions on " +
		"one host type. Under a decomposition a cochain is determined by its values at the components, " +
		"which are arbitrary: the cochains are the product of the sections over the components.",
})}

// SiteCechDifferentialDef — The alternating sum of a cochain over the faces of a tuple.
var SiteCechDifferentialDef = siteCechDifferentialDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCechDifferentialDef",
	Key:   "prop_9e352824ec3bda12",
	Const: "site_cech_differential",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"set(M) → " +
		"num → " +
		"(prod(num, num → prod(M, M)) → D) → " +
		"prod(num, num → prod(M, M)) → " +
		"D",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"    site_cech_differential(R, C, F, S, n, α, t) = " +
			"    COND(t ∈ overlap_tuples(C, S, n + 1), " +
			"        module_sum(F(overlap_source(C, t)).add, " +
			"            F(overlap_source(C, t)).zero, " +
			"            0 .. n + 1, " +
			"            λi:num. " +
			"                F(overlap_source(C, t)).smul(alternating_sign(R.one, R.neg, i), " +
			"                    α(overlap_delete(t, i)))), " +
			"        F(overlap_source(C, t)).zero)",
	},
	Deps: []registry.EntryLike{OverlapTuplesDef, OverlapSourceDef, OverlapDeleteDef},
	Reading: "No restriction enters: a face of a tuple lives over the same object as the tuple. " +
		"The sum has n + 2 terms, and off the tuples of degree n + 1 the value is the coordinate zero.",
})}

// SiteCechComplexDef — The Čech complex of a presheaf of modules on a family of morphisms, every degree on one host type.
var SiteCechComplexDef = siteCechComplexDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCechComplexDef",
	Key:   "prop_b70a7e2ef596b483",
	Const: "site_cech_complex",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"set(M) → " +
		"complex_ops(B, prod(num, num → prod(M, M)) → D)",
	Equations: []string{
		"∀R:ring_ops(B). ∀C:category_ops(A, M). ∀F:(A → module_ops(B, D)). ∀res:(M → D → D). ∀S:set(M). " +
			"    site_cech_complex(R, C, F, res, S) = " +
			"    pack_complex(«coordinates».add, " +
			"        «coordinates».zero, " +
			"        «coordinates».neg, " +
			"        «coordinates».smul, " +
			"        site_cech_terms(C, F, res, S), " +
			"        site_cech_differential(R, C, F, S))",
	},
	Deps: []registry.EntryLike{
		OverlapTuplesDef,
		OverlapSourceDef,
		SiteCechTermsDef,
		SiteCechDifferentialDef,
	},
	Reading: "The operations are those of the product of the section modules " +
		"over the tuples of all degrees, each coordinate read at the object of its " +
		"tuple and normalized to its zero off the tuples. Only the carriers and " +
		"the differential vary with the degree. The family S need not be covering.",
})}

// SiteCechMapDef — The map of Čech cochains a map of presheaves induces, coordinate by coordinate.
var SiteCechMapDef = siteCechMapDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCechMapDef",
	Key:   "prop_a8d77f966c19aeea",
	Const: "site_cech_map",
	Type: "category_ops(A, M) → " +
		"(A → module_ops(B, E)) → " +
		"set(M) → " +
		"(A → D → E) → " +
		"(prod(num, num → prod(M, M)) → D) → " +
		"prod(num, num → prod(M, M)) → " +
		"E",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀S:set(M). " +
			"∀φ:(A → D → E). " +
			"∀α:(prod(num, num → prod(M, M)) → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"    site_cech_map(C, G, S, φ, α, t) = " +
			"    COND(t ∈ overlap_tuples(C, S, fst(t)), " +
			"        φ(overlap_source(C, t), α(t)), " +
			"        G(overlap_source(C, t)).zero)",
	},
	Deps: []registry.EntryLike{OverlapTuplesDef, OverlapSourceDef},
	Reading: "One map serves every degree: at a tuple it applies the map over the tuple's " +
		"object, and off the tuples it takes the target's coordinate zero. G is the target presheaf.",
})}

// SiteCechAugmentationDef — The 0-cochain of a section over U: its restrictions along the composites into U.
var SiteCechAugmentationDef = siteCechAugmentationDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCechAugmentationDef",
	Key:   "prop_62853392a2d0c708",
	Const: "site_cech_augmentation",
	Type: "category_ops(A, M) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"set(M) → " +
		"D → " +
		"prod(num, num → prod(M, M)) → " +
		"D",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:set(M). " +
			"∀s:D. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"    site_cech_augmentation(C, F, res, S, s, t) = " +
			"    COND(t ∈ overlap_tuples(C, S, 0), " +
			"        res(C.compose(fst(snd(t, 0)), snd(snd(t, 0))), s), " +
			"        F(overlap_source(C, t)).zero)",
	},
	Deps: []registry.EntryLike{OverlapTuplesDef, OverlapSourceDef},
	Reading: "At the pair (f, g) the value is the restriction of s along f " +
		"∘ g. It is read for a family S of morphisms into U and s a section over U.",
})}

// OverlapImageDef — The image of a tuple under a functor between two categories.
var OverlapImageDef = overlapImageDefThm{family.Define(registry.DefEntry{
	Name:  "OverlapImageDef",
	Key:   "prop_5e240d5d45cd4552",
	Const: "overlap_image",
	Type:  "functor_ops(A, M, B, N) → prod(num, num → prod(M, M)) → prod(num, num → prod(N, N))",
	Equations: []string{
		"∀Θ:functor_ops(A, M, B, N). ∀t:prod(num, num → prod(M, M)). " +
			"    overlap_image(Θ, t) = " +
			"    (fst(t), λj:num. COND(j ≤ fst(t), (Θ.map(fst(snd(t, j))), Θ.map(snd(snd(t, j)))), junk))",
	},
	Reading: "Both morphisms of each entry are mapped; the degree and the junk tail " +
		"are kept. It reads no category, and the two categories may sit on different types. " +
		"Under a functor the image of a tuple of a family S of morphisms is a tuple of the " +
		"same degree of the image family, over the image of the object the tuple lives over.",
})}
