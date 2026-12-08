// definitions.go — the trees of the Godement resolution of a sheaf of
// modules along a family of points, every degree on one host type: chains
// of lifts of points with their prefixes, deletions and pushes, the paths
// among them, trees of germ representatives on the paths, their
// combinations and classes, the module of classes of trees over each
// object with its restrictions, the cofaces of a tree, and the lifts of
// the points to an object.

package godement_trees

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementChainPrefixDef — The first j entries of a chain: the chain of length
// j whose entries are carrier's prefix of its entries.
var GodementChainPrefixDef = godementChainPrefixDefThm{family.Define(registry.DefEntry{
	Name:  "GodementChainPrefixDef",
	Key:   "prop_f160e85367ef1b8c",
	Const: "godement_chain_prefix",
	Type:  "prod(num, num → E) → num → prod(num, num → E)",
	Equations: []string{
		"∀c:prod(num, num → E). ∀j:num. godement_chain_prefix(c, j) = (j, tuple_take(j, snd(c)))",
	},
	Reading: "A chain is its length and a sequence of entries with a junk " +
		"tail, so the chains of all lengths share one host type. The prefix of " +
		"length j keeps the entries below j; it is read for j at most the length.",
})}

// GodementChainDeleteDef — A chain with its entry at j deleted: one entry
// shorter, its entries carrier's deletion at j cut to the new length.
var GodementChainDeleteDef = godementChainDeleteDefThm{family.Define(registry.DefEntry{
	Name:  "GodementChainDeleteDef",
	Key:   "prop_d94562cc089eb635",
	Const: "godement_chain_delete",
	Type:  "prod(num, num → E) → num → prod(num, num → E)",
	Equations: []string{
		"∀c:prod(num, num → E). ∀j:num. " +
			"    godement_chain_delete(c, j) = (fst(c) - 1, tuple_take(fst(c) - 1, tuple_delete(j, snd(c))))",
	},
	Reading: "Read at a chain of positive length and j below the " +
		"length: the result is one shorter, the entries after j moved down.",
})}

// GodementPathsDef — The chains of lifts of points that descend through chosen
// neighbourhoods: each entry is a point of the family and a lift of it to the
// object chosen at the entries before.
var GodementPathsDef = godementPathsDefThm{family.Define(registry.DefEntry{
	Name:  "GodementPathsDef",
	Key:   "prop_83cb91851d839ec2",
	Const: "godement_paths",
	Type: "set(I) → " +
		"(I → A → set(Z)) → " +
		"A → " +
		"(prod(num, num → prod(I, Z)) → A) → " +
		"num → " +
		"set(prod(num, num → prod(I, Z)))",
	Equations: []string{
		"∀X:set(I). ∀P:(I → A → set(Z)). ∀U:A. ∀o:(prod(num, num → prod(I, Z)) → A). ∀L:num. " +
			"    godement_paths(X, P, U, o, L) = " +
			"    {c:prod(num, num → prod(I, Z)) | " +
			"        fst(c) = L ∧ " +
			"        (∀j:num. " +
			"            j < L ⇒ " +
			"            fst(snd(c, j)) ∈ X ∧ " +
			"            snd(snd(c, j)) ∈ " +
			"            P(fst(snd(c, j)), COND(j = 0, U, o(godement_chain_prefix(c, j))))) ∧ " +
			"        tuple(fst(c), snd(c))}",
	},
	Deps: []registry.EntryLike{GodementChainPrefixDef},
	Reading: "An entry is a pair of an index of the family of points and a lift. " +
		"The first entry lifts its point to U; the entry at j lifts its point to o of " +
		"the prefix of length j, the object chosen after the first j entries. The " +
		"paths of length L all have length L, their entries a tuple of that length. " +
		"Where no point of the family lifts to U there is no path of positive length.",
})}

// GodementTreesDef — The trees of germ representatives of degree n over an
// object: at every path a neighbourhood of the last point, and at the paths of
// full length a section over it.
var GodementTreesDef = godementTreesDefThm{family.Define(registry.DefEntry{
	Name:  "GodementTreesDef",
	Key:   "prop_907912e0f68cff75",
	Const: "godement_trees",
	Type: "category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(A → module_ops(B, D)) → " +
		"num → " +
		"A → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))",
	Equations: []string{
		"∀C:category_ops(A, M). ∀X:set(I). ∀P:(I → A → set(Z)). ∀F:(A → module_ops(B, D)). ∀n:num. ∀U:A. " +
			"    godement_trees(C, X, P, F, n, U) = " +
			"    {τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"        ∀c:prod(num, num → prod(I, Z)). ∀L:num. " +
			"            0 < L ∧ " +
			"            L ≤ n + 1 ∧ " +
			"            c ∈ godement_paths(X, P, U, λe:prod(num, num → prod(I, Z)). fst(τ(e)), L) ⇒ " +
			"            fst(τ(c)) ∈ C.objects ∧ " +
			"            fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ " +
			"            (L = n + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)}",
	},
	Deps: []registry.EntryLike{GodementPathsDef},
	Reading: "A tree gives every chain a triple (V, y, s). At a path through its own " +
		"choices V is an object and y a lift to V of the last point of the path: a neighbourhood " +
		"of that point, unrelated to the lift the path ended with. At a path of the full length n " +
		"+ 1 the third component is a section over V; at shorter paths and off the paths nothing " +
		"is asked. A tree of degree 0 is a family of germ representatives indexed by the lifts to " +
		"U; one of degree n + 1 gives each lift a neighbourhood and a tree of degree n over it. " +
		"Every degree stands in one host type. Where no point lifts to U every function is a tree.",
})}

// GodementChainPushDef — A path through chosen refinements read as a path
// through the tree refined: each later lift pushed forward along the morphism
// chosen above it.
var GodementChainPushDef = godementChainPushDefThm{family.Define(registry.DefEntry{
	Name:  "GodementChainPushDef",
	Key:   "prop_7a5901f27e179148",
	Const: "godement_chain_push",
	Type: "(I → M → Z → Z) → " +
		"(prod(num, num → prod(I, Z)) → M) → " +
		"prod(num, num → prod(I, Z)) → " +
		"prod(num, num → prod(I, Z))",
	Equations: []string{
		"∀a:(I → M → Z → Z). ∀g:(prod(num, num → prod(I, Z)) → M). ∀c:prod(num, num → prod(I, Z)). " +
			"    godement_chain_push(a, g, c) = " +
			"    (fst(c), " +
			"        λm:num. " +
			"            COND(m < fst(c), " +
			"                COND(m = 0, " +
			"                    snd(c, 0), " +
			"                    (fst(snd(c, m)), " +
			"                        a(fst(snd(c, m)), g(godement_chain_prefix(c, m)), snd(snd(c, m))))), " +
			"                junk))",
	},
	Deps: []registry.EntryLike{GodementChainPrefixDef},
	Reading: "The first entry stays. The entry at m ≥ 1 is a lift to the refinement " +
		"chosen at the prefix of length m, and g of that prefix is the morphism from the " +
		"refinement to the tree's neighbourhood there: the lift is pushed forward along it.",
})}

// GodementCombinationDef — A tree is a combination u·σ + v·τ of two trees: on
// chosen common refinements of the neighbourhoods, level by level, the leaf
// sections satisfy the equation.
var GodementCombinationDef = godementCombinationDefThm{family.Define(registry.DefEntry{
	Name:  "GodementCombinationDef",
	Key:   "prop_15111b8757287144",
	Const: "godement_combination",
	Type: "category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"num → " +
		"A → " +
		"B → " +
		"(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
		"B → " +
		"(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
		"(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
		"bool",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀u:B. " +
			"∀σ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀v:B. " +
			"∀τ ρ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    godement_combination(C, X, P, a, F, res, n, U, u, σ, v, τ, ρ) ⇔ " +
			"    (∃o:(prod(num, num → prod(I, Z)) → A). " +
			"    ∃z:(prod(num, num → prod(I, Z)) → Z). " +
			"    ∃g h k:(prod(num, num → prod(I, Z)) → M). " +
			"    ∀c:prod(num, num → prod(I, Z)). " +
			"    ∀L:num. " +
			"        0 < L ∧ L ≤ n + 1 ∧ c ∈ godement_paths(X, P, U, o, L) ⇒ " +
			"        o(c) ∈ C.objects ∧ " +
			"        z(c) ∈ P(fst(snd(c, L - 1)), o(c)) ∧ " +
			"        g(c) ∈ C.morphisms ∧ " +
			"        C.source(g(c)) = o(c) ∧ " +
			"        C.target(g(c)) = fst(σ(godement_chain_push(a, g, c))) ∧ " +
			"        a(fst(snd(c, L - 1)), g(c), z(c)) = fst(snd(σ(godement_chain_push(a, g, c)))) ∧ " +
			"        h(c) ∈ C.morphisms ∧ " +
			"        C.source(h(c)) = o(c) ∧ " +
			"        C.target(h(c)) = fst(τ(godement_chain_push(a, h, c))) ∧ " +
			"        a(fst(snd(c, L - 1)), h(c), z(c)) = fst(snd(τ(godement_chain_push(a, h, c)))) ∧ " +
			"        k(c) ∈ C.morphisms ∧ " +
			"        C.source(k(c)) = o(c) ∧ " +
			"        C.target(k(c)) = fst(ρ(godement_chain_push(a, k, c))) ∧ " +
			"        a(fst(snd(c, L - 1)), k(c), z(c)) = fst(snd(ρ(godement_chain_push(a, k, c)))) ∧ " +
			"        (L = n + 1 ⇒ " +
			"            res(k(c), snd(snd(ρ(godement_chain_push(a, k, c))))) = " +
			"            F(o(c)).add(F(o(c)).smul(u, res(g(c), snd(snd(σ(godement_chain_push(a, g, c)))))), " +
			"                F(o(c)).smul(v, res(h(c), snd(snd(τ(godement_chain_push(a, h, c)))))))))",
	},
	Deps: []registry.EntryLike{GodementPathsDef, GodementChainPushDef},
	Reading: "The witnesses are a tree of refinements: at every path through its own " +
		"objects, an object o with a lift z of the last point and morphisms g, h, k from it to the " +
		"neighbourhoods the three trees chose at the corresponding paths, each carrying z to the " +
		"lift the tree chose. The corresponding path of a tree keeps the first entry and pushes " +
		"each later lift along the morphism chosen above it. At the paths of full length the " +
		"restriction of the section of ρ is u times that of σ plus v times that of τ. This is the " +
		"equality of germs of families of germs, unfolded through every level with the choices of " +
		"common refinements made at once; with u the one and v the zero it says that ρ and σ " +
		"represent one element, the second tree then entering only through its neighbourhoods.",
})}

// GodementClassDef — The class of a tree: the trees that represent the same
// family of germs.
var GodementClassDef = godementClassDefThm{family.Define(registry.DefEntry{
	Name:  "GodementClassDef",
	Key:   "prop_dc10951ddc0f44a9",
	Const: "godement_class",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"num → " +
		"A → " +
		"(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    godement_class(R, C, X, P, a, F, res, n, U, τ) = " +
			"    {ρ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"        ρ ∈ godement_trees(C, X, P, F, n, U) ∧ " +
			"        godement_combination(C, X, P, a, F, res, n, U, R.one, τ, R.zero, τ, ρ)}",
	},
	Deps: []registry.EntryLike{GodementTreesDef, GodementCombinationDef},
	Reading: "The trees of degree n over U that are the combination 1·τ + 0·τ. For a " +
		"tree τ over a sheaf of modules at a family of points this is the equivalence class " +
		"of τ, an element of the (n+1)-fold iterate of the functor of families of germs at U.",
})}

// GodementModuleDef — The module of classes of trees of degree n over an
// object: the sections over it of the (n+1)-fold iterate of the functor of
// families of germs.
var GodementModuleDef = godementModuleDefThm{family.Define(registry.DefEntry{
	Name:  "GodementModuleDef",
	Key:   "prop_b9b4b436e4408777",
	Const: "godement_module",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"num → " +
		"A → " +
		"module_ops(B, set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))))",
	Abbrev: Abbrev{
		{Name: "trees", Text: "godement_trees(C, X, P, F, n, U)"},
		{Name: "combination", Text: "godement_combination(C, X, P, a, F, res, n, U)"},
	},
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"    godement_module(R, C, X, P, a, F, res, n, U) = " +
			"    mk_module(λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"        λδ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"            {ρ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"                ρ ∈ «trees» ∧ " +
			"                (∃σ τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"                    σ ∈ γ ∧ τ ∈ δ ∧ «combination»(R.one, σ, R.one, τ, ρ))}, " +
			"        {ρ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"            ρ ∈ «trees» ∧ «combination»(R.zero, ρ, R.zero, ρ, ρ)}, " +
			"        λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"            {ρ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"                ρ ∈ «trees» ∧ " +
			"                (∃σ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"                    σ ∈ γ ∧ «combination»(R.neg(R.one), σ, R.zero, σ, ρ))}, " +
			"        λu:B. λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"            {ρ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"                ρ ∈ «trees» ∧ " +
			"                (∃σ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"                    σ ∈ γ ∧ «combination»(u, σ, R.zero, σ, ρ))}, " +
			"        {godement_class(R, C, X, P, a, F, res, n, U, τ):set( " +
			"                prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) | " +
			"            τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"            τ ∈ «trees»})",
	},
	Deps: []registry.EntryLike{GodementTreesDef, GodementCombinationDef, GodementClassDef},
	Reading: "The sum of two classes is the set of trees that are 1·σ + 1·τ for " +
		"representatives σ and τ, and likewise the opposite and the scalar multiples; the zero is " +
		"the trees whose leaf sections vanish on refinements. For a sheaf of modules at a family of " +
		"points each is one class. In degree 0 the module is the product, over the lifts of the " +
		"points to U, of the stalks; in degree n + 1 it is the product over the lifts of the stalks " +
		"of the presheaf of the modules of degree n. Where no point lifts to U it is the zero module.",
})}

// GodementTreePullDef — A tree over the target of a morphism read over its
// source: the first lift of every chain pushed forward.
var GodementTreePullDef = godementTreePullDefThm{family.Define(registry.DefEntry{
	Name:  "GodementTreePullDef",
	Key:   "prop_c5cb371946c31075",
	Const: "godement_tree_pull",
	Type: "(I → M → Z → Z) → " +
		"M → " +
		"(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
		"prod(num, num → prod(I, Z)) → " +
		"prod(A, prod(Z, D))",
	Equations: []string{
		"∀a:(I → M → Z → Z). " +
			"∀f:M. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀c:prod(num, num → prod(I, Z)). " +
			"    godement_tree_pull(a, f, τ, c) = " +
			"    τ((fst(c), " +
			"            λm:num. " +
			"                COND(m = 0 ∧ 0 < fst(c), " +
			"                    (fst(snd(c, 0)), a(fst(snd(c, 0)), f, snd(snd(c, 0)))), " +
			"                    snd(c, m))))",
	},
	Reading: "The element over the source of f takes at a lift the value of the " +
		"element over the target at the image of the lift; below the first level nothing " +
		"changes, the neighbourhoods chosen being neighbourhoods of points, not of lifts.",
})}

// GodementRestrictionDef — The restriction of a class of trees along a
// morphism.
var GodementRestrictionDef = godementRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "GodementRestrictionDef",
	Key:   "prop_7c249312024170e3",
	Const: "godement_restriction",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"num → " +
		"M → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀f:M. " +
			"∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"    godement_restriction(R, C, X, P, a, F, res, n, f, γ) = " +
			"    ⋃{godement_class(R, C, X, P, a, F, res, n, C.source(f), godement_tree_pull(a, f, τ)):set( " +
			"            prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) | " +
			"        τ:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
			"        τ ∈ γ}",
	},
	Deps: []registry.EntryLike{GodementClassDef, GodementTreePullDef},
	Reading: "The class, over the source of f, of the pulled tree of each " +
		"representative; for a class of trees over the target these are one class. With " +
		"it the modules of classes of degree n are a presheaf of modules, and a sheaf.",
})}

// GodementCofaceDef — The coface of a tree at level j: a new level inserted
// there, whose neighbourhood is the object above with the lift itself.
var GodementCofaceDef = godementCofaceDefThm{family.Define(registry.DefEntry{
	Name:  "GodementCofaceDef",
	Key:   "prop_c362bbd29657aa1d",
	Const: "godement_coface",
	Type: "A → " +
		"num → " +
		"(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) → " +
		"prod(num, num → prod(I, Z)) → " +
		"prod(A, prod(Z, D))",
	Equations: []string{
		"∀U:A. " +
			"∀j:num. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀c:prod(num, num → prod(I, Z)). " +
			"    godement_coface(U, j, τ, c) = " +
			"    COND(fst(c) ≤ j, " +
			"        τ(c), " +
			"        COND(fst(c) = j + 1, " +
			"            (COND(j = 0, U, fst(τ(godement_chain_prefix(c, j)))), " +
			"                snd(snd(c, j)), " +
			"                COND(j = 0, junk, snd(snd(τ(godement_chain_prefix(c, j)))))), " +
			"            τ(godement_chain_delete(c, j))))",
	},
	Deps: []registry.EntryLike{GodementChainPrefixDef, GodementChainDeleteDef},
	Reading: "The unit of the functor of families of germs sends a section over V to " +
		"the family of its germs: at a lift x to V the representative is V itself with the " +
		"lift x. The coface at j applies it at level j of a tree over U: chains shorter than " +
		"j + 1 are read as before, a chain of length j + 1 gets the object chosen above it, " +
		"U at level 0, with its own last lift, and longer chains are read with the entry at " +
		"j deleted. For j the full length of the tree the new level is the last, and its " +
		"section is the leaf of the tree; at inner levels the third component is not read.",
})}

// GodementLiftsDef — The lifts of the points of a family to an object, as
// pairs of an index and a lift.
var GodementLiftsDef = godementLiftsDefThm{family.Define(registry.DefEntry{
	Name:  "GodementLiftsDef",
	Key:   "prop_7e416ea4f6cef707",
	Const: "godement_lifts",
	Type:  "set(I) → (I → A → set(Z)) → A → set(prod(I, Z))",
	Equations: []string{
		"∀X:set(I). ∀P:(I → A → set(Z)). ∀W:A. " +
			"    godement_lifts(X, P, W) = {q:prod(I, Z) | fst(q) ∈ X ∧ snd(q) ∈ P(fst(q), W)}",
	},
	Reading: "The disjoint union of the sets of lifts of the points; with the push-forward of " +
		"the second component it is a covariant functor to sets, the one pointed_presheaf's acyclicity " +
		"of presheaves of functions is applied to. A point with no lift to W contributes nothing.",
})}
