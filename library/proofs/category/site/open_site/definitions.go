// definitions.go — the site of the open sets of a topological space: the
// inclusions for morphisms, the coverage by families whose sources' union
// is the target, one point for each point of the space, the representative
// tuples of the overlaps of a family, the sheaf of locally constant
// functions, and the partition operators that make a sheaf fine.

package open_site

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/preorder_category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/connected"
	_ "github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	_ "github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenSiteDef — `open_site(T)`: the open sets of T, a morphism from V to U
// being the inclusion of V in U.
var OpenSiteDef = openSiteDefThm{family.Define(registry.DefEntry{
	Name:  "OpenSiteDef",
	Key:   "prop_78f64f77ac830f0",
	Const: "open_site",
	Type:  "set(set(A)) → category_ops(set(A), morphism_triple(set(A), bool))",
	Equations: []string{
		"∀T:set(set(A)). open_site(T) = preorder_category(λU:set(A). λV:set(A). U ⊆ V, T)",
	},
	Reading: "A morphism is mk_morphism(V, U, ⊤) with V ⊆ U, both members of T: " +
		"its source is the smaller set, so a presheaf restricts from the target to the " +
		"source. Between two open sets there is at most one morphism. The category " +
		"reads no topology axiom; T is a topology where the site's theorems ask for one.",
})}

// OpenSiteCoverageDef — `open_site_coverage(T, U)`: the families of inclusions
// into U whose sources cover U.
var OpenSiteCoverageDef = openSiteCoverageDefThm{family.Define(registry.DefEntry{
	Name:  "OpenSiteCoverageDef",
	Key:   "prop_5a142786b91e6117",
	Const: "open_site_coverage",
	Type:  "set(set(A)) → set(A) → set(set(morphism_triple(set(A), bool)))",
	Equations: []string{
		"∀T:set(set(A)). ∀U:set(A). " +
			"    open_site_coverage(T, U) = " +
			"    {S:set(morphism_triple(set(A), bool)) | " +
			"        (∀f:morphism_triple(set(A), bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U) ∧ " +
			"        ⋃image(λf:morphism_triple(set(A), bool). f.source, S) = U}",
	},
	Deps: []registry.EntryLike{OpenSiteDef},
	Reading: "A covering family is an open cover of U written as inclusions; it may be " +
		"infinite and may repeat no member, a member being determined by its source. The " +
		"empty family covers the empty set and nothing else, so a sheaf has one section over ∅.",
})}

// OpenInclusionsDef — `open_inclusions(U, 𝒮)`: the inclusions into U of the
// members of 𝒮.
var OpenInclusionsDef = openInclusionsDefThm{family.Define(registry.DefEntry{
	Name:  "OpenInclusionsDef",
	Key:   "prop_3085ab0de593f97d",
	Const: "open_inclusions",
	Type:  "set(A) → set(set(A)) → set(morphism_triple(set(A), bool))",
	Equations: []string{
		"∀U:set(A). ∀𝒮:set(set(A)). open_inclusions(U, 𝒮) = {mk_morphism(V, U, ⊤) | V:set(A) | V ∈ 𝒮}",
	},
	Reading: "The family of morphisms of the open site that a family of open " +
		"sets gives over U. Nothing asks the members to be open or to lie in U; where " +
		"they are open and their union is U, the family is a covering family of U.",
})}

// OpenSiteLiftsDef — `open_site_lifts(x, V)`: the lifts of the point x to the
// open set V, one when x lies in V and none otherwise.
var OpenSiteLiftsDef = openSiteLiftsDefThm{family.Define(registry.DefEntry{
	Name:  "OpenSiteLiftsDef",
	Key:   "prop_f46fd56f930842f7",
	Const: "open_site_lifts",
	Type:  "A → set(A) → set(bool)",
	Equations: []string{
		"∀x:A. ∀V:set(A). open_site_lifts(x, V) = {u:bool | u ∧ x ∈ V}",
	},
	Reading: "The lift is ⊤ and the morphisms act on it as the identity («push»). " +
		"The points of the site are indexed by the points of the space, ⋃T; the stalk of a " +
		"sheaf at x is then the usual stalk, the colimit over the open neighbourhoods of x.",
})}

// OpenOverlapTupleDef — `open_overlap_tuple(p, f)`: the overlap tuple of the
// members f(0), …, f(p) whose source is their intersection.
var OpenOverlapTupleDef = openOverlapTupleDefThm{family.Define(registry.DefEntry{
	Name:  "OpenOverlapTupleDef",
	Key:   "prop_20025365135610bb",
	Const: "open_overlap_tuple",
	Type: "num → " +
		"(num → morphism_triple(set(A), bool)) → " +
		"prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool)))",
	Equations: []string{
		"∀p:num. ∀f:(num → morphism_triple(set(A), bool)). " +
			"    open_overlap_tuple(p, f) = " +
			"    (p, " +
			"        λj:num. " +
			"            COND(j ≤ p, " +
			"                (f(j), mk_morphism(⋂{f(i).source:set(A) | i:num | i ≤ p}, f(j).source, ⊤)), " +
			"                junk))",
	},
	Reading: "Entry j pairs the member f(j) with the inclusion of the intersection of the " +
		"p + 1 sources in the source of f(j). The intersection may be empty; it is open when " +
		"the sources are open. When the f(j) are inclusions into one open set, they give an " +
		"overlap tuple over that intersection. Every other overlap tuple of those members, from " +
		"an open set inside the intersection, is pulled back from this one by the inclusion.",
})}

// LocallyConstantSheafDef — `locally_constant_sheaf(T, N, U)`: the functions
// on the points that take values in N, vanish off U and are locally constant
// on U.
var LocallyConstantSheafDef = locallyConstantSheafDefThm{family.Define(registry.DefEntry{
	Name:  "LocallyConstantSheafDef",
	Key:   "prop_8ec95c14a08302f6",
	Const: "locally_constant_sheaf",
	Type:  "set(set(A)) → module_ops(B, D) → set(A) → module_ops(B, A → D)",
	Equations: []string{
		"∀T:set(set(A)). ∀N:module_ops(B, D). ∀U:set(A). " +
			"    locally_constant_sheaf(T, N, U) = " +
			"    restrict_module(indexed_product_module(U, λx:A. N), " +
			"        {s:A → D | " +
			"            s ∈ indexed_product_module(U, λx:A. N).carrier ∧ locally_constant_on(T, U, s)})",
	},
	Reading: "Over U it is the sections of the constant sheaf with value N, restricted along an " +
		"inclusion by «restrict», zero off the smaller set. A section may take different values on " +
		"different components of U, which is what separates it from the constant presheaf. With N the " +
		"real numbers over themselves it is the sheaf whose cohomology the de Rham theorem computes.",
})}

// OpenPartitionOperatorsDef — `open_partition_operators(R, T, F, res, U, S, e)`:
// operators e(f, W) from the sections over W ∩ (source of f) to those over W,
// natural in W, locally finitely many nonzero, summing to the identity.
var OpenPartitionOperatorsDef = openPartitionOperatorsDefThm{family.Define(registry.DefEntry{
	Name:  "OpenPartitionOperatorsDef",
	Key:   "prop_bac6bdcca91f7431",
	Const: "open_partition_operators",
	Type: "ring_ops(B) → " +
		"set(set(A)) → " +
		"(set(A) → module_ops(B, D)) → " +
		"(morphism_triple(set(A), bool) → D → D) → " +
		"set(A) → " +
		"set(morphism_triple(set(A), bool)) → " +
		"(morphism_triple(set(A), bool) → set(A) → D → D) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), bool) → D → D). " +
			"∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀e:(morphism_triple(set(A), bool) → set(A) → D → D). " +
			"    open_partition_operators(R, T, F, res, U, S, e) ⇔ " +
			"    (∀f:morphism_triple(set(A), bool). ∀W:set(A). " +
			"        f ∈ S ∧ W ∈ T ∧ W ⊆ U ⇒ module_homomorphism(R, F(W ∩ f.source), F(W), e(f, W))) ∧ " +
			"    (∀f:morphism_triple(set(A), bool). ∀W W':set(A). ∀s:D. " +
			"        f ∈ S ∧ W ∈ T ∧ W' ∈ T ∧ W' ⊆ W ∧ W ⊆ U ∧ s ∈ F(W ∩ f.source).carrier ⇒ " +
			"        res(«incl»(W', W), e(f, W, s)) = " +
			"        e(f, W', res(«incl»(W' ∩ f.source, W ∩ f.source), s))) ∧ " +
			"    (∀x:A. " +
			"        x ∈ U ⇒ " +
			"        (∃W:set(A). ∃K:set(morphism_triple(set(A), bool)). " +
			"            W ∈ T ∧ " +
			"            x ∈ W ∧ " +
			"            W ⊆ U ∧ " +
			"            finite(K) ∧ " +
			"            K ⊆ S ∧ " +
			"            (∀f:morphism_triple(set(A), bool). ∀W':set(A). ∀s:D. " +
			"                f ∈ S ∧ ¬(f ∈ K) ∧ W' ∈ T ∧ W' ⊆ W ∧ s ∈ F(W' ∩ f.source).carrier ⇒ " +
			"                e(f, W', s) = F(W').zero))) ∧ " +
			"    (∀W:set(A). ∀K:set(morphism_triple(set(A), bool)). ∀s:D. " +
			"        W ∈ T ∧ " +
			"        W ⊆ U ∧ " +
			"        finite(K) ∧ " +
			"        K ⊆ S ∧ " +
			"        (∀f:morphism_triple(set(A), bool). ∀W':set(A). ∀t:D. " +
			"            f ∈ S ∧ ¬(f ∈ K) ∧ W' ∈ T ∧ W' ⊆ W ∧ t ∈ F(W' ∩ f.source).carrier ⇒ " +
			"            e(f, W', t) = F(W').zero) ∧ " +
			"        s ∈ F(W).carrier ⇒ " +
			"        module_sum(F(W).add, " +
			"            F(W).zero, " +
			"            K, " +
			"            λf:morphism_triple(set(A), bool). e(f, W, res(«incl»(W ∩ f.source, W), s))) = " +
			"        s)",
	},
	Reading: "Read e(f, W) as multiplying by a weight supported in the source of f and " +
		"extending by zero: a section over the part of W inside the member becomes one over W. Off " +
		"a finite set K of members the operators vanish near each point, and where they do the " +
		"finite sum of the cut-off restrictions gives the section back. Only the ring's linear maps " +
		"are asked for, no action of functions, so the definition serves forms and cochains alike.",
})}
