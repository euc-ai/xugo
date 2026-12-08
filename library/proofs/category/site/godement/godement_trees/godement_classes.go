// Classes of trees: a class included in a class is that class, a class is
// the class of each of its trees, restriction acts on representatives, a
// lift to an object names a point of the family, a class is read at a
// subtree through any of its trees, two trees agreeing on the chains a tree
// reads have one class, a class uses sections only at complete paths, and
// classes given as the fibers of a value map have representatives.

package godement_trees

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementClassInclusion identifies two carrier classes when one is included in the other.
var GodementClassInclusion = godementClassInclusionThm{family.Add(registry.ProofEntry{
	Name: "GodementClassInclusion",
	Key:  "prop_5c15a1500692cfa4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ δ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"module_on(R,«termModule»)",
			"σ∈«termModule».carrier",
			"δ∈«termModule».carrier",
			"σ⊆δ",
		},
		Conclusion: "σ=δ",
		Abbrev: Abbrev{
			{Name: "termModule", Text: "godement_module(R,C,X,P,a,F,res,n,U)"},
			{Name: "treesOfTerm", Text: "godement_trees(C,X,P,F,n,U)"},
			{Name: "treeClassOfTerm", Text: "godement_class(R,C,X,P,a,F,res,n,U)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		σ, δ *Expr[treeClass],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the term is a module",
			"the smaller class is in the carrier",
			"the larger class is in the carrier",
			"the first class is included in the second")
		neg := b.Have(
			"negation preserves inclusion of sets of representatives",
			"«termModule».neg(σ)⊆«termModule».neg(δ)",
			Simp(Fwd(GodementModuleDef), Fwd(module_record.ModNegDef)),
			BySets(hs[3]))
		translation := b.Have(
			"adding a fixed class preserves inclusion",
			"«termModule».add(«termModule».neg(σ),«termModule».add(σ,δ))⊆ "+
				"«termModule».add(«termModule».neg(δ),«termModule».add(σ,δ))",
			Simp(Fwd(GodementModuleDef), Fwd(module_record.ModAddDef), Fwd(module_record.ModNegDef)),
			BySets(hs[3], neg))
		additive := module.AddGroupOn.Read(hs[0])
		cancel := group.InvMulCancelLeftOn.Read(additive)
		comm := b.Have(
			"addition of the two classes commutes",
			"«termModule».add(σ,δ)=«termModule».add(δ,σ)",
			By(hs[1], hs[2], module.AddComm.Read(hs[0]).AsFact().At(σ, δ)))
		first := b.Have(
			"the left translate is the larger class",
			"«termModule».add(«termModule».neg(σ),«termModule».add(σ,δ))=δ",
			By(hs[1], hs[2], cancel.AsFact().At(σ, δ), module_record.ModuleAdditiveGroupFields))
		cancelled := b.Have(
			"the opposite of the larger class cancels it from a sum",
			"«termModule».add(«termModule».neg(δ),«termModule».add(δ,σ))=σ",
			By(hs[1], hs[2], cancel.AsFact().At(δ, σ), module_record.ModuleAdditiveGroupFields))
		second := b.Have(
			"the right translate is the smaller class",
			"«termModule».add(«termModule».neg(δ),«termModule».add(σ,δ))=σ",
			comm.Rw(),
			By(cancelled))
		b.Show(
			"cancellation gives the reverse inclusion",
			BySets(hs[3], translation, first, second))
	}),
})}

// GodementClassRepresentatives reads the carrier and the validity of its representative trees.
var GodementClassRepresentatives = godementClassRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "GodementClassRepresentatives",
	Key:  "prop_85133fe0b15f6c52",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A.",
		Conclusion: "(∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    τ∈«treesOfTerm» ⇒ «treeClassOfTerm»(τ)∈«termModule».carrier) ∧ " +
			"(∀σ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"    σ∈«termModule».carrier ⇒ " +
			"    (∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"        τ∈«treesOfTerm» ∧ σ=«treeClassOfTerm»(τ))) ∧ " +
			"(∀σ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    σ∈«termModule».carrier ∧ τ∈σ ⇒ τ∈«treesOfTerm»)",
		Abbrev: Abbrev{
			{Name: "termModule", Text: "godement_module(R,C,X,P,a,F,res,n,U)"},
			{Name: "treesOfTerm", Text: "godement_trees(C,X,P,F,n,U)"},
			{Name: "treeClassOfTerm", Text: "godement_class(R,C,X,P,a,F,res,n,U)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
	) {
		first := b.Have(
			"a valid tree yields a carrier class",
			Statement{
				Binders: "∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"τ ∈ «treesOfTerm»",
				},
				Conclusion: "«treeClassOfTerm»(τ) ∈ «termModule».carrier",
			},
			Simp(Fwd(GodementModuleDef), Fwd(module_record.ModCarrierDef)),
			BySets())
		second := b.Have(
			"each carrier class has a valid tree as a generator",
			Statement{
				Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"σ ∈ «termModule».carrier",
				},
				Conclusion: "∃τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"    τ ∈ «treesOfTerm» ∧ σ = «treeClassOfTerm»(τ)",
			},
			Simp(Fwd(GodementModuleDef), Fwd(module_record.ModCarrierDef)),
			BySets())
		third := b.Have(
			"any member of a carrier class is a valid tree",
			Statement{
				Binders: "∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"σ ∈ «termModule».carrier",
					"τ ∈ σ",
				},
				Conclusion: "τ ∈ «treesOfTerm»",
			},
			Derive(func(c *Argument) {
				σ := c.FixAs[treeClass]("σ")
				c.FixAs[germTree]("τ")
				given := c.Assume()
				ρ, rep := c.ObtainAs[germTree](
					"represent the class by a valid tree",
					"∃ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). ρ∈«treesOfTerm» ∧ σ=«treeClassOfTerm»(ρ)",
					By(given, second.At(σ)))
				c.Show(
					"class membership requires tree validity",
					BySets(given, rep, GodementClassDef.At(R, C, X, P, a, F, res, n, U, ρ)))
			}))
		b.Show(
			"assemble the carrier and representative properties",
			By(first, second, third))
	}),
})}

// GodementClassCarrier — a set of trees is a class of degree n over U exactly
// when it is the class of a tree of degree n over U: the first two parts of
// GodementClassRepresentatives.
var GodementClassCarrier = godementClassCarrierThm{family.Add(registry.ProofEntry{
	Name: "GodementClassCarrier",
	Key:  "prop_82050352ea275fac",
	Build: family.Theorem("∀R:ring_ops(B). "+
		"∀C:category_ops(A, M). "+
		"∀X:set(I). "+
		"∀P:(I → A → Z → bool). "+
		"∀a:(I → M → Z → Z). "+
		"∀F:(A → module_ops(B, D)). "+
		"∀res:(M → D → D). "+
		"∀n:num. "+
		"∀U:A. "+
		"∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
		"    γ ∈ godement_module(R, C, X, P, a, F, res, n, U).carrier ⇔ "+
		"    ∃t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
		"        t ∈ godement_trees(C, X, P, F, n, U) ∧ godement_class(R, C, X, P, a, F, res, n, U, t) = γ",
		func(
			b *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			n *Expr[Nat],
			U *Expr[A],
			_ *Expr[treeClass],
		) {
			b.Show(
				"the classes are the classes of trees",
				By(GodementClassRepresentatives.At(R, C, X, P, a, F, res, n, U)))
		}),
})}

// GodementRestrictionClass reads the restriction of a class by pulling back a chosen tree.
var GodementRestrictionClass = godementRestrictionClassThm{family.Add(registry.ProofEntry{
	Name: "GodementRestrictionClass",
	Key:  "prop_cfb4e2d0fbec626c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀f:M. " +
			"∀σ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"category(C)", "«sitePoints»", "f∈C.morphisms",
			"τ∈σ", "τ∈godement_trees(C,X,P,F,n,C.target(f))",
			"module_on(R,«sourceTerm»)",
			"«restrictedClass»∈«sourceTerm».carrier",
		},
		Conclusion: "«restrictedClass»=«pulledClass»",
		Abbrev: Abbrev{
			{Name: "sourceTerm", Text: "godement_module(R,C,X,P,a,F,res,n,C.source(f))"},
			{Name: "pulledClass", Text: "godement_class(R,C,X,P,a,F,res,n,C.source(f),godement_tree_pull( " +
				"        a,f,τ))"},
			{Name: "restrictedClass", Text: "godement_restriction(R,C,X,P,a,F,res,n,f,σ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		f *Expr[M],
		_ *Expr[treeClass],
		τ *Expr[germTree],
		h Fact,
	) {
		hyp := b.Conjuncts(
			h,
			"the category",
			"each member of the family is a point",
			"the morphism",
			"the tree represents the class",
			"the tree is valid",
			"the target of restriction is a module",
			"the restriction is in its carrier")
		U := b.TermAs[A]("C.source(f)")
		tree := b.Have(
			"the pulled tree is valid over the source",
			"godement_tree_pull(a,f,τ)∈godement_trees(C,X,P,F,n,C.source(f))",
			By(hyp[0], hyp[1], hyp[2], hyp[4], GodementPullTrees.At(C, J, X, P, a, F, n, f, τ)))
		class := b.Have(
			"its class lies in the carrier over the source",
			"«pulledClass»∈«sourceTerm».carrier",
			By(tree, GodementClassRepresentatives.At(R, C, X, P, a, F, res, n, U)))
		inclusion := b.Have(
			"the union includes the class of the pulled tree",
			"«pulledClass»⊆«restrictedClass»",
			Simp(Fwd(GodementRestrictionDef)),
			BySets(hyp[3]))
		b.Show(
			"inclusion identifies the restriction with that class",
			By(
				inclusion,
				hyp[5],
				class,
				hyp[6],
				At(GodementClassInclusion, R,
					C,
					X,
					P,
					a,
					F,
					res,
					n,
					U,
					b.Term("«pulledClass»"),
					b.Term("«restrictedClass»"))))
	}),
})}

// GodementActiveLiftPoint — a lift to U names a point of the site, the member
// of the family at its index.
var GodementActiveLiftPoint = godementActiveLiftPointThm{family.Add(registry.ProofEntry{
	Name: "GodementActiveLiftPoint",
	Key:  "prop_214b47eced207a59",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀U:A. " +
			"∀q:prod(I,Z).",
		Hypotheses: []string{"«sitePoints»", "q∈godement_lifts(X,P,U)"},
		Conclusion: "site_point(C,J,P(fst(q)),a(fst(q)))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		U *Expr[A],
		q *Expr[pointLift],
		h Fact,
	) {
		idx := b.Have(
			"the lift index lies in the family",
			"fst(q)∈X",
			BySets(h, GodementLiftsDef.At(X, P, U)))
		b.Show(
			"an active lift names a point in the family",
			By(h, idx))
	}),
})}

// GodementReadSubtree gives the active coordinate of a successor term using one of its trees.
var GodementReadSubtree = godementReadSubtreeThm{family.Add(registry.ProofEntry{
	Name: "GodementReadSubtree",
	Key:  "prop_c0648fbcc73ed625",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀q:prod(I,Z).",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R,C,«subtreeLevel»,«subtreeRestriction»)",
			"σ∈«successorTerm».carrier",
			"τ∈σ",
			"q∈godement_lifts(X,P,U)",
			"«germsOfSubtrees»(σ,q)∈«rootStalk»(q).carrier",
		},
		Conclusion: "«germsOfSubtrees»(σ,q)=«subtreeGerm»(τ,q)",
		Abbrev: Abbrev{
			{Name: "subtreeLevel", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n,W)"},
			{Name: "subtreeRestriction", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "successorTerm", Text: "godement_module(R,C,X,P,a,F,res,n+1,U)"},
			{Name: "rootNeighbourhood", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(τ(«singlePath»(q)))"},
			{Name: "rootLift", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    fst(snd(τ(«singlePath»(q))))"},
			{Name: "treeBelow", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    τ(«prependLift»(q,c))"},
			{Name: "subtreeClass", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    godement_class(R,C,X,P,a,F,res,n,«rootNeighbourhood»(τ,q),«treeBelow»(τ,q))"},
			{Name: "rootStalk", Text: "λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«subtreeLevel»,«subtreeRestriction»)"},
			{Name: "subtreeGerm", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ(C,P(fst(q)),a(fst(q)),λW:A. «subtreeLevel»(W).carrier,«subtreeRestriction», " +
				"        «rootNeighbourhood»(τ,q),«rootLift»(τ,q),«subtreeClass»(τ,q))"},
			{Name: "germsOfSubtrees", Text: "λσ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λq:prod(I,Z). " +
				"    COND( " +
				"        q∈godement_lifts(X,P,U),⋃{«subtreeGerm»(τ,q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | τ∈σ},«rootStalk»( " +
				"            q).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		_ *Expr[treeClass],
		τ *Expr[germTree],
		q *Expr[pointLift],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"each member of the family is a point",
			"previous-level presheaf",
			"source class",
			"representative membership",
			"active point lift",
			"stalk carrier")
		next := b.TermAs[Nat]("n+1")
		tree := b.Have(
			"a representative is a valid successor tree",
			"τ∈godement_trees(C,X,P,F,n+1,U)",
			By(hs[2], hs[3], GodementClassRepresentatives.At(R, C, X, P, a, F, res, next, U)))
		point := b.Have(
			"the active lift comes from a point",
			"site_point(C,J,P(fst(q)),a(fst(q)))",
			By(hs[0], hs[4], GodementActiveLiftPoint.At(C, J, X, P, a, U, q)))
		neighbourhood := b.Have(
			"the root has a lawful object, lift and subtree",
			"«rootNeighbourhood»(τ,q)∈C.objects ∧ "+
				"«rootLift»(τ,q)∈P(fst(q),«rootNeighbourhood»(τ,q)) ∧ "+
				"«treeBelow»(τ,q)∈godement_trees(C,X,P,F,n,«rootNeighbourhood»(τ,q))",
			By(tree, hs[4], GodementSuccessorTrees.At(C, X, P, F, n, U, τ)))
		subtree := b.Have(
			"the subtree represents a section of the previous level",
			"«subtreeClass»(τ,q)∈«subtreeLevel»(«rootNeighbourhood»(τ,q)).carrier",
			By(
				neighbourhood,
				GodementClassRepresentatives.At(R, C, X, P, a, F, res, n, b.TermAs[A]("«rootNeighbourhood»(τ,q)"))))
		input := b.Have(
			"the chosen germ belongs to the inputs of the union",
			"«subtreeGerm»(τ,q)∈{ "+
				"    «subtreeGerm»(ρ,q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | "+
				"    ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | "+
				"    ρ∈σ}",
			BySets(hs[3]))
		contains := b.Have(
			"the coordinate union contains the germ of the chosen subtree",
			"«subtreeGerm»(τ,q)⊆«germsOfSubtrees»(σ,q)",
			By(
				hs[4],
				input,
				At(
					set_order.MemberSubsetUnions,
					b.Term(
						"{«subtreeGerm»(ρ,q):set(prod(A,prod(Z,set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))) | "+
							"    ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | "+
							"    ρ∈σ}"),
					b.Term("«subtreeGerm»(τ,q)"))))
		b.Show(
			"a stalk element containing a lawful subtree germ equals it",
			By(
				point,
				hs[1],
				neighbourhood,
				subtree,
				hs[5],
				contains,
				At(site_points.StalkElementContainingGerm, R, C, J, b.Term("P(fst(q))"), b.Term("a(fst(q))"),
					b.Term("«subtreeLevel»"), b.Term("«subtreeRestriction»"),
					b.Term("«rootNeighbourhood»(τ,q)"), b.Term("«rootLift»(τ,q)"), b.Term("«subtreeClass»(τ,q)"),
					b.Term("«germsOfSubtrees»(σ,q)"))))
	}),
})}

// GodementPaddedClassCongruence — two trees agreeing at every nonempty chain
// that is junk past its length have one class.
var GodementPaddedClassCongruence = godementPaddedClassCongruenceThm{family.Add(registry.ProofEntry{
	Name: "GodementPaddedClassCongruence", Key: "prop_af2d16f0f772ab77",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"∀c:prod(num,num→prod(I,Z)). «nonemptyChain»(c) ⇒ σ(c)=τ(c)"},
		Conclusion: "godement_class(R,C,X,P,a,F,res,n,U,σ)=godement_class(R,C,X,P,a,F,res,n,U,τ)",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		σ, τ *Expr[germTree],
		same Fact,
	) {
		law := At(godementPaddedCombinationCongruence,
			C, X, P, a, F, res, n, U, b.TermAs[B]("R.one"), b.TermAs[B]("R.zero"))
		equivalent := b.Have(
			"agreement on checked paths identifies the combination test for every possible member",
			"∀ρ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    godement_combination(C,X,P,a,F,res,n,U,R.one,σ,R.zero,σ,ρ) ⇔ "+
				"    godement_combination(C,X,P,a,F,res,n,U,R.one,τ,R.zero,τ,ρ)",
			Derive(func(c *Argument) {
				rho := c.FixAs[germTree]("ρ")
				reflexive := c.Have(
					"the output tree is the same on both sides",
					"∀d:prod(num,num→prod(I,Z)). «nonemptyChain»(d) ⇒ ρ(d)=ρ(d)",
					StripQuant(),
					StripImp(),
					Basic())
				c.Show(
					"use the same output and replace both input representatives",
					By(same, reflexive, law.At(σ, σ, rho, τ, τ, rho)))
			}))
		b.Show(
			"the classes have the same tree membership conditions",
			Unfold(GodementClassDef),
			BySets(equivalent))
	}),
})}

// GodementClassLeafData shows that a tree class uses sections only at complete paths.
var GodementClassLeafData = godementClassLeafDataThm{family.Add(registry.ProofEntry{
	Name: "GodementClassLeafData",
	Key:  "prop_314ddd4ea6fc3431",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀s t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"∀c:prod(num,num→prod(I,Z)). «branchData»(n,s,t,c)"},
		Conclusion: "«classOf»(s)=«classOf»(t)",
		Abbrev: Abbrev{
			{Name: "wObject", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(w)"},
			{Name: "wLift", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(w))"},
			{Name: "wLeft", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(snd(w)))"},
			{Name: "wRight", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(snd(snd(w))))"},
			{Name: "wResult", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    snd(snd(snd(snd(w))))"},
			{Name: "refinementChecks", Text: "λm:num. " +
				"λs':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λr':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( " +
				"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( " +
				"                        prod(num,num→prod(I,Z))→M))))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"λL:num. " +
				"    «wObject»(w,c) ∈ C.objects ∧ " +
				"    «wLift»(w,c) ∈ P(fst(snd(c, L - 1)), «wObject»(w,c)) ∧ " +
				"    «wLeft»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wLeft»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wLeft»(w,c)) = fst(s'(godement_chain_push(a, «wLeft»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wLeft»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(s'(godement_chain_push(a, «wLeft»(w), c)))) ∧ " +
				"    «wRight»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wRight»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wRight»(w,c)) = fst(t'(godement_chain_push(a, «wRight»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wRight»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(t'(godement_chain_push(a, «wRight»(w), c)))) ∧ " +
				"    «wResult»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wResult»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wResult»(w,c)) = fst(r'(godement_chain_push(a, «wResult»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wResult»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(r'(godement_chain_push(a, «wResult»(w), c)))) ∧ " +
				"    (L = m + 1 ⇒ " +
				"        res(«wResult»(w,c), snd(snd(r'(godement_chain_push(a, «wResult»(w), c))))) = " +
				"        F(«wObject»(w,c)).add(F(«wObject»(w,c)).smul(u, " +
				"                res(«wLeft»(w,c), snd(snd(s'(godement_chain_push(a, «wLeft»(w), c)))))), " +
				"            F(«wObject»(w,c)).smul(v, " +
				"                res(«wRight»(w,c), snd(snd(t'(godement_chain_push(a, «wRight»(w), c))))))))"},
			{Name: "validRefinement", Text: "λm:num. " +
				"λV:A. " +
				"λs':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λr':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( " +
				"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( " +
				"                        prod(num,num→prod(I,Z))→M))))). " +
				"∀c:prod(num,num→prod(I,Z)). " +
				"∀L:num. " +
				"    0<L ∧ L≤m+1 ∧ c∈godement_paths(X,P,V,«wObject»(w),L) ⇒ «refinementChecks»(m,s',t',r',w,c,L)"},
			{Name: "branchData", Text: "λm:num. " +
				"λs':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    fst(s'(c))=fst(t'(c)) ∧ " +
				"    fst(snd(s'(c)))=fst(snd(t'(c))) ∧ " +
				"    (fst(c)=m+1 ⇒ snd(snd(s'(c)))=snd(snd(t'(c))))"},
			{Name: "classOf", Text: "godement_class(R,C,X,P,a,F,res,n,U)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		s, t *Expr[germTree],
		same Fact,
	) {
		one, zero := b.TermAs[B]("R.one"), b.TermAs[B]("R.zero")
		proof := b.Have(
			"the class combinations admit the same refinement witnesses",
			"∀u v:B. ∀r:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    godement_combination(C,X,P,a,F,res,n,U,u,s,v,s,r) ⇔ "+
				"    godement_combination(C,X,P,a,F,res,n,U,u,t,v,t,r)",
			Derive(func(c *Argument) {
				u, v, r := c.FixAs[B]("u"), c.FixAs[B]("v"), c.FixAs[germTree]("r")
				left := GodementCombinationWitness.At(C, X, P, a, F, res, n, U, u, v, s, s, r)
				right := GodementCombinationWitness.At(C, X, P, a, F, res, n, U, u, v, t, t, r)
				lengths := c.Have(
					"pushing a refinement path preserves its length",
					"∀g:(prod(num,num→prod(I,Z))→M). ∀p:prod(num,num→prod(I,Z)). "+
						"    fst(godement_chain_push(a,g,p))=fst(p)",
					Simp(Fwd(GodementChainPushDef), Fwd(pairs.Fst)),
					Basic())
				c.Iff()
				c.Forward(
					"keep the refinement when replacing the first representative",
					func(d *Argument, in Fact) {
						w, witness := d.ObtainAs[refinementChoice](
							"choose the common refinement maps",
							"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
								"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
								"                        prod(num,num→prod(I,Z))→M))))). "+
								"    «validRefinement»(n,U,s,s,r,w)",
							By(in, left))
						exists := d.Have(
							"the same maps witness the replacement combination",
							"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
								"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
								"                        prod(num,num→prod(I,Z))→M))))). "+
								"    «validRefinement»(n,U,t,t,r,w)",
							Derive(func(e *Argument) {
								e.Take(w)
								p, L := e.FixAs[liftPath]("c"), e.FixAs[Nat]("L")
								guard := e.Assume()
								len := e.Have(
									"the path length is the checked length",
									"fst(c)=L",
									By(guard, GodementPathMembership.At(X, P, U, e.TermAs[Fun[liftPath, A]]("«wObject»(w)"), L, p)))
								leftData := e.Have(
									"the branch data along the left arrows is unchanged",
									"fst(s(godement_chain_push(a,«wLeft»(w),c)))=fst(t(godement_chain_push(a,«wLeft»(w),c))) ∧ "+
										"fst(snd(s(godement_chain_push(a,«wLeft»(w),c))))=fst( "+
										"    snd(t(godement_chain_push(a,«wLeft»(w),c)))) ∧ "+
										"(L=n+1 ⇒ "+
										"    snd(snd(s(godement_chain_push(a,«wLeft»(w),c))))=snd( "+
										"        snd(t(godement_chain_push(a,«wLeft»(w),c)))))",
									By(
										len,
										lengths.At(e.TermAs[Fun[liftPath, M]]("«wLeft»(w)"), p),
										same.At(e.TermAs[liftPath]("godement_chain_push(a,«wLeft»(w),c)"))))
								rightData := e.Have(
									"the branch data along the right arrows is unchanged",
									"fst(s(godement_chain_push(a,«wRight»(w),c)))=fst(t(godement_chain_push(a,«wRight»(w),c))) ∧ "+
										"fst(snd(s(godement_chain_push(a,«wRight»(w),c))))=fst( "+
										"    snd(t(godement_chain_push(a,«wRight»(w),c)))) ∧ "+
										"(L=n+1 ⇒ "+
										"    snd(snd(s(godement_chain_push(a,«wRight»(w),c))))=snd( "+
										"        snd(t(godement_chain_push(a,«wRight»(w),c)))))",
									By(
										len,
										lengths.At(e.TermAs[Fun[liftPath, M]]("«wRight»(w)"), p),
										same.At(e.TermAs[liftPath]("godement_chain_push(a,«wRight»(w),c)"))))
								e.Show(
									"the same objects, lifts and leaf sections pass the refinement checks",
									By(guard, witness.At(p, L), leftData, rightData))
							}))
						d.Show(
							"the same refinement witnesses the new class combination",
							By(exists, right))
					})
				c.Backward(
					"keep the refinement when returning to the first representative",
					func(d *Argument, in Fact) {
						w, witness := d.ObtainAs[refinementChoice](
							"choose the common refinement maps",
							"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
								"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
								"                        prod(num,num→prod(I,Z))→M))))). "+
								"    «validRefinement»(n,U,t,t,r,w)",
							By(in, right))
						exists := d.Have(
							"the same maps witness the replacement combination",
							"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
								"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
								"                        prod(num,num→prod(I,Z))→M))))). "+
								"    «validRefinement»(n,U,s,s,r,w)",
							Derive(func(e *Argument) {
								e.Take(w)
								p, L := e.FixAs[liftPath]("c"), e.FixAs[Nat]("L")
								guard := e.Assume()
								len := e.Have(
									"the path length is the checked length",
									"fst(c)=L",
									By(guard, GodementPathMembership.At(X, P, U, e.TermAs[Fun[liftPath, A]]("«wObject»(w)"), L, p)))
								leftData := e.Have(
									"the branch data along the left arrows is unchanged",
									"fst(s(godement_chain_push(a,«wLeft»(w),c)))=fst(t(godement_chain_push(a,«wLeft»(w),c))) ∧ "+
										"fst(snd(s(godement_chain_push(a,«wLeft»(w),c))))=fst( "+
										"    snd(t(godement_chain_push(a,«wLeft»(w),c)))) ∧ "+
										"(L=n+1 ⇒ "+
										"    snd(snd(s(godement_chain_push(a,«wLeft»(w),c))))=snd( "+
										"        snd(t(godement_chain_push(a,«wLeft»(w),c)))))",
									By(
										len,
										lengths.At(e.TermAs[Fun[liftPath, M]]("«wLeft»(w)"), p),
										same.At(e.TermAs[liftPath]("godement_chain_push(a,«wLeft»(w),c)"))))
								rightData := e.Have(
									"the branch data along the right arrows is unchanged",
									"fst(s(godement_chain_push(a,«wRight»(w),c)))=fst(t(godement_chain_push(a,«wRight»(w),c))) ∧ "+
										"fst(snd(s(godement_chain_push(a,«wRight»(w),c))))=fst( "+
										"    snd(t(godement_chain_push(a,«wRight»(w),c)))) ∧ "+
										"(L=n+1 ⇒ "+
										"    snd(snd(s(godement_chain_push(a,«wRight»(w),c))))=snd( "+
										"        snd(t(godement_chain_push(a,«wRight»(w),c)))))",
									By(
										len,
										lengths.At(e.TermAs[Fun[liftPath, M]]("«wRight»(w)"), p),
										same.At(e.TermAs[liftPath]("godement_chain_push(a,«wRight»(w),c)"))))
								e.Show(
									"the same objects, lifts and leaf sections pass the refinement checks",
									By(guard, witness.At(p, L), leftData, rightData))
							}))
						d.Show(
							"the same refinement witnesses the new class combination",
							By(exists, left))
					})
			}))
		b.Show(
			"the class definitions select the same valid trees",
			BySets(
				proof.At(one, zero),
				GodementClassDef.At(R, C, X, P, a, F, res, n, U, s),
				GodementClassDef.At(R, C, X, P, a, F, res, n, U, t)))
	}),
})}

// GodementClassFiberLaws — for classes given as the fibers of a value map, a
// class has a representative, its members are representatives with that class,
// and a class contained in another is that class.
var GodementClassFiberLaws = godementClassFiberLawsThm{family.Add(registry.ProofEntry{
	Name: "GodementClassFiberLaws", Key: "prop_2a2edfc1c527a7b4",
	Build: family.Theorem(Statement{
		Binders:    "∀V:set(A). ∀c:(A→set(A)). ∀v:(A→B).",
		Hypotheses: []string{"∀t:A. t∈V ⇒ c(t)={s:A | s∈V ∧ v(s)=v(t)}"},
		Conclusion: "(∀s:set(A). s∈image(c,V) ⇒ ∃t:A. t∈V ∧ t∈s ∧ c(t)=s) ∧ " +
			"(∀s:set(A). ∀t:A. s∈image(c,V) ∧ t∈s ⇒ t∈V ∧ c(t)=s) ∧ " +
			"(∀s t:set(A). s∈image(c,V) ∧ t∈image(c,V) ∧ s⊆t ⇒ s=t)",
	}, func(b *Argument, V *Expr[Set[A]], _ *Arrow[A, Set[A]], v *Arrow[A, B], fibers Fact) {
		law := b.Have(
			"each candidate tree belongs to its own class",
			"∀t:A. t∈V ⇒ t∈c(t)",
			Derive(func(c *Argument) {
				t := c.FixAs[A]("t")
				in := c.Assume()
				own := c.Have(
					"the fiber is precisely the members with the same value",
					"c(t)={s:A | s∈V ∧ v(s)=v(t)}",
					By(in, fibers.At(t)))
				c.Show(
					"the given tree belongs to its value fiber",
					BySets(in, own))
			}))
		choose := b.Have(
			"every class has a representative in itself",
			"∀s:set(A). s∈image(c,V) ⇒ ∃t:A. t∈V ∧ t∈s ∧ c(t)=s",
			Derive(func(c *Argument) {
				c.FixAs[Set[A]]("s")
				t, rep := c.UnpackAs[A](c.Simplified(c.Assume(), Fwd(set_basic.InImage)), "t")
				c.Take(t)
				c.Show(
					"the tree realizing the image belongs to its own class",
					By(Normalized, rep, law.At(t)))
			}))
		represent := b.Have(
			"every member of a class represents it",
			"∀s:set(A). ∀t:A. s∈image(c,V) ∧ t∈s ⇒ t∈V ∧ c(t)=s",
			Derive(func(c *Argument) {
				s := c.FixAs[Set[A]]("s")
				t := c.FixAs[A]("t")
				given := c.Assume()
				u, rep := c.ObtainAs[A](
					"choose a tree giving the original class",
					"∃u:A. u∈V ∧ c(u)=s",
					By(given, choose.At(s)))
				sFiber := c.Have(
					"the original class is the fiber of the chosen tree",
					"s={w:A | w∈V ∧ v(w)=v(u)}",
					By(rep, fibers.At(u)))
				of := c.Have(
					"the member tree is valid and has the same value",
					"t∈V ∧ v(t)=v(u)",
					BySets(given, sFiber))
				c.Show(
					"the member tree determines the same fiber",
					BySets(of, sFiber, fibers.At(t)))
			}))
		b.Show(
			"the fibers are nonempty and overlapping fibers coincide",
			SplitConjAll(
				Case(
					"every class has a representative in itself",
					By(choose)),
				Case(
					"every member is another representative",
					By(represent)),
				Case(
					"containment identifies classes",
					Derive(func(c *Argument) {
						s := c.FixAs[Set[A]]("s")
						t := c.FixAs[Set[A]]("t")
						in := c.Assume()
						u, rep := c.ObtainAs[A](
							"choose an element of the smaller class",
							"∃u:A. u∈s ∧ c(u)=s",
							By(in, choose.At(s)))
						also := c.Have(
							"that same representative belongs to the larger class",
							"u∈t",
							BySets(in, rep))
						c.Show(
							"the common representative identifies the two classes",
							By(Normalized, in, also, rep, represent.At(t, u)))
					}))))
	}),
})}
