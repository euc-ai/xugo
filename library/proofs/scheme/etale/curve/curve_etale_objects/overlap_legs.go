// The entries of a tuple of common refinements of the étale site over a
// base, read by the operations of the site: each leg is a morphism from the
// object the tuple lives over to the source of its member, and a tuple pulled
// back along a morphism has the legs of the other followed by its map.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleOverlapLegs — the j-th entry of a tuple of common refinements of the étale site pairs a member of the family with a morphism from the object the tuple lives over to the member's source, and the members followed by their legs share one target and one map of functions.
var EtaleOverlapLegs = etaleOverlapLegsThm{family.Add(registry.ProofEntry{
	Name: "EtaleOverlapLegs",
	Key:  "prop_db2451e4cdfcde81",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀t:A. " +
			"∀A₀ A₁:set(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"∀j:num.",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«site», S, p)",
			"j ≤ p",
		},
		Conclusion: "fst(snd(c, j)) ∈ S ∧ " +
			"«leg»(c, j) ∈ «site».morphisms ∧ " +
			"«leg»(c, j).source = overlap_source(«site», c) ∧ " +
			"«leg»(c, j).target = fst(snd(c, j)).source ∧ " +
			"fst(snd(c, j)).target = fst(snd(c, 0)).target ∧ " +
			"«leg»(c, j).map ∘ fst(snd(c, j)).map = «leg»(c, 0).map ∘ fst(snd(c, 0)).map",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		t *Expr[A],
		A0, A1 *Expr[Set[A]],
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c *Expr[etaleOverlap],
		j *Expr[Nat],
		tuple, bound Fact,
	) {
		zero := a.Ctx().Nat(0)
		parts := a.Conjuncts(
			a.Unfolded(tuple, cech_complex.OverlapTuplesDef),
			"the degree is p",
			"the entries up to p pair a member with a leg into its source, with one composite",
			"the entries past p are junk")
		member := a.TermAs[etaleArrow]("fst(snd(c, j))")
		leg := a.TermAs[etaleArrow]("«leg»(c, j)")
		first := a.TermAs[etaleArrow]("fst(snd(c, 0))")
		firstLeg := a.TermAs[etaleArrow]("«leg»(c, 0)")
		over := a.TermAs[etaleChart]("«leg»(c, 0).source")
		a.Show(
			"the site's source, target and composite read off the triples",
			By(
				bound,
				parts[1].At(j),
				parts[1].At(zero),
				nat_order.ZeroLessEq,
				EtaleCategoryOperations.At(F, t, A0, A1, leg, member, over),
				EtaleCategoryOperations.At(F, t, A0, A1, firstLeg, first, over),
				EtaleCategoryOperations.At(F, t, A0, A1, member, member, over),
				At(category.MorphismTripleData.Ext,
					a.TermAs[etaleArrow]("mk_morphism(«leg»(c, j).source, "+
						"    fst(snd(c, j)).target, "+
						"    «leg»(c, j).map ∘ fst(snd(c, j)).map)"),
					a.TermAs[etaleArrow]("mk_morphism(«leg»(c, 0).source, "+
						"    fst(snd(c, 0)).target, "+
						"    «leg»(c, 0).map ∘ fst(snd(c, 0)).map)")),
				cech_complex.OverlapSourceDef))
	}),
})}

// EtaleOverlapPullLegs — when a tuple c of common refinements of the étale site is the pullback of a tuple d along a morphism h, the two have the same members, and each leg of c starts where h does, ends where the leg of d ends and has the map of h after that of the leg of d.
var EtaleOverlapPullLegs = etaleOverlapPullLegsThm{family.Add(registry.ProofEntry{
	Name: "EtaleOverlapPullLegs",
	Key:  "prop_23afe6e19bdd3c0a",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀t:A. " +
			"∀A₀ A₁:set(A). " +
			"∀S:set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
			"∀p:num. " +
			"∀c d:prod(num, " +
			"        num → " +
			"        prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
			"            morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))). " +
			"∀h:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀j:num.",
		Hypotheses: []string{
			"c ∈ overlap_tuples(«site», S, p)",
			"d ∈ overlap_tuples(«site», S, p)",
			"c = overlap_pull(«site», d, h)",
			"j ≤ p",
		},
		Conclusion: "fst(snd(c, j)) = fst(snd(d, j)) ∧ " +
			"«leg»(c, j).source = h.source ∧ " +
			"«leg»(c, j).target = «leg»(d, j).target ∧ " +
			"«leg»(c, j).map = h.map ∘ «leg»(d, j).map",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		t *Expr[A],
		A0, A1 *Expr[Set[A]],
		S *Expr[Set[etaleArrow]],
		p *Expr[Nat],
		c, d *Expr[etaleOverlap],
		h *Expr[etaleArrow],
		j *Expr[Nat],
		cTuple, dTuple, pulled, bound Fact,
	) {
		C := a.TermAs[category.CategoryOps[etaleChart, etaleArrow]]("«site»")
		entries := a.Have(
			"pulling back keeps the members and follows each leg of d by h",
			"∀i:num. i ≤ p ⇒ fst(snd(c, i)) = fst(snd(d, i)) ∧ «leg»(c, i) = «site».compose(«leg»(d, i), h)",
			By(cTuple, dTuple, pulled, cech_complex.OverlapPullIff.At(C, S, p, c, d, h)))
		a.Show(
			"the composite of the leg of d and h, read by the operations of the site",
			By(
				bound,
				entries.At(j),
				EtaleCategoryOperations.At(
					F, t, A0, A1, h, a.TermAs[etaleArrow]("«leg»(d, j)"), a.TermAs[etaleChart]("h.source")),
				category.TripleSourceDef,
				category.TripleTargetDef,
				category.TripleMapDef))
	}),
})}
