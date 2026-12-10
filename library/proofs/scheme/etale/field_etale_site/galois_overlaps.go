// galois_overlaps.go — the overlaps of the cover of L by L': the
// component a tuple u of n automorphisms names is the tuple whose j-th leg
// is the automorphism of the j-th partial product of u. Every overlap
// tuple t is the pullback, along its first leg, of exactly one component:
// each leg differs from the first by an automorphism, and the successive
// quotients of those automorphisms name the component. The faces of a
// component are again components or their pullbacks: deleting entry i + 1
// gives the component of the i-th face of u, deleting entry 0 the pullback
// of the component of its tail along the first automorphism.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

type galoisTuple = Fun[Nat, Permutation[A]]

// galoisOverlapComponentEntries — the overlap tuple a sequence u of
// automorphisms names in degree n has length n, its j-th entry the inclusion of
// L with leg the arrow of the j-th partial product of u, and junk past n.
var galoisOverlapComponentEntries = galoisOverlapComponentEntriesThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapComponentEntries", Key: "prop_57c0cf6497abc82",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀L L':set(A). ∀n:num. ∀u:(num → permutation(A)).",
		Conclusion: "fst(«tuple»(u)) = n ∧ " +
			"(∀j:num. " +
			"    j ≤ n ⇒ " +
			"    «member»(«tuple»(u), j) = «iota» ∧ " +
			"    «leg»(«tuple»(u), j) = «automorphism»(«partial»(u, j))) ∧ " +
			"(∀j:num. n < j ⇒ snd(«tuple»(u), j) = junk)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "member", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    fst(snd(t, j))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
		},
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		u *Arrow[Nat, Permutation[A]],
	) {
		a.Show(
			"the active legs act by the partial products and the remaining entries are junk",
			Simp(Fwd(GaloisOverlapTupleDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			SplitConjAll(
				Case(
					"the first coordinate is n",
					Basic()),
				Case(
					"read the active pair",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						bound := b.Assume()
						products := b.Have(
							"restricting the permutation group has no effect on partial products",
							"group_tuple_product(permutation_group, u, j) = «partial»(u, j)",
							By(
								Normalized,
								field_automorphism.GaloisGroupDef.At(M, L, LPrime),
								At(
									group_cohomology.GroupTupleProductRestrict,
									b.TermAs[GroupOps[Permutation[A]]]("permutation_group"),
									b.TermAs[Set[Permutation[A]]]("field_automorphisms(M, L, L')"),
									u,
									j)))
						b.Show(
							"the active entry gives the inclusion and the partial product arrow",
							CondRewrite(),
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(Normalized, bound, products))
					})),
				Case(
					"read the inactive pair",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						outside := b.Assume()
						notActive := b.Have(
							"there is no active entry at this index",
							"¬(j ≤ n)",
							ByArith(outside))
						b.Show(
							"the conditional returns junk",
							CondRewrite(),
							By(notActive))
					}))))
	}),
})}

// galoisOverlapComponentSource — the overlap tuple a sequence of automorphisms
// names has common source L'.
var galoisOverlapComponentSource = galoisOverlapComponentSourceThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapComponentSource", Key: "prop_13efa1fa16cc9bf0",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_ops(A). ∀K L L':set(A). ∀n:num. ∀u:(num → permutation(A)).",
		Conclusion: "«W»(«tuple»(u)) = L'",
		Abbrev: Abbrev{
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "W", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    overlap_source(field_etale_site(M, K), t)"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
		},
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		u *Arrow[Nat, Permutation[A]],
	) {
		entries := a.Have(
			"the first leg is the arrow of the identity partial product",
			"«leg»(«tuple»(u), 0) = «automorphism»(«partial»(u, 0))",
			By(nat_order.ZeroLessEq, At(galoisOverlapComponentEntries, M, L, LPrime, n, u)))
		leg := a.TermAs[fieldEtaleArrow]("«automorphism»(«partial»(u, 0))")
		a.Show(
			"the first leg has source L'",
			Simp(Fwd(cech_complex.OverlapSourceDef)),
			entries.Rw(),
			By(
				At(FieldEtaleEndpoints, M, K, leg),
				At(
					fieldEtaleMorphismParts, LPrime, LPrime, a.TermAs[Fun[A, A]]("permutation_map(«partial»(u, 0))"))))
	}),
})}

// galoisOverlapComponentTuple — the tuple an n-tuple of members of Gal(L'/L)
// names is an overlap tuple of degree n of the cover of L by L'.
var galoisOverlapComponentTuple = galoisOverlapComponentTupleThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapComponentTuple", Key: "prop_9bcab02a9069a4bb",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀n:num. ∀u:(num → permutation(A)).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"u ∈ group_tuples(galois_group(M, L, L'), n)",
		},
		Conclusion: "«tuple»(u) ∈ overlap_tuples(field_etale_site(M, K), «cover», n)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "member", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    fst(snd(t, j))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		u *Arrow[Nat, Permutation[A]],
		lo, eo, le, groupTuple Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, L, L')")
		t := a.TermAs[fieldEtaleOverlap]("«tuple»(u)")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		gon := a.Have(
			"the Galois permutations form a group",
			"group_on(galois_group(M, L, L'))",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(L, LPrime)))
		partials := a.Have(
			"all active partial products belong to the Galois group",
			"∀j:num. j ≤ n ⇒ «partial»(u, j) ∈ galois_group(M, L, L').carrier",
			By(gon, groupTuple, At(group_cohomology.GroupTupleProductsIn, G, n, u)))
		entries := a.Have(
			"the tuple stores the partial products through its degree",
			"fst(«tuple»(u)) = n ∧ "+
				"(∀j:num. "+
				"    j ≤ n ⇒ "+
				"    «member»(«tuple»(u), j) = «iota» ∧ "+
				"    «leg»(«tuple»(u), j) = «automorphism»(«partial»(u, j))) ∧ "+
				"(∀j:num. n < j ⇒ snd(«tuple»(u), j) = junk)",
			By(At(galoisOverlapComponentEntries, M, L, LPrime, n, u)))
		parts := a.Conjuncts(
			entries,
			"degree",
			"active entries",
			"tail")
		inclusion := a.Have(
			"the inclusion arrow lies in the singleton cover and has source L'",
			"«iota» ∈ «cover» ∧ field_etale_site(M, K).source(«iota») = L'",
			BySets())
		endomorphisms := a.Have(
			"every active pair has an endomorphism over L' whose composite with the inclusion is the inclusion",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«member»(«tuple»(u), j) = «iota» ∧ " +
					"«leg»(«tuple»(u), j) ∈ field_etale_site(M, K).morphisms ∧ " +
					"field_etale_site(M, K).source(«leg»(«tuple»(u), j)) = L' ∧ " +
					"field_etale_site(M, K).target(«leg»(«tuple»(u), j)) = L' ∧ " +
					"field_etale_site(M, K).compose(«member»(«tuple»(u), j), «leg»(«tuple»(u), j)) = «iota»",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				p := b.TermAs[Permutation[A]]("«partial»(u, j)")
				groupMember := b.Have(
					"the current partial product belongs to the group",
					"«partial»(u, j) ∈ galois_group(M, L, L').carrier",
					By(bound, partials.At(j)))
				around := b.Have(
					"this product gives an endomorphism over L'",
					"«automorphism»(«partial»(u, j)) ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).source(«automorphism»(«partial»(u, j))) = L' ∧ "+
						"field_etale_site(M, K).target(«automorphism»(«partial»(u, j))) = L'",
					By(ambient, lo, eo, le, groupMember, At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, p)))
				composite := b.Have(
					"the partial product fixes the inclusion of L",
					"field_etale_site(M, K).compose(«iota», «automorphism»(«partial»(u, j))) = «iota»",
					By(ambient, lo, eo, le, groupMember, At(galoisInclusionAutomorphism, M, K, L, LPrime, p)))
				b.Show(
					"read these properties at the active member and leg",
					By(Normalized, bound, parts[1].At(j), around, composite))
			}))
		first := a.Have(
			"the first leg starts at L' and its composite is the inclusion",
			"field_etale_site(M, K).source(«leg»(«tuple»(u), 0)) = L' ∧ "+
				"field_etale_site(M, K).compose(«member»(«tuple»(u), 0), «leg»(«tuple»(u), 0)) = «iota»",
			By(nat_order.ZeroLessEq, endomorphisms.At(a.Ctx().Nat(0))))
		active := a.Have(
			"all active pairs satisfy the overlap conditions",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«member»(«tuple»(u), j) ∈ «cover» ∧ " +
					"«leg»(«tuple»(u), j) ∈ field_etale_site(M, K).morphisms ∧ " +
					"field_etale_site(M, K).target(«leg»(«tuple»(u), j)) = " +
					"field_etale_site(M, K).source(«member»(«tuple»(u), j)) ∧ " +
					"field_etale_site(M, K).source(«leg»(«tuple»(u), j)) = " +
					"field_etale_site(M, K).source(«leg»(«tuple»(u), 0)) ∧ " +
					"field_etale_site(M, K).compose(«member»(«tuple»(u), j), «leg»(«tuple»(u), j)) = " +
					"field_etale_site(M, K).compose(«member»(«tuple»(u), 0), «leg»(«tuple»(u), 0))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				data := b.Conjuncts(
					b.Have(
						"read the data at this active index",
						"«member»(«tuple»(u), j) = «iota» ∧ "+
							"«leg»(«tuple»(u), j) ∈ field_etale_site(M, K).morphisms ∧ "+
							"field_etale_site(M, K).source(«leg»(«tuple»(u), j)) = L' ∧ "+
							"field_etale_site(M, K).target(«leg»(«tuple»(u), j)) = L' ∧ "+
							"field_etale_site(M, K).compose(«member»(«tuple»(u), j), «leg»(«tuple»(u), j)) = «iota»",
						By(bound, endomorphisms.At(j))),
					"member",
					"arrow",
					"source",
					"target",
					"composition")
				inc := b.Conjuncts(
					inclusion,
					"inclusion membership",
					"inclusion source")
				start := b.Conjuncts(
					first,
					"first source",
					"first composition")
				b.Show(
					"both ends match and all composites are the inclusion",
					SplitConjAll(
						Case(
							"the cover member is the inclusion",
							By(data[0], inc[0])),
						Case(
							"the leg is an arrow",
							By(data[1])),
						Case(
							"the leg ends at the source of the inclusion",
							By(Normalized, data[0], data[3], inc[1])),
						Case(
							"all legs start at L'",
							By(Normalized, data[2], start[0])),
						Case(
							"all composites are the inclusion",
							By(data[4], start[1]))))

			}))
		a.Show(
			"these pairs with their junk tail form an overlap tuple",
			By(parts[0], active, parts[2], At(cech_complex.InOverlapTuples, C, cover, n, t)))
	}),
})}

// galoisOverlapSingletonLegs — every entry of an overlap tuple of the cover of
// L by L' is the inclusion of L, its leg an arrow from the common source into
// L' that agrees with the first leg after the inclusion.
var galoisOverlapSingletonLegs = galoisOverlapSingletonLegsThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapSingletonLegs", Key: "prop_8a8122319c43396d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). " +
			"∀K L L':set(A). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀j:num.",
		Hypotheses: []string{"t ∈ «tuples»", "j ≤ n"},
		Conclusion: "«member»(t, j) = «iota» ∧ " +
			"«leg»(t, j) ∈ field_etale_site(M, K).morphisms ∧ " +
			"«leg»(t, j).target = L' ∧ " +
			"«leg»(t, j).source = «W»(t) ∧ " +
			"field_etale_site(M, K).compose(«iota», «leg»(t, j)) = " +
			"field_etale_site(M, K).compose(«iota», «leg»(t, 0))",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "member", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    fst(snd(t, j))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "W", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    overlap_source(field_etale_site(M, K), t)"},
			{Name: "tuples", Text: "overlap_tuples(field_etale_site(M, K), «cover», n)"},
		},
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		t *Expr[fieldEtaleOverlap],
		j *Expr[Nat],
		tuple, bound Fact,
	) {
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		active := a.Have(
			"the two members belong to the singleton cover",
			"«member»(t, j) ∈ «cover» ∧ «member»(t, 0) ∈ «cover»",
			By(
				tuple,
				bound,
				nat_order.ZeroLessEq,
				At(fieldEtaleOverlapLegs, M, K, cover, n, t, j),
				At(fieldEtaleOverlapLegs, M, K, cover, n, t, a.Ctx().Nat(0))))
		members := a.Have(
			"both members are the inclusion",
			"«member»(t, j) = «iota» ∧ «member»(t, 0) = «iota»",
			BySets(active))
		iotaFrame := At(fieldEtaleMorphismParts, LPrime, L, a.TermAs[Fun[A, A]]("λx:A. x"))
		base := a.Conjuncts(
			members,
			"the j-th member",
			"the first member")
		legs := a.Conjuncts(
			a.Have(
				"read the active leg and its ends",
				"«leg»(t, j) ∈ field_etale_site(M, K).morphisms ∧ "+
					"«leg»(t, j).target = «member»(t, j).source ∧ "+
					"«leg»(t, j).source = «W»(t) ∧ "+
					"field_etale_site(M, K).compose(«member»(t, j), «leg»(t, j)) = "+
					"field_etale_site(M, K).compose(«member»(t, 0), «leg»(t, 0))",
				By(tuple, bound, At(fieldEtaleOverlapLegs, M, K, cover, n, t, j))),
			"the leg",
			"the target",
			"the source",
			"the composite")
		inc := a.Have(
			"the source of the inclusion is L'",
			"«iota».source = L'",
			By(iotaFrame))
		a.Show(
			"the two active legs go into L' and agree over L",
			SplitConjAll(
				Case(
					"the current member is the inclusion",
					By(base[0])),
				Case(
					"the current leg is a site morphism",
					By(legs[0])),
				Case(
					"the current leg ends at L'",
					By(Normalized, legs[1], base[0], inc)),
				Case(
					"the current leg starts at the tuple source",
					By(legs[2])),
				Case(
					"both legs agree over L",
					By(Normalized, legs[3], base[0], base[1]))))
	}),
})}

// galoisOverlapFactorExists — for L' Galois over L, every overlap tuple of
// degree n is the pullback along its first leg of the component an n-tuple of
// members of the Galois group names.
var galoisOverlapFactorExists = galoisOverlapFactorExistsThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapFactorExists", Key: "prop_5ab721738e900a06",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"galois_over(M, L, L')",
			"t ∈ «tuples»",
		},
		Conclusion: "∃u:(num → permutation(A)). " +
			"    u ∈ group_tuples(galois_group(M, L, L'), n) ∧ «factor»(t, «tuple»(u), «leg»(t, 0))",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "member", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    fst(snd(t, j))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "W", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    overlap_source(field_etale_site(M, K), t)"},
			{Name: "pull", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    overlap_pull(field_etale_site(M, K), t, k)"},
			{Name: "factor", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    k ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).source(k) = «W»(t) ∧ " +
				"    field_etale_site(M, K).target(k) = «W»(c) ∧ " +
				"    t = «pull»(c, k)"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
			{Name: "tuples", Text: "overlap_tuples(field_etale_site(M, K), «cover», n)"},
			{Name: "short", Text: "{j:num | j ≤ n}"},
			{Name: "compares", Text: "λj:num. λg:permutation(A). " +
				"    g ∈ galois_group(M, L, L').carrier ∧ " +
				"    «leg»(t, j) = field_etale_site(M, K).compose(«automorphism»(g), «leg»(t, 0)) ∧ " +
				"    (j = 0 ⇒ g = galois_group(M, L, L').one)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		t *Expr[fieldEtaleOverlap],
		lo, eo, le, galois, tuple Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, L, L')")
		f := a.TermAs[fieldEtaleArrow]("«leg»(t, 0)")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		gon := a.Have(
			"the automorphisms over L form a group",
			"group_on(galois_group(M, L, L'))",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(L, LPrime)))
		fData := a.Have(
			"the first leg goes from the tuple source to L'",
			"«leg»(t, 0) ∈ field_etale_site(M, K).morphisms ∧ "+
				"«leg»(t, 0).target = L' ∧ "+
				"«leg»(t, 0).source = «W»(t)",
			By(
				tuple,
				nat_order.ZeroLessEq,
				At(galoisOverlapSingletonLegs, M, K, L, LPrime, n, t, a.Ctx().Nat(0))))
		predicate := a.TermAs[Fun2[Nat, Permutation[A], Bool]]("«compares»")
		exists := a.Have(
			"each leg factors through the first by an automorphism, the first by the identity",
			"∀j:num. j ∈ «short» ⇒ ∃g:permutation(A). «compares»(j, g)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				bound := b.Have(
					"j is an active index",
					"j ≤ n",
					BySets(inside))
				b.Cases(b.Term("j = 0"))
				b.When(
					"the first leg factors through itself by the identity",
					func(c *Argument, zero Fact) {
						cat := c.Have(
							"the field site is a category",
							"category(field_etale_site(M, K))",
							By(FieldEtaleCategory.Read(ambient).At(K)))
						unit := c.Have(
							"the identity on L' is a left unit for the first leg",
							"field_etale_site(M, K).compose(field_etale_site(M, K).identity(L'), «leg»(t, 0)) = «leg»(t, 0)",
							By(Normalized, fData, At(FieldEtaleEndpoints, M, K, f), category.LeftUnit.Read(cat).AsFact().At(f)))
						identity := c.Have(
							"the group identity gives the category identity",
							"«automorphism»(galois_group(M, L, L').one) = field_etale_site(M, K).identity(L')",
							By(At(galoisCoverIdentityArrow, M, K, L, LPrime)))
						leg := c.Have(
							"the current leg is the first leg",
							"«leg»(t, j) = «leg»(t, 0)",
							zero.CongrArg(c.Term("λi:num. «leg»(t, i)")),
							Basic())
						c.Take(c.TermAs[Permutation[A]]("galois_group(M, L, L').one"))
						c.Show(
							"the identity of the group gives the left unit of the first leg",
							SplitConjAll(
								Case(
									"the group identity belongs to G",
									By(group.OneIn.Read(gon))),
								Case(
									"the identity factors the first leg",
									identity.Rw(),
									By(unit, leg)),
								Case(
									"the factor at zero is the identity",
									Basic())))
					})
				b.Otherwise(
					"another leg differs from the first by an automorphism",
					func(c *Argument, nonzero Fact) {
						g := c.TermAs[fieldEtaleArrow]("«leg»(t, j)")
						data := c.Have(
							"the current leg has the same ends and composite over L as the first",
							"«leg»(t, j) ∈ field_etale_site(M, K).morphisms ∧ "+
								"«leg»(t, j).target = L' ∧ "+
								"«leg»(t, j).source = «leg»(t, 0).source ∧ "+
								"field_etale_site(M, K).compose(«iota», «leg»(t, 0)) = "+
								"field_etale_site(M, K).compose(«iota», «leg»(t, j))",
							By(tuple, bound, fData, At(galoisOverlapSingletonLegs, M, K, L, LPrime, n, t, j)))
						automorphism, fact := c.ObtainAs[Permutation[A]](
							"choose its comparison automorphism",
							"∃g:permutation(A). "+
								"    g ∈ galois_group(M, L, L').carrier ∧ "+
								"    «leg»(t, j) = field_etale_site(M, K).compose(«automorphism»(g), «leg»(t, 0))",
							By(ambient, lo, eo, le, galois, fData, data, At(galoisCoverCompareLegs, M, K, L, LPrime, f, g)))
						c.Take(automorphism)
						c.Show(
							"the factorization meets the requirement at this index",
							By(nonzero, fact))
					})
			}))
		v, factors := a.ObtainAs[galoisTuple](
			"choose a sequence of comparison automorphisms",
			"∃v:(num → permutation(A)). ∀j:num. j ∈ «short» ⇒ «compares»(j, v(j))",
			By(exists, functions.ChooseOn.At(predicate, a.TermAs[Set[Nat]]("«short»"))))
		vZero := a.Have(
			"the sequence starts at the identity",
			"v(0) = galois_group(M, L, L').one",
			BySets(factors.At(a.Ctx().Nat(0)), nat_order.ZeroLessEq))
		vIn := a.Have(
			"the active comparison automorphisms belong to the group",
			"∀j:num. j ≤ n ⇒ v(j) ∈ galois_group(M, L, L').carrier",
			BySets(factors))
		u, pData := a.ObtainAs[galoisTuple](
			"take successive quotients of the comparisons",
			"∃u:(num → permutation(A)). "+
				"    u ∈ group_tuples(galois_group(M, L, L'), n) ∧ (∀j:num. j ≤ n ⇒ «partial»(u, j) = v(j))",
			By(gon, vZero, vIn, At(group_cohomology.GroupTupleSuccessiveQuotients, G, n, v)))
		c := a.TermAs[fieldEtaleOverlap]("«tuple»(u)")
		valid := a.Have(
			"the chosen component is an overlap tuple",
			"«tuple»(u) ∈ «tuples»",
			By(ambient, lo, eo, le, pData, At(galoisOverlapComponentTuple, M, K, L, LPrime, n, u)))
		entries := a.Have(
			"the component has the same members and its legs recover t along the first leg",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«member»(t, j) = «member»(«tuple»(u), j) ∧ " +
					"«leg»(t, j) = field_etale_site(M, K).compose(«leg»(«tuple»(u), j), «leg»(t, 0))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				member := b.Have(
					"the original tuple's member is the inclusion",
					"«member»(t, j) = «iota»",
					By(tuple, bound, At(galoisOverlapSingletonLegs, M, K, L, LPrime, n, t, j)))
				comp := b.Have(
					"the active component entry reads the prescribed comparison automorphism",
					"«member»(«tuple»(u), j) = «iota» ∧ «leg»(«tuple»(u), j) = «automorphism»(v(j))",
					By(bound, pData, At(galoisOverlapComponentEntries, M, L, LPrime, n, u)))
				inside := b.Have(
					"the selected index lies in the domain of the comparison sequence",
					"j ∈ {j:num | j ≤ n}",
					BySets(bound))
				factorization := b.Have(
					"the leg factors through the first leg with its selected automorphism",
					"«leg»(t, j) = field_etale_site(M, K).compose(«automorphism»(v(j)), «leg»(t, 0))",
					By(inside, factors.At(j)))
				data := b.Conjuncts(
					comp,
					"member of the component",
					"leg of the component")
				equality := b.Have(
					"both arrows have the same composite with the first leg",
					"field_etale_site(M, K).compose(«leg»(«tuple»(u), j), «leg»(t, 0)) = "+
						"field_etale_site(M, K).compose(«automorphism»(v(j)), «leg»(t, 0))",
					data[1].CongrArg(
						b.Term("λg:morphism_triple(set(A), A → A). field_etale_site(M, K).compose(g, «leg»(t, 0))")),
					Basic())
				b.Show(
					"the two entries agree after composition with the first leg",
					SplitConj(
						Case(
							"both members are the inclusion",
							By(member, data[0])),
						Case(
							"the two legs agree",
							By(factorization, equality))))
			}))
		pull := a.Have(
			"t is the pullback of its component along the first leg",
			"t = «pull»(«tuple»(u), «leg»(t, 0))",
			By(tuple, valid, entries, At(cech_complex.OverlapPullIff, C, cover, n, t, c, f)))
		a.Take(u)
		a.Show(
			"the first leg factors t through the selected component",
			By(
				Normalized,
				pData,
				pull,
				fData,
				At(FieldEtaleEndpoints, M, K, f),
				At(galoisOverlapComponentSource, M, K, L, LPrime, n, u)))
	}),
})}

// galoisOverlapFirstFactor — an arrow along which an overlap tuple is the
// pullback of a component is its first leg.
var galoisOverlapFirstFactor = galoisOverlapFirstFactorThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapFirstFactor", Key: "prop_db026c2b71aa3567",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀u:(num → permutation(A)). " +
			"∀k:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"t ∈ «tuples»",
			"u ∈ group_tuples(galois_group(M, L, L'), n)",
			"«factor»(t, «tuple»(u), k)",
		},
		Conclusion: "k = «leg»(t, 0)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "W", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    overlap_source(field_etale_site(M, K), t)"},
			{Name: "pull", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    overlap_pull(field_etale_site(M, K), t, k)"},
			{Name: "factor", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    k ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).source(k) = «W»(t) ∧ " +
				"    field_etale_site(M, K).target(k) = «W»(c) ∧ " +
				"    t = «pull»(c, k)"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
			{Name: "tuples", Text: "overlap_tuples(field_etale_site(M, K), «cover», n)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		t *Expr[fieldEtaleOverlap],
		u *Arrow[Nat, Permutation[A]],
		k *Expr[fieldEtaleArrow],
		lo, eo, le, tuple, uTuple, factor Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		c := a.TermAs[fieldEtaleOverlap]("«tuple»(u)")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		cat := a.Have(
			"the field site is a category",
			"category(field_etale_site(M, K))",
			By(FieldEtaleCategory.Read(ambient).At(K)))
		component := a.Have(
			"the component is an overlap tuple",
			"«tuple»(u) ∈ «tuples»",
			By(ambient, lo, eo, le, uTuple, At(galoisOverlapComponentTuple, M, K, L, LPrime, n, u)))
		source := a.Have(
			"the component is over L'",
			"«W»(«tuple»(u)) = L'",
			By(At(galoisOverlapComponentSource, M, K, L, LPrime, n, u)))
		zeroProduct := a.Have(
			"the empty partial product is the group identity",
			"«partial»(u, 0) = galois_group(M, L, L').one",
			Simp(Fwd(group_cohomology.GroupTupleProductDef)),
			Basic())
		initial := a.Have(
			"the zeroth leg of the component is the identity on L'",
			"«leg»(«tuple»(u), 0) = field_etale_site(M, K).identity(L')",
			By(
				nat_order.ZeroLessEq,
				zeroProduct,
				At(galoisCoverIdentityArrow, M, K, L, LPrime),
				At(galoisOverlapComponentEntries, M, L, LPrime, n, u)))
		pulled := a.Have(
			"the zeroth leg of t is the zeroth leg of the component composed with k",
			"«leg»(t, 0) = field_etale_site(M, K).compose(«leg»(«tuple»(u), 0), k)",
			By(
				tuple,
				component,
				factor,
				nat_order.ZeroLessEq,
				At(cech_complex.OverlapPullIff, C, cover, n, t, c, k)))
		unit := a.Have(
			"the identity at the target of k leaves k fixed",
			"field_etale_site(M, K).compose(field_etale_site(M, K).identity(L'), k) = k",
			By(factor, source, category.LeftUnit.Read(cat).AsFact().At(k)))
		first := a.Have(
			"the first leg equals the composite with the identity on L'",
			"«leg»(t, 0) = field_etale_site(M, K).compose(field_etale_site(M, K).identity(L'), k)",
			By(Normalized, initial, pulled))
		a.Show(
			"precomposing the identity yields the factor arrow",
			By(Normalized, first, unit))
	}),
})}

// galoisOverlapFactorUnique — an overlap tuple is the pullback of at most one
// component, along at most one arrow.
var galoisOverlapFactorUnique = galoisOverlapFactorUniqueThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapFactorUnique", Key: "prop_4fb365dbe6addd11",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀u v:(num → permutation(A)). " +
			"∀k l:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"t ∈ «tuples»",
			"u ∈ group_tuples(galois_group(M, L, L'), n)",
			"v ∈ group_tuples(galois_group(M, L, L'), n)",
			"«factor»(t, «tuple»(u), k)",
			"«factor»(t, «tuple»(v), l)",
		},
		Conclusion: "u = v ∧ k = l",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "W", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    overlap_source(field_etale_site(M, K), t)"},
			{Name: "pull", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    overlap_pull(field_etale_site(M, K), t, k)"},
			{Name: "factor", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    k ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).source(k) = «W»(t) ∧ " +
				"    field_etale_site(M, K).target(k) = «W»(c) ∧ " +
				"    t = «pull»(c, k)"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
			{Name: "tuples", Text: "overlap_tuples(field_etale_site(M, K), «cover», n)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		t *Expr[fieldEtaleOverlap],
		u, v *Arrow[Nat, Permutation[A]],
		k, l *Expr[fieldEtaleArrow],
		lo, eo, le, tuple, uTuple, vTuple, ku, lv Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, L, L')")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		c := a.TermAs[fieldEtaleOverlap]("«tuple»(u)")
		d := a.TermAs[fieldEtaleOverlap]("«tuple»(v)")
		gon := a.Have(
			"the Galois group satisfies the group axioms",
			"group_on(galois_group(M, L, L'))",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(L, LPrime)))
		arrows := a.Have(
			"both factor arrows equal the zeroth leg of t",
			"k = l",
			By(
				Normalized,
				ambient,
				lo,
				eo,
				le,
				tuple,
				uTuple,
				vTuple,
				ku,
				lv,
				At(galoisOverlapFirstFactor, M, K, L, LPrime, n, t, u, k),
				At(galoisOverlapFirstFactor, M, K, L, LPrime, n, t, v, l)))
		kTarget := a.Have(
			"the first factor lands at L'",
			"k.target = L'",
			By(
				Normalized,
				ku,
				At(galoisOverlapComponentSource, M, K, L, LPrime, n, u),
				At(FieldEtaleEndpoints, M, K, k)))
		cTuple := a.Have(
			"the first component is a tuple",
			"«tuple»(u) ∈ «tuples»",
			By(ambient, lo, eo, le, uTuple, At(galoisOverlapComponentTuple, M, K, L, LPrime, n, u)))
		dTuple := a.Have(
			"the second component is a tuple",
			"«tuple»(v) ∈ «tuples»",
			By(ambient, lo, eo, le, vTuple, At(galoisOverlapComponentTuple, M, K, L, LPrime, n, v)))
		up := a.Have(
			"active partial products of u are in the group",
			"∀j:num. j ≤ n ⇒ «partial»(u, j) ∈ galois_group(M, L, L').carrier",
			By(gon, uTuple, At(group_cohomology.GroupTupleProductsIn, G, n, u)))
		vp := a.Have(
			"active partial products of v are in the group",
			"∀j:num. j ≤ n ⇒ «partial»(v, j) ∈ galois_group(M, L, L').carrier",
			By(gon, vTuple, At(group_cohomology.GroupTupleProductsIn, G, n, v)))
		same := a.Have(
			"all partial products are the same",
			"∀j:num. j ≤ n ⇒ «partial»(u, j) = «partial»(v, j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				p := b.TermAs[Permutation[A]]("«partial»(u, j)")
				q := b.TermAs[Permutation[A]]("«partial»(v, j)")
				f := b.TermAs[fieldEtaleArrow]("«automorphism»(«partial»(u, j))")
				g := b.TermAs[fieldEtaleArrow]("«automorphism»(«partial»(v, j))")
				cLeg := b.Have(
					"the first component leg acts by its partial product",
					"«leg»(«tuple»(u), j) = «automorphism»(«partial»(u, j))",
					By(bound, At(galoisOverlapComponentEntries, M, L, LPrime, n, u)))
				dLeg := b.Have(
					"the second component leg acts by its partial product",
					"«leg»(«tuple»(v), j) = «automorphism»(«partial»(v, j))",
					By(bound, At(galoisOverlapComponentEntries, M, L, LPrime, n, v)))
				fromC := b.Have(
					"the t leg factors through the first component leg",
					"«leg»(t, j) = field_etale_site(M, K).compose(«leg»(«tuple»(u), j), k)",
					By(tuple, cTuple, ku, bound, At(cech_complex.OverlapPullIff, C, cover, n, t, c, k)))
				fromD := b.Have(
					"the t leg factors through the second component leg",
					"«leg»(t, j) = field_etale_site(M, K).compose(«leg»(«tuple»(v), j), l)",
					By(tuple, dTuple, lv, bound, At(cech_complex.OverlapPullIff, C, cover, n, t, d, l)))
				composites := b.Have(
					"the two component arrows agree after the common factor arrow",
					"field_etale_site(M, K).compose(«automorphism»(«partial»(u, j)), k) = "+
						"field_etale_site(M, K).compose(«automorphism»(«partial»(v, j)), k)",
					By(Normalized, cLeg, dLeg, fromC, fromD, arrows))
				fData := b.Have(
					"the first arrow is an endomorphism of L'",
					"«automorphism»(«partial»(u, j)) ∈ field_etale_site(M, K).morphisms ∧ "+
						"«automorphism»(«partial»(u, j)).source = L' ∧ "+
						"«automorphism»(«partial»(u, j)).target = L'",
					By(
						ambient,
						lo,
						eo,
						le,
						bound,
						up.At(j),
						At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, p),
						At(FieldEtaleEndpoints, M, K, f)))
				gData := b.Have(
					"the second arrow is an endomorphism of L'",
					"«automorphism»(«partial»(v, j)) ∈ field_etale_site(M, K).morphisms ∧ "+
						"«automorphism»(«partial»(v, j)).source = L' ∧ "+
						"«automorphism»(«partial»(v, j)).target = L'",
					By(
						ambient,
						lo,
						eo,
						le,
						bound,
						vp.At(j),
						At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, q),
						At(FieldEtaleEndpoints, M, K, g)))
				canceled := b.Have(
					"canceling the factor arrow identifies the two endomorphisms",
					"«automorphism»(«partial»(u, j)) = «automorphism»(«partial»(v, j))",
					By(ambient, ku, kTarget, fData, gData, composites, At(fieldEtaleArrowEpimorphism, M, K, f, g, k)))
				b.Show(
					"the automorphism is determined by its arrow",
					By(
						ambient,
						lo,
						eo,
						le,
						bound,
						up.At(j),
						vp.At(j),
						canceled,
						At(galoisCoverAutomorphismArrowInjective, M, K, L, LPrime, p, q)))
			}))
		a.Show(
			"the partial products recover the original tuple and the first leg gives the factor",
			By(
				gon,
				uTuple,
				vTuple,
				same,
				arrows,
				At(group_cohomology.GroupTuplesDeterminedByProducts, G, n, u, v)))
	}),
})}

// galoisOverlapComponentInjective — distinct n-tuples of members of the Galois
// group name distinct overlap tuples.
var galoisOverlapComponentInjective = galoisOverlapComponentInjectiveThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapComponentInjective", Key: "prop_b4b58f0ccdeeb86c",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀n:num.",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
		},
		Conclusion: "injective_on(group_tuples(galois_group(M, L, L'), n), «tuple»)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "W", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    overlap_source(field_etale_site(M, K), t)"},
			{Name: "pull", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    overlap_pull(field_etale_site(M, K), t, k)"},
			{Name: "factor", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    k ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).source(k) = «W»(t) ∧ " +
				"    field_etale_site(M, K).target(k) = «W»(c) ∧ " +
				"    t = «pull»(c, k)"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "tuples", Text: "overlap_tuples(field_etale_site(M, K), «cover», n)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		lo, eo, le Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		a.Show(
			"identity factorizations identify any two parameters of one component",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				u := b.FixAs[galoisTuple]("u")
				v := b.FixAs[galoisTuple]("v")
				both := b.Conjuncts(
					b.Assume(),
					"first group tuple",
					"second group tuple",
					"same component")
				c := b.TermAs[fieldEtaleOverlap]("«tuple»(u)")
				id := b.TermAs[fieldEtaleArrow]("field_etale_site(M, K).identity(«W»(«tuple»(u)))")
				valid := b.Have(
					"the component is an overlap tuple",
					"«tuple»(u) ∈ «tuples»",
					By(ambient, lo, eo, le, both[0], At(galoisOverlapComponentTuple, M, K, L, LPrime, n, u)))
				cat := b.Have(
					"the field site is a category",
					"category(field_etale_site(M, K))",
					By(FieldEtaleCategory.Read(ambient).At(K)))
				left := b.Have(
					"the identity on the component gives its factorization through itself",
					"«factor»(«tuple»(u), «tuple»(u), field_etale_site(M, K).identity(«W»(«tuple»(u))))",
					By(
						cat,
						valid,
						At(cech_complex.OverlapSourceObject, C, cover, n, c),
						category.IdentityMorphism.Read(cat).AsFact().At(b.TermAs[Set[A]]("«W»(«tuple»(u))")),
						At(cech_complex.OverlapPullIdentity, C, cover, n, c)))
				right := b.Have(
					"the identity is also a factorization through the equal second component",
					"«factor»(«tuple»(u), «tuple»(v), field_etale_site(M, K).identity(«W»(«tuple»(u))))",
					By(both[2], left))
				b.Show(
					"uniqueness of the factorization identifies the tuple parameters",
					By(
						ambient,
						lo,
						eo,
						le,
						valid,
						both[0],
						both[1],
						left,
						right,
						At(galoisOverlapFactorUnique, M, K, L, LPrime, n, c, u, v, id, id)))
			}))
	}),
})}

// galoisCoverOverlapDecomposition — for L' Galois over L, the overlap tuples of
// degree n of the cover of L by L' decompose into the components the n-tuples
// of members of the Galois group name.
var galoisCoverOverlapDecomposition = galoisCoverOverlapDecompositionThm{family.Add(registry.ProofEntry{
	Name: "galoisCoverOverlapDecomposition", Key: "prop_669c97b6275c2732",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀n:num.",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"galois_over(M, L, L')",
		},
		Conclusion: "overlap_decomposition(field_etale_site(M, K), «cover», n, «components»(n))",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "W", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"    overlap_source(field_etale_site(M, K), t)"},
			{Name: "pull", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    overlap_pull(field_etale_site(M, K), t, k)"},
			{Name: "factor", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    k ∈ field_etale_site(M, K).morphisms ∧ " +
				"    field_etale_site(M, K).source(k) = «W»(t) ∧ " +
				"    field_etale_site(M, K).target(k) = «W»(c) ∧ " +
				"    t = «pull»(c, k)"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "tuples", Text: "overlap_tuples(field_etale_site(M, K), «cover», n)"},
			{Name: "components", Text: "λn:num. " +
				"    {galois_overlap_tuple(L, L', n, u):prod(num, " +
				"            num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) | " +
				"        u:(num → permutation(A)) | " +
				"        u ∈ group_tuples(galois_group(M, L, L'), n)}"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		lo, eo, le, galois Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		components := a.Have(
			"each Galois component is an overlap tuple",
			"∀u:(num → permutation(A)). u ∈ group_tuples(galois_group(M, L, L'), n) ⇒ «tuple»(u) ∈ «tuples»",
			By(ambient, lo, eo, le, At(galoisOverlapComponentTuple, M, K, L, LPrime, n)))
		a.Show(
			"the Galois components give the unique factorizations of overlap tuples",
			Simp(Fwd(cech_complex.OverlapDecompositionDef)),
			SplitConj(
				Case(
					"the components belong to the degree",
					BySets(components)),
				Case(
					"every tuple has one component and one factor arrow",
					Derive(func(b *Argument) {
						t := b.FixAs[fieldEtaleOverlap]("t")
						tuple := b.Assume()
						u, factor := b.ObtainAs[galoisTuple](
							"use the factorization through the zeroth leg",
							"∃u:(num → permutation(A)). "+
								"    u ∈ group_tuples(galois_group(M, L, L'), n) ∧ «factor»(t, «tuple»(u), «leg»(t, 0))",
							By(ambient, lo, eo, le, galois, tuple, At(galoisOverlapFactorExists, M, K, L, LPrime, n, t)))
						first := b.TermAs[fieldEtaleArrow]("«leg»(t, 0)")
						selected := b.Have(
							"the selected group tuple names a member of the component family",
							"«tuple»(u) ∈ «components»(n)",
							BySets(factor))
						b.Take(b.TermAs[fieldEtaleOverlap]("«tuple»(u)"))
						b.Take(first)
						unique := b.Have(
							"another factorization determines the same component and arrow",
							Statement{
								Binders: "∀d:prod(num, " +
									"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
									"∀l:morphism_triple(set(A), A → A).",
								Hypotheses: []string{
									"d ∈ «components»(n)",
									"«factor»(t, d, l)",
								},
								Conclusion: "d = «tuple»(u) ∧ l = «leg»(t, 0)",
							},
							Derive(func(c *Argument) {
								c.FixAs[fieldEtaleOverlap]("d")
								l := c.FixAs[fieldEtaleArrow]("l")
								other := c.Assume()
								v, named := c.ObtainAs[galoisTuple](
									"write the other component as a Galois tuple",
									"∃v:(num → permutation(A)). v ∈ group_tuples(galois_group(M, L, L'), n) ∧ d = «tuple»(v)",
									BySets(other))
								eq := c.Have(
									"both tuple parameters and factor arrows agree",
									"u = v ∧ «leg»(t, 0) = l",
									By(
										ambient,
										lo,
										eo,
										le,
										tuple,
										factor,
										other,
										named,
										At(galoisOverlapFactorUnique, M, K, L, LPrime, n, t, u, v, first, l)))
								c.Show(
									"therefore the components and arrows coincide",
									By(Normalized, eq, named))
							}))
						b.Show(
							"the selected component and first leg give the required factorization",
							By(factor, selected, unique))
					}))))
	}),
})}

// galoisOverlapDeleteEntries — deleting entry d from the component of an (n +
// 1)-tuple u leaves the tuple whose j-th entry is the inclusion of L with the
// arrow of the partial product of u at j below d and at j + 1 from d on.
var galoisOverlapDeleteEntries = galoisOverlapDeleteEntriesThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapDeleteEntries", Key: "prop_d58e4064b23c99d0",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀L L':set(A). ∀n d:num. ∀u:(num → permutation(A)).",
		Conclusion: "fst(«del»(u, d)) = n ∧ " +
			"(∀j:num. " +
			"    j ≤ n ⇒ " +
			"    snd(«del»(u, d), j) = («iota», «automorphism»(«partial»(u, COND(j < d, j, j + 1))))) ∧ " +
			"(∀j:num. n < j ⇒ snd(«del»(u, d), j) = junk)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "member", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    fst(snd(t, j))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
			{Name: "upper", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n + 1, u)"},
			{Name: "del", Text: "λu:(num → permutation(A)). λd:num. overlap_delete(«upper»(u), d)"},
		},
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		L, LPrime *Expr[Set[A]],
		n, d *Expr[Nat],
		u *Arrow[Nat, Permutation[A]],
	) {
		data := a.Conjuncts(
			a.Have(
				"the original tuple records its degree and partial products",
				"fst(«upper»(u)) = n + 1 ∧ "+
					"(∀j:num. "+
					"    j ≤ n + 1 ⇒ "+
					"    «member»(«upper»(u), j) = «iota» ∧ «leg»(«upper»(u), j) = «automorphism»(«partial»(u, j)))",
				By(At(galoisOverlapComponentEntries, M, L, LPrime, a.TermAs[Nat]("n + 1"), u))),
			"the original degree",
			"the original entries")
		a.Show(
			"skip the deleted entry and truncate the tail",
			SplitConjAll(
				Case(
					"the degree goes down by one",
					Simp(Fwd(cech_complex.OverlapDeleteDef), Fwd(pairs.Fst)),
					data[0].Rw(),
					ByArith()),
				Case(
					"the surviving entries read the corresponding partial products",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						bound := b.Assume()
						idx := b.TermAs[Nat]("COND(j < d, j, j + 1)")
						in := b.Have(
							"both possible original entries are active",
							"COND(j < d, j, j + 1) ≤ n + 1",
							ByArith(bound))
						pair := b.Have(
							"the original pair consists of the inclusion and the appropriate arrow",
							"snd(«upper»(u), COND(j < d, j, j + 1)) = "+
								"(«iota», «automorphism»(«partial»(u, COND(j < d, j, j + 1))))",
							By(
								in,
								data[1].At(idx),
								pairs.PairEta.At(b.TermAs[fieldEtaleLegs]("snd(«upper»(u), COND(j < d, j, j + 1))"))))
						b.Show(
							"the deletion reads this pair",
							Simp(
								Fwd(cech_complex.OverlapDeleteDef),
								Fwd(carrier.TupleTakeDef),
								Fwd(carrier.TupleDeleteDef),
								Fwd(pairs.Snd)),
							data[0].Rw(),
							CondRewrite(),
							ByArith(bound, pair))
					})),
				Case(
					"the remaining entries are junk",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						off := b.Assume()
						b.Show(
							"the deletion pads entries past the new degree",
							Simp(
								Fwd(cech_complex.OverlapDeleteDef),
								Fwd(carrier.TupleTakeDef),
								Fwd(carrier.TupleDeleteDef),
								Fwd(pairs.Snd)),
							data[0].Rw(),
							CondRewrite(),
							ByArith(off))
					}))))
	}),
})}

// galoisOverlapMultiplicationFace — deleting entry i + 1 from the component of
// an (n + 1)-tuple u gives the component of the i-th face of u.
var galoisOverlapMultiplicationFace = galoisOverlapMultiplicationFaceThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapMultiplicationFace", Key: "prop_4c4284008316334a",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀L L':set(A). ∀n i:num. ∀u:(num → permutation(A)).",
		Hypotheses: []string{"u ∈ group_tuples(galois_group(M, L, L'), n + 1)", "i ≤ n"},
		Conclusion: "«del»(u, i + 1) = «tuple»(«face»(u, i))",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "member", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    fst(snd(t, j))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
			{Name: "upper", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n + 1, u)"},
			{Name: "del", Text: "λu:(num → permutation(A)). λd:num. overlap_delete(«upper»(u), d)"},
			{Name: "face", Text: "λu:(num → permutation(A)). λi:num. " +
				"    group_tuple_face(galois_group(M, L, L'), n, i, u)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		L, LPrime *Expr[Set[A]],
		n, i *Expr[Nat],
		u *Arrow[Nat, Permutation[A]],
		tuple, index Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		G := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, L, L')")
		face := a.TermAs[Fun[Nat, Permutation[A]]]("«face»(u, i)")
		shortened := a.TermAs[fieldEtaleOverlap]("«del»(u, i + 1)")
		component := a.TermAs[fieldEtaleOverlap]("«tuple»(«face»(u, i))")
		gon := a.Have(
			"the Galois group is a group",
			"group_on(galois_group(M, L, L'))",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(L, LPrime)))
		deleted := a.Conjuncts(
			a.Have(
				"the deleted tuple reads its surviving entries",
				"fst(«del»(u, i + 1)) = n ∧ "+
					"(∀j:num. "+
					"    j ≤ n ⇒ "+
					"    snd(«del»(u, i + 1), j) = "+
					"    («iota», «automorphism»(«partial»(u, COND(j < i + 1, j, j + 1))))) ∧ "+
					"(∀j:num. n < j ⇒ snd(«del»(u, i + 1), j) = junk)",
				By(At(galoisOverlapDeleteEntries, M, L, LPrime, n, a.TermAs[Nat]("i + 1"), u))),
			"degree",
			"active pairs",
			"tail")
		componentData := a.Conjuncts(
			a.Have(
				"the component of the face reads its partial products",
				"fst(«tuple»(«face»(u, i))) = n ∧ "+
					"(∀j:num. "+
					"    j ≤ n ⇒ "+
					"    «member»(«tuple»(«face»(u, i)), j) = «iota» ∧ "+
					"    «leg»(«tuple»(«face»(u, i)), j) = «automorphism»(«partial»(«face»(u, i), j))) ∧ "+
					"(∀j:num. n < j ⇒ snd(«tuple»(«face»(u, i)), j) = junk)",
				By(At(galoisOverlapComponentEntries, M, L, LPrime, n, face))),
			"degree",
			"active pairs",
			"tail")
		prod := a.Have(
			"merging a pair skips precisely one partial product",
			"∀j:num. j ≤ n ⇒ «partial»(«face»(u, i), j) = «partial»(u, COND(j ≤ i, j, j + 1))",
			By(gon, tuple, index, At(group_cohomology.GroupTupleFaceProducts, G, n, i, u)))
		entries := a.Have(
			"the two coordinate functions agree",
			"snd(«del»(u, i + 1)) = snd(«tuple»(«face»(u, i)))",
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("j ≤ n"))
				b.When(
					"an active entry reads the same partial product",
					func(c *Argument, in Fact) {
						idx := c.Have(
							"both skip tests are equivalent",
							"COND(j < i + 1, j, j + 1) = COND(j ≤ i, j, j + 1)",
							ByArith())
						c.Show(
							"the inclusion and leg agree at this entry",
							By(
								in,
								idx,
								deleted[1].At(j),
								componentData[1].At(j),
								prod.At(j),
								pairs.PairEta.At(c.TermAs[fieldEtaleLegs]("snd(«tuple»(«face»(u, i)), j)"))))
					})
				b.Otherwise(
					"a padded entry is junk",
					func(c *Argument, notIn Fact) {
						c.Show(
							"both entries are junk",
							By(notIn, nat_order.NotLessEq, deleted[2].At(j), componentData[2].At(j)))
					})
			}))
		a.Show(
			"both tuples have the same degree and entries",
			By(deleted[0], componentData[0], entries, pairs.PairEta.At(shortened), pairs.PairEta.At(component)))
	}),
})}

// galoisOverlapHeadFace — deleting entry 0 from the component of an (n +
// 1)-tuple u gives the pullback of the component of its tail along the arrow of
// u(0).
var galoisOverlapHeadFace = galoisOverlapHeadFaceThm{family.Add(registry.ProofEntry{
	Name: "galoisOverlapHeadFace", Key: "prop_e1c449c21b300c91",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀n:num. ∀u:(num → permutation(A)).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"u ∈ group_tuples(galois_group(M, L, L'), n + 1)",
		},
		Conclusion: "«del»(u, 0) = «pull»(«tuple»(tuple_drop(1, u)), «automorphism»(u(0)))",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "cover", Text: "{«iota»}"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "member", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    fst(snd(t, j))"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "pull", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    overlap_pull(field_etale_site(M, K), t, k)"},
			{Name: "tuple", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n, u)"},
			{Name: "partial", Text: "λu:(num → permutation(A)). λj:num. " +
				"    group_tuple_product(galois_group(M, L, L'), u, j)"},
			{Name: "tuples", Text: "overlap_tuples(field_etale_site(M, K), «cover», n)"},
			{Name: "upper", Text: "λu:(num → permutation(A)). galois_overlap_tuple(L, L', n + 1, u)"},
			{Name: "del", Text: "λu:(num → permutation(A)). λd:num. overlap_delete(«upper»(u), d)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		n *Expr[Nat],
		u *Arrow[Nat, Permutation[A]],
		lo, eo, le, tuple Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, L, L')")
		cover := a.TermAs[Set[fieldEtaleArrow]]("«cover»")
		tail := a.TermAs[Fun[Nat, Permutation[A]]]("tuple_drop(1, u)")
		high := a.TermAs[fieldEtaleOverlap]("«upper»(u)")
		shortened := a.TermAs[fieldEtaleOverlap]("«del»(u, 0)")
		component := a.TermAs[fieldEtaleOverlap]("«tuple»(tuple_drop(1, u))")
		head := a.TermAs[fieldEtaleArrow]("«automorphism»(u(0))")
		zero := a.Ctx().Nat(0)
		next := a.TermAs[Nat]("n + 1")
		gon := a.Have(
			"the Galois group is a group",
			"group_on(galois_group(M, L, L'))",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(L, LPrime)))
		parts := a.Conjuncts(
			a.Have(
				"the head is in the group and the tail is a tuple",
				"u(0) ∈ galois_group(M, L, L').carrier ∧ "+
					"tuple_drop(1, u) ∈ group_tuples(galois_group(M, L, L'), n)",
				By(tuple, At(group_cohomology.GroupTupleHeadTail, G, n, u))),
			"the head",
			"the tail")
		highOK := a.Have(
			"the original component is a tuple",
			"«upper»(u) ∈ overlap_tuples(field_etale_site(M, K), «cover», n + 1)",
			By(ambient, lo, eo, le, tuple, At(galoisOverlapComponentTuple, M, K, L, LPrime, next, u)))
		deletedOK := a.Have(
			"the deletion is an overlap tuple in degree n",
			"«del»(u, 0) ∈ «tuples»",
			By(highOK, At(cech_complex.OverlapFaceTuple, C, cover, n, zero, high)))
		tailOK := a.Have(
			"the tail component is an overlap tuple in degree n",
			"«tuple»(tuple_drop(1, u)) ∈ «tuples»",
			By(ambient, lo, eo, le, parts[1], At(galoisOverlapComponentTuple, M, K, L, LPrime, n, tail)))
		deleted := a.Have(
			"the deletion reads the entries starting at index one",
			"∀j:num. j ≤ n ⇒ snd(«del»(u, 0), j) = («iota», «automorphism»(«partial»(u, j + 1)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				bound := b.Assume()
				read := b.Have(
					"skip the zeroth entry in the original tuple",
					"snd(«del»(u, 0), j) = («iota», «automorphism»(«partial»(u, COND(j < 0, j, j + 1))))",
					By(bound, At(galoisOverlapDeleteEntries, M, L, LPrime, n, zero, u)))
				index := b.Have(
					"every remaining index is shifted",
					"COND(j < 0, j, j + 1) = j + 1",
					ByArith())
				b.Show(
					"read the shifted product",
					By(read, index))
			}))
		tailEntries := a.Have(
			"the tail component reads the tail partial products",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«member»(«tuple»(tuple_drop(1, u)), j) = «iota» ∧ " +
					"«leg»(«tuple»(tuple_drop(1, u)), j) = «automorphism»(«partial»(tuple_drop(1, u), j))",
			},
			By(At(galoisOverlapComponentEntries, M, L, LPrime, n, tail)))
		products := a.Have(
			"the head multiplies each tail prefix to the corresponding original prefix",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«partial»(u, j + 1) = " +
					"galois_group(M, L, L').mul(u(0), «partial»(tuple_drop(1, u), j))",
			},
			By(gon, tuple, At(group_cohomology.GroupTupleTailProducts, G, n, u)))
		tailProducts := a.Have(
			"the active partial products of the tail are in the group",
			"∀j:num. j ≤ n ⇒ «partial»(tuple_drop(1, u), j) ∈ galois_group(M, L, L').carrier",
			By(gon, parts[1], At(group_cohomology.GroupTupleProductsIn, G, n, tail)))
		entries := a.Have(
			"the deletion agrees with the tail component precomposed with the head arrow",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«member»(«del»(u, 0), j) = «member»(«tuple»(tuple_drop(1, u)), j) ∧ " +
					"«leg»(«del»(u, 0), j) = " +
					"field_etale_site(M, K).compose(«leg»(«tuple»(tuple_drop(1, u)), j), «automorphism»(u(0)))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				prod := b.TermAs[Permutation[A]]("«partial»(tuple_drop(1, u), j)")
				comp := b.Have(
					"the composite gives the head times the tail product",
					"«automorphism»(«partial»(u, j + 1)) = "+
						"field_etale_site(M, K).compose(«automorphism»(«partial»(tuple_drop(1, u), j)), "+
						"    «automorphism»(u(0)))",
					By(
						ambient,
						lo,
						eo,
						le,
						bound,
						parts[0],
						tailProducts.At(j),
						products.At(j),
						At(galoisCoverProductArrow, M, K, L, LPrime, b.TermAs[Permutation[A]]("u(0)"), prod)))
				removed := b.Have(
					"the pair in the deleted tuple is the inclusion and the shifted arrow",
					"snd(«del»(u, 0), j) = («iota», «automorphism»(«partial»(u, j + 1)))",
					By(bound, deleted.At(j)))
				removedMember := b.Have(
					"the member of the deleted tuple is the inclusion",
					"«member»(«del»(u, 0), j) = «iota»",
					removed.Rw(),
					Simp(Fwd(pairs.Fst)),
					Basic())
				removedLeg := b.Have(
					"the leg of the deleted tuple acts by the shifted product",
					"«leg»(«del»(u, 0), j) = «automorphism»(«partial»(u, j + 1))",
					removed.Rw(),
					Simp(Fwd(pairs.Snd)),
					Basic())
				tail := b.Conjuncts(
					b.Have(
						"read the tail member and leg at the active index",
						"«member»(«tuple»(tuple_drop(1, u)), j) = «iota» ∧ "+
							"«leg»(«tuple»(tuple_drop(1, u)), j) = «automorphism»(«partial»(tuple_drop(1, u), j))",
						By(bound, tailEntries.At(j))),
					"the tail member",
					"the tail arrow")
				right := b.Have(
					"replacing the tail leg by its arrow does not change its composite",
					"field_etale_site(M, K).compose(«leg»(«tuple»(tuple_drop(1, u)), j), «automorphism»(u(0))) = "+
						"field_etale_site(M, K).compose(«automorphism»(«partial»(tuple_drop(1, u), j)), "+
						"    «automorphism»(u(0)))",
					tail[1].CongrArg(b.Term(
						"λf:morphism_triple(set(A), A → A). field_etale_site(M, K).compose(f, «automorphism»(u(0)))")),
					Basic())
				b.Show(
					"the two entries agree over the singleton inclusion",
					SplitConjAll(
						Case(
							"both members are the inclusion",
							By(removedMember, tail[0])),
						Case(
							"both legs read the shifted arrow",
							By(removedLeg, right, comp))))
			}))
		a.Show(
			"the face is the pullback of the tail component along the head",
			By(
				deletedOK,
				tailOK,
				entries,
				At(cech_complex.OverlapPullIff, C, cover, n, shortened, component, head)))
	}),
})}
