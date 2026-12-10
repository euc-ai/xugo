// galois_cover.go — the cover of L by one Galois extension L' inside M:
// each automorphism σ of L' over L is an arrow of the site from L' to
// itself, the arrows compose as the group multiplies, restriction along
// them is a linear action of the Galois group on the sections over L',
// and two arrows into L' that agree over L differ by one of them.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// GaloisCoverAutomorphismArrow — each automorphism g of L' over L is an arrow
// of the field site from L' to itself, acting on L' as g.
var GaloisCoverAutomorphismArrow = galoisCoverAutomorphismArrowThm{family.Add(registry.ProofEntry{
	Name: "GaloisCoverAutomorphismArrow", Key: "prop_38050d36ba74691",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀g:permutation(A).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"g ∈ galois_group(M, L, L').carrier",
		},
		Conclusion: "«automorphism»(g) ∈ field_etale_site(M, K).morphisms ∧ " +
			"field_etale_site(M, K).source(«automorphism»(g)) = L' ∧ " +
			"field_etale_site(M, K).target(«automorphism»(g)) = L' ∧ " +
			"(∀x:A. x ∈ L' ⇒ «automorphism»(g).map(x) = permutation_map(g, x))",
		Abbrev: Abbrev{
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		g *Expr[Permutation[A]],
		lo, eo, le, member Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		op := a.TermAs[RingOps[A]]("«r»(L')")
		arrow := a.TermAs[fieldEtaleArrow]("«automorphism»(g)")
		raw := a.TermAs[Fun[A, A]]("permutation_map(g)")
		frame := At(fieldEtaleMorphismParts, LPrime, LPrime, raw)
		auto := a.Have(
			"g is a field automorphism of L' over L",
			"g ∈ field_automorphisms(M, L, L')",
			By(member, field_automorphism.GaloisGroupCarrier.At(M, L, LPrime)))
		eField := a.Have(
			"L' is a subfield of M",
			"subfield(M, L')",
			By(eo, FieldEtaleObjectIff.At(M, K, LPrime)))
		fixed := a.Have(
			"g fixes the elements of the base field",
			"∀x:A. x ∈ L ⇒ permutation_map(g, x) = x",
			BySets(a.Unfolded(auto, field_automorphism.FieldAutomorphismsDef)))
		hom := a.Have(
			"the automorphism is a ring map on L'",
			"ring_homomorphism(«r»(L'), «r»(L'), permutation_map(g))",
			By(
				Normalized,
				eField,
				auto,
				field.RestrictFieldRing.At(M, LPrime),
				field_automorphism.AutomorphismRingHomomorphism.Read(ambient).At(L, LPrime, g)))
		normalized := a.Have(
			"the map of the site arrow is the same ring map on L'",
			"ring_homomorphism(«r»(L'), «r»(L'), «automorphism»(g).map) ∧ "+
				"normalize_on(L', junk, «automorphism»(g).map) = «automorphism»(g).map",
			By(
				hom,
				frame,
				ring_homomorphism.RingHomNormalize.At(op, op, a.TermAs[A]("junk"), raw),
				functions.NormalizeOnIdempotent.At(LPrime, a.TermAs[A]("junk"), raw)))
		values := a.Have(
			"normalization does not change the values on L'",
			"∀x:A. x ∈ L' ⇒ «automorphism»(g).map(x) = permutation_map(g, x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inside := b.Assume()
				b.Show(
					"read the normalized map at an element of L'",
					By(frame, inside, functions.NormalizeOnIn.At(LPrime, b.TermAs[A]("junk"), raw, x)))
			}))
		fixesBase := a.Have(
			"the normalized arrow fixes K",
			"∀x:A. x ∈ K ⇒ «automorphism»(g).map(x) = x",
			BySets(lo, le, FieldEtaleObjectIff.At(M, K, L), fixed, values))
		a.Show(
			"the normalized automorphism is an endomorphism over K with the stated field values",
			By(
				eo,
				frame,
				normalized,
				fixesBase,
				values,
				FieldEtaleArrowIff.At(M, K, arrow),
				At(FieldEtaleEndpoints, M, K, arrow)))
	}),
})}

// galoisCoverIdentityArrow — the identity of the Galois group of L' over L is
// the identity arrow of L'.
var galoisCoverIdentityArrow = galoisCoverIdentityArrowThm{family.Add(registry.ProofEntry{
	Name: "galoisCoverIdentityArrow", Key: "prop_6253aabe68ba1009",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_ops(A). ∀K L L':set(A).",
		Conclusion: "«automorphism»(galois_group(M, L, L').one) = field_etale_site(M, K).identity(L')",
		Abbrev: Abbrev{
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
		},
	}, func(a *Argument, M *Expr[FieldOps[A]], K, L, LPrime *Expr[Set[A]]) {
		idMap := a.Have(
			"the identity of the Galois group acts identically on the field",
			"permutation_map(galois_group(M, L, L').one) = (λx:A. x)",
			Simp(
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef),
				Fwd(symmetric_group.PermutationGroupDef)),
			Funext(),
			By(symmetric_group.MapIdentity))
		a.Show(
			"the identity permutation gives the identity arrow",
			idMap.Rw(),
			Simp(Fwd(FieldEtaleMorphismDef), Fwd(FieldEtaleSiteDef), Fwd(category.CategoryFromHomDef)),
			BySets())
	}),
})}

// galoisCoverProductArrow — the arrows of the Galois group compose as the group
// multiplies: the arrow of gh is the arrow of g followed by the arrow of h.
var galoisCoverProductArrow = galoisCoverProductArrowThm{family.Add(registry.ProofEntry{
	Name: "galoisCoverProductArrow", Key: "prop_562988fc27f165b8",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀g h:permutation(A).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"g ∈ galois_group(M, L, L').carrier",
			"h ∈ galois_group(M, L, L').carrier",
		},
		Conclusion: "«automorphism»(galois_group(M, L, L').mul(g, h)) = " +
			"field_etale_site(M, K).compose(«automorphism»(h), «automorphism»(g))",
		Abbrev: Abbrev{
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		g, h *Expr[Permutation[A]],
		lo, eo, le, gm, hm Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		p := a.TermAs[Permutation[A]]("galois_group(M, L, L').mul(g, h)")
		f := a.TermAs[fieldEtaleArrow]("«automorphism»(g)")
		k := a.TermAs[fieldEtaleArrow]("«automorphism»(h)")
		prod := a.TermAs[fieldEtaleArrow]("«automorphism»(galois_group(M, L, L').mul(g, h))")
		Gon := a.Have(
			"the Galois group has the inherited permutation group law",
			"group_on(galois_group(M, L, L'))",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(L, LPrime)))
		pIn := a.Have(
			"the product is in the Galois group",
			"galois_group(M, L, L').mul(g, h) ∈ galois_group(M, L, L').carrier",
			By(gm, hm, group.MulIn.Read(Gon).AsFact().At(g, h)))
		left := a.Have(
			"g induces an endomorphism acting by g on L'",
			"«automorphism»(g) ∈ field_etale_site(M, K).morphisms ∧ "+
				"«automorphism»(g).source = L' ∧ "+
				"«automorphism»(g).target = L' ∧ "+
				"(∀x:A. x ∈ L' ⇒ «automorphism»(g).map(x) = permutation_map(g, x))",
			By(
				ambient,
				lo,
				eo,
				le,
				gm,
				At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, g),
				At(FieldEtaleEndpoints, M, K, f)))
		right := a.Have(
			"h induces an endomorphism acting by h on L'",
			"«automorphism»(h) ∈ field_etale_site(M, K).morphisms ∧ "+
				"«automorphism»(h).source = L' ∧ "+
				"«automorphism»(h).target = L' ∧ "+
				"(∀x:A. x ∈ L' ⇒ «automorphism»(h).map(x) = permutation_map(h, x))",
			By(
				ambient,
				lo,
				eo,
				le,
				hm,
				At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, h),
				At(FieldEtaleEndpoints, M, K, k)))
		product := a.Have(
			"the product induces an endomorphism acting by the product on L'",
			"«automorphism»(galois_group(M, L, L').mul(g, h)) ∈ field_etale_site(M, K).morphisms ∧ "+
				"«automorphism»(galois_group(M, L, L').mul(g, h)).source = L' ∧ "+
				"«automorphism»(galois_group(M, L, L').mul(g, h)).target = L' ∧ "+
				"(∀x:A. "+
				"    x ∈ L' ⇒ "+
				"    «automorphism»(galois_group(M, L, L').mul(g, h)).map(x) = "+
				"    permutation_map(galois_group(M, L, L').mul(g, h), x))",
			By(
				ambient,
				lo,
				eo,
				le,
				pIn,
				At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, p),
				At(FieldEtaleEndpoints, M, K, prod)))
		points := a.Have(
			"h sends L' into L'",
			"∀x:A. x ∈ L' ⇒ «automorphism»(h).map(x) ∈ L'",
			BySets(ambient, right, At(FieldEtaleArrowEmbedding, M, K, k)))
		groupLaw := a.Have(
			"the restricted group product applies h then g",
			"∀x:A. "+
				"    permutation_map(galois_group(M, L, L').mul(g, h), x) = "+
				"    permutation_map(g, permutation_map(h, x))",
			Simp(
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef),
				Fwd(symmetric_group.PermutationGroupDef)),
			By(At(symmetric_group.MapCompose, g, h)))
		compFrame := a.Have(
			"the composite is the normalized composition of the field maps",
			"field_etale_site(M, K).compose(«automorphism»(h), «automorphism»(g)).map = "+
				"normalize_on(L', junk, «automorphism»(g).map ∘ «automorphism»(h).map)",
			By(right, At(fieldEtaleCompositeParts, M, K, f, k)))
		prodFrame := a.Have(
			"the product arrow normalizes the permutation map",
			"«automorphism»(galois_group(M, L, L').mul(g, h)).map = "+
				"normalize_on(L', junk, permutation_map(galois_group(M, L, L').mul(g, h)))",
			By(At(
				fieldEtaleMorphismParts,
				LPrime,
				LPrime,
				a.TermAs[Fun[A, A]]("permutation_map(galois_group(M, L, L').mul(g, h))"))))
		maps := a.Have(
			"the normalized maps agree on the carrier of L'",
			"«automorphism»(galois_group(M, L, L').mul(g, h)).map = "+
				"field_etale_site(M, K).compose(«automorphism»(h), «automorphism»(g)).map",
			prodFrame.Rw(),
			compFrame.Rw(),
			Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
			By(points, left, right, groupLaw))
		a.Show(
			"the arrows have equal maps and endpoints",
			By(
				left,
				right,
				product,
				maps,
				At(fieldEtaleCompositeParts, M, K, f, k),
				category.MorphismTripleData.Ext))
	}),
})}

// galoisCoverAutomorphismArrowInjective — distinct members of the Galois group
// of L' over L are distinct arrows of the field site.
var galoisCoverAutomorphismArrowInjective = galoisCoverAutomorphismArrowInjectiveThm{family.Add(registry.ProofEntry{
	Name: "galoisCoverAutomorphismArrowInjective", Key: "prop_ce7213daf1b7fdd1",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀g h:permutation(A).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"g ∈ galois_group(M, L, L').carrier",
			"h ∈ galois_group(M, L, L').carrier",
			"«automorphism»(g) = «automorphism»(h)",
		},
		Conclusion: "g = h",
		Abbrev: Abbrev{
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		g, h *Expr[Permutation[A]],
		lo, eo, le, gm, hm, equal Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		left := a.Have(
			"the first arrow reads g on L'",
			"∀x:A. x ∈ L' ⇒ «automorphism»(g).map(x) = permutation_map(g, x)",
			By(ambient, lo, eo, le, gm, At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, g)))
		right := a.Have(
			"the second arrow reads h on L'",
			"∀x:A. x ∈ L' ⇒ «automorphism»(h).map(x) = permutation_map(h, x)",
			By(ambient, lo, eo, le, hm, At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, h)))
		permutations := a.Have(
			"g and h preserve L' and fix its complement",
			"g ∈ symmetric_group(L') ∧ h ∈ symmetric_group(L')",
			BySets(gm, hm, field_automorphism.FieldAutomorphismsDef.At(M, L, LPrime)))
		outside := a.Have(
			"both permutations are the identity off L'",
			"∀x:A. x ∉ L' ⇒ permutation_map(g, x) = x ∧ permutation_map(h, x) = x",
			BySets(a.Unfolded(permutations, symmetric_group.SymmetricGroupDef)))
		agrees := a.Have(
			"the permutation maps agree throughout the ambient type",
			"∀x:A. permutation_map(g, x) = permutation_map(h, x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Cases(b.Term("x ∈ L'"))
				b.When(
					"on L' both values come from the equal arrow maps",
					func(c *Argument, inside Fact) {
						maps := c.Have(
							"the two arrows have equal values at x",
							"«automorphism»(g).map(x) = «automorphism»(h).map(x)",
							equal.CongrArg(c.Term("λf:morphism_triple(set(A), A → A). f.map(x)")),
							Basic())
						c.Show(
							"evaluate the arrow equality at x",
							By(Normalized, inside, maps, left.At(x), right.At(x)))
					})
				b.Otherwise(
					"off L' both values fix x",
					func(c *Argument, notIn Fact) {
						c.Show(
							"evaluate the two off-carrier identities",
							By(Normalized, notIn, outside.At(x)))
					})
			}))
		a.Show(
			"permutations are determined by their maps",
			By(agrees, symmetric_group.PermutationEq.At(g, h)))
	}),
})}

// galoisInclusionCompositeMap — an arrow f composed with the inclusion of L
// into L' acts on L as f does.
var galoisInclusionCompositeMap = galoisInclusionCompositeMapThm{family.Add(registry.ProofEntry{
	Name: "galoisInclusionCompositeMap", Key: "prop_b7d9014e347ff1ec",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_ops(A). ∀K L L':set(A). ∀f:morphism_triple(set(A), A → A).",
		Conclusion: "field_etale_site(M, K).compose(«iota», f).map = normalize_on(L, junk, f.map)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
		},
	}, func(a *Argument, M *Expr[FieldOps[A]], K, L, LPrime *Expr[Set[A]], f *Expr[fieldEtaleArrow]) {
		iota := a.TermAs[fieldEtaleArrow]("«iota»")
		id := a.TermAs[Fun[A, A]]("λx:A. x")
		frame := At(fieldEtaleMorphismParts, LPrime, L, id)
		shape := a.Have(
			"the composite normalizes after applying the inclusion",
			"field_etale_site(M, K).compose(«iota», f).map = "+
				"normalize_on(L, junk, f.map ∘ normalize_on(L, junk, λx:A. x))",
			By(frame, At(fieldEtaleCompositeParts, M, K, f, iota)))
		a.Show(
			"on L the inclusion leaves the argument of the arrow's map fixed",
			shape.Rw(),
			Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
			By(Normalized, functions.NormalizeOnIn))
	}),
})}

// galoisInclusionAutomorphism — an automorphism of L' over L followed by the
// inclusion of L into L' is the inclusion.
var galoisInclusionAutomorphism = galoisInclusionAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "galoisInclusionAutomorphism", Key: "prop_563fc4af058ec844",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀g:permutation(A).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"g ∈ galois_group(M, L, L').carrier",
		},
		Conclusion: "field_etale_site(M, K).compose(«iota», «automorphism»(g)) = «iota»",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		g *Expr[Permutation[A]],
		lo, eo, le, gIn Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		iota := a.TermAs[fieldEtaleArrow]("«iota»")
		automorphism := a.TermAs[fieldEtaleArrow]("«automorphism»(g)")
		id := a.TermAs[Fun[A, A]]("λx:A. x")
		aData := a.Have(
			"the automorphism arrow has both ends L' and the values of g on L'",
			"«automorphism»(g).source = L' ∧ "+
				"«automorphism»(g).target = L' ∧ "+
				"(∀x:A. x ∈ L' ⇒ «automorphism»(g).map(x) = permutation_map(g, x))",
			By(
				ambient,
				lo,
				eo,
				le,
				gIn,
				At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, g),
				At(FieldEtaleEndpoints, M, K, automorphism)))
		auto := a.Have(
			"g is one of the automorphisms over L",
			"g ∈ field_automorphisms(M, L, L')",
			By(gIn, field_automorphism.GaloisGroupCarrier.At(M, L, LPrime)))
		onBase := a.Have(
			"the automorphism arrow fixes L",
			"∀x:A. x ∈ L ⇒ «automorphism»(g).map(x) = x",
			BySets(le, aData, a.Unfolded(auto, field_automorphism.FieldAutomorphismsDef)))
		sameNormalized := a.Have(
			"normalization on L gives the same map as the inclusion",
			"normalize_on(L, junk, «automorphism»(g).map) = normalize_on(L, junk, λx:A. x)",
			Simp(Fwd(functions.NormalizeOnEqIff)),
			By(onBase))
		maps := a.Have(
			"the arrows have the same field map",
			"field_etale_site(M, K).compose(«iota», «automorphism»(g)).map = «iota».map",
			By(
				sameNormalized,
				At(galoisInclusionCompositeMap, M, K, L, LPrime, automorphism),
				At(fieldEtaleMorphismParts, LPrime, L, id)))
		a.Show(
			"their endpoints also agree",
			By(
				aData,
				maps,
				At(fieldEtaleMorphismParts, LPrime, L, id),
				At(fieldEtaleCompositeParts, M, K, automorphism, iota),
				category.MorphismTripleData.Ext))
	}),
})}

// galoisCoverCompareLegs — for L' Galois over L, two arrows into L' with a
// common source that agree after the inclusion of L differ by an automorphism
// of L' over L.
var galoisCoverCompareLegs = galoisCoverCompareLegsThm{family.Add(registry.ProofEntry{
	Name: "galoisCoverCompareLegs", Key: "prop_8c5ca7cd3e880b76",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K L L':set(A). ∀f g:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"galois_over(M, L, L')",
			"f ∈ field_etale_site(M, K).morphisms",
			"g ∈ field_etale_site(M, K).morphisms",
			"f.target = L'",
			"g.target = L'",
			"f.source = g.source",
			"field_etale_site(M, K).compose(«iota», f) = field_etale_site(M, K).compose(«iota», g)",
		},
		Conclusion: "∃q:permutation(A). " +
			"    q ∈ galois_group(M, L, L').carrier ∧ g = field_etale_site(M, K).compose(«automorphism»(q), f)",
		Abbrev: Abbrev{
			{Name: "iota", Text: "field_etale_morphism(L', L, λx:A. x)"},
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		f, g *Expr[fieldEtaleArrow],
		lo, eo, le, galois, fa, ga, ft, gt, sources, composite Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		fm := a.TermAs[Fun[A, A]]("f.map")
		gm := a.TermAs[Fun[A, A]]("g.map")
		fields := a.Have(
			"both object fields are subfields of M",
			"subfield(M, L) ∧ subfield(M, L')",
			By(lo, eo, FieldEtaleObjectIff.At(M, K, L), FieldEtaleObjectIff.At(M, K, LPrime)))
		lifts := a.Have(
			"each leg map is a lift of L'",
			"f.map ∈ field_etale_lifts(M, K)(L') ∧ g.map ∈ field_etale_lifts(M, K)(L')",
			By(
				Normalized,
				ambient,
				fa,
				ga,
				ft,
				gt,
				At(FieldEtaleArrowEmbedding, M, K, f),
				At(FieldEtaleArrowEmbedding, M, K, g)))
		homs := a.Have(
			"the maps are embeddings of L' into M",
			"ring_homomorphism(«r»(L'), field_ring(M), f.map) ∧ "+
				"ring_homomorphism(«r»(L'), field_ring(M), g.map) ∧ "+
				"normalize_on(L', junk, g.map) = g.map",
			BySets(a.Unfolded(lifts, FieldEtaleLiftsDef)))
		compositeMaps := a.Have(
			"equal composites have equal field maps",
			"field_etale_site(M, K).compose(«iota», f).map = field_etale_site(M, K).compose(«iota», g).map",
			composite.CongrArg(a.Term("λh:morphism_triple(set(A), A → A). h.map")),
			Basic())
		norms := a.Have(
			"equality of the composites gives equal normalizations on L",
			"normalize_on(L, junk, f.map) = normalize_on(L, junk, g.map)",
			By(
				compositeMaps,
				At(galoisInclusionCompositeMap, M, K, L, LPrime, f),
				At(galoisInclusionCompositeMap, M, K, L, LPrime, g)))
		onBase := a.Have(
			"the embeddings agree on L",
			"∀x:A. x ∈ L ⇒ f.map(x) = g.map(x)",
			norms.Simp(Fwd(functions.NormalizeOnEqIff)),
			By(norms))
		normal := a.Have(
			"L' is normal and algebraic over L, its members being separable",
			"normal_over(M, L, L') ∧ (∀a:A. a ∈ L' ⇒ algebraic_over(M, L, a))",
			By(
				galois,
				galois_correspondence.GaloisOverDef.At(M, L, LPrime),
				galois_correspondence.SeparableOverDef))
		q, comparison := a.ObtainAs[Permutation[A]](
			"the two embeddings differ by an automorphism of L' over L",
			"∃q:permutation(A). "+
				"    q ∈ galois_group(M, L, L').carrier ∧ (∀x:A. x ∈ L' ⇒ f.map(permutation_map(q, x)) = g.map(x))",
			By(
				ambient,
				fields,
				le,
				normal,
				homs,
				onBase,
				At(galois_correspondence.NormalEmbeddingsDifferByAutomorphism, M, L, LPrime, fm, gm)))
		auto := a.TermAs[fieldEtaleArrow]("«automorphism»(q)")
		autoData := a.Have(
			"the automorphism arrow acts by q on L'",
			"«automorphism»(q).source = L' ∧ "+
				"«automorphism»(q).target = L' ∧ "+
				"(∀x:A. x ∈ L' ⇒ «automorphism»(q).map(x) = permutation_map(q, x))",
			By(
				ambient,
				lo,
				eo,
				le,
				comparison,
				At(GaloisCoverAutomorphismArrow, M, K, L, LPrime, q),
				At(FieldEtaleEndpoints, M, K, auto)))
		normEq := a.Have(
			"the normalized composite field map is the normalized map of g",
			"normalize_on(L', junk, f.map ∘ «automorphism»(q).map) = normalize_on(L', junk, g.map)",
			Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
			By(Normalized, comparison, autoData))
		mapEq := a.Have(
			"the composite uses the same map as g",
			"field_etale_site(M, K).compose(«automorphism»(q), f).map = g.map",
			By(homs, normEq, autoData, At(fieldEtaleCompositeParts, M, K, f, auto)))
		a.Take(q)
		a.Show(
			"the common endpoints and field map identify the factorization",
			By(
				comparison,
				mapEq,
				sources,
				gt,
				autoData,
				At(fieldEtaleCompositeParts, M, K, f, auto),
				category.MorphismTripleData.Ext))
	}),
})}

// GaloisCoverSectionsModule — restriction along the arrows of the Galois group
// of L' over L makes the sections over L' a module of the group.
var GaloisCoverSectionsModule = galoisCoverSectionsModuleThm{family.Add(registry.ProofEntry{
	Name: "GaloisCoverSectionsModule", Key: "prop_83403ff085cdcb7a",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L L':set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D).",
		Hypotheses: []string{
			"L ∈ field_etale_site(M, K).objects",
			"L' ∈ field_etale_site(M, K).objects",
			"L ⊆ L'",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
		},
		Conclusion: "group_module(R, galois_group(M, L, L'), F(L'), «galoisAction»)",
		Abbrev: Abbrev{
			{Name: "automorphism", Text: "λσ:permutation(A). field_etale_morphism(L', L', permutation_map(σ))"},
			{Name: "galoisAction", Text: "λσ:permutation(A). res(«automorphism»(σ))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, L, LPrime *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		lo, eo, le, presheaf Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		modules := a.Conjuncts(
			a.Unfolded(presheaf, site.ModuleSitePresheafDef),
			"ring",
			"presheaf",
			"local modules",
			"linear restrictions")
		laws := a.Conjuncts(
			a.Unfolded(modules[1], site.SitePresheafDef),
			"category",
			"restriction carrier",
			"identity restriction",
			"composite restriction")
		Gon := a.Have(
			"the field automorphisms form a group",
			"group_on(galois_group(M, L, L'))",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(L, LPrime)))
		arrows := a.Have(
			"every group element induces an endomorphism of L'",
			Statement{
				Binders: "∀g:permutation(A).",
				Hypotheses: []string{
					"g ∈ galois_group(M, L, L').carrier",
				},
				Conclusion: "«automorphism»(g) ∈ field_etale_site(M, K).morphisms ∧ " +
					"field_etale_site(M, K).source(«automorphism»(g)) = L' ∧ " +
					"field_etale_site(M, K).target(«automorphism»(g)) = L'",
			},
			By(ambient, lo, eo, le, At(GaloisCoverAutomorphismArrow, M, K, L, LPrime)))
		a.Show(
			"the automorphisms act linearly on the sections over L'",
			Simp(Fwd(group_module.GroupModuleDef), Fwd(group_action.GroupAction)),
			SplitConjAll(
				Case(
					"the sections over L' are a module",
					By(eo, modules[2].At(LPrime))),
				Case(
					"the automorphisms form a group",
					By(Gon)),
				Case(
					"restriction along an automorphism stays in the section carrier",
					Derive(func(b *Argument) {
						g := b.FixAs[Permutation[A]]("g")
						x := b.FixAs[D]("x")
						given := b.Assume()
						b.Show(
							"the underlying presheaf restricts into the given object",
							By(given, arrows.At(g), laws[1].At(b.TermAs[fieldEtaleArrow]("«automorphism»(g)"), x)))
					})),
				Case(
					"the group identity gives the identity restriction",
					Derive(func(b *Argument) {
						x := b.FixAs[D]("x")
						member := b.Assume()
						b.Show(
							"use the identity map of the presheaf",
							By(eo, member, At(galoisCoverIdentityArrow, M, K, L, LPrime), laws[2].At(LPrime, x)))
					})),
				Case(
					"contravariant restriction reverses the composition of the arrows",
					Derive(func(b *Argument) {
						g := b.FixAs[Permutation[A]]("g")
						h := b.FixAs[Permutation[A]]("h")
						x := b.FixAs[D]("x")
						given := b.Assume()
						fg := b.TermAs[fieldEtaleArrow]("«automorphism»(g)")
						fh := b.TermAs[fieldEtaleArrow]("«automorphism»(h)")
						comp := b.Have(
							"the product corresponds to composition in the opposite order",
							"«automorphism»(galois_group(M, L, L').mul(g, h)) = "+
								"field_etale_site(M, K).compose(«automorphism»(h), «automorphism»(g))",
							By(ambient, lo, eo, le, given, At(galoisCoverProductArrow, M, K, L, LPrime, g, h)))
						restricted := b.Have(
							"restriction along the composite restricts first along h and then along g",
							"res(field_etale_site(M, K).compose(«automorphism»(h), «automorphism»(g)), x) = "+
								"res(«automorphism»(g), res(«automorphism»(h), x))",
							By(given, arrows.At(g), arrows.At(h), laws[3].At(fg, fh, x)))
						viaProduct := b.Have(
							"the restriction along the product is the restriction along the composite",
							"res(«automorphism»(galois_group(M, L, L').mul(g, h)), x) = "+
								"res(field_etale_site(M, K).compose(«automorphism»(h), «automorphism»(g)), x)",
							comp.CongrArg(b.Term("λf:morphism_triple(set(A), A → A). res(f, x)")),
							Basic())
						b.Show(
							"restriction along the product is the left action of the two factors",
							By(viaProduct, restricted))
					})),
				Case(
					"the restriction of the module presheaf is linear",
					Derive(func(b *Argument) {
						g := b.FixAs[Permutation[A]]("g")
						member := b.Assume()
						b.Show(
							"linearity reads at the endomorphism of L'",
							By(member, arrows.At(g), modules[3].At(b.TermAs[fieldEtaleArrow]("«automorphism»(g)"))))
					}))))
	}),
})}
