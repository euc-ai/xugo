// The overlaps of a covering family of the field site decompose.
//
// A tuple t of degree p over a family S lives over the field W(t), and the
// images of its legs generate, over K, a subfield of W(t): the generated
// core of t. The core is an object, and t is the pullback, along the
// inclusion of the core, of a tuple over the core. A factor of t into a
// generated tuple c (one whose field the images of its legs generate) is
// unique, since an embedding of the field of c is fixed by its values on
// the generators; and two generated tuples c and d that t factors into are
// linked by the factor k⁻¹ ∘ l of the two embeddings k and l, whose images
// agree. So the generated tuples reached from t form one isomorphism
// class, and cech_complex's criterion picks one generated core per class, by
// ε: a decomposition. Whatever decomposition is taken, each of its
// components is a generated tuple, since a component is a retract of its
// own core.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type fieldEtaleLegs = Prod[fieldEtaleArrow, fieldEtaleArrow]
type fieldEtaleOverlap = Prod[Nat, Fun[Nat, fieldEtaleLegs]]

// fieldEtaleOverlapLegs — the j-th entry of a tuple pairs a member of S with
// an arrow from the field of the tuple into the member's source, and every
// leg composes with its member to the same arrow.
var fieldEtaleOverlapLegs = fieldEtaleOverlapLegsThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleOverlapLegs", Key: "prop_c2d6a3cedb1acea0",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). " +
			"∀K:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀p:num. " +
			"∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀j:num.",
		Hypotheses: []string{"t ∈ overlap_tuples(field_etale_site(M, K), S, p)", "j ≤ p"},
		Conclusion: "«member»(t, j) ∈ S ∧ " +
			"«leg»(t, j) ∈ field_etale_site(M, K).morphisms ∧ " +
			"«leg»(t, j).target = «member»(t, j).source ∧ " +
			"«leg»(t, j).source = «W»(t) ∧ " +
			"field_etale_site(M, K).compose(«member»(t, j), «leg»(t, j)) = " +
			"field_etale_site(M, K).compose(«member»(t, 0), «leg»(t, 0))",
		Abbrev: Abbrev{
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
		},
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		t *Expr[fieldEtaleOverlap],
		j *Expr[Nat],
		tuple, bound Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(tuple, cech_complex.OverlapTuplesDef),
			"the degree is p",
			"the entries up to p pair a member with a leg into it",
			"the entries past p are junk")
		entries := parts[1]
		endpoints := At(FieldEtaleEndpoints, M, K)
		a.Show(
			"read the ends and the common composite of the leg",
			Simp(Fwd(cech_complex.OverlapSourceDef)),
			By(
				bound,
				entries.At(j),
				endpoints.At(a.TermAs[fieldEtaleArrow]("«leg»(t, j)")),
				endpoints.At(a.TermAs[fieldEtaleArrow]("«leg»(t, 0)")),
				endpoints.At(a.TermAs[fieldEtaleArrow]("«member»(t, j)"))))
	}),
})}

// fieldEtaleOverlapGeneratedObject — the field that K and the images of the
// legs of a tuple generate is an object of the site lying in the field of
// the tuple, and it holds the images.
var fieldEtaleOverlapGeneratedObject = fieldEtaleOverlapGeneratedObjectThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleOverlapGeneratedObject", Key: "prop_4e39942b18537a95",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀p:num. " +
			"∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))).",
		Hypotheses: []string{"subfield(M, K)", "t ∈ overlap_tuples(field_etale_site(M, K), S, p)"},
		Conclusion: "«generated»(t, p) ∈ field_etale_site(M, K).objects ∧ " +
			"«generated»(t, p) ⊆ «W»(t) ∧ " +
			"«generators»(t, p) ⊆ «generated»(t, p) ∧ " +
			"«generators»(t, p) ⊆ «W»(t)",
		Abbrev: Abbrev{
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
			{Name: "generators", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    ⋃{image(«leg»(t, j).map, «member»(t, j).source):set(A) | j:num | j ≤ p}"},
			{Name: "generated", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    field_adjoin(M, K, «generators»(t, p))"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		t *Expr[fieldEtaleOverlap],
		base, tuple Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		W := a.TermAs[Set[A]]("«W»(t)")
		G := a.TermAs[Set[A]]("«generators»(t, p)")
		object := a.Have(
			"the field of the tuple is an object",
			"«W»(t) ∈ field_etale_site(M, K).objects",
			By(tuple, FieldEtaleCategory.Read(ambient).At(K), cech_complex.OverlapSourceObject.At(C, S, p, t)))
		images := a.Have(
			"all the leg images land in the field of the tuple",
			"∀j:num. j ≤ p ⇒ image(«leg»(t, j).map, «member»(t, j).source) ⊆ «W»(t)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"the leg maps the member source into the field of the tuple",
					By(
						ambient,
						tuple,
						bound,
						At(fieldEtaleOverlapLegs, M, K, S, p, t, j),
						At(FieldEtaleArrowEmbedding, M, K, b.TermAs[fieldEtaleArrow]("«leg»(t, j)"))))
			}))
		generators := a.Have(
			"their union lies in the field of the tuple",
			"«generators»(t, p) ⊆ «W»(t)",
			BySets(images))
		carrier := a.Have(
			"the ambient field contains K and the generators",
			"K ⊆ M.carrier ∧ «generators»(t, p) ⊆ M.carrier",
			BySets(base, object, generators, FieldEtaleObjectIff.At(M, K, W), At(field.SubfieldSubset, M)))
		a.Show(
			"the generated field is an object between the generators and the field of the tuple",
			By(
				base,
				object,
				generators,
				carrier,
				FieldEtaleAdjoinObject.Read(ambient).At(K, W, G),
				algebraic_element.AdjoinSubfield.Read(ambient).At(K, G)))
	}),
})}

// fieldEtaleOverlapCore — every tuple t is the pullback, along the inclusion
// of its generated core D into its field, of a tuple c over D with the same
// members, and c is itself a generated tuple: the legs of t corestricted to D.
var fieldEtaleOverlapCore = fieldEtaleOverlapCoreThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleOverlapCore", Key: "prop_6fa0bcb889346975",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀p:num. " +
			"∀t:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))).",
		Hypotheses: []string{"subfield(M, K)", "t ∈ overlap_tuples(field_etale_site(M, K), S, p)"},
		Conclusion: "∃c:prod(num, " +
			"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∃k:morphism_triple(set(A), A → A). " +
			"    «core»(t, c, k)",
		Abbrev: Abbrev{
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
			{Name: "generators", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    ⋃{image(«leg»(t, j).map, «member»(t, j).source):set(A) | j:num | j ≤ p}"},
			{Name: "generated", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    field_adjoin(M, K, «generators»(t, p))"},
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
			{Name: "core", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    c ∈ overlap_tuples(field_etale_site(M, K), S, p) ∧ " +
				"    «W»(c) = «generated»(c, p) ∧ " +
				"    «W»(c) = «generated»(t, p) ∧ " +
				"    k = field_etale_morphism(«W»(t), «W»(c), λx:A. x) ∧ " +
				"    «factor»(t, c, k)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		t *Expr[fieldEtaleOverlap],
		base, tuple Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		W := a.TermAs[Set[A]]("«W»(t)")
		D, definition := a.LetAs[Set[A]]("D", "«generated»(t, p)")
		wObject := a.Have(
			"the field of the tuple is an object",
			"«W»(t) ∈ field_etale_site(M, K).objects",
			By(tuple, FieldEtaleCategory.Read(ambient).At(K), cech_complex.OverlapSourceObject.At(C, S, p, t)))
		generated := a.Have(
			"the generator images lie in D, an object inside the field of the tuple",
			"D ∈ field_etale_site(M, K).objects ∧ D ⊆ «W»(t) ∧ «generators»(t, p) ⊆ D",
			By(ambient, definition, base, tuple, At(fieldEtaleOverlapGeneratedObject, M, K, S, p, t)))
		k, inclusion := a.LetAs[fieldEtaleArrow]("k", "field_etale_morphism(«W»(t), D, λx:A. x)")
		kArrow := a.Have(
			"k is the arrow of the inclusion of D into the field of the tuple",
			"k ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_site(M, K).source(k) = «W»(t) ∧ "+
				"field_etale_site(M, K).target(k) = D ∧ "+
				"(∀x:A. x ∈ D ⇒ k.map(x) = x)",
			inclusion.Rw(),
			By(ambient, wObject, generated, At(FieldEtaleInclusionArrow, M, K, D, W)))
		_, narrowed := a.LetAs[Fun[Nat, fieldEtaleArrow]](
			"d", "λj:num. field_etale_morphism(D, «member»(t, j).source, «leg»(t, j).map)")
		leg := a.Have(
			"each narrowed leg is an arrow with unchanged map and target",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "d(j) ∈ field_etale_site(M, K).morphisms ∧ " +
					"d(j).source = D ∧ " +
					"d(j).target = «member»(t, j).source ∧ " +
					"d(j).map = «leg»(t, j).map",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				g := b.TermAs[fieldEtaleArrow]("«leg»(t, j)")
				source := b.TermAs[Set[A]]("«member»(t, j).source")
				fn := b.TermAs[Fun[A, A]]("«leg»(t, j).map")
				data := b.Have(
					"the original leg is normalized and its target is a site object",
					"«leg»(t, j).target = «member»(t, j).source ∧ "+
						"«member»(t, j).source ∈ field_etale_site(M, K).objects ∧ "+
						"normalize_on(«member»(t, j).source, junk, «leg»(t, j).map) = «leg»(t, j).map ∧ "+
						"«leg»(t, j).map ∈ field_etale_lifts(M, K, «member»(t, j).source)",
					By(
						ambient,
						tuple,
						bound,
						At(fieldEtaleOverlapLegs, M, K, S, p, t, j),
						FieldEtaleArrowIff.At(M, K, g),
						At(FieldEtaleArrowEmbedding, M, K, g)))
				inside := b.Have(
					"the leg image is one of the generating sets",
					"image(«leg»(t, j).map, «member»(t, j).source) ⊆ D",
					BySets(bound, generated))
				narrowParts := At(fieldEtaleMorphismParts, D, source, fn)
				b.Show(
					"corestrict the normalized lift to D",
					narrowed.Rw(),
					SplitConjAll(
						Case(
							"the lift with image in D defines an arrow",
							By(data, generated, inside, FieldEtaleLiftArrow.Read(ambient).At(K, source, D, fn))),
						Case(
							"its source is the generated field",
							By(narrowParts)),
						Case(
							"the member source remains its target",
							By(narrowParts)),
						Case(
							"the normalized field map stays the same",
							By(data, narrowParts))))
			}))
		c, core := a.LetAs[fieldEtaleOverlap]("c", "(p, λj:num. COND(j ≤ p, («member»(t, j), d(j)), junk))")
		cEntries := a.Have(
			"the core keeps the members and uses the narrowed legs",
			"fst(c) = p ∧ "+
				"(∀j:num. j ≤ p ⇒ «member»(c, j) = «member»(t, j) ∧ «leg»(c, j) = d(j)) ∧ "+
				"(∀j:num. p < j ⇒ snd(c, j) = junk)",
			core.Rw(),
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			SplitConjAll(
				Case(
					"the core has degree p",
					Refl()),
				Case(
					"an entry up to p keeps its covering member and takes the narrowed leg",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						bound := b.Assume()
						b.Show(
							"read both coordinates of the pair",
							CondRewrite(),
							Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
							By(bound))
					})),
				Case(
					"the entries past p are junk",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						outside := b.Assume()
						notActive := b.Have(
							"the index exceeds the degree",
							"¬(j ≤ p)",
							By(outside, nat_order.NotLessEq))
						b.Show(
							"take the second branch past the degree",
							CondRewrite(),
							By(notActive))
					}))))
		coreParts := a.Conjuncts(
			cEntries,
			"the core has degree p",
			"its entries up to p are the members and the narrowed legs",
			"its entries past p are junk")
		coreDegree, coreEntries, coreTail := coreParts[0], coreParts[1], coreParts[2]
		overD := a.Have(
			"the narrowed tuple lives over D",
			"«W»(c) = D",
			Simp(Fwd(cech_complex.OverlapSourceDef)),
			By(
				cEntries,
				leg,
				nat_order.ZeroLessEq,
				At(FieldEtaleEndpoints, M, K, a.TermAs[fieldEtaleArrow]("d(0)"))))
		common := a.Have(
			"the narrowed composites agree because the original composite maps agree",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "field_etale_site(M, K).compose(«member»(t, j), d(j)) = " +
					"field_etale_site(M, K).compose(«member»(t, 0), d(0))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				original := b.Have(
					"the original composite arrows agree",
					"field_etale_site(M, K).compose(«member»(t, j), «leg»(t, j)) = "+
						"field_etale_site(M, K).compose(«member»(t, 0), «leg»(t, 0))",
					By(tuple, bound, At(fieldEtaleOverlapLegs, M, K, S, p, t, j)))
				originalFields := b.Simplified(
					original,
					Fwd(FieldEtaleSiteDef),
					Fwd(category.CategoryFromHomDef),
					Fwd(category.MorphismTripleData.Inj))
				narrowedFields := b.Have(
					"both narrowed legs start over D and have their old maps",
					"d(j).source = D ∧ d(0).source = D ∧ d(j).map = «leg»(t, j).map ∧ d(0).map = «leg»(t, 0).map",
					By(bound, nat_order.ZeroLessEq, leg.At(j), leg.At(b.Ctx().Nat(0))))
				b.Show(
					"the narrowed composites still have equal maps and ends",
					Simp(
						Fwd(FieldEtaleSiteDef),
						Fwd(category.CategoryFromHomDef),
						Fwd(category.MorphismTripleData.Inj)),
					By(Normalized, originalFields, narrowedFields))
			}))
		zero := a.Ctx().Nat(0)
		initial := a.Have(
			"the first narrowed leg starts over D",
			"«member»(c, 0) = «member»(t, 0) ∧ «leg»(c, 0) = d(0) ∧ d(0).source = D",
			By(nat_order.ZeroLessEq, coreEntries.At(zero), leg.At(zero)))
		cLegs := a.Have(
			"the narrowed legs give compatible arrows into the same family members",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "«member»(c, j) ∈ S ∧ " +
					"«leg»(c, j) ∈ field_etale_site(M, K).morphisms ∧ " +
					"field_etale_site(M, K).target(«leg»(c, j)) = field_etale_site(M, K).source(«member»(c, j)) ∧ " +
					"field_etale_site(M, K).source(«leg»(c, j)) = field_etale_site(M, K).source(«leg»(c, 0)) ∧ " +
					"field_etale_site(M, K).compose(«member»(c, j), «leg»(c, j)) = " +
					"field_etale_site(M, K).compose(«member»(c, 0), «leg»(c, 0))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				dj := b.TermAs[fieldEtaleArrow]("d(j)")
				d0 := b.TermAs[fieldEtaleArrow]("d(0)")
				fj := b.TermAs[fieldEtaleArrow]("«member»(t, j)")
				entry := b.Have(
					"the new entry keeps its member and uses the narrowed arrow",
					"«member»(c, j) = «member»(t, j) ∧ «leg»(c, j) = d(j)",
					By(bound, coreEntries.At(j)))
				newLeg := b.Have(
					"the new leg starts at D and ends at the member source",
					"d(j) ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).source(d(j)) = field_etale_site(M, K).source(d(0)) ∧ "+
						"field_etale_site(M, K).target(d(j)) = field_etale_site(M, K).source(«member»(t, j))",
					By(
						Normalized,
						bound,
						leg.At(j),
						initial,
						At(FieldEtaleEndpoints, M, K, dj),
						At(FieldEtaleEndpoints, M, K, d0),
						At(FieldEtaleEndpoints, M, K, fj)))
				b.Show(
					"these legs have the required memberships, ends and composites",
					By(bound, tuple, At(fieldEtaleOverlapLegs, M, K, S, p, t, j), entry, initial, newLeg, common.At(j)))
			}))
		valid := a.Have(
			"the core is an overlap tuple on the same family",
			"c ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			By(coreDegree, cLegs, coreTail, cech_complex.InOverlapTuples.At(C, S, p, c)))
		sameImages := a.Have(
			"each narrowed leg has the same image as its original leg",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "image(«leg»(c, j).map, «member»(c, j).source) = " +
					"image(«leg»(t, j).map, «member»(t, j).source)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"the domain and map of this generating image agree",
					By(bound, coreEntries.At(j), leg.At(j)))
			}))
		sameGenerators := a.Have(
			"narrowing the legs leaves every generating image unchanged",
			"«generators»(c, p) = «generators»(t, p)",
			BySets(sameImages))
		recover := a.Have(
			"composing each narrowed leg with the inclusion restores the original leg",
			"∀j:num. j ≤ p ⇒ field_etale_site(M, K).compose(d(j), k) = «leg»(t, j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				dj := b.TermAs[fieldEtaleArrow]("d(j)")
				gj := b.TermAs[fieldEtaleArrow]("«leg»(t, j)")
				ends := b.Have(
					"the restored leg has the original ends",
					"field_etale_site(M, K).compose(d(j), k).source = «leg»(t, j).source ∧ "+
						"field_etale_site(M, K).compose(d(j), k).target = «leg»(t, j).target",
					By(
						tuple,
						bound,
						kArrow,
						leg.At(j),
						At(FieldEtaleEndpoints, M, K, k),
						At(fieldEtaleOverlapLegs, M, K, S, p, t, j),
						At(fieldEtaleCompositeParts, M, K, k, dj)))
				onD := b.Have(
					"the narrowed field map takes values in D",
					"∀x:A. x ∈ d(j).target ⇒ d(j).map(x) ∈ D",
					BySets(ambient, bound, leg.At(j), At(FieldEtaleArrowEmbedding, M, K, dj)))
				sameMap := b.Have(
					"the inclusion fixes every value of the narrowed leg map",
					"field_etale_site(M, K).compose(d(j), k).map = «leg»(t, j).map",
					Derive(func(q *Argument) {
						normalized := q.Have(
							"the original leg map is normalized on the member source",
							"normalize_on(d(j).target, junk, d(j).map) = «leg»(t, j).map",
							By(
								tuple,
								bound,
								At(fieldEtaleOverlapLegs, M, K, S, p, t, j),
								leg.At(j),
								FieldEtaleArrowIff.At(M, K, gj)))
						parts := q.Have(
							"the composite map is normalized on the same field",
							"field_etale_site(M, K).compose(d(j), k).map = normalize_on(d(j).target, junk, k.map ∘ d(j).map)",
							By(At(fieldEtaleCompositeParts, M, K, k, dj)))
						q.Show(
							"the two normalized composites agree on the domain",
							parts.Rw(),
							normalized.RwRev(),
							Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
							By(onD, kArrow))
					}))
				b.Show(
					"the three fields restore the original arrow",
					By(ends, sameMap, category.MorphismTripleData.Ext))
			}))
		entries := a.Have(
			"the tuple and the core have the same members and the restored legs",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "«member»(t, j) = «member»(c, j) ∧ " +
					"«leg»(t, j) = field_etale_site(M, K).compose(«leg»(c, j), k)",
			},
			By(Normalized, cEntries, recover))
		restore := a.Have(
			"pulling the core back along k restores the original tuple",
			"t = «pull»(c, k)",
			By(tuple, valid, entries, cech_complex.OverlapPullIff.At(C, S, p, t, c, k)))
		a.Take(c)
		a.Take(k)
		a.Show(
			"the generated core factors the original tuple",
			By(valid, restore, inclusion, kArrow, overD, definition, sameGenerators))
	}),
})}

// fieldEtaleOverlapFactorMaps — when t is the pullback of c along k, the two
// tuples have the same members and each leg map of t is the map of k
// applied after the leg map of c.
var fieldEtaleOverlapFactorMaps = fieldEtaleOverlapFactorMapsThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleOverlapFactorMaps", Key: "prop_2e18b5b8d9fa7f78",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). " +
			"∀K:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀p:num. " +
			"∀t c:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀k:morphism_triple(set(A), A → A). " +
			"∀j:num.",
		Hypotheses: []string{
			"t ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"c ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"«factor»(t, c, k)",
			"j ≤ p",
		},
		Conclusion: "«member»(t, j) = «member»(c, j) ∧ " +
			"(∀x:A. x ∈ «member»(c, j).source ⇒ «leg»(t, j).map(x) = k.map(«leg»(c, j).map(x)))",
		Abbrev: Abbrev{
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
		},
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		t, c *Expr[fieldEtaleOverlap],
		k *Expr[fieldEtaleArrow],
		j *Expr[Nat],
		tv, cv, factor, bound Fact,
	) {
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		g := a.TermAs[fieldEtaleArrow]("«leg»(c, j)")
		entries := a.Have(
			"pulling back keeps the member and composes the leg with k",
			"«member»(t, j) = «member»(c, j) ∧ «leg»(t, j) = field_etale_site(M, K).compose(«leg»(c, j), k)",
			By(tv, cv, factor, bound, cech_complex.OverlapPullIff.At(C, S, p, t, c, k)))
		leg := a.Have(
			"the leg of t is the composite arrow",
			"«leg»(t, j) = field_etale_site(M, K).compose(«leg»(c, j), k)",
			By(entries))
		target := a.Have(
			"the leg of c targets the source of its member",
			"«leg»(c, j).target = «member»(c, j).source",
			By(cv, bound, At(fieldEtaleOverlapLegs, M, K, S, p, c, j)))
		parts := a.Have(
			"the composed leg has the normalized composite map",
			"«leg»(t, j).map = normalize_on(«leg»(c, j).target, junk, k.map ∘ «leg»(c, j).map)",
			leg.Rw(),
			By(At(fieldEtaleCompositeParts, M, K, k, g)))
		a.Show(
			"on the member field the leg map is the ordinary composite",
			parts.Rw(),
			target.Rw(),
			Simp(Fwd(functions.NormalizeOnDef), Fwd(functions.ComposeApply)),
			By(entries))
	}),
})}

// fieldEtaleOverlapFactorGeneratedImage — the map of a factor of t into a
// generated tuple c carries the field of c onto the field the legs of t
// generate.
var fieldEtaleOverlapFactorGeneratedImage = fieldEtaleOverlapFactorGeneratedImageThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleOverlapFactorGeneratedImage", Key: "prop_45f6a651b2035367",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀p:num. " +
			"∀t c:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀k:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"t ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"c ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"«factor»(t, c, k)",
			"«W»(c) = «generated»(c, p)",
		},
		Conclusion: "image(k.map, «W»(c)) = «generated»(t, p)",
		Abbrev: Abbrev{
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
			{Name: "generators", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    ⋃{image(«leg»(t, j).map, «member»(t, j).source):set(A) | j:num | j ≤ p}"},
			{Name: "generated", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    field_adjoin(M, K, «generators»(t, p))"},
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
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		t, c *Expr[fieldEtaleOverlap],
		k *Expr[fieldEtaleArrow],
		base, tv, cv, factor, generated Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		W := a.TermAs[Set[A]]("«W»(c)")
		G := a.TermAs[Set[A]]("«generators»(c, p)")
		fn := a.TermAs[Fun[A, A]]("k.map")
		carrier := a.Have(
			"the field of c is an object containing K",
			"subfield(M, «W»(c)) ∧ K ⊆ «W»(c)",
			By(
				factor,
				At(FieldEtaleEndpoints, M, K, k),
				FieldEtaleArrowIff.At(M, K, k),
				FieldEtaleObjectIff.At(M, K, W)))
		fieldOn := a.Have(
			"the field of c carries its own field operations",
			"field_on(restrict_field(M, «W»(c)))",
			By(carrier, field.SubfieldFieldOn.Read(ambient).At(W)))
		lift := a.Have(
			"the map of k is a lift on the field of c",
			"k.map ∈ field_etale_lifts(M, K, «W»(c))",
			By(
				Normalized,
				ambient,
				factor,
				At(FieldEtaleEndpoints, M, K, k),
				At(FieldEtaleArrowEmbedding, M, K, k)))
		mapToM := a.Have(
			"the map of k embeds the restricted field into M and fixes K",
			"ring_homomorphism(field_ring(restrict_field(M, «W»(c))), field_ring(M), k.map) ∧ "+
				"(∀x:A. x ∈ K ⇒ k.map(x) = x)",
			BySets(a.Unfolded(lift, FieldEtaleLiftsDef), field.RestrictFieldRing.At(M, W)))
		inside := a.Have(
			"K and the generators lie in the restricted field",
			"K ⊆ restrict_field(M, «W»(c)).carrier ∧ «generators»(c, p) ⊆ restrict_field(M, «W»(c)).carrier",
			By(
				ambient,
				carrier,
				base,
				cv,
				At(fieldEtaleOverlapGeneratedObject, M, K, S, p, c),
				field.RestrictFieldDef.At(M, W)))
		onBase := a.Have(
			"the image of K is K, which the map of k fixes",
			"image(k.map, K) = K",
			BySets(mapToM))
		onLegs := a.Have(
			"the map of k carries the generators of c to those of t",
			"image(k.map, «generators»(c, p)) = «generators»(t, p)",
			Derive(func(b *Argument) {
				legMaps := b.Have(
					"each leg of t is the map of k after the leg of c",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j ≤ p",
						},
						Conclusion: "«member»(t, j) = «member»(c, j) ∧ " +
							"(∀x:A. x ∈ «member»(c, j).source ⇒ «leg»(t, j).map(x) = k.map(«leg»(c, j).map(x)))",
					},
					Derive(func(q *Argument) {
						j := q.FixAs[Nat]("j")
						bound := q.Assume()
						q.Show(
							"read the composed map at an element of the member field",
							By(tv, cv, factor, bound, At(fieldEtaleOverlapFactorMaps, M, K, S, p, t, c, k, j)))
					}))
				b.Show(
					"take the union of the images of those composed leg maps",
					BySets(legMaps, set_basic.InImage))
			}))
		sameAdjoin := a.Have(
			"the field generated inside the field of c is the same subfield",
			"field_adjoin(restrict_field(M, «W»(c)), K, «generators»(c, p)) = «generated»(c, p)",
			By(
				carrier,
				inside,
				field.RestrictFieldDef.At(M, W),
				algebraic_element.AdjoinInSubfield.Read(ambient).At(W, K, G)))
		transport := a.Have(
			"a field embedding takes a generated field to the field the images generate",
			"image(k.map, field_adjoin(restrict_field(M, «W»(c)), K, «generators»(c, p))) = "+
				"field_adjoin(M, image(k.map, K), image(k.map, «generators»(c, p)))",
			By(
				ambient,
				fieldOn,
				inside,
				mapToM,
				algebraic_element.FieldEmbeddingSubfieldsAdjoin.Read(fieldOn).At(M, fn)))
		a.Show(
			"so the map of k carries the field of c onto the field the legs of t generate",
			By(generated, sameAdjoin, onBase, onLegs, transport))
	}),
})}

// fieldEtaleOverlapFactorUnique — a tuple t factors into a generated tuple c
// by at most one arrow: two factors agree on K and on the images of the legs
// of c, which generate the field of c.
var fieldEtaleOverlapFactorUnique = fieldEtaleOverlapFactorUniqueThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleOverlapFactorUnique", Key: "prop_783986a6c46231d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀p:num. " +
			"∀t c:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀k l:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"t ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"c ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"«W»(c) = «generated»(c, p)",
			"«factor»(t, c, k)",
			"«factor»(t, c, l)",
		},
		Conclusion: "k = l",
		Abbrev: Abbrev{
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
			{Name: "generators", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    ⋃{image(«leg»(t, j).map, «member»(t, j).source):set(A) | j:num | j ≤ p}"},
			{Name: "generated", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    field_adjoin(M, K, «generators»(t, p))"},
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
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		t, c *Expr[fieldEtaleOverlap],
		k, l *Expr[fieldEtaleArrow],
		base, tv, cv, generated, kFactor, lFactor Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		W := a.TermAs[Set[A]]("«W»(c)")
		G := a.TermAs[Set[A]]("«generators»(c, p)")
		km := a.TermAs[Fun[A, A]]("k.map")
		lm := a.TermAs[Fun[A, A]]("l.map")
		ends := a.Have(
			"both arrows have the same source and the field of c as target",
			"k.source = l.source ∧ k.target = «W»(c) ∧ l.target = «W»(c)",
			By(
				Normalized,
				kFactor,
				lFactor,
				At(FieldEtaleEndpoints, M, K, k),
				At(FieldEtaleEndpoints, M, K, l)))
		fieldData := a.Have(
			"the field of c is a subfield containing K and the generators",
			"subfield(M, «W»(c)) ∧ K ⊆ «W»(c) ∧ «generators»(c, p) ⊆ «W»(c)",
			By(
				ambient,
				kFactor,
				ends,
				base,
				cv,
				FieldEtaleArrowIff.At(M, K, k),
				FieldEtaleObjectIff.At(M, K, W),
				At(fieldEtaleOverlapGeneratedObject, M, K, S, p, c)))
		lifts := a.Have(
			"both maps are lifts on the field of c",
			"k.map ∈ field_etale_lifts(M, K, «W»(c)) ∧ l.map ∈ field_etale_lifts(M, K, «W»(c))",
			By(
				Normalized,
				ambient,
				ends,
				kFactor,
				lFactor,
				At(FieldEtaleArrowEmbedding, M, K, k),
				At(FieldEtaleArrowEmbedding, M, K, l)))
		maps := a.Have(
			"both are normalized ring maps with equal values on K",
			"ring_homomorphism(«r»(«W»(c)), field_ring(M), k.map) ∧ "+
				"ring_homomorphism(«r»(«W»(c)), field_ring(M), l.map) ∧ "+
				"normalize_on(«W»(c), junk, k.map) = k.map ∧ "+
				"normalize_on(«W»(c), junk, l.map) = l.map ∧ "+
				"(∀x:A. x ∈ K ⇒ k.map(x) = l.map(x))",
			BySets(a.Unfolded(lifts, FieldEtaleLiftsDef)))
		agreement := a.Have(
			"both maps take each leg image of c to the same value of the leg of t",
			"∀j:num. "+
				"    j ≤ p ⇒ "+
				"    (∀x:A. x ∈ «member»(c, j).source ⇒ k.map(«leg»(c, j).map(x)) = l.map(«leg»(c, j).map(x)))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"the two compositions are evaluations of the leg of t",
					By(
						tv,
						cv,
						bound,
						kFactor,
						lFactor,
						At(fieldEtaleOverlapFactorMaps, M, K, S, p, t, c, k, j),
						At(fieldEtaleOverlapFactorMaps, M, K, S, p, t, c, l, j)))
			}))
		onGenerators := a.Have(
			"the two maps agree on the generators",
			"∀x:A. x ∈ «generators»(c, p) ⇒ k.map(x) = l.map(x)",
			BySets(agreement, set_basic.InImage))
		onField := a.Have(
			"so they agree throughout the field the generators generate",
			"∀x:A. x ∈ «W»(c) ⇒ k.map(x) = l.map(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				b.Show(
					"agreement on K and the leg images is agreement on the generated field",
					By(
						ambient,
						generated,
						member,
						fieldData,
						maps,
						onGenerators,
						algebraic_element.SubfieldMapsAgreeOnAdjoin.Read(ambient).At(M, W, K, G, km, lm, x)))
			}))
		same := a.Have(
			"normalized, the maps are equal as functions",
			"k.map = l.map",
			By(onField, maps, functions.NormalizeOnEqIff.At(W, a.TermAs[A]("junk"), km, lm)))
		a.Show(
			"the two ends and the map determine the arrow",
			By(Normalized, ends, same, category.MorphismTripleData.Ext))
	}),
})}

// fieldEtaleOverlapFactorsLinked — two generated tuples c and d that one
// tuple t factors into, by k and by l, are linked by a factor: the arrow n
// whose map is k⁻¹ ∘ l, so that n followed by k is l. The two maps have one
// image, the field the legs of t generate, so l factors through k; and each
// leg of c is the leg of d after n, since the two agree after k and the
// push along k is faithful.
var fieldEtaleOverlapFactorsLinked = fieldEtaleOverlapFactorsLinkedThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleOverlapFactorsLinked", Key: "prop_88f7b839dbc6af48",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀p:num. " +
			"∀t c d:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
			"∀k l:morphism_triple(set(A), A → A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"t ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"c ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"d ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			"«W»(c) = «generated»(c, p)",
			"«W»(d) = «generated»(d, p)",
			"«factor»(t, c, k)",
			"«factor»(t, d, l)",
		},
		Conclusion: "∃n:morphism_triple(set(A), A → A). «factor»(c, d, n)",
		Abbrev: Abbrev{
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
			{Name: "generators", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    ⋃{image(«leg»(t, j).map, «member»(t, j).source):set(A) | j:num | j ≤ p}"},
			{Name: "generated", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    field_adjoin(M, K, «generators»(t, p))"},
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
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		t, c, d *Expr[fieldEtaleOverlap],
		k, l *Expr[fieldEtaleArrow],
		base, tv, cv, dv, cGen, dGen, kFactor, lFactor Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		Wc := a.TermAs[Set[A]]("«W»(c)")
		Wd := a.TermAs[Set[A]]("«W»(d)")
		km := a.TermAs[Fun[A, A]]("k.map")
		lm := a.TermAs[Fun[A, A]]("l.map")
		junk := a.TermAs[A]("junk")
		cat := a.Have(
			"the field site is a category",
			"category(field_etale_site(M, K))",
			By(FieldEtaleCategory.Read(ambient).At(K)))
		ends := a.Have(
			"k and l are maps of the fields of c and of d",
			"k.target = «W»(c) ∧ l.target = «W»(d) ∧ l.source = k.source",
			By(
				Normalized,
				kFactor,
				lFactor,
				At(FieldEtaleEndpoints, M, K, k),
				At(FieldEtaleEndpoints, M, K, l)))
		objects := a.Have(
			"the fields of c and of d are objects containing K",
			"«W»(c) ∈ field_etale_site(M, K).objects ∧ "+
				"«W»(d) ∈ field_etale_site(M, K).objects ∧ "+
				"subfield(M, «W»(c)) ∧ "+
				"K ⊆ «W»(c) ∧ "+
				"K ⊆ «W»(d)",
			By(
				kFactor,
				lFactor,
				ends,
				FieldEtaleArrowIff.At(M, K, k),
				FieldEtaleArrowIff.At(M, K, l),
				FieldEtaleObjectIff.At(M, K, Wc),
				FieldEtaleObjectIff.At(M, K, Wd)))
		lifts := a.Have(
			"both maps are lifts on their fields",
			"k.map ∈ field_etale_lifts(M, K, «W»(c)) ∧ l.map ∈ field_etale_lifts(M, K, «W»(d))",
			By(
				Normalized,
				ambient,
				kFactor,
				lFactor,
				ends,
				At(FieldEtaleArrowEmbedding, M, K, k),
				At(FieldEtaleArrowEmbedding, M, K, l)))
		homs := a.Have(
			"so they are embeddings into M over K",
			"ring_homomorphism(«r»(«W»(c)), field_ring(M), k.map) ∧ "+
				"ring_homomorphism(«r»(«W»(d)), field_ring(M), l.map) ∧ "+
				"(∀x:A. x ∈ K ⇒ k.map(x) = l.map(x))",
			BySets(a.Unfolded(lifts, FieldEtaleLiftsDef)))
		sameImage := a.Have(
			"both maps carry their fields onto the field the legs of t generate",
			"image(k.map, «W»(c)) = image(l.map, «W»(d))",
			By(
				ambient,
				base,
				tv,
				cv,
				dv,
				kFactor,
				lFactor,
				cGen,
				dGen,
				At(fieldEtaleOverlapFactorGeneratedImage, M, K, S, p, t, c, k),
				At(fieldEtaleOverlapFactorGeneratedImage, M, K, S, p, t, d, l)))
		images := a.Have(
			"so the image of l lies in the image of k",
			"image(l.map, «W»(d)) ⊆ image(k.map, «W»(c))",
			BySets(sameImage))
		u, uDef := a.LetAs[Fun[A, A]]("u", "λx:A. inverse_on(«W»(c), k.map, l.map(x))")
		factorization := a.Conjuncts(
			a.Have(
				"so l factors through k: u embeds the field of d into that of c over K, and k after u is l",
				"ring_homomorphism(«r»(«W»(d)), «r»(«W»(c)), u) ∧ "+
					"(∀x:A. x ∈ «W»(d) ⇒ k.map(u(x)) = l.map(x)) ∧ "+
					"(∀x:A. x ∈ K ⇒ u(x) = x)",
				By(
					uDef,
					ambient,
					objects,
					homs,
					images,
					algebraic_element.FieldEmbeddingFactorsThrough.Read(ambient).At(M, Wc, Wd, K, km, lm))),
			"u is an embedding of the field of d into that of c",
			"k after u is l on the field of d",
			"u fixes K")
		uHom, kAfterU, uFixes := factorization[0], factorization[1], factorization[2]
		n, nDef := a.LetAs[fieldEtaleArrow]("n", "field_etale_morphism(«W»(c), «W»(d), u)")
		parts := a.Have(
			"n runs from the field of c to that of d, with u normalized as its map",
			"n.source = «W»(c) ∧ n.target = «W»(d) ∧ n.map = normalize_on(«W»(d), junk, u)",
			By(Normalized, nDef, At(fieldEtaleMorphismParts, Wc, Wd, u)))
		mapForm := a.Have(
			"the map of n is u normalized",
			"n.map = normalize_on(«W»(d), junk, u)",
			By(parts))
		normalized := a.Have(
			"normalizing u keeps the embedding and its values on K",
			"ring_homomorphism(«r»(«W»(d)), «r»(«W»(c)), n.map) ∧ "+
				"(∀x:A. x ∈ K ⇒ n.map(x) = x) ∧ "+
				"normalize_on(«W»(d), junk, n.map) = n.map",
			mapForm.Rw(),
			SplitConjAll(
				Case(
					"normalizing keeps the ring homomorphism",
					By(
						uHom,
						ring_homomorphism.RingHomNormalize.At(
							a.TermAs[RingOps[A]]("«r»(«W»(d))"), a.TermAs[RingOps[A]]("«r»(«W»(c))"), junk, u))),
				Case(
					"the normalized map still fixes K",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						member := b.Assume()
						inD := b.Have(
							"K lies in the field of d",
							"x ∈ «W»(d)",
							BySets(objects, member))
						b.Show(
							"normalizing does not change the value at x",
							By(inD, member, uFixes.At(x), functions.NormalizeOnIn.At(Wd, junk, u, x)))
					})),
				Case(
					"normalizing again changes nothing",
					By(functions.NormalizeOnIdempotent.At(Wd, junk, u)))))
		arrow := a.Have(
			"n is an arrow from the field of c to that of d",
			"n ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_site(M, K).source(n) = «W»(c) ∧ "+
				"field_etale_site(M, K).target(n) = «W»(d)",
			By(parts, normalized, objects, FieldEtaleArrowIff.At(M, K, n), At(FieldEtaleEndpoints, M, K, n)))
		onD := a.Have(
			"k after n agrees with l on the field of d",
			"∀x:A. x ∈ «W»(d) ⇒ k.map(n.map(x)) = l.map(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inD := b.Assume()
				b.Show(
					"on the field of d the map of n is u",
					By(inD, parts, kAfterU.At(x), functions.NormalizeOnIn.At(Wd, junk, u, x)))
			}))
		sameMap := a.Have(
			"so the two maps agree once normalized off the field of d",
			"normalize_on(«W»(d), junk, k.map ∘ n.map) = normalize_on(«W»(d), junk, l.map)",
			Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
			By(onD))
		lNormalized := a.Have(
			"l is normalized off the field of d",
			"normalize_on(«W»(d), junk, l.map) = l.map",
			By(lFactor, ends, FieldEtaleArrowIff.At(M, K, l)))
		composite := a.Conjuncts(
			At(fieldEtaleCompositeParts, M, K, k, n),
			"n followed by k starts where k does",
			"it ends where n does",
			"its map applies the map of n, then that of k")
		startsAt, endsAt, compositeMap := composite[0], composite[1], composite[2]
		sameAsL := a.Have(
			"so n followed by k has the map of l",
			"field_etale_site(M, K).compose(n, k).map = l.map",
			By(compositeMap, parts, sameMap, lNormalized))
		nThenK := a.Have(
			"n followed by k is l",
			"field_etale_site(M, K).compose(n, k) = l",
			By(
				startsAt,
				endsAt,
				sameAsL,
				parts,
				ends,
				At(
					category.MorphismTripleData.Ext,
					a.TermAs[fieldEtaleArrow]("field_etale_site(M, K).compose(n, k)"),
					l)))
		kLift := a.Have(
			"the map of k is a lift on the field of c",
			"k.map ∈ field_etale_lifts(M, K, «W»(c))",
			By(lifts))
		entries := a.Have(
			"c has the members of d and its legs are those of d after n",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "«member»(c, j) = «member»(d, j) ∧ " +
					"«leg»(c, j) = field_etale_site(M, K).compose(«leg»(d, j), n)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				g := b.TermAs[fieldEtaleArrow]("«leg»(c, j)")
				h := b.TermAs[fieldEtaleArrow]("«leg»(d, j)")
				hn := b.TermAs[fieldEtaleArrow]("field_etale_site(M, K).compose(«leg»(d, j), n)")
				cLeg := b.Have(
					"the leg of c runs from its field to the member source",
					"«leg»(c, j) ∈ field_etale_site(M, K).morphisms ∧ "+
						"«leg»(c, j).target = «member»(c, j).source ∧ "+
						"«leg»(c, j).source = «W»(c)",
					By(cv, bound, At(fieldEtaleOverlapLegs, M, K, S, p, c, j)))
				dLeg := b.Have(
					"the leg of d runs from its field to the member source",
					"«leg»(d, j) ∈ field_etale_site(M, K).morphisms ∧ "+
						"«leg»(d, j).target = «member»(d, j).source ∧ "+
						"«leg»(d, j).source = «W»(d)",
					By(dv, bound, At(fieldEtaleOverlapLegs, M, K, S, p, d, j)))
				cEntry := b.Have(
					"t has the members of c and the legs of c after k",
					"«member»(t, j) = «member»(c, j) ∧ «leg»(t, j) = field_etale_site(M, K).compose(«leg»(c, j), k)",
					By(tv, cv, kFactor, bound, cech_complex.OverlapPullIff.At(C, S, p, t, c, k)))
				dEntry := b.Have(
					"t has the members of d and the legs of d after l",
					"«member»(t, j) = «member»(d, j) ∧ «leg»(t, j) = field_etale_site(M, K).compose(«leg»(d, j), l)",
					By(tv, dv, lFactor, bound, cech_complex.OverlapPullIff.At(C, S, p, t, d, l)))
				through := b.Have(
					"the leg of d after n is an arrow from the field of c",
					"field_etale_site(M, K).compose(«leg»(d, j), n) ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).source(field_etale_site(M, K).compose(«leg»(d, j), n)) = «W»(c) ∧ "+
						"field_etale_site(M, K).target(field_etale_site(M, K).compose(«leg»(d, j), n)) = "+
						"«leg»(d, j).target",
					By(
						arrow,
						dLeg,
						At(FieldEtaleEndpoints, M, K, h),
						category.CompositeMorphism.Read(cat).AsFact().At(n, h)))
				composable := b.Have(
					"k, n and the leg of d compose in turn",
					"k ∈ field_etale_site(M, K).morphisms ∧ "+
						"n ∈ field_etale_site(M, K).morphisms ∧ "+
						"«leg»(d, j) ∈ field_etale_site(M, K).morphisms ∧ "+
						"field_etale_site(M, K).target(k) = field_etale_site(M, K).source(n) ∧ "+
						"field_etale_site(M, K).target(n) = field_etale_site(M, K).source(«leg»(d, j))",
					By(Normalized, kFactor, arrow, dLeg, At(FieldEtaleEndpoints, M, K, h)))
				rebracket := b.Have(
					"composition associates",
					"field_etale_site(M, K).compose(«leg»(d, j), field_etale_site(M, K).compose(n, k)) = "+
						"field_etale_site(M, K).compose(field_etale_site(M, K).compose(«leg»(d, j), n), k)",
					By(composable, category.Assoc.Read(cat).AsFact().At(k, n, h)))
				afterK := b.Have(
					"after k, both give the leg of t",
					"field_etale_site(M, K).compose(«leg»(c, j), k) = "+
						"field_etale_site(M, K).compose(field_etale_site(M, K).compose(«leg»(d, j), n), k)",
					By(Normalized, cEntry, dEntry, nThenK, rebracket))
				cPush := b.Have(
					"pushing the map of k along the leg of c is the map of the leg after k",
					"field_etale_push(«leg»(c, j), k.map) = field_etale_site(M, K).compose(«leg»(c, j), k).map",
					By(FieldEtalePushDef.At(g, km), At(fieldEtaleCompositeParts, M, K, k, g)))
				dPush := b.Have(
					"and likewise along the leg of d after n",
					"field_etale_push(field_etale_site(M, K).compose(«leg»(d, j), n), k.map) = "+
						"field_etale_site(M, K).compose(field_etale_site(M, K).compose(«leg»(d, j), n), k).map",
					By(FieldEtalePushDef.At(hn, km), At(fieldEtaleCompositeParts, M, K, k, hn)))
				pushes := b.Have(
					"so both push the map of k to one lift",
					"field_etale_push(«leg»(c, j), k.map) = "+
						"field_etale_push(field_etale_site(M, K).compose(«leg»(d, j), n), k.map)",
					By(Normalized, cPush, dPush, afterK))
				sameMember := b.Have(
					"c and d have the member of t",
					"«member»(c, j) = «member»(d, j)",
					By(Normalized, cEntry, dEntry))
				b.Show(
					"the push along a lift is faithful",
					By(
						sameMember,
						cLeg,
						dLeg,
						through,
						kLift,
						pushes,
						At(FieldEtaleEndpoints, M, K, hn),
						FieldEtalePushFaithful.Read(ambient).At(K, g, hn, km)))
			}))
		a.Take(n)
		a.Show(
			"n factors c through d",
			By(arrow, cv, dv, entries, cech_complex.OverlapPullIff.At(C, S, p, c, d, n)))
	}),
})}

// fieldEtaleOverlapDecomposition — the tuples of each degree over a family
// of the field site have a decomposition: the generated tuples meet the
// three conditions of cech_complex's criterion, by the core, uniqueness and
// linking above.
var fieldEtaleOverlapDecomposition = fieldEtaleOverlapDecompositionThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleOverlapDecomposition", Key: "prop_115b5b3a7931fd47",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K:set(A). ∀S:set(morphism_triple(set(A), A → A)). ∀p:num.",
		Hypotheses: []string{"subfield(M, K)"},
		Conclusion: "∃N:set( " +
			"        prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A)))). " +
			"    overlap_decomposition(field_etale_site(M, K), S, p, N)",
		Abbrev: Abbrev{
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
			{Name: "generators", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    ⋃{image(«leg»(t, j).map, «member»(t, j).source):set(A) | j:num | j ≤ p}"},
			{Name: "generated", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    field_adjoin(M, K, «generators»(t, p))"},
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
			{Name: "core", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    c ∈ overlap_tuples(field_etale_site(M, K), S, p) ∧ " +
				"    «W»(c) = «generated»(c, p) ∧ " +
				"    «W»(c) = «generated»(t, p) ∧ " +
				"    k = field_etale_morphism(«W»(t), «W»(c), λx:A. x) ∧ " +
				"    «factor»(t, c, k)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		base Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		R, generatedTuples := a.LetAs[Set[fieldEtaleOverlap]](
			"R",
			"{c:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))) | "+
				"    c ∈ overlap_tuples(field_etale_site(M, K), S, p) ∧ «W»(c) = «generated»(c, p)}")
		inTuples := a.Have(
			"the generated tuples are tuples",
			"R ⊆ overlap_tuples(field_etale_site(M, K), S, p)",
			BySets(generatedTuples))
		reached := a.Have(
			"every tuple factors into a generated tuple, its core",
			Statement{
				Binders: "∀t:prod(num, " +
					"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))).",
				Hypotheses: []string{"t ∈ overlap_tuples(field_etale_site(M, K), S, p)"},
				Conclusion: "∃c:prod(num, " +
					"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
					"∃k:morphism_triple(set(A), A → A). " +
					"    c ∈ R ∧ «factor»(t, c, k)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[fieldEtaleOverlap]("t")
				tuple := b.Assume()
				c, k, core := b.Obtain2As[fieldEtaleOverlap, fieldEtaleArrow](
					"take the generated core of t",
					"∃c:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
						"∃k:morphism_triple(set(A), A → A). "+
						"    «core»(t, c, k)",
					By(ambient, base, tuple, At(fieldEtaleOverlapCore, M, K, S, p, t)))
				b.Take(c)
				b.Take(k)
				b.Show(
					"the core is a generated tuple that t factors into",
					BySets(generatedTuples, core))
			}))
		unique := a.Have(
			"a factor into a generated tuple is unique",
			Statement{
				Binders: "∀t c:prod(num, " +
					"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
					"∀k l:morphism_triple(set(A), A → A).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(field_etale_site(M, K), S, p)",
					"c ∈ R",
					"«factor»(t, c, k)",
					"«factor»(t, c, l)",
				},
				Conclusion: "k = l",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[fieldEtaleOverlap]("t")
				c := b.FixAs[fieldEtaleOverlap]("c")
				k := b.FixAs[fieldEtaleArrow]("k")
				l := b.FixAs[fieldEtaleArrow]("l")
				given := b.Assume()
				generated := b.Have(
					"c is a generated tuple",
					"c ∈ overlap_tuples(field_etale_site(M, K), S, p) ∧ «W»(c) = «generated»(c, p)",
					BySets(generatedTuples, given))
				b.Show(
					"the two factors agree on the generators",
					By(ambient, base, given, generated, At(fieldEtaleOverlapFactorUnique, M, K, S, p, t, c, k, l)))
			}))
		linked := a.Have(
			"two generated tuples one tuple factors into are linked by a factor",
			Statement{
				Binders: "∀t c d:prod(num, " +
					"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
					"∀k l:morphism_triple(set(A), A → A).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(field_etale_site(M, K), S, p)",
					"c ∈ R",
					"d ∈ R",
					"«factor»(t, c, k)",
					"«factor»(t, d, l)",
				},
				Conclusion: "∃n:morphism_triple(set(A), A → A). «factor»(c, d, n)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[fieldEtaleOverlap]("t")
				c := b.FixAs[fieldEtaleOverlap]("c")
				d := b.FixAs[fieldEtaleOverlap]("d")
				k := b.FixAs[fieldEtaleArrow]("k")
				l := b.FixAs[fieldEtaleArrow]("l")
				given := b.Assume()
				generated := b.Have(
					"c and d are generated tuples",
					"c ∈ overlap_tuples(field_etale_site(M, K), S, p) ∧ "+
						"«W»(c) = «generated»(c, p) ∧ "+
						"d ∈ overlap_tuples(field_etale_site(M, K), S, p) ∧ "+
						"«W»(d) = «generated»(d, p)",
					BySets(generatedTuples, given))
				b.Show(
					"k⁻¹ after l links them",
					By(ambient, base, given, generated, At(fieldEtaleOverlapFactorsLinked, M, K, S, p, t, c, d, k, l)))
			}))
		a.Show(
			"cech_complex's criterion picks one generated tuple per class",
			By(
				inTuples,
				reached,
				unique,
				linked,
				FieldEtaleCategory.Read(ambient).At(K),
				cech_complex.OverlapDecompositionCriterion.At(C, S, p, R)))
	}),
})}

// fieldEtaleComponentsGenerated — every component c of every decomposition
// is a generated tuple: c factors through its core d and the core through a
// component, so the composite is the identity of the field of c; the field
// of c then lies in the core field, which lies in it.
var fieldEtaleComponentsGenerated = fieldEtaleComponentsGeneratedThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleComponentsGenerated", Key: "prop_a3e45bedf2439c2a",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀S:set(morphism_triple(set(A), A → A)). " +
			"∀p:num. " +
			"∀N:set(prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A)))). " +
			"∀c:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))).",
		Hypotheses: []string{
			"subfield(M, K)",
			"overlap_decomposition(field_etale_site(M, K), S, p, N)",
			"c ∈ N",
		},
		Conclusion: "«W»(c) = «generated»(c, p)",
		Abbrev: Abbrev{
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
			{Name: "generators", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    ⋃{image(«leg»(t, j).map, «member»(t, j).source):set(A) | j:num | j ≤ p}"},
			{Name: "generated", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λp:num. " +
				"    field_adjoin(M, K, «generators»(t, p))"},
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
			{Name: "core", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). " +
				"λk:morphism_triple(set(A), A → A). " +
				"    c ∈ overlap_tuples(field_etale_site(M, K), S, p) ∧ " +
				"    «W»(c) = «generated»(c, p) ∧ " +
				"    «W»(c) = «generated»(t, p) ∧ " +
				"    k = field_etale_morphism(«W»(t), «W»(c), λx:A. x) ∧ " +
				"    «factor»(t, c, k)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		S *Expr[Set[fieldEtaleArrow]],
		p *Expr[Nat],
		N *Expr[Set[fieldEtaleOverlap]],
		c *Expr[fieldEtaleOverlap],
		base, decomposition, component Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		cat := a.Have(
			"the field site is a category",
			"category(field_etale_site(M, K))",
			By(FieldEtaleCategory.Read(ambient).At(K)))
		parts := a.Conjuncts(
			a.Unfolded(decomposition, cech_complex.OverlapDecompositionDef),
			"the components are tuples",
			"every tuple factors uniquely through a component")
		components, factorsUniquely := parts[0], parts[1]
		cv := a.Have(
			"c is a tuple",
			"c ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			BySets(components, component))
		d, k, inclusion := a.Obtain2As[fieldEtaleOverlap, fieldEtaleArrow](
			"take the generated core of c and its inclusion arrow",
			"∃d:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
				"∃k:morphism_triple(set(A), A → A). "+
				"    «core»(c, d, k)",
			By(ambient, base, cv, At(fieldEtaleOverlapCore, M, K, S, p, c)))
		dTuple := a.Have(
			"the core is a tuple",
			"d ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			By(inclusion))
		e, l, factor := a.Obtain2As[fieldEtaleOverlap, fieldEtaleArrow](
			"factor the core through a component of the decomposition",
			"∃e:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
				"∃l:morphism_triple(set(A), A → A). "+
				"    e ∈ N ∧ "+
				"    «factor»(d, e, l) ∧ "+
				"    (∀u:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
				"    ∀n:morphism_triple(set(A), A → A). "+
				"        u ∈ N ∧ «factor»(d, u, n) ⇒ u = e ∧ n = l)",
			By(dTuple, factorsUniquely.At(d)))
		ev := a.Have(
			"that component is a tuple",
			"e ∈ overlap_tuples(field_etale_site(M, K), S, p)",
			BySets(components, factor))
		composite := a.Have(
			"c factors through e via the core",
			"«factor»(c, e, field_etale_site(M, K).compose(l, k))",
			By(
				cat,
				inclusion,
				factor,
				ev,
				category.CompositeMorphism.Read(cat).AsFact().At(k, l),
				cech_complex.OverlapPullCompose.At(C, S, p, e, l, k)))
		object := a.Have(
			"the field of c is an object",
			"«W»(c) ∈ field_etale_site(M, K).objects",
			By(cat, cv, cech_complex.OverlapSourceObject.At(C, S, p, c)))
		identity := a.Have(
			"c also factors through itself by its identity",
			"«factor»(c, c, field_etale_site(M, K).identity(«W»(c)))",
			By(
				cat,
				cv,
				object,
				category.IdentityMorphism.Read(cat).AsFact().At(a.TermAs[Set[A]]("«W»(c)")),
				cech_complex.OverlapPullIdentity.At(C, S, p, c)))
		_, _, reference := a.Obtain2As[fieldEtaleOverlap, fieldEtaleArrow](
			"read the unique factorization of c",
			"∃f:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
				"∃m:morphism_triple(set(A), A → A). "+
				"    f ∈ N ∧ "+
				"    «factor»(c, f, m) ∧ "+
				"    (∀u:prod(num, num → prod(morphism_triple(set(A), A → A), morphism_triple(set(A), A → A))). "+
				"    ∀n:morphism_triple(set(A), A → A). "+
				"        u ∈ N ∧ «factor»(c, u, n) ⇒ u = f ∧ n = m)",
			By(cv, factorsUniquely.At(c)))
		referenceParts := a.Conjuncts(
			reference,
			"the component of c",
			"its factor is an arrow",
			"the factor leaves the field of c",
			"the factor enters the field of the component",
			"c is the pullback of the component",
			"no other component and factor do so")
		onlyFactor := referenceParts[5]
		same := a.Have(
			"the component through the core is c and its factor is the identity",
			"e = c ∧ field_etale_site(M, K).compose(l, k) = field_etale_site(M, K).identity(«W»(c))",
			By(
				component,
				factor,
				composite,
				identity,
				onlyFactor.At(e, a.TermAs[fieldEtaleArrow]("field_etale_site(M, K).compose(l, k)")),
				onlyFactor.At(c, a.TermAs[fieldEtaleArrow]("field_etale_site(M, K).identity(«W»(c))"))))
		rangeInCore := a.Have(
			"the arrow from the core embeds the field of c into the core field",
			"image(l.map, «W»(c)) ⊆ «W»(d)",
			By(ambient, factor, same, At(FieldEtaleEndpoints, M, K, l), At(FieldEtaleArrowEmbedding, M, K, l)))
		Wc := a.TermAs[Set[A]]("«W»(c)")
		Wd := a.TermAs[Set[A]]("«W»(d)")
		id := a.TermAs[Fun[A, A]]("λx:A. x")
		maps := a.Have(
			"the composite through the core normalizes to the identity map of the field of c",
			"normalize_on(«W»(c), junk, k.map ∘ l.map) = «inclusion of»(«W»(c))",
			Derive(func(b *Argument) {
				identityMap := b.Have(
					"the identity of the field site has the normalized inclusion as map",
					"field_etale_site(M, K).identity(«W»(c)).map = «inclusion of»(«W»(c))",
					Simp(Fwd(FieldEtaleSiteDef), Fwd(category.CategoryFromHomOperations)),
					BySets())
				target := b.Have(
					"the field of c is the domain of the map of l",
					"l.target = «W»(c)",
					By(factor, same, At(FieldEtaleEndpoints, M, K, l)))
				compositeMap := b.Have(
					"read the composite's normalized field map",
					"field_etale_site(M, K).compose(l, k).map = normalize_on(«W»(c), junk, k.map ∘ l.map)",
					target.RwRev(),
					By(At(fieldEtaleCompositeParts, M, K, k, l)))
				identityArrow := b.Have(
					"the composite arrow is the identity",
					"field_etale_site(M, K).compose(l, k) = field_etale_site(M, K).identity(«W»(c))",
					By(same))
				b.Show(
					"equal arrows have equal maps",
					compositeMap.RwRev(),
					identityMap.RwRev(),
					identityArrow.Rw(),
					Basic())
			}))
		into := a.Have(
			"each element of the field of c already lies in the core field",
			"«W»(c) ⊆ «W»(d)",
			Derive(func(b *Argument) {
				eval := b.Have(
					"composing the two field maps fixes the field of c",
					"∀x:A. x ∈ «W»(c) ⇒ k.map(l.map(x)) = x",
					maps.Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
					By(maps))
				inclusionArrow := b.Have(
					"k is the arrow of the inclusion",
					"k = field_etale_morphism(«W»(c), «W»(d), λx:A. x)",
					By(inclusion))
				kMap := b.Have(
					"k has the normalized inclusion as its map",
					"k.map = «inclusion of»(«W»(d))",
					inclusionArrow.Rw(),
					By(At(fieldEtaleMorphismParts, Wc, Wd, id)))
				fixes := b.Have(
					"the inclusion fixes the core field pointwise",
					"∀x:A. x ∈ «W»(d) ⇒ k.map(x) = x",
					kMap.Rw(),
					Derive(func(q *Argument) {
						x := q.FixAs[A]("x")
						member := q.Assume()
						q.Show(
							"normalizing leaves each point of the domain fixed",
							By(member, functions.NormalizeOnIn.At(Wd, q.TermAs[A]("junk"), id, x)))
					}))
				b.Show(
					"l takes values in the core and k fixes each of them",
					BySets(rangeInCore, eval, fixes))
			}))
		coreField := a.Have(
			"the core field is the field the legs of c generate",
			"«W»(d) = «generated»(c, p)",
			By(inclusion))
		under := a.Have(
			"the core lies inside the field of c",
			"«W»(d) ⊆ «W»(c)",
			coreField.Rw(),
			By(ambient, base, cv, At(fieldEtaleOverlapGeneratedObject, M, K, S, p, c)))
		a.Show(
			"the core field lies in the field of c and contains it, so the component is generated",
			coreField.RwRev(),
			BySets(into, under))
	}),
})}
