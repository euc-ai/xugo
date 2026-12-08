package field_etale_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

type fieldStalkTriple = Prod[Set[A], Prod[Fun[A, A], D]]
type fieldStalkValue = Set[fieldStalkTriple]

// fieldEtaleLiftSeparableRange — a lift of an object of the field site takes
// its values in the separable closure of any object E.
var fieldEtaleLiftSeparableRange = fieldEtaleLiftSeparableRangeThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleLiftSeparableRange",
	Key:  "prop_8d2c9661b7d4abf3",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E U:set(A). ∀x:(A → A).",
		Hypotheses: []string{
			"subfield(M, K)",
			"E ∈ field_etale_site(M, K).objects",
			"U ∈ field_etale_site(M, K).objects",
			"x ∈ field_etale_lifts(M, K, U)",
		},
		Conclusion: "image(x, U) ⊆ separable_closure(M, E)",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, E, U *Expr[Set[A]],
		x *Arrow[A, A],
		base, eo, uo, lift Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		im := a.TermAs[Set[A]]("image(x, U)")
		eFields := a.Have(
			"E is a subfield containing K",
			"subfield(M, E) ∧ K ⊆ E",
			By(eo, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		image := a.Have(
			"the image of the lift is an object",
			"image(x, U) ∈ field_etale_site(M, K).objects",
			By(base, uo, lift, field_etale_site.FieldEtaleImageObject.Read(ambient).At(K, U, x)))
		imageField := a.Conjuncts(
			a.Have(
				"the image is a subfield separable over K",
				"subfield(M, image(x, U)) ∧ (∀y:A. y ∈ image(x, U) ⇒ separable_over(M, K, y))",
				By(image, field_etale_site.FieldEtaleObjectIff.At(M, K, im))),
			"the image is a subfield",
			"its members are separable over K")
		inhabits := a.Have(
			"the image lies in M",
			"image(x, U) ⊆ M.carrier",
			By(imageField[0], field.SubfieldSubset.At(M, im)))
		separable := a.Have(
			"each value of x is separable over E",
			"∀y:A. y ∈ image(x, U) ⇒ y ∈ M.carrier ∧ separable_over(M, E, y)",
			Derive(func(b *Argument) {
				y := b.FixAs[A]("y")
				given := b.Assume()
				carrier := b.Have(
					"y lies in M",
					"y ∈ M.carrier",
					BySets(given, inhabits))
				b.Show(
					"separability over K passes to E above it",
					By(
						ambient,
						base,
						eFields,
						carrier,
						given,
						imageField[1].At(y),
						galois_correspondence.SeparableTower.Read(ambient).At(K, E, b.MemberOf[on.M](y, carrier))))
			}))
		a.Show(
			"the image lies in the separable closure of E",
			Simp(Fwd(separable_closure.SeparableClosureDef)),
			BySets(separable))
	}),
})}

// fieldEtaleLiftActionPreserves — an automorphism of the separable closure of
// an object E over E moves a lift to a lift.
var fieldEtaleLiftActionPreserves = fieldEtaleLiftActionPreservesThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleLiftActionPreserves",
	Key:  "prop_94fcfdb016fdf089",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E U:set(A). ∀p:permutation(A). ∀x:(A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"E ∈ field_etale_site(M, K).objects",
			"U ∈ field_etale_site(M, K).objects",
			"p ∈ «abs».carrier",
			"x ∈ field_etale_lifts(M, K, U)",
		},
		Conclusion: "field_etale_lift_action(p, U, x) ∈ field_etale_lifts(M, K, U)",
		Abbrev:     Abbrev{{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"}},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, E, U *Expr[Set[A]],
		p *Expr[Permutation[A]],
		x *Arrow[A, A],
		closed, base, eo, uo, member, lift Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, E)")
		ru := a.TermAs[RingOps[A]]("«r»(U)")
		rs := a.TermAs[RingOps[A]]("«r»(separable_closure(M, E))")
		R := a.TermAs[RingOps[A]]("field_ring(M)")
		perm := a.TermAs[Fun[A, A]]("permutation_map(p)")
		id := a.TermAs[Fun[A, A]]("λa:A. a")
		eField := a.Have(
			"E is a subfield containing K",
			"subfield(M, E) ∧ K ⊆ E",
			By(eo, field_etale_site.FieldEtaleObjectIff.At(M, K, E)))
		uField := a.Have(
			"U contains K",
			"K ⊆ U",
			By(uo, field_etale_site.FieldEtaleObjectIff.At(M, K, U)))
		sepField := a.Have(
			"the separable closure is a subfield",
			"subfield(M, separable_closure(M, E))",
			By(closed, eField, separable_closure.SeparableClosureUnion.Read(ambient).At(E)))
		sepRing := a.Have(
			"the separable closure is a subring of M",
			"subring(field_ring(M), separable_closure(M, E))",
			By(sepField, field.SubfieldSubring.Read(ambient).At(S)))
		lifts := a.Conjuncts(
			a.Have(
				"x is a normalized embedding of U over K",
				"ring_homomorphism(«r»(U), field_ring(M), x) ∧ "+
					"(∀a:A. a ∈ K ⇒ x(a) = a) ∧ "+
					"normalize_on(U, junk, x) = x",
				BySets(a.Unfolded(lift, field_etale_site.FieldEtaleLiftsDef))),
			"x is a ring homomorphism",
			"x fixes K",
			"x is normalized")
		rangeFact := a.Have(
			"x takes its values in the separable closure",
			"image(x, U) ⊆ separable_closure(M, E)",
			By(ambient, base, eo, uo, lift, At(fieldEtaleLiftSeparableRange, M, K, E, U, x)))
		core := a.Have(
			"x is an embedding into the separable closure",
			"ring_homomorphism(«r»(U), «r»(separable_closure(M, E)), x)",
			BySets(
				lifts[0],
				sepRing,
				rangeFact,
				ring_homomorphism.RingHomCorestrict.At(ru, R, x, S),
				module_record.RestrictRingDef))
		pAut := a.Have(
			"p is an automorphism of the separable closure over E",
			"p ∈ field_automorphisms(M, E, separable_closure(M, E))",
			By(member, field_automorphism.GaloisGroupCarrier.At(M, E, S)))
		pHom := a.Have(
			"p is a ring homomorphism of the separable closure",
			"ring_homomorphism(«r»(separable_closure(M, E)), «r»(separable_closure(M, E)), permutation_map(p))",
			By(
				sepField,
				pAut,
				field.RestrictFieldRing.At(M, S),
				field_automorphism.AutomorphismRingHomomorphism.Read(ambient).At(E, S, p)))
		raw := a.TermAs[Fun[A, A]]("λa:A. permutation_map(p, x(a))")
		composed := a.Have(
			"p after x is an embedding into the separable closure",
			"ring_homomorphism(«r»(U), «r»(separable_closure(M, E)), λa:A. permutation_map(p, x(a)))",
			By(core, pHom, ring_homomorphism.RingHomCompose.At(ru, rs, rs, x, perm)))
		wide := a.Have(
			"p after x is an embedding into M",
			"ring_homomorphism(«r»(U), field_ring(M), λa:A. permutation_map(p, x(a)))",
			By(
				sepField,
				composed,
				ring_homomorphism.SubfieldInclusionHom.Read(ambient).At(S),
				ring_homomorphism.RingHomCompose.At(ru, rs, R, raw, id)))
		composite := a.Have(
			"the composite applies p to each value of x",
			"permutation_map(p) ∘ x = (λa:A. permutation_map(p, x(a)))",
			Funext(),
			Simp(Fwd(functions.ComposeApply)),
			Basic())
		hom := a.Have(
			"the normalized composite is a ring homomorphism",
			"ring_homomorphism(«r»(U), field_ring(M), normalize_on(U, junk, permutation_map(p) ∘ x))",
			composite.Rw(),
			By(
				wide,
				module_record.RestrictRingDef,
				ring_homomorphism.RingHomNormalize.At(ru, R, a.TermAs[A]("junk"), raw)))
		fixed := a.Have(
			"p fixes E",
			"∀a:A. a ∈ E ⇒ permutation_map(p, a) = a",
			BySets(a.Unfolded(pAut, field_automorphism.FieldAutomorphismsDef)))
		fixesBase := a.Have(
			"the normalized composite fixes K",
			"∀a:A. a ∈ K ⇒ normalize_on(U, junk, permutation_map(p) ∘ x, a) = a",
			Derive(func(b *Argument) {
				u := b.FixAs[A]("a")
				inside := b.Assume()
				b.Show(
					"x and p fix the members of K",
					Simp(Fwd(functions.ComposeApply)),
					BySets(inside, eField, uField, lifts[1].At(u), fixed.At(u), functions.NormalizeOnIn))
			}))
		a.Show(
			"p moves x to a normalized embedding of U over K",
			Simp(Fwd(FieldEtaleLiftActionDef), Fwd(field_etale_site.FieldEtaleLiftsDef)),
			BySets(hom, fixesBase, functions.NormalizeOnIdempotent))
	}),
})}

// fieldEtaleLiftActionComposition — the action on lifts takes products to
// composites and the identity to normalization.
var fieldEtaleLiftActionComposition = fieldEtaleLiftActionCompositionThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleLiftActionComposition",
	Key:  "prop_293fa7cdd2594b9d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀E U:set(A). ∀p q:permutation(A). ∀x:(A → A).",
		Conclusion: "field_etale_lift_action(«abs».mul(p, q), U, x) = " +
			"field_etale_lift_action(p, U, field_etale_lift_action(q, U, x)) ∧ " +
			"field_etale_lift_action(«abs».one, U, x) = normalize_on(U, junk, x)",
		Abbrev: Abbrev{{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"}},
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		E, U *Expr[Set[A]],
		p, q *Expr[Permutation[A]],
		x *Arrow[A, A],
	) {
		product := a.Have(
			"the product applies q and then p",
			"∀a:A. permutation_map(«abs».mul(p, q), a) = permutation_map(p, permutation_map(q, a))",
			Simp(
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef),
				Fwd(symmetric_group.PermutationGroupDef)),
			By(At(symmetric_group.MapCompose, p, q)))
		ident := a.Have(
			"the identity fixes every point",
			"∀a:A. permutation_map(«abs».one, a) = a",
			Simp(
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(group.RestrictGroupDef),
				Fwd(symmetric_group.PermutationGroupDef)),
			By(symmetric_group.MapIdentity))
		a.Show(
			"composition and the identity pass to normalized maps",
			Simp(Fwd(FieldEtaleLiftActionDef), Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
			SplitConjAll(
				Case(
					"the product moves x as q and then p do",
					By(product, functions.NormalizeOnIn, functions.ComposeApply)),
				Case(
					"the identity only normalizes",
					By(ident))))
	}),
})}

// fieldEtaleLiftActionPush — pushing a lift along a morphism commutes with the
// action of an automorphism.
var fieldEtaleLiftActionPush = fieldEtaleLiftActionPushThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleLiftActionPush",
	Key:  "prop_a10944d851db59f4",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). " +
			"∀K:set(A). " +
			"∀f:morphism_triple(set(A), A → A). " +
			"∀p:permutation(A). " +
			"∀x:(A → A).",
		Hypotheses: []string{"f ∈ field_etale_site(M, K).morphisms"},
		Conclusion: "field_etale_push(f, " +
			"    field_etale_lift_action(p, field_etale_site(M, K).source(f), x)) = " +
			"field_etale_lift_action(p, field_etale_site(M, K).target(f), field_etale_push(f, x))",
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K *Expr[Set[A]],
		f *Expr[fieldEtaleArrow],
		p *Expr[Permutation[A]],
		x *Arrow[A, A],
		arrow Fact,
	) {
		bounds := a.Have(
			"the map of f takes the target field into the source field",
			"∀t:A. t ∈ f.target ⇒ f.map(t) ∈ f.source",
			BySets(
				arrow,
				field_etale_site.FieldEtaleArrowIff.At(M, K, f),
				ring_homomorphism.RingHomomorphism,
				module_record.RestrictRingDef))
		a.Have(
			"the ends of f in the category are those of the triple",
			"field_etale_site(M, K).source(f) = f.source ∧ field_etale_site(M, K).target(f) = f.target",
			By(At(field_etale_site.FieldEtaleEndpoints, M, K, f)))
		a.Show(
			"both sides compose normalized maps",
			Simp(
				Fwd(FieldEtaleLiftActionDef),
				Fwd(field_etale_site.FieldEtalePushDef),
				Fwd(functions.NormalizeOnEqIff),
				Fwd(functions.ComposeApply)),
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				inside := b.Assume()
				z := b.TermAs[A]("junk")
				fSource := b.TermAs[Set[A]]("f.source")
				fTarget := b.TermAs[Set[A]]("f.target")
				y := b.TermAs[A]("f.map(u)")
				points := b.Have(
					"f.map(u) lies in the source field",
					"f.map(u) ∈ f.source",
					By(inside, bounds.At(u)))
				left := b.Have(
					"the moved lift reads p after x on the source",
					"normalize_on(f.source, junk, λw:A. permutation_map(p, x(w)), f.map(u)) = "+
						"permutation_map(p, x(f.map(u)))",
					By(
						points,
						functions.NormalizeOnIn.At(fSource, z, b.TermAs[Fun[A, A]]("λw:A. permutation_map(p, x(w))"), y)))
				right := b.Have(
					"the pushed lift reads x after f.map on the target",
					"normalize_on(f.target, junk, λw:A. x(f.map(w)), u) = x(f.map(u))",
					By(inside, functions.NormalizeOnIn.At(fTarget, z, b.TermAs[Fun[A, A]]("λw:A. x(f.map(w))"), u)))
				b.Show(
					"both sides apply p to x(f.map(u))",
					By(Normalized, left, right))
			}))
	}),
})}

// fieldEtaleLiftActionNatural — an automorphism of the separable closure of an
// object over it acts on the lifts naturally in the object: it keeps the lifts
// and commutes with pushing along morphisms.
var fieldEtaleLiftActionNatural = fieldEtaleLiftActionNaturalThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleLiftActionNatural",
	Key:  "prop_f46302aff4a3e29e",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K E:set(A). ∀p:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"E ∈ field_etale_site(M, K).objects",
			"p ∈ «abs».carrier",
		},
		Conclusion: "(∀U:set(A). ∀x:(A → A). " +
			"    U ∈ field_etale_site(M, K).objects ∧ x ∈ field_etale_lifts(M, K, U) ⇒ " +
			"    field_etale_lift_action(p, U, x) ∈ field_etale_lifts(M, K, U)) ∧ " +
			"(∀f:morphism_triple(set(A), A → A). ∀x:(A → A). " +
			"    f ∈ field_etale_site(M, K).morphisms ∧ " +
			"    x ∈ field_etale_lifts(M, K, field_etale_site(M, K).source(f)) ⇒ " +
			"    field_etale_push(f, field_etale_lift_action(p, field_etale_site(M, K).source(f), x)) = " +
			"    field_etale_lift_action(p, field_etale_site(M, K).target(f), field_etale_push(f, x)))",
		Abbrev: Abbrev{{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"}},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, E *Expr[Set[A]],
		p *Expr[Permutation[A]],
		closed, base, eo, member Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		a.Show(
			"the action keeps the lifts and commutes with the push",
			SplitConjAll(
				Case(
					"a moved lift is a lift",
					By(ambient, closed, base, eo, member, At(fieldEtaleLiftActionPreserves, M, K, E))),
				Case(
					"pushing and moving commute",
					Derive(func(b *Argument) {
						f := b.FixAs[fieldEtaleArrow]("f")
						x := b.FixAs[Fun[A, A]]("x")
						b.Show(
							"both compose normalized maps",
							By(b.Assume(), At(fieldEtaleLiftActionPush, M, K, f, p, x)))
					}))))
	}),
})}

// fieldEtaleStalkGermAction — An automorphism of the separable closure of an object over it moves the germ of a section at a lift x to the germ of the same section at the moved lift.
var fieldEtaleStalkGermAction = fieldEtaleStalkGermActionThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleStalkGermAction",
	Key:  "prop_fb00bccd2c29b753",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E U:set(A). " +
			"∀p:permutation(A). " +
			"∀x:(A → A). " +
			"∀s:D.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"E ∈ field_etale_site(M, K).objects",
			"U ∈ field_etale_site(M, K).objects",
			"p ∈ «abs».carrier",
			"x ∈ field_etale_lifts(M, K, U)",
		},
		Conclusion: "site_stalk_action(field_etale_lift_action, p, «germ»(U, x, s)) = " +
			"«germ»(U, field_etale_lift_action(p, U, x), s)",
		Abbrev: Abbrev{
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λW:set(A). F(W).carrier, " +
				"    res)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E, U *Expr[Set[A]],
		p *Expr[Permutation[A]],
		x *Arrow[A, A],
		s *Expr[D],
		closed, base, eo, uo, member, lift Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, E)")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		fibres := a.TermAs[Fun2[Set[A], D, Bool]]("λW:set(A). F(W).carrier")
		q := a.TermAs[Fun3[Permutation[A], Set[A], Fun[A, A], Fun[A, A]]]("field_etale_lift_action")
		inv := a.TermAs[Permutation[A]]("«abs».inv(p)")
		groupOn := a.Have(
			"the Galois group is a group",
			"group_on(«abs»)",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(E, S)))
		cat := a.Have(
			"the field site is a category",
			"category(field_etale_site(M, K))",
			By(ambient, base, field_etale_site.FieldEtaleCategory.At(M, K)))
		inGroup := a.Have(
			"p⁻¹ is in the Galois group",
			"«abs».inv(p) ∈ «abs».carrier",
			By(member, group.InvIn.Read(groupOn).AsFact().At(p)))
		forward := At(fieldEtaleLiftActionNatural, M, K, E, p)
		backward := At(fieldEtaleLiftActionNatural, M, K, E, inv)
		inverses := a.Have(
			"p and p⁻¹ move lifts inversely",
			Statement{
				Binders: "∀V:set(A). ∀y:(A → A).",
				Hypotheses: []string{
					"V ∈ field_etale_site(M, K).objects",
					"y ∈ field_etale_lifts(M, K, V)",
				},
				Conclusion: "field_etale_lift_action(p, V, field_etale_lift_action(«abs».inv(p), V, y)) = y ∧ " +
					"field_etale_lift_action(«abs».inv(p), V, field_etale_lift_action(p, V, y)) = y",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]("V")
				y := b.FixAs[Fun[A, A]]("y")
				valid := b.Assume()
				norm := b.Have(
					"y is normalized",
					"normalize_on(V, junk, y) = y",
					BySets(valid, field_etale_site.FieldEtaleLiftsDef))
				one := b.TermAs[Permutation[A]]("«abs».one")
				unit := b.Have(
					"the identity fixes y",
					"field_etale_lift_action(«abs».one, V, y) = y",
					By(norm, At(fieldEtaleLiftActionComposition, M, E, V, one, one, y)))
				b.Show(
					"p p⁻¹ and p⁻¹ p are the identity",
					By(
						member,
						unit,
						group.LeftInverseOn.Read(groupOn).AsFact().At(p),
						group.RightInverseOn.Read(groupOn).AsFact().At(p),
						At(fieldEtaleLiftActionComposition, M, E, V, p, inv, y),
						At(fieldEtaleLiftActionComposition, M, E, V, inv, p, y)))
			}))
		a.Show(
			"the germ moves with its lift",
			By(
				ambient,
				closed,
				base,
				eo,
				member,
				inGroup,
				cat,
				forward,
				backward,
				inverses,
				uo,
				lift,
				At(site_points.SiteStalkActionGerm, C, P, push, fibres, res, q, p, inv, U, x, s)))
	}),
})}

// fieldEtaleStalkGroupModule — The Galois group of the separable closure of an object E over E acts linearly on the stalk of a presheaf of modules at the point of the field site, by moving the lift of each germ.
var fieldEtaleStalkGroupModule = fieldEtaleStalkGroupModuleThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleStalkGroupModule",
	Key:  "prop_5e14c6228e044645",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀E:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			"E ∈ field_etale_site(M, K).objects",
		},
		Conclusion: "group_module(R, «abs», «stalk», site_stalk_action(field_etale_lift_action))",
		Abbrev: Abbrev{
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		E *Expr[Set[A]],
		closed, base, presheaf, eo Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		S := a.TermAs[Set[A]]("separable_closure(M, E)")
		G := a.TermAs[group.GroupOps[Permutation[A]]]("«abs»")
		q := a.TermAs[Fun3[Permutation[A], Set[A], Fun[A, A], Fun[A, A]]]("field_etale_lift_action")
		filtering := a.Have(
			"the lifts are a filtering copresheaf",
			"filtering_copresheaf(field_etale_site(M, K), field_etale_lifts(M, K), field_etale_push)",
			By(
				ambient,
				closed,
				base,
				At(field_etale_site.FieldEtaleSitePointOn, M, K),
				site_points.SitePointFiltering))
		groupOn := a.Have(
			"the Galois group is a group",
			"group_on(«abs»)",
			By(field_automorphism.GaloisGroupOn.Read(ambient).At(E, S)))
		natural := a.Have(
			"every member of the group acts naturally on the lifts",
			Statement{
				Binders: "∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ «abs».carrier",
				},
				Conclusion: "(∀U:set(A). ∀x:(A → A). " +
					"    U ∈ field_etale_site(M, K).objects ∧ x ∈ field_etale_lifts(M, K, U) ⇒ " +
					"    field_etale_lift_action(p, U, x) ∈ field_etale_lifts(M, K, U)) ∧ " +
					"(∀f:morphism_triple(set(A), A → A). ∀x:(A → A). " +
					"    f ∈ field_etale_site(M, K).morphisms ∧ " +
					"    x ∈ field_etale_lifts(M, K, field_etale_site(M, K).source(f)) ⇒ " +
					"    field_etale_push(f, field_etale_lift_action(p, field_etale_site(M, K).source(f), x)) = " +
					"    field_etale_lift_action(p, field_etale_site(M, K).target(f), field_etale_push(f, x)))",
			},
			By(ambient, closed, base, eo, At(fieldEtaleLiftActionNatural, M, K, E)))
		one := a.TermAs[Permutation[A]]("«abs».one")
		unit := a.Have(
			"the identity fixes every lift",
			Statement{
				Binders: "∀U:set(A). ∀x:(A → A).",
				Hypotheses: []string{
					"x ∈ field_etale_lifts(M, K, U)",
				},
				Conclusion: "field_etale_lift_action(«abs».one, U, x) = x",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				x := b.FixAs[Fun[A, A]]("x")
				normalized := b.Have(
					"x is normalized",
					"normalize_on(U, junk, x) = x",
					BySets(b.Unfolded(b.Assume(), field_etale_site.FieldEtaleLiftsDef)))
				b.Show(
					"the identity only normalizes",
					By(normalized, At(fieldEtaleLiftActionComposition, M, E, U, one, one, x)))
			}))
		mul := a.Have(
			"a product moves a lift as its two factors in turn",
			Statement{
				Binders: "∀p q:permutation(A). ∀U:set(A). ∀x:(A → A).",
				Hypotheses: []string{
					"p ∈ «abs».carrier",
					"q ∈ «abs».carrier",
					"x ∈ field_etale_lifts(M, K, U)",
				},
				Conclusion: "field_etale_lift_action(«abs».mul(p, q), U, x) = " +
					"field_etale_lift_action(p, U, field_etale_lift_action(q, U, x))",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[A]]("p")
				q := b.FixAs[Permutation[A]]("q")
				U := b.FixAs[Set[A]]("U")
				x := b.FixAs[Fun[A, A]]("x")
				b.Assume()
				b.Show(
					"the normalized maps compose in the same order",
					By(At(fieldEtaleLiftActionComposition, M, E, U, p, q, x)))
			}))
		a.Show(
			"the Galois group acts on the stalk by moving lifts",
			By(
				filtering,
				presheaf,
				groupOn,
				natural,
				unit,
				mul,
				At(site_points.SiteStalkActionModule, R, C, P, push, F, res, G, q)))
	}),
})}

// fieldEtaleAbsoluteStalkMap — The map of stalks a map of presheaves of modules induces commutes with the action of the Galois group of the separable closure of an object over it.
var fieldEtaleAbsoluteStalkMap = fieldEtaleAbsoluteStalkMapThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleAbsoluteStalkMap",
	Key:  "prop_7857fa98972bb1d2",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), A → A) → D → D). " +
			"∀G:(set(A) → module_ops(B, E)). " +
			"∀rest:(morphism_triple(set(A), A → A) → E → E). " +
			"∀f:(set(A) → D → E). " +
			"∀E:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"module_site_presheaf(R, field_etale_site(M, K), F, res)",
			"module_site_presheaf(R, field_etale_site(M, K), G, rest)",
			"site_sheaf_map(R, field_etale_site(M, K), F, res, G, rest, f)",
			"E ∈ field_etale_site(M, K).objects",
		},
		Conclusion: "group_module_homomorphism(R, " +
			"    «abs», " +
			"    «stalk», " +
			"    site_stalk_action(field_etale_lift_action), " +
			"    «targetStalk», " +
			"    site_stalk_action(field_etale_lift_action), " +
			"    «map»)",
		Abbrev: Abbrev{
			{Name: "abs", Text: "galois_group(M, E, separable_closure(M, E))"},
			{Name: "stalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    F, " +
				"    res)"},
			{Name: "germ", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). F(U).carrier, " +
				"    res)"},
			{Name: "targetStalk", Text: "site_stalk(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    G, " +
				"    rest)"},
			{Name: "targetGerm", Text: "site_germ(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest)"},
			{Name: "map", Text: "site_stalk_map(field_etale_site(M, K), " +
				"    field_etale_lifts(M, K), " +
				"    field_etale_push, " +
				"    λU:set(A). G(U).carrier, " +
				"    rest, " +
				"    f)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[B]],
		F *Arrow[Set[A], ModuleOps[B, D]],
		res *Arrow2[fieldEtaleArrow, D, D],
		G *Arrow[Set[A], ModuleOps[B, targetSection]],
		rest *Arrow2[fieldEtaleArrow, targetSection, targetSection],
		f *Arrow2[Set[A], D, targetSection],
		E *Expr[Set[A]],
		closed, base, source, target, mapFact, eo Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		C := a.TermAs[category.CategoryOps[Set[A], fieldEtaleArrow]]("field_etale_site(M, K)")
		P := a.TermAs[Fun2[Set[A], Fun[A, A], Bool]]("field_etale_lifts(M, K)")
		push := a.TermAs[Fun2[fieldEtaleArrow, Fun[A, A], Fun[A, A]]]("field_etale_push")
		filtering := a.Have(
			"the lifts are a filtering copresheaf",
			"filtering_copresheaf(field_etale_site(M, K), field_etale_lifts(M, K), field_etale_push)",
			By(
				ambient,
				closed,
				base,
				At(field_etale_site.FieldEtaleSitePointOn, M, K),
				site_points.SitePointFiltering))
		maps := a.Conjuncts(
			a.Have(
				"the stalk map is linear and applies f to representatives",
				"module_homomorphism(R, «stalk», «targetStalk», «map») ∧ "+
					"(∀U:set(A). ∀x:(A → A). ∀s:D. "+
					"    U ∈ field_etale_site(M, K).objects ∧ x ∈ field_etale_lifts(M, K, U) ∧ s ∈ F(U).carrier ⇒ "+
					"    «map»(«germ»(U, x, s)) = «targetGerm»(U, x, f(U, s)))",
				By(
					filtering,
					source,
					target,
					mapFact,
					At(site_points.StalkMapLinear, R, C, P, push, F, res, G, rest, f))),
			"the stalk map is linear",
			"the stalk map applies f to a representative")
		a.Show(
			"the linear stalk map commutes with the action",
			Simp(Fwd(group_module.GroupModuleHomomorphismDef)),
			SplitConjAll(
				Case(
					"the group acts on the source stalk",
					By(ambient, closed, base, source, eo, At(fieldEtaleStalkGroupModule, M, K, R, F, res, E))),
				Case(
					"the group acts on the target stalk",
					By(ambient, closed, base, target, eo, At(fieldEtaleStalkGroupModule, M, K, R, G, rest, E))),
				Case(
					"the stalk map is linear",
					By(maps[0])),
				Case(
					"applying f and moving the lift commute",
					Derive(func(b *Argument) {
						p := b.FixAs[Permutation[A]]("p")
						γ := b.FixAs[fieldStalkValue]("γ")
						args := b.Conjuncts(
							b.Assume(),
							"p is in the Galois group",
							"γ is a germ")
						U, x, s, rep := b.Obtain3As[Set[A], Fun[A, A], D](
							"choose a representative of the germ",
							"∃U:set(A). ∃x:(A → A). ∃s:D. "+
								"    γ = «germ»(U, x, s) ∧ "+
								"    U ∈ field_etale_site(M, K).objects ∧ "+
								"    x ∈ field_etale_lifts(M, K, U) ∧ "+
								"    s ∈ F(U).carrier",
							By(args[1], At(site_points.InSiteStalk, C, P, push, F, res, γ)))
						y := b.TermAs[Fun[A, A]]("field_etale_lift_action(p, U, x)")
						pushed := b.Have(
							"the moved lift is a lift",
							"field_etale_lift_action(p, U, x) ∈ field_etale_lifts(M, K, U)",
							By(ambient, closed, base, eo, rep, args[0], At(fieldEtaleLiftActionPreserves, M, K, E, U, p, x)))
						before := b.Have(
							"moving and then mapping",
							"«map»(site_stalk_action(field_etale_lift_action, p, γ)) = "+
								"«targetGerm»(U, field_etale_lift_action(p, U, x), f(U, s))",
							By(
								ambient,
								closed,
								base,
								eo,
								rep,
								args[0],
								pushed,
								maps[1].At(U, y, s),
								At(fieldEtaleStalkGermAction, M, K, F, res, E, U, p, x, s)))
						after := b.Have(
							"mapping and then moving",
							"site_stalk_action(field_etale_lift_action, p, «map»(γ)) = "+
								"«targetGerm»(U, field_etale_lift_action(p, U, x), f(U, s))",
							By(
								ambient,
								closed,
								base,
								eo,
								rep,
								args[0],
								maps[1].At(U, x, s),
								At(fieldEtaleStalkGermAction, M, K, G, rest, E, U, p, x, f.Apply(U, s))))
						b.Show(
							"both give the germ of f(U, s) at the moved lift",
							By(before, after))
					}))))
	}),
})}
