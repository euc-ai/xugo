// beside_restriction.go — restrictions through truncations of the bodies of two contexts give one
// of the two bodies side by side, and one of the bodies beside themselves sheared; the sites of two
// restrictions with the sites of the legs of two contexts are a finite set of the plane; and the
// reader of the bodies of a context read along a map.

package cone_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ContextRestrictionSites — the sites of two restrictions, finite sets S₁ and S₂ of the plane,
// together with the sites of the legs of two contexts are a finite set of the plane, which holds
// each of the four: a context has finitely many legs, standing in the plane.
var ContextRestrictionSites = contextRestrictionSitesThm{family.Add(registry.ProofEntry{
	Name: "ContextRestrictionSites",
	Key:  "prop_f97a72629b859128",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S₁ S₂:set(num → real). ∀C D:cone_context(A).",
		Hypotheses: []string{
			"finite(S₁)",
			"finite(S₂)",
			"S₁ ⊆ vec_plane",
			"S₂ ⊆ vec_plane",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
		},
		Conclusion: "finite(«within») ∧ " +
			"«within» ⊆ vec_plane ∧ " +
			"S₁ ⊆ «within» ∧ " +
			"S₂ ⊆ «within» ∧ " +
			"image(C.site, {j:num | j < C.legs}) ⊆ «within» ∧ " +
			"image(D.site, {j:num | j < D.legs}) ⊆ «within»",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S1, S2 *Expr[Set[Fun[Nat, Real]]],
		C, D *Expr[ConeContext[A]],
		finiteFirst, finiteSecond, planeFirst, planeSecond, contextC, contextD Fact,
	) {
		finiteWithin := a.Have(
			"with the sites of the legs, finitely many, the sites are finitely many",
			"finite(«within»)",
			By(
				finiteFirst,
				finiteSecond,
				finite_set.FiniteUnion,
				finite_set.FiniteImage,
				num_segment.FiniteBelowStrict))
		legsC := a.Have(
			"C's legs stand in the plane",
			"image(C.site, {j:num | j < C.legs}) ⊆ vec_plane",
			By(cone_context.ConeLegsInPlane.Read(contextC), set_image.ImageSubsetIff))
		legsD := a.Have(
			"and so do D's",
			"image(D.site, {j:num | j < D.legs}) ⊆ vec_plane",
			By(cone_context.ConeLegsInPlane.Read(contextD), set_image.ImageSubsetIff))
		planeWithin := a.Have(
			"so the set lies in the plane",
			"«within» ⊆ vec_plane",
			BySets(planeFirst, planeSecond, legsC, legsD))
		holds := a.Have(
			"and it holds the sites of both restrictions and of the legs",
			"S₁ ⊆ «within» ∧ "+
				"S₂ ⊆ «within» ∧ "+
				"image(C.site, {j:num | j < C.legs}) ⊆ «within» ∧ "+
				"image(D.site, {j:num | j < D.legs}) ⊆ «within»",
			BySets())
		a.Show(
			"a finite set of the plane holding the four",
			By(finiteWithin, planeWithin, holds))
	}),
})}

// bodiesAlongFacts holds the four clauses of cone_context.ConeBodiesAlong for one map.
type bodiesAlongFacts struct {
	format   Fact // the bodies read along the map have one format
	past     Fact // past the legs only the empty label
	inField  Fact // coefficients in K
	vanishes Fact // a nonzero coefficient only at labels of zero past the legs
}

// bodiesAlong reads the clauses of an instance of cone_context.ConeBodiesAlong apart.
func bodiesAlong(a *Argument, along Fact) bodiesAlongFacts {
	c := a.Conjuncts(
		along,
		"the bodies read along the map have one format",
		"past the legs only the empty label",
		"coefficients in K",
		"and a nonzero coefficient only at a choice of labels that is zero past the legs")
	return bodiesAlongFacts{format: c[0], past: c[1], inField: c[2], vanishes: c[3]}
}

// ContextBesideRestriction — symmetries M of a context C and N of a context D, each a map of the
// context's assignments to themselves, give a restriction through truncations of the two bodies side
// by side, read at the assignments f(e) and g(e) of a third index set: the sites of the two
// symmetries together with the sites of the legs, a finite set in the plane, serve for it
// (truncation_restriction.TruncationRestrictionJuxtapose). A context's body has one format, only the
// empty label past its legs, coefficients in K vanishing there (cone_context.ConeBodiesAlong), and its
// assignments are not empty, so the sites of each symmetry are finitely many.
var ContextBesideRestriction = contextBesideRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ContextBesideRestriction",
	Key:  "prop_ba4b28f3f2446813",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S₁ S₂:set(num → real). " +
			"∀C D:cone_context(A). " +
			"∀P:set(Z). " +
			"∀M N:((num → num) → num → num). " +
			"∀f g:(Z → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"∀z:(num → num). z ∈ cone_assignments(C) ⇒ M(z) ∈ cone_assignments(C)",
			"∀z:(num → num). z ∈ cone_assignments(D) ⇒ N(z) ∈ cone_assignments(D)",
			"S₁ ⊆ vec_plane",
			"cone_symmetry(K, ν, S₁, C, M)",
			"S₂ ⊆ vec_plane",
			"cone_symmetry(K, ν, S₂, D, N)",
			"∀e:Z. e ∈ P ⇒ f(e) ∈ cone_assignments(C) ∧ g(e) ∈ cone_assignments(D)",
		},
		Conclusion: "∃T:set(num → real). " +
			"    T ⊆ vec_plane ∧ truncation_restriction(K, ν, T, P, «target», «sites», «source», «sites»)",
		Abbrev: Abbrev{
			{Name: "sites", Text: "λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs))"},
			{Name: "source", Text: "λe:Z. site_juxtapose(field_ring(K), C.legs, C.body(f(e)), D.body(g(e)))"},
			{Name: "target", Text: "λe:Z. " +
				"    site_juxtapose(field_ring(K), C.legs, C.body(M(f(e))), D.body(N(g(e))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S1, S2 *Expr[Set[Fun[Nat, Real]]],
		C, D *Expr[ConeContext[A]],
		P *Expr[Set[Z]],
		M, N *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
		f, g *Arrow[Z, Fun[Nat, Nat]],
		isField, oneIntegral, contextC, contextD, closedC, closedD, planeFirst, symmetryC, planeSecond,
		symmetryD, into Fact,
	) {
		// Each symmetry is a restriction through truncations of its context's body.
		first := a.Unfolded(symmetryC, ConeSymmetryDef)
		second := a.Unfolded(symmetryD, ConeSymmetryDef)
		countedC := a.Conjuncts(
			GroupPremises(contextC, At(cone_context.ConeAssignmentsFinite, K, ν, C)),
			"C has finitely many assignments",
			"and at least one")
		countedD := a.Conjuncts(
			GroupPremises(contextD, At(cone_context.ConeAssignmentsFinite, K, ν, D)),
			"D has finitely many assignments",
			"and at least one")
		finiteFirst := a.Have(
			"the symmetry of C has finitely many sites",
			"finite(S₁)",
			By(first, countedC[1], truncation_restriction.TruncationRestrictionFiniteSites))
		finiteSecond := a.Have(
			"and so has the symmetry of D",
			"finite(S₂)",
			By(second, countedD[1], truncation_restriction.TruncationRestrictionFiniteSites))
		// With the sites of the legs they are a finite set of the plane, which holds the sites of both
		// restrictions and of the legs.
		within := GroupPremises(
			finiteFirst,
			finiteSecond,
			planeFirst,
			planeSecond,
			contextC,
			contextD,
			At(ContextRestrictionSites, K, ν, S1, S2, C, D))
		formats := a.Have(
			"the bodies read along f and g have one format",
			Statement{
				Binders:    "∀d e:Z.",
				Hypotheses: []string{"d ∈ P", "e ∈ P"},
				Conclusion: "C.body(M(f(d))).labels = C.body(M(f(e))).labels ∧ " +
					"C.body(f(d)).labels = C.body(f(e)).labels ∧ " +
					"D.body(g(d)).labels = D.body(g(e)).labels",
			},
			Derive(func(b *Argument) {
				d := b.Fix("d")
				e := b.Fix("e")
				both := b.Assume()
				fd := b.TermAs[Fun[Nat, Nat]]("f(d)")
				fe := b.TermAs[Fun[Nat, Nat]]("f(e)")
				b.Show(
					"all are bodies at assignments",
					By(
						both,
						into.At(d),
						into.At(e),
						closedC.At(fd),
						closedC.At(fe),
						cone_context.ConeOneFormat.Read(contextC).At(
							b.TermAs[Fun[Nat, Nat]]("M(f(d))"), b.TermAs[Fun[Nat, Nat]]("M(f(e))")),
						cone_context.ConeOneFormat.Read(contextC).At(fd, fe),
						cone_context.ConeOneFormat.Read(contextD).At(
							b.TermAs[Fun[Nat, Nat]]("g(d)"), b.TermAs[Fun[Nat, Nat]]("g(e)"))))
			}))
		// The bodies of each context at its assignments, and at their images under M and N, are
		// families fit for juxtaposition.
		assignmentsC := a.Term("cone_assignments(C)")
		assignmentsD := a.Term("cone_assignments(D)")
		identity := a.Term("λz:(num → num). z")
		ownC := a.Have(
			"read at themselves, C's assignments are sent into C's assignments",
			"∀z:(num → num). z ∈ cone_assignments(C) ⇒ z ∈ cone_assignments(C)",
			Basic())
		ownD := a.Have(
			"and D's into D's",
			"∀z:(num → num). z ∈ cone_assignments(D) ⇒ z ∈ cone_assignments(D)",
			Basic())
		movedC := bodiesAlong(
			a,
			GroupPremises(
				isField, contextC, closedC, At(cone_context.ConeBodiesAlong, K, ν, C, assignmentsC, M)))
		keptC := bodiesAlong(
			a,
			GroupPremises(
				isField, contextC, ownC, At(cone_context.ConeBodiesAlong, K, ν, C, assignmentsC, identity)))
		movedD := bodiesAlong(
			a,
			GroupPremises(
				isField, contextD, closedD, At(cone_context.ConeBodiesAlong, K, ν, D, assignmentsD, N)))
		keptD := bodiesAlong(
			a,
			GroupPremises(
				isField, contextD, ownD, At(cone_context.ConeBodiesAlong, K, ν, D, assignmentsD, identity)))
		pastC := a.Have(
			"past C's legs its body has only the empty label, at an assignment and at its image under M",
			Statement{
				Binders:    "∀z:(num → num). ∀j:num.",
				Hypotheses: []string{"z ∈ cone_assignments(C)", "C.legs ≤ j"},
				Conclusion: "C.body(M(z)).labels(j) = {λk:num. 0} ∧ C.body(z).labels(j) = {λk:num. 0}",
			},
			By(movedC.past, keptC.past))
		pastD := a.Have(
			"and so has D's past its legs",
			Statement{
				Binders:    "∀z:(num → num). ∀j:num.",
				Hypotheses: []string{"z ∈ cone_assignments(D)", "D.legs ≤ j"},
				Conclusion: "D.body(N(z)).labels(j) = {λk:num. 0} ∧ D.body(z).labels(j) = {λk:num. 0}",
			},
			By(movedD.past, keptD.past))
		fieldC := a.Have(
			"C's coefficients at its assignments lie in K",
			Statement{
				Binders:    "∀z:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(C)"},
				Conclusion: "C.body(M(z)).coeff(y) ∈ K.carrier ∧ C.body(z).coeff(y) ∈ K.carrier",
			},
			By(movedC.inField, keptC.inField))
		fieldD := a.Have(
			"and so do D's",
			Statement{
				Binders:    "∀z:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(D)"},
				Conclusion: "D.body(N(z)).coeff(y) ∈ K.carrier ∧ D.body(z).coeff(y) ∈ K.carrier",
			},
			By(movedD.inField, keptD.inField))
		a.Take(a.Term("«within»"))
		a.Show(
			"the two restrictions side by side",
			By(
				within,
				isField,
				oneIntegral,
				first,
				second,
				into,
				formats,
				pastC,
				pastD,
				fieldC,
				fieldD,
				movedD.vanishes,
				keptD.vanishes,
				At(
					truncation_restriction.TruncationRestrictionJuxtapose,
					K, ν, S1, S2,
					a.Term("«within»"),
					assignmentsC,
					assignmentsD,
					P,
					a.Term("λz:(num → num). C.body(M(z))"),
					a.Term("λz:(num → num). C.body(z)"),
					a.Term("λz:(num → num). D.body(N(z))"),
					a.Term("λz:(num → num). D.body(z)"),
					f, g,
					a.Term("C.site"),
					a.Term("D.site"),
					a.Term("C.legs"),
					a.Term("D.legs"))))
	}),
})}

// ContextShearRestriction — restrictions through truncations of two contexts' pairs of bodies, the
// body at z beside the body at M(z', z) restricted from the body at z beside the body at z', for all
// pairs of assignments — the pair (z, z') sheared to (z, M(z', z)), and likewise for D by N — give
// one of their interleavings read at the pairs (f₁(e), f₂(e)) and
// (g₁(e), g₂(e)) of a third index set: each restriction is read along its pairs
// (TruncationRestrictionReindex, TruncationRestrictionOnIndexSet), and the two interleave
// (TruncationInterleaveRestriction) on the sites of both restrictions and of the legs, a finite set
// in the plane, the bodies read at the index set being families fit for juxtaposition
// (cone_context.ConeBodiesAlong).
var ContextShearRestriction = contextShearRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ContextShearRestriction",
	Key:  "prop_ce81a385b4687d01",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S₁ S₂:set(num → real). " +
			"∀C D:cone_context(A). " +
			"∀P:set(Z). " +
			"∀M N:((num → num) → (num → num) → num → num). " +
			"∀f₁ f₂ g₁ g₂:(Z → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"∀z z':(num → num). " +
				"    z ∈ cone_assignments(C) ∧ z' ∈ cone_assignments(C) ⇒ M(z, z') ∈ cone_assignments(C)",
			"∀z z':(num → num). " +
				"    z ∈ cone_assignments(D) ∧ z' ∈ cone_assignments(D) ⇒ N(z, z') ∈ cone_assignments(D)",
			"S₁ ⊆ vec_plane",
			"truncation_restriction(K, ν, S₁, «pairsC», «shearC», «sitesC», «pairC», «sitesC»)",
			"S₂ ⊆ vec_plane",
			"truncation_restriction(K, ν, S₂, «pairsD», «shearD», «sitesD», «pairD», «sitesD»)",
			"∀e:Z. " +
				"    e ∈ P ⇒ " +
				"    f₁(e) ∈ cone_assignments(C) ∧ " +
				"    f₂(e) ∈ cone_assignments(C) ∧ " +
				"    g₁(e) ∈ cone_assignments(D) ∧ " +
				"    g₂(e) ∈ cone_assignments(D)",
		},
		Conclusion: "∃T:set(num → real). " +
			"    T ⊆ vec_plane ∧ truncation_restriction(K, ν, T, P, «target», «doubled», «source», «doubled»)",
		Abbrev: Abbrev{
			// The pairs of assignments of each context, and its bodies at a pair side by side.
			{Name: "pairsC", Text: "{w:prod(num → num, num → num) | " +
				"    fst(w) ∈ cone_assignments(C) ∧ snd(w) ∈ cone_assignments(C)}"},
			{Name: "sitesC", Text: "λj:num. COND(j < C.legs, C.site(j), C.site(j - C.legs))"},
			{Name: "shearC", Text: "λw:prod(num → num, num → num). " +
				"    site_juxtapose(field_ring(K), C.legs, C.body(fst(w)), C.body(M(snd(w), fst(w))))"},
			{Name: "pairC", Text: "λw:prod(num → num, num → num). " +
				"    site_juxtapose(field_ring(K), C.legs, C.body(fst(w)), C.body(snd(w)))"},
			{Name: "pairsD", Text: "{w:prod(num → num, num → num) | " +
				"    fst(w) ∈ cone_assignments(D) ∧ snd(w) ∈ cone_assignments(D)}"},
			{Name: "sitesD", Text: "λj:num. COND(j < D.legs, D.site(j), D.site(j - D.legs))"},
			{Name: "shearD", Text: "λw:prod(num → num, num → num). " +
				"    site_juxtapose(field_ring(K), D.legs, D.body(fst(w)), D.body(N(snd(w), fst(w))))"},
			{Name: "pairD", Text: "λw:prod(num → num, num → num). " +
				"    site_juxtapose(field_ring(K), D.legs, D.body(fst(w)), D.body(snd(w)))"},
			// The interleavings: the two first bodies side by side beside the two second ones.
			{Name: "sites", Text: "λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs))"},
			{Name: "doubled", Text: "λj:num. " +
				"    COND(j < C.legs + D.legs, «sites»(j), «sites»(j - (C.legs + D.legs)))"},
			{Name: "source", Text: "λe:Z. " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs + D.legs, " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(f₁(e)), D.body(g₁(e))), " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(f₂(e)), D.body(g₂(e))))"},
			{Name: "target", Text: "λe:Z. " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs + D.legs, " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(f₁(e)), D.body(g₁(e))), " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(M(f₂(e), f₁(e))), D.body(N(g₂(e), g₁(e)))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S1, S2 *Expr[Set[Fun[Nat, Real]]],
		C, D *Expr[ConeContext[A]],
		P *Expr[Set[Z]],
		M, N *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]],
		f1, f2, g1, g2 *Arrow[Z, Fun[Nat, Nat]],
		isField, oneIntegral, contextC, contextD, closedC, closedD, planeFirst, first, planeSecond, second,
		into Fact,
	) {
		alongC := a.Have(
			"the pairs of C's assignments at an index, and the bodies there",
			Statement{
				Binders:    "∀e:Z.",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: ",(f₁(e), f₂(e)) ∈ «pairsC» ∧ site_juxtapose(field_ring(K), C.legs, C.body(f₁(e)), C.body(M(f₂(e), f₁(e)))) = «shearC»(,(f₁(e), f₂(e))) ∧ site_juxtapose(field_ring(K), C.legs, C.body(f₁(e)), C.body(f₂(e))) = «pairC»(,(f₁(e), f₂(e)))",
			},
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(Normalized, into, pairs.Fst, pairs.Snd))
		alongD := a.Have(
			"and of D's",
			Statement{
				Binders:    "∀e:Z.",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: ",(g₁(e), g₂(e)) ∈ «pairsD» ∧ site_juxtapose(field_ring(K), D.legs, D.body(g₁(e)), D.body(N(g₂(e), g₁(e)))) = «shearD»(,(g₁(e), g₂(e))) ∧ site_juxtapose(field_ring(K), D.legs, D.body(g₁(e)), D.body(g₂(e))) = «pairD»(,(g₁(e), g₂(e)))",
			},
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(Normalized, into, pairs.Fst, pairs.Snd))
		shearedC := a.Have(
			"C's restriction read at the pairs of the index set",
			"truncation_restriction(K, "+
				"    ν, "+
				"    S₁, "+
				"    P, "+
				"    λe:Z. site_juxtapose(field_ring(K), C.legs, C.body(f₁(e)), C.body(M(f₂(e), f₁(e)))), "+
				"    «sitesC», "+
				"    λe:Z. site_juxtapose(field_ring(K), C.legs, C.body(f₁(e)), C.body(f₂(e))), "+
				"    «sitesC»)",
			By(
				alongC,
				first,
				At(
					truncation_restriction.TruncationRestrictionReindex,
					K, ν, S1, P,
					a.Term("«pairsC»"),
					a.Term("λe:Z. ,(f₁(e), f₂(e))"),
					a.Term("«shearC»"),
					a.Term("«pairC»"),
					a.Term("«sitesC»"),
					a.Term("«sitesC»")),
				At(
					truncation_restriction.TruncationRestrictionOnIndexSet,
					K, ν, S1, P,
					a.Term("λe:Z. «shearC»(,(f₁(e), f₂(e)))"),
					a.Term("λe:Z. «pairC»(,(f₁(e), f₂(e)))"),
					a.Term("λe:Z. site_juxtapose(field_ring(K), C.legs, C.body(f₁(e)), C.body(M(f₂(e), f₁(e))))"),
					a.Term("λe:Z. site_juxtapose(field_ring(K), C.legs, C.body(f₁(e)), C.body(f₂(e)))"),
					a.Term("«sitesC»"),
					a.Term("«sitesC»"))))
		shearedD := a.Have(
			"and D's",
			"truncation_restriction(K, "+
				"    ν, "+
				"    S₂, "+
				"    P, "+
				"    λe:Z. site_juxtapose(field_ring(K), D.legs, D.body(g₁(e)), D.body(N(g₂(e), g₁(e)))), "+
				"    «sitesD», "+
				"    λe:Z. site_juxtapose(field_ring(K), D.legs, D.body(g₁(e)), D.body(g₂(e))), "+
				"    «sitesD»)",
			By(
				alongD,
				second,
				At(
					truncation_restriction.TruncationRestrictionReindex,
					K, ν, S2, P,
					a.Term("«pairsD»"),
					a.Term("λe:Z. ,(g₁(e), g₂(e))"),
					a.Term("«shearD»"),
					a.Term("«pairD»"),
					a.Term("«sitesD»"),
					a.Term("«sitesD»")),
				At(
					truncation_restriction.TruncationRestrictionOnIndexSet,
					K, ν, S2, P,
					a.Term("λe:Z. «shearD»(,(g₁(e), g₂(e)))"),
					a.Term("λe:Z. «pairD»(,(g₁(e), g₂(e)))"),
					a.Term("λe:Z. site_juxtapose(field_ring(K), D.legs, D.body(g₁(e)), D.body(N(g₂(e), g₁(e))))"),
					a.Term("λe:Z. site_juxtapose(field_ring(K), D.legs, D.body(g₁(e)), D.body(g₂(e)))"),
					a.Term("«sitesD»"),
					a.Term("«sitesD»"))))
		countedC := a.Conjuncts(
			GroupPremises(contextC, At(cone_context.ConeAssignmentsFinite, K, ν, C)),
			"C has finitely many assignments",
			"and at least one")
		countedD := a.Conjuncts(
			GroupPremises(contextD, At(cone_context.ConeAssignmentsFinite, K, ν, D)),
			"D has finitely many assignments",
			"and at least one")
		_, xIn := a.Obtain(
			"an assignment x of C",
			"∃x:(num → num). x ∈ cone_assignments(C)",
			BySets(countedC[1]))
		_, zIn := a.Obtain(
			"and an assignment z of D",
			"∃z:(num → num). z ∈ cone_assignments(D)",
			BySets(countedD[1]))
		pairC := a.Have(
			"so (x, x) is a pair of C's assignments",
			",(x, x) ∈ «pairsC»",
			By(Normalized, xIn, pairs.Fst, pairs.Snd))
		pairD := a.Have(
			"and (z, z) one of D's",
			",(z, z) ∈ «pairsD»",
			By(Normalized, zIn, pairs.Fst, pairs.Snd))
		pairsC := a.Have(
			"C has pairs of assignments",
			"«pairsC» ≠ ∅",
			BySets(pairC))
		pairsD := a.Have(
			"and so has D",
			"«pairsD» ≠ ∅",
			BySets(pairD))
		finiteFirst := a.Have(
			"the first restriction has finitely many sites",
			"finite(S₁)",
			By(first, pairsC, truncation_restriction.TruncationRestrictionFiniteSites))
		finiteSecond := a.Have(
			"and so has the second",
			"finite(S₂)",
			By(second, pairsD, truncation_restriction.TruncationRestrictionFiniteSites))
		// With the sites of the legs they are a finite set of the plane, which holds the sites of both
		// restrictions and of the legs.
		within := GroupPremises(
			finiteFirst,
			finiteSecond,
			planeFirst,
			planeSecond,
			contextC,
			contextD,
			At(ContextRestrictionSites, K, ν, S1, S2, C, D))
		// The bodies of each context read at the index set, along each assignment of a pair and
		// along the sheared one, are families fit for juxtaposition.
		firstC := a.Have(
			"f₁ sends the index set into C's assignments",
			"∀e:Z. e ∈ P ⇒ f₁(e) ∈ cone_assignments(C)",
			By(into))
		secondC := a.Have(
			"and so does f₂",
			"∀e:Z. e ∈ P ⇒ f₂(e) ∈ cone_assignments(C)",
			By(into))
		movedC := a.Have(
			"and with them the sheared assignment",
			"∀e:Z. e ∈ P ⇒ M(f₂(e), f₁(e)) ∈ cone_assignments(C)",
			By(firstC, secondC, closedC))
		firstD := a.Have(
			"g₁ sends the index set into D's assignments",
			"∀e:Z. e ∈ P ⇒ g₁(e) ∈ cone_assignments(D)",
			By(into))
		secondD := a.Have(
			"and so does g₂",
			"∀e:Z. e ∈ P ⇒ g₂(e) ∈ cone_assignments(D)",
			By(into))
		movedD := a.Have(
			"and with them the sheared assignment",
			"∀e:Z. e ∈ P ⇒ N(g₂(e), g₁(e)) ∈ cone_assignments(D)",
			By(firstD, secondD, closedD))
		atFirstC := bodiesAlong(
			a, GroupPremises(isField, contextC, firstC, At(cone_context.ConeBodiesAlong, K, ν, C, P, f1)))
		atSecondC := bodiesAlong(
			a, GroupPremises(isField, contextC, secondC, At(cone_context.ConeBodiesAlong, K, ν, C, P, f2)))
		atMovedC := bodiesAlong(
			a,
			GroupPremises(
				isField,
				contextC,
				movedC,
				At(cone_context.ConeBodiesAlong, K, ν, C, P, a.Term("λe:Z. M(f₂(e), f₁(e))"))))
		atFirstD := bodiesAlong(
			a, GroupPremises(isField, contextD, firstD, At(cone_context.ConeBodiesAlong, K, ν, D, P, g1)))
		atSecondD := bodiesAlong(
			a, GroupPremises(isField, contextD, secondD, At(cone_context.ConeBodiesAlong, K, ν, D, P, g2)))
		atMovedD := bodiesAlong(
			a,
			GroupPremises(
				isField,
				contextD,
				movedD,
				At(cone_context.ConeBodiesAlong, K, ν, D, P, a.Term("λe:Z. N(g₂(e), g₁(e))"))))
		formats := a.Have(
			"the bodies read at the index set have one format",
			Statement{
				Binders:    "∀d e:Z.",
				Hypotheses: []string{"d ∈ P", "e ∈ P"},
				Conclusion: "C.body(f₁(d)).labels = C.body(f₁(e)).labels ∧ " +
					"C.body(M(f₂(d), f₁(d))).labels = C.body(M(f₂(e), f₁(e))).labels ∧ " +
					"C.body(f₂(d)).labels = C.body(f₂(e)).labels ∧ " +
					"D.body(g₁(d)).labels = D.body(g₁(e)).labels ∧ " +
					"D.body(g₂(d)).labels = D.body(g₂(e)).labels",
			},
			By(atFirstC.format, atMovedC.format, atSecondC.format, atFirstD.format, atSecondD.format))
		pastC := a.Have(
			"past C's legs its bodies have only the empty label",
			Statement{
				Binders:    "∀e:Z. ∀j:num.",
				Hypotheses: []string{"e ∈ P", "C.legs ≤ j"},
				Conclusion: "C.body(M(f₂(e), f₁(e))).labels(j) = {λk:num. 0} ∧ " +
					"C.body(f₂(e)).labels(j) = {λk:num. 0}",
			},
			By(atMovedC.past, atSecondC.past))
		pastD := a.Have(
			"and so have D's past its legs",
			Statement{
				Binders:    "∀e:Z. ∀j:num.",
				Hypotheses: []string{"e ∈ P", "D.legs ≤ j"},
				Conclusion: "D.body(N(g₂(e), g₁(e))).labels(j) = {λk:num. 0} ∧ " +
					"D.body(g₂(e)).labels(j) = {λk:num. 0}",
			},
			By(atMovedD.past, atSecondD.past))
		fieldC := a.Have(
			"C's coefficients lie in K",
			Statement{
				Binders:    "∀e:Z. ∀y:(num → num → num).",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: "C.body(f₁(e)).coeff(y) ∈ K.carrier ∧ " +
					"C.body(M(f₂(e), f₁(e))).coeff(y) ∈ K.carrier ∧ " +
					"C.body(f₂(e)).coeff(y) ∈ K.carrier",
			},
			By(atFirstC.inField, atMovedC.inField, atSecondC.inField))
		fieldD := a.Have(
			"and so do D's",
			Statement{
				Binders:    "∀e:Z. ∀y:(num → num → num).",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: "D.body(g₁(e)).coeff(y) ∈ K.carrier ∧ " +
					"D.body(N(g₂(e), g₁(e))).coeff(y) ∈ K.carrier ∧ " +
					"D.body(g₂(e)).coeff(y) ∈ K.carrier",
			},
			By(atFirstD.inField, atMovedD.inField, atSecondD.inField))
		a.Take(a.Term("«within»"))
		a.Show(
			"the two shears interleaved",
			By(
				within,
				isField,
				oneIntegral,
				shearedC,
				shearedD,
				formats,
				pastC,
				pastD,
				fieldC,
				fieldD,
				atMovedD.vanishes,
				atSecondD.vanishes,
				At(
					truncation_restriction.TruncationInterleaveRestriction,
					K, ν, S1, S2,
					a.Term("«within»"),
					P, P, P,
					a.Term("λe:Z. C.body(f₁(e))"),
					a.Term("λe:Z. C.body(M(f₂(e), f₁(e)))"),
					a.Term("λe:Z. C.body(f₂(e))"),
					a.Term("λe:Z. D.body(g₁(e))"),
					a.Term("λe:Z. D.body(N(g₂(e), g₁(e)))"),
					a.Term("λe:Z. D.body(g₂(e))"),
					a.Term("λe:Z. e"),
					a.Term("λe:Z. e"),
					a.Term("C.site"),
					a.Term("D.site"),
					a.Term("C.legs"),
					a.Term("D.legs"))))
	}),
})}
