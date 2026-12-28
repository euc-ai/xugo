// contexts.go — contexts made from contexts, and what every context has: finitely many assignments
// and at least one; placing the legs at points of the plane gives a context, and so does reading
// the body along a one-to-one map into the assignments; and a finite set of sites with the sites of
// the legs of two contexts is one of the plane.

package cone_context

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeAssignmentsFinite — a context has finitely many assignments, and at least one: an
// assignment picks a letter from each of finitely many finite nonempty alphabets.
var ConeAssignmentsFinite = coneAssignmentsFiniteThm{family.Add(registry.ProofEntry{
	Name: "ConeAssignmentsFinite",
	Key:  "prop_79422f1c0e95794a",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A).",
		Hypotheses: []string{"cone_context_on(K, ν, C)"},
		Conclusion: "finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		context ConeContextFact[on.K],
	) {
		variables := a.TermAs[Set[Nat]]("{i:num | i < C.arity}")
		zero := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		alphabets := a.TermAs[Fun[Nat, Set[Nat]]]("C.alphabet")
		letters := a.Have(
			"there are finitely many variables, each with a finite alphabet that has a letter",
			"finite({i:num | i < C.arity}) ∧ "+
				"(∀i:num. i ∈ {i:num | i < C.arity} ⇒ finite(C.alphabet(i)) ∧ ∃u:num. u ∈ C.alphabet(i) ∧ ⊤)",
			BySets(ConeAlphabets.Read(context), num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("C.arity"))))
		some := a.Have(
			"so some assignment picks a letter for each variable",
			"∃f:num → num. "+
				"    f ∈ indexed_functions({i:num | i < C.arity}, λi:num. 0, C.alphabet) ∧ "+
				"    (∀i:num. i ∈ {i:num | i < C.arity} ⇒ ⊤)",
			By(
				letters,
				At(
					indexed_functions.IndexedChoice,
					variables,
					zero,
					alphabets,
					a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λu:num. ⊤"))))
		a.Show(
			"and there are finitely many assignments, at least one",
			Simp(Fwd(ConeAssignmentsDef)),
			SplitConj(
				Case(
					"there are finitely many choices of letters",
					ByIndex(letters)),
				Case(
					"the assignment supplies a choice",
					BySets(some))))
	}),
})}

// ConePlaceContext — placing the legs of a context at points of the plane gives a context: the
// placed context keeps the variables, alphabets, sectors, legs and body, so it has the assignments
// and every clause of C, and its legs stand in the plane.
var ConePlaceContext = conePlaceContextThm{family.Add(registry.ProofEntry{
	Name: "ConePlaceContext",
	Key:  "prop_3baa2cf4ce373373",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀z:(num → num → real).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
		},
		Conclusion: "cone_context_on(K, ν, cone_place(C, z))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		z *Arrow[Nat, Fun[Nat, Real]],
		context ConeContextFact[on.K],
		sites Fact,
	) {
		assignments := a.Have(
			"the placed context has the assignments of C",
			"cone_assignments(cone_place(C, z)) = cone_assignments(C)",
			Simp(Fwd(ConeAssignmentsDef), Fwd(ConePlaceDef)),
			Refl())
		levels := a.Have(
			"and its levels, the truncated bodies being those of C",
			"∀n:num. cone_level(K, cone_place(C, z), n) = cone_level(K, C, n)",
			Simp(Fwd(ConeLevelDef), Fwd(assignments)),
			Basic())
		separating := a.Have(
			"and its separating taps, which read the bodies alone",
			"∀J:set(num). ∀l:(num → (num → num) → num → num). "+
				"    cone_separating(K, cone_place(C, z), J, l) = cone_separating(K, C, J, l)",
			Simp(Fwd(ConeSeparatingDef), Fwd(assignments)),
			Basic())
		decaying := a.Have(
			"and the decay of its coefficients, which reads the bodies alone",
			"∀e M:real. cone_decays(K, ν, cone_place(C, z), e, M) = cone_decays(K, ν, C, e, M)",
			Simp(Fwd(ConeDecaysDef), Fwd(assignments)),
			Basic())
		a.Show(
			"only the sites of the legs change, and they stand in the plane",
			ConeContextOn.Intro(
				Case(
					"each variable has a finite alphabet",
					By(ConeAlphabets.Read(context))),
				Case(
					"which is not empty",
					By(ConeAlphabets.Read(context))),
				Case(
					"and a sector of positive length",
					By(ConeAlphabets.Read(context))),
				Case(
					"the legs stand at the points z(j) of the plane",
					By(sites)),
				Case(
					"the body has one format at the assignments of C",
					Simp(Fwd(assignments)),
					By(ConeOneFormat.Read(context))),
				Case(
					"an index with infinitely many labels is a leg",
					Simp(Fwd(assignments)),
					By(ConeInfiniteLegs.Read(context))),
				Case(
					"every level from some level on is a level of C",
					Simp(Fwd(levels)),
					By(ConeEventualLevel.Read(context))),
				Case(
					"the taps of C separate the assignments",
					Simp(Fwd(separating)),
					By(ConeSeparatingTaps.Read(context))),
				Case(
					"and the coefficients decay as they do in C",
					Simp(Fwd(decaying)),
					By(ConeDecay.Read(context)))))
	}),
})}

// ConeEmbeddedContext — reading the body of a context along a one-to-one map of assignments gives a
// context: D reads C along σ, its legs and their sites those of C and its body at an assignment x the
// body of C at σ(x), an assignment of C, so it has the format, the levels and the decay of C; the taps
// of C read at σ(x) separate the assignments of D, σ being one-to-one on them. The map need not reach
// every assignment of C: fixing some variables of a context at letters of their alphabets is such a
// reading.
var ConeEmbeddedContext = coneEmbeddedContextThm{family.Add(registry.ProofEntry{
	Name: "ConeEmbeddedContext",
	Key:  "prop_69619d88de9fec72",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A). ∀σ:((num → num) → num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"∀i:num. " +
				"    i < D.arity ⇒ finite(D.alphabet(i)) ∧ D.alphabet(i) ≠ ∅ ∧ fst(D.sector(i)) < snd(D.sector(i))",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ σ(x) ∈ cone_assignments(C)",
			"injective_on(cone_assignments(D), σ)",
			"cone_reads_along(C, D, σ)",
		},
		Conclusion: "cone_context_on(K, ν, D)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		context ConeContextFact[on.K],
		alphabets, into, injective, along Fact,
	) {
		oneToOne := a.Unfolded(injective, functions.InjectiveOnDef)
		legs := Read(ConeReadsAlongLegs, along)
		bodies := Read(ConeReadsAlongBodies, along)
		atLevels := a.Have(
			"a level of C is a level of D",
			"∀n:num. cone_level(K, C, n) ⇒ cone_level(K, D, n)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				level := b.Unfolded(b.Assume(), ConeLevelDef)
				b.Show(
					"at an assignment of D the truncated body is that of C at its image",
					Unfold(ConeLevelDef),
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]("x")
						member := c.Assume()
						c.Show(
							"a nonzero tensor on the legs",
							By(Normalized, level.At(c.TermAs[Fun[Nat, Nat]]("σ(x)")), bodies.At(x), legs, member, into.At(x)))
					}))
			}))
		J, _, taps := a.Unpack2(ConeSeparatingTaps.Read(context), "J", "l")
		e, M, decay := a.Unpack2(ConeDecay.Read(context), "e", "M")
		decaying := a.Have(
			"a nonzero coefficient of the body of D at x is one of C at σ(x), on the legs of C",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(D)",
					"D.body(x).coeff(y) ≠ K.zero",
				},
				Conclusion: "(∀j:num. ¬finite(D.body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ " +
					"ν(D.body(x).coeff(y)) ≤ M - e * Σ_{j<D.legs} COND(finite(D.body(x).labels(j)), &0, &y(j, 0))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				nonzero := b.Assume()
				image := b.Have(
					"the body at x is that of C at σ(x)",
					"D.body(x) = C.body(σ(x))",
					By(bodies, nonzero))
				b.Show(
					"which decays",
					image.Rw(),
					legs.Rw(),
					By(Read(ConeDecaysBound, decay).At(b.TermAs[Fun[Nat, Nat]]("σ(x)"), y), into.At(x), nonzero))
			}))
		a.Show(
			"so D is a context",
			ConeContextOn.Intro(
				Case(
					"its variables have finite alphabets",
					By(alphabets)),
				Case(
					"which are not empty",
					By(alphabets)),
				Case(
					"and sectors of positive length",
					By(alphabets)),
				Case(
					"its legs stand at the sites of those of C, in the plane",
					By(legs, Read(ConeReadsAlongSites, along), ConeLegsInPlane.Read(context))),
				Case(
					"its body has the one format of C",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						both := b.Assume()
						b.Show(
							"the bodies at x and y are those of C at σ(x) and σ(y)",
							By(
								Normalized,
								ConeOneFormat.Read(context).At(
									b.TermAs[Fun[Nat, Nat]]("σ(x)"),
									b.TermAs[Fun[Nat, Nat]]("σ(y)")),
								bodies.At(x),
								bodies.At(y),
								into.At(x),
								into.At(y),
								both))
					})),
				Case(
					"an infinite leg of its body is a leg of C",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						j := b.FixAs[Nat]("j")
						infinite := b.Assume()
						b.Show(
							"the body at x is that of C at σ(x)",
							By(
								Normalized,
								ConeInfiniteLegs.Read(context).At(b.TermAs[Fun[Nat, Nat]]("σ(x)"), j),
								bodies.At(x),
								legs,
								into.At(x),
								infinite))
					})),
				Case(
					"from the level on which C has levels, so has D",
					Derive(func(b *Argument) {
						N, level := b.UnpackAs[Nat](ConeEventualLevel.Read(context), "N")
						b.Take(N)
						b.Show(
							"each of them a level of D",
							By(level, atLevels))
					})),
				Case(
					"the taps of C, read at the image, separate the assignments of D",
					Derive(func(b *Argument) {
						b.Take(J)
						b.Take(b.TermAs[Fun2[Nat, Fun[Nat, Nat], Fun[Nat, Nat]]]("λj:num. λx:(num → num). l(j, σ(x))"))
						b.Show(
							"σ being one-to-one",
							Simp(Fwd(ConeSeparatingDef)),
							SplitConjAll(
								Case(
									"the taps are legs of D",
									By(Normalized, legs, Read(ConeSeparatingLegs, taps))),
								Case(
									"with finitely many labels",
									Derive(func(c *Argument) {
										j := c.FixAs[Nat]("j")
										x := c.FixAs[Fun[Nat, Nat]]("x")
										onTap := c.Assume()
										c.Show(
											"those of C at σ(x)",
											By(
												Normalized,
												Read(ConeSeparatingFinite, taps).At(j, c.TermAs[Fun[Nat, Nat]]("σ(x)")),
												bodies.At(x),
												into.At(x),
												onTap))
									})),
								Case(
									"a nonzero coefficient of the body at x carries l(j, σ(x)) on the tap j",
									Derive(func(c *Argument) {
										j := c.FixAs[Nat]("j")
										x := c.FixAs[Fun[Nat, Nat]]("x")
										y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
										nonzero := c.Assume()
										image := c.Have(
											"the body at x is that of C at σ(x)",
											"D.body(x) = C.body(σ(x))",
											By(bodies, nonzero))
										c.Show(
											"a nonzero coefficient of C at σ(x)",
											image.Rw(),
											By(Read(ConeSeparatingLabel, taps).At(j, c.TermAs[Fun[Nat, Nat]]("σ(x)"), y), into.At(x), nonzero))
									})),
								Case(
									"and the labels tell the assignments of D apart",
									Derive(func(c *Argument) {
										x := c.FixAs[Fun[Nat, Nat]]("x")
										y := c.FixAs[Fun[Nat, Nat]]("y")
										sameLabels := c.Assume()
										images := c.Have(
											"σ(x) and σ(y) carry the same labels on the taps, so they are equal",
											"σ(x) = σ(y)",
											By(
												Read(ConeSeparatingApart, taps).At(
													c.TermAs[Fun[Nat, Nat]]("σ(x)"),
													c.TermAs[Fun[Nat, Nat]]("σ(y)")),
												into.At(x),
												into.At(y),
												sameLabels))
										c.Show(
											"and σ is one-to-one",
											By(oneToOne.At(x, y), images, sameLabels))
									}))))
					})),
				Case(
					"and its coefficients decay with the constants e and M of C",
					Derive(func(b *Argument) {
						b.Take(e)
						b.Take(M)
						b.Show(
							"e being positive",
							Simp(Fwd(ConeDecaysDef)),
							By(Read(ConeDecaysRate, decay), decaying))
					}))))
	}),
})}

// ContextLegSites — a finite set S of sites of the plane, with the sites of the legs of two contexts
// C and D, is a finite set of sites of the plane that holds S and the site of every leg of C and of
// D: a context has finitely many legs, each standing in the plane.
var ContextLegSites = contextLegSitesThm{family.Add(registry.ProofEntry{
	Name: "ContextLegSites",
	Key:  "prop_15e5f6a0938d0437",
	Reading: "A finite set of sites of the plane with the sites of the legs of two contexts " +
		"is a finite set of sites of the plane, holding the set and the site of every leg.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A). ∀S:set(num → real).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"finite(S)",
			"S ⊆ vec_plane",
		},
		Conclusion: "finite(«legSites») ∧ " +
			"«legSites» ⊆ vec_plane ∧ " +
			"S ⊆ «legSites» ∧ " +
			"(∀j:num. j < C.legs ⇒ C.site(j) ∈ «legSites») ∧ " +
			"(∀j:num. j < D.legs ⇒ D.site(j) ∈ «legSites»)",
		Abbrev: Abbrev{
			// S with the sites of the legs of C and of D.
			{Name: "legSites", Text: "S ∪ " +
				"image(C.site, {j:num | j < C.legs}) ∪ " +
				"image(D.site, {j:num | j < D.legs})"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, D *Expr[ConeContext[A]],
		S *Expr[Set[Fun[Nat, Real]]],
		contextC, contextD, finiteS, inPlane Fact,
	) {
		finiteSites := a.Have(
			"S with the sites of the legs is finite",
			"finite(«legSites»)",
			By(finiteS, finite_set.FiniteUnion, finite_set.FiniteImage, num_segment.FiniteBelowStrict))
		legsInPlane := a.Have(
			"the legs of C and of D stand in the plane",
			"(∀j:num. j < C.legs ⇒ C.site(j) ∈ vec_plane) ∧ (∀j:num. j < D.legs ⇒ D.site(j) ∈ vec_plane)",
			By(ConeLegsInPlane.Read(contextC), ConeLegsInPlane.Read(contextD)))
		sitesInPlane := a.Have(
			"so S with the sites of the legs lies in the plane",
			"«legSites» ⊆ vec_plane",
			Simp(Fwd(set_order.UnionSubset), Fwd(set_image.ImageSubsetIff)),
			By(inPlane, legsInPlane))
		holds := a.Have(
			"S and the sites of the legs lie among them",
			"S ⊆ «legSites» ∧ "+
				"(∀j:num. j < C.legs ⇒ C.site(j) ∈ «legSites») ∧ "+
				"(∀j:num. j < D.legs ⇒ D.site(j) ∈ «legSites»)",
			BySets())
		a.Show(
			"a finite set of sites of the plane, holding S and the site of every leg",
			By(finiteSites, sitesInPlane, holds))
	}),
})}
