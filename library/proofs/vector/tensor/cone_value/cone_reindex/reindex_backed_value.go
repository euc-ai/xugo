// reindex_backed_value.go — the tensors with rear taps of C and of D read along a triangular change
// of variables take one value, and truncating both contexts at one level keeps the change.

package cone_reindex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTruncateReindex — truncating two contexts at a level of both keeps a triangular change of
// variables between them: the truncations are contexts (cone_context.ConeTruncateContext) whose legs
// have finitely many labels (tensor_family.SiteTruncateLabelsFinite), with the variables, alphabets,
// sectors, legs and sites of the contexts, and D's truncated body is C's read along σ.
var ConeTruncateReindex = coneTruncateReindexThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncateReindex",
	Key:  "prop_5046e7022d4f4f24",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_level(K, C, n)",
			"cone_level(K, D, n)",
			"cone_triangular(C, D, σ)",
			"cone_reads_along(C, D, σ)",
		},
		Conclusion: "cone_context_on(K, ν, cone_truncate(K, n, C)) ∧ " +
			"cone_context_on(K, ν, cone_truncate(K, n, D)) ∧ " +
			"cone_finite_legs(cone_truncate(K, n, C)) ∧ " +
			"cone_finite_legs(cone_truncate(K, n, D)) ∧ " +
			"cone_triangular(cone_truncate(K, n, C), cone_truncate(K, n, D), σ) ∧ " +
			"cone_reads_along(cone_truncate(K, n, C), cone_truncate(K, n, D), σ)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		n *Expr[Nat],
		contextC, contextD, levelC, levelD, triangular, reads Fact,
	) {
		contexts := a.Have(
			"truncating a context at one of its levels gives a context",
			"cone_context_on(K, ν, cone_truncate(K, n, C)) ∧ cone_context_on(K, ν, cone_truncate(K, n, D))",
			By(contextC, contextD, levelC, levelD, cone_context.ConeTruncateContext))
		finiteLegs := a.Have(
			"whose legs have finitely many labels, a truncation having finitely many at each index",
			"cone_finite_legs(cone_truncate(K, n, C)) ∧ cone_finite_legs(cone_truncate(K, n, D))",
			By(
				cone_context.ConeFiniteLegsDef,
				cone_context.ConeTruncateDef,
				tensor_family.SiteTruncateLabelsFinite))
		triangularSpelled := a.Simplified(
			triangular,
			Fwd(ConeTriangularDef),
			Fwd(cone_context.ConeAssignmentsDef))
		change := a.Have(
			"the truncations have the assignments and sectors of the contexts, so σ is still triangular",
			"cone_triangular(cone_truncate(K, n, C), cone_truncate(K, n, D), σ)",
			ConeTriangularDef.Intro(
				Simp(Fwd(cone_context.ConeTruncateDef), Fwd(cone_context.ConeAssignmentsDef)),
				By(triangularSpelled)))
		bodiesSpelled := a.Simplified(
			cone_context.ConeReadsAlongBodies.Read(reads),
			Fwd(cone_context.ConeAssignmentsDef))
		reading := a.Have(
			"they keep the legs and sites, and D's truncated body is C's read along σ",
			"cone_reads_along(cone_truncate(K, n, C), cone_truncate(K, n, D), σ)",
			Simp(
				Fwd(cone_context.ConeReadsAlongDef),
				Fwd(cone_context.ConeTruncateDef),
				Fwd(cone_context.ConeAssignmentsDef)),
			By(
				cone_context.ConeReadsAlongLegs.Read(reads),
				cone_context.ConeReadsAlongSites.Read(reads),
				bodiesSpelled))
		a.Show(
			"so the truncations satisfy every hypothesis of the change",
			By(contexts, finiteLegs, change, reading))
	}),
})}

// ReindexBackedValue — the tensors with rear taps of C and of D, finite-legged contexts with D's
// body read from C's along a triangular change of variables σ, take one value under a tensor
// functional at every radius r > 0. List for each context the pairs of a variable with a rear
// point, at the radius one, of a sector of C or of D that the variable's sector lies within: each
// tensor with rear taps has the value of the placed lettered tensor with those taps
// (ConeBackedExtendedValue). At every point the letters the listing of D reads determine each
// other exactly when those the listing of C reads along σ do (ExtendedListingLetters,
// TriangularExtendedLetters), so the two placed tensors take one value (ReindexPlacedValue).
var ReindexBackedValue = reindexBackedValueThm{family.Add(registry.ProofEntry{
	Name: "ReindexBackedValue",
	Key:  "prop_62f333894bcea522",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_finite_legs(C)",
			"cone_finite_legs(D)",
			"cone_triangular(C, D, σ)",
			"cone_reads_along(C, D, σ)",
			"&0 < r",
		},
		Conclusion: "p(cone_backed(K, D, r)) = p(cone_backed(K, C, r))",
		Abbrev: Abbrev{
			{Name: "sectors", Text: "{J:prod(real, real) | " +
				"    (∃k:num. k < C.arity ∧ J = C.sector(k)) ∨ (∃k:num. k < D.arity ∧ J = D.sector(k))}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		contextC, contextD, finiteC, finiteD, triangular, reads, positive Fact,
	) {
		sectors := a.TermAs[Set[Prod[Real, Real]]]("«sectors»")
		asImages := a.Have(
			"the sectors of C and D are the images of their variables",
			"«sectors» = image(C.sector, {k:num | k < C.arity}) ∪ image(D.sector, {k:num | k < D.arity})",
			BySets())
		finiteSectors := a.Have(
			"so there are finitely many",
			"finite(«sectors»)",
			By(asImages, finite_set.FiniteImage, num_segment.FiniteBelowStrict, finite_set.FiniteUnion))
		eachSector := a.Have(
			"and they hold the sector of every variable of C and of D",
			"(∀i:num. i < C.arity ⇒ C.sector(i) ∈ «sectors») ∧ (∀i:num. i < D.arity ⇒ D.sector(i) ∈ «sectors»)",
			BySets())
		// List the extended pairs of C below N, one-to-one: the tensor with rear taps of C has the
		// value of its placed lettered tensor with those taps.
		δ, N, listingC := a.Unpack2As[Fun[Nat, Prod[Nat, Fun[Nat, Real]]], Nat](
			GroupPremises(
				functional,
				contextC,
				finiteC,
				finiteSectors,
				eachSector,
				positive,
				At(ConeBackedExtendedValue, K, ν, p, C, sectors, r)),
			"δ",
			"N")
		listedC := a.Conjuncts(
			listingC,
			"δ lists the extended pairs of C, one-to-one",
			"the lettered tensor of C with those taps is not zero",
			"and its placement has the value of the tensor with rear taps of C")
		// Likewise γ lists those of D below M.
		γ, M, listingD := a.Unpack2As[Fun[Nat, Prod[Nat, Fun[Nat, Real]]], Nat](
			GroupPremises(
				functional,
				contextD,
				finiteD,
				finiteSectors,
				eachSector,
				positive,
				At(ConeBackedExtendedValue, K, ν, p, D, sectors, r)),
			"γ",
			"M")
		listedD := a.Conjuncts(
			listingD,
			"γ lists the extended pairs of D, one-to-one",
			"the lettered tensor of D with those taps is not zero",
			"and its placement has the value of the tensor with rear taps of D")
		letters := a.Have(
			"at every point e the letters the listing of D reads determine "+
				"each other exactly when those the listing of C reads along σ do",
			"«matchedListings»",
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Real]]("e")
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				assignments := b.Assume()
				lettersD := b.Have(
					"the listing of D reads the letters of the variables "+
						"whose sector lies within one with e as a rear point",
					"(∀l:num. l < M ∧ snd(γ(l)) = e ⇒ x(fst(γ(l))) = y(fst(γ(l)))) ⇔ "+
						"(∀i:num. "+
						"    i < D.arity ∧ "+
						"    (∃J:prod(real, real). "+
						"        J ∈ «sectors» ∧ sector_within(D.sector(i), J) ∧ e ∈ sector_rear_points(J, &1)) ⇒ "+
						"    x(i) = y(i))",
					By(listedD[0], functions.BijectiveOnDef, At(ExtendedListingLetters, D, sectors, γ, M, e, x, y)))
				lettersC := b.Have(
					"and so does the listing of C, along σ",
					"(∀l:num. l < N ∧ snd(δ(l)) = e ⇒ σ(x, fst(δ(l))) = σ(y, fst(δ(l)))) ⇔ "+
						"(∀i:num. "+
						"    i < C.arity ∧ "+
						"    (∃J:prod(real, real). "+
						"        J ∈ «sectors» ∧ sector_within(C.sector(i), J) ∧ e ∈ sector_rear_points(J, &1)) ⇒ "+
						"    σ(x, i) = σ(y, i))",
					By(
						listedC[0],
						functions.BijectiveOnDef,
						At(
							ExtendedListingLetters,
							C,
							sectors,
							δ,
							N,
							e,
							b.TermAs[Fun[Nat, Nat]]("σ(x)"),
							b.TermAs[Fun[Nat, Nat]]("σ(y)"))))
				b.Show(
					"and the triangular change matches the two readings",
					By(assignments, triangular, lettersD, lettersC, At(TriangularExtendedLetters, C, D, σ, e, x, y)))
			}))
		listedOnC := a.Unfolded(listedC[0], functions.BijectiveOnDef)
		listedOnD := a.Unfolded(listedD[0], functions.BijectiveOnDef)
		tapsC := a.Have(
			"the extended taps of C are variables of C at points of the plane",
			"∀l:num. l < N ⇒ fst(δ(l)) < C.arity ∧ snd(δ(l)) ∈ vec_plane",
			BySets(listedOnC, plane_sector.SectorRearPointsInPlane))
		tapsD := a.Have(
			"and those of D variables of D",
			"∀l:num. l < M ⇒ fst(γ(l)) < D.arity ∧ snd(γ(l)) ∈ vec_plane",
			BySets(listedOnD, plane_sector.SectorRearPointsInPlane))
		a.Show(
			"so the two placed lettered tensors, and the two tensors with rear taps, take one value",
			By(
				functional,
				contextC,
				contextD,
				finiteC,
				finiteD,
				triangular,
				reads,
				positive,
				tapsC,
				listedOnC,
				tapsD,
				listedOnD,
				letters,
				listedC[1],
				listedC[2],
				listedD[2],
				At(ReindexPlacedValue, K, ν, p, C, D, σ, δ, γ, N, M, r)))
	}),
})}
