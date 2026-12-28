// truncations.go — the truncations of a context: truncated at one of its levels a context is again
// a context; at every level the truncated bodies are tensors on the legs and have one format,
// grouped at the sites of the legs too; and two assignments whose bodies, truncated or not, are
// nonzero at one choice of labels are equal.

package cone_context

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTruncateContext — a context truncated at a level where every truncated
// term is a nonzero tensor on the legs is again a context: the truncation
// keeps the variables, alphabets, sectors, legs and sites, so it has the
// assignments of C; its terms have finitely many labels on every leg, so
// each is its own truncation at every level and no leg is infinite; a
// nonzero coefficient of a truncated term is one of the term, so the taps of
// C still separate, and its ν is at most M, the decay of C at sum zero.
var ConeTruncateContext = coneTruncateContextThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncateContext",
	Key:  "prop_a8bec44dc6db7f0a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀n:num. ∀C:cone_context(A).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_level(K, C, n)",
		},
		Conclusion: "cone_context_on(K, ν, cone_truncate(K, n, C))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		n *Expr[Nat],
		C *Expr[ConeContext[A]],
		context ConeContextFact[on.K],
		level Fact,
	) {
		terms := a.Unfolded(level, ConeLevelDef)
		same := a.Have(
			"the truncation has the variables and alphabets of C, so its assignments",
			"cone_assignments(cone_truncate(K, n, C)) = cone_assignments(C)",
			Simp(Fwd(ConeAssignmentsDef), Fwd(ConeTruncateDef)),
			Refl())
		finiteLegs := a.Have(
			"every leg of a truncated term has finitely many labels",
			"∀x:(num → num). ∀j:num. x ∈ cone_assignments(C) ⇒ finite(«truncated»(n, x).labels(j))",
			By(terms, site_tensor.SiteTensorOnDef))
		again := a.Have(
			"so a truncated term is its own truncation at every level",
			Statement{
				Binders: "∀m:num. ∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_truncate(field_ring(K), m, «truncated»(n, x)) = «truncated»(n, x)",
			},
			By(finiteLegs, tensor_family.SiteTruncateFinite))
		atLevels := a.Have(
			"so every level is a level of the truncation",
			"∀m:num. cone_level(K, cone_truncate(K, n, C), m)",
			Simp(Fwd(ConeLevelDef)),
			same.Rw(),
			By(terms, again))
		format := a.Have(
			"the truncated terms share the format of the terms",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«truncated»(n, x).labels = «truncated»(n, y).labels",
			},
			By(Normalized, ConeOneFormat.Read(context)))
		kept := a.Have(
			"a nonzero coefficient of a truncated term is the coefficient of the term",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"«truncated»(n, x).coeff(y) ≠ K.zero",
				},
				Conclusion: "«truncated»(n, x).coeff(y) = C.body(x).coeff(y) ∧ C.body(x).coeff(y) ≠ K.zero",
			},
			By(tensor_family.SiteTruncateDef))
		_, _, taps := a.Unpack2(ConeSeparatingTaps.Read(context), "J", "l")
		separating := a.Have(
			"J and l are separating taps of the truncation, its nonzero coefficients being the body's",
			"cone_separating(K, cone_truncate(K, n, C), J, l)",
			Simp(Fwd(ConeSeparatingDef)),
			same.Rw(),
			By(
				Read(ConeSeparatingLegs, taps),
				finiteLegs,
				Read(ConeSeparatingLabel, taps),
				kept,
				Read(ConeSeparatingApart, taps)))
		e, M, decay := a.Unpack2(ConeDecay.Read(context))
		nonneg := a.Have(
			"the sum of the indices is never negative",
			"∀x:(num → num). ∀y:(num → num → num). "+
				"    &0 ≤ Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &y(j, 0))",
			ByArith(real_sum.Nonneg))
		zero := a.Have(
			"over the legs of a truncated term, all finite, it is zero",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "Σ_{j<C.legs} COND(finite(«truncated»(n, x).labels(j)), &0, &y(j, 0)) = &0",
			},
			By(finiteLegs, real_sum.EqZero))
		bounded := a.Have(
			"so ν of a nonzero coefficient of a truncated term is at most M",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"«truncated»(n, x).coeff(y) ≠ K.zero",
				},
				Conclusion: "ν(«truncated»(n, x).coeff(y)) ≤ " +
					"M - e * Σ_{j<C.legs} COND(finite(«truncated»(n, x).labels(j)), &0, &y(j, 0))",
			},
			Derive(func(b *Argument) {
				x := b.Fix()
				y := b.Fix()
				nonzero := b.Assume()
				b.Show(
					"e times a nonnegative sum takes nothing from M, and the truncated sum is zero",
					ByArith(
						kept.At(x, y),
						Read(ConeDecaysBound, decay).At(x, y),
						nonneg.At(x, y),
						zero.At(x, y),
						Read(ConeDecaysRate, decay),
						nonzero))
			}))
		a.Show(
			"so the truncation of C at n is a context",
			ConeContextOn.Intro(
				Case(
					"its variables have the finite alphabets of those of C",
					By(ConeAlphabets.Read(context))),
				Case(
					"which are not empty",
					By(ConeAlphabets.Read(context))),
				Case(
					"and their sectors, of positive length",
					By(ConeAlphabets.Read(context))),
				Case(
					"its legs stand at the sites of those of C, in the plane",
					By(ConeLegsInPlane.Read(context))),
				Case(
					"its body has one format",
					same.Rw(),
					By(format)),
				Case(
					"no leg of it is infinite",
					same.Rw(),
					By(finiteLegs)),
				Case(
					"every level is a level of it",
					By(atLevels)),
				Case(
					"the taps of C separate its assignments",
					By(Normalized, separating)),
				Case(
					"and its coefficients decay with the constants e and M of C",
					Derive(func(b *Argument) {
						b.Take(e)
						b.Take(M)
						b.Show(
							"no leg of a truncated term is infinite",
							Simp(Fwd(ConeDecaysDef)),
							same.Rw(),
							By(Read(ConeDecaysRate, decay), finiteLegs, bounded))
					}))))
	}),
})}

// ConeTruncateOnLegs — at every level the truncated bodies of a context at its assignments are
// tensors on the legs: they are from some level N on, so at the level n + N, and lowering the
// level keeps a truncation a tensor on the legs, the infinite legs being legs.
var ConeTruncateOnLegs = coneTruncateOnLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncateOnLegs",
	Key:  "prop_5a7d376db06e2aec",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀x:(num → num).",
		Hypotheses: []string{"cone_context_on(K, ν, C)", "x ∈ cone_assignments(C)"},
		Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, x))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		x *Arrow[Nat, Nat],
		context ConeContextFact[on.K],
		isAssignment Fact,
	) {
		_, level := a.UnpackAs[Nat](ConeEventualLevel.Read(context), "N")
		high := a.TermAs[Nat]("n + N")
		isLevel := a.Have(
			"n + N, at least N, is a level of C",
			"cone_level(K, C, n + N)",
			ByArith(level.At(high)))
		above := a.Have(
			"so the truncated body at x is a tensor on the legs at the level n + N",
			"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n + N, x))",
			By(a.Unfolded(isLevel, ConeLevelDef).At(x), isAssignment))
		a.Show(
			"and so at the level n below it, its infinite legs being legs",
			ByArith(
				above,
				ConeInfiniteLegs.Read(context).AsFact().At(x),
				isAssignment,
				At(
					tensor_family.SiteTruncateOnBelow,
					a.TermAs[RingOps[A]]("field_ring(K)"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
					n,
					high,
					a.TermAs[SiteTensor[A, Nat]]("C.body(x)"))))
	}),
})}

// ConeTapsSeparate — two assignments of a context whose truncated bodies are both nonzero at one
// choice t of labels are the same: a truncation keeps the coefficient of its body where it is not
// zero, so the bodies are both nonzero at t, and two such assignments are one (ConeBodiesSeparate).
var ConeTapsSeparate = coneTapsSeparateThm{family.Add(registry.ProofEntry{
	Name: "ConeTapsSeparate",
	Key:  "prop_6d6bc71ea9d60b28",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀n:num. " +
			"∀x y:(num → num). " +
			"∀t:(num → num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
			"y ∈ cone_assignments(C)",
			"«truncated»(n, x).coeff(t) ≠ K.zero",
			"«truncated»(n, y).coeff(t) ≠ K.zero",
		},
		Conclusion: "x = y",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		x, y *Arrow[Nat, Nat],
		t *Arrow2[Nat, Nat, Nat],
		context ConeContextFact[on.K],
		inX, inY, nonzeroX, nonzeroY Fact,
	) {
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		bodies := a.Have(
			"the bodies at x and at y are not zero at t, where their truncations keep their coefficients",
			"C.body(x).coeff(t) ≠ K.zero ∧ C.body(y).coeff(t) ≠ K.zero",
			By(
				nonzeroX,
				nonzeroY,
				At(tensor_family.SiteTruncateCoeff, F, n, a.TermAs[SiteTensor[A, Nat]]("C.body(x)"), t),
				At(tensor_family.SiteTruncateCoeff, F, n, a.TermAs[SiteTensor[A, Nat]]("C.body(y)"), t)))
		a.Show(
			"and two assignments whose bodies are not zero at one choice are the same",
			By(context, inX, inY, bodies, At(ConeBodiesSeparate, K, ν, C, x, y, t)))
	}),
})}

// ConeGroupedBodyFormat — at a level n of a context, the truncated bodies of the assignments have
// one format, and grouped at the sites of the legs they are tensors of one format on every finite
// set S that holds those sites. The bodies have one format (ConeOneFormat) and the labels of a
// truncation, and of a grouping, are read off the labels alone; at the level a truncated body is a
// tensor on the legs, so grouped it is one on their sites (index_placement.GroupOn), which lie in S.
var ConeGroupedBodyFormat = coneGroupedBodyFormatThm{family.Add(registry.ProofEntry{
	Name: "ConeGroupedBodyFormat",
	Key:  "prop_8cbd9a0a3ae8aab7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀S:set(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_level(K, C, n)",
			"finite(S)",
			"image(C.site, {j:num | j < C.legs}) ⊆ S",
		},
		Conclusion: "(∀x y:(num → num). " +
			"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ " +
			"    «truncated»(n, x).labels = «truncated»(n, y).labels) ∧ " +
			"(∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_tensor_on(field_ring(K), S, «grouped»(x))) ∧ " +
			"(∀x y:(num → num). " +
			"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ " +
			"    «grouped»(x).labels = «grouped»(y).labels)",
		Abbrev: Abbrev{
			// The truncated body of an assignment grouped at the sites of the legs.
			{Name: "grouped", Text: "λx:(num → num). site_group(field_ring(K), «truncated»(n, x), C.site)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		S *Expr[Set[Fun[Nat, Real]]],
		isField, context, level, finiteS, legsIn Fact,
	) {
		oneFormat := a.Have(
			"the truncated bodies have one format",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«truncated»(n, x).labels = «truncated»(n, y).labels",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				both := b.Assume()
				bodies := b.Have(
					"the bodies at x and at y have the same labels",
					"C.body(x).labels = C.body(y).labels",
					By(both, ConeOneFormat.Read(context)))
				b.Show(
					"and the labels of a truncation are read off the labels",
					Simp(Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
					bodies.Rw(),
					Basic())
			}))
		onS := a.Have(
			"each truncated body, grouped at the sites of the legs, is a tensor on S",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_tensor_on(field_ring(K), S, «grouped»(x))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				inA := b.Assume()
				onLegs := b.Have(
					"at the level the truncated body is a tensor on the legs",
					"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, x))",
					By(level, inA, ConeLevelDef))
				b.Show(
					"grouped it is one on the sites of the legs, which lie in S",
					By(
						onLegs,
						finiteS,
						legsIn,
						index_placement.GroupOn.Read(field.RingOn.Read(isField)),
						site_tensor.OnMono.At(
							b.TermAs[RingOps[A]]("field_ring(K)"),
							b.TermAs[Set[Fun[Nat, Real]]]("image(C.site, {j:num | j < C.legs})"),
							S,
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«grouped»(x)"))))
			}))
		sameLabels := a.Have(
			"and the grouped bodies have one format",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«grouped»(x).labels = «grouped»(y).labels",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				both := b.Assume()
				truncated := b.Have(
					"the truncated bodies at x and at y have the same labels",
					"«truncated»(n, x).labels = «truncated»(n, y).labels",
					By(both, oneFormat))
				b.Show(
					"and the labels of a grouping are read off the labels",
					Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
					truncated.Rw(),
					Basic())
			}))
		a.Show(
			"the one format and the tensors on S",
			By(oneFormat, onS, sameLabels))
	}),
})}

// ConeBodiesSeparate — two assignments of a context whose bodies are both nonzero at one choice t
// of labels are the same: on every separating tap t carries the label of each of them, and the
// labels on the taps tell the assignments apart.
var ConeBodiesSeparate = coneBodiesSeparateThm{family.Add(registry.ProofEntry{
	Name: "ConeBodiesSeparate",
	Key:  "prop_8f89f27238095f07",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀x y:(num → num). " +
			"∀t:(num → num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
			"y ∈ cone_assignments(C)",
			"C.body(x).coeff(t) ≠ K.zero",
			"C.body(y).coeff(t) ≠ K.zero",
		},
		Conclusion: "x = y",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		x, y *Arrow[Nat, Nat],
		t *Arrow2[Nat, Nat, Nat],
		context ConeContextFact[on.K],
		inX, inY, nonzeroX, nonzeroY Fact,
	) {
		_, _, taps := a.Unpack2As[Set[Nat], Fun2[Nat, Fun[Nat, Nat], Fun[Nat, Nat]]](
			ConeSeparatingTaps.Read(context), "J", "l")
		carried := Read(ConeSeparatingLabel, taps)
		agree := a.Have(
			"on every tap t carries the label of x and the label of y",
			"∀j:num. j ∈ J ⇒ l(j, x) = l(j, y)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]()
				inJ := b.Assume()
				b.Show(
					"both are t(j)",
					By(Normalized, carried.At(j, x, t), carried.At(j, y, t), inJ, inX, inY, nonzeroX, nonzeroY))
			}))
		a.Show(
			"and the taps tell x from y",
			By(Read(ConeSeparatingApart, taps).At(x, y), agree, inX, inY))
	}),
})}
