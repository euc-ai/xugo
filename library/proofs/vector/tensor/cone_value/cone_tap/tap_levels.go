// tap_levels.go — a level of a context is a level of the context with one more tap: the truncated
// body of the tap, the level, and the split of a term of the tapped tensor.
//
// Truncating a context with one more tap and tapping the truncated context give one tensor with
// rear taps.

package cone_tap

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapTruncatedBody — at an assignment x of a context C and at every level n, the truncated body
// of C with one more tap is the truncated body of C beside the tap's word. The tap's body is the body
// beside the word (ConeTapFields); the body's infinite legs are legs of C, and the word is its own
// truncation (ConeTapWord), so truncating the pair truncates the body alone
// (tensor_family.SiteTruncateJuxtapose).
var ConeTapTruncatedBody = coneTapTruncatedBodyThm{family.Add(registry.ProofEntry{
	Name: "ConeTapTruncatedBody",
	Key:  "prop_8962c46c7e7cb439",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀n:num. " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
		},
		Conclusion: "«tapCut» = " +
			"site_juxtapose(field_ring(K), C.legs, «truncated»(n, x), «tapWord»(C, f, x))",
		Abbrev: Abbrev{
			// The tapped body at x, truncated at the level n.
			{Name: "tapCut", Text: "site_truncate(field_ring(K), n, cone_tap(K, C, f, b).body(x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		n *Expr[Nat],
		x *Arrow[Nat, Nat],
		isField, context, assignment Fact,
	) {
		fieldRing := field.RingOn.Read(isField)
		fields := TapFieldClauses(a, At(ConeTapFields, K, C, f, b))
		word := a.Conjuncts(
			GroupPremises(isField, context, At(ConeTapWord, K, ν, C, f)),
			"the word's format has finitely many labels on every leg",
			"at each assignment the word is a nonzero tensor on its one leg",
			"and every truncation leaves it")
		infinite := a.Have(
			"an infinite leg of the body is a leg of C",
			"∀j:num. ¬finite(C.body(x).labels(j)) ⇒ j < C.legs",
			By(assignment, cone_context.ConeInfiniteLegs.Read(context)))
		inField := a.Have(
			"the coefficients of the body and of the word lie in K",
			"∀y:(num → num → num). C.body(x).coeff(y) ∈ K.carrier ∧ «tapWord»(C, f, x).coeff(y) ∈ K.carrier",
			By(
				isField,
				context,
				assignment,
				cone_context.ConeCoeffInField,
				site_tensor.SiteWordDef,
				site_tensor.SiteCoeffDef,
				comm_ring.OneIn.Read(fieldRing),
				comm_ring.ZeroIn.Read(fieldRing)))
		a.Show(
			"truncating the pair truncates the body, the word being its own truncation",
			By(
				fields.Body,
				infinite,
				inField,
				word[2],
				isField,
				tensor_family.SiteTruncateJuxtapose.At(
					K,
					a.TermAs[Nat]("C.legs"),
					n,
					a.TermAs[SiteTensor[A, Nat]]("C.body(x)"),
					a.TermAs[SiteTensor[A, Nat]]("«tapWord»(C, f, x)"))))
	}),
})}

// ConeTapLevel — a level of a context is a level of the context with one more tap. At an assignment
// the truncated body of the tap is the truncated body of the context beside the tap's word
// (ConeTapTruncatedBody): two nonzero tensors, on the legs of the context and on one leg
// (ConeTapWord), side by side a nonzero tensor (SiteJuxtaposeNonzero) on the legs of the tap, one
// more than the context has (SiteJuxtaposeOn, ConeTapFields).
var ConeTapLevel = coneTapLevelThm{family.Add(registry.ProofEntry{
	Name: "ConeTapLevel",
	Key:  "prop_72e7758c2ad6b8d6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_level(K, C, n)",
		},
		Conclusion: "cone_level(K, «tap», n)",
		Abbrev: Abbrev{
			{Name: "tap", Text: "cone_tap(K, C, f, b)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		n *Expr[Nat],
		isField, context, level Fact,
	) {
		fields := TapFieldClauses(a, At(ConeTapFields, K, C, f, b))
		ringOfField := a.TermAs[RingOps[A]]("field_ring(K)")
		legsC := a.TermAs[Nat]("C.legs")
		one := a.TermAs[Nat]("1")
		terms := a.Have(
			"at each assignment the truncated body of the tap is a nonzero tensor on its legs",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«tap»)"},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    {j:num | j < «tap».legs}, " +
					"    site_truncate(field_ring(K), n, «tap».body(x))) ∧ " +
					"site_nonzero(field_ring(K), site_truncate(field_ring(K), n, «tap».body(x)))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				ofTap := c.Assume()
				truncatedOld := c.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)")
				wordAtX := c.TermAs[SiteTensor[A, Nat]]("«tapWord»(C, f, x)")
				assignment := c.Have(
					"x is an assignment of C",
					"x ∈ cone_assignments(C)",
					By(Normalized, ofTap, fields.Assignments))
				sideBySide := c.Have(
					"the truncated body of the tap is the truncated body of C beside the tap's word",
					"site_truncate(field_ring(K), n, «tap».body(x)) = "+
						"site_juxtapose(field_ring(K), C.legs, «truncated»(n, x), «tapWord»(C, f, x))",
					By(isField, context, assignment, At(ConeTapTruncatedBody, K, ν, C, f, b, n, x)))
				oldBody := c.Conjuncts(
					c.Have(
						"at a level of C the truncated body is a nonzero tensor on the legs of C",
						"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, x)) ∧ "+
							"site_nonzero(field_ring(K), «truncated»(n, x))",
						By(level, assignment, cone_context.ConeLevelDef)),
					"the truncated body is a tensor on the legs of C",
					"and it is not zero")
				word := c.Conjuncts(
					c.Have(
						"and the word is a nonzero tensor on one leg",
						"site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(C, f, x)) ∧ "+
							"site_nonzero(field_ring(K), «tapWord»(C, f, x))",
						By(isField, context, assignment, At(ConeTapWord, K, ν, C, f))),
					"the word is a tensor on one leg",
					"and it is not zero")
				c.Show(
					"side by side they are a nonzero tensor on the legs of C and one more, the legs of the tap",
					By(
						fields.Legs,
						sideBySide,
						oldBody[0],
						oldBody[1],
						word[0],
						word[1],
						field.RingOn.Read(isField),
						field.FieldIntegralDomain.Read(isField),
						tensor_family.SiteJuxtaposeOn.At(ringOfField, legsC, one, truncatedOld, wordAtX),
						tensor_family.SiteJuxtaposeNonzero.At(ringOfField, legsC, one, truncatedOld, wordAtX)))
			}))
		a.Show(
			"which is what a level of the tap asks",
			By(terms, cone_context.ConeLevelDef))
	}),
})}

// ConeTapTermSplit — at a level n of a context D, over a set P of assignments and on a finite set S
// of sites holding the sites of the legs and the tap's site b, the truncated body of the tap of g,
// grouped at the sites of the tapped context, is the truncated body of D beside the tap's word,
// grouped with the legs at their sites and the tap's leg at b (ConeTapTruncatedBody, ConeTapFields);
// and that grouped juxtaposition restricts from, and to, the grouped body times the tap's word
// placed at b, the two blocks being tensors of one format over P
// (simultaneous_restriction.GroupJuxtaposeProduct).
var ConeTapTermSplit = coneTapTermSplitThm{family.Add(registry.ProofEntry{
	Name: "ConeTapTermSplit",
	Key:  "prop_176a694c40da8d57",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀D:cone_context(A). " +
			"∀g:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀P:set(num → num). " +
			"∀S:set(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, D)",
			"cone_level(K, D, n)",
			"finite(S)",
			"image(D.site, {j:num | j < D.legs}) ⊆ S",
			"b ∈ S",
			"P ⊆ cone_assignments(D)",
		},
		Conclusion: "(∀x:(num → num). x ∈ P ⇒ «tapped»(x) = «beside»(x)) ∧ " +
			"mutual_simultaneous_restriction(K, ν, S, P, «beside», «apart»)",
		Abbrev: Abbrev{
			// The truncated body of an assignment.
			{Name: "cut", Text: "λx:(num → num). site_truncate(field_ring(K), n, D.body(x))"},
			// The truncated body of the tap grouped at its sites; the truncated body beside the tap's
			// word, grouped; and the two grouped apart.
			{Name: "tapped", Text: "λx:(num → num). " +
				"    site_group(field_ring(K), " +
				"        site_truncate(field_ring(K), n, cone_tap(K, D, g, b).body(x)), " +
				"        cone_tap(K, D, g, b).site)"},
			{Name: "beside", Text: "λx:(num → num). " +
				"    site_group(field_ring(K), " +
				"        site_juxtapose(field_ring(K), D.legs, «cut»(x), «tapWord»(D, g, x)), " +
				"        λj:num. COND(j < D.legs, D.site(j), b))"},
			{Name: "apart", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), «cut»(x), D.site), " +
				"        site_group(field_ring(K), «tapWord»(D, g, x), λj:num. b))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		D *Expr[ConeContext[A]],
		g *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		P *Expr[Set[Fun[Nat, Nat]]],
		S *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		isField, valuationOne, context, level, finiteS, legImage, tapIn, inAssignments Fact,
	) {
		terms := a.Unfolded(level, cone_context.ConeLevelDef)
		tapImage := a.Have(
			"the site of the tap's one leg lies in S",
			"image(λj:num. b, {j:num | j < 1}) ⊆ S",
			BySets(tapIn))
		assigned := a.Have(
			"a member of P is an assignment",
			"∀e:(num → num). e ∈ P ⇒ e ∈ cone_assignments(D)",
			BySets(inAssignments))
		bodies := a.Conjuncts(
			GroupPremises(
				isField, context, level, finiteS, legImage, At(cone_context.ConeGroupedBodyFormat, K, ν, D, n, S)),
			"the truncated bodies of the assignments have one format",
			"grouped at the sites of the legs they are tensors on S",
			"of one format")
		truncatedFormat := bodies[0]

		// The tapped body, grouped at the tapped sites.
		tapSites := a.Have(
			"the tapped context has the sites of the legs and then b",
			"cone_tap(K, D, g, b).site = (λj:num. COND(j < D.legs, D.site(j), b))",
			By(At(ConeTapFields, K, D, g, b)))
		same := a.Have(
			"at a member of P the truncated tapped body, grouped at the "+
				"tapped sites, is the truncated body beside the tap's word, grouped",
			"∀x:(num → num). x ∈ P ⇒ «tapped»(x) = «beside»(x)",
			Derive(func(l *Argument) {
				x := l.FixAs[Fun[Nat, Nat]]("x")
				inP := l.Assume()
				tapBody := l.Have(
					"the truncated tapped body is the truncated body beside the tap's word",
					"site_truncate(field_ring(K), n, cone_tap(K, D, g, b).body(x)) = "+
						"site_juxtapose(field_ring(K), D.legs, «cut»(x), «tapWord»(D, g, x))",
					By(assigned.At(x), inP, isField, context, At(ConeTapTruncatedBody, K, ν, D, g, b, n, x)))
				l.Show(
					"by the tapped body and the tapped sites",
					By(tapBody, tapSites))
			}))

		// Grouped, the truncated body beside the tap's word against the grouped body times the placed word.
		legFormats := a.Have(
			"at a member of P the truncated body is a tensor on the legs and the tap's word one on its leg",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < D.legs}, «cut»(e)) ∧ " +
					"site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(D, g, e))",
			},
			Derive(func(l *Argument) {
				e := l.FixAs[Fun[Nat, Nat]]("e")
				inP := l.Assume()
				l.Show(
					"the first by the level, the second as the word of a tap",
					By(assigned.At(e), inP, isField, context, terms.At(e), At(ConeTapWord, K, ν, D, g)))
			}))
		wordFormat := a.Have(
			"the tap's words have one format",
			"∀x y:(num → num). «tapWord»(D, g, x).labels = «tapWord»(D, g, y).labels",
			Simp(Fwd(site_tensor.SiteWordDef)),
			Basic())
		legLabels := a.Have(
			"and so have the truncated bodies of the members of P",
			Statement{
				Binders:    "∀x y:(num → num).",
				Hypotheses: []string{"x ∈ P", "y ∈ P"},
				Conclusion: "«cut»(x).labels = «cut»(y).labels ∧ " +
					"«tapWord»(D, g, x).labels = «tapWord»(D, g, y).labels",
			},
			Derive(func(l *Argument) {
				x := l.FixAs[Fun[Nat, Nat]]("x")
				y := l.FixAs[Fun[Nat, Nat]]("y")
				both := l.Conjuncts(
					l.Assume(),
					"x is a member of P",
					"and so is y")
				l.Show(
					"the formats of two assignments",
					By(assigned.At(x), assigned.At(y), both[0], both[1], truncatedFormat.At(x, y), wordFormat.At(x, y)))
			}))
		juxtaposed := a.Have(
			"a juxtaposition grouped at its sites and the product of "+
				"its two blocks grouped at theirs restrict from each other",
			"mutual_simultaneous_restriction(K, ν, S, P, «beside», «apart»)",
			By(
				isField,
				valuationOne,
				finiteS,
				legImage,
				tapImage,
				legFormats,
				legLabels,
				At(simultaneous_restriction.GroupJuxtaposeProduct,
					K,
					ν,
					S,
					P,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«cut»"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«tapWord»(D, g)"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("D.site"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. b"),
					a.TermAs[Nat]("D.legs"),
					a.TermAs[Nat]("1"))))
		a.Show(
			"the term and its two readings",
			By(same, juxtaposed))
	}),
})}

// ConeTruncateTapBacked — at every level n, the truncation of a context C with one more tap and the
// truncation of C with that tap have one tensor with rear taps. Both keep the variables, alphabets,
// sectors and sites of C with the tap and the assignments of C (cone_context.ConeTruncateFields,
// ConeTapFields), and at an assignment the first truncates the body beside the tap's word while the
// second puts the truncated body beside the same word, the truncation having C's assignments: these
// are one tensor (ConeTapTruncatedBody). Two contexts with the same fields and the same bodies at
// every assignment have one tensor with rear taps (cone_value.ConeBackedBodies).
var ConeTruncateTapBacked = coneTruncateTapBackedThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncateTapBacked",
	Key:  "prop_198e7fcaa3949faa",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "cone_backed(K, cone_truncate(K, n, cone_tap(K, C, f, b)), r) = " +
			"cone_backed(K, cone_tap(K, cone_truncate(K, n, C), f, b), r)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		n *Expr[Nat],
		r *Expr[Real],
		isField, context Fact,
	) {
		tapped := a.TermAs[ConeContext[A]]("cone_tap(K, C, f, b)")
		truncated := a.TermAs[ConeContext[A]]("cone_truncate(K, n, C)")
		truncatedTap := cone_context.ConeTruncateFields.At(K, n, tapped)
		truncatedC := cone_context.ConeTruncateFields.At(K, n, C)
		tapOfC := At(ConeTapFields, K, C, f, b)
		tapOfTruncation := TapFieldClauses(a, At(ConeTapFields, K, truncated, f, b))
		fields := a.Have(
			"the two have the variables, alphabets, sectors and sites of the tap",
			"cone_truncate(K, n, cone_tap(K, C, f, b)).arity = "+
				"cone_tap(K, cone_truncate(K, n, C), f, b).arity ∧ "+
				"cone_truncate(K, n, cone_tap(K, C, f, b)).alphabet = "+
				"cone_tap(K, cone_truncate(K, n, C), f, b).alphabet ∧ "+
				"cone_truncate(K, n, cone_tap(K, C, f, b)).sector = "+
				"cone_tap(K, cone_truncate(K, n, C), f, b).sector ∧ "+
				"cone_truncate(K, n, cone_tap(K, C, f, b)).site = cone_tap(K, cone_truncate(K, n, C), f, b).site",
			By(
				truncatedTap,
				truncatedC,
				tapOfC,
				tapOfTruncation.Arity,
				tapOfTruncation.Alphabets,
				tapOfTruncation.Sectors,
				tapOfTruncation.Sites))
		sameAssignments := a.Have(
			"the truncation of the tap has C's assignments",
			"cone_assignments(cone_truncate(K, n, cone_tap(K, C, f, b))) = cone_assignments(C)",
			By(truncatedTap, tapOfC))
		sameWord := a.Have(
			"the truncation of C has C's assignments, so its tap sets the word the tap of C sets",
			"∀x:(num → num). «tapWord»(cone_truncate(K, n, C), f, x) = «tapWord»(C, f, x)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				truncatedAssignments := c.Have(
					"the truncation of C has C's assignments",
					"cone_assignments(cone_truncate(K, n, C)) = cone_assignments(C)",
					By(truncatedC))
				c.Show(
					"one set of labels, one word",
					truncatedAssignments.Rw(),
					Basic())
			}))
		bodies := a.Have(
			"at every assignment the two bodies agree",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "cone_truncate(K, n, cone_tap(K, C, f, b)).body(x) = " +
					"cone_tap(K, cone_truncate(K, n, C), f, b).body(x)",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				assignment := c.Assume()
				c.Show(
					"the truncated body beside the word, either way",
					By(
						truncatedTap,
						truncatedC,
						tapOfTruncation.Legs,
						tapOfTruncation.Body,
						sameWord.At(x),
						isField,
						context,
						assignment,
						ConeTapTruncatedBody.At(K, ν, C, f, b, n, x)))
			}))
		a.Show(
			"so the two tensors with rear taps are one",
			By(
				fields,
				sameAssignments,
				bodies,
				At(cone_value.ConeBackedBodies,
					K,
					a.TermAs[ConeContext[A]]("cone_truncate(K, n, cone_tap(K, C, f, b))"),
					a.TermAs[ConeContext[A]]("cone_tap(K, cone_truncate(K, n, C), f, b)"),
					r)))
	}),
})}
