// rear_words.go — the rear words of a context: at a point that is a rear point of no sector the
// rear word is the empty label; the rear sites, the rear points of the sectors with the origin, are
// finitely many points of the plane, and so are the sites, with the sites of the legs; the basis
// tensor of a rear word is a tensor on the rear sites; on a finite set of sites holding the rear
// points the rear words are words of one format; and two assignments with one rear word at a
// positive radius are equal.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeRearWordOff — at a point that is a rear point of no variable's sector the rear word of an
// assignment is the empty label: no variable shows its letter there, and the pack of empty labels
// is empty.
var ConeRearWordOff = coneRearWordOffThm{family.Add(registry.ProofEntry{
	Name: "ConeRearWordOff",
	Key:  "prop_23292b36ed2d3e96",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A). ∀r:real. ∀x:(num → num). ∀d:(num → real).",
		Hypotheses: []string{"∀i:num. i < C.arity ⇒ d ∉ sector_rear_points(C.sector(i), r)"},
		Conclusion: "cone_rear_word(C, r, x, d) = (λk:num. 0)",
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		x *Arrow[Nat, Nat],
		d *Expr[Fun[Nat, Real]],
		noTap Fact,
	) {
		empty := a.Have(
			"d is a rear point of no sector, so each variable packs the empty label there",
			"(λi:num. "+
				"    COND(i < C.arity ∧ d ∈ sector_rear_points(C.sector(i), r), "+
				"        number_label(x(i)), "+
				"        λk:num. 0)) = "+
				"(λi:num. λk:num. 0)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("k")
				b.Show(
					"no tap at i",
					By(noTap.At(i)))
			}))
		a.Show(
			"and the pack of empty labels is empty",
			Simp(Fwd(ConeRearWordDef)),
			By(empty, index_placement.LabelPackZero))
	}),
})}

// ConeRearSites — at every radius the rear sites of a context, the rear points of its sectors with the
// origin, are finitely many points of the plane, and there is one: each sector has finitely many rear
// points (plane_sector.SectorRearPointsFinite), there are finitely many variables, and the rear points
// are points of the plane (plane_sector.SectorRearPointsInPlane).
var ConeRearSites = coneRearSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeRearSites",
	Key:  "prop_97802437ca73be9",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). ∀r:real.",
		Conclusion: "finite(cone_rear_sites(C, r)) ∧ " +
			"cone_rear_sites(C, r) ⊆ vec_plane ∧ " +
			"cone_rear_sites(C, r) ≠ ∅",
	}, func(a *Argument, C *Expr[ConeContext[A]], r *Expr[Real]) {
		below := a.TermAs[Set[Nat]]("{i:num | i < C.arity}")
		rearUnion := a.Have(
			"the rear points of the sectors are the union of the rear points of each",
			"{v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)} = "+
				"⋃image(λi:num. sector_rear_points(C.sector(i), r), {i:num | i < C.arity})",
			Simp(Fwd(set_image.UnionsImage)),
			BySets())
		eachRear := a.Have(
			"each sector has finitely many rear points",
			Statement{
				Binders: "∀t:set(num → real).",
				Hypotheses: []string{
					"t ∈ image(λi:num. sector_rear_points(C.sector(i), r), {i:num | i < C.arity})",
				},
				Conclusion: "finite(t)",
			},
			Simp(Fwd(set_image.ForallInImage)),
			By(plane_sector.SectorRearPointsFinite))
		rear := a.Have(
			"so the rear points of the sectors are finitely many",
			"finite({v:num → real | ∃i:num. i < C.arity ∧ v ∈ sector_rear_points(C.sector(i), r)})",
			By(
				rearUnion,
				eachRear,
				finite_set.FiniteUnions,
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("λi:num. sector_rear_points(C.sector(i), r)"),
					below),
				num_segment.FiniteBelowStrict))
		a.Show(
			"with the origin, a point of the plane",
			Simp(Fwd(ConeRearSitesDef)),
			SplitConjAll(
				Case(
					"finitely many rear points and one more",
					By(rear, finite_set.FiniteUnion, finite_set.FiniteSing)),
				Case(
					"points of the plane",
					BySets(plane_sector.SectorRearPointsInPlane, euclidean.OriginInPlane)),
				Case(
					"the origin among them",
					BySets())))
	}),
})}

// ConeSitesFinite — at every radius the sites of a context are finitely many points of the plane, and
// there is one: the legs are finitely many and stand in the plane, and the rear sites are finitely
// many points of the plane, the origin among them (ConeRearSites).
var ConeSitesFinite = coneSitesFiniteThm{family.Add(registry.ProofEntry{
	Name: "ConeSitesFinite",
	Key:  "prop_682df5b8ca995248",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀r:real.",
		Hypotheses: []string{"cone_context_on(K, ν, C)"},
		Conclusion: "finite(cone_sites(C, r)) ∧ cone_sites(C, r) ⊆ vec_plane ∧ cone_sites(C, r) ≠ ∅",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		context cone_context.ConeContextFact[on.K],
	) {
		rear := a.Conjuncts(
			ConeRearSites.At(C, r),
			"the rear sites are finitely many",
			"points of the plane",
			"and not none")
		legSites := a.Have(
			"the legs have finitely many sites",
			"finite({C.site(j) | j | j < C.legs})",
			By(
				At(set_image.SimpleImageGen,
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
					a.TermAs[Fun[Nat, Bool]]("λj:num. j < C.legs")),
				At(finite_set.FiniteImage,
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs}")),
				num_segment.FiniteBelowStrict))
		legsInPlane := a.Have(
			"and they stand in the plane",
			"{C.site(j) | j | j < C.legs} ⊆ vec_plane",
			BySets(cone_context.ConeLegsInPlane.Read(context)))
		a.Show(
			"the sites of the legs with the rear sites",
			Simp(Fwd(ConeSitesDef)),
			SplitConjAll(
				Case(
					"finitely many",
					By(legSites, rear[0], finite_set.FiniteUnion)),
				Case(
					"points of the plane",
					BySets(legsInPlane, rear[1])),
				Case(
					"and not none",
					BySets(rear[2]))))
	}),
})}

// ConeRearWordOnSites — the basis tensor of the rear word of an assignment is a tensor on the rear
// sites: these are finitely many sites (ConeRearSites) that hold the rear points of every sector, and
// on such a set the rear words are words of one format (ConeRearWordFormat).
var ConeRearWordOnSites = coneRearWordOnSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeRearWordOnSites",
	Key:  "prop_ee2cd5ed47d764f5",
	Reading: "The basis tensor of the rear word of an assignment, its labels the rear words " +
		"of all the assignments, is a tensor on the rear points of the sectors and the origin.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀r:real. ∀x:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
		},
		Conclusion: "site_tensor_on(field_ring(K), " +
			"    cone_rear_sites(C, r), " +
			"    site_word(field_ring(K), «word», cone_rear_word(C, r, x)))",
		Abbrev: Abbrev{
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		x *Arrow[Nat, Nat],
		isField, context, inA Fact,
	) {
		finiteSites := a.Conjuncts(
			ConeRearSites.At(C, r),
			"the rear sites are finitely many",
			"points of the plane",
			"and not none")[0]
		holds := a.Have(
			"they hold the rear points of every sector",
			"∀i:num. i < C.arity ⇒ sector_rear_points(C.sector(i), r) ⊆ cone_rear_sites(C, r)",
			Simp(Fwd(ConeRearSitesDef)),
			BySets())
		a.Show(
			"so the rear words are words of one format on them",
			By(
				isField,
				context,
				finiteSites,
				holds,
				inA,
				At(ConeRearWordFormat, K, ν, C, r, a.TermAs[Set[Fun[Nat, Real]]]("cone_rear_sites(C, r)"))))
	}),
})}

// ConeRearWordFormat — on a finite set S of sites that holds the rear points of every sector at the
// radius r, the rear words of the assignments at r are words of one format: at each site the
// finitely many assignments have finitely many rear words, off S no variable has a rear tap, so the
// one rear word there is the label of zero (ConeRearWordOff), and the basis tensor of an
// assignment's rear word is then a tensor on S (site_tensor.SiteWordOn).
var ConeRearWordFormat = coneRearWordFormatThm{family.Add(registry.ProofEntry{
	Name: "ConeRearWordFormat",
	Key:  "prop_8294b7bfea56f01d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀r:real. ∀S:set(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"finite(S)",
			"∀i:num. i < C.arity ⇒ sector_rear_points(C.sector(i), r) ⊆ S",
		},
		Conclusion: "(∀d:(num → real). finite(«word»(d))) ∧ " +
			"(∀d:(num → real). d ∉ S ⇒ «word»(d) = {λk:num. 0}) ∧ " +
			"(∀x:(num → num). " +
			"    x ∈ cone_assignments(C) ⇒ " +
			"    site_tensor_on(field_ring(K), S, site_word(field_ring(K), «word», cone_rear_word(C, r, x))))",
		Abbrev: Abbrev{
			// The rear words of all assignments at a site.
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		S *Expr[Set[Fun[Nat, Real]]],
		isField, context, finiteS, rearIn Fact,
	) {
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		finitelyMany := a.Have(
			"there are finitely many assignments, and at least one",
			"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
			By(cone_context.ConeAssignmentsFinite.Read(context)))
		wordFinite := a.Have(
			"at each site the rear words of the finitely many assignments are finitely many",
			"∀d:(num → real). finite(«word»(d))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("d")
				reading := b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λy:(num → num). cone_rear_word(C, r, y, d)")
				b.Show(
					"the image of the assignments",
					By(
						finitelyMany,
						set_image.SimpleImage.At(reading, assignments),
						finite_set.FiniteImage.At(reading, assignments)))
			}))
		wordOff := a.Have(
			"off S no variable has a rear tap, so the rear words there are the one label of zero",
			"∀d:(num → real). d ∉ S ⇒ «word»(d) = {λk:num. 0}",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("d")
				off := b.Assume()
				noTap := b.Have(
					"d is a rear point of no sector",
					"∀i:num. i < C.arity ⇒ d ∉ sector_rear_points(C.sector(i), r)",
					BySets(off, rearIn))
				each := b.Have(
					"so every rear word there is the pack of zeros",
					"∀y:(num → num). cone_rear_word(C, r, y, d) = λk:num. 0",
					By(noTap, ConeRearWordOff))
				b.Show(
					"and there is an assignment",
					BySets(each, finitelyMany))
			}))
		onS := a.Have(
			"the basis tensor of an assignment's rear word is a tensor on S",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    S, " +
					"    site_word(field_ring(K), «word», cone_rear_word(C, r, x)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				inA := b.Assume()
				rearChoice := b.Have(
					"its rear word is a choice among the rear words at the sites of S",
					"cone_rear_word(C, r, x) ∈ indexed_functions(S, λs:(num → real). λk:num. 0, «word»)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					Derive(func(c *Argument) {
						eachSite := c.Have(
							"at each site its rear word is one of the rear words there",
							"∀d:(num → real). cone_rear_word(C, r, x, d) ∈ «word»(d)",
							BySets(inA))
						c.Show(
							"and off S it is the label of zero",
							BySets(wordOff, eachSite))
					}))
				b.Show(
					"a word of a finite format with the label of zero off S",
					By(
						finiteS,
						wordFinite,
						wordOff,
						rearChoice,
						site_tensor.SiteWordOn.Read(field.RingOn.Read(isField))))
			}))
		a.Show(
			"the format and its words",
			By(wordFinite, wordOff, onS))
	}),
})}

// ConeRearWordInjective — two assignments of a context with one rear word at a positive radius r are
// equal. The sector of each variable i has a rear point at r, r times a rear point at the radius one
// (plane_sector.SectorRearPointsNonempty, plane_sector.SectorRearPointsScale); at that point the rear word packs the letters
// of the variables with the point among their rear points, the variable i one of them, so the two
// assignments give i one letter (index_placement.PackedLetters). Off the variables both are zero.
var ConeRearWordInjective = coneRearWordInjectiveThm{family.Add(registry.ProofEntry{
	Name: "ConeRearWordInjective",
	Key:  "prop_21d146a5a2328b33",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). ∀r:real. ∀x y:(num → num).",
		Hypotheses: []string{
			"&0 < r",
			"x ∈ cone_assignments(C)",
			"y ∈ cone_assignments(C)",
			"cone_rear_word(C, r, x) = cone_rear_word(C, r, y)",
		},
		Conclusion: "x = y",
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		x, y *Arrow[Nat, Nat],
		positive, xIn, yIn, sameWord Fact,
	) {
		letters := a.Have(
			"the two assignments give every variable one letter",
			"∀i:num. i < C.arity ⇒ x(i) = y(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				variable := b.Assume()
				sector := b.TermAs[Prod[Real, Real]]("C.sector(i)")
				_, unit := b.ObtainAs[Fun[Nat, Real]](
					"the sector of i has a rear point w at the radius one",
					"∃w:(num → real). w ∈ sector_rear_points(C.sector(i), &1)",
					BySets(At(plane_sector.SectorRearPointsNonempty, sector)))
				d := b.TermAs[Fun[Nat, Real]]("λk:num. r * w(k)")
				rear := b.Have(
					"r times w is a rear point of the sector at r",
					"(λk:num. r * w(k)) ∈ sector_rear_points(C.sector(i), r)",
					BySets(positive, unit, plane_sector.SectorRearPointsScale.At(sector, r)))
				b.Show(
					"there both rear words pack the letter of i, and they are one word",
					By(
						variable,
						sameWord,
						rear,
						ConeRearWordDef.At(C, r, x, d),
						ConeRearWordDef.At(C, r, y, d),
						index_placement.PackedLetters.At(
							b.TermAs[Set[Nat]](
								"λj:num. j < C.arity ∧ (λk:num. r * w(k)) ∈ sector_rear_points(C.sector(j), r)"),
							x,
							y)))
			}))
		a.Show(
			"and both are zero off the variables",
			ByIndex(
				a.Unfolded(xIn, cone_context.ConeAssignmentsDef),
				a.Unfolded(yIn, cone_context.ConeAssignmentsDef),
				letters))
	}),
})}
