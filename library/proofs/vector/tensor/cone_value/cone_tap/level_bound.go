// level_bound.go — in a finite-legged context with explicit taps of a value of a sector's type, one
// more tap of it raises the tensor with rear taps by at most the increase of the width of the
// tapped sites with the rear points of the sector.
//
// One more tap at a level and a radius.

package cone_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_tap"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeBackedTapBound — let D be a finite-legged context with explicit taps at a set Z of sites
// of a value f of type I below q. At a radius r > 0, one more tap of f at b raises p at the
// tensor with rear taps by at most the increase of the width of Z with the rear points of I at r, from
// without b to with b, times log q. List the pairs of a variable of D with a rear point of a sector of
// I and the sectors of D (cone_reindex.ConeExtendedPairsListing): D and its tap carry the value of their lettered
// tensors placed at their sites (cone_reindex.ConeBackedListedValue). The tap's lettered tensor is D's with a tap
// of f at the assignment the legs' labels read, so moving the tap past the rear indices does not
// lower the value (tensor_tap.TapMovedPastValue). There f is read explicitly at Z by D's taps and, off the labels
// standing at each rear point of I, by a tap there (RearLettersRead), so the tap at b costs at most
// the width increase (tensor_tap.TapReadSitesBound).
var ConeBackedTapBound = coneBackedTapBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedTapBound",
	Key:  "prop_e68b2e0fcc100892",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀b:(num → real). " +
			"∀q:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"cone_finite_legs(D)",
			"cone_type(D, I, f)",
			"∀a:(num → real). a ∈ Z ⇒ cone_explicit_tap(K, D, f, a)",
			"b ∈ vec_plane",
			"&0 < r",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ f(x) < q",
		},
		Conclusion: "p(cone_backed(K, cone_tap(K, D, f, b), r)) ≤ " +
			"p(cone_backed(K, D, r)) + " +
			"(plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - plane_width(Z ∪ sector_rear_points(I, r))) * " +
			"log(&q)",
		Abbrev: Abbrev{
			// I with the sectors of D.
			{Name: "sectors", Text: "insert(I, image(D.sector, {i:num | i < D.arity}))"},
			// The pairs of a variable of a context X with a rear point at the radius one of its sector.
			{Name: "pairs", Text: "λX:cone_context(A). " +
				"    {w:prod(num, num → real) | " +
				"        fst(w) < X.arity ∧ snd(w) ∈ sector_rear_points(X.sector(fst(w)), &1)}"},
			// The pairs of a variable with a rear point at the radius one of a sector its own lies within.
			{Name: "extended", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < D.arity ∧ " +
				"    (∃J:prod(real, real). " +
				"        J ∈ «sectors» ∧ " +
				"        sector_within(D.sector(fst(w)), J) ∧ " +
				"        snd(w) ∈ sector_rear_points(J, &1))}"},
			// The assignment whose body does not vanish at a choice's labels on the legs.
			{Name: "reader", Text: "λy:(num → num → num). εx:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ " +
				"    D.body(x).coeff(λj:num. COND(j < D.legs, y(j), λk:num. 0)) ≠ K.zero"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		D *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		b *Arrow[Nat, Real],
		q *Expr[Nat],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context, finiteLegs, typed, tapsAtZ, onB, positive, below Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		tap := a.TermAs[ConeContext[A]]("cone_tap(K, D, f, b)")
		sectors := a.TermAs[Set[Prod[Real, Real]]]("«sectors»")
		ownSectors := a.Have(
			"each sector of D is one of I and the sectors of D",
			"∀i:num. i < D.arity ⇒ D.sector(i) ∈ «sectors»",
			BySets())
		finiteSectors := a.Have(
			"which are finitely many",
			"finite(«sectors»)",
			By(
				At(
					finite_set.FiniteInsert,
					I,
					a.TermAs[Set[Prod[Real, Real]]]("image(D.sector, {i:num | i < D.arity})")),
				At(
					finite_set.FiniteImage,
					a.TermAs[Fun[Nat, Prod[Real, Real]]]("D.sector"),
					a.TermAs[Set[Nat]]("{i:num | i < D.arity}")),
				At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("D.arity"))))
		δ, N, M, listing := a.Obtain3As[Fun[Nat, Prod[Nat, Fun[Nat, Real]]], Nat, Nat](
			"list D's pairs one to one below N and the extended pairs "+
				"below N + M, each further one between two first ones",
			"∃δ:(num → prod(num, num → real)). ∃N M:num. "+
				"    bijective_on({l:num | l < N}, «pairs»(D), δ) ∧ "+
				"    bijective_on({l:num | l < N + M}, «extended», δ) ∧ "+
				"    (∀l:num. "+
				"        N ≤ l ∧ l < N + M ⇒ "+
				"        ∃l₁ l₂:num. ∃t:real. "+
				"            l₁ < N ∧ "+
				"            l₂ < N ∧ "+
				"            fst(δ(l₁)) = fst(δ(l)) ∧ "+
				"            fst(δ(l₂)) = fst(δ(l)) ∧ "+
				"            &0 ≤ t ∧ "+
				"            t ≤ &1 ∧ "+
				"            (∀k:num. snd(δ(l), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k)))",
			By(finiteSectors, ownSectors, At(cone_reindex.ConeExtendedPairsListing, D, sectors)),
			Named("δ", "N", "M"))
		listed := a.Conjuncts(
			listing,
			"δ lists D's pairs one to one below N",
			"and the extended pairs below N + M",
			"each further pair lies between two first ones of its variable")
		pairsD, extendedD, between := listed[0], listed[1], listed[2]
		extendedImage := a.Have(
			"the extended pairs are those δ lists below N + M",
			"image(δ, {l:num | l < N + M}) = «extended»",
			By(extendedD, functions.BijectiveOnDef))
		listsExtended := a.Have(
			"so each pair listed below N + M is an extended pair",
			"∀l:num. l < N + M ⇒ δ(l) ∈ «extended»",
			BySets(extendedImage))
		L := a.TermAs[Nat]("N + M")
		variables := a.Have(
			"each listed pair is a variable of D with a point of the plane",
			"∀l:num. l < N + M ⇒ fst(δ(l)) < D.arity ∧ snd(δ(l)) ∈ vec_plane",
			BySets(listsExtended, plane_sector.SectorRearPointsInPlane))
		ofD := a.Have(
			"of D",
			"∀l:num. l < N + M ⇒ fst(δ(l)) < D.arity",
			By(variables))

		valueD := a.Conjuncts(
			a.Have(
				"D's lettered tensor is not zero and, placed, carries D's value",
				"site_nonzero(field_ring(K), cone_lettered(K, D, δ, N + M)) ∧ "+
					"p(cone_backed(K, D, r)) = "+
					"p(site_group(field_ring(K), "+
					"        cone_lettered(K, D, δ, N + M), "+
					"        cone_rear_placement(D, δ, N + M, D.site, r)))",
				By(
					functional,
					context,
					finiteLegs,
					pairsD,
					variables,
					between,
					positive,
					At(cone_reindex.ConeBackedListedValue, K, ν, p, D, δ, N, M, r))),
			"D's lettered tensor is not zero",
			"placed at D's sites it carries D's value")
		letteredNonzeroD, valueAtD := valueD[0], valueD[1]
		tapContext := a.Have(
			"the tap is a context",
			"cone_context_on(K, ν, cone_tap(K, D, f, b))",
			By(isField, context, onB, ConeTapStructure.At(K, ν, D, f, b)))
		tapFinite := a.Have(
			"with finitely many labels on its legs",
			"cone_finite_legs(cone_tap(K, D, f, b))",
			By(context, finiteLegs, At(ConeTapFiniteLegs, K, ν, D, f, b)))
		tapFields := TapFieldClauses(a, At(ConeTapFields, K, D, f, b))
		tapPairs := a.Have(
			"the tap has D's variables and sectors, so D's pairs",
			"«pairs»(cone_tap(K, D, f, b)) = «pairs»(D)",
			Simp(Fwd(tapFields.Arity), Fwd(tapFields.Sectors)),
			Basic())
		tapListed := a.Have(
			"so δ lists the tap's pairs as it lists D's",
			"bijective_on({l:num | l < N}, «pairs»(cone_tap(K, D, f, b)), δ)",
			tapPairs.Rw(),
			By(pairsD))
		tapVariables := a.Have(
			"each listed pair is a variable of the tap with a point of the plane",
			"∀l:num. l < N + M ⇒ fst(δ(l)) < cone_tap(K, D, f, b).arity ∧ snd(δ(l)) ∈ vec_plane",
			Derive(func(stage *Argument) {
				tapFields := stage.Have(
					"the tap keeps D's variables and their sectors",
					"cone_tap(K, D, f, b).arity = D.arity ∧ cone_tap(K, D, f, b).sector = D.sector",
					By(At(ConeTapFields, K, D, f, b)))
				stage.Show(
					"the tap's variables are D's",
					By(variables, tapFields))
			}))
		valueTap := a.Conjuncts(
			a.Have(
				"likewise the tap's lettered tensor",
				"site_nonzero(field_ring(K), cone_lettered(K, cone_tap(K, D, f, b), δ, N + M)) ∧ "+
					"p(cone_backed(K, cone_tap(K, D, f, b), r)) = "+
					"p(site_group(field_ring(K), "+
					"        cone_lettered(K, cone_tap(K, D, f, b), δ, N + M), "+
					"        cone_rear_placement(cone_tap(K, D, f, b), δ, N + M, cone_tap(K, D, f, b).site, r)))",
				By(
					functional,
					tapContext,
					tapFinite,
					tapListed,
					tapVariables,
					between,
					positive,
					At(cone_reindex.ConeBackedListedValue, K, ν, p, tap, δ, N, M, r))),
			"the tap's lettered tensor is not zero",
			"placed at the tap's sites it carries the tap's value")
		letteredNonzeroTap, valueAtTap := valueTap[0], valueTap[1]

		placedInPlane := a.Have(
			"D's lettered indices stand in the plane",
			"∀j:num. j < D.legs + (N + M) ⇒ cone_rear_placement(D, δ, N + M, D.site, r, j) ∈ vec_plane",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				index := c.Assume()
				c.Cases(c.TermAs[Bool]("j < D.legs"))
				c.When(
					"a leg of D stands at its site",
					func(d *Argument, leg Fact) {
						d.Show(
							"in the plane",
							By(
								leg,
								cone_context.ConeLegsInPlane.Read(context),
								At(cone_value.ConeRearPlacementEval, D, δ, L, d.TermAs[Fun2[Nat, Nat, Real]]("D.site"), r, j)))
					})
				c.Otherwise(
					"a rear index stands at r times a rear point of a sector at the radius one",
					func(d *Argument, rear Fact) {
						pairIndex := d.Have(
							"j - D.legs is a listed pair, and j its rear index",
							"j - D.legs < N + M ∧ D.legs + (j - D.legs) = j",
							ByArith(rear, index))
						J, atJ := d.ObtainAs[Prod[Real, Real]](
							"the listed point is a rear point of a sector J at the radius one",
							"∃J:prod(real, real). snd(δ(j - D.legs)) ∈ sector_rear_points(J, &1)",
							BySets(pairIndex, listsExtended),
							Named("J"))
						scaled := d.Have(
							"r times it is a rear point of J at r",
							"(λk:num. r * snd(δ(j - D.legs), k)) ∈ sector_rear_points(J, r)",
							BySets(atJ, positive, At(plane_sector.SectorRearPointsScale, J, r)))
						d.Show(
							"in the plane",
							BySets(
								scaled,
								pairIndex,
								At(plane_sector.SectorRearPointsInPlane, J, r),
								At(
									cone_value.ConeRearPlacementEval,
									D,
									δ,
									L,
									d.TermAs[Fun2[Nat, Nat, Real]]("D.site"),
									r,
									d.TermAs[Nat]("j - D.legs"))))
					})
			}))
		g := a.TermAs[Fun[Op[Nat], Nat]]("λy:(num → num → num). f(«reader»(y))")
		lettered := a.TermAs[SiteTensor[A, Nat]]("cone_lettered(K, D, δ, N + M)")
		indices := a.TermAs[Nat]("D.legs + (N + M)")
		valuesBelow := a.Have(
			"where D's lettered tensor does not vanish, f at the reader is below q",
			"∀y:(num → num → num). cone_lettered(K, D, δ, N + M).coeff(y) ≠ K.zero ⇒ f(«reader»(y)) < q",
			Derive(func(c *Argument) {
				y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
				nonzero := c.Assume()
				c.Show(
					"the reader's assignment is an assignment",
					By(below, isField, context, nonzero, At(LetteredSupport, K, ν, D, δ, L, y)))
			}))
		onLettered := a.Have(
			"D's lettered tensor is a tensor on its indices",
			"site_tensor_on(field_ring(K), {j:num | j < D.legs + (N + M)}, cone_lettered(K, D, δ, N + M))",
			By(isField, context, finiteLegs, ofD, cone_value.ConeLetteredOn.At(K, ν, D, δ, L)))
		moved := a.Have(
			"the tap's lettered tensor is valued at most as D's with the tap after its indices",
			"p(site_group(field_ring(K), "+
				"        cone_lettered(K, cone_tap(K, D, f, b), δ, N + M), "+
				"        cone_rear_placement(cone_tap(K, D, f, b), δ, N + M, cone_tap(K, D, f, b).site, r))) ≤ "+
				"p(site_group(field_ring(K), "+
				"        site_tapped(field_ring(K), "+
				"            D.legs + (N + M), "+
				"            q, "+
				"            1, "+
				"            cone_lettered(K, D, δ, N + M), "+
				"            λy:(num → num → num). f(«reader»(y))), "+
				"        λj:num. COND(j < D.legs + (N + M), cone_rear_placement(D, δ, N + M, D.site, r, j), b)))",
			Derive(func(stage *Argument) {
				tapLettered := stage.TermAs[SiteTensor[A, Nat]]("cone_lettered(K, cone_tap(K, D, f, b), δ, N + M)")
				placement := stage.TermAs[Fun2[Nat, Nat, Real]]("cone_rear_placement(D, δ, N + M, D.site, r)")
				tapPlacement := stage.TermAs[Fun2[Nat, Nat, Real]](
					"cone_rear_placement(cone_tap(K, D, f, b), δ, N + M, cone_tap(K, D, f, b).site, r)")
				legs := stage.TermAs[Nat]("D.legs")
				onTapLettered := stage.Have(
					"the tap's lettered tensor is a tensor on its indices",
					"site_tensor_on(field_ring(K), "+
						"    {j:num | j < D.legs + 1 + (N + M)}, "+
						"    cone_lettered(K, cone_tap(K, D, f, b), δ, N + M))",
					By(isField, tapContext, tapFinite, tapVariables, cone_value.ConeLetteredOn.At(K, ν, tap, δ, L)))
				readsFirst := stage.Have(
					"the reader reads the labels on the legs alone",
					"∀y:(num → num → num). f(«reader»(y)) = f(«reader»(label_cut(D.legs, y)))",
					Derive(func(c *Argument) {
						c.FixAs[Fun2[Nat, Nat, Nat]]("y")
						c.Show(
							"cutting twice at the legs is cutting once",
							Simp(Fwd(tensor_family.LabelCutDef)),
							By(c.Have(
								"on the legs the cut choice is the choice",
								"(λj:num. COND(j < D.legs, COND(j < D.legs, y(j), λk:num. 0), λk:num. 0)) = "+
									"(λj:num. COND(j < D.legs, y(j), λk:num. 0))",
								Funext(),
								Derive(func(d *Argument) {
									d.FixAs[Nat]("j")
									d.FixAs[Nat]("l")
									d.Cases(d.TermAs[Bool]("j < D.legs"))
									d.When(
										"on a leg",
										func(e *Argument, leg Fact) {
											e.Show(
												"y's label",
												By(leg))
										})
									d.Otherwise(
										"off the legs",
										func(e *Argument, off Fact) {
											e.Show(
												"λk. 0",
												By(off))
										})
								}))))
					}))
				assignments := stage.Have(
					"there are finitely many assignments, and some",
					"finite(cone_assignments(D)) ∧ cone_assignments(D) ≠ ∅",
					By(context, At(cone_context.ConeAssignmentsFinite, K, ν, D)))
				x0, someAssignment := stage.ObtainAs[Fun[Nat, Nat]](
					"an assignment x₀",
					"∃x:(num → num). x ∈ cone_assignments(D)",
					BySets(assignments),
					Named("x₀"))
				sameAssignments := tapFields.Assignments
				tapAssignment := stage.Have(
					"x₀ is an assignment of the tap",
					"x₀ ∈ cone_assignments(cone_tap(K, D, f, b))",
					By(Normalized, someAssignment, sameAssignments))
				tapLegs := stage.Have(
					"the tap has one more leg and D's alphabets",
					"cone_tap(K, D, f, b).legs = D.legs + 1 ∧ cone_tap(K, D, f, b).alphabet = D.alphabet",
					By(At(ConeTapFields, K, D, f, b)))
				tapBody := At(ConeTapLabels, K, D, f, b)
				lettersD := stage.Have(
					"D's lettered tensor carries the body's labels on the legs and the letters after them",
					"cone_lettered(K, D, δ, N + M).labels = "+
						"(λj:num. "+
						"    COND(j < D.legs, "+
						"        D.body(x₀).labels(j), "+
						"        COND(j - D.legs < N + M, "+
						"            {number_label(a) | a | a ∈ D.alphabet(fst(δ(j - D.legs)))}, "+
						"            {λk:num. 0})))",
					By(context, someAssignment, cone_value.ConeLetteredLabels.At(K, ν, D, δ, L, x0)))
				lettersTap := stage.Have(
					"the tap's carries the labels of the values of f on the tap, the letters after it",
					"cone_lettered(K, cone_tap(K, D, f, b), δ, N + M).labels = "+
						"(λj:num. "+
						"    COND(j < D.legs + 1, "+
						"        COND(j < D.legs, "+
						"            D.body(x₀).labels(j), "+
						"            COND(j - D.legs = 0, "+
						"                {number_label(f(y)) | y | y ∈ cone_assignments(D)}, "+
						"                {λk:num. 0})), "+
						"        COND(j - (D.legs + 1) < N + M, "+
						"            {number_label(a) | a | a ∈ D.alphabet(fst(δ(j - (D.legs + 1))))}, "+
						"            {λk:num. 0})))",
					By(
						tapContext,
						tapLegs,
						tapBody,
						tapAssignment,
						cone_value.ConeLetteredLabels.At(K, ν, tap, δ, L, x0)))
				firstLabels := stage.Have(
					"on D's legs the two lettered tensors carry the body's labels",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < D.legs",
						},
						Conclusion: "cone_lettered(K, cone_tap(K, D, f, b), δ, N + M).labels(j) = " +
							"cone_lettered(K, D, δ, N + M).labels(j)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						leg := c.Assume()
						c.Show(
							"the body's labels",
							By(
								leg,
								lettersTap,
								lettersD,
								c.Have(
									"j is below the tap",
									"j < D.legs + 1",
									ByArith(leg))))
					}))
				tapAtLegs := stage.Have(
					"on the tap the tap's lettered tensor carries the labels of the values of f",
					"cone_lettered(K, cone_tap(K, D, f, b), δ, N + M).labels(D.legs) = "+
						"{number_label(f(y)) | y | y ∈ cone_assignments(D)}",
					By(
						lettersTap,
						stage.Have(
							"D.legs is the tap's index",
							"D.legs < D.legs + 1 ∧ ¬(D.legs < D.legs) ∧ D.legs - D.legs = 0",
							ByArith())))
				tapLabels := stage.Have(
					"which lie among the numbers below q",
					"cone_lettered(K, cone_tap(K, D, f, b), δ, N + M).labels(D.legs) ⊆ number_labels(q)",
					By(
						tapAtLegs,
						stage.Have(
							"the values of f lie below q",
							"{number_label(f(y)) | y | y ∈ cone_assignments(D)} ⊆ number_labels(q)",
							BySets(below))))
				laterLabels := stage.Have(
					"after the tap the tap's lettered tensor carries D's letters one index later",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"D.legs < j",
						},
						Conclusion: "cone_lettered(K, cone_tap(K, D, f, b), δ, N + M).labels(j) = " +
							"cone_lettered(K, D, δ, N + M).labels(j - 1)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						later := c.Assume()
						position := c.Have(
							"j is past the tap, j - 1 past D's legs",
							"¬(j < D.legs + 1) ∧ ¬(j - 1 < D.legs) ∧ j - 1 - D.legs = j - (D.legs + 1)",
							ByArith(later))
						tapAt := c.Have(
							"the tap's carries the letters of the pair j - (D.legs + 1)",
							"cone_lettered(K, cone_tap(K, D, f, b), δ, N + M).labels(j) = "+
								"COND(j - (D.legs + 1) < N + M, "+
								"    {number_label(a) | a | a ∈ D.alphabet(fst(δ(j - (D.legs + 1))))}, "+
								"    {λk:num. 0})",
							BySets(position, tapAssignment))
						ownAt := c.Have(
							"D's those of the same pair at j - 1",
							"cone_lettered(K, D, δ, N + M).labels(j - 1) = "+
								"COND(j - (D.legs + 1) < N + M, "+
								"    {number_label(a) | a | a ∈ D.alphabet(fst(δ(j - (D.legs + 1))))}, "+
								"    {λk:num. 0})",
							c.Have(
								"the pair's index",
								"j - (D.legs + 1) = j - 1 - D.legs",
								ByArith(later)).Rw(),
							BySets(position, someAssignment))
						c.Show(
							"one pair",
							By(tapAt, ownAt))
					}))
				tapCoefficients := stage.Have(
					"the tap's lettered tensor reads D's without the tap, where the tap carries f at the reader",
					"∀y:(num → num → num). "+
						"    cone_lettered(K, cone_tap(K, D, f, b), δ, N + M).coeff(y) = "+
						"    COND(y(D.legs) = number_label(f(«reader»(y))), "+
						"        cone_lettered(K, D, δ, N + M).coeff(λj:num. COND(j < D.legs, y(j), y(j + 1))), "+
						"        K.zero)",
					stage.ForEach(func(y *Expr[Fun2[Nat, Nat, Nat]]) Action {
						return By(isField, context, At(LetteredTapCoefficient, K, ν, D, δ, L, f, b, y))
					}))
				tapPlaced := stage.Have(
					"the tap's lettered tensor stands where D's does, the tap at b",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < D.legs + 1 + (N + M)",
						},
						Conclusion: "cone_rear_placement(cone_tap(K, D, f, b), " +
							"    δ, " +
							"    N + M, " +
							"    cone_tap(K, D, f, b).site, " +
							"    r, " +
							"    j) = " +
							"COND(j < D.legs, " +
							"    cone_rear_placement(D, δ, N + M, D.site, r, j), " +
							"    COND(j = D.legs, b, cone_rear_placement(D, δ, N + M, D.site, r, j - 1)))",
					},
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						index := c.Assume()
						tapSites := c.Have(
							"the tap's sites",
							"cone_tap(K, D, f, b).legs = D.legs + 1 ∧ "+
								"cone_tap(K, D, f, b).site = (λj:num. COND(j < D.legs, D.site(j), b))",
							By(At(ConeTapFields, K, D, f, b)))
						c.Cases(c.TermAs[Bool]("j < D.legs + 1"))
						c.When(
							"a leg of the tap stands at the tap's site",
							func(d *Argument, leg Fact) {
								atLeg := d.Have(
									"at its leg's site",
									"cone_rear_placement(cone_tap(K, D, f, b), δ, N + M, cone_tap(K, D, f, b).site, r, j) = "+
										"cone_tap(K, D, f, b).site(j)",
									By(
										leg,
										tapSites,
										At(
											cone_value.ConeRearPlacementEval,
											tap,
											δ,
											L,
											d.TermAs[Fun2[Nat, Nat, Real]]("cone_tap(K, D, f, b).site"),
											r,
											j)))
								d.Cases(d.TermAs[Bool]("j < D.legs"))
								d.When(
									"a leg of D",
									func(e *Argument, ofD Fact) {
										e.Show(
											"at D's site",
											By(
												ofD,
												atLeg,
												tapSites,
												At(cone_value.ConeRearPlacementEval, D, δ, L, e.TermAs[Fun2[Nat, Nat, Real]]("D.site"), r, j)))
									})
								d.Otherwise(
									"the tap itself, at b",
									func(e *Argument, notD Fact) {
										e.Show(
											"b",
											By(
												notD,
												atLeg,
												tapSites,
												e.Have(
													"j is the tap",
													"j = D.legs",
													ByArith(notD, leg))))
									})
							})
						c.Otherwise(
							"a rear index stands one index later than D's",
							func(d *Argument, rear Fact) {
								shift := d.Have(
									"j is a rear index of the tap and j - 1 one of D, of one listed pair",
									"¬(j < D.legs) ∧ "+
										"j ≠ D.legs ∧ "+
										"j - (D.legs + 1) < N + M ∧ "+
										"D.legs + 1 + (j - (D.legs + 1)) = j ∧ "+
										"D.legs + (j - (D.legs + 1)) = j - 1",
									ByArith(rear, index))
								d.Show(
									"at r times the listed point",
									By(
										shift,
										index,
										tapSites,
										At(
											cone_value.ConeRearPlacementEval,
											tap,
											δ,
											L,
											d.TermAs[Fun2[Nat, Nat, Real]]("cone_tap(K, D, f, b).site"),
											r,
											d.TermAs[Nat]("j - (D.legs + 1)")),
										At(
											cone_value.ConeRearPlacementEval,
											D,
											δ,
											L,
											d.TermAs[Fun2[Nat, Nat, Real]]("D.site"),
											r,
											d.TermAs[Nat]("j - (D.legs + 1)"))))
							})
					}))
				stage.Show(
					"a tap among the indices is valued at most as the same tap set after all of them",
					By(
						functional,
						onLettered,
						letteredNonzeroD,
						onTapLettered,
						letteredNonzeroTap,
						valuesBelow,
						readsFirst,
						firstLabels,
						tapLabels,
						laterLabels,
						tapCoefficients,
						placedInPlane,
						onB,
						tapPlaced,
						At(
							tensor_tap.TapMovedPastValue,
							K,
							ν,
							p,
							legs,
							L,
							q,
							lettered,
							tapLettered,
							g,
							placement,
							tapPlacement,
							b)))
			}))

		rear := a.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, r)")
		ρ, numbered := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"number the finitely many rear points of I at r",
			"∃ρ:(num → num → real). "+
				"    (∀i:num. i < card(sector_rear_points(I, r)) ⇒ ρ(i) ∈ sector_rear_points(I, r)) ∧ "+
				"    (∀x:(num → real). "+
				"        x ∈ sector_rear_points(I, r) ⇒ ∃i:num. i < card(sector_rear_points(I, r)) ∧ ρ(i) = x) ∧ "+
				"    injective_on({i:num | i < card(sector_rear_points(I, r))}, ρ)",
			By(At(plane_sector.SectorRearPointsFinite, I, r), At(num_segment.FiniteEnumeration, rear)),
			Named("ρ"))
		numbering := a.Conjuncts(
			numbered,
			"each ρ(i) is a rear point",
			"each rear point is some ρ(i)",
			"one to one")
		rhoRear, rearNumbered := numbering[0], numbering[1]
		numbers := a.Have(
			"the rear points are the ρ(i)",
			"sector_rear_points(I, r) = {ρ(i) | i | i < card(sector_rear_points(I, r))}",
			BySets(rhoRear, rearNumbered))

		bounded := a.Have(
			"the tap after the lettered indices costs at most the width increase over Z and the rear points",
			"p(site_group(field_ring(K), "+
				"        site_tapped(field_ring(K), "+
				"            D.legs + (N + M), "+
				"            q, "+
				"            1, "+
				"            cone_lettered(K, D, δ, N + M), "+
				"            λy:(num → num → num). f(«reader»(y))), "+
				"        λj:num. "+
				"            COND(j < D.legs + (N + M), cone_rear_placement(D, δ, N + M, D.site, r, j), b))) ≤ "+
				"p(site_group(field_ring(K), "+
				"        cone_lettered(K, D, δ, N + M), "+
				"        cone_rear_placement(D, δ, N + M, D.site, r))) + "+
				"(plane_width(Z ∪ {b} ∪ {ρ(i) | i | i < card(sector_rear_points(I, r))}) - "+
				"    plane_width(Z ∪ {ρ(i) | i | i < card(sector_rear_points(I, r))})) * "+
				"log(&q)",
			Derive(func(stage *Argument) {
				count := stage.TermAs[Nat]("card(sector_rear_points(I, r))")
				some := stage.Have(
					"there are rear points, r times those at the radius one",
					"sector_rear_points(I, r) ≠ ∅",
					BySets(
						positive,
						At(plane_sector.SectorRearPointsNonempty, I),
						At(plane_sector.SectorRearPointsScale, I, r)))
				atLeastOne := stage.Have(
					"so at least one is numbered",
					"1 ≤ card(sector_rear_points(I, r))",
					Derive(func(c *Argument) {
						_, first := c.ObtainAs[Nat](
							"some rear point has a number",
							"∃i:num. i < card(sector_rear_points(I, r))",
							BySets(some, rearNumbered),
							Named("i"))
						c.Show(
							"below the count",
							ByArith(first))
					}))
				rearInPlane := stage.Have(
					"and stand in the plane",
					"∀i:num. i < card(sector_rear_points(I, r)) ⇒ ρ(i) ∈ vec_plane",
					BySets(rhoRear, At(plane_sector.SectorRearPointsInPlane, I, r)))
				H, readerDef := stage.LetAs[Fun2[Nat, Op[Nat], Fun[Nat, Nat]]](
					"H",
					"λi:num. λw:(num → num → num). "+
						"    number_label(f(εx:(num → num). "+
						"                x ∈ cone_assignments(D) ∧ "+
						"                (∀l:num. "+
						"                    l < N + M ∧ "+
						"                    cone_rear_placement(D, δ, N + M, D.site, r, D.legs + l) = ρ(i) ⇒ "+
						"                    w(D.legs + l) = number_label(x(fst(δ(l)))))))")
				local := stage.Have(
					"H(i, ·) reads the labels at the rear point ρ(i) alone",
					Statement{
						Binders: "∀i:num. ∀w v:(num → num → num).",
						Hypotheses: []string{
							"i < card(sector_rear_points(I, r))",
							"∀j:num. " +
								"    j ≠ D.legs + (N + M) + i ∧ " +
								"    COND(j < D.legs + (N + M), " +
								"        cone_rear_placement(D, δ, N + M, D.site, r, j), " +
								"        ρ(j - (D.legs + (N + M)))) = " +
								"    ρ(i) ⇒ " +
								"    w(j) = v(j)",
						},
						Conclusion: "H(i, w) = H(i, v)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.FixAs[Fun2[Nat, Nat, Nat]]("w")
						c.FixAs[Fun2[Nat, Nat, Nat]]("v")
						given := c.Conjuncts(
							c.Assume(),
							"i is numbered",
							"w and v agree at ρ(i) off the tap")
						agreeAtRho := given[1]
						atRear := c.Have(
							"so they agree on the rear indices standing at ρ(i)",
							Statement{
								Binders: "∀l:num.",
								Hypotheses: []string{
									"l < N + M",
									"cone_rear_placement(D, δ, N + M, D.site, r, D.legs + l) = ρ(i)",
								},
								Conclusion: "w(D.legs + l) = v(D.legs + l)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("l")
								there := d.Conjuncts(
									d.Assume(),
									"l is listed",
									"standing at ρ(i)")
								lListed, lAtRho := there[0], there[1]
								d.Show(
									"a rear index is no tap",
									By(
										agreeAtRho,
										lAtRho,
										d.Have(
											"D.legs + l is a lettered index",
											"D.legs + l < D.legs + (N + M) ∧ D.legs + l ≠ D.legs + (N + M) + i",
											ByArith(lListed))))
							}))
						same := c.Have(
							"so w and v spell the same assignments there",
							"(λx:(num → num). "+
								"    x ∈ cone_assignments(D) ∧ "+
								"    (∀l:num. "+
								"        l < N + M ∧ cone_rear_placement(D, δ, N + M, D.site, r, D.legs + l) = ρ(i) ⇒ "+
								"        w(D.legs + l) = number_label(x(fst(δ(l)))))) = "+
								"(λx:(num → num). "+
								"    x ∈ cone_assignments(D) ∧ "+
								"    (∀l:num. "+
								"        l < N + M ∧ cone_rear_placement(D, δ, N + M, D.site, r, D.legs + l) = ρ(i) ⇒ "+
								"        v(D.legs + l) = number_label(x(fst(δ(l))))))",
							Funext(),
							By(atRear))
						c.Show(
							"the same reader",
							readerDef.Rw(),
							By(same))
					}))
				reads := stage.Have(
					"where D's lettered tensor does not vanish at the cut, H(i, ·) reads f at the reader's assignment",
					Statement{
						Binders: "∀i:num. ∀w:(num → num → num).",
						Hypotheses: []string{
							"i < card(sector_rear_points(I, r))",
							"cone_lettered(K, D, δ, N + M).coeff(label_cut(D.legs + (N + M), w)) ≠ K.zero",
						},
						Conclusion: "H(i, w) = number_label(f(«reader»(label_cut(D.legs + (N + M), w))))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						w := c.FixAs[Fun2[Nat, Nat, Nat]]("w")
						given := c.Conjuncts(
							c.Assume(),
							"i is numbered",
							"the lettered tensor does not vanish at the cut")
						iNumbered, cutNonzero := given[0], given[1]
						cut := c.Have(
							"cut at the lettered indices, w keeps its labels there and has the empty label past them",
							"label_cut(D.legs + (N + M), w) = (λj:num. COND(j < D.legs + (N + M), w(j), λl:num. 0))",
							By(tensor_family.LabelCutDef))
						c.Show(
							"an assignment spelled by w at ρ(i) has f's value at the reader",
							cut.Rw(),
							readerDef.Rw(),
							By(
								isField,
								context,
								typed,
								extendedImage,
								positive,
								iNumbered,
								cutNonzero,
								cut,
								rhoRear,
								c.Have(
									"I is one of the sectors",
									"I ∈ «sectors»",
									BySets()),
								At(RearLettersRead, K, ν, D, I, f, sectors, δ, L, r, c.TermAs[Fun[Nat, Real]]("ρ(i)"), w)))
					}))
				readAtZ := stage.Have(
					"D's lettered tensor reads f explicitly at each site of Z, on the leg D's tap there stands on",
					"site_explicit_taps(field_ring(K), "+
						"    D.legs + (N + M), "+
						"    cone_lettered(K, D, δ, N + M), "+
						"    cone_rear_placement(D, δ, N + M, D.site, r), "+
						"    λy:(num → num → num). f(«reader»(y)), "+
						"    Z)",
					Simp(Fwd(site_tensor.SiteExplicitTapsDef)),
					Derive(func(c *Argument) {
						site := c.FixAs[Fun[Nat, Real]]("c")
						atZ := c.Assume()
						j, explicit := c.Unpack(c.Unfolded(GroupPremises(atZ, tapsAtZ.At(site)), ConeExplicitTapDef), "j")
						leg := c.Conjuncts(
							explicit,
							"j is a leg of D",
							"standing at c",
							"carrying the label of f")
						jLeg, jAtC, jCarries := leg[0], leg[1], leg[2]
						c.Take(j)
						c.Show(
							"j is a lettered index at c, and where the lettered "+
								"tensor does not vanish the reader's body does not",
							By(
								jLeg,
								jAtC,
								c.Have(
									"j is a lettered index",
									"j < D.legs + (N + M)",
									ByArith(jLeg)),
								At(cone_value.ConeRearPlacementEval, D, δ, L, c.TermAs[Fun2[Nat, Nat, Real]]("D.site"), r, j),
								field.FieldRingDef,
								module_record.RingZeroDef,
								c.Have(
									"the leg j carries f at the reader's assignment",
									Statement{
										Binders: "∀y:(num → num → num).",
										Hypotheses: []string{
											"cone_lettered(K, D, δ, N + M).coeff(y) ≠ K.zero",
										},
										Conclusion: "y(j) = number_label(f(«reader»(y)))",
									},
									Derive(func(d *Argument) {
										y := d.FixAs[Fun2[Nat, Nat, Nat]]("y")
										nonzero := d.Assume()
										d.Show(
											"the reader's assignment does not vanish at y's labels on the legs",
											By(jLeg, jCarries, isField, context, nonzero, At(LetteredSupport, K, ν, D, δ, L, y)))
									}))))
					}))
				stage.Show(
					"one tap after the indices of a tensor whose taps are read at the "+
						"sites of Z and at the rear points costs at most the width increase",
					By(
						functional,
						onLettered,
						letteredNonzeroD,
						valuesBelow,
						placedInPlane,
						rearInPlane,
						onB,
						atLeastOne,
						readAtZ,
						local,
						reads,
						At(tensor_tap.TapReadSitesBound,
							K,
							ν,
							p,
							indices,
							q,
							count,
							lettered,
							g,
							stage.TermAs[Fun2[Nat, Nat, Real]]("cone_rear_placement(D, δ, N + M, D.site, r)"),
							ρ,
							b,
							Z,
							H)))
			}))
		widthWithout := a.Have(
			"the width without b over the rear points",
			"plane_width(Z ∪ sector_rear_points(I, r)) = "+
				"plane_width(Z ∪ {ρ(i) | i | i < card(sector_rear_points(I, r))})",
			By(numbers))
		widthWith := a.Have(
			"the width with b over the rear points",
			"plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) = "+
				"plane_width(Z ∪ {b} ∪ {ρ(i) | i | i < card(sector_rear_points(I, r))})",
			By(numbers))
		a.Show(
			"chaining, the ρ(i) being the rear points of I",
			ByArith(valueAtTap, moved, bounded, valueAtD, widthWith, widthWithout))
	}),
})}

// ConeTapLevelBound — in a context C with explicit taps at Z of a value f of type I below q, at a
// level n of C and a radius r > 0, one more tap of f at b raises the value of the truncation at the
// radius by at most the increase of the width of Z with the rear points of I at r, from without b to
// with b, times log q. The truncation D of C at n is a finite-legged context that keeps C's
// variables, f's type and C's explicit taps, and the truncation of C with the tap has the tensor
// with rear taps of D with the tap (ConeTruncateTapBacked), so the bound is that of D
// (ConeBackedTapBound); the tap keeps the rear reference (ConeTapFields).
var ConeTapLevelBound = coneTapLevelBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapLevelBound",
	Key:  "prop_abc9d7ae6496fb3f",
	Reading: "In a context with explicit taps of a value f of type I, below q, at a " +
		"set Z of sites, at a level n and a radius r > 0 one more tap of f at b raises " +
		"the value of the truncation at the radius by at most the increase of the width " +
		"of Z with the rear points of I at r from without b to with b, times log q.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀b:(num → real). " +
			"∀n q:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_type(C, I, f)",
			"∀a:(num → real). a ∈ Z ⇒ cone_explicit_tap(K, C, f, a)",
			"b ∈ vec_plane",
			"cone_level(K, C, n)",
			"&0 < r",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ f(x) < q",
		},
		Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, cone_tap(K, C, f, b)), r) ≤ " +
			"cone_backed_value(K, p, cone_truncate(K, n, C), r) + " +
			"(plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - plane_width(Z ∪ sector_rear_points(I, r))) * " +
			"log(&q)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		b *Arrow[Nat, Real],
		n, q *Expr[Nat],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context, typed, tapsAtZ, onB, level, positive, below Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		truncated := a.TermAs[ConeContext[A]]("cone_truncate(K, n, C)")
		truncatedContext := a.Have(
			"the truncation D of C at n is a context",
			"cone_context_on(K, ν, cone_truncate(K, n, C))",
			By(context, level, At(cone_context.ConeTruncateContext, K, ν, n, C)))
		truncation := cone_context.ConeTruncateFields.At(K, n, C)
		truncatedFinite := a.Have(
			"whose legs have finitely many labels",
			"cone_finite_legs(cone_truncate(K, n, C))",
			By(truncation))
		sameAssignments := a.Have(
			"it has C's variables, so C's assignments",
			"cone_assignments(cone_truncate(K, n, C)) = cone_assignments(C)",
			By(truncation))
		truncatedType := a.Have(
			"f has the type I there",
			"cone_type(cone_truncate(K, n, C), I, f)",
			By(truncation, typed, cone_context.ConeTypeDef))
		truncatedTaps := a.Have(
			"and D keeps C's explicit taps: a coefficient the truncation keeps is the body's",
			"∀a:(num → real). a ∈ Z ⇒ cone_explicit_tap(K, cone_truncate(K, n, C), f, a)",
			Derive(func(c *Argument) {
				site := c.FixAs[Fun[Nat, Real]]("a")
				atZ := c.Assume()
				j, explicit := c.Unpack(c.Unfolded(GroupPremises(atZ, tapsAtZ.At(site)), ConeExplicitTapDef), "j")
				leg := c.Conjuncts(
					explicit,
					"j is a leg of C",
					"standing at a",
					"carrying the label of f")
				jLeg, jAtA, jCarries := leg[0], leg[1], leg[2]
				c.Show(
					"the same leg of D",
					Unfold(ConeExplicitTapDef),
					Derive(func(d *Argument) {
						d.Take(j)
						d.Show(
							"D's nonzero coefficients are C's",
							By(jLeg, jAtA, jCarries, truncation, tensor_family.SiteTruncateCoeff))
					}))
			}))
		truncatedBelow := a.Have(
			"f is below q on D's assignments",
			"∀x:(num → num). x ∈ cone_assignments(cone_truncate(K, n, C)) ⇒ f(x) < q",
			By(Normalized, below, sameAssignments))
		bound := a.Have(
			"so one more tap of f at b raises D's tensor with rear taps at most by the width increase",
			"p(cone_backed(K, cone_tap(K, cone_truncate(K, n, C), f, b), r)) ≤ "+
				"p(cone_backed(K, cone_truncate(K, n, C), r)) + "+
				"(plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - plane_width(Z ∪ sector_rear_points(I, r))) * "+
				"log(&q)",
			By(
				functional,
				truncatedContext,
				truncatedFinite,
				truncatedType,
				truncatedTaps,
				onB,
				positive,
				truncatedBelow,
				At(ConeBackedTapBound, K, ν, p, truncated, I, f, Z, b, q, r)))
		tappedC := a.TermAs[ConeContext[A]]("cone_tap(K, C, f, b)")
		backed := a.Have(
			"truncating C with the tap gives D's tensor with rear taps with the tap",
			"cone_backed(K, cone_truncate(K, n, cone_tap(K, C, f, b)), r) = "+
				"cone_backed(K, cone_tap(K, cone_truncate(K, n, C), f, b), r)",
			By(isField, context, At(ConeTruncateTapBacked, K, ν, C, f, b, n, r)))
		sameReference := a.Have(
			"the tap keeps the variables, their alphabets and sectors, so the rear reference",
			"cone_rear_reference(cone_tap(K, C, f, b), r) = cone_rear_reference(C, r)",
			By(At(ConeTapFields, K, C, f, b)))
		a.Show(
			"the value of a truncation is p at its tensor with "+
				"rear taps less the rear reference, which the tap keeps",
			ByArith(
				bound,
				backed,
				sameReference,
				At(cone_value.ConeBackedValueTruncation, K, p, tappedC, n, r),
				At(cone_value.ConeBackedValueTruncation, K, p, C, n, r)))
	}),
})}
