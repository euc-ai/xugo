// reindex_relabel_value.go — the relabeling of the placed lettered tensor of C onto that of D along
// a triangular change of variables: it carries the labels into and onto those of D, keeps the
// coefficients, and so keeps the value of a tensor functional.
//
// A pack label_pack(t) holds the label t(j) of the index j at the places num_pair(j, k), so
// λk. w(num_pair(j, k)) is the component of a packed label w at the index j: the label on the leg j
// for j below the legs, and the label of a letter at the rear index j past them.

package cone_reindex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ReindexRelabeling — the relabeling along σ carries the placed lettered tensor of C onto that of D:
// at an index of D placed at a site it keeps the component of a label at a leg and puts, at a rear
// index, the label of the letter the chosen assignment of D has at the index's variable. It sends
// the labels of placed C at a site to labels of placed D there, reaches every label of placed D, and
// keeps the coefficients, when the letters the two listings read at each point determine each
// other along σ.
var ReindexRelabeling = reindexRelabelingThm{family.Add(registry.ProofEntry{
	Name: "ReindexRelabeling",
	Key:  "prop_4437d0036e940989",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num). " +
			"∀δ γ:(num → prod(num, num → real)). " +
			"∀N M:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_triangular(C, D, σ)",
			"cone_reads_along(C, D, σ)",
			"&0 < r",
			"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
			"injective_on({l:num | l < N}, δ)",
			"∀l:num. l < M ⇒ fst(γ(l)) < D.arity",
			"injective_on({l:num | l < M}, γ)",
			"«matchedListings»",
		},
		Conclusion: "site_relabeling(«relabel», «placedC», «placedD»)",
		Abbrev: Abbrev{
			// The components of a choice y of labels of placed C at the indices of C, and those of its
			// relabeled choice at the indices of D, each read at the site of its index.
			{Name: "t", Text: "λy:((num → real) → num → num). λi:num. λk:num. " +
				"    y(cone_rear_placement(C, δ, N, C.site, r, i), num_pair(i, k))"},
			{Name: "u", Text: "λy:((num → real) → num → num). λi:num. λk:num. " +
				"    «relabel»(cone_rear_placement(D, γ, M, D.site, r, i), " +
				"        y(cone_rear_placement(D, γ, M, D.site, r, i)), " +
				"        num_pair(i, k))"},
			{Name: "picked", Text: "λy:((num → real) → num → num). λe:(num → real). " +
				"    «chosen»(λh:num. r * e(h), y(λh:num. r * e(h)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The relabeling carries a label w at a site s of placed C to a label at s of placed D. The
		// assignment chosen for w is one of D (ReindexChosenAssignment), carried by σ to one of C
		// (ConeTriangularInto); a leg of D placed at s is a leg of C placed at s, where w has a label of
		// the body of C at σ of it (PlacedLetteredComponents), the body of D at it, and such components
		// make a label of placed D (PlacedLetteredLabel).
		into := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D:cone_context(A). " +
				"∀σ:((num → num) → num → num). " +
				"∀δ γ:(num → prod(num, num → real)). " +
				"∀N M:num. " +
				"∀r:real. " +
				"∀s:(num → real). " +
				"∀w:(num → num).",
			Hypotheses: []string{
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"cone_triangular(C, D, σ)",
				"cone_reads_along(C, D, σ)",
				"&0 < r",
				"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
				"injective_on({l:num | l < N}, δ)",
				"∀l:num. l < M ⇒ fst(γ(l)) < D.arity",
				"w ∈ «placedC».labels(s)",
			},
			Conclusion: "«relabel»(s, w) ∈ «placedD».labels(s)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
			δ, γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
			N, M *Expr[Nat],
			r *Expr[Real],
			s *Arrow[Nat, Real],
			w *Arrow[Nat, Nat],
			contextC, contextD, triangular, reads, positive, variablesC, oneToOneC, listedD, label Fact,
		) {
			legs := cone_context.ConeReadsAlongLegs.Read(reads)
			sites := cone_context.ConeReadsAlongSites.Read(reads)
			bodies := cone_context.ConeReadsAlongBodies.Read(reads)
			chosenIn := a.Have(
				"the assignment chosen for w is one of D, and σ carries it to one of C",
				"«chosen»(s, w) ∈ cone_assignments(D) ∧ σ(«chosen»(s, w)) ∈ cone_assignments(C)",
				By(
					variablesC,
					oneToOneC,
					positive,
					label,
					contextC,
					triangular,
					At(ReindexChosenAssignment, K, ν, C, D, σ, δ, N, r, s, w),
					ConeTriangularInto.Read(triangular)))
			chosen := a.TermAs[Fun[Nat, Nat]]("«chosen»(s, w)")
			legLabels := a.Have(
				"at a leg of D placed at s, w has a label of the body of D at the chosen assignment",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j < D.legs",
						"D.site(j) = s",
					},
					Conclusion: "(λk:num. w(num_pair(j, k))) ∈ D.body(«chosen»(s, w)).labels(j)",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					legD := b.Assume()
					legC := b.Have(
						"it is a leg of C placed at s",
						"j < C.legs ∧ C.site(j) = s",
						By(sites.At(j), legs, legD))
					bodyC := b.Have(
						"where w has a label of the body of C at σ of the chosen assignment",
						"(λk:num. w(num_pair(j, k))) ∈ C.body(σ(«chosen»(s, w))).labels(j)",
						By(
							label,
							legC,
							chosenIn,
							contextC,
							At(
								PlacedLetteredComponents,
								K,
								ν,
								C,
								δ,
								N,
								r,
								s,
								w,
								b.TermAs[Fun[Nat, Nat]]("σ(«chosen»(s, w))"))))
					sameBody := b.Have(
						"which is the body of D at the chosen assignment",
						"D.body(«chosen»(s, w)) = C.body(σ(«chosen»(s, w)))",
						By(bodies.At(chosen), chosenIn))
					b.Show(
						"so the component is a label of the body of D",
						By(bodyC, sameBody))
				}))
			a.Show(
				"so the relabeled components are a label of D's placed tensor",
				By(
					listedD,
					legLabels,
					chosenIn,
					contextD,
					At(
						PlacedLetteredLabel,
						K,
						ν,
						D,
						γ,
						M,
						r,
						s,
						a.TermAs[Op[Nat]]("λj:num. λk:num. w(num_pair(j, k))"),
						chosen)))
		})
		// Every label w at a site s of placed D is the relabeling of a label u at s of placed C. An
		// assignment ξ of D reads the letters w has at D's taps placed at s (PlacedLettersRead); let u keep
		// w's components at the legs placed at s and put at C's taps placed at s the letters of σ(ξ). It is
		// a label of placed C (PlacedLetteredLabel), w having at a leg a label of D's body at ξ, which is
		// C's at σ(ξ) (PlacedLetteredComponents). The assignment chosen for u agrees with ξ at D's taps
		// placed at s (ReindexChosenAgrees), so the relabeling of u has w's component at every index, and
		// w is the pack of those (PlacedLabelPacked).
		onto := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D:cone_context(A). " +
				"∀σ:((num → num) → num → num). " +
				"∀δ γ:(num → prod(num, num → real)). " +
				"∀N M:num. " +
				"∀r:real. " +
				"∀s:(num → real). " +
				"∀w:(num → num).",
			Hypotheses: []string{
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"cone_triangular(C, D, σ)",
				"cone_reads_along(C, D, σ)",
				"&0 < r",
				"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
				"injective_on({l:num | l < N}, δ)",
				"∀l:num. l < M ⇒ fst(γ(l)) < D.arity",
				"injective_on({l:num | l < M}, γ)",
				"«matchedListings»",
				"w ∈ «placedD».labels(s)",
			},
			Conclusion: "∃u:(num → num). u ∈ «placedC».labels(s) ∧ «relabel»(s, u) = w",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
			δ, γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
			N, M *Expr[Nat],
			r *Expr[Real],
			s *Arrow[Nat, Real],
			w *Arrow[Nat, Nat],
			contextC, contextD, triangular, reads, positive Fact,
			variablesC, oneToOneC, variablesD, oneToOneD, letters, label Fact,
		) {
			legs := cone_context.ConeReadsAlongLegs.Read(reads)
			sameSites := cone_context.ConeReadsAlongSites.Read(reads)
			bodies := cone_context.ConeReadsAlongBodies.Read(reads)
			ξ, reading := a.ObtainAs[Fun[Nat, Nat]](
				"an assignment ξ of D reads the letters w has at D's taps placed at s",
				"∃ξ:(num → num). "+
					"    ξ ∈ cone_assignments(D) ∧ "+
					"    (∀l:num. "+
					"        l < M ∧ (λk:num. r * snd(γ(l), k)) = s ⇒ "+
					"        number_label(ξ(fst(γ(l)))) = λk:num. w(num_pair(D.legs + l, k)))",
				By(contextD, positive, variablesD, oneToOneD, label, PlacedLettersRead),
				Named("ξ"))
			read := a.Conjuncts(
				reading,
				"ξ is an assignment of D",
				"reading w's letters at D's taps placed at s")
			legsD := a.Have(
				"at a leg of D placed at s, w has a label of D's body at ξ",
				"∀j:num. j < D.legs ∧ D.site(j) = s ⇒ (λk:num. w(num_pair(j, k))) ∈ D.body(ξ).labels(j)",
				By(contextD, read[0], label, PlacedLetteredComponents))
			legsC := a.Have(
				"so at a leg of C placed at s it has a label of C's body at σ(ξ), the same body",
				"∀j:num. j < C.legs ∧ C.site(j) = s ⇒ (λk:num. w(num_pair(j, k))) ∈ C.body(σ(ξ)).labels(j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					legC := b.Assume()
					b.Show(
						"a leg of C placed at s is a leg of D placed at s",
						By(legsD.At(j), legC, sameSites.At(j), legs, bodies.At(ξ), read[0]))
				}))
			u, uDef := a.LetAs[Fun[Nat, Nat]](
				"u",
				"label_pack(λj:num. "+
					"        COND(cone_rear_placement(C, δ, N, C.site, r, j) = s ∧ j < C.legs + N, "+
					"            COND(j < C.legs, "+
					"                λk:num. w(num_pair(j, k)), "+
					"                number_label(σ(ξ, fst(δ(j - C.legs))))), "+
					"            λk:num. 0))")
			uIn := a.Have(
				"u is a label at s of C's placed tensor",
				"u ∈ «placedC».labels(s)",
				uDef.Rw(),
				By(
					contextC,
					variablesC,
					read[0],
					ConeTriangularInto.Read(triangular).At(ξ),
					legsC,
					Where(PlacedLetteredLabel, "u", a.TermAs[Op[Nat]]("λj:num. λk:num. w(num_pair(j, k))")).Where(
						"β", a.TermAs[Fun[Nat, Nat]]("σ(ξ)"))))
			uComponents := a.Have(
				"the components of u are w's at the legs placed at s, σ(ξ)'s letters at the taps placed at s",
				"∀j:num. "+
					"    (λk:num. u(num_pair(j, k))) = "+
					"    COND(cone_rear_placement(C, δ, N, C.site, r, j) = s ∧ j < C.legs + N, "+
					"        COND(j < C.legs, λk:num. w(num_pair(j, k)), number_label(σ(ξ, fst(δ(j - C.legs))))), "+
					"        λk:num. 0)",
				Simp(Fwd(uDef), Fwd(index_placement.LabelPackEval)),
				Basic())
			siteC := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")
			siteD := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("D.site")
			readsU := a.Have(
				"so σ(ξ) reads at C's taps placed at s the letters u has there",
				Statement{
					Binders: "∀l:num.",
					Hypotheses: []string{
						"l < N",
						"(λk:num. r * snd(δ(l), k)) = s",
					},
					Conclusion: "number_label(σ(ξ, fst(δ(l)))) = λk:num. u(num_pair(C.legs + l, k))",
				},
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					tap := b.Assume()
					index := b.TermAs[Nat]("C.legs + l")
					placed := b.Have(
						"the index of the tap is placed at s, past the legs",
						"cone_rear_placement(C, δ, N, C.site, r, C.legs + l) = s ∧ "+
							"C.legs + l < C.legs + N ∧ "+
							"¬(C.legs + l < C.legs) ∧ "+
							"C.legs + l - C.legs = l",
						ByArith(tap, cone_value.ConeRearPlacementEval.At(C, δ, N, siteC, r, l)))
					b.Show(
						"where u has σ(ξ)'s letter",
						By(uComponents.At(index), placed))
				}))
			agrees := a.Have(
				"so the assignment chosen for u agrees with ξ at D's taps placed at s",
				"∀l:num. l < M ∧ (λk:num. r * snd(γ(l), k)) = s ⇒ «chosen»(s, u, fst(γ(l))) = ξ(fst(γ(l)))",
				By(
					contextC,
					triangular,
					positive,
					variablesC,
					oneToOneC,
					letters,
					uIn,
					read[0],
					readsU,
					ReindexChosenAgrees))
			wPacked := a.Have(
				"w is the pack of its own components on D's indices placed at s",
				"w = "+
					"label_pack(λj:num. "+
					"        COND(cone_rear_placement(D, γ, M, D.site, r, j) = s ∧ j < D.legs + M, "+
					"            λk:num. w(num_pair(j, k)), "+
					"            λk:num. 0))",
				By(contextD, label, PlacedLabelPacked))
			atS := a.Have(
				"at an index of D placed at s, the relabeling of u has w's component",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"cone_rear_placement(D, γ, M, D.site, r, j) = s",
						"j < D.legs + M",
					},
					Conclusion: "COND(j < D.legs, " +
						"    λk:num. u(num_pair(j, k)), " +
						"    number_label(«chosen»(s, u, fst(γ(j - D.legs))))) = " +
						"λk:num. w(num_pair(j, k))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					placedD := b.Assume()
					b.Cases(b.Term("j < D.legs"))
					b.When(
						"at a leg, u has w's component, the leg being one of C placed at s",
						func(c *Argument, leg Fact) {
							legC := c.Have(
								"the leg is one of C",
								"j < C.legs ∧ j < C.legs + N",
								ByArith(legs, leg))
							placedC := c.Have(
								"placed at its site, which is D's, s",
								"cone_rear_placement(C, δ, N, C.site, r, j) = s ∧ j < C.legs ∧ j < C.legs + N",
								By(
									sameSites.At(j),
									legC,
									leg,
									placedD,
									cone_value.ConeRearPlacementEval.At(C, δ, N, siteC, r, j),
									cone_value.ConeRearPlacementEval.At(D, γ, M, siteD, r, j)))
							c.Show(
								"so u has w's component there",
								By(uComponents.At(j), leg, placedC))
						})
					b.Otherwise(
						"at a tap, the label of the chosen letter, which is ξ's, w's component",
						func(c *Argument, tapD Fact) {
							offset := c.Have(
								"the index is the tap of D at the offset j - D.legs",
								"D.legs ≤ j ∧ j - D.legs < M ∧ D.legs + (j - D.legs) = j",
								ByArith(tapD, placedD))
							tap := c.TermAs[Nat]("j - D.legs")
							point := c.Have(
								"whose pair is placed at s",
								"(λk:num. r * snd(γ(j - D.legs), k)) = s",
								By(offset, placedD, cone_value.ConeRearPlacementEval.At(D, γ, M, siteD, r, tap)))
							c.Show(
								"so the chosen letter there is ξ's, whose label is w's component",
								By(tapD, read[1].At(tap), agrees.At(tap), point, offset))
						})
				}))
			pointwise := a.Have(
				"so the relabeling of u and w have one component at every index of D",
				"∀j:num. "+
					"    COND(cone_rear_placement(D, γ, M, D.site, r, j) = s ∧ j < D.legs + M, "+
					"        COND(j < D.legs, "+
					"            λk:num. u(num_pair(j, k)), "+
					"            number_label(«chosen»(s, u, fst(γ(j - D.legs))))), "+
					"        λk:num. 0) = "+
					"    COND(cone_rear_placement(D, γ, M, D.site, r, j) = s ∧ j < D.legs + M, "+
					"        λk:num. w(num_pair(j, k)), "+
					"        λk:num. 0)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.Term("cone_rear_placement(D, γ, M, D.site, r, j) = s ∧ j < D.legs + M"))
					b.When(
						"at an index placed at s, by the above",
						func(c *Argument, placed Fact) {
							c.Show(
								"w's component",
								By(atS.At(j), placed))
						})
					b.Otherwise(
						"elsewhere both are λk. 0",
						func(c *Argument, elsewhere Fact) {
							c.Show(
								"λk. 0",
								By(elsewhere))
						})
				}))
			a.Take(u)
			a.Show(
				"so u is a label of C's placed tensor whose relabeling is the pack of w's components, w",
				By(uIn, pointwise, wPacked))
		})
		// At a choice y of labels of placed C, one at every site, the coefficient is that of placed D at
		// the relabeled choice. Both coefficients are those of the lettered tensors at the components the
		// choices read at the sites of the indices, t and u (index_placement.GroupLabelCoefficient and the
		// relabeling's labels), and the lettered tensors agree there (LetteredReindexCoefficient): t and
		// u agree at the legs, and at an assignment x of D the tail of t is the word of σ(x) exactly when
		// the tail of u is the word of x. Forward, σ(x) reads the letters y has at C's taps, so the
		// assignment picked for y's label at a tap of D agrees with x there (ReindexChosenAgrees);
		// backward, x agrees with the picked assignments, so σ of the two agree at a tap of C
		// (ReindexChosenAssignment and «matchedListings»).
		coefficients := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D:cone_context(A). " +
				"∀σ:((num → num) → num → num). " +
				"∀δ γ:(num → prod(num, num → real)). " +
				"∀N M:num. " +
				"∀r:real. " +
				"∀y:((num → real) → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"cone_triangular(C, D, σ)",
				"cone_reads_along(C, D, σ)",
				"&0 < r",
				"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
				"injective_on({l:num | l < N}, δ)",
				"∀l:num. l < M ⇒ fst(γ(l)) < D.arity",
				"«matchedListings»",
				"∀s:(num → real). y(s) ∈ «placedC».labels(s)",
			},
			Conclusion: "«placedC».coeff(y) = «placedD».coeff(λs:(num → real). «relabel»(s, y(s)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
			δ, γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
			N, M *Expr[Nat],
			r *Expr[Real],
			y *Arrow2[Fun[Nat, Real], Nat, Nat],
			isField, contextC, contextD, triangular, reads, positive Fact,
			variablesC, oneToOneC, variablesD, letters, labelled Fact,
		) {
			legs := cone_context.ConeReadsAlongLegs.Read(reads)
			sameSites := cone_context.ConeReadsAlongSites.Read(reads)
			bodies := cone_context.ConeReadsAlongBodies.Read(reads)
			coefficientC := a.Have(
				"the coefficient of C's placed tensor at y is the lettered tensor's at the components t",
				"«placedC».coeff(y) = cone_lettered(K, C, δ, N).coeff(«t»(y))",
				By(labelled, index_placement.GroupLabelCoefficient))
			relabeled := a.Have(
				"the relabeling of y's label at each site is a label of D's placed tensor there",
				"∀s:(num → real). «relabel»(s, y(s)) ∈ «placedD».labels(s)",
				By(
					contextC,
					contextD,
					triangular,
					legs,
					sameSites,
					bodies,
					positive,
					variablesC,
					oneToOneC,
					variablesD,
					labelled,
					ctx.AtTypeVars(into, TypeBinder.BindA[A]())))
			coefficientD := a.Have(
				"so the coefficient of D's placed tensor at the relabeled choice is the lettered tensor's at u",
				"«placedD».coeff(λs:(num → real). «relabel»(s, y(s))) = cone_lettered(K, D, γ, M).coeff(«u»(y))",
				By(relabeled, index_placement.GroupLabelCoefficient))
			siteC := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")
			siteD := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("D.site")
			legsAgree := a.Have(
				"t and u agree at the legs, placed at one site in C "+
					"and in D, where the relabeling keeps y's component",
				"∀j:num. j < C.legs ⇒ «u»(y, j) = «t»(y, j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					leg := b.Assume()
					legD := b.Have(
						"j is a leg of D",
						"j < D.legs ∧ j < D.legs + M",
						ByArith(leg, legs))
					sameSite := b.Have(
						"placed at one site in C and in D",
						"cone_rear_placement(D, γ, M, D.site, r, j) = cone_rear_placement(C, δ, N, C.site, r, j)",
						By(
							sameSites.At(j),
							leg,
							legD,
							cone_value.ConeRearPlacementEval.At(C, δ, N, siteC, r, j),
							cone_value.ConeRearPlacementEval.At(D, γ, M, siteD, r, j)))
					b.Show(
						"where the relabeling keeps y's component",
						By(sameSite, legD, index_placement.LabelPackEval))
				}))
			tailC := a.Have(
				"past C's legs, t has y's component at the tap's point, and λk. 0 past the taps",
				"∀l:num. "+
					"    «t»(y, C.legs + l) = "+
					"    COND(l < N, λk:num. y(λh:num. r * snd(δ(l), h), num_pair(C.legs + l, k)), λk:num. 0)",
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					index := b.TermAs[Nat]("C.legs + l")
					b.Cases(b.Term("l < N"))
					b.When(
						"the tap l of C is placed at r times its point",
						func(c *Argument, tap Fact) {
							placed := c.Have(
								"its index C.legs + l is placed there",
								"cone_rear_placement(C, δ, N, C.site, r, C.legs + l) = λh:num. r * snd(δ(l), h)",
								ByArith(tap, cone_value.ConeRearPlacementEval.At(C, δ, N, siteC, r, l)))
							c.Show(
								"so t has y's component there",
								By(tap, placed))
						})
					b.Otherwise(
						"an index past C's taps has the component λk. 0 in every label of C's placed tensor",
						func(c *Argument, pastTaps Fact) {
							site := c.TermAs[Fun[Nat, Real]]("cone_rear_placement(C, δ, N, C.site, r, C.legs + l)")
							packed := c.Have(
								"y's label at the site of the index is the pack of its components on C's indices placed there",
								"y(cone_rear_placement(C, δ, N, C.site, r, C.legs + l)) = "+
									"label_pack(λj:num. "+
									"        COND(cone_rear_placement(C, δ, N, C.site, r, j) = "+
									"            cone_rear_placement(C, δ, N, C.site, r, C.legs + l) ∧ "+
									"            j < C.legs + N, "+
									"            λk:num. y(cone_rear_placement(C, δ, N, C.site, r, C.legs + l), num_pair(j, k)), "+
									"            λk:num. 0))",
								By(contextC, labelled.At(site), PlacedLabelPacked))
							beyond := c.Have(
								"and the index lies past C's taps",
								"¬(C.legs + l < C.legs + N)",
								ByArith(pastTaps))
							pack := c.TermAs[Op[Nat]](
								"λj:num. " +
									"    COND(cone_rear_placement(C, δ, N, C.site, r, j) = " +
									"        cone_rear_placement(C, δ, N, C.site, r, C.legs + l) ∧ " +
									"        j < C.legs + N, " +
									"        λk:num. y(cone_rear_placement(C, δ, N, C.site, r, C.legs + l), num_pair(j, k)), " +
									"        λk:num. 0)")
							c.Show(
								"so the pack has the component λk. 0 there",
								Funext(),
								Derive(func(d *Argument) {
									k := d.FixAs[Nat]("k")
									d.Show(
										"at every k",
										By(pastTaps, beyond, packed, index_placement.LabelPackEval.At(pack, index, k)))
								}))
						})
				}))
			tailD := a.Have(
				"past the legs, u has at D's tap l the label of the letter of the "+
					"assignment picked for y's label at its point, and λk. 0 past the taps",
				"∀l:num. "+
					"    «u»(y, C.legs + l) = COND(l < M, number_label(«picked»(y, snd(γ(l)), fst(γ(l)))), λk:num. 0)",
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					b.Cases(b.Term("l < M"))
					b.When(
						"the index C.legs + l is the tap l of D",
						func(c *Argument, tap Fact) {
							offset := c.Have(
								"past D's legs, at the offset l",
								"C.legs + l = D.legs + l ∧ "+
									"C.legs + l < D.legs + M ∧ "+
									"¬(C.legs + l < D.legs) ∧ "+
									"C.legs + l - D.legs = l",
								ByArith(tap, legs))
							placed := c.Have(
								"placed at r times its point",
								"cone_rear_placement(D, γ, M, D.site, r, C.legs + l) = (λh:num. r * snd(γ(l), h)) ∧ "+
									"C.legs + l < D.legs + M ∧ "+
									"¬(C.legs + l < D.legs) ∧ "+
									"C.legs + l - D.legs = l",
								By(offset, tap, cone_value.ConeRearPlacementEval.At(D, γ, M, siteD, r, l)))
							c.Show(
								"where the relabeling has the label of the picked letter",
								By(tap, placed, index_placement.LabelPackEval))
						})
					b.Otherwise(
						"the index lies past D's taps, where the relabeling has λk. 0",
						func(c *Argument, pastTaps Fact) {
							beyond := c.Have(
								"past D's taps",
								"¬(C.legs + l < D.legs + M)",
								ByArith(pastTaps, legs))
							c.Show(
								"λk. 0",
								By(pastTaps, beyond, index_placement.LabelPackEval))
						})
				}))
			forward := a.Have(
				"an assignment x of D that σ carries to the letters y has at "+
					"C's taps agrees at D's taps with the assignments picked there",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(D)",
						"∀l:num. " +
							"    l < N ⇒ " +
							"    (λk:num. y(λh:num. r * snd(δ(l), h), num_pair(C.legs + l, k))) = " +
							"    number_label(σ(x, fst(δ(l))))",
					},
					Conclusion: "∀l:num. l < M ⇒ «picked»(y, snd(γ(l)), fst(γ(l))) = x(fst(γ(l)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					given := b.Conjuncts(
						b.Assume(),
						"x is an assignment of D",
						"σ(x) reads the letters y has at C's taps")
					b.FixAs[Nat]("l")
					tap := b.Assume()
					readsAt := b.Have(
						"at C's taps with the point of the tap l of D, σ(x) reads the letters of y's label there",
						Statement{
							Binders: "∀m:num.",
							Hypotheses: []string{
								"m < N",
								"(λk:num. r * snd(δ(m), k)) = (λh:num. r * snd(γ(l), h))",
							},
							Conclusion: "number_label(σ(x, fst(δ(m)))) = " +
								"λk:num. y(λh:num. r * snd(γ(l), h), num_pair(C.legs + m, k))",
						},
						By(Normalized, given[1]))
					b.Show(
						"so the assignment picked for that label agrees with x at the tap l",
						By(
							contextC,
							triangular,
							positive,
							variablesC,
							oneToOneC,
							letters,
							labelled.At(b.TermAs[Fun[Nat, Real]]("λh:num. r * snd(γ(l), h)")),
							given[0],
							readsAt,
							tap,
							ReindexChosenAgrees))
				}))
			backward := a.Have(
				"an assignment x of D that agrees at D's taps with the assignments "+
					"picked there is carried by σ to the letters y has at C's taps",
				Statement{
					Binders: "∀x:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(D)",
						"∀l:num. l < M ⇒ «picked»(y, snd(γ(l)), fst(γ(l))) = x(fst(γ(l)))",
					},
					Conclusion: "∀l:num. " +
						"    l < N ⇒ " +
						"    (λk:num. y(λh:num. r * snd(δ(l), h), num_pair(C.legs + l, k))) = " +
						"    number_label(σ(x, fst(δ(l))))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					given := b.Conjuncts(
						b.Assume(),
						"x is an assignment of D",
						"agreeing at D's taps with the picked assignments")
					b.FixAs[Nat]("l")
					tap := b.Assume()
					picked := b.Have(
						"the assignment picked for y's label at the point of the tap l of "+
							"C is one of D that σ carries to the letters y has at C's taps there",
						"«picked»(y, snd(δ(l))) ∈ cone_assignments(D) ∧ "+
							"(∀m:num. "+
							"    m < N ∧ (λk:num. r * snd(δ(m), k)) = (λh:num. r * snd(δ(l), h)) ⇒ "+
							"    number_label(σ(«picked»(y, snd(δ(l))), fst(δ(m)))) = "+
							"    λk:num. y(λh:num. r * snd(δ(l), h), num_pair(C.legs + m, k)))",
						By(
							contextC,
							triangular,
							positive,
							variablesC,
							oneToOneC,
							labelled.At(b.TermAs[Fun[Nat, Real]]("λh:num. r * snd(δ(l), h)")),
							ReindexChosenAssignment))
					agreeD := b.Have(
						"x agrees with it at D's taps with the point of l",
						"∀m:num. m < M ∧ snd(γ(m)) = snd(δ(l)) ⇒ x(fst(γ(m))) = «picked»(y, snd(δ(l)), fst(γ(m)))",
						By(given[1]))
					agreeC := b.Have(
						"so σ of the two agree at the variable of the tap l, the listings reading the same variables",
						"σ(x, fst(δ(l))) = σ(«picked»(y, snd(δ(l))), fst(δ(l)))",
						By(
							letters.At(
								b.TermAs[Fun[Nat, Real]]("snd(δ(l))"),
								x,
								b.TermAs[Fun[Nat, Nat]]("«picked»(y, snd(δ(l)))")),
							given[0],
							picked,
							agreeD,
							tap))
					b.Show(
						"so y's component at the tap l is the label of σ(x)'s letter",
						By(tap, agreeC, picked))
				}))
			words := a.Have(
				"at an assignment x of D the tail of t is the word "+
					"of σ(x) exactly when the tail of u is the word of x",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(D)"},
					Conclusion: "(λl:num. «t»(y, C.legs + l)) = " +
						"(λl:num. COND(l < N, number_label(σ(x, fst(δ(l)))), λk:num. 0)) ⇔ " +
						"(λl:num. «u»(y, C.legs + l)) = λl:num. COND(l < M, number_label(x(fst(γ(l)))), λk:num. 0)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inD := b.Assume()
					b.Do(Simp(Fwd(tailC), Fwd(tailD)))
					b.Iff()
					b.Forward(
						"the tail of t being the word of σ(x), x agrees with the picked assignments",
						func(c *Argument, wordC Fact) {
							readsC := c.Have(
								"σ(x) reads the letters y has at C's taps",
								Statement{
									Binders:    "∀l:num.",
									Hypotheses: []string{"l < N"},
									Conclusion: "(λk:num. y(λh:num. r * snd(δ(l), h), num_pair(C.legs + l, k))) = " +
										"number_label(σ(x, fst(δ(l))))",
								},
								By(Normalized, wordC))
							agreeD := c.Have(
								"so x agrees at D's taps with the assignments picked there",
								"∀l:num. l < M ⇒ «picked»(y, snd(γ(l)), fst(γ(l))) = x(fst(γ(l)))",
								By(forward.At(x), inD, readsC))
							c.Show(
								"so the tail of u is the word of x",
								By(agreeD))
						})
					b.Backward(
						"the tail of u being the word of x, σ(x) reads the letters y has at C's taps",
						func(c *Argument, wordD Fact) {
							agreeD := c.Have(
								"so the picked letters are x's",
								"∀l:num. l < M ⇒ «picked»(y, snd(γ(l)), fst(γ(l))) = x(fst(γ(l)))",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("l")
									tap := d.Assume()
									atTap := d.Have(
										"the two words have one entry at the tap l",
										"COND(l < M, number_label(«picked»(y, snd(γ(l)), fst(γ(l)))), λk:num. 0) = "+
											"COND(l < M, number_label(x(fst(γ(l)))), λk:num. 0)",
										wordD.CongrArg(d.Term("λF:(num → num → num). F(l)")),
										Basic())
									d.Show(
										"the label of the picked letter, so the letter itself, is x's",
										By(atTap, tap, site_tensor.NumberLabelInjective))
								}))
							readsC := c.Have(
								"so σ(x) reads the letters y has at C's taps",
								Statement{
									Binders:    "∀l:num.",
									Hypotheses: []string{"l < N"},
									Conclusion: "(λk:num. y(λh:num. r * snd(δ(l), h), num_pair(C.legs + l, k))) = " +
										"number_label(σ(x, fst(δ(l))))",
								},
								By(backward.At(x), inD, agreeD))
							c.Show(
								"so the tail of t is the word of σ(x)",
								By(readsC))
						})
				}))
			a.Show(
				"so the lettered tensors of C and D have one coefficient at t and u",
				By(
					isField,
					contextC,
					contextD,
					triangular,
					legs,
					bodies,
					legsAgree,
					words,
					coefficientC,
					coefficientD,
					At(
						LetteredReindexCoefficient,
						K,
						ν,
						C,
						D,
						σ,
						δ,
						γ,
						N,
						M,
						a.TermAs[Op[Nat]]("«t»(y)"),
						a.TermAs[Op[Nat]]("«u»(y)"))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D *Expr[ConeContext[A]],
			σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
			δ, γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
			N, M *Expr[Nat],
			r *Expr[Real],
			isField, contextC, contextD, triangular, reads, positive Fact,
			variablesC, oneToOneC, variablesD, oneToOneD, letters Fact,
		) {
			a.Show(
				"so the relabeling carries the labels of placed C "+
					"onto those of placed D and keeps the coefficients",
				Unfold(site_tensor.SiteRelabelingDef),
				By(
					isField,
					contextC,
					contextD,
					triangular,
					reads,
					positive,
					variablesC,
					oneToOneC,
					variablesD,
					oneToOneD,
					letters,
					At(ctx.AtTypeVars(into, TypeBinder.BindA[A]()), K, ν, C, D, σ, δ, γ, N, M, r),
					At(ctx.AtTypeVars(onto, TypeBinder.BindA[A]()), K, ν, C, D, σ, δ, γ, N, M, r),
					At(ctx.AtTypeVars(coefficients, TypeBinder.BindA[A]()), K, ν, C, D, σ, δ, γ, N, M, r)))
		})
	}),
})}

// ReindexPlacedValue — the placed lettered tensors of C and of D, their rear indices listed by δ and
// γ in the plane, take one value under a tensor functional when the letters each listing reads
// determine each other («matchedListings»). Placed C is a nonzero tensor on
// the sites of the indices of both placements and the origin, a finite set of the plane; the
// relabeling carries it onto placed D (ReindexRelabeling), so the functional takes one value at
// both (tensor_functional.RelabeledPlacedValue).
var ReindexPlacedValue = reindexPlacedValueThm{family.Add(registry.ProofEntry{
	Name: "ReindexPlacedValue",
	Key:  "prop_c494eb2cdf95c5aa",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num). " +
			"∀δ γ:(num → prod(num, num → real)). " +
			"∀N M:num. " +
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
			"∀l:num. l < N ⇒ fst(δ(l)) < C.arity ∧ snd(δ(l)) ∈ vec_plane",
			"injective_on({l:num | l < N}, δ)",
			"∀l:num. l < M ⇒ fst(γ(l)) < D.arity ∧ snd(γ(l)) ∈ vec_plane",
			"injective_on({l:num | l < M}, γ)",
			"«matchedListings»",
			"site_nonzero(field_ring(K), cone_lettered(K, C, δ, N))",
		},
		Conclusion: "p(«placedC») = p(«placedD»)",
		Abbrev: Abbrev{
			{Name: "indicesC", Text: "image(cone_rear_placement(C, δ, N, C.site, r), " +
				"    {j:num | j < C.legs + N})"},
			{Name: "indicesD", Text: "image(cone_rear_placement(D, γ, M, D.site, r), " +
				"    {j:num | j < D.legs + M})"},
			{Name: "sites", Text: "«indicesC» ∪ «indicesD» ∪ {λk:num. &0}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		δ, γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N, M *Expr[Nat],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		contextC, contextD, finiteC, finiteD, triangular, reads, positive Fact,
		tapsC, oneToOneC, tapsD, oneToOneD, letters, nonzero Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		lettered := a.Have(
			"the lettered tensors of C and D are tensors on their legs and rear indices",
			"site_tensor_on(field_ring(K), {j:num | j < C.legs + N}, cone_lettered(K, C, δ, N)) ∧ "+
				"site_tensor_on(field_ring(K), {j:num | j < D.legs + M}, cone_lettered(K, D, γ, M))",
			By(
				isField,
				contextC,
				contextD,
				finiteC,
				finiteD,
				tapsC,
				tapsD,
				cone_value.ConeLetteredOn.At(K, ν, C, δ, N),
				cone_value.ConeLetteredOn.At(K, ν, D, γ, M)))
		placedOn := a.Have(
			"so placed C is a tensor on the sites of its indices",
			"site_tensor_on(field_ring(K), «indicesC», «placedC»)",
			By(lettered, index_placement.GroupOn.Read(field.RingOn.Read(isField))))
		indicesInPlane := a.Have(
			"the indices of C and of D are placed in the plane",
			"«indicesC» ⊆ vec_plane ∧ «indicesD» ⊆ vec_plane",
			By(
				contextC,
				contextD,
				tapsC,
				tapsD,
				At(PlacedSitesInPlane, K, ν, C, δ, N, r),
				At(PlacedSitesInPlane, K, ν, D, γ, M, r)))
		finiteSites := a.Have(
			"they are finitely many, and with the origin they form the sites",
			"finite(«sites»)",
			By(
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("cone_rear_placement(C, δ, N, C.site, r)"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs + N}")),
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("cone_rear_placement(D, γ, M, D.site, r)"),
					a.TermAs[Set[Nat]]("{j:num | j < D.legs + M}")),
				num_segment.FiniteBelowStrict,
				finite_set.FiniteUnion,
				finite_set.FiniteSing))
		sitesInPlane := a.Have(
			"a nonempty set of the plane",
			"«sites» ⊆ vec_plane ∧ «sites» ≠ ∅",
			BySets(indicesInPlane, euclidean.OriginInPlane))
		placedAtSites := a.Have(
			"the indices of both tensors are placed at sites",
			"«indicesC» ⊆ «sites» ∧ «indicesD» ⊆ «sites»",
			BySets())
		placedC := a.Have(
			"placed C is a nonzero tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», «placedC») ∧ site_nonzero(field_ring(K), «placedC»)",
			By(
				finiteSites,
				placedAtSites,
				placedOn,
				lettered,
				nonzero,
				site_tensor.OnMono,
				index_placement.GroupSiteNonzero))
		relabeling := a.Have(
			"the relabeling carries placed C onto placed D",
			"site_relabeling(«relabel», «placedC», «placedD»)",
			By(
				isField,
				contextC,
				contextD,
				triangular,
				reads,
				positive,
				tapsC,
				oneToOneC,
				tapsD,
				oneToOneD,
				letters,
				At(ReindexRelabeling, K, ν, C, D, σ, δ, γ, N, M, r)))
		a.Show(
			"so the functional takes one value at both",
			By(
				functional,
				sitesInPlane,
				placedC,
				lettered,
				placedAtSites,
				relabeling,
				tensor_functional.RelabeledPlacedValue.At(
					K,
					ν,
					p,
					a.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«placedC»"),
					a.TermAs[Set[Nat]]("{j:num | j < D.legs + M}"),
					a.TermAs[SiteTensor[A, Nat]]("cone_lettered(K, D, γ, M)"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("cone_rear_placement(D, γ, M, D.site, r)"),
					a.TermAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]]("«relabel»"))))
	}),
})}
