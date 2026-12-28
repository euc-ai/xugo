// reindex_rear_reference.go — a triangular change of variables keeps the rear
// reference.

package cone_reindex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeReindexRearReference — a triangular change of variables keeps the rear
// reference at every radius. A variable lies beyond an interval J when its
// sector does not lie within J. An assignment of D fixed within J leaves
// free the letters of the variables beyond J, and σ carries these
// assignments one-to-one onto those of C fixed within J at the image: beyond
// every interval the two contexts have the same product of the alphabet
// sizes, and the same sum of their logarithms. Inclusion and exclusion over
// four intervals, the ends of I moved in by less than every gap between the
// ends of I and those of the sectors, isolates the variables whose sector is
// I; the rear reference, regrouped by the value of the sector, is the sum
// over I of those logarithms times the width of the origin with the rear
// points of I.
var ConeReindexRearReference = coneReindexRearReferenceThm{family.Add(registry.ProofEntry{
	Name: "ConeReindexRearReference",
	Key:  "prop_dd388cfcadb38944",
	Build: family.Sections(Statement{
		Binders: "∀C D:cone_context(A). ∀σ:((num → num) → num → num). ∀r:real.",
		Hypotheses: []string{
			"∀i:num. i < C.arity ⇒ finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅",
			"∀i:num. i < D.arity ⇒ finite(D.alphabet(i)) ∧ D.alphabet(i) ≠ ∅",
			"cone_triangular(C, D, σ)",
		},
		Conclusion: "cone_rear_reference(D, r) = cone_rear_reference(C, r)",
		Abbrev: Abbrev{
			{Name: "beyond", Text: "λX:cone_context(A). λJ:prod(real, real). " +
				"    {i:num | i < X.arity ∧ ¬sector_within(X.sector(i), J)}"},
			{Name: "logBeyond", Text: "λX:cone_context(A). λJ:prod(real, real). λi:num. " +
				"    COND(¬sector_within(X.sector(i), J), log(&card(X.alphabet(i))), &0)"},
			{Name: "logsBeyond", Text: "λX:cone_context(A). λJ:prod(real, real). " +
				"    Σ_{i<X.arity} «logBeyond»(X, J, i)"},
			{Name: "logsAt", Text: "λX:cone_context(A). λI:prod(real, real). " +
				"    Σ_{i<X.arity} COND(X.sector(i) = I, log(&card(X.alphabet(i))), &0)"},
			{Name: "sectorVariables", Text: "λX:cone_context(A). λI:prod(real, real). " +
				"    {j:num | j ∈ {i:num | i < X.arity} ∧ X.sector(j) = I}"},
			{Name: "rearWidth", Text: "λI:prod(real, real). λr:real. " +
				"    plane_width({λk:num. &0} ∪ sector_rear_points(I, r))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The assignments of X that agree with x within J: a letter of its
		// alphabet at each variable beyond J, and the value of x elsewhere.
		agreeing := ctx.Lemma(Statement{
			Binders:    "∀X:cone_context(A). ∀J:prod(real, real). ∀x y:(num → num).",
			Hypotheses: []string{"x ∈ cone_assignments(X)"},
			Conclusion: "y ∈ indexed_functions(«beyond»(X, J), x, X.alphabet) ⇔ " +
				"y ∈ cone_assignments(X) ∧ (∀i:num. i < X.arity ∧ sector_within(X.sector(i), J) ⇒ y(i) = x(i))",
		}, func(
			a *Argument,
			X *Expr[ConeContext[A]],
			J *Expr[Prod[Real, Real]],
			x, y *Arrow[Nat, Nat],
			assignment Fact,
		) {
			letters := a.Simplified(
				assignment,
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef))
			a.Do(Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)))
			a.Iff()
			a.Forward(
				"a letter beyond J and the value of x elsewhere, "+
					"which below the arity is a letter and past it is 0",
				func(b *Argument, fixed Fact) {
					b.Show(
						"so y is an assignment agreeing with x within J",
						By(letters, fixed))
				})
			a.Backward(
				"an assignment agreeing with x within J has the values of x within J and past the arity",
				func(b *Argument, agrees Fact) {
					b.Show(
						"so y is a letter beyond J and x elsewhere",
						By(letters, agrees))
				})
		})
		// σ carries the assignments of D fixed within J one-to-one onto those of
		// C fixed within J at the image, so the free letters beyond J are as
		// many on both sides.
		sameCount := ctx.Lemma(Statement{
			Binders: "∀C D:cone_context(A). ∀σ:((num → num) → num → num). ∀J:prod(real, real).",
			Hypotheses: []string{
				"∀i:num. i < C.arity ⇒ finite(C.alphabet(i))",
				"∀i:num. i < D.arity ⇒ finite(D.alphabet(i)) ∧ D.alphabet(i) ≠ ∅",
				"cone_triangular(C, D, σ)",
			},
			Conclusion: "Π_{i∈«beyond»(D, J)} card(D.alphabet(i)) = Π_{i∈«beyond»(C, J)} card(C.alphabet(i))",
		}, func(
			a *Argument,
			C, D *Expr[ConeContext[A]],
			σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
			J *Expr[Prod[Real, Real]],
			finiteC, alphabetsD, triangular Fact,
		) {
			into := ConeTriangularInto.Read(triangular)
			onto := ConeTriangularOnto.Read(triangular)
			agreement := ConeTriangularAgreement.Read(triangular)
			letters := a.Have(
				"every alphabet of D has a letter",
				"∀i:num. i ∈ {j:num | j < D.arity} ⇒ ∃u:num. u ∈ D.alphabet(i)",
				By(alphabetsD, set_basic.MemberNotEmpty))
			x, assignment := a.ObtainAs[Fun[Nat, Nat]](
				"so D has an assignment x",
				"∃x:(num → num). x ∈ cone_assignments(D)",
				By(
					letters,
					cone_context.ConeAssignmentsDef.At(D),
					indexed_functions.IndexedChoice.At(
						a.TermAs[Set[Nat]]("{j:num | j < D.arity}"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
						a.TermAs[Fun2[Nat, Nat, Bool]]("D.alphabet"),
						a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λu:num. ⊤"))))
			σx := a.TermAs[Fun[Nat, Nat]]("σ(x)")
			image := a.Have(
				"σ carries the assignments of D agreeing with x within J onto those of C agreeing with σ(x)",
				"image(σ, indexed_functions(«beyond»(D, J), x, D.alphabet)) = "+
					"indexed_functions(«beyond»(C, J), σ(x), C.alphabet)",
				Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					b.Iff()
					b.Forward(
						"the image of an assignment of D agreeing with x is one of C agreeing with σ(x)",
						func(c *Argument, preimage Fact) {
							z, imageOfZ := c.UnpackAs[Fun[Nat, Nat]](preimage, "z")
							fixedZ := c.Have(
								"z is an assignment of D agreeing with x within J",
								"z ∈ cone_assignments(D) ∧ (∀i:num. i < D.arity ∧ sector_within(D.sector(i), J) ⇒ z(i) = x(i))",
								By(imageOfZ, assignment, At(ctx.AtTypeVars(agreeing, TypeBinder.BindA[A]()), D, J, x, z)))
							c.Show(
								"so σ(z) is an assignment of C agreeing with σ(x) within J",
								By(
									imageOfZ,
									fixedZ,
									assignment,
									into.At(x),
									into.At(z),
									agreement.At(J, z, x),
									At(
										ctx.AtTypeVars(agreeing, TypeBinder.BindA[A]()),
										C,
										J,
										σx,
										c.TermAs[Fun[Nat, Nat]]("σ(z)"))))
						})
					b.Backward(
						"an assignment of C agreeing with σ(x) within J is the image of one of D agreeing with x",
						func(c *Argument, fixedImage Fact) {
							fixedY := c.Have(
								"y is an assignment of C agreeing with σ(x) within J",
								"y ∈ cone_assignments(C) ∧ (∀i:num. i < C.arity ∧ sector_within(C.sector(i), J) ⇒ y(i) = σ(x)(i))",
								By(
									fixedImage,
									assignment,
									into.At(x),
									At(ctx.AtTypeVars(agreeing, TypeBinder.BindA[A]()), C, J, σx, y)))
							w, preimage := c.ObtainAs[Fun[Nat, Nat]](
								"σ is onto the assignments of C, so y is σ(w) for an assignment w of D",
								"∃w:(num → num). w ∈ cone_assignments(D) ∧ σ(w) = y",
								By(onto.At(y), fixedY))
							c.Take(w)
							c.Show(
								"and w agrees with x within J, as σ(w) does with σ(x)",
								By(
									preimage,
									fixedY,
									assignment,
									agreement.At(J, w, x),
									At(ctx.AtTypeVars(agreeing, TypeBinder.BindA[A]()), D, J, x, w)))
						})
				}))
			fibreD := a.TermAs[Set[Fun[Nat, Nat]]]("indexed_functions(«beyond»(D, J), x, D.alphabet)")
			inside := a.Have(
				"the indexed functions beyond J with default x are assignments of D",
				"indexed_functions(«beyond»(D, J), x, D.alphabet) ⊆ cone_assignments(D)",
				By(assignment, set_basic.SubsetDef, At(ctx.AtTypeVars(agreeing, TypeBinder.BindA[A]()), D, J, x)))
			beyondD := a.TermAs[Set[Nat]]("«beyond»(D, J)")
			beyondC := a.TermAs[Set[Nat]]("«beyond»(C, J)")
			productD := a.TermAs[Nat]("Π_{i∈«beyond»(D, J)} card(D.alphabet(i))")
			sizeD := a.Have(
				"as many as the product of the alphabet sizes of D beyond J",
				"has_size(indexed_functions(«beyond»(D, J), x, D.alphabet), "+
					"    Π_{i∈«beyond»(D, J)} card(D.alphabet(i)))",
				By(
					alphabetsD,
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("D.arity")),
					finite_set.FiniteRestrict.At(
						a.TermAs[Set[Nat]]("{i:num | i < D.arity}"),
						a.TermAs[Set[Nat]]("λi:num. ¬sector_within(D.sector(i), J)")),
					nat_product.HasSizeIndexedFunctions.At(beyondD, x, a.TermAs[Fun2[Nat, Nat, Bool]]("D.alphabet"))))
			sizeC := a.Have(
				"and those of C as many as the product of the alphabet sizes of C beyond J",
				"has_size(indexed_functions(«beyond»(C, J), σ(x), C.alphabet), "+
					"    Π_{i∈«beyond»(C, J)} card(C.alphabet(i)))",
				By(
					finiteC,
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("C.arity")),
					finite_set.FiniteRestrict.At(
						a.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
						a.TermAs[Set[Nat]]("λi:num. ¬sector_within(C.sector(i), J)")),
					nat_product.HasSizeIndexedFunctions.At(beyondC, σx, a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"))))
			a.Show(
				"σ is one-to-one on the assignments of D, so the two products are one size",
				By(
					image,
					sizeC,
					sizeD,
					inside,
					triangular,
					At(ConeTriangularInjective, C, D, σ),
					functions.InjectiveOnSubset.At(σ, fibreD, a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)")),
					cardinality.HasSizeImageInj.At(σ, fibreD, productD),
					cardinality.CardOfSized))
		})
		// The logarithms of the sizes of finite nonempty sets add up to the
		// logarithm of the product of the sizes.
		logSizes := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀P:(num → bool). ∀X:(num → set(A)).",
			Hypotheses: []string{"∀i:num. i < n ⇒ finite(X(i)) ∧ X(i) ≠ ∅"},
			Conclusion: "Σ_{i<n} COND(P(i), log(&card(X(i))), &0) = " +
				"log(&(Π_{i∈{i:num | i < n ∧ P(i)}} card(X(i))))",
		}, func(a *Argument, n *Expr[Nat], P *Arrow[Nat, Bool], X *Arrow[Nat, Set[A]], sets Fact) {
			positive := a.Have(
				"each of the sizes is positive",
				"∀i:num. i ∈ {i:num | i < n ∧ P(i)} ⇒ &0 < &card(X(i))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					selected := b.Assume()
					b.Show(
						"a finite set with a member has a size other than 0",
						ByArith(
							sets,
							selected,
							cardinality.CardEqZero.At(b.TermAs[Set[A]]("X(i)")),
							real_order_ring.OfNumLessThan.At(b.TermAs[Nat]("0"), b.TermAs[Nat]("card(X(i))"))))
				}))
			below := a.TermAs[Set[Nat]]("{i:num | i < n}")
			selected := a.TermAs[Set[Nat]]("{i:num | i < n ∧ P(i)}")
			a.Show(
				"the sum over the selected variables is the logarithm of the product of their sizes",
				By(
					positive,
					num_segment.FiniteBelowStrict.At(n),
					finite_set.FiniteRestrict.At(below, P),
					real_sum.Restrict.At(below, P, a.TermAs[Fun[Nat, Real]]("λi:num. log(&card(X(i)))")),
					real_product.RealOfNatProduct.At(selected, a.TermAs[Fun[Nat, Nat]]("λi:num. card(X(i))")),
					real_exp_log.LogProduct.At(selected, a.TermAs[Fun[Nat, Real]]("λi:num. &card(X(i))"))))
		})
		// Finitely many sectors leave a gap ε at the ends of I: no left end of a
		// sector lies less than ε to the right of the left end of I, and no
		// right end less than ε to the left of its right end.
		gap := ctx.Lemma(Statement{
			Binders:    "∀S:set(prod(real, real)). ∀I:prod(real, real).",
			Hypotheses: []string{"finite(S)"},
			Conclusion: "∃ε:real. " +
				"    &0 < ε ∧ " +
				"    (∀J:prod(real, real). " +
				"        J ∈ S ⇒ " +
				"        (fst(I) < fst(J) ⇒ fst(I) + ε ≤ fst(J)) ∧ (snd(J) < snd(I) ⇒ snd(J) ≤ snd(I) - ε))",
		}, func(a *Argument, S *Expr[Set[Prod[Real, Real]]], I *Expr[Prod[Real, Real]], finiteS Fact) {
			a.Do(ByInduction(
				finite_set.FiniteInduct.Inst[Prod[Real, Real]](),
				finiteS,
				Case(
					"with no sector any positive ε will do",
					Witness(a.TermAs[Real]("&1")),
					ByArith(set_basic.NotInEmpty)),
				Case(
					"a new sector L bounds ε by the distances of its ends from those of I, where they are positive",
					Derive(func(b *Argument) {
						b.FixAs[Prod[Real, Real]]("L")
						b.FixAs[Set[Prod[Real, Real]]]("T")
						_, gapT := b.UnpackAs[Real](b.Assume(), "δ")
						b.Take(b.TermAs[Real](
							"min(δ, " +
								"    min(COND(fst(I) < fst(L), fst(L) - fst(I), &1), COND(snd(L) < snd(I), snd(I) - snd(L), &1)))"))
						b.Show(
							"the smaller gap is positive and leaves room at L and at every sector of T",
							SplitConj(
								Case(
									"it is positive",
									ByArith(gapT)),
								Case(
									"it serves L and the sectors of T",
									Simp(Fwd(set_basic.ForallInInsert)),
									SplitConj(
										Case(
											"at L, by its distances",
											ByArith(gapT)),
										Case(
											"at a sector of T, being at most δ",
											ByArith(gapT))))))
					})),
			))
		})
		// Whether K is I, by inclusion and exclusion over I and I with one or
		// both ends moved in by ε, where no end of K lies less than ε inside
		// the matching end of I.
		indicator := ctx.Lemma(Statement{
			Binders: "∀J I:prod(real, real). ∀f ε:real.",
			Hypotheses: []string{
				"&0 < ε",
				"fst(I) < fst(J) ⇒ fst(I) + ε ≤ fst(J)",
				"snd(J) < snd(I) ⇒ snd(J) ≤ snd(I) - ε",
			},
			Conclusion: "COND(J = I, f, &0) = " +
				"COND(¬sector_within(J, (fst(I) + ε, snd(I))), f, &0) + " +
				"COND(¬sector_within(J, (fst(I), snd(I) - ε)), f, &0) - " +
				"COND(¬sector_within(J, I), f, &0) - " +
				"COND(¬sector_within(J, (fst(I) + ε, snd(I) - ε)), f, &0)",
		}, func(a *Argument, J, I *Expr[Prod[Real, Real]], f, ε *Expr[Real], positive, left, right Fact) {
			ends := a.Have(
				"J is I exactly when the two have the same ends",
				"J = I ⇔ fst(J) = fst(I) ∧ snd(J) = snd(I)",
				By(Normalized, pairs.PairEta.At(J), pairs.PairEta.At(I), pairs.PairEq))
			a.Show(
				"by the ends of J against those of I and of the intervals moved in by ε",
				ends.Rw(),
				Simp(Fwd(plane_sector.SectorWithinDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				ByArith(positive, left, right))
		})
		// Inclusion and exclusion over the four intervals isolates the
		// variables whose sector is I.
		exactSum := ctx.Lemma(Statement{
			Binders: "∀X:cone_context(A). ∀I:prod(real, real). ∀ε:real.",
			Hypotheses: []string{
				"&0 < ε",
				"∀i:num. " +
					"    i < X.arity ⇒ " +
					"    (fst(I) < fst(X.sector(i)) ⇒ fst(I) + ε ≤ fst(X.sector(i))) ∧ " +
					"    (snd(X.sector(i)) < snd(I) ⇒ snd(X.sector(i)) ≤ snd(I) - ε)",
			},
			Conclusion: "«logsAt»(X, I) = " +
				"«logsBeyond»(X, (fst(I) + ε, snd(I))) + " +
				"«logsBeyond»(X, (fst(I), snd(I) - ε)) - " +
				"«logsBeyond»(X, I) - " +
				"«logsBeyond»(X, (fst(I) + ε, snd(I) - ε))",
		}, func(
			a *Argument,
			X *Expr[ConeContext[A]],
			I *Expr[Prod[Real, Real]],
			ε *Expr[Real],
			positive, gaps Fact,
		) {
			termwise := a.Have(
				"variable by variable, the four sums count the logarithm once exactly when the sector is I",
				"«logsAt»(X, I) = "+
					"Σ_{i<X.arity} («logBeyond»(X, (fst(I) + ε, snd(I)), i) + «logBeyond»(X, (fst(I), snd(I) - ε), i) - «logBeyond»(X, I, i) - «logBeyond»(X, (fst(I) + ε, snd(I) - ε), i))",
				By(
					positive,
					gaps,
					At(real_sum.Congruence.Inst[Nat](), a.TermAs[Set[Nat]]("{i:num | i < X.arity}")),
					indicator))
			a.Show(
				"and the sum of the four is the sum of the four sums",
				termwise.Rw(),
				Simp(Fwd(num_segment.FiniteBelowStrict), Fwd(real_sum.Sub), Rev(real_sum.Add)),
				Refl())
		})
		// The rear reference regrouped by the value of the sector: the sum over
		// the sectors I of the logarithms of the alphabet sizes of the
		// variables of sector I, times the width of the origin with the rear
		// points of I. The sum runs over every pair of reals, 𝕌 at the type of
		// a sector; only the finitely many sectors of the variables carry a
		// term that is not zero.
		bySector := ctx.Lemma(
			"∀X:cone_context(A). ∀r:real. "+
				"    cone_rear_reference(X, r) = Σ_{I∈𝕌⟨A:prod(real, real)⟩} «logsAt»(X, I) * «rearWidth»(I, r)",
			func(a *Argument, X *Expr[ConeContext[A]], r *Expr[Real]) {
				below := a.TermAs[Set[Nat]]("{i:num | i < X.arity}")
				universe := a.TermAs[Set[Prod[Real, Real]]]("𝕌")
				regrouped := a.Have(
					"the sum over the variables, regrouped by the value of the sector",
					"cone_rear_reference(X, r) = "+
						"Σ_{I∈𝕌⟨A:prod(real, real)⟩} Σ_{x∈«sectorVariables»(X, I)} log(&card(X.alphabet(x))) * "+
						"«rearWidth»(X.sector(x), r)",
					By(
						cone_value.ConeRearReferenceDef.At(X, r),
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("X.arity")),
						set_order.SubsetUniv.At(a.TermAs[Set[Prod[Real, Real]]]("image(X.sector, {i:num | i < X.arity})")),
						real_sum.Regroup.At(
							below,
							a.TermAs[Fun[Nat, Prod[Real, Real]]]("X.sector"),
							a.TermAs[Fun[Nat, Real]](
								"λi:num. log(&card(X.alphabet(i))) * «rearWidth»(X.sector(i), r)"),
							universe)))
				eachSector := a.Have(
					"the variables of sector I carry the width of I",
					"∀I:prod(real, real). "+
						"    Σ_{x∈«sectorVariables»(X, I)} log(&card(X.alphabet(x))) * «rearWidth»(X.sector(x), r) = "+
						"    «logsAt»(X, I) * «rearWidth»(I, r)",
					Derive(func(b *Argument) {
						b.FixAs[Prod[Real, Real]]("I")
						fibre := b.TermAs[Set[Nat]]("«sectorVariables»(X, I)")
						logs := b.TermAs[Fun[Nat, Real]]("λx:num. log(&card(X.alphabet(x)))")
						atI := b.Have(
							"a variable of sector I has the width of I",
							Statement{
								Binders:    "∀x:num.",
								Hypotheses: []string{"x ∈ «sectorVariables»(X, I)"},
								Conclusion: "log(&card(X.alphabet(x))) * «rearWidth»(X.sector(x), r) = " +
									"log(&card(X.alphabet(x))) * «rearWidth»(I, r)",
							},
							Derive(func(c *Argument) {
								c.FixAs[Nat]("x")
								c.Show(
									"its sector is I",
									By(Normalized, c.Assume()))
							}))
						factor := b.Have(
							"so the width of I is a factor of every term",
							"Σ_{x∈«sectorVariables»(X, I)} log(&card(X.alphabet(x))) * «rearWidth»(X.sector(x), r) = "+
								"Σ_{x∈«sectorVariables»(X, I)} log(&card(X.alphabet(x))) * «rearWidth»(I, r)",
							By(atI, At(real_sum.Congruence.Inst[Nat](), fibre)))
						b.Show(
							"which comes out of the sum over the variables of sector I",
							By(
								factor,
								real_sum.ScalarRight.At(
									b.TermAs[Real]("«rearWidth»(I, r)"),
									logs,
									fibre),
								real_sum.Restrict.At(below, b.TermAs[Set[Nat]]("λx:num. X.sector(x) = I"), logs)))
					}))
				a.Show(
					"the two regroupings agree sector by sector",
					By(eachSector, regrouped, At(real_sum.CongruenceEverywhere.Inst[Prod[Real, Real]](), universe)))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			C, D *Expr[ConeContext[A]],
			σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
			r *Expr[Real],
			alphabetsC, alphabetsD, triangular Fact,
		) {
			beyond := a.Have(
				"beyond every interval the two contexts have the same sum of the logarithms of the alphabet sizes",
				"∀J:prod(real, real). «logsBeyond»(D, J) = «logsBeyond»(C, J)",
				Derive(func(b *Argument) {
					J := b.FixAs[Prod[Real, Real]]("J")
					b.Show(
						"each is the logarithm of the product of the sizes beyond J, and the two products agree",
						By(
							alphabetsC,
							alphabetsD,
							triangular,
							At(
								ctx.AtTypeVars(logSizes, TypeBinder.BindA[Nat]()),
								b.TermAs[Nat]("D.arity"),
								b.TermAs[Set[Nat]]("λi:num. ¬sector_within(D.sector(i), J)"),
								b.TermAs[Fun2[Nat, Nat, Bool]]("D.alphabet")),
							At(
								ctx.AtTypeVars(logSizes, TypeBinder.BindA[Nat]()),
								b.TermAs[Nat]("C.arity"),
								b.TermAs[Set[Nat]]("λi:num. ¬sector_within(C.sector(i), J)"),
								b.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet")),
							At(ctx.AtTypeVars(sameCount, TypeBinder.BindA[A]()), C, D, σ, J)))
				}))
			exact := a.Have(
				"and the same sum of the logarithms over the variables of every sector",
				"∀I:prod(real, real). «logsAt»(D, I) = «logsAt»(C, I)",
				Derive(func(b *Argument) {
					I := b.FixAs[Prod[Real, Real]]("I")
					sectors := b.TermAs[Set[Prod[Real, Real]]](
						"image(C.sector, {i:num | i < C.arity}) ∪ image(D.sector, {i:num | i < D.arity})")
					finitelyMany := b.Have(
						"the two contexts have finitely many sectors",
						"finite(image(C.sector, {i:num | i < C.arity}) ∪ image(D.sector, {i:num | i < D.arity}))",
						By(finite_set.FiniteUnionImp, finite_set.FiniteImage, num_segment.FiniteBelowStrict))
					// They leave a gap ε at the ends of I.
					ε, gaps := b.UnpackAs[Real](GroupPremises(finitelyMany, At(gap, sectors, I)), "ε")
					gapsD := b.Have(
						"in particular at the sectors of D",
						"&0 < ε ∧ "+
							"(∀i:num. "+
							"    i < D.arity ⇒ "+
							"    (fst(I) < fst(D.sector(i)) ⇒ fst(I) + ε ≤ fst(D.sector(i))) ∧ "+
							"    (snd(D.sector(i)) < snd(I) ⇒ snd(D.sector(i)) ≤ snd(I) - ε))",
						By(
							gaps,
							At(
								set_image.FunInImage.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Prod[Real, Real]]()),
								b.TermAs[Fun[Nat, Prod[Real, Real]]]("D.sector"),
								b.TermAs[Set[Nat]]("{i:num | i < D.arity}")),
							set_basic.InUnion))
					gapsC := b.Have(
						"and at those of C",
						"&0 < ε ∧ "+
							"(∀i:num. "+
							"    i < C.arity ⇒ "+
							"    (fst(I) < fst(C.sector(i)) ⇒ fst(I) + ε ≤ fst(C.sector(i))) ∧ "+
							"    (snd(C.sector(i)) < snd(I) ⇒ snd(C.sector(i)) ≤ snd(I) - ε))",
						By(
							gaps,
							At(
								set_image.FunInImage.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Prod[Real, Real]]()),
								b.TermAs[Fun[Nat, Prod[Real, Real]]]("C.sector"),
								b.TermAs[Set[Nat]]("{i:num | i < C.arity}")),
							set_basic.InUnion))
					left := b.TermAs[Prod[Real, Real]]("(fst(I) + ε, snd(I))")
					right := b.TermAs[Prod[Real, Real]]("(fst(I), snd(I) - ε)")
					both := b.TermAs[Prod[Real, Real]]("(fst(I) + ε, snd(I) - ε)")
					b.Show(
						"by inclusion and exclusion over the four intervals, alike in the two contexts",
						ByArith(
							gapsC,
							gapsD,
							beyond.At(left),
							beyond.At(right),
							beyond.At(I),
							beyond.At(both),
							At(ctx.AtTypeVars(exactSum, TypeBinder.BindA[A]()), D, I, ε),
							At(ctx.AtTypeVars(exactSum, TypeBinder.BindA[A]()), C, I, ε)))
				}))
			a.Show(
				"so the two rear references, regrouped by the value of the sector, agree",
				By(
					exact,
					At(ctx.AtTypeVars(bySector, TypeBinder.BindA[A]()), D, r),
					At(ctx.AtTypeVars(bySector, TypeBinder.BindA[A]()), C, r),
					At(real_sum.CongruenceEverywhere.Inst[Prod[Real, Real]](), a.TermAs[Set[Prod[Real, Real]]]("𝕌"))))
		})
	}),
})}
