package finite_spectral_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/registry"
)

// ZeroDistanceQuotient — over a field, a spectral point F on a finite set of sites J and a positive
// scale a give spectral prices K on the image Y of J under a map j: the price distance between j(x)
// and j(y) is the base-2 logarithm of the spectral value of the binary wire between x and y, divided
// by a, and a nonzero tensor placed at the images under j of its indices' sites has price the base-2
// logarithm of its spectral value at the original placement, divided by a. Sites joined by a wire of
// value one lie at distance zero and go to one point: the proof chooses a representative in each
// class, moves every index to its representative along such wires, and pulls F back along the
// relabelling of the representatives.
var ZeroDistanceQuotient = zeroDistanceQuotientThm{family.Add(registry.ProofEntry{
	Name: "ZeroDistanceQuotient",
	Key:  "prop_16af6a0c96a52f8f",
	Reading: "Identifying sites at zero wire distance and rescaling by a positive " +
		"factor a gives spectral prices on the quotient: the price distance makes the " +
		"quotient a metric space, and each finite part with two points carries a spectral " +
		"point equal, at every nonzero tensor on the part, to 2 raised to its price over " +
		"the part's diversity. Placement prices in natural units equal log F divided by a.",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀F:(site_tensor(A, B) → real). ∀a:real.",
		Hypotheses: []string{
			"∃D:field_on(A). R = field_ring(D)",
			"finite(J)",
			"asymptotic_spectrum(R, J, F)",
			"&0 < a",
		},
		Conclusion: "∃Y:set(num → real). ∃K:(site_tensor(A, num → real) → real). ∃j:(B → num → real). " +
			"    spectral_prices(R, Y, K) ∧ " +
			"    Y = image(j, J) ∧ " +
			"    (∀x y:B. " +
			"        x ∈ J ∧ y ∈ J ⇒ " +
			"        price_distance(R, K, j(x), j(y)) = log(«wire value»(x, y)) / (a * log(&2))) ∧ " +
			"    (∀I:set(num). ∀T:site_tensor(A, num). ∀x:(num → B). " +
			"        site_tensor_on(R, I, T) ∧ site_nonzero(R, T) ∧ (∀i:num. i ∈ I ⇒ x(i) ∈ J) ⇒ " +
			"        K(site_group(R, T, λi:num. j(x(i)))) * log(&2) = log(F(site_group(R, T, x))) / a)",
		Abbrev: Abbrev{
			{Name: "wire value", Text: "λx y:B. F(site_diagonal(R, {x, y}, number_labels(2)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		logTwoPositive := ctx.Lemma(
			"&0 < log(&2)",
			func(a *Argument) {
				a.Show(
					"two exceeds one, so its logarithm is positive",
					By(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
			})

		binaryDiagonals := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀F:(site_tensor(A, B) → real).",
			Hypotheses: []string{
				"∃D:field_on(A). R = field_ring(D)",
				"finite(J)",
				"asymptotic_spectrum(R, J, F)",
			},
			Conclusion: "(∀S:set(B). S ⊆ J ∧ J ≠ ∅ ⇒ &1 ≤ F(site_diagonal(R, S, number_labels(2)))) ∧ " +
				"(∀x:B. x ∈ J ⇒ F(site_diagonal(R, {x}, number_labels(2))) = &1)",
		}, func(
			b *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real],
			fieldRing, finiteJ, spectrum Fact,
		) {
			r := b.TermAs[RingOps[A]]("R")
			L := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
			card := site_tensor.NumberLabelsCard.At(b.TermAs[Nat]("2"))
			binary := b.Have(
				"the binary label set is finite and nonempty",
				"finite(number_labels(2)) ∧ number_labels(2) ≠ ∅",
				ByArith(card, cardinality.CardEqZero.At(L)))
			lower := b.Have(
				"the spectrum assigns value at least one to each binary diagonal on J",
				"∀S:set(B). S ⊆ J ∧ J ≠ ∅ ⇒ &1 ≤ F(site_diagonal(R, S, number_labels(2)))",
				Derive(func(d *Argument) {
					S := d.FixAs[Set[B]]("S")
					sites := d.Assume()
					T := d.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(2))")
					d.Show(
						"every nonzero tensor has value at least one",
						By(
							R,
							fieldRing,
							finiteJ,
							spectrum,
							binary,
							sites,
							asymptotic_spectrum.SpectralOneNotZero.At(r, J, F),
							site_tensor.DiagonalOn.At(r, J, S, L),
							site_tensor.DiagonalNonzero.At(r, S, L),
							SpectralNonzeroAtLeastOne.At(r, J, F, T)))
				}))
			b.Show(
				"binary diagonals on J have value at least one, and singleton diagonals value one",
				SplitConj(
					Case(
						"binary diagonals have value at least one",
						By(lower)),
					Case(
						"the singleton has value one",
						Derive(func(d *Argument) {
							x := d.FixAs[B]("x")
							member := d.Assume()
							X := d.TermAs[Set[B]]("{x}")
							T := d.TermAs[SiteTensor[A, B]]("site_diagonal(R, {x}, number_labels(2))")
							U := d.TermAs[SiteTensor[A, B]]("site_unit(R)")
							sites := d.Have(
								"the singleton is contained in J",
								"{x} ⊆ J ∧ J ≠ ∅",
								BySets(member))
							upper := d.Have(
								"the singleton is a restriction of the unit",
								"F(site_diagonal(R, {x}, number_labels(2))) ≤ &1",
								By(
									R,
									finiteJ,
									spectrum,
									sites,
									card,
									OneSiteDiagonalRestricts.At(r, x, L),
									site_tensor.RestrictionMono.At(r, X, J, T, U),
									asymptotic_spectrum.SpectralMonotone.At(r, J, F, T, U),
									asymptotic_spectrum.SpectralUnit.At(r, J, F)))
							d.Show(
								"use both bounds",
								ByArith(sites, upper, lower.At(X)))
						}))))
		})

		positiveWidth := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀F:(site_tensor(A, B) → real). ∀p q:B. ∀w:real.",
			Hypotheses: []string{
				"∃D:field_on(A). R = field_ring(D)",
				"finite(J)",
				"S ⊆ J",
				"asymptotic_spectrum(R, J, F)",
				"p ∈ S",
				"q ∈ S",
				"«wire value»(p, q) ≠ &1",
				"w = log(F(site_diagonal(R, S, number_labels(2)))) / log(&2)",
			},
			Conclusion: "&0 < w",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J, S *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real],
			p, q *Expr[B],
			w *Expr[Real],
			fieldRing, finiteJ, subset, spectrum, first, second, distinct, widthDef Fact,
		) {
			r := a.TermAs[RingOps[A]]("R")
			labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
			pair := a.TermAs[Set[B]]("{p, q}")
			wire := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, {p, q}, number_labels(2))")
			diagonalValue := a.TermAs[Real]("F(site_diagonal(R, S, number_labels(2)))")
			supports := a.Have(
				"the witness sites are in S, so S and J are nonempty",
				"{p, q} ⊆ S ∧ S ≠ ∅ ∧ J ≠ ∅",
				BySets(first, second, subset))
			binaryValue := a.Have(
				"the spectral value of the binary diagonal on S is at least one",
				"&1 ≤ F(site_diagonal(R, S, number_labels(2)))",
				By(R, fieldRing, finiteJ, spectrum, subset, supports, At(binaryDiagonals, r, J, F)))
			nonnegative := a.Have(
				"the binary width is nonnegative",
				"&0 ≤ w",
				ByArith(binaryValue, widthDef, logTwoPositive, real_exp_log.LogNonneg.At(diagonalValue)))
			binaryLabels := a.Have(
				"the binary label set is finite and nonempty",
				"finite(number_labels(2)) ∧ number_labels(2) ≠ ∅",
				ByArith(site_tensor.NumberLabelsCard.At(a.TermAs[Nat]("2")), cardinality.CardEqZero.At(labels)))
			nontrivial := a.Have(
				"the scalar unit has nonzero coefficient",
				"R.one ≠ R.zero",
				By(R, finiteJ, spectrum, asymptotic_spectrum.SpectralOneNotZero.At(r, J, F)))
			onSubset := a.Have(
				"the witness pair gives a nonzero tensor on S",
				"site_tensor_on(R, S, site_diagonal(R, {p, q}, number_labels(2))) ∧ "+
					"site_nonzero(R, site_diagonal(R, {p, q}, number_labels(2)))",
				By(
					R,
					finiteJ,
					subset,
					supports,
					binaryLabels,
					nontrivial,
					site_tensor.DiagonalOn.At(r, S, pair, labels),
					site_tensor.DiagonalNonzero.At(r, pair, labels),
					finite_set.FiniteSubset.At(S, J)))
			zeroWidth := a.Have(
				"at zero width the soft sum law forces the witness wire to have value one",
				"w = &0 ⇒ «wire value»(p, q) = &1",
				By(
					fieldRing,
					finiteJ,
					subset,
					spectrum,
					widthDef,
					supports,
					onSubset,
					SoftDirectSum.At(r, J, F, S, wire, wire, w)))
			a.Show(
				"the witness wire has value different from one, so the width is positive",
				ByArith(nonnegative, distinct, zeroWidth))
		})

		wireClasses := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀F:(site_tensor(A, B) → real).",
			Hypotheses: []string{
				"∃D:field_on(A). R = field_ring(D)",
				"finite(J)",
				"asymptotic_spectrum(R, J, F)",
			},
			Conclusion: "equivalence_on(J, λx y:B. «wire value»(x, y) = &1) ∧ " +
				"(∀x y z:B. " +
				"    x ∈ J ∧ y ∈ J ∧ z ∈ J ∧ «wire value»(x, y) = &1 ⇒ «wire value»(x, z) = «wire value»(y, z))",
		}, func(
			b *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real],
			fieldRing, finiteJ, spectrum Fact,
		) {
			r := b.TermAs[RingOps[A]]("R")
			diagonals := b.Conjuncts(
				GroupPremises(R, fieldRing, finiteJ, spectrum, At(binaryDiagonals, r, J, F)),
				"binary diagonals have value at least one",
				"singleton diagonals have value one")
			singletons := diagonals[1]
			endpoints := b.Have(
				"a pair of sites is unordered",
				"∀x y:B. {x, y} = {y, x}",
				Derive(func(d *Argument) {
					d.FixAs[B]("x")
					d.FixAs[B]("y")
					d.Show(
						"the pair is unordered",
						BySets())
				}))
			equal := b.Have(
				"a wire of value one preserves either endpoint's wire value to a third site",
				Statement{
					Binders: "∀x y z:B.",
					Hypotheses: []string{
						"x ∈ J",
						"y ∈ J",
						"z ∈ J",
						"«wire value»(x, y) = &1",
					},
					Conclusion: "«wire value»(x, z) = «wire value»(y, z)",
				},
				Derive(func(d *Argument) {
					x, y, z := d.FixAs[B]("x"), d.FixAs[B]("y"), d.FixAs[B]("z")
					sites := d.Assume()
					d.Show(
						"apply the wire triangle in both directions",
						ByArith(
							R,
							finiteJ,
							spectrum,
							sites,
							endpoints.At(x, y),
							SpectralWireTriangle.At(r, J, F, x, y, z),
							SpectralWireTriangle.At(r, J, F, y, x, z)))
				}))
			b.Show(
				"value-one wires form an equivalence relation",
				SplitConj(
					Case(
						"the relation is reflexive, symmetric, and transitive",
						Unfold(equivalence.EquivalenceOn),
						SplitConjAll(
							Case(
								"the repeated endpoint is a singleton",
								Derive(func(d *Argument) {
									x := d.FixAs[B]("x")
									inJ := d.Assume()
									pair := d.Have(
										"the repeated endpoint gives a singleton",
										"{x, x} = {x}",
										BySets())
									d.Show(
										"the singleton wire has value one",
										By(Normalized, inJ, pair, singletons.At(x)))
								})),
							Case(
								"exchanging endpoints preserves the value",
								Derive(func(d *Argument) {
									x, y := d.FixAs[B]("x"), d.FixAs[B]("y")
									hyp := d.Assume()
									d.Show(
										"both wires have the same support",
										By(Normalized, hyp, endpoints.At(x, y)))
								})),
							Case(
								"a second value-one wire has the same value after the first move",
								Derive(func(d *Argument) {
									x, y, z := d.FixAs[B]("x"), d.FixAs[B]("y"), d.FixAs[B]("z")
									hyp := d.Assume()
									d.Show(
										"the terminal wire also has value one",
										By(hyp, equal.At(x, y, z)))
								})))),
					Case(
						"wire values descend in the first endpoint",
						By(equal))))
		})

		coordinates := ctx.Lemma(Statement{
			Binders:    "∀J:set(B). ∀E:(B → B → bool).",
			Hypotheses: []string{"finite(J)", "equivalence_on(J, E)"},
			Conclusion: "∃j:(B → num → real). " +
				"    (∀x y:B. x ∈ J ∧ y ∈ J ⇒ (j(x) = j(y) ⇔ E(x, y))) ∧ " +
				"    (∀x:B. " +
				"        x ∈ J ⇒ " +
				"        inverse_on(J, j, j(x)) ∈ J ∧ " +
				"        j(inverse_on(J, j, j(x))) = j(x) ∧ " +
				"        E(x, inverse_on(J, j, j(x))))",
		}, func(b *Argument, J *Expr[Set[B]], E *Arrow2[B, B, Bool], finiteJ, isEquivalence Fact) {
			C, classDef := b.LetAs[Fun[B, Set[B]]]("C", "equivalence_class(relation_on(J, E))")
			classes := b.TermAs[Set[Set[B]]]("image(C, J)")
			n, numbered := b.ObtainAs[Fun[Set[B], Nat]](
				"enumerate the finitely many equivalence classes",
				"∃n:((B → bool) → num). injective_on(image(C, J), n)",
				By(
					Normalized,
					finiteJ,
					finite_set.FiniteImage.At(C, J),
					num_segment.FiniteNumberingFrom.At(classes, b.TermAs[Nat]("0"))))
			j, jDef := b.LetAs[Fun[B, Fun[Nat, Real]]]("j", "λx:B. λk:num. real_of_num(n(C(x)))")
			same := b.Have(
				"the constant real sequences agree exactly on equivalent sites",
				"∀x y:B. x ∈ J ∧ y ∈ J ⇒ (j(x) = j(y) ⇔ E(x, y))",
				Derive(func(d *Argument) {
					x, y := d.FixAs[B]("x"), d.FixAs[B]("y")
					sites := d.Assume()
					members := d.Have(
						"both classes lie in the enumeration",
						"C(x) ∈ image(C, J) ∧ C(y) ∈ image(C, J)",
						BySets(sites))
					codes := d.Have(
						"the constant sequences agree exactly when their codes agree",
						"j(x) = j(y) ⇔ n(C(x)) = n(C(y))",
						By(
							Normalized,
							jDef,
							real_construction.OfNumEq.At(d.TermAs[Nat]("n(C(x))"), d.TermAs[Nat]("n(C(y))"))))
					d.Show(
						"injectivity detects equality of classes",
						By(
							Normalized,
							isEquivalence,
							sites,
							classDef,
							numbered,
							members,
							codes,
							functions.InjectiveOnDef.At(classes, n),
							equivalence.ClassOnEqIff.At(J, E, x, y)))
				}))
			b.Take(j)
			b.Show(
				"inverting the quotient map selects equivalent sites",
				SplitConj(
					Case(
						"equality detects equivalence",
						By(same)),
					Case(
						"the selected preimage belongs to the original class",
						Derive(func(d *Argument) {
							x := d.FixAs[B]("x")
							inJ := d.Assume()
							jx := d.TermAs[Fun[Nat, Real]]("j(x)")
							selected := d.TermAs[B]("inverse_on(J, j, j(x))")
							inImage := d.Have(
								"the coordinate is in the image",
								"j(x) ∈ image(j, J)",
								BySets(inJ))
							d.Show(
								"the inverse maps back to the same coordinate",
								By(
									Normalized,
									inJ,
									inImage,
									same.At(x, selected),
									functions.InverseOnIn.At(J, j, jx),
									functions.InverseOnRight.At(J, j, jx)))
						}))))
		})

		normalizePrice := ctx.Lemma(Statement{
			Binders:    "∀v a w:real.",
			Hypotheses: []string{"&0 < v", "&0 < a", "&0 < w"},
			Conclusion: "real_rpow(v, &1 / w) = real_rpow(&2, log(v) / (a * log(&2)) / (w / a))",
		}, func(b *Argument, v, a, w *Expr[Real], positiveValue, positiveScale, positiveWidth Fact) {
			two := b.TermAs[Real]("&2")
			exponents := b.Have(
				"both exponents reduce to the logarithm divided by the width",
				"&1 / w * log(v) = log(v) / (a * log(&2)) / (w / a) * log(&2)",
				ByArith(logTwoPositive, positiveScale, positiveWidth))
			b.Show(
				"the two powers therefore agree",
				ByArith(
					exponents,
					logTwoPositive,
					positiveValue,
					positiveScale,
					positiveWidth,
					real_rpow.RpowExp.At(v, b.TermAs[Real]("&1 / w")),
					real_rpow.RpowExp.At(two, b.TermAs[Real]("log(v) / (a * log(&2)) / (w / a)"))))
		})

		// A distance on Y that reads the scaled logarithm of the wire between
		// representatives is a metric: it vanishes exactly at a wire of value one, and
		// the wire triangle becomes the triangle inequality.
		quotientMetric := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀F:(site_tensor(A, B) → real). " +
				"∀a:real. " +
				"∀Y:set(num → real). " +
				"∀K:(site_tensor(A, num → real) → real). " +
				"∀j:(B → num → real). " +
				"∀u:((num → real) → B).",
			Hypotheses: []string{
				"∃D:field_on(A). R = field_ring(D)",
				"finite(J)",
				"asymptotic_spectrum(R, J, F)",
				"&0 < a",
				"∀c:(num → real). c ∈ Y ⇒ u(c) ∈ J ∧ j(u(c)) = c",
				"∀x y:B. x ∈ J ∧ y ∈ J ⇒ (j(x) = j(y) ⇔ «wire value»(x, y) = &1)",
				"∀c d:(num → real). " +
					"    c ∈ Y ∧ d ∈ Y ⇒ price_distance(R, K, c, d) = log(«wire value»(u(c), u(d))) / (a * log(&2))",
			},
			Conclusion: "metric_space(Y, price_distance(R, K))",
		}, func(
			b *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real],
			a *Expr[Real],
			Y *Expr[Set[Fun[Nat, Real]]],
			K *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			j *Arrow[B, Fun[Nat, Real]],
			u *Arrow[Fun[Nat, Real], B],
			fieldRing, finiteJ, spectrum, scale, selected, same, representativeDistance Fact,
		) {
			ring := b.TermAs[RingOps[A]]("R")
			denominator := b.TermAs[Real]("a * log(&2)")
			positiveScale := b.Have(
				"the denominator of the metric is positive",
				"&0 < a * log(&2)",
				ByArith(scale, logTwoPositive))
			diagonals := b.Conjuncts(
				GroupPremises(R, fieldRing, finiteJ, spectrum, At(binaryDiagonals, ring, J, F)),
				"binary diagonals on J have value at least one",
				"singleton diagonals on J have value one")
			binary := diagonals[0]
			b.Show(
				"the quotient wire distance is a metric",
				Simp(Fwd(metric_space.MetricSpace)),
				SplitConjAll(
					Case(
						"zero distance detects equality of the quotient coordinates",
						Derive(func(d *Argument) {
							x, y := d.FixAs[Fun[Nat, Real]]("x"), d.FixAs[Fun[Nat, Real]]("y")
							inY := d.Assume()
							p, q := d.TermAs[B]("u(x)"), d.TermAs[B]("u(y)")
							sites := d.Have(
								"the representative pair lies in J and preserves its coordinates",
								"{u(x), u(y)} ⊆ J ∧ J ≠ ∅ ∧ j(u(x)) = x ∧ j(u(y)) = y",
								BySets(inY, selected.At(x), selected.At(y)))
							value := d.TermAs[Real]("«wire value»(u(x), u(y))")
							positive := d.Have(
								"the wire value is positive",
								"&0 < «wire value»(u(x), u(y))",
								ByArith(sites, binary.At(d.TermAs[Set[B]]("{u(x), u(y)}"))))
							logZero := d.Have(
								"the logarithm vanishes at a wire value of one",
								"log(«wire value»(u(x), u(y))) = &0 ⇔ «wire value»(u(x), u(y)) = &1",
								By(Normalized, positive, real_exp_log.ExpLog.At(value), real_exp_log.ExpZero, real_exp_log.LogOne))
							scaledZero := d.Have(
								"the scaled logarithm vanishes exactly at a value-one wire",
								"log(«wire value»(u(x), u(y))) / (a * log(&2)) = &0 ⇔ «wire value»(u(x), u(y)) = &1",
								By(
									logZero,
									positiveScale,
									real_ring.MulLeftZero.At(denominator),
									real_order_field.EqDivMulLeft.At(
										d.TermAs[Real]("&0"), d.TermAs[Real]("log(«wire value»(u(x), u(y)))"), denominator)))
							d.Show(
								"the wire vanishes exactly at equal quotient coordinates",
								By(
									inY,
									sites,
									selected.At(x),
									selected.At(y),
									scaledZero,
									same.At(p, q),
									representativeDistance.At(x, y)))
						})),
					Case(
						"symmetry is inherited from the unordered pair",
						Derive(func(d *Argument) {
							x, y := d.FixAs[Fun[Nat, Real]]("x"), d.FixAs[Fun[Nat, Real]]("y")
							inY := d.Assume()
							pair := d.Have(
								"exchange the two sites in the pair",
								"{u(x), u(y)} = {u(y), u(x)}",
								BySets())
							d.Show(
								"the symmetric wire has the same logarithm",
								By(inY, pair, representativeDistance.At(x, y), representativeDistance.At(y, x)))
						})),
					Case(
						"the multiplicative wire triangle becomes an additive triangle",
						Derive(func(d *Argument) {
							x, y, z := d.FixAs[Fun[Nat, Real]]("x"), d.FixAs[Fun[Nat, Real]]("y"), d.FixAs[Fun[Nat, Real]]("z")
							inY := d.Assume()
							p, q, r := d.TermAs[B]("u(x)"), d.TermAs[B]("u(y)"), d.TermAs[B]("u(z)")
							left, leftDef := d.LetAs[Real]("Lxy", "«wire value»(u(x), u(y))")
							right, rightDef := d.LetAs[Real]("Lyz", "«wire value»(u(y), u(z))")
							outer, outerDef := d.LetAs[Real]("Lxz", "«wire value»(u(x), u(z))")
							D, dDef := d.LetAs[Real]("D", "a * log(&2)")
							sites := d.Have(
								"all three representative sites are in J",
								"u(x) ∈ J ∧ u(y) ∈ J ∧ u(z) ∈ J",
								By(inY, selected.At(x), selected.At(y), selected.At(z)))
							wireSupports := d.Have(
								"the wire supports are contained in J",
								"{u(x), u(y)} ⊆ J ∧ {u(y), u(z)} ⊆ J ∧ {u(x), u(z)} ⊆ J ∧ J ≠ ∅",
								BySets(sites))
							bounds := d.Have(
								"the three wire values are positive and satisfy the wire triangle",
								"&0 < Lxy ∧ &0 < Lyz ∧ &0 < Lxz ∧ &0 < Lyz * Lxy ∧ Lxz ≤ Lyz * Lxy",
								ByArith(
									R,
									fieldRing,
									finiteJ,
									spectrum,
									sites,
									leftDef,
									rightDef,
									outerDef,
									binary.At(d.TermAs[Set[B]]("{u(x), u(y)}")),
									binary.At(d.TermAs[Set[B]]("{u(y), u(z)}")),
									binary.At(d.TermAs[Set[B]]("{u(x), u(z)}")),
									SpectralWireTriangle.At(ring, J, F, p, q, r),
									wireSupports))
							logs := d.Have(
								"the logarithm turns the product into a sum",
								"log(Lxz) ≤ log(Lxy) + log(Lyz)",
								ByArith(
									bounds,
									real_exp_log.LogLessIff.At(d.TermAs[Real]("Lyz * Lxy"), outer),
									real_exp_log.LogMul.At(right, left)))
							timesD := d.Have(
								"multiplying the scaled terms by the denominator gives the two logarithms",
								"(log(Lxy) / D + log(Lyz) / D) * D = log(Lxy) + log(Lyz)",
								ByArith(
									dDef,
									positiveScale,
									real_order_field.EqDivMulLeft.At(d.TermAs[Real]("log(Lxy) / D"), d.TermAs[Real]("log(Lxy)"), D),
									real_order_field.EqDivMulLeft.At(d.TermAs[Real]("log(Lyz) / D"), d.TermAs[Real]("log(Lyz)"), D)))
							divided := d.Have(
								"divide the logarithmic triangle by the positive denominator",
								"log(Lxz) / D ≤ log(Lxy) / D + log(Lyz) / D",
								ByArith(
									logs,
									dDef,
									positiveScale,
									timesD,
									real_order_field.LessEqDivMulRight.At(
										d.TermAs[Real]("log(Lxz)"), d.TermAs[Real]("log(Lxy) / D + log(Lyz) / D"), D)))
							d.Show(
								"substitute the representative wire values",
								By(
									Normalized,
									inY,
									divided,
									leftDef,
									rightDef,
									outerDef,
									dDef,
									representativeDistance.At(x, y),
									representativeDistance.At(y, z),
									representativeDistance.At(x, z)))
						}))))
		})

		// A finite subset S of Y with two distinct points has the spectral point spectral prices ask
		// for: its representatives form a subset of J with positive binary width, and the w-th root
		// of F there pulls back to S along the relabelling.
		partSpectra := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀F:(site_tensor(A, B) → real). " +
				"∀a:real. " +
				"∀Y:set(num → real). " +
				"∀K:(site_tensor(A, num → real) → real). " +
				"∀j:(B → num → real). " +
				"∀u:((num → real) → B). " +
				"∀S:set(num → real).",
			Hypotheses: []string{
				"∃D:field_on(A). R = field_ring(D)",
				"finite(J)",
				"asymptotic_spectrum(R, J, F)",
				"&0 < a",
				"injective_on(Y, u)",
				"∀c:(num → real). c ∈ Y ⇒ u(c) ∈ J ∧ j(u(c)) = c",
				"∀x y:B. x ∈ J ∧ y ∈ J ⇒ (j(x) = j(y) ⇔ «wire value»(x, y) = &1)",
				"K = λT:site_tensor(A, num → real). log(F(«relabel tensor»(T))) / (a * log(&2))",
				"finite(S)",
				"S ⊆ Y",
				"∃c d:(num → real). c ∈ S ∧ d ∈ S ∧ c ≠ d",
			},
			Conclusion: "∃φ:(site_tensor(A, num → real) → real). " +
				"    asymptotic_spectrum(R, S, φ) ∧ " +
				"    (∀T:site_tensor(A, num → real). " +
				"        site_tensor_on(R, S, T) ∧ site_nonzero(R, T) ⇒ " +
				"        φ(T) = real_rpow(&2, K(T) / price_diversity(R, K, S)))",
		}, func(
			b *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real],
			a *Expr[Real],
			Y *Expr[Set[Fun[Nat, Real]]],
			K *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			j *Arrow[B, Fun[Nat, Real]],
			u *Arrow[Fun[Nat, Real], B],
			S *Expr[Set[Fun[Nat, Real]]],
			fieldRing, finiteJ, spectrum, scale, injective, selected, same, kDef, finiteS, inY, distinctPair Fact,
		) {
			ring := b.TermAs[RingOps[A]]("R")
			L := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
			c, e, pair := b.Unpack2As[Fun[Nat, Real], Fun[Nat, Real]](distinctPair, "c", "d")
			Srep, supportDef := b.LetAs[Set[B]]("Srep", "image(u, S)")
			w, widthDef := b.LetAs[Real]("w", "log(F(site_diagonal(R, Srep, number_labels(2)))) / log(&2)")
			finiteSupport := b.Have(
				"the image of the finite quotient subset is finite",
				"finite(Srep)",
				supportDef.Rw(),
				By(finiteS, finite_set.FiniteImage.At(u, S)))
			activeSupport := b.Have(
				"the representative subset is nonempty and contained in J",
				"Srep ⊆ J ∧ Srep ≠ ∅",
				BySets(inY, pair, supportDef, selected))
			nonempty := b.Have(
				"J contains the representative subset",
				"J ≠ ∅",
				BySets(activeSupport))
			p, q := b.TermAs[B]("u(c)"), b.TermAs[B]("u(d)")
			witnesses := b.Have(
				"the two classes lie in Y and their representatives lie in Srep",
				"c ∈ Y ∧ d ∈ Y ∧ u(c) ∈ Srep ∧ u(d) ∈ Srep",
				BySets(inY, pair, supportDef))
			distinct := b.Have(
				"different quotient classes have a wire of value different from one",
				"«wire value»(u(c), u(d)) ≠ &1",
				By(pair, witnesses, selected.At(c), selected.At(e), same.At(p, q)))
			positive := b.Have(
				"the representative subset has positive binary width",
				"&0 < w",
				By(
					R,
					fieldRing,
					finiteJ,
					spectrum,
					finiteSupport,
					activeSupport,
					witnesses,
					distinct,
					widthDef,
					At(positiveWidth, ring, J, Srep, F, p, q, w)))
			rootOnRep := b.Have(
				"the w-th root of F is a spectral point on the representative subset",
				"asymptotic_spectrum(R, Srep, λT:site_tensor(A, B). real_rpow(F(T), &1 / w))",
				By(
					R,
					fieldRing,
					finiteJ,
					spectrum,
					finiteSupport,
					activeSupport,
					widthDef,
					positive,
					WidthRootSpectrum.At(ring, J, Srep, F, w)))
			φ, φDef := b.LetAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("φ",
				"λT:site_tensor(A, num → real). real_rpow(F(«relabel tensor»(T)), &1 / w)")
			transport := relabelledSpectrum.At(ring, Y, S, u)
			pulledSpectrum := b.Have(
				"the w-th root of F pulls back to a spectral point on the quotient subset",
				"asymptotic_spectrum(R, S, φ)",
				By(R, inY, injective, supportDef, φDef, rootOnRep, transport))
			diagonal := b.Have(
				"the quotient binary diagonal pulls back to the binary diagonal on Srep",
				"«relabel tensor»(site_diagonal(R, S, number_labels(2))) = "+
					"site_diagonal(R, Srep, number_labels(2))",
				supportDef.Rw(),
				By(inY, injective, relabelledDiagonal.At(ring, Y, S, u, L)))
			diversity := b.Have(
				"the diversity is the representative width divided by a",
				"price_diversity(R, K, S) = w / a",
				Simp(Fwd(spectral_prices.PriceDiversityDef)),
				kDef.Rw(),
				ByArith(diagonal, widthDef, logTwoPositive, scale))
			b.Take(φ)
			b.Show(
				"pull back the representative spectrum and rewrite its powers",
				SplitConj(
					Case(
						"the w-th root of F pulls back along the relabelling",
						By(pulledSpectrum)),
					Case(
						"its values realize the quotient prices",
						Derive(func(d *Argument) {
							d.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
							format := d.Assume()
							pulled := d.Have(
								"relabelling preserves the tensor's format and nonzero coefficient",
								"site_tensor_on(R, Srep, «relabel tensor»(T)) ∧ site_nonzero(R, «relabel tensor»(T))",
								By(R, inY, injective, supportDef, format, transport))
							relabelled := d.TermAs[SiteTensor[A, B]]("«relabel tensor»(T)")
							value := d.Have(
								"the pulled tensor's value is at least one",
								"&1 ≤ F(«relabel tensor»(T))",
								By(
									finiteJ,
									fieldRing,
									spectrum,
									finiteSupport,
									activeSupport,
									nonempty,
									pulled,
									site_tensor.OnMono.At(ring, Srep, J, relabelled),
									SpectralNonzeroAtLeastOne.At(ring, J, F, relabelled)))
							pos := d.Have(
								"the value has a logarithm",
								"&0 < F(«relabel tensor»(T))",
								ByArith(value))
							d.Show(
								"the logarithmic rescaling agrees with the w-th root of the spectral value",
								By(
									Normalized,
									φDef,
									kDef,
									diversity,
									pos,
									positive,
									scale,
									At(normalizePrice, d.TermAs[Real]("F(«relabel tensor»(T))"), a, w)))
						}))))
		})

		// Placing a tensor at the quotient points of its indices prices it at the
		// logarithm of its original value: the representatives regroup the quotient
		// placement, and moving each index to its representative crosses a wire of value one.
		quotientPlacement := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀F:(site_tensor(A, B) → real). " +
				"∀a:real. " +
				"∀Y:set(num → real). " +
				"∀K:(site_tensor(A, num → real) → real). " +
				"∀j:(B → num → real). " +
				"∀u:((num → real) → B). " +
				"∀I:set(num). " +
				"∀T:site_tensor(A, num). " +
				"∀x:(num → B).",
			Hypotheses: []string{
				"∃D:field_on(A). R = field_ring(D)",
				"finite(J)",
				"asymptotic_spectrum(R, J, F)",
				"&0 < a",
				"Y = image(j, J)",
				"injective_on(Y, u)",
				"finite(Y)",
				"∀s:B. s ∈ J ⇒ u(j(s)) ∈ J ∧ «wire value»(s, u(j(s))) = &1",
				"K = λT:site_tensor(A, num → real). log(F(«relabel tensor»(T))) / (a * log(&2))",
				"site_tensor_on(R, I, T)",
				"site_nonzero(R, T)",
				"∀i:num. i ∈ I ⇒ x(i) ∈ J",
			},
			Conclusion: "K(site_group(R, T, λi:num. j(x(i)))) * log(&2) = log(F(site_group(R, T, x))) / a",
		}, func(
			b *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real],
			a *Expr[Real],
			Y *Expr[Set[Fun[Nat, Real]]],
			K *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			j *Arrow[B, Fun[Nat, Real]],
			u *Arrow[Fun[Nat, Real], B],
			I *Expr[Set[Nat]],
			T *Expr[SiteTensor[A, Nat]],
			x *Arrow[Nat, B],
			fieldRing, finiteJ, spectrum, scale, yDef, injective, finiteY, inClass, kDef, onT, nonzero, inJ Fact,
		) {
			ring := b.TermAs[RingOps[A]]("R")
			p, pPlacement := b.LetAs[Fun[Nat, Fun[Nat, Real]]]("p", "λi:num. j(x(i))")
			q, qPlacement := b.LetAs[Fun[Nat, B]]("q", "λi:num. u(p(i))")
			originalSites := b.Have(
				"the original placement has image in J",
				"image(x, I) ⊆ J",
				BySets(inJ))
			quotientSites := b.Have(
				"the quotient placement has image in Y",
				"image(p, I) ⊆ Y",
				BySets(inJ, pPlacement, yDef))
			moves := b.Have(
				"all indices move to representatives along wires of value one",
				"∀i:num. i ∈ I ⇒ q(i) ∈ J ∧ «wire value»(q(i), x(i)) = &1",
				Derive(func(d *Argument) {
					d.FixAs[Nat]("i")
					inI := d.Assume()
					there := d.TermAs[B]("x(i)")
					pair := d.Have(
						"exchanging endpoints leaves the wire unchanged",
						"{q(i), x(i)} = {x(i), q(i)}",
						BySets())
					d.Show(
						"the chosen site is in the original index's class",
						By(Normalized, inJ, inI, pPlacement, qPlacement, pair, inClass.At(there)))
				}))
			representatives := b.Have(
				"the representative placement has image in J",
				"image(q, I) ⊆ J",
				BySets(moves))
			unchanged := b.Have(
				"simultaneous zero-wire moves preserve the original value",
				"F(site_group(R, T, q)) = F(site_group(R, T, x))",
				By(
					R,
					fieldRing,
					onT,
					nonzero,
					originalSites,
					representatives,
					finiteJ,
					spectrum,
					moves,
					ZeroWirePlacementInvariant.At(ring, I, J, T, F, x, q)))
			grouped := b.Have(
				"relabelling the quotient grouping gives the representative grouping",
				"«relabel tensor»(site_group(R, T, p)) = site_group(R, T, q)",
				By(
					R,
					injective,
					finiteY,
					onT,
					quotientSites,
					qPlacement,
					groupRelabelling.At(ring, I, Y, u, T, p, q)))
			b.Show(
				"convert the logarithmic price to natural units",
				kDef.Rw(),
				grouped.Rw(),
				unchanged.Rw(),
				ByArith(scale, logTwoPositive))
		})

		return ctx.Theorem(headline, func(
			b *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real],
			a *Expr[Real],
			fieldRing, finiteJ, spectrum, scale Fact,
		) {
			ring := b.Have(
				"the field has a commutative ring of scalars",
				"comm_ring_on(R)",
				By(fieldRing, field.FieldIntegralDomain, integral_domain.IntegralDomainOn.At(R)))
			classFacts := b.Conjuncts(
				GroupPremises(ring, fieldRing, finiteJ, spectrum, At(wireClasses, R, J, F)),
				"value-one wires define equivalence classes",
				"joining equivalent sites gives the same wire value")
			wireEquivalence, sameValue := classFacts[0], classFacts[1]
			E, eDef := b.LetAs[Fun2[B, B, Bool]]("E", "λx y:B. «wire value»(x, y) = &1")
			j, quotient := b.UnpackAs[Fun[B, Fun[Nat, Real]]](
				GroupPremises(finiteJ, wireEquivalence, At(coordinates, J, E)),
				"j")
			Y, yDef := b.LetAs[Set[Fun[Nat, Real]]]("Y", "image(j, J)")
			u, uDef := b.LetAs[Fun[Fun[Nat, Real], B]]("u", "inverse_on(J, j)")
			K, kDef := b.LetAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("K",
				"λT:site_tensor(A, num → real). log(F(«relabel tensor»(T))) / (a * log(&2))")
			inverse := b.Have(
				"representatives in J are distinct and Y is finite",
				"injective_on(Y, u) ∧ finite(Y)",
				By(
					Normalized,
					finiteJ,
					yDef,
					uDef,
					finite_set.FiniteImage.At(j, J),
					functions.InverseOnInjective.At(J, j)))
			selected := b.Have(
				"the selected site lies in J and maps back to its class",
				"∀c:(num → real). c ∈ Y ⇒ u(c) ∈ J ∧ j(u(c)) = c",
				Derive(func(d *Argument) {
					c := d.FixAs[Fun[Nat, Real]]("c")
					inY := d.Assume()
					d.Show(
						"apply the inverse on the image",
						By(
							Normalized,
							inY,
							yDef,
							uDef,
							functions.InverseOnIn.At(J, j, c),
							functions.InverseOnRight.At(J, j, c)))
				}))
			quotientFacts := b.Conjuncts(
				quotient,
				"equal coordinates detect equivalence",
				"a site and its representative are equivalent")
			detects, representative := quotientFacts[0], quotientFacts[1]
			same := b.Have(
				"coordinates coincide exactly across a wire of value one",
				"∀x y:B. x ∈ J ∧ y ∈ J ⇒ (j(x) = j(y) ⇔ «wire value»(x, y) = &1)",
				Derive(func(d *Argument) {
					x, y := d.FixAs[B]("x"), d.FixAs[B]("y")
					inJ := d.Assume()
					d.Show(
						"substitute the defining relation",
						By(Normalized, inJ, eDef, detects.At(x, y)))
				}))
			inClass := b.Have(
				"each original site is connected to its representative by a wire of value one",
				"∀s:B. s ∈ J ⇒ u(j(s)) ∈ J ∧ «wire value»(s, u(j(s))) = &1",
				Derive(func(d *Argument) {
					s := d.FixAs[B]("s")
					inJ := d.Assume()
					d.Show(
						"the inverse selects a site in the same class",
						By(Normalized, inJ, uDef, eDef, representative.At(s)))
				}))
			L := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
			distance := b.Have(
				"the quotient distance is the scaled logarithm of the original wire",
				Statement{
					Binders: "∀x y:B.",
					Hypotheses: []string{
						"x ∈ J",
						"y ∈ J",
					},
					Conclusion: "price_distance(R, K, j(x), j(y)) = log(«wire value»(x, y)) / (a * log(&2))",
				},
				Derive(func(d *Argument) {
					x, y := d.FixAs[B]("x"), d.FixAs[B]("y")
					inJ := d.Assume()
					rx, ry := d.TermAs[B]("u(j(x))"), d.TermAs[B]("u(j(y))")
					representatives := d.Have(
						"both representative moves have value one",
						"u(j(x)) ∈ J ∧ u(j(y)) ∈ J ∧ «wire value»(x, u(j(x))) = &1 ∧ «wire value»(y, u(j(y))) = &1",
						By(inJ, inClass.At(x), inClass.At(y)))
					middle := d.Have(
						"the wire has the same value after moving its first endpoint",
						"«wire value»(x, y) = «wire value»(u(j(x)), y)",
						By(inJ, eDef, representatives, sameValue.At(x, rx, y)))
					symmetry := d.Have(
						"the two pairs can be read in the other endpoint order",
						"{u(j(x)), y} = {y, u(j(x))} ∧ {u(j(x)), u(j(y))} = {u(j(y)), u(j(x))}",
						BySets())
					moved := d.Have(
						"moving the second endpoint preserves the same wire value",
						"«wire value»(x, y) = «wire value»(u(j(x)), u(j(y)))",
						By(inJ, eDef, representatives, middle, symmetry, sameValue.At(y, ry, rx)))
					pair := d.TermAs[Set[Fun[Nat, Real]]]("{j(x), j(y)}")
					pairInY := d.Have(
						"the quotient pair lies in Y",
						"{j(x), j(y)} ⊆ Y",
						BySets(inJ, yDef))
					pairImage := d.Have(
						"the quotient pair relabels to its representatives",
						"image(u, {j(x), j(y)}) = {u(j(x)), u(j(y))}",
						By(
							set_image.ImageClauses.At(
								u, d.TermAs[Fun[Nat, Real]]("j(x)"), d.TermAs[Set[Fun[Nat, Real]]]("{j(y)}")),
							set_image.ImageClauses.At(u, d.TermAs[Fun[Nat, Real]]("j(y)"), d.TermAs[Set[Fun[Nat, Real]]]("∅"))))
					diagonal := d.Have(
						"the quotient pair's diagonal pulls back to the representative diagonal",
						"«relabel tensor»(site_diagonal(R, {j(x), j(y)}, number_labels(2))) = "+
							"site_diagonal(R, image(u, {j(x), j(y)}), number_labels(2))",
						By(pairInY, inverse, relabelledDiagonal.At(R, Y, pair, u, L)))
					d.Show(
						"read the two-site price and substitute the diagonal",
						Simp(Fwd(spectral_prices.PriceDistanceDef), Fwd(spectral_prices.PriceDiversityDef)),
						kDef.Rw(),
						By(pairImage, moved, diagonal))
				}))
			representativeDistance := b.Have(
				"the quotient distance can be read at the chosen representatives",
				Statement{
					Binders: "∀c d:(num → real).",
					Hypotheses: []string{
						"c ∈ Y",
						"d ∈ Y",
					},
					Conclusion: "price_distance(R, K, c, d) = log(«wire value»(u(c), u(d))) / (a * log(&2))",
				},
				Derive(func(d *Argument) {
					c, e := d.FixAs[Fun[Nat, Real]]("c"), d.FixAs[Fun[Nat, Real]]("d")
					inY := d.Assume()
					d.Show(
						"apply the distance formula to the selected sites",
						By(inY, selected.At(c), selected.At(e), distance.At(d.TermAs[B]("u(c)"), d.TermAs[B]("u(d)"))))
				}))
			spectral := b.Have(
				"the quotient prices are spectral prices: a metric, and "+
					"a spectral point on each finite part with two points",
				"spectral_prices(R, Y, K)",
				Simp(Fwd(spectral_prices.SpectralPricesDef)),
				By(
					ring,
					fieldRing,
					finiteJ,
					spectrum,
					scale,
					inverse,
					selected,
					same,
					representativeDistance,
					kDef,
					At(quotientMetric, R, J, F, a, Y, K, j, u),
					At(partSpectra, R, J, F, a, Y, K, j, u)))
			b.Take(Y)
			b.Take(K)
			b.Take(j)
			b.Show(
				"the quotient prices, image, distances and placement identity",
				By(
					ring,
					fieldRing,
					finiteJ,
					spectrum,
					scale,
					yDef,
					inverse,
					inClass,
					kDef,
					spectral,
					distance,
					At(quotientPlacement, R, J, F, a, Y, K, j, u)))
		})
	}),
})}
