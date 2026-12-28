// origin_value.go — the value of a context with every leg at the origin is
// bounded over the positive radii. The value of a truncation at a radius is p
// at its tensor with rear taps less the rear reference
// (ConeBackedValueTruncation), and the rear reference is p at the tensor
// sharing the letters (ConeSharedLettersValue). With every leg at the origin,
// at a level where the truncated bodies are nonzero tensors on the legs, one
// matrix at the origin takes the shared letters to g times the tensor with
// rear taps, and another takes that to g·h times the shared letters; p does
// not increase under a restriction over the integral elements and scaling by
// a shifts it by ν(a), so ν(h) ≤ value ≤ −ν(g) at every positive radius.
// ConeCommonScalings supplies g, h and the choices τ that the second matrix
// inverts.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLettersOffSites — off the rear sites every assignment shows the empty label: at a point that is
// neither the origin nor a rear point of a sector, the letter of x is the empty label paired with its
// rear word, which is empty where no sector has a rear point (ConeRearWordOff).
var ConeLettersOffSites = coneLettersOffSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeLettersOffSites",
	Key:  "prop_7fe1ac26e1bb117e",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A). ∀r:real. ∀x:(num → num). ∀s:(num → real).",
		Hypotheses: []string{"s ∉ cone_rear_sites(C, r)"},
		Conclusion: "COND(s = (λk:num. &0), x, label_pair(λk:num. 0, cone_rear_word(C, r, x, s))) = " +
			"(λk:num. 0)",
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		x *Arrow[Nat, Nat],
		s *Expr[Fun[Nat, Real]],
		off Fact,
	) {
		apart := a.Have(
			"s is neither the origin nor a rear point of any sector",
			"s ≠ (λk:num. &0) ∧ (∀i:num. i < C.arity ⇒ s ∉ sector_rear_points(C.sector(i), r))",
			BySets(a.Simplified(off, Fwd(ConeRearSitesDef))))
		a.Show(
			"so the rear word there is the empty label, paired with the empty label",
			By(apart, ConeRearWordOff.At(C, r, x, s), site_tensor.LabelPairZero))
	}),
})}

// ConeSharedLettersValue — the tensor sharing each variable's letter among the origin and the rear
// points of its sector is priced at the rear reference, the sum over the variables of the log of
// the alphabet's size times the width of the origin with those rear points. At the origin the
// letter is the assignment itself, and elsewhere it pairs the empty label with the rear word, so
// two assignments are told apart at a site exactly by the variables shown there, and off the sites
// no letter is shown (ConeLettersOffSites); the integral elements are an integral domain on which p
// is a spectral price (tensor_functional.IntegralSpectralPrices), so the price is the sum of the diagonal prices of
// those sets times the logs of the alphabets in units of log 2 (spectral_prices.PriceSharedLetters),
// and each diagonal price is the width times log 2 (tensor_functional.TensorFunctionalDiagonal).
var ConeSharedLettersValue = coneSharedLettersValueThm{family.Add(registry.ProofEntry{
	Name: "ConeSharedLettersValue",
	Key:  "prop_aad36125626d23f1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"∀i:num. i < C.arity ⇒ finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅",
		},
		Conclusion: "p(site_indicator(field_ring(K), cone_assignments(C), «letters»)) = " +
			"cone_rear_reference(C, r)",
		Abbrev: Abbrev{
			{Name: "sitesOf", Text: "λi:num. {λk:num. &0} ∪ sector_rear_points(C.sector(i), r)"},
			{Name: "letters", Text: "λx:(num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), x, label_pair(λk:num. 0, cone_rear_word(C, r, x, s)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		functional, alphabets Fact,
	) {
		spectral := a.Conjuncts(
			GroupPremises(functional, tensor_functional.IntegralSpectralPrices.At(K, ν, p)),
			"the integral elements form an integral domain",
			"on which p is a spectral price on the plane",
			"pricing the distance of two points of the plane at their distance times log 2")
		domain, prices := spectral[0], spectral[1]
		sites := a.Conjuncts(
			ConeRearSites.At(C, r),
			"the rear sites are finitely many",
			"points of the plane",
			"and not none")
		sitesFinite, sitesInPlane := sites[0], sites[1]
		below := a.TermAs[Set[Nat]]("{i:num | i < C.arity}")
		empty := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		alphabet := a.TermAs[Fun[Nat, Set[Nat]]]("C.alphabet")
		twoPoints := a.Have(
			"the plane has two distinct points",
			"∃a b:(num → real). a ∈ vec_plane ∧ b ∈ vec_plane ∧ a ≠ b",
			Cite(euclidean.PlaneTwoPoints))
		variables := a.Have(
			"each variable has a finite nonempty alphabet, and its sites are sites",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < C.arity"},
				Conclusion: "finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅ ∧ «sitesOf»(i) ⊆ cone_rear_sites(C, r)",
			},
			Simp(Fwd(ConeRearSitesDef)),
			BySets(alphabets))
		pattern := a.Have(
			"the letters at a site tell two assignments apart exactly by the variables shown there",
			Statement{
				Binders:    "∀x y:num → num. ∀s:num → real.",
				Hypotheses: []string{"x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C)"},
				Conclusion: "«letters»(x, s) = «letters»(y, s) ⇔ " +
					"(∀i:num. i < C.arity ∧ s ∈ «sitesOf»(i) ⇒ x(i) = y(i))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				b.FixAs[Fun[Nat, Real]]("s")
				members := b.Unfolded(b.Assume(), cone_context.ConeAssignmentsDef)
				b.Cases(b.Term("s = (λk:num. &0)"))
				b.When(
					"at the origin the letter is the assignment itself, and every variable is shown there",
					func(c *Argument, atOrigin Fact) {
						c.Show(
							"two assignments are equal exactly where they agree on the variables",
							atOrigin.Rw(),
							BySets(members, indexed_functions.IndexedFunctionsExtensional.At(below, empty, alphabet, x, y)))
					})
				b.Otherwise(
					"off the origin the letter pairs the empty label "+
						"with the rear word, the packed letters shown there",
					func(c *Argument, offOrigin Fact) {
						c.Show(
							"pairs agree where their halves do, and packs of letters where the letters do",
							Simp(Fwd(site_tensor.LabelPairInjective), Fwd(ConeRearWordDef)),
							BySets(
								offOrigin,
								index_placement.PackedLetters.At(
									c.TermAs[Fun[Nat, Bool]]("λi:num. i < C.arity ∧ s ∈ sector_rear_points(C.sector(i), r)"),
									x,
									y)))
					})
			}))
		overIntegers := a.Have(
			"the indicator over the integral elements is the one over K, the two rings sharing one and zero",
			"site_indicator(«integers», cone_assignments(C), «letters») = "+
				"site_indicator(field_ring(K), cone_assignments(C), «letters»)",
			Simp(
				Fwd(site_tensor.SiteIndicatorDef),
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingZeroDef)),
			Basic())
		shared := a.Have(
			"the shared letters are priced variable by variable, at the "+
				"diagonal price of its sites times the log of its alphabet over log 2",
			"p(site_indicator(field_ring(K), cone_assignments(C), «letters»)) = "+
				"Σ_{i<C.arity} price_diversity(«integers», p, «sitesOf»(i)) * log(&card(C.alphabet(i))) / log(&2)",
			overIntegers.RwRev(),
			Simp(Fwd(cone_context.ConeAssignmentsDef)),
			By(
				prices,
				twoPoints,
				sitesFinite,
				sitesInPlane,
				variables,
				ConeLettersOffSites,
				a.Simplified(pattern, Fwd(cone_context.ConeAssignmentsDef)),
				spectral_prices.PriceSharedLetters.Read(domain).At(
					a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
					p,
					a.TermAs[Set[Fun[Nat, Real]]]("cone_rear_sites(C, r)"),
					alphabet,
					a.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("«sitesOf»"),
					a.TermAs[Nat]("C.arity"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«letters»"))))
		logTwo := a.Have(
			"2 exceeds 1, so its log is positive",
			"&0 < log(&2)",
			By(real_exp_log.LogPos.At(a.TermAs[Real]("&2"))))
		terms := a.Have(
			"each variable's diagonal price is the width of its sites times log 2",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < C.arity"},
				Conclusion: "price_diversity(«integers», p, «sitesOf»(i)) * " +
					"log(&card(C.alphabet(i))) / " +
					"log(&2) = " +
					"log(&card(C.alphabet(i))) * plane_width(«sitesOf»(i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				variable := b.Assume()
				inPlane := b.Have(
					"its sites are a finite nonempty set of the plane",
					"finite(«sitesOf»(i)) ∧ «sitesOf»(i) ≠ ∅ ∧ «sitesOf»(i) ⊆ vec_plane",
					BySets(variable, variables.At(i), sitesFinite, sitesInPlane, finite_set.FiniteSubset))
				diversity := b.Have(
					"its diversity is the price of its diagonal, the same over the integral elements as over K",
					"price_diversity(«integers», p, «sitesOf»(i)) = plane_width(«sitesOf»(i)) * log(&2)",
					By(
						functional,
						inPlane,
						spectral_prices.PriceDiversityDef,
						tensor_functional.IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν),
						tensor_functional.TensorFunctionalDiagonal.At(
							K, ν, p, b.TermAs[Set[Fun[Nat, Real]]]("«sitesOf»(i)"))))
				b.Show(
					"log 2 cancels",
					ByArith(diversity, logTwo))
			}))
		a.Show(
			"so the sums agree term by term, and the second is the rear reference",
			By(
				shared,
				terms,
				ConeRearReferenceDef,
				real_sum.Congruence.At(
					below,
					a.TermAs[Fun[Nat, Real]]("λi:num. "+
						"    price_diversity(«integers», p, «sitesOf»(i)) * log(&card(C.alphabet(i))) / log(&2)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. log(&card(C.alphabet(i))) * plane_width(«sitesOf»(i))"))))
	}),
})}

// ConeOriginLabels — with every leg at the origin, the labels of the tensor with rear taps of a
// truncation at a site s off the origin pair the empty label with the rear words of the assignments
// at s. The terms of the sum share their labels, the bodies having one format, so the sum has the
// labels of one term (SiteFamilySumLabels); no leg stands at s, so the body grouped at the sites
// brings there the pack of the one choice of labels on no legs, the empty label.
var ConeOriginLabels = coneOriginLabelsThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginLabels",
	Key:  "prop_10cad7a0ce66acb7",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀r:real. ∀s:(num → real).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"C.site = (λj:num. λk:num. &0)",
			"s ≠ (λk:num. &0)",
		},
		Conclusion: "cone_backed(K, cone_truncate(K, n, C), r).labels(s) = " +
			"{label_pair(λk:num. 0, cone_rear_word(C, r, x, s)) | x | x ∈ cone_assignments(C)}",
		Abbrev: Abbrev{
			{Name: "term", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), «truncated»(n, x), C.site), " +
				"        site_word(field_ring(K), " +
				"            λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}, " +
				"            cone_rear_word(C, r, x)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			packs := ctx.Lemma(Statement{
				Binders: "∀C:cone_context(A). ∀s:(num → real). ∀L:(num → set(num → num)).",
				Hypotheses: []string{
					"C.site = (λj:num. λk:num. &0)",
					"s ≠ (λk:num. &0)",
				},
				Conclusion: "{label_pack(y) | " +
					"    y | " +
					"    y ∈ indexed_functions({i:num | C.site(i) = s}, λi:num. λk:num. 0, L)} = " +
					"{λk:num. 0}",
			}, func(
				a *Argument,
				C *Expr[ConeContext[A]],
				s *Expr[Fun[Nat, Real]],
				L *Arrow[Nat, Set[Fun[Nat, Nat]]],
				atOrigin, off Fact,
			) {
				noLegs := a.Have(
					"no leg stands at s",
					"{i:num | C.site(i) = s} = ∅",
					BySets(off, atOrigin))
				a.Show(
					"and over no legs the one choice of labels is λi. λk. 0, whose pack is the empty label",
					noLegs.Rw(),
					Simp(Fwd(indexed_functions.IndexedFunctionsEmpty)),
					BySets(index_placement.LabelPackZero))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				ν *Arrow[A, Real],
				C *Expr[ConeContext[A]],
				n *Expr[Nat],
				r *Expr[Real],
				s *Expr[Fun[Nat, Real]],
				context cone_context.ConeContextFact[on.K],
				atOrigin, off Fact,
			) {
				e, eIn := a.ObtainAs[Fun[Nat, Nat]](
					"an assignment e",
					"∃e:num → num. e ∈ cone_assignments(C)",
					BySets(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)))
				terms := a.Have(
					"the terms share their labels, the bodies having one format",
					"∀d:num → num. d ∈ cone_assignments(C) ⇒ «term»(d).labels = «term»(e).labels",
					Derive(func(b *Argument) {
						d := b.FixAs[Fun[Nat, Nat]]("d")
						dIn := b.Assume()
						bodies := b.Have(
							"the bodies at d and e have the same labels",
							"C.body(d).labels = C.body(e).labels",
							By(dIn, eIn, cone_context.ConeOneFormat.Read(context).At(d, e)))
						b.Show(
							"a term's labels read its body's labels only",
							Simp(
								Fwd(site_tensor.SiteProductDef),
								Fwd(index_placement.SiteGroupDef),
								Fwd(site_tensor.SiteWordDef),
								Fwd(tensor_family.SiteTruncateDef),
								Fwd(site_tensor.SiteLabelsDef)),
							bodies.Rw(),
							Basic())
					}))
				sum := a.Have(
					"so the sum has the labels of the term at e",
					"site_family_sum(field_ring(K), cone_assignments(C), «term»).labels = «term»(e).labels",
					By(eIn, terms, tensor_family.SiteFamilySumLabels))
				backed := a.Have(
					"the tensor with rear taps of the truncation is that sum",
					"cone_backed(K, cone_truncate(K, n, C), r).labels = «term»(e).labels",
					By(Normalized, sum, ConeBackedTruncation.At(K, C, n, r)))
				a.Show(
					"at s the term pairs the pack of no legs' labels, the empty label, with the rear words",
					backed.Rw(),
					Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
					Simp(Fwd(packs)),
					BySets())
			})
		}),
})}

// ConeOriginTaps — with every leg at the origin, the tensor with rear taps of a truncation is
// carried by the taps of the assignments, the tap of x and a choice t being the pack of t at the
// origin and the letter of x elsewhere: a nonzero coefficient sits at the tap of an assignment x
// and a choice t where the truncated body at x is not zero (ConeBackedCoefficient); at such a tap
// the tensor reads the truncated body's coefficient (ConeBackedTapCoefficient); and no choice is a
// nonzero one of the truncated bodies at two assignments (cone_context.ConeTapsSeparate). The tap is so read
// because at a positive radius the origin is a rear point of no sector (plane_sector.SectorRearPointsOffOrigin),
// so the rear word there is empty (ConeRearWordOff), and off the origin no leg stands, so the pack
// there is the pack of empty labels.
var ConeOriginTaps = coneOriginTapsThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginTaps",
	Key:  "prop_40ceeeb13086464c",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"C.site = (λj:num. λk:num. &0)",
			"&0 < r",
		},
		Conclusion: "(∀z:((num → real) → num → num). " +
			"    «backed».coeff(z) ≠ K.zero ⇒ " +
			"    ∃x:(num → num). ∃t:(num → num → num). " +
			"        x ∈ cone_assignments(C) ∧ «truncated»(n, x).coeff(t) ≠ K.zero ∧ z = «tap»(x, t)) ∧ " +
			"(∀x:(num → num). ∀t:(num → num → num). " +
			"    x ∈ cone_assignments(C) ∧ «truncated»(n, x).coeff(t) ≠ K.zero ⇒ " +
			"    «backed».coeff(«tap»(x, t)) = «truncated»(n, x).coeff(t)) ∧ " +
			"(∀x u:(num → num). ∀t:(num → num → num). " +
			"    x ∈ cone_assignments(C) ∧ " +
			"    u ∈ cone_assignments(C) ∧ " +
			"    «truncated»(n, x).coeff(t) ≠ K.zero ∧ " +
			"    «truncated»(n, u).coeff(t) ≠ K.zero ⇒ " +
			"    x = u)",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λx:(num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), x, label_pair(λk:num. 0, cone_rear_word(C, r, x, s)))"},
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), label_pair(label_pack(t), λk:num. 0), «letters»(x, s))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		atOriginTap := ctx.Lemma(Statement{
			Binders: "∀C:cone_context(A). ∀r:real. ∀x:(num → num). ∀t:(num → num → num).",
			Hypotheses: []string{
				"C.site = (λj:num. λk:num. &0)",
				"&0 < r",
			},
			Conclusion: "(λs:(num → real). " +
				"    label_pair(label_pack(λi:num. COND(C.site(i) = s, t(i), λk:num. 0)), " +
				"        cone_rear_word(C, r, x, s))) = " +
				"«tap»(x, t)",
		}, func(
			a *Argument,
			C *Expr[ConeContext[A]],
			r *Expr[Real],
			x *Arrow[Nat, Nat],
			t *Arrow2[Nat, Nat, Nat],
			atOrigin, positive Fact,
		) {
			originWord := a.Have(
				"the origin is a rear point of no sector, so the rear word there is empty",
				"cone_rear_word(C, r, x, λk:num. &0) = (λk:num. 0)",
				By(
					positive,
					plane_sector.SectorRearPointsOffOrigin,
					ConeRearWordOff.At(C, r, x, a.TermAs[Fun[Nat, Real]]("λk:num. &0"))))
			a.Do(atOrigin.Rw(), Funext())
			a.FixAs[Fun[Nat, Real]]("s")
			a.FixAs[Nat]("k")
			a.Cases(a.TermAs[Bool]("s = (λk:num. &0)"))
			a.When(
				"at the origin every leg stands, and the rear word is empty",
				func(b *Argument, here Fact) {
					b.Show(
						"the pack of t beside the empty word",
						By(here, originWord))
				})
			a.Otherwise(
				"off the origin no leg stands, and the pack of empty labels is empty",
				func(b *Argument, off Fact) {
					b.Show(
						"the empty label beside the rear word",
						By(off, index_placement.LabelPackZero))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			n *Expr[Nat],
			r *Expr[Real],
			isField, context, atOrigin, positive Fact,
		) {
			a.Show(
				"the taps of the context, read with every leg at the origin",
				SplitConjAll(
					Case(
						"a nonzero coefficient sits at the tap of an assignment "+
							"and a choice where its truncated body is not zero",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("z")
							nonzero := b.Assume()
							x, t, tapped := b.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
								GroupPremises(isField, context, nonzero, ConeBackedCoefficient.At(K, ν, C, r, n, z)), "x", "t")
							b.Take(x)
							b.Take(t)
							b.Show(
								"the tap of x and t is the pack of t at the origin and the letter of x elsewhere",
								By(tapped, atOrigin, positive, At(atOriginTap, C, r, x, t)))
						})),
					Case(
						"at such a tap the tensor reads the truncated body's coefficient",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							t := b.FixAs[Fun2[Nat, Nat, Nat]]("t")
							tapped := b.Assume()
							b.Show(
								"the tap of x and t, with every leg at the origin",
								Simp(Rev(atOriginTap)),
								By(tapped, isField, context, ConeBackedTapCoefficient.At(K, ν, C, r, n, x, t)))
						})),
					Case(
						"the truncated bodies at two assignments are nonzero at one choice only if they are one",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							u := b.FixAs[Fun[Nat, Nat]]("u")
							t := b.FixAs[Fun2[Nat, Nat, Nat]]("t")
							both := b.Assume()
							b.Show(
								"the taps tell x from u",
								By(context, both, cone_context.ConeTapsSeparate.At(K, ν, C, n, x, u, t)))
						}))))
		})
	}),
})}

// ConeOriginTensorsOnSites — with every leg at the origin, where the truncated bodies are nonzero
// tensors on the legs, the tensor with rear taps of the truncation is a nonzero tensor on the
// origin and the rear points, the sites, and so is the tensor sharing the letters, over the
// integral elements; off the origin the two have the same labels; and the origin is a site, where
// the letter of an assignment is the assignment. The tensor with rear taps is a nonzero tensor on
// the sites of its legs, the rear points and the origin (ConeBackedOnSites), and every leg stands
// at the origin; the shared letters are the indicator (site_tensor.IndicatorOn) of the letters of
// the finitely many assignments, which show no letter off the sites (ConeLettersOffSites); and off
// the origin both pair the empty label with the rear words of the assignments (ConeOriginLabels).
var ConeOriginTensorsOnSites = coneOriginTensorsOnSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginTensorsOnSites",
	Key:  "prop_6424dac8b3bc3ca6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"comm_ring_on(«integers»)",
			"cone_context_on(K, ν, C)",
			"C.site = (λj:num. λk:num. &0)",
			"cone_level(K, C, n)",
		},
		Conclusion: "site_tensor_on(field_ring(K), cone_rear_sites(C, r), «backed») ∧ " +
			"site_nonzero(field_ring(K), «backed») ∧ " +
			"site_tensor_on(«integers», " +
			"    cone_rear_sites(C, r), " +
			"    site_indicator(field_ring(K), cone_assignments(C), «letters»)) ∧ " +
			"site_nonzero(field_ring(K), site_indicator(field_ring(K), cone_assignments(C), «letters»)) ∧ " +
			"(∀s:(num → real). " +
			"    s ≠ (λk:num. &0) ⇒ " +
			"    «backed».labels(s) = " +
			"    site_indicator(field_ring(K), cone_assignments(C), «letters»).labels(s)) ∧ " +
			"(λk:num. &0) ∈ cone_rear_sites(C, r) ∧ " +
			"(∀x:(num → num). «letters»(x, λk:num. &0) = x)",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λx:(num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), x, label_pair(λk:num. 0, cone_rear_word(C, r, x, s)))"},
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		isField, integers, context, atOrigin, level Fact,
	) {
		sitesFinite := a.Conjuncts(
			ConeRearSites.At(C, r),
			"the rear sites are finitely many",
			"points of the plane",
			"and not none")[0]
		assignments := a.Conjuncts(
			GroupPremises(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)),
			"there are finitely many assignments",
			"and at least one")
		finiteAssignments, someAssignment := assignments[0], assignments[1]
		placed := a.Conjuncts(
			GroupPremises(isField, context, level, ConeBackedOnSites.At(K, ν, C, n, r)),
			"the tensor with rear taps is a tensor on the sites of the context",
			"and is not zero")
		backedPlaced, backedNonzero := placed[0], placed[1]
		legSites := a.Have(
			"every leg stands at the origin, so the sites of the context are its rear sites",
			"cone_sites(C, r) ⊆ cone_rear_sites(C, r)",
			Simp(Fwd(ConeSitesDef), Fwd(ConeRearSitesDef)),
			BySets(atOrigin))
		backedOn := a.Have(
			"so the tensor with rear taps is a tensor on the origin and the rear points",
			"site_tensor_on(field_ring(K), cone_rear_sites(C, r), «backed»)",
			By(backedPlaced, legSites, sitesFinite, site_tensor.OnMono))
		overIntegers := a.Have(
			"the indicator over the integral elements is the one over K, the two rings sharing one and zero",
			"site_indicator(«integers», cone_assignments(C), «letters») = "+
				"site_indicator(field_ring(K), cone_assignments(C), «letters»)",
			Simp(
				Fwd(site_tensor.SiteIndicatorDef),
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingZeroDef)),
			Basic())
		sharedOn := a.Have(
			"the shared letters form an integral tensor on the sites",
			"site_tensor_on(«integers», "+
				"    cone_rear_sites(C, r), "+
				"    site_indicator(field_ring(K), cone_assignments(C), «letters»))",
			overIntegers.RwRev(),
			By(
				sitesFinite,
				finiteAssignments,
				someAssignment,
				ConeLettersOffSites,
				site_tensor.IndicatorOn.Read(integers).At(
					a.TermAs[Set[Fun[Nat, Real]]]("cone_rear_sites(C, r)"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«letters»"))))
		sharedNonzero := a.Have(
			"and are not zero, there being an assignment",
			"site_nonzero(field_ring(K), site_indicator(field_ring(K), cone_assignments(C), «letters»))",
			By(
				someAssignment,
				field.OneNotZeroOn.Read(isField),
				site_tensor.IndicatorNonzero.At(
					a.TermAs[RingOps[A]]("field_ring(K)"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«letters»"))))
		offOrigin := a.Have(
			"off the origin both pair the empty label with the rear words of the assignments",
			Statement{
				Binders:    "∀s:(num → real).",
				Hypotheses: []string{"s ≠ (λk:num. &0)"},
				Conclusion: "«backed».labels(s) = " +
					"site_indicator(field_ring(K), cone_assignments(C), «letters»).labels(s)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				off := b.Assume()
				backedLabels := b.Have(
					"no leg stands at s, so the labels there pair the empty label with the rear words",
					"«backed».labels(s) = "+
						"{label_pair(λk:num. 0, cone_rear_word(C, r, x, s)) | x | x ∈ cone_assignments(C)}",
					By(context, atOrigin, off, ConeOriginLabels.At(K, ν, C, n, r, s)))
				b.Show(
					"and so are the shared letters off the origin",
					Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteLabelsDef)),
					BySets(backedLabels))
			}))
		originSite := a.Have(
			"the origin is a site",
			"(λk:num. &0) ∈ cone_rear_sites(C, r)",
			Simp(Fwd(ConeRearSitesDef)),
			BySets())
		letterAtOrigin := a.Have(
			"where the letter of x is x",
			"∀x:(num → num). «letters»(x, λk:num. &0) = x",
			a.ForEach(func(x *Expr[Fun[Nat, Nat]]) Action { return Basic() }))
		a.Show(
			"both are nonzero tensors on the sites, alike off "+
				"the origin, a site where a letter is its assignment",
			By(backedOn, backedNonzero, sharedOn, sharedNonzero, offOrigin, originSite, letterAtOrigin))
	}),
})}

// ConeOriginLettersToTaps — one matrix at the origin takes the indicator of the letter words L(x),
// x in a finite set E, to c times a tensor G carried by the taps of the members of E: the tap of x
// and a choice t is the pack of t at the origin and L(x) elsewhere, a nonzero coefficient of G sits
// at a tap where T(x) is not zero at t, and there G reads T(x)'s coefficient (for a context: its
// assignments E, truncated bodies T(x), tensor with rear taps G and letter words L(x)). The matrix
// sends a member u of E, on a label v that is a pack, to c times T(u)'s coefficient at the
// unpacking of v: the even places of a label pair hold its first half, and a pack holds the label
// of the index i at the places num_pair(i, ·), so label_unpack reads a choice back off the places
// 2 · num_pair(i, j) (index_placement.LabelUnpackPair). c times G's coefficient at y is the sum
// over E of the matrix at y's origin label against the indicator at y with u laid at the origin.
// A nonzero term at u makes y the tap of u at the unpacked label, where G is not zero; so at a
// zero coefficient every term vanishes, and at the tap of x and t only the term at x can survive,
// the taps separating the members of E.
var ConeOriginLettersToTaps = coneOriginLettersToTapsThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginLettersToTaps",
	Key:  "prop_8e2e51b6e2fc7881",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀E:set(num → num). " +
			"∀T:((num → num) → site_tensor(A, num)). " +
			"∀G:site_tensor(A, num → real). " +
			"∀L:((num → num) → (num → real) → num → num). " +
			"∀c:A. " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{
			"comm_ring_on(«integers»)",
			"field_on(K)",
			"c ∈ K.carrier",
			"finite(E)",
			"∀x:(num → num). L(x, λk:num. &0) = x",
			"∀v u:(num → num). «matrix»(v, u) ∈ «integral»",
			"∀z:((num → real) → num → num). " +
				"    G.coeff(z) ≠ K.zero ⇒ " +
				"    ∃x:(num → num). ∃t:(num → num → num). x ∈ E ∧ T(x).coeff(t) ≠ K.zero ∧ z = «tap»(x, t)",
			"∀x:(num → num). ∀t:(num → num → num). " +
				"    x ∈ E ∧ T(x).coeff(t) ≠ K.zero ⇒ G.coeff(«tap»(x, t)) = T(x).coeff(t)",
			"∀x u:(num → num). ∀t:(num → num → num). " +
				"    x ∈ E ∧ u ∈ E ∧ T(x).coeff(t) ≠ K.zero ∧ T(u).coeff(t) ≠ K.zero ⇒ x = u",
		},
		Conclusion: "c * G.coeff(y) = module_sum(«integers».add, «integers».zero, E, «summand»(y))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), label_pair(label_pack(t), λk:num. 0), L(x, s))"},
			{Name: "matrix", Text: "λv u:(num → num). " +
				"    COND(u ∈ E ∧ v = label_pair(label_pack(label_unpack(v)), λk:num. 0), " +
				"        c * T(u).coeff(label_unpack(v)), " +
				"        K.zero)"},
			{Name: "label", Text: "y(λk:num. &0)"},
			{Name: "summand", Text: "λy:((num → real) → num → num). λu:(num → num). " +
				"    «matrix»(y(λk:num. &0), u) * " +
				"    site_indicator(field_ring(K), E, L).coeff(λs:(num → real). COND(s = (λk:num. &0), u, y(s)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		E *Expr[Set[Fun[Nat, Nat]]],
		T *Arrow[Fun[Nat, Nat], SiteTensor[A, Nat]],
		G *Expr[SiteTensor[A, Fun[Nat, Real]]],
		L *Arrow2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]],
		c *Expr[A],
		y *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
		integers, isField, cIn, finiteE, atOrigin, entries, atTaps, tapCoefficient, separate Fact,
	) {
		ring := field.RingOn.Read(isField)
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		support := a.Have(
			"a nonzero term at u makes y the tap of u and the choice unpacked from its label at the origin",
			Statement{
				Binders:    "∀u:(num → num).",
				Hypotheses: []string{"«summand»(y, u) ≠ K.zero"},
				Conclusion: "u ∈ E ∧ " +
					"T(u).coeff(label_unpack(«label»)) ≠ K.zero ∧ " +
					"y = «tap»(u, label_unpack(«label»))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, Nat]]("u")
				nonzero := b.Assume()
				factors := b.Have(
					"both factors of the term are nonzero",
					"«matrix»(«label», u) ≠ K.zero ∧ "+
						"site_indicator(field_ring(K), E, L).coeff(λs:(num → real). COND(s = (λk:num. &0), u, y(s))) ≠ "+
						"K.zero",
					By(
						nonzero,
						entries.At(label, u),
						comm_ring.MulLeftZeroOn.Read(ring),
						comm_ring.MulRightZeroOn.Read(ring),
						comm_ring.OneIn.Read(ring),
						comm_ring.ZeroIn.Read(ring),
						site_tensor.SiteIndicatorDef,
						site_tensor.SiteCoeffDef))
				weight := b.Have(
					"so u is in E, the label is a pack, and T(u) is not zero at its unpacking",
					"u ∈ E ∧ "+
						"«label» = label_pair(label_pack(label_unpack(«label»)), λk:num. 0) ∧ "+
						"T(u).coeff(label_unpack(«label»)) ≠ K.zero",
					By(factors, cIn, comm_ring.MulRightZeroOn.Read(ring)))
				_, lettered := b.ObtainAs[Fun[Nat, Nat]](
					"and y with u at the origin is the letter word of some x in E",
					"∃x:(num → num). x ∈ E ∧ (λs:(num → real). COND(s = (λk:num. &0), u, y(s))) = L(x)",
					By(factors, site_tensor.SiteIndicatorDef, site_tensor.SiteCoeffDef))
				same := b.Have(
					"which is u, read at the origin",
					"u = x",
					By(lettered, atOrigin))
				b.Show(
					"so y is that pack at the origin and the letter word of u elsewhere",
					By(lettered, weight, same))
			}))
		a.Cases(a.TermAs[Bool]("G.coeff(y) = K.zero"))
		a.When(
			"at a zero coefficient every term vanishes, a nonzero term being a tap where G is not zero",
			func(b *Argument, zero Fact) {
				terms := b.Have(
					"every term vanishes",
					"∀u:(num → num). u ∈ E ⇒ «summand»(y, u) = K.zero",
					By(zero, support, tapCoefficient))
				b.Show(
					"so the sum is zero, and so is c times zero",
					By(
						zero,
						cIn,
						finiteE,
						terms,
						comm_ring.MulRightZeroOn.Read(ring),
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(integers))))
			})
		a.Otherwise(
			"a nonzero coefficient sits at a tap of x and t, where only the term at x can survive",
			func(b *Argument, nonzero Fact) {
				x, t, tapped := b.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
					GroupPremises(nonzero, atTaps.At(y)), "x", "t")
				packed := b.Have(
					"the label of y at the origin pairs the pack of t with the zero label",
					"«label» = label_pair(label_pack(t), λk:num. 0)",
					By(tapped))
				unpacked := b.Have(
					"whose unpacking is t",
					"label_unpack(«label») = t",
					packed.Rw(),
					By(index_placement.LabelUnpackPair.At(t, b.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
				others := b.Have(
					"the term at any other member of E vanishes, the taps separating the members",
					"∀u:(num → num). u ∈ E ∧ u ≠ x ⇒ «summand»(y, u) = K.zero",
					By(tapped, unpacked, support, separate))
				letters := b.Have(
					"y with x at the origin is the letter word of x",
					"(λs:(num → real). COND(s = (λk:num. &0), x, y(s))) = L(x)",
					By(tapped, atOrigin))
				one := b.Have(
					"which the indicator reads as one",
					"site_indicator(field_ring(K), E, L).coeff(L(x)) = K.one",
					By(tapped, site_tensor.SiteIndicatorDef, site_tensor.SiteCoeffDef))
				weight := b.Have(
					"the matrix entry at the label and x is c times T(x)'s coefficient at t",
					"«matrix»(«label», x) = c * T(x).coeff(t)",
					By(tapped, unpacked))
				term := b.Have(
					"so the term at x is c times T(x)'s coefficient at t",
					"«summand»(y, x) = c * T(x).coeff(t)",
					letters.Rw(),
					one.Rw(),
					By(
						weight,
						entries.At(label, x),
						comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring))))
				indicator := b.Have(
					"the indicator's coefficients, one and zero, are integral",
					"∀w:((num → real) → num → num). site_indicator(field_ring(K), E, L).coeff(w) ∈ «integral»",
					b.ForEach(func(w *Expr[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]) Action {
						return Chain(
							Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteCoeffDef)),
							By(comm_ring.OneIn.Read(integers), comm_ring.ZeroIn.Read(integers)))
					}))
				terms := b.Have(
					"every term is integral",
					"∀u:(num → num). «summand»(y, u) ∈ «integral»",
					b.ForEach(func(u *Expr[Fun[Nat, Nat]]) Action {
						return By(entries.At(label, u), indicator, comm_ring.MulIn.Read(integers))
					}))
				b.Show(
					"so the sum is its term at x, c times the coefficient G reads at the tap of x and t",
					By(
						tapped,
						tapCoefficient.At(x, t),
						finiteE,
						terms,
						others,
						term,
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(integers)).At(
							E,
							x,
							b.TermAs[Fun[Fun[Nat, Nat], A]]("«summand»(y)"))))
			})
	}),
})}

// ConeOriginTapsToLetters — one matrix at the origin takes c times a tensor G carried by the taps
// of the members x of a set E, the pack of a choice t at the origin and the letter word L(x)
// elsewhere, to c·d times the indicator of the letter words, when τ(x) is for each member a choice
// where T(x) is not zero whose pack lies in a finite set Λ of labels (for a context: the labels of
// its tensor with rear taps at the origin). The matrix sends the pack of τ(x), on the label x, to
// d over T(x)'s coefficient at τ(x): c·d times the indicator's coefficient at y is the sum over Λ
// of the matrix at y's origin label against c times G's coefficient at y with the label laid at
// the origin. The taps separate the members, so a nonzero term makes y the letter word of its
// origin label x and its label the pack of τ(x), and there the term is d over T(x)'s coefficient
// times c times that same coefficient, c·d.
var ConeOriginTapsToLetters = coneOriginTapsToLettersThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginTapsToLetters",
	Key:  "prop_9932b8e036396b6e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀E:set(num → num). " +
			"∀T:((num → num) → site_tensor(A, num)). " +
			"∀G:site_tensor(A, num → real). " +
			"∀L:((num → num) → (num → real) → num → num). " +
			"∀Λ:set(num → num). " +
			"∀τ:((num → num) → num → num → num). " +
			"∀c d:A. " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{
			"comm_ring_on(«integers»)",
			"field_on(K)",
			"c ∈ K.carrier",
			"d ∈ K.carrier",
			"finite(Λ)",
			"∀x:(num → num). L(x, λk:num. &0) = x",
			"∀x:(num → num). " +
				"    x ∈ E ⇒ " +
				"    T(x).coeff(τ(x)) ∈ K.carrier ∧ " +
				"    T(x).coeff(τ(x)) ≠ K.zero ∧ " +
				"    label_pair(label_pack(τ(x)), λk:num. 0) ∈ Λ",
			"∀v u:(num → num). «matrix»(v, u) ∈ «integral»",
			"∀z:((num → real) → num → num). c * G.coeff(z) ∈ «integral»",
			"∀z:((num → real) → num → num). " +
				"    G.coeff(z) ≠ K.zero ⇒ " +
				"    ∃x:(num → num). ∃t:(num → num → num). x ∈ E ∧ T(x).coeff(t) ≠ K.zero ∧ z = «tap»(x, t)",
			"∀x:(num → num). ∀t:(num → num → num). " +
				"    x ∈ E ∧ T(x).coeff(t) ≠ K.zero ⇒ G.coeff(«tap»(x, t)) = T(x).coeff(t)",
			"∀x u:(num → num). ∀t:(num → num → num). " +
				"    x ∈ E ∧ u ∈ E ∧ T(x).coeff(t) ≠ K.zero ∧ T(u).coeff(t) ≠ K.zero ⇒ x = u",
		},
		Conclusion: "(c * d) * site_indicator(field_ring(K), E, L).coeff(y) = " +
			"module_sum(«integers».add, «integers».zero, Λ, «summand»(y))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), label_pair(label_pack(t), λk:num. 0), L(x, s))"},
			{Name: "matrix", Text: "λv u:(num → num). " +
				"    COND(v ∈ E ∧ u = label_pair(label_pack(τ(v)), λk:num. 0), " +
				"        d * K.inv(T(v).coeff(τ(v))), " +
				"        K.zero)"},
			{Name: "label", Text: "y(λk:num. &0)"},
			{Name: "summand", Text: "λy:((num → real) → num → num). λu:(num → num). " +
				"    «matrix»(y(λk:num. &0), u) * (c * G.coeff(λs:(num → real). COND(s = (λk:num. &0), u, y(s))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		E *Expr[Set[Fun[Nat, Nat]]],
		T *Arrow[Fun[Nat, Nat], SiteTensor[A, Nat]],
		G *Expr[SiteTensor[A, Fun[Nat, Real]]],
		L *Arrow2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]],
		Λ *Expr[Set[Fun[Nat, Nat]]],
		τ *Arrow[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]],
		c, d *Expr[A],
		y *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
		integers, isField, cIn, dIn, finiteΛ, atOrigin, chosen, entries, scaled, atTaps, tapCoefficient, separate Fact,
	) {
		ring := field.RingOn.Read(isField)
		label := a.TermAs[Fun[Nat, Nat]]("«label»")
		pack := a.TermAs[Fun[Nat, Nat]]("label_pair(label_pack(τ(«label»)), λk:num. 0)")
		support := a.Have(
			"a nonzero term makes y the letter word of its label at the origin, a member of E",
			"∀u:(num → num). «summand»(y, u) ≠ K.zero ⇒ «label» ∈ E ∧ y = L(«label»)",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, Nat]]("u")
				nonzero := b.Assume()
				laid := b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]](
					"λs:(num → real). COND(s = (λk:num. &0), u, y(s))")
				factors := b.Have(
					"both factors are nonzero, so G is nonzero at y with u laid at the origin",
					"«matrix»(«label», u) ≠ K.zero ∧ "+
						"G.coeff(λs:(num → real). COND(s = (λk:num. &0), u, y(s))) ≠ K.zero",
					By(
						nonzero,
						cIn,
						scaled.At(laid),
						entries.At(label, u),
						comm_ring.MulLeftZeroOn.Read(ring),
						comm_ring.MulRightZeroOn.Read(ring)))
				weight := b.Have(
					"so the label is in E and u is the pack of its choice",
					"«label» ∈ E ∧ u = label_pair(label_pack(τ(«label»)), λk:num. 0)",
					By(factors))
				_, t, tapped := b.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
					GroupPremises(factors, atTaps.At(laid)), "w", "t")
				empty := b.TermAs[Fun[Nat, Nat]]("λk:num. 0")
				packs := b.Have(
					"the two packs at the origin agree, so t is the label's choice",
					"t = τ(«label»)",
					By(
						tapped,
						weight,
						index_placement.LabelUnpackPair.At(t, empty),
						index_placement.LabelUnpackPair.At(τ.Apply(label), empty)))
				same := b.Have(
					"the taps separating the members, w is the label",
					"w = «label»",
					By(tapped, weight, packs, chosen.At(label), separate))
				b.Show(
					"so y is the letter word of its label at the origin",
					By(tapped, weight, same, atOrigin))
			}))
		a.Cases(a.TermAs[Bool]("«label» ∈ E ∧ y = L(«label»)"))
		a.When(
			"y is the letter word of x, its label at the origin, a member "+
				"of E: the one nonzero term is at the pack of τ(x), and it is c·d",
			func(b *Argument, lettered Fact) {
				parts := b.Conjuncts(
					lettered,
					"x is in E",
					"and y is the letter word of x")
				labelIn, letterWord := parts[0], parts[1]
				picked := b.Conjuncts(
					GroupPremises(labelIn, chosen.At(label)),
					"T(x)'s coefficient at τ(x) is in K",
					"and is not zero",
					"and the pack of τ(x) is in Λ")
				coefficientIn, coefficientNonzero, packIn := picked[0], picked[1], picked[2]
				one := b.Have(
					"the indicator reads one at y",
					"site_indicator(field_ring(K), E, L).coeff(y) = K.one",
					Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteCoeffDef)),
					By(lettered))
				tap := b.Have(
					"y with the pack of τ(x) at the origin is the tap of x and τ(x)",
					"(λs:(num → real). "+
						"    COND(s = (λk:num. &0), label_pair(label_pack(τ(«label»)), λk:num. 0), y(s))) = "+
						"«tap»(«label», τ(«label»))",
					By(letterWord))
				value := b.Have(
					"where G reads T(x)'s coefficient at τ(x)",
					"G.coeff(λs:(num → real). "+
						"        COND(s = (λk:num. &0), label_pair(label_pack(τ(«label»)), λk:num. 0), y(s))) = "+
						"T(«label»).coeff(τ(«label»))",
					tap.Rw(),
					By(labelIn, coefficientNonzero, tapCoefficient))
				inverse := b.Have(
					"T(x)'s coefficient at τ(x) has an inverse",
					"K.inv(T(«label»).coeff(τ(«label»))) * T(«label»).coeff(τ(«label»)) = K.one",
					By(coefficientIn, coefficientNonzero, field.MulLeftInverseOn.Read(isField)))
				term := b.Have(
					"so the term at the pack of τ(x) is c·d",
					"«summand»(y, label_pair(label_pack(τ(«label»)), λk:num. 0)) = c * d",
					value.Rw(),
					ByArith(
						ring,
						cIn,
						dIn,
						coefficientIn,
						coefficientNonzero,
						labelIn,
						field.InvIn.Read(isField),
						Scaled(b.TermAs[A]("c * d"), inverse)))
				others := b.Have(
					"the terms at the other labels vanish, the matrix being zero there",
					Statement{
						Binders:    "∀u:(num → num).",
						Hypotheses: []string{"u ∈ Λ ∧ u ≠ label_pair(label_pack(τ(«label»)), λk:num. 0)"},
						Conclusion: "«summand»(y, u) = K.zero",
					},
					By(scaled, comm_ring.MulLeftZeroOn.Read(ring)))
				terms := b.Have(
					"every term is integral",
					"∀u:(num → num). «summand»(y, u) ∈ «integral»",
					b.ForEach(func(u *Expr[Fun[Nat, Nat]]) Action {
						return By(entries.At(label, u), scaled, comm_ring.MulIn.Read(integers))
					}))
				b.Show(
					"so the sum is its term at the pack of τ(x), c·d",
					By(
						one,
						cIn,
						dIn,
						finiteΛ,
						packIn,
						terms,
						others,
						term,
						comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring)),
						comm_ring.MulIn.Read(ring),
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(integers)).At(
							Λ,
							pack,
							b.TermAs[Fun[Fun[Nat, Nat], A]]("«summand»(y)"))))
			})
		a.Otherwise(
			"y is not the letter word of its origin label in E: "+
				"the indicator reads zero, and every term vanishes",
			func(b *Argument, unlettered Fact) {
				zero := b.Have(
					"the indicator reads zero at y, a letter word being the letter word of its origin label",
					"site_indicator(field_ring(K), E, L).coeff(y) = K.zero",
					Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteCoeffDef)),
					By(unlettered, atOrigin))
				terms := b.Have(
					"every term vanishes, a nonzero one making y the letter word of its origin label",
					"∀u:(num → num). u ∈ Λ ⇒ «summand»(y, u) = K.zero",
					By(unlettered, support))
				b.Show(
					"so both sides are zero",
					By(
						zero,
						cIn,
						dIn,
						finiteΛ,
						terms,
						comm_ring.MulIn.Read(ring),
						comm_ring.MulRightZeroOn.Read(ring),
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(integers))))
			})
	}),
})}

// ConeOriginBackedRestriction — with every leg at the origin, the tensor with rear taps of a
// truncation, scaled by a c that makes the truncated bodies integral, is an integral restriction of
// the tensor sharing the letters: one matrix at the origin, sending the letter x there to c times
// the truncated body at x on the pack of its labels, takes the shared letters to it
// (site_tensor.RestrictionAtSite). Both are tensors on the sites, with the same labels off the
// origin (ConeOriginTensorsOnSites); the scaled tensor is integral (tensor_functional.ScaledIntegralOn), its nonzero
// coefficients being the truncated bodies' at the taps (ConeOriginTaps); and its coefficients are
// the matrix applied to the shared letters (ConeOriginLettersToTaps).
var ConeOriginBackedRestriction = coneOriginBackedRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginBackedRestriction",
	Key:  "prop_cc8b5fec15ca6c7a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀r:real. ∀c:A.",
		Hypotheses: []string{
			"field_on(K)",
			"comm_ring_on(«integers»)",
			"cone_context_on(K, ν, C)",
			"C.site = (λj:num. λk:num. &0)",
			"&0 < r",
			"cone_level(K, C, n)",
			"c ∈ K.carrier",
			"∀x:(num → num). ∀t:(num → num → num). " +
				"    x ∈ cone_assignments(C) ⇒ c * «truncated»(n, x).coeff(t) ∈ «integral»",
		},
		Conclusion: "site_restriction(«integers», " +
			"    cone_rear_sites(C, r), " +
			"    site_scale(field_ring(K), c, «backed»), " +
			"    site_indicator(field_ring(K), cone_assignments(C), «letters»))",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λx:(num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), x, label_pair(λk:num. 0, cone_rear_word(C, r, x, s)))"},
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "matrix", Text: "λv u:(num → num). " +
				"    COND(u ∈ cone_assignments(C) ∧ v = label_pair(label_pack(label_unpack(v)), λk:num. 0), " +
				"        c * «truncated»(n, u).coeff(label_unpack(v)), " +
				"        K.zero)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		c *Expr[A],
		isField, integers, context, atOrigin, positive, level, cIn, integralBodies Fact,
	) {
		ring := field.RingOn.Read(isField)
		siteSet := a.TermAs[Set[Fun[Nat, Real]]]("cone_rear_sites(C, r)")
		backed := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»")
		onSites := a.Conjuncts(
			GroupPremises(
				isField, integers, context, atOrigin, level, ConeOriginTensorsOnSites.At(K, ν, C, n, r)),
			"the tensor with rear taps is a tensor on the sites",
			"and is not zero",
			"the shared letters are an integral tensor on the sites",
			"and are not zero",
			"off the origin the two have the same labels",
			"the origin is a site",
			"where the letter of an assignment is the assignment")
		backedOn, sharedOn, sameLabels, originSite, letterAtOrigin :=
			onSites[0], onSites[2], onSites[4], onSites[5], onSites[6]
		taps := a.Conjuncts(
			GroupPremises(isField, context, atOrigin, positive, ConeOriginTaps.At(K, ν, C, n, r)),
			"a nonzero coefficient of the tensor with rear taps sits at "+
				"a tap of an assignment where its truncated body is not zero",
			"at such a tap the tensor reads the truncated body's coefficient",
			"the taps separate the assignments")
		atTaps, tapCoefficient, separate := taps[0], taps[1], taps[2]
		finiteAssignments := a.Conjuncts(
			GroupPremises(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)),
			"there are finitely many assignments",
			"and at least one")[0]
		nonzeroIntegral := a.Have(
			"c times a nonzero coefficient of the tensor with rear "+
				"taps is integral, being c times a truncated body's",
			"∀y:((num → real) → num → num). «backed».coeff(y) ≠ K.zero ⇒ c * «backed».coeff(y) ∈ «integral»",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("y")
				nonzero := b.Assume()
				x, t, tapped := b.Unpack2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
					GroupPremises(nonzero, atTaps.At(y)), "x", "t")
				tap := b.Conjuncts(
					tapped,
					"x is an assignment",
					"whose truncated body is not zero at t",
					"and y is the tap of x and t")
				xIn, nonzeroAt, isTap := tap[0], tap[1], tap[2]
				b.Show(
					"where the coefficient is the truncated body's at x and t, which c makes integral",
					isTap.Rw(),
					By(xIn, nonzeroAt, tapCoefficient.At(x, t), integralBodies.At(x, t)))
			}))
		scaledOn := a.Have(
			"so c times the tensor with rear taps is an integral tensor on the sites",
			"site_tensor_on(«integers», cone_rear_sites(C, r), site_scale(field_ring(K), c, «backed»))",
			By(
				isField,
				backedOn,
				cIn,
				nonzeroIntegral,
				tensor_functional.ScaledIntegralOn.At(K, ν, siteSet, backed, c)))
		labelsAtOrigin := a.Have(
			"at the origin the shared letters are the assignments",
			"site_indicator(field_ring(K), cone_assignments(C), «letters»).labels(λk:num. &0) = "+
				"cone_assignments(C)",
			Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteLabelsDef)),
			BySets())
		entries := a.Have(
			"the matrix has integral entries: c times a coefficient of a truncated body, or zero",
			"∀v u:(num → num). «matrix»(v, u) ∈ «integral»",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("v")
				u := b.FixAs[Fun[Nat, Nat]]("u")
				b.Show(
					"c makes the truncated body at an assignment u integral, and zero is integral",
					By(
						integralBodies.At(u, b.TermAs[Fun2[Nat, Nat, Nat]]("label_unpack(v)")),
						comm_ring.ZeroIn.Read(ring)))
			}))
		formula := a.Have(
			"c times the tensor with rear taps is the matrix at the origin applied to the shared letters",
			"∀y:((num → real) → num → num). "+
				"    site_scale(field_ring(K), c, «backed»).coeff(y) = "+
				"    module_sum(«integers».add, "+
				"        «integers».zero, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»).labels(λk:num. &0), "+
				"        λu:(num → num). "+
				"            «matrix»(y(λk:num. &0), u) * "+
				"            site_indicator(field_ring(K), cone_assignments(C), «letters»).coeff( "+
				"                λs:(num → real). COND(s = (λk:num. &0), u, y(s))))",
			a.ForEach(func(y *Expr[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]) Action {
				return Chain(
					labelsAtOrigin.Rw(),
					Simp(Fwd(site_tensor.SiteScaleCoeff)),
					By(
						integers,
						isField,
						cIn,
						finiteAssignments,
						letterAtOrigin,
						entries,
						atTaps,
						tapCoefficient,
						separate,
						ConeOriginLettersToTaps.At(
							K,
							ν,
							a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
							a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«truncated»(n)"),
							backed,
							a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«letters»"),
							c,
							y)))
			}))
		a.Show(
			"one matrix at the origin takes the shared letters to c times the tensor with rear taps",
			By(
				scaledOn,
				sharedOn,
				originSite,
				sameLabels,
				site_tensor.SiteScaleLabels,
				entries,
				formula,
				site_tensor.RestrictionAtSite.Read(integers).At(
					siteSet,
					a.TermAs[Fun[Nat, Real]]("λk:num. &0"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, «backed»)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
						"site_indicator(field_ring(K), cone_assignments(C), «letters»)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«matrix»"))))
	}),
})}

// ConeOriginSharedRestriction — with every leg at the origin, the tensor sharing the letters scaled
// by c·d is an integral restriction of the tensor with rear taps of a truncation scaled by c, when
// c makes the truncated bodies integral and τ(x) picks for each assignment x a choice where the
// truncated body at x is not zero and d over that coefficient is integral: one matrix at the
// origin, sending the letter x there to d over the coefficient on the pack of τ(x), takes c times
// the tensor with rear taps to it (site_tensor.RestrictionAtSite). c times the tensor with rear
// taps is integral, being a restriction of the shared letters (ConeOriginBackedRestriction); c·d
// is integral, being c times a chosen coefficient times d over it; the taps separate the
// assignments, so τ(x) is a nonzero choice of the body at x alone (ConeOriginTaps), and c·d times
// the shared letters is the matrix applied to c times the tensor with rear taps
// (ConeOriginTapsToLetters).
var ConeOriginSharedRestriction = coneOriginSharedRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginSharedRestriction",
	Key:  "prop_bf27e825ad01d77",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀n:num. " +
			"∀r:real. " +
			"∀c d:A. " +
			"∀τ:((num → num) → num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"comm_ring_on(«integers»)",
			"cone_context_on(K, ν, C)",
			"C.site = (λj:num. λk:num. &0)",
			"&0 < r",
			"cone_level(K, C, n)",
			"c ∈ K.carrier",
			"∀x:(num → num). ∀t:(num → num → num). " +
				"    x ∈ cone_assignments(C) ⇒ c * «truncated»(n, x).coeff(t) ∈ «integral»",
			"d ∈ K.carrier",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    «truncated»(n, x).coeff(τ(x)) ≠ K.zero ∧ " +
				"    d * K.inv(«truncated»(n, x).coeff(τ(x))) ∈ «integral»",
		},
		Conclusion: "site_restriction(«integers», " +
			"    cone_rear_sites(C, r), " +
			"    site_scale(field_ring(K), " +
			"        c * d, " +
			"        site_indicator(field_ring(K), cone_assignments(C), «letters»)), " +
			"    site_scale(field_ring(K), c, «backed»))",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λx:(num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), x, label_pair(λk:num. 0, cone_rear_word(C, r, x, s)))"},
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), label_pair(label_pack(t), λk:num. 0), «letters»(x, s))"},
			{Name: "matrix", Text: "λv u:(num → num). " +
				"    COND(v ∈ cone_assignments(C) ∧ u = label_pair(label_pack(τ(v)), λk:num. 0), " +
				"        d * K.inv(«truncated»(n, v).coeff(τ(v))), " +
				"        K.zero)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		c, d *Expr[A],
		τ *Arrow[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]],
		isField, integers, context, atOrigin, positive, level, cIn, integralBodies, dIn, chosen Fact,
	) {
		ring := field.RingOn.Read(isField)
		onLegs := a.Unfolded(level, cone_context.ConeLevelDef)
		siteSet := a.TermAs[Set[Fun[Nat, Real]]]("cone_rear_sites(C, r)")
		backed := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»")
		shared := a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
			"site_indicator(field_ring(K), cone_assignments(C), «letters»)")
		onSites := a.Conjuncts(
			GroupPremises(
				isField, integers, context, atOrigin, level, ConeOriginTensorsOnSites.At(K, ν, C, n, r)),
			"the tensor with rear taps is a tensor on the sites",
			"and is not zero",
			"the shared letters are an integral tensor on the sites",
			"and are not zero",
			"off the origin the two have the same labels",
			"the origin is a site",
			"where the letter of an assignment is the assignment")
		backedOn, sharedOn, sameLabels, originSite, letterAtOrigin :=
			onSites[0], onSites[2], onSites[4], onSites[5], onSites[6]
		taps := a.Conjuncts(
			GroupPremises(isField, context, atOrigin, positive, ConeOriginTaps.At(K, ν, C, n, r)),
			"a nonzero coefficient of the tensor with rear taps sits at "+
				"a tap of an assignment where its truncated body is not zero",
			"at such a tap the tensor reads the truncated body's coefficient",
			"the taps separate the assignments")
		atTaps, tapCoefficient, separate := taps[0], taps[1], taps[2]
		scaledBackedOn := a.Have(
			"c times the tensor with rear taps, a restriction of "+
				"the shared letters, is an integral tensor on the sites",
			"site_tensor_on(«integers», cone_rear_sites(C, r), site_scale(field_ring(K), c, «backed»))",
			By(
				isField,
				integers,
				context,
				atOrigin,
				positive,
				level,
				cIn,
				integralBodies,
				ConeOriginBackedRestriction.At(K, ν, C, n, r, c),
				site_tensor.RestrictionOn.Read(integers)))
		picked := a.Have(
			"τ(x) is a nonzero choice of the truncated body at "+
				"x, whose pack is a label of the tensor at the origin",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)"},
				Conclusion: "«truncated»(n, x).coeff(τ(x)) ∈ K.carrier ∧ " +
					"«truncated»(n, x).coeff(τ(x)) ≠ K.zero ∧ " +
					"label_pair(label_pack(τ(x)), λk:num. 0) ∈ «backed».labels(λk:num. &0)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				nonzero := b.Have(
					"the truncated body at x is not zero at τ(x)",
					"«truncated»(n, x).coeff(τ(x)) ≠ K.zero",
					By(xIn, chosen.At(x)))
				tapValue := b.Have(
					"so neither is the tensor with rear taps at the tap of x and τ(x)",
					"«backed».coeff(«tap»(x, τ(x))) ≠ K.zero",
					By(xIn, nonzero, tapCoefficient.At(x, τ.Apply(x))))
				inK := b.Have(
					"its coefficient at τ(x) lies in K, the truncated body at x being a tensor on the legs",
					"«truncated»(n, x).coeff(τ(x)) ∈ K.carrier",
					By(
						xIn,
						onLegs.At(x),
						site_tensor.OnCoeffIn.Read(ring).At(
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
							τ.Apply(x))))
				label := b.Have(
					"and the tap's label at the origin, the pack of τ(x), is a label of the tensor there",
					"label_pair(label_pack(τ(x)), λk:num. 0) ∈ «backed».labels(λk:num. &0)",
					By(
						backedOn,
						tapValue,
						site_tensor.NonzeroAtLabels.At(
							b.TermAs[RingOps[A]]("field_ring(K)"),
							siteSet,
							backed,
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("«tap»(x, τ(x))"),
							b.TermAs[Fun[Nat, Real]]("λk:num. &0"))))
				b.Show(
					"its coefficient lies in K and is not zero, and its pack is a label at the origin",
					By(inK, nonzero, label))
			}))
		productIntegral := a.Have(
			"c·d is integral: at an assignment e it is c times the chosen "+
				"coefficient of the truncated body, times d over that coefficient",
			"c * d ∈ «integral»",
			Derive(func(b *Argument) {
				e, eIn := b.ObtainAs[Fun[Nat, Nat]](
					"an assignment e",
					"∃e:num → num. e ∈ cone_assignments(C)",
					BySets(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)))
				coefficient := b.Conjuncts(
					GroupPremises(eIn, picked.At(e)),
					"the chosen coefficient at e lies in K",
					"and is not zero",
					"and its pack is a label at the origin")
				coefficientIn, coefficientNonzero := coefficient[0], coefficient[1]
				inverse := b.Have(
					"the chosen coefficient has an inverse",
					"K.inv(«truncated»(n, e).coeff(τ(e))) * «truncated»(n, e).coeff(τ(e)) = K.one",
					By(coefficientIn, coefficientNonzero, field.MulLeftInverseOn.Read(isField)))
				factored := b.Have(
					"so c·d is the product of the two",
					"c * d = (c * «truncated»(n, e).coeff(τ(e))) * (d * K.inv(«truncated»(n, e).coeff(τ(e))))",
					ByArith(
						ring,
						cIn,
						dIn,
						coefficientIn,
						coefficientNonzero,
						field.InvIn.Read(isField),
						Scaled(b.TermAs[A]("c * d"), inverse)))
				b.Show(
					"both integral, and the integral elements are closed under products",
					factored.Rw(),
					By(eIn, integralBodies.At(e, τ.Apply(e)), chosen.At(e), comm_ring.MulIn.Read(integers)))
			}))
		productIn := a.Have(
			"so c·d lies in K",
			"c * d ∈ K.carrier",
			By(productIntegral))
		sharedIntegral := a.Have(
			"c·d times a nonzero coefficient of the shared letters, which is one, is integral",
			Statement{
				Binders: "∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"site_indicator(field_ring(K), cone_assignments(C), «letters»).coeff(y) ≠ K.zero",
				},
				Conclusion: "(c * d) * site_indicator(field_ring(K), cone_assignments(C), «letters»).coeff(y) ∈ " +
					"«integral»",
			},
			Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteCoeffDef)),
			By(productIntegral, productIn, comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring))))
		scaledSharedOn := a.Have(
			"c·d times the shared letters is an integral tensor on the sites",
			"site_tensor_on(«integers», "+
				"    cone_rear_sites(C, r), "+
				"    site_scale(field_ring(K), "+
				"        c * d, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»)))",
			By(
				isField,
				sharedOn,
				tensor_functional.IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν),
				productIn,
				sharedIntegral,
				tensor_functional.ScaledIntegralOn.At(K, ν, siteSet, shared, a.TermAs[A]("c * d"))))
		entries := a.Have(
			"the matrix has integral entries: d over a chosen coefficient, or zero",
			"∀v u:(num → num). «matrix»(v, u) ∈ «integral»",
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Nat]]("v")
				b.FixAs[Fun[Nat, Nat]]("u")
				b.Show(
					"d over the chosen coefficient at an assignment v is integral, and zero is integral",
					By(chosen.At(v), comm_ring.ZeroIn.Read(ring)))
			}))
		scaledIn := a.Have(
			"c times a coefficient of the tensor with rear taps is integral",
			"∀z:((num → real) → num → num). c * «backed».coeff(z) ∈ «integral»",
			a.ForEach(func(z *Expr[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]) Action {
				return By(
					scaledBackedOn,
					site_tensor.OnCoeffIn.Read(integers).At(
						siteSet,
						a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, «backed»)"),
						z),
					site_tensor.SiteScaleCoeff.At(a.TermAs[RingOps[A]]("field_ring(K)"), c, backed, z))
			}))
		labelsFinite := a.Have(
			"the tensor with rear taps has finitely many labels at the origin",
			"finite(«backed».labels(λk:num. &0))",
			By(backedOn, site_tensor.OnLabelsFinite))
		formula := a.Have(
			"c·d times the shared letters is the matrix at the "+
				"origin applied to c times the tensor with rear taps",
			"∀y:((num → real) → num → num). "+
				"    site_scale(field_ring(K), "+
				"        c * d, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»)).coeff(y) = "+
				"    module_sum(«integers».add, "+
				"        «integers».zero, "+
				"        site_scale(field_ring(K), c, «backed»).labels(λk:num. &0), "+
				"        λu:(num → num). "+
				"            «matrix»(y(λk:num. &0), u) * "+
				"            site_scale(field_ring(K), c, «backed»).coeff( "+
				"                λs:(num → real). COND(s = (λk:num. &0), u, y(s))))",
			a.ForEach(func(y *Expr[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]) Action {
				return Chain(
					Simp(Fwd(site_tensor.SiteScaleCoeff), Fwd(site_tensor.SiteScaleLabels)),
					By(
						integers,
						isField,
						cIn,
						dIn,
						labelsFinite,
						letterAtOrigin,
						picked,
						entries,
						scaledIn,
						atTaps,
						tapCoefficient,
						separate,
						ConeOriginTapsToLetters.At(
							K,
							ν,
							a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
							a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«truncated»(n)"),
							backed,
							a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«letters»"),
							a.TermAs[Set[Fun[Nat, Nat]]]("«backed».labels(λk:num. &0)"),
							τ,
							c,
							d,
							y)))
			}))
		a.Show(
			"one matrix at the origin takes c times the tensor with rear taps to c·d times the shared letters",
			By(
				scaledSharedOn,
				scaledBackedOn,
				originSite,
				sameLabels,
				site_tensor.SiteScaleLabels,
				entries,
				formula,
				site_tensor.RestrictionAtSite.Read(integers).At(
					siteSet,
					a.TermAs[Fun[Nat, Real]]("λk:num. &0"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
						"site_scale(field_ring(K), c * d, site_indicator(field_ring(K), cone_assignments(C), «letters»))"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, «backed»)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«matrix»"))))
	}),
})}

// ConeOriginValueBetween — with every leg at the origin, the value at a positive radius r of a
// truncation lies between ν(h) and -ν(g), when g makes the truncated bodies integral and h over the
// coefficient of each truncated body at its choice τ(x) is integral. The value is p at the tensor
// with rear taps less p at the shared letters (ConeBackedValueTruncation,
// ConeSharedLettersValue); g times the first is a restriction of the second
// (ConeOriginBackedRestriction) and g·h times the second a restriction of g times the first
// (ConeOriginSharedRestriction); p does not increase under an integral restriction and is ν(a)
// more at a tensor scaled by a (tensor_functional.ScaledTensorValue), and ν(g·h) = ν(g) + ν(h).
var ConeOriginValueBetween = coneOriginValueBetweenThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginValueBetween",
	Key:  "prop_ae0b20b21444a7c0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀n:num. " +
			"∀r:real. " +
			"∀g h:A. " +
			"∀τ:((num → num) → num → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"C.site = (λj:num. λk:num. &0)",
			"&0 < r",
			"cone_level(K, C, n)",
			"g ∈ K.carrier ∧ g ≠ K.zero",
			"∀x:(num → num). ∀t:(num → num → num). " +
				"    x ∈ cone_assignments(C) ⇒ g * «truncated»(n, x).coeff(t) ∈ «integral»",
			"h ∈ K.carrier ∧ h ≠ K.zero",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    «truncated»(n, x).coeff(τ(x)) ≠ K.zero ∧ " +
				"    h * K.inv(«truncated»(n, x).coeff(τ(x))) ∈ «integral»",
		},
		Conclusion: "ν(h) ≤ cone_backed_value(K, p, cone_truncate(K, n, C), r) ∧ " +
			"cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ -ν(g)",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λx:(num → num). λs:(num → real). " +
				"    COND(s = (λk:num. &0), x, label_pair(λk:num. 0, cone_rear_word(C, r, x, s)))"},
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		g, h *Expr[A],
		τ *Arrow[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		atOrigin, positive, level, gFacts, gIntegral, hFacts, chosen Fact,
	) {
		logAbs := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(logAbs)
		ring := field.RingOn.Read(isField)
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(logAbs, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		gParts := a.Conjuncts(
			gFacts,
			"g lies in K",
			"and is not zero")
		gIn, gNonzero := gParts[0], gParts[1]
		hParts := a.Conjuncts(
			hFacts,
			"h lies in K",
			"and is not zero")
		hIn, hNonzero := hParts[0], hParts[1]
		gMember, hMember := a.MemberOf[on.K](g, gIn), a.MemberOf[on.K](h, hIn)
		rearSites := a.Conjuncts(
			ConeRearSites.At(C, r),
			"the rear sites are finitely many",
			"points of the plane",
			"and not none")
		sitesInPlane, nonempty := rearSites[1], rearSites[2]
		siteSet := a.TermAs[Set[Fun[Nat, Real]]]("cone_rear_sites(C, r)")
		backed := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»")
		shared := a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
			"site_indicator(field_ring(K), cone_assignments(C), «letters»)")
		scaledBacked := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), g, «backed»)")
		scaledShared := a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
			"site_scale(field_ring(K), g * h, site_indicator(field_ring(K), cone_assignments(C), «letters»))")
		onSites := a.Conjuncts(
			GroupPremises(
				isField, integers, context, atOrigin, level, ConeOriginTensorsOnSites.At(K, ν, C, n, r)),
			"the tensor with rear taps is a tensor on the sites",
			"and is not zero",
			"the shared letters are an integral tensor on the sites",
			"and are not zero",
			"off the origin the two have the same labels",
			"the origin is a site",
			"where the letter of an assignment is the assignment")
		backedOn, backedNonzero, sharedIntegral, sharedNonzero :=
			onSites[0], onSites[1], onSites[2], onSites[3]
		operations := tensor_functional.IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν)
		sharedOn := a.Have(
			"the shared letters are a tensor over K on the sites",
			"site_tensor_on(field_ring(K), "+
				"    cone_rear_sites(C, r), "+
				"    site_indicator(field_ring(K), cone_assignments(C), «letters»))",
			By(sharedIntegral, operations))
		productIn := a.Have(
			"g·h lies in K and is not zero",
			"g * h ∈ K.carrier ∧ g * h ≠ K.zero",
			ByArith(isField, gIn, gNonzero, hIn, hNonzero, At(comm_ring.MulIn.Read(ring), g, h)))
		productMember := a.MemberOf[on.K](
			a.TermAs[A]("g * h"),
			a.Conjuncts(
				productIn,
				"g·h lies in K",
				"and is not zero")[0])
		backedRestricted := a.Have(
			"g times the tensor with rear taps is a restriction of the shared letters",
			"site_restriction(«integers», "+
				"    cone_rear_sites(C, r), "+
				"    site_scale(field_ring(K), g, «backed»), "+
				"    site_indicator(field_ring(K), cone_assignments(C), «letters»))",
			By(
				isField,
				integers,
				context,
				atOrigin,
				positive,
				level,
				gIn,
				gIntegral,
				ConeOriginBackedRestriction.At(K, ν, C, n, r, g)))
		sharedRestricted := a.Have(
			"g·h times the shared letters is a restriction of g times the tensor with rear taps",
			"site_restriction(«integers», "+
				"    cone_rear_sites(C, r), "+
				"    site_scale(field_ring(K), "+
				"        g * h, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»)), "+
				"    site_scale(field_ring(K), g, «backed»))",
			By(
				isField,
				integers,
				context,
				atOrigin,
				positive,
				level,
				gIn,
				gIntegral,
				hIn,
				chosen,
				ConeOriginSharedRestriction.At(K, ν, C, n, r, g, h, τ)))
		scaledBackedInt := a.Have(
			"so g times the tensor with rear taps is an integral tensor on the sites",
			"site_tensor_on(«integers», cone_rear_sites(C, r), site_scale(field_ring(K), g, «backed»))",
			By(backedRestricted, site_tensor.RestrictionOn.Read(integers)))
		scaledSharedInt := a.Have(
			"and so is g·h times the shared letters",
			"site_tensor_on(«integers», "+
				"    cone_rear_sites(C, r), "+
				"    site_scale(field_ring(K), "+
				"        g * h, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»)))",
			By(sharedRestricted, site_tensor.RestrictionOn.Read(integers)))
		scaledBackedOn := a.Have(
			"both are tensors over K on the sites: g times the tensor with rear taps",
			"site_tensor_on(field_ring(K), cone_rear_sites(C, r), site_scale(field_ring(K), g, «backed»))",
			By(scaledBackedInt, operations))
		scaledSharedOn := a.Have(
			"and g·h times the shared letters",
			"site_tensor_on(field_ring(K), "+
				"    cone_rear_sites(C, r), "+
				"    site_scale(field_ring(K), "+
				"        g * h, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»)))",
			By(scaledSharedInt, operations))
		neitherZero := a.Have(
			"neither is zero",
			"site_nonzero(field_ring(K), "+
				"    site_scale(field_ring(K), "+
				"        g * h, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»))) ∧ "+
				"site_nonzero(field_ring(K), site_scale(field_ring(K), g, «backed»))",
			Derive(func(b *Argument) {
				atLetterWord := b.Have(
					"g·h times the shared letters is a nonzero tensor scaled by a nonzero element of a field",
					"site_nonzero(field_ring(K), "+
						"    site_scale(field_ring(K), "+
						"        g * h, "+
						"        site_indicator(field_ring(K), cone_assignments(C), «letters»)))",
					By(
						sharedOn,
						sharedNonzero,
						productIn,
						site_tensor.SiteScaleNonzero.Read(field.FieldIntegralDomain.Read(isField)).At(
							siteSet,
							shared,
							productMember)))
				b.Show(
					"and g times the tensor with rear taps, of which it is a restriction, is not zero either",
					By(atLetterWord, sharedRestricted, operations, site_tensor.RestrictionNonzero.Read(integers)))
			}))
		scaledNonzero := a.Conjuncts(
			neitherZero,
			"g·h times the shared letters is not zero",
			"nor is g times the tensor with rear taps")
		scaledSharedNonzero, scaledBackedNonzero := scaledNonzero[0], scaledNonzero[1]
		backedValue := a.Have(
			"p at g times the tensor with rear taps is ν(g) more than at the tensor",
			"p(site_scale(field_ring(K), g, «backed»)) = ν(g) + p(«backed»)",
			By(
				functional,
				sitesInPlane,
				nonempty,
				backedOn,
				backedNonzero,
				gIn,
				gNonzero,
				scaledBackedInt,
				tensor_functional.ScaledTensorValue.At(K, ν, p, siteSet, backed, g)))
		sharedValue := a.Have(
			"p at g·h times the shared letters is ν(g·h) more than at the shared letters",
			"p(site_scale(field_ring(K), "+
				"        g * h, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»))) = "+
				"ν(g * h) + p(site_indicator(field_ring(K), cone_assignments(C), «letters»))",
			By(
				functional,
				sitesInPlane,
				nonempty,
				sharedOn,
				sharedNonzero,
				productIn,
				scaledSharedInt,
				tensor_functional.ScaledTensorValue.At(K, ν, p, siteSet, shared, a.TermAs[A]("g * h"))))
		additive := a.Have(
			"and ν adds on the product of g and h",
			"ν(g * h) = ν(g) + ν(h)",
			By(gNonzero, hNonzero, ultrametric_log_abs.LogAbsProduct.Read(logAbs).At(gMember, hMember)))
		backedAtMost := a.Have(
			"p does not increase from the shared letters to "+
				"their restriction, g times the tensor with rear taps",
			"p(site_scale(field_ring(K), g, «backed»)) ≤ "+
				"p(site_indicator(field_ring(K), cone_assignments(C), «letters»))",
			By(
				sitesInPlane,
				nonempty,
				scaledBackedOn,
				scaledBackedNonzero,
				sharedOn,
				sharedNonzero,
				tensor_functional.IntegralRestrictionSimultaneous.At(K, ν, siteSet, scaledBacked, shared),
				backedRestricted,
				tensor_functional.TensorFunctionalRestriction.Read(functional).At(siteSet, scaledBacked, shared)))
		sharedAtMost := a.Have(
			"nor from g times the tensor with rear taps to its restriction, g·h times the shared letters",
			"p(site_scale(field_ring(K), "+
				"        g * h, "+
				"        site_indicator(field_ring(K), cone_assignments(C), «letters»))) ≤ "+
				"p(site_scale(field_ring(K), g, «backed»))",
			By(
				sitesInPlane,
				nonempty,
				scaledSharedOn,
				scaledSharedNonzero,
				scaledBackedOn,
				scaledBackedNonzero,
				tensor_functional.IntegralRestrictionSimultaneous.At(K, ν, siteSet, scaledShared, scaledBacked),
				sharedRestricted,
				tensor_functional.TensorFunctionalRestriction.Read(functional).At(
					siteSet, scaledShared, scaledBacked)))
		value := a.Have(
			"the value is p at the tensor with rear taps less "+
				"the rear reference, which is p at the shared letters",
			"cone_backed_value(K, p, cone_truncate(K, n, C), r) = "+
				"p(«backed») - p(site_indicator(field_ring(K), cone_assignments(C), «letters»))",
			Derive(func(b *Argument) {
				alphabets := b.Have(
					"each variable has a finite nonempty alphabet",
					"∀i:num. i < C.arity ⇒ finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅",
					By(cone_context.ConeAlphabets.Read(context)))
				b.Show(
					"so the shared letters are priced at the rear reference, which the value subtracts",
					ByArith(
						ConeBackedValueTruncation.At(K, p, C, n, r),
						GroupPremises(functional, alphabets, ConeSharedLettersValue.At(K, ν, p, C, r))))
			}))
		a.Show(
			"so ν(g) + ν(h) + p(shared) ≤ ν(g) + p(backed) ≤ "+
				"p(shared), and the value lies between ν(h) and -ν(g)",
			ByArith(value, backedValue, sharedValue, additive, backedAtMost, sharedAtMost))
	}),
})}

// ConeOriginValueBounded — a context whose legs have finitely many labels, its legs all moved to
// the origin, has its value at the radius r between two constants for all r > 0. With the legs at
// the origin the context is still a context, with the assignments, bodies and legs of C; at a
// level N where its truncated bodies are nonzero tensors on the legs, ConeCommonScalings gives g, h
// and τ, and ConeOriginValueBetween puts the value of the truncation at N between ν(h) and -ν(g)
// at every radius. Every leg having finitely many labels, each body is its own truncation, so it
// is nonzero and the truncation has the value of the context (ConeFiniteLegsValue).
var ConeOriginValueBounded = coneOriginValueBoundedThm{family.Add(registry.ProofEntry{
	Name: "ConeOriginValueBounded",
	Key:  "prop_d5915c8de0bbaf4c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
		},
		Conclusion: "∃c d:real. ∀r:real. " +
			"    &0 < r ⇒ c ≤ cone_backed_value(K, p, «placed», r) ∧ cone_backed_value(K, p, «placed», r) ≤ d",
		Abbrev: Abbrev{
			{Name: "placed", Text: "cone_place(C, λj:num. λk:num. &0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		functional Fact,
		context cone_context.ConeContextFact[on.K],
		finiteLegs Fact,
	) {
		placed := a.TermAs[ConeContext[A]]("«placed»")
		placedContext := a.Have(
			"with every leg at the origin, a point of the plane, C is still a context",
			"cone_context_on(K, ν, «placed»)",
			By(context, euclidean.OriginInPlane, cone_context.ConePlaceContext))
		kept := a.Have(
			"moving the legs keeps the assignments, the bodies and the legs",
			"cone_assignments(«placed») = cone_assignments(C) ∧ "+
				"«placed».body = C.body ∧ "+
				"«placed».legs = C.legs",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(cone_context.ConePlaceDef)),
			Basic())
		atOrigin := a.Have(
			"and puts every leg at the origin",
			"«placed».site = (λj:num. λk:num. &0)",
			Simp(Fwd(cone_context.ConePlaceDef)),
			Refl())
		N, eventual := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N")
		level := a.Have(
			"from some level N on every level is one of C, N among them",
			"cone_level(K, C, N)",
			By(eventual.At(N), nat_order.LessEqRefl))
		placedLevel := a.Have(
			"so N is a level of the moved context, which has the assignments, bodies and legs of C",
			"cone_level(K, «placed», N)",
			By(level, kept, cone_context.ConeLevelDef))
		truncatedLegs := a.Unfolded(placedLevel, cone_context.ConeLevelDef)
		placedFinite := a.Have(
			"the legs of the moved bodies have finitely many labels",
			"cone_finite_legs(«placed»)",
			By(finiteLegs, kept, cone_context.ConeFiniteLegsDef))
		placedNonzero := a.Have(
			"so each moved body, its own truncation, is not zero",
			"∀x:(num → num). x ∈ cone_assignments(«placed») ⇒ site_nonzero(field_ring(K), «placed».body(x))",
			By(
				truncatedLegs,
				a.Unfolded(placedFinite, cone_context.ConeFiniteLegsDef),
				tensor_family.SiteTruncateFinite))
		g, h, τ, scalings := a.Unpack3As[A, A, Fun[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]]](
			GroupPremises(functional, placedContext, placedLevel, ConeCommonScalings.At(K, ν, p, placed, N)),
			"g",
			"h",
			"τ")
		sameValue := a.Conjuncts(
			GroupPremises(placedNonzero, placedFinite, ConeFiniteLegsValue.At(K, p, placed)),
			"each truncated body is the body",
			"each truncation has the value of the moved context",
			"which is its value at the radius")[1]
		a.Take(a.TermAs[Real]("ν(h)"))
		a.Take(a.TermAs[Real]("-ν(g)"))
		a.Show(
			"at every positive radius the value of the truncation at N lies between ν(h) and -ν(g)",
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				positive := b.Assume()
				b.Show(
					"and the truncation has the value of the moved context",
					By(
						sameValue.At(N, r),
						GroupPremises(
							functional,
							placedContext,
							atOrigin,
							positive,
							placedLevel,
							scalings,
							ConeOriginValueBetween.At(K, ν, p, placed, N, r, g, h, τ))))
			}))
	}),
})}
