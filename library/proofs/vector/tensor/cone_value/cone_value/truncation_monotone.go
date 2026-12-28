// truncation_monotone.go — the tensor with rear taps of a truncation, up to the last member: the
// value of the truncations of a context at a radius does not decrease with the level. Two contexts
// with the same variables, sites and bodies have one tensor with rear taps. The tensor with rear
// taps at a lower level is the one at a higher level cut down to its labels, since truncating,
// grouping at sites, multiplying by one tensor and summing a family of one format all keep such a
// cut; at both levels it is a nonzero tensor on the finitely many sites of the legs, the rear
// points of the sectors and the origin; and a projection onto sub-labels at the sites of a finite
// set is an integral restriction, where the functional does not increase.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeBackedTruncation — the tensor with rear taps of a truncation of a
// context: the truncation keeps the variables, alphabets, sectors and sites,
// so it has the assignments and the rear words of the context, and its term at
// an assignment is the truncated body grouped at the sites.
var ConeBackedTruncation = coneBackedTruncationThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedTruncation",
	Key:  "prop_acea47f28000e3d8",
	Reading: "The tensor with rear taps of the truncation at level k is the sum over the " +
		"assignments of the truncated body grouped at the sites, times the basis tensor of its rear word.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀k:num. ∀r:real.",
		Conclusion: "cone_backed(K, cone_truncate(K, k, C), r) = " +
			"site_family_sum(field_ring(K), " +
			"    cone_assignments(C), " +
			"    λx:(num → num). " +
			"        site_product(field_ring(K), " +
			"            site_group(field_ring(K), «truncated»(k, x), C.site), " +
			"            site_word(field_ring(K), «word», cone_rear_word(C, r, x))))",
		Abbrev: Abbrev{
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		k *Expr[Nat],
		r *Expr[Real],
	) {
		a.Show(
			"both sides are the same sum once the truncation's fields are read",
			Simp(
				Fwd(ConeBackedDef),
				Fwd(cone_context.ConeTruncateDef),
				Fwd(cone_context.ConeTermDef),
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(ConeRearWordDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef)),
			Refl())
	}),
})}

// ConeBackedValueTruncation — the value of a truncation of a context is p at its tensor with rear
// taps less the rear reference of the context: the truncation keeps the variables, their
// alphabets and their sectors.
var ConeBackedValueTruncation = coneBackedValueTruncationThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedValueTruncation",
	Key:  "prop_6ad3130d4b9d4bed",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀n:num. " +
			"∀r:real.",
		Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, C), r) = " +
			"p(cone_backed(K, cone_truncate(K, n, C), r)) - cone_rear_reference(C, r)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
	) {
		a.Show(
			"the truncation keeps the variables, alphabets and sectors",
			Simp(
				Fwd(ConeBackedValueDef),
				Fwd(ConeRearReferenceDef),
				Fwd(cone_context.ConeTruncateDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef)),
			Basic())
	}),
})}

// ConeBackedCut — between two levels of truncation, the tensor with rear taps
// at the lower level is the one at the higher level cut down to its labels:
// at each assignment the truncated body at the lower level is the one at the
// higher level cut down to its labels, and grouping at the sites and the
// product with the basis tensor of the rear word keep that; the summands at
// the lower level share one format, the bodies having one, so the sums over
// the assignments keep it too.
var ConeBackedCut = coneBackedCutThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedCut",
	Key:  "prop_a0df31273bcc8df",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀n m:num. ∀r:real.",
		Hypotheses: []string{
			"n ≤ m",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ C.body(x).labels = C.body(y).labels",
		},
		Conclusion: "site_cut(cone_backed(K, cone_truncate(K, n, C), r), " +
			"    cone_backed(K, cone_truncate(K, m, C), r))",
		Abbrev: Abbrev{
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "summand", Text: "λk:num. λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), «truncated»(k, x), C.site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(C, r, x)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		n, m *Expr[Nat],
		r *Expr[Real],
		lower, format Fact,
	) {
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		uniform := a.Have(
			"at the lower level the summands share one format, the bodies having one",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«summand»(n, x).labels = «summand»(n, y).labels",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				y := b.FixAs[Fun[Nat, Nat]]()
				both := b.Assume()
				same := b.Have(
					"the bodies at x and y have the same labels",
					"C.body(x).labels = C.body(y).labels",
					By(format.At(x, y), both))
				b.Show(
					"a summand's labels read its body's labels only",
					Simp(
						Fwd(site_tensor.SiteProductDef),
						Fwd(index_placement.SiteGroupDef),
						Fwd(site_tensor.SiteWordDef),
						Fwd(tensor_family.SiteTruncateDef),
						Fwd(site_tensor.SiteLabelsDef)),
					same.Rw(),
					Basic())
			}))
		perTerm := a.Have(
			"at each assignment the summand at n is the summand at m cut down to its labels",
			"∀x:(num → num). site_cut(«summand»(n, x), «summand»(m, x))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]()
				low := b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)")
				high := b.TermAs[SiteTensor[A, Nat]]("«truncated»(m, x)")
				truncated := b.Have(
					"the body truncated at n is the body truncated at m cut down to its labels",
					"site_cut(«truncated»(n, x), «truncated»(m, x))",
					By(lower, At(tensor_family.SiteTruncateCut, F, n, m, b.TermAs[SiteTensor[A, Nat]]("C.body(x)"))))
				grouped := b.Have(
					"so is its grouping at the sites",
					"site_cut(site_group(field_ring(K), «truncated»(n, x), C.site), "+
						"    site_group(field_ring(K), «truncated»(m, x), C.site))",
					By(
						truncated,
						At(index_placement.GroupCut, F, low, high, b.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"))))
				b.Show(
					"and so is its product with the basis tensor of the rear word",
					By(
						grouped,
						At(site_tensor.SiteProductCut,
							F,
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]](
								"site_group(field_ring(K), «truncated»(n, x), C.site)"),
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]](
								"site_group(field_ring(K), «truncated»(m, x), C.site)"),
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]](
								"site_word(field_ring(K), «word», cone_rear_word(C, r, x))"))))
			}))
		sums := a.Have(
			"so the sums of the summands over the assignments keep it",
			"site_cut(site_family_sum(field_ring(K), cone_assignments(C), «summand»(n)), "+
				"    site_family_sum(field_ring(K), cone_assignments(C), «summand»(m)))",
			By(
				uniform,
				perTerm,
				At(tensor_family.SiteFamilySumCut,
					F,
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«summand»(n)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«summand»(m)"))))
		a.Show(
			"and these sums are the tensors with rear taps of the truncations",
			By(sums, ConeBackedTruncation))
	}),
})}

// ConeBackedTapCoefficient — the tensor with rear taps of a truncation reads, at the tap of an
// assignment x and a choice t of labels where the truncated body at x is not zero, that
// coefficient. The tensor is the sum over the assignments of the terms, the truncated bodies
// grouped at the sites, times the basis tensors of their rear words; at the tap of x and t each
// summand is the truncated body's coefficient at t times the basis coefficient at x's rear word, t
// being a choice of the labels of every truncated body, all of one format. Every other
// assignment's truncated body vanishes at t, the taps telling it from x (cone_context.ConeTapsSeparate), so the
// sum reads the summand of x alone (tensor_family.SiteFamilySumOneTerm), and x's basis coefficient there is one.
var ConeBackedTapCoefficient = coneBackedTapCoefficientThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedTapCoefficient",
	Key:  "prop_3a48096533601cae",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀r:real. " +
			"∀n:num. " +
			"∀x:(num → num). " +
			"∀t:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
			"«truncated»(n, x).coeff(t) ≠ K.zero",
		},
		Conclusion: "«backed».coeff(«tap»(x, t)) = «truncated»(n, x).coeff(t)",
		Abbrev: Abbrev{
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    label_pair(label_pack(λi:num. COND(C.site(i) = s, t(i), λk:num. 0)), " +
				"        cone_rear_word(C, r, x, s))"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "term", Text: "λx:(num → num). site_group(field_ring(K), «truncated»(n, x), C.site)"},
			{Name: "rear", Text: "λx:(num → num). site_word(field_ring(K), «word», cone_rear_word(C, r, x))"},
			{Name: "cut", Text: "λs:(num → real). override_on({i:num | C.site(i) = s}, t, λi:num. λk:num. 0)"},
			{Name: "packed", Text: "λs:(num → real). " +
				"    label_pair(label_pack(«cut»(s)), cone_rear_word(C, r, x, s))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		n *Expr[Nat],
		x *Arrow[Nat, Nat],
		t *Arrow2[Nat, Nat, Nat],
		isField field.FieldFact[on.K],
		context cone_context.ConeContextFact[on.K],
		inA, nonzeroAt Fact,
	) {
		ring := field.RingOn.Read(isField)
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		format := cone_context.ConeOneFormat.Read(context)
		onLegs := a.Have(
			"at every assignment the truncated body is a tensor on the legs",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(n, y))",
			},
			By(context, cone_context.ConeTruncateOnLegs))
		separate := a.Have(
			"the taps tell x from every other assignment, so the truncated body there vanishes at t",
			"∀y:(num → num). y ∈ cone_assignments(C) ∧ y ≠ x ⇒ «truncated»(n, y).coeff(t) = K.zero",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				other := b.Assume()
				notZero := b.SupposeNot()
				b.Show(
					"then the taps would read x and y as one assignment",
					By(other, notZero, nonzeroAt, inA, cone_context.ConeTapsSeparate.Read(context).At(n, y, x, t)))
			}))
		onLabels := a.Have(
			"t reads the labels of the truncated body at x",
			"∀j:num. t(j) ∈ «truncated»(n, x).labels(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]()
				b.Show(
					"a nonzero coefficient of a tensor on the legs sits on its labels",
					By(
						nonzeroAt,
						onLegs.At(x),
						inA,
						field.FieldRingDef,
						module_record.RingZeroDef,
						At(site_tensor.NonzeroAtLabels,
							F,
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
							t,
							j)))
			}))
		sameLabels := a.Have(
			"the truncated bodies share the labels of the one at x, the bodies having one format",
			"∀y:(num → num). y ∈ cone_assignments(C) ⇒ «truncated»(n, y).labels = «truncated»(n, x).labels",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				inAy := b.Assume()
				bodies := b.Have(
					"the bodies at y and x have the same labels",
					"C.body(y).labels = C.body(x).labels",
					By(format.At(y, x), inAy, inA))
				b.Show(
					"a truncation's labels read its body's labels only",
					By(bodies, tensor_family.SiteTruncateLegLabels))
			}))
		packedChoice := a.Have(
			"t cut to the legs at a site is a choice of the labels there of every truncated body",
			Statement{
				Binders: "∀y:(num → num). ∀b:(num → real).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«cut»(b) ∈ " +
					"indexed_functions({i:num | C.site(i) = b}, λi:num. λk:num. 0, «truncated»(n, y).labels)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				b.FixAs[Fun[Nat, Real]]()
				inAy := b.Assume()
				b.Show(
					"t reads labels of the truncated body at y, which are those at x",
					By(sameLabels.At(y), inAy, onLabels, indexed_functions.OverrideIndexedFunctions))
			}))
		readBack := a.Have(
			"reading at each leg the cut at the leg's site gives t back",
			"(λi:num. override_on({l:num | C.site(l) = C.site(i)}, t, λi:num. λk:num. 0, i)) = t",
			Simp(Fwd(functions.OverrideOnDef)),
			BySets())
		groupCoeff := a.Have(
			"each term, a truncated body grouped at the sites, reads at the packing of t its coefficient at t",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«term»(y).coeff(λb:(num → real). label_pack(«cut»(b))) = «truncated»(n, y).coeff(t)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				inAy := b.Assume()
				b.Show(
					"the packing of a choice of labels at each site",
					By(
						packedChoice.At(y),
						readBack,
						inAy,
						At(index_placement.GroupCoeffPacking,
							F,
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, y)"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Fun[Nat, Nat]]]]("«cut»"))))
			}))
		groupLabels := a.Have(
			"and that packing is a label of each term at each site",
			Statement{
				Binders: "∀y:(num → num). ∀b:(num → real).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "label_pack(«cut»(b)) ∈ «term»(y).labels(b)",
			},
			Derive(func(c *Argument) {
				y := c.FixAs[Fun[Nat, Nat]]()
				s := c.FixAs[Fun[Nat, Real]]()
				inAy := c.Assume()
				labelsAt := c.Have(
					"the labels of the term at b are the packings of the choices at the legs there",
					"«term»(y).labels(b) = "+
						"{label_pack(z) | "+
						"    z | "+
						"    z ∈ indexed_functions({i:num | C.site(i) = b}, λi:num. λk:num. 0, «truncated»(n, y).labels)}",
					Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
					Refl())
				c.Show(
					"the cut of t at b is one of these choices",
					By(packedChoice.At(y, s), labelsAt, inAy))
			}))
		rearLabels := a.Have(
			"the rear word of x is a choice of the labels of every basis tensor of a rear word",
			"∀y:(num → num). ∀s:(num → real). cone_rear_word(C, r, x, s) ∈ «rear»(y).labels(s)",
			BySets(inA, site_tensor.SiteWordDef, site_tensor.SiteLabelsDef))
		productCoeff := a.Have(
			"so each summand reads at the pair of these labels the product of the two coefficients",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "site_product(field_ring(K), «term»(y), «rear»(y)).coeff(«packed») = " +
					"«truncated»(n, y).coeff(t) * «rear»(y).coeff(cone_rear_word(C, r, x))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				inAy := b.Assume()
				b.Show(
					"a product read at a pair of labels",
					By(
						rearLabels.At(y),
						groupLabels.At(y),
						groupCoeff.At(y),
						inAy,
						At(site_tensor.ProductCoeffPairing,
							F,
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«term»(y)"),
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«rear»(y)"),
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("λb:(num → real). label_pack(«cut»(b))"),
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("cone_rear_word(C, r, x)"))))
			}))
		summandValues := a.Have(
			"these coefficients lie in K, and vanish away from x",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "site_product(field_ring(K), «term»(y), «rear»(y)).coeff(«packed») ∈ K.carrier ∧ " +
					"(y ≠ x ⇒ site_product(field_ring(K), «term»(y), «rear»(y)).coeff(«packed») = K.zero)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]()
				inAy := b.Assume()
				truncatedIn := b.Have(
					"the truncated body's coefficient lies in K",
					"«truncated»(n, y).coeff(t) ∈ K.carrier",
					By(onLegs.At(y), inAy, site_tensor.OnCoeffIn.Read(ring)))
				rearIn := b.Have(
					"and so does the coefficient of the basis tensor, one or zero",
					"«rear»(y).coeff(cone_rear_word(C, r, x)) ∈ K.carrier",
					By(
						site_tensor.SiteWordDef,
						site_tensor.SiteCoeffDef,
						field.FieldRingDef,
						module_record.RingOneDef,
						module_record.RingZeroDef,
						comm_ring.OneIn.Read(ring),
						comm_ring.ZeroIn.Read(ring)))
				b.Show(
					"a product of elements of K, with a zero factor away from x",
					By(
						productCoeff.At(y),
						separate.At(y),
						truncatedIn,
						rearIn,
						inAy,
						comm_ring.MulIn.Read(ring),
						comm_ring.MulLeftZeroOn.Read(ring)))
			}))
		rearOne := a.Have(
			"the basis tensor of the rear word of x reads one at that word",
			"«rear»(x).coeff(cone_rear_word(C, r, x)) = K.one",
			By(site_tensor.SiteWordDef, site_tensor.SiteCoeffDef, field.FieldRingDef, module_record.RingOneDef))
		sum := a.Have(
			"the tensor with rear taps is the sum of the summands over the assignments",
			"«backed» = "+
				"site_family_sum(field_ring(K), "+
				"    cone_assignments(C), "+
				"    λy:(num → num). site_product(field_ring(K), «term»(y), «rear»(y)))",
			By(At(ConeBackedTruncation, K, C, n, r)))
		onlyX := a.Have(
			"at the packing of t beside the rear word of x the sum "+
				"reads the summand of x, the only one not zero there",
			"«backed».coeff(«packed») = site_product(field_ring(K), «term»(x), «rear»(x)).coeff(«packed»)",
			sum.Rw(),
			By(
				context,
				At(cone_context.ConeAssignmentsFinite, K, ν, C),
				inA,
				summandValues,
				field.FieldRingDef,
				module_record.RingCarrierDef,
				module_record.RingZeroDef,
				Read(tensor_family.SiteFamilySumOneTerm, ring).At(
					assignments,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λy:(num → num). site_product(field_ring(K), «term»(y), «rear»(y))"),
					x,
					a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("«packed»"))))
		truncatedIn := a.Have(
			"the coefficient of the truncated body at x lies in K",
			"«truncated»(n, x).coeff(t) ∈ K.carrier",
			By(onLegs.At(x), inA, site_tensor.OnCoeffIn.Read(ring)))
		value := a.Have(
			"so the sum reads there the coefficient at t of the truncated body at x, times one",
			"«backed».coeff(«packed») = «truncated»(n, x).coeff(t)",
			ByArith(isField, onlyX, productCoeff.At(x), inA, rearOne, truncatedIn))
		tapForm := a.Have(
			"and that pair of labels is the tap of x and t",
			"«tap»(x, t) = «packed»",
			Simp(Fwd(functions.OverrideOnDef)),
			BySets())
		a.Show(
			"the coefficient at the tap of x and t",
			tapForm.Rw(),
			By(value))
	}),
})}

// ConeBackedOnSites — the tensor with rear taps of a truncation whose terms
// are nonzero tensors on the legs is a nonzero tensor on the sites of the
// context. The sites are finitely many (ConeSitesFinite). Each term, a
// truncated body grouped at its sites, is a tensor on the sites of the legs;
// the basis tensor of a rear word is one on the rear sites
// (ConeRearWordOnSites), so on all the sites; their products are tensors on
// the sites, and so is the sum over the finitely many assignments. At the tap
// of an assignment x₀ and a choice t₀ of labels where the truncated body at x₀
// is not zero, the sum reads that coefficient (ConeBackedTapCoefficient).
var ConeBackedOnSites = coneBackedOnSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedOnSites",
	Key:  "prop_8cfec194ad342702",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀n:num. ∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_level(K, C, n)",
		},
		Conclusion: "site_tensor_on(field_ring(K), cone_sites(C, r), «backed») ∧ " +
			"site_nonzero(field_ring(K), «backed»)",
		Abbrev: Abbrev{
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "term", Text: "λx:(num → num). site_group(field_ring(K), «truncated»(n, x), C.site)"},
			{Name: "rear", Text: "λx:(num → num). site_word(field_ring(K), «word», cone_rear_word(C, r, x))"},
			{Name: "tap", Text: "λx:(num → num). λt:(num → num → num). λs:(num → real). " +
				"    label_pair(label_pack(λi:num. COND(C.site(i) = s, t(i), λk:num. 0)), " +
				"        cone_rear_word(C, r, x, s))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		isField field.FieldFact[on.K],
		context cone_context.ConeContextFact[on.K],
		level Fact,
	) {
		ring := field.RingOn.Read(isField)
		terms := a.Unfolded(level, cone_context.ConeLevelDef)
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")

		// The assignments and the sites.
		counted := a.Conjuncts(
			a.Have(
				"there are finitely many assignments, and at least one",
				"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
				By(context, At(cone_context.ConeAssignmentsFinite, K, ν, C))),
			"finitely many",
			"at least one")
		finitelyMany, nonempty := counted[0], counted[1]
		x0, inA := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment x₀",
			"∃x:(num → num). x ∈ cone_assignments(C)",
			BySets(nonempty),
			Named("x₀"))
		finiteSites := a.Conjuncts(
			Read(ConeSitesFinite, context).At(r),
			"the sites are finitely many",
			"points of the plane",
			"and not none")[0]

		// The factors and the terms are tensors on the sites.
		legsInSites := a.Have(
			"the sites of the legs are sites",
			"image(C.site, {j:num | j < C.legs}) ⊆ cone_sites(C, r)",
			Simp(Fwd(ConeSitesDef)),
			BySets(set_image.ImageSubsetIff))
		groupOn := a.Have(
			"each term, a truncated body grouped at its sites, is a tensor on the sites",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)"},
				Conclusion: "site_tensor_on(field_ring(K), cone_sites(C, r), «term»(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				inAx := b.Assume()
				b.Show(
					"it is one on the sites of the legs",
					By(
						finiteSites,
						terms.At(x),
						inAx,
						legsInSites,
						index_placement.GroupOn.Read(ring).At(
							b.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")),
						site_tensor.OnMono))
			}))
		rearInSites := a.Have(
			"the rear sites are sites",
			"cone_rear_sites(C, r) ⊆ cone_sites(C, r)",
			Simp(Fwd(ConeSitesDef)),
			BySets())
		rearOn := a.Have(
			"the basis tensor of an assignment's rear word is a tensor on the sites",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)"},
				Conclusion: "site_tensor_on(field_ring(K), cone_sites(C, r), «rear»(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				inAx := b.Assume()
				b.Show(
					"it is one on the rear sites",
					By(
						finiteSites,
						rearInSites,
						isField,
						context,
						inAx,
						At(ConeRearWordOnSites, K, ν, C, r, x),
						site_tensor.OnMono))
			}))
		termOn := a.Have(
			"so each term times the basis tensor of its rear word is a tensor on the sites",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    cone_sites(C, r), " +
					"    site_product(field_ring(K), «term»(x), «rear»(x)))",
			},
			By(groupOn, rearOn, site_tensor.ProductOn.Read(ring)))
		sum := a.Have(
			"the tensor with rear taps is the sum of these over the assignments",
			"«backed» = "+
				"site_family_sum(field_ring(K), "+
				"    cone_assignments(C), "+
				"    λx:(num → num). site_product(field_ring(K), «term»(x), «rear»(x)))",
			By(At(ConeBackedTruncation, K, C, n, r)))
		backedOn := a.Have(
			"so it is a tensor on the sites",
			"site_tensor_on(field_ring(K), cone_sites(C, r), «backed»)",
			By(
				sum,
				finitelyMany,
				nonempty,
				termOn,
				Read(tensor_family.SiteFamilySumOn, ring).At(
					a.TermAs[Set[Fun[Nat, Real]]]("cone_sites(C, r)"),
					assignments,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λx:(num → num). site_product(field_ring(K), «term»(x), «rear»(x))"))))

		// A coefficient the tensor reads from the truncated body at x₀ alone.
		t0, nonzeroAt := a.ObtainAs[Fun[Nat, Fun[Nat, Nat]]](
			"the truncated body at x₀ has a nonzero coefficient",
			"∃t:(num → num → num). «truncated»(n, x₀).coeff(t) ≠ K.zero",
			By(terms.At(x0), inA, site_tensor.SiteNonzeroDef, field.FieldRingDef, module_record.RingZeroDef),
			Named("t₀"))
		value := a.Have(
			"at the tap of x₀ and t₀ the tensor with rear taps reads that coefficient",
			"«backed».coeff(«tap»(x₀, t₀)) = «truncated»(n, x₀).coeff(t₀)",
			By(isField, context, inA, nonzeroAt, At(ConeBackedTapCoefficient, K, ν, C, r, n, x0, t0)))
		a.Show(
			"a tensor on the sites, not zero at that tap",
			By(
				backedOn,
				value,
				nonzeroAt,
				site_tensor.SiteNonzeroDef,
				field.FieldRingDef,
				module_record.RingZeroDef))
	}),
})}

// ConeBackedValueMonotone — between two levels, the lower one keeping the
// truncated terms nonzero, the value of the truncation at a radius does not
// decrease with the level. The lower number is a level of the context, its
// truncated terms being nonzero (cone_context.ConeLevelIffNonzero), and so is the
// higher (cone_context.ConeLevelUpward). So at both levels the tensor with
// rear taps is a nonzero tensor on the sites, a finite nonempty set of the
// plane, and the one at the lower level is the one at the higher level cut
// down to its labels, an integral restriction of it, where the functional does
// not increase; the two values subtract the same rear reference.
var ConeBackedValueMonotone = coneBackedValueMonotoneThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedValueMonotone",
	Key:  "prop_c2cd547811d1a9a8",
	Reading: "The values of the truncations of a context at a radius do not " +
		"decrease with the level, from a level at which the truncated terms are nonzero.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀n m:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"n ≤ m",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(n, x))",
		},
		Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, C), r) ≤ " +
			"cone_backed_value(K, p, cone_truncate(K, m, C), r)",
		Abbrev: Abbrev{
			{Name: "backed", Text: "λk:num. cone_backed(K, cone_truncate(K, k, C), r)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		n, m *Expr[Nat],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		lower, nonzeroN Fact,
	) {
		levelN := a.Have(
			"n is a level of C, its truncated terms being nonzero",
			"cone_level(K, C, n)",
			By(Read(cone_context.ConeLevelIffNonzero, context).At(n), nonzeroN))
		levelM := a.Have(
			"and so is m above it",
			"cone_level(K, C, m)",
			By(Read(cone_context.ConeLevelUpward, context).At(n, m), levelN, lower))
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		integralOne := a.Have(
			"one is integral, ν vanishing there",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		atN := a.Conjuncts(
			a.Have(
				"at n the tensor with rear taps is a nonzero tensor on the sites",
				"site_tensor_on(field_ring(K), cone_sites(C, r), «backed»(n)) ∧ "+
					"site_nonzero(field_ring(K), «backed»(n))",
				By(isField, context, levelN, At(ConeBackedOnSites, K, ν, C, n, r))),
			"a tensor on the sites",
			"not zero")
		backedOnN, backedNonzeroN := atN[0], atN[1]
		atM := a.Conjuncts(
			a.Have(
				"and so is it at m",
				"site_tensor_on(field_ring(K), cone_sites(C, r), «backed»(m)) ∧ "+
					"site_nonzero(field_ring(K), «backed»(m))",
				By(isField, context, levelM, At(ConeBackedOnSites, K, ν, C, m, r))),
			"a tensor on the sites",
			"not zero")
		backedOnM, backedNonzeroM := atM[0], atM[1]
		cut := a.Have(
			"the one at n is the one at m cut down to its labels",
			"site_cut(«backed»(n), «backed»(m))",
			By(lower, cone_context.ConeOneFormat.Read(context), At(ConeBackedCut, K, C, n, m, r)))
		restriction := a.Have(
			"so it is an integral restriction of the one at m",
			"simultaneous_restriction(K, ν, cone_sites(C, r), {0}, λe:num. «backed»(n), λe:num. «backed»(m))",
			By(
				isField,
				integralOne,
				backedOnN,
				backedOnM,
				cut,
				At(simultaneous_restriction.SimultaneousRestrictionSublabels,
					K,
					ν,
					a.TermAs[Set[Fun[Nat, Real]]]("cone_sites(C, r)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(n)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(m)"))))
		sites := a.Conjuncts(
			Read(ConeSitesFinite, context).At(r),
			"the sites are finitely many",
			"points of the plane",
			"and not none")
		inPlane, notEmpty := sites[1], sites[2]
		monotone := a.Have(
			"p does not increase under an integral restriction of "+
				"nonzero tensors on a finite nonempty set of the plane",
			"p(«backed»(n)) ≤ p(«backed»(m))",
			By(
				tensor_functional.TensorFunctionalRestriction.Read(functional).At(
					a.TermAs[Set[Fun[Nat, Real]]]("cone_sites(C, r)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(n)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»(m)")),
				inPlane,
				notEmpty,
				backedOnN,
				backedNonzeroN,
				backedOnM,
				backedNonzeroM,
				restriction))
		a.Show(
			"so the value at n is at most the value at m",
			ByArith(
				At(ConeBackedValueTruncation, K, p, C, n, r),
				At(ConeBackedValueTruncation, K, p, C, m, r),
				monotone))
	}),
})}

// ConeBackedBodies — two contexts with the same variables, alphabets, sectors and sites whose bodies
// agree at every assignment have one tensor with rear taps at every radius: it is the sum over the
// assignments, the same for both (ConeSameVariables), of the body grouped at the sites beside the rear
// word, and the rear words read the variables and their sectors alone.
var ConeBackedBodies = coneBackedBodiesThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedBodies",
	Key:  "prop_bd1c147afc981fed",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀X Y:cone_context(A). ∀r:real.",
		Hypotheses: []string{
			"X.arity = Y.arity",
			"X.alphabet = Y.alphabet",
			"X.sector = Y.sector",
			"X.site = Y.site",
			"∀x:(num → num). x ∈ cone_assignments(X) ⇒ X.body(x) = Y.body(x)",
		},
		Conclusion: "cone_backed(K, X, r) = cone_backed(K, Y, r)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		X, Y *Expr[ConeContext[A]],
		r *Expr[Real],
		arity, alphabet, sector, site, bodies Fact,
	) {
		assignments := a.Have(
			"the same variables and alphabets give the same assignments",
			"cone_assignments(X) = cone_assignments(Y)",
			By(arity, alphabet, sector, At(ConeSameVariables, Y, X)))
		a.Show(
			"term by term over the same assignments, with the same rear words",
			Simp(
				Fwd(ConeBackedDef),
				Fwd(cone_context.ConeTermDef),
				Fwd(ConeRearWordDef),
				Fwd(arity),
				Fwd(sector),
				Fwd(site),
				Fwd(assignments)),
			By(bodies, assignments, tensor_family.SiteFamilySumCongruence))
	}),
})}
