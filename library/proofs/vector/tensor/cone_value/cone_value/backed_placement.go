// backed_placement.go — the tensor with rear taps of a context whose legs have finitely many
// labels, its legs placed anywhere in the plane, has the value of one fixed tensor F placed there.
// The tensor with rear taps changes with the placement z of the legs and with the radius r. F does
// not: only the sites its indices stand at move with z and r. A tensor functional at a fixed
// nonzero tensor is jointly convex in the sites of the tensor's indices
// (tensor_functional.TensorFunctionalConvexity), so trading the varying tensor for F makes the value convex in the
// legs and the radius together (ConeBackedValueConvexBounded).
//
// The pairs of a variable with a rear point of its sector at the radius one are finitely many. δ
// maps the numbers below their number N one-to-one onto them, and a map ι numbers them back:
// ι(δ(l)) = l below N, and δ(ι(d)) = d at a pair d. F is cone_lettered(K, C, δ, N): the sum over
// the assignments of the body beside the basis tensor of the assignment's letters on one rear index
// for each listed pair, the index C.legs + l carrying the letter of the variable of δ(l). It is
// placed in the plane by cone_rear_placement(C, δ, N, z, r), which puts a leg of F at its site z(j)
// and the rear index of δ(l) at r times the pair's point (ConeRearPlacementEval), a rear point at r
// of the sector of the pair's variable (ConeListedPairRear); every rear point at r is r times the
// point of a listed pair (ConeRearPairListed).
//
// A label of the tensor with rear taps pairs a pack of the body's labels with a rear word;
// relabeled as the pack, index by index, of the legs' labels and the letters the rear word holds,
// it becomes a label of the placed F. The relabeling carries the labels at each site onto the
// placed F's and keeps the coefficients, so a tensor functional takes one value at the two
// (tensor_functional.RelabeledPlacedValue).
//
// The members run in that order: the placed contexts; F, its labels and the indices it is a tensor
// on; the listed pairs and where the placement puts an index; the relabeling into and onto the
// placed F's labels and with its coefficients; then that F is not zero, a fact about F alone that
// stands after the coefficients because its proof reads, through them, a nonzero coefficient of the
// tensor with rear taps; and the value.
//
// The labels of the tensor with rear taps of a truncated context: at a site, the pack of a choice
// of the truncated body's labels on the legs standing there, paired with the rear word of an
// assignment.
//
// At a level, a label of the tensor with rear taps of the truncation at a site is the pack of a
// choice of the truncated body's labels there paired with the rear word.

package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeBackedPlace — the tensor with rear taps of a context with its legs moved to z: moving the
// legs keeps the variables, alphabets and sectors, so the assignments and the rear taps are those
// of the context, and the term at an assignment is the body grouped at z.
var ConeBackedPlace = coneBackedPlaceThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedPlace",
	Key:  "prop_5019340ed8b53ed2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀z:(num → num → real). ∀r:real.",
		Conclusion: "cone_backed(K, cone_place(C, z), r) = " +
			"site_family_sum(field_ring(K), " +
			"    cone_assignments(C), " +
			"    λx:(num → num). " +
			"        site_product(field_ring(K), " +
			"            site_group(field_ring(K), C.body(x), z), " +
			"            site_word(field_ring(K), «word», cone_rear_word(C, r, x))))",
		Abbrev: Abbrev{
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		z *Arrow[Nat, Fun[Nat, Real]],
		r *Expr[Real],
	) {
		a.Show(
			"both sides are the same sum once the moved context's fields are read",
			Simp(
				Fwd(ConeBackedDef),
				Fwd(cone_context.ConeTermDef),
				Fwd(cone_context.ConePlaceDef),
				Fwd(ConeRearWordDef),
				Fwd(cone_context.ConeAssignmentsDef)),
			Refl())
	}),
})}

// ConeBackedPlaceLabels — a label at the site s of the tensor with rear taps of a context with its
// legs moved to z is the pack of a choice t of the body's labels on the legs placed at s, paired
// with the rear word at s of an assignment q, and every such pair is one. The choice is over every
// number z sends to s, a number past C.legs among them when z sends it there, so whoever reads t
// meets indices past the legs. The tensor is the sum over the assignments of their terms, whose
// labels at s pair the packs of the choices of the body's labels with the rear words at s; the body
// has one format at every assignment, so the choice may be read at the body of q.
var ConeBackedPlaceLabels = coneBackedPlaceLabelsThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedPlaceLabels",
	Key:  "prop_93e154a1b604cebe",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀z:(num → num → real). " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "w ∈ cone_backed(K, cone_place(C, z), r).labels(s) ⇔ " +
			"∃t:(num → num → num). ∃q:(num → num). " +
			"    q ∈ cone_assignments(C) ∧ " +
			"    t ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(q).labels) ∧ " +
			"    w = label_pair(label_pack(t), cone_rear_word(C, r, q, s))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		z *Arrow[Nat, Fun[Nat, Real]],
		r *Expr[Real],
		s *Expr[Fun[Nat, Real]],
		w *Expr[Fun[Nat, Nat]],
		context cone_context.ConeContextFact[on.K],
	) {
		format := cone_context.ConeOneFormat.Read(context)
		a.Show(
			"the labels at s of the sum are those of its terms, each the pair of a pack and a rear word",
			Simp(
				Fwd(ConeBackedPlace),
				Fwd(tensor_family.SiteFamilySumDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteProductDef),
				Fwd(index_placement.SiteGroupDef),
				Fwd(site_tensor.SiteWordDef)),
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"a label of some term is the pair of a pack of a choice at that term's assignment and a rear word",
					func(c *Argument, member Fact) {
						_, inTerm := c.UnpackAs[Set[Fun[Nat, Nat]]](
							c.Simplified(member, Fwd(set_basic.InUnions)), "L")
						termParts := c.Conjuncts(
							inTerm,
							"L is the set of labels at s of the term at some assignment",
							"w lies in L")
						e, termAt := c.UnpackAs[Fun[Nat, Nat]](termParts[0], "e")
						eParts := c.Conjuncts(
							termAt,
							"e is an assignment",
							"L pairs the packs of the choices at e with the rear words")
						inPairs := c.Simplified(termParts[1], Fwd(eParts[1]))
						_, _, paired := c.Unpack2As[Fun[Nat, Nat], Fun[Nat, Nat]](inPairs, "u", "v")
						halves := c.Conjuncts(
							paired,
							"u is the pack of a choice of the body's labels at e",
							"v is the rear word of an assignment",
							"w pairs u with v")
						y, packed := c.UnpackAs[Fun2[Nat, Nat, Nat]](halves[0], "y")
						q, worded := c.UnpackAs[Fun[Nat, Nat]](halves[1], "q")
						c.Take(y)
						c.Take(q)
						c.Show(
							"the body at q has the labels of the body at e",
							By(eParts[0], packed, worded, halves[2], format.At(e, q)))
					})
				b.Backward(
					"the pair of the pack of a choice at q and q's rear word is a label of q's term",
					func(c *Argument, given Fact) {
						_, _, chosen := c.Unpack2As[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]](given, "t", "q")
						c.Show(
							"q is an assignment, t a choice at its body and the rear word one at s",
							BySets(DenotedAs("Z", c.TermAs[Set[Nat]]("{i:num | z(i) = s}")), chosen))
					})
			}))
	}),
})}

// ConeFiniteLegsOnSites — the tensor with rear taps of a context whose legs have finitely many
// labels is a nonzero tensor on the sites of the context: from a level on the truncated terms are
// nonzero tensors on the legs, so the tensor with rear taps of the truncation there is one
// (ConeBackedOnSites), and truncating changes no body.
var ConeFiniteLegsOnSites = coneFiniteLegsOnSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeFiniteLegsOnSites",
	Key:  "prop_9b51ac2b7b8380f6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
		},
		Conclusion: "site_tensor_on(field_ring(K), cone_sites(C, r), cone_backed(K, C, r)) ∧ " +
			"site_nonzero(field_ring(K), cone_backed(K, C, r))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		r *Expr[Real],
		isField Fact,
		context cone_context.ConeContextFact[on.K],
		finiteLegs Fact,
	) {
		n0, eventual := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "n₀")
		level := a.Have(
			"from some level n₀ on every level is a level of C, n₀ among them",
			"cone_level(K, C, n₀)",
			By(eventual.At(n0), nat_order.LessEqRefl))
		truncatedOn := a.Have(
			"so the tensor with rear taps of the truncation at n₀ is a nonzero tensor on the sites",
			"site_tensor_on(field_ring(K), cone_sites(C, r), cone_backed(K, cone_truncate(K, n₀, C), r)) ∧ "+
				"site_nonzero(field_ring(K), cone_backed(K, cone_truncate(K, n₀, C), r))",
			By(isField, context, level, ConeBackedOnSites.At(K, ν, C, n0, r)))
		bodyKept := a.Have(
			"at an assignment the truncated body grouped at the sites is the term of C, no leg being cut",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_group(field_ring(K), «truncated»(n₀, x), C.site) = cone_term(K, C, x)",
			},
			By(
				a.Unfolded(finiteLegs, cone_context.ConeFiniteLegsDef),
				tensor_family.SiteTruncateFinite,
				cone_context.ConeTermDef))
		sameBacked := a.Have(
			"so the truncation has the tensor with rear taps of C",
			"cone_backed(K, cone_truncate(K, n₀, C), r) = cone_backed(K, C, r)",
			Simp(Fwd(ConeBackedTruncation)),
			Simp(Fwd(ConeBackedDef)),
			By(bodyKept, tensor_family.SiteFamilySumCongruence))
		a.Show(
			"the tensor with rear taps of C is that one",
			By(Normalized, truncatedOn, sameBacked))
	}),
})}

// ConePlacedOnSites — the tensor with rear taps of a context whose legs have finitely many labels,
// its legs placed by z in the plane, is a nonzero tensor on the sites of the placed context: the
// placed context is a context (cone_context.ConePlaceContext) with the bodies of C
// (ConeFiniteLegsOnSites).
var ConePlacedOnSites = conePlacedOnSitesThm{family.Add(registry.ProofEntry{
	Name: "ConePlacedOnSites",
	Key:  "prop_edd803651a8ff63d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀z:(num → num → real). ∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
			"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
		},
		Conclusion: "site_tensor_on(field_ring(K), " +
			"    cone_sites(cone_place(C, z), r), " +
			"    cone_backed(K, cone_place(C, z), r)) ∧ " +
			"site_nonzero(field_ring(K), cone_backed(K, cone_place(C, z), r))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		z *Arrow[Nat, Fun[Nat, Real]],
		r *Expr[Real],
		isField, context, finiteLegs, sites Fact,
	) {
		placedContext := a.Have(
			"placing the legs in the plane gives a context",
			"cone_context_on(K, ν, cone_place(C, z))",
			By(context, sites, cone_context.ConePlaceContext))
		assignments := a.Have(
			"the placed context has the assignments of C",
			"cone_assignments(cone_place(C, z)) = cone_assignments(C)",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(cone_context.ConePlaceDef)),
			Refl())
		bodies := a.Have(
			"and its bodies",
			"cone_place(C, z).body = C.body",
			Simp(Fwd(cone_context.ConePlaceDef)),
			Refl())
		placedFinite := a.Have(
			"so the legs of its bodies have finitely many labels",
			"cone_finite_legs(cone_place(C, z))",
			Simp(Fwd(cone_context.ConeFiniteLegsDef), Fwd(assignments), Fwd(bodies)),
			By(a.Unfolded(finiteLegs, cone_context.ConeFiniteLegsDef)))
		a.Show(
			"the placed context is a context whose legs have finitely many labels",
			By(
				isField,
				placedContext,
				placedFinite,
				ConeFiniteLegsOnSites.At(K, ν, a.TermAs[ConeContext[A]]("cone_place(C, z)"), r)))
	}),
})}

// ConeLetteredLabels — the one tensor F, the sum over the assignments of the body beside the basis
// tensor of the letters on the rear indices, has at a leg the body's labels and at a rear index the
// letters of that index's variable, read at any assignment q. The pieces share their labels, the
// body having one format and the letters not depending on the assignment, and a sum of tensors that
// share their labels has them.
var ConeLetteredLabels = coneLetteredLabelsThm{family.Add(registry.ProofEntry{
	Name: "ConeLetteredLabels",
	Key:  "prop_f110457059d9a312",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num. " +
			"∀q:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"q ∈ cone_assignments(C)",
		},
		Conclusion: "cone_lettered(K, C, δ, N).labels = " +
			"(λj:num. COND(j < C.legs, C.body(q).labels(j), «letters»(j - C.legs)))",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λl:num. " +
				"    COND(l < N, {number_label(a) | a | a ∈ C.alphabet(fst(δ(l)))}, {λk:num. 0})"},
			{Name: "spelled", Text: "λx:(num → num). λl:num. " +
				"    COND(l < N, number_label(x(fst(δ(l)))), λk:num. 0)"},
			{Name: "piece", Text: "λx:(num → num). " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs, " +
				"        C.body(x), " +
				"        site_word(field_ring(K), «letters», «spelled»(x)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		q *Arrow[Nat, Nat],
		context cone_context.ConeContextFact[on.K],
		qIn Fact,
	) {
		pieces := a.Have(
			"the pieces of F share their labels, the body having one format",
			"∀d:(num → num). d ∈ cone_assignments(C) ⇒ «piece»(d).labels = «piece»(q).labels",
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Nat]]("d")
				dIn := b.Assume()
				bodies := b.Have(
					"the body at d has the labels of the body at q",
					"C.body(d).labels = C.body(q).labels",
					By(dIn, qIn, cone_context.ConeOneFormat.Read(context).At(d, q)))
				b.Show(
					"and the letters do not depend on the assignment",
					Simp(
						Fwd(tensor_family.SiteJuxtaposeDef),
						Fwd(site_tensor.SiteWordDef),
						Fwd(site_tensor.SiteLabelsDef)),
					By(bodies))
			}))
		sumLabels := a.Have(
			"so F has the labels of its piece at q",
			"cone_lettered(K, C, δ, N).labels = «piece»(q).labels",
			Simp(Fwd(ConeLetteredDef)),
			By(
				qIn,
				pieces,
				tensor_family.SiteFamilySumLabels.At(
					a.TermAs[RingOps[A]]("field_ring(K)"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«piece»"),
					q)))
		a.Show(
			"the body's labels below the legs, the letters past them",
			Simp(
				Fwd(sumLabels),
				Fwd(tensor_family.SiteJuxtaposeDef),
				Fwd(site_tensor.SiteWordDef),
				Fwd(site_tensor.SiteLabelsDef)),
			Refl())
	}),
})}

// ConeLetteredOn — the one tensor F is a tensor on the legs and the rear indices: each piece is the
// body at an assignment, a tensor on the legs (cone_context.ConeBodyOnLegs), beside the basis tensor of the
// assignment's letters on the rear indices, a tensor on those (SiteJuxtaposeOn, SiteWordOn), and F is
// the sum of the pieces over the finitely many assignments, at least one (SiteFamilySumOn).
var ConeLetteredOn = coneLetteredOnThm{family.Add(registry.ProofEntry{
	Name:       "ConeLetteredOn",
	Key:        "prop_df33c83e84560bfc",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
			"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
		},
		Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs + N}, cone_lettered(K, C, δ, N))",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λl:num. " +
				"    COND(l < N, {number_label(a) | a | a ∈ C.alphabet(fst(δ(l)))}, {λk:num. 0})"},
			{Name: "spelled", Text: "λx:(num → num). λl:num. " +
				"    COND(l < N, number_label(x(fst(δ(l)))), λk:num. 0)"},
			{Name: "piece", Text: "λx:(num → num). " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs, " +
				"        C.body(x), " +
				"        site_word(field_ring(K), «letters», «spelled»(x)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		isField field.FieldFact[on.K],
		context cone_context.ConeContextFact[on.K],
		finiteLegs, variables Fact,
	) {
		ring := field.RingOn.Read(isField)
		lettersFinite := a.Have(
			"each rear index has finitely many letters",
			"∀l:num. finite(«letters»(l))",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				b.Cases(b.Term("l < N"))
				b.When(
					"a rear index carries the labels of the letters of its variable",
					func(c *Argument, inRange Fact) {
						finiteAlphabet := c.Have(
							"whose alphabet is finite, the variable being one of the context's",
							"finite(C.alphabet(fst(δ(l))))",
							By(
								inRange,
								variables.At(l),
								cone_context.ConeAlphabets.Read(context).At(c.TermAs[Nat]("fst(δ(l))"))))
						labelOf := c.TermAs[Fun2[Nat, Nat, Nat]]("number_label")
						alphabet := c.TermAs[Set[Nat]]("C.alphabet(fst(δ(l)))")
						c.Show(
							"an image of the alphabet",
							By(
								inRange,
								finiteAlphabet,
								set_image.SimpleImage.At(labelOf, alphabet),
								finite_set.FiniteImage.At(labelOf, alphabet)))
					})
				b.Otherwise(
					"an index past them carries the one label λk. 0",
					func(c *Argument, beyond Fact) {
						c.Show(
							"one label",
							By(beyond, finite_set.FiniteSing))
					})
			}))
		lettersOff := a.Have(
			"past the rear indices the letters are the one label λk. 0",
			"∀l:num. l ∉ {l:num | l < N} ⇒ «letters»(l) = {λk:num. 0}",
			BySets())
		spelledIn := a.Have(
			"an assignment's letters are a choice of the letters at the rear indices",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "«spelled»(x) ∈ indexed_functions({l:num | l < N}, λl:num. λk:num. 0, «letters»)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				assigned := b.Unfolded(b.Assume(), cone_context.ConeAssignmentsDef)
				letter := b.Have(
					"x gives each pair's variable a letter of its alphabet",
					"∀l:num. l < N ⇒ x(fst(δ(l))) ∈ C.alphabet(fst(δ(l)))",
					Derive(func(c *Argument) {
						l := c.FixAs[Nat]("l")
						inRange := c.Assume()
						c.Show(
							"x is an assignment, and the pair's variable one of the context's",
							ByIndex(inRange, variables.At(l), assigned))
					}))
				active := b.Have(
					"at a rear index the label of that letter",
					"∀l:num. l < N ⇒ «spelled»(x, l) ∈ «letters»(l)",
					Derive(func(c *Argument) {
						l := c.FixAs[Nat]("l")
						inRange := c.Assume()
						c.Show(
							"the label of a letter of the pair's variable",
							Simp(Fwd(inRange)),
							BySets(GroupPremises(inRange, letter.At(l))))
					}))
				inactive := b.Have(
					"past them λk. 0",
					"∀l:num. ¬(l < N) ⇒ «spelled»(x, l) = (λk:num. 0)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("l")
						beyond := c.Assume()
						c.Show(
							"past the pairs",
							By(beyond))
					}))
				b.Show(
					"a choice of the letters at the rear indices",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(active, inactive))
			}))
		pieceOn := a.Have(
			"each piece is a tensor on the legs and the rear indices",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < C.legs + N}, «piece»(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				wordOn := b.Have(
					"the basis tensor of x's letters is a tensor on the rear indices",
					"site_tensor_on(field_ring(K), {l:num | l < N}, site_word(field_ring(K), «letters», «spelled»(x)))",
					By(
						num_segment.FiniteBelowStrict,
						lettersFinite,
						lettersOff,
						xIn,
						spelledIn.At(x),
						site_tensor.SiteWordOn.Read(ring)))
				b.Show(
					"the body beside it, the body being a tensor on the legs",
					By(
						xIn,
						context,
						finiteLegs,
						cone_context.ConeBodyOnLegs.At(K, ν, C, x),
						wordOn,
						tensor_family.SiteJuxtaposeOn.Read(ring)))
			}))
		a.Show(
			"so is their sum over the finitely many assignments, at least one",
			Simp(Fwd(ConeLetteredDef)),
			By(
				context,
				cone_context.ConeAssignmentsFinite.At(K, ν, C),
				pieceOn,
				tensor_family.SiteFamilySumOn.Read(ring)))
	}),
})}

// ConeListedPairRear — the variable of a listed pair is one of the context's, and r times the
// pair's point is a rear point of that variable's sector at the radius r > 0: the point is a rear
// point at the radius one, which r scales to one at r (plane_sector.SectorRearPointsScaleUp).
var ConeListedPairRear = coneListedPairRearThm{family.Add(registry.ProofEntry{
	Name: "ConeListedPairRear",
	Key:  "prop_25b466022eed8929",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). ∀δ:(num → prod(num, num → real)). ∀N:num. ∀r:real. ∀n:num.",
		Hypotheses: []string{
			"∀l:num. l < N ⇒ δ(l) ∈ «pairs»",
			"&0 < r",
			"n < N",
		},
		Conclusion: "fst(δ(n)) < C.arity ∧ " +
			"(λk:num. r * snd(δ(n), k)) ∈ sector_rear_points(C.sector(fst(δ(n))), r)",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		r *Expr[Real],
		n *Expr[Nat],
		listed, positive, inRange Fact,
	) {
		a.Show(
			"the pair's point is a rear point at the radius one, which r scales to a rear point at r",
			BySets(
				inRange,
				listed.At(n),
				positive,
				plane_sector.SectorRearPointsScaleUp.At(
					a.TermAs[Prod[Real, Real]]("C.sector(fst(δ(n)))"),
					r,
					a.TermAs[Fun[Nat, Real]]("snd(δ(n))"))))
	}),
})}

// ConeRearPairListed — a variable i with s among the rear points of its sector at the radius r > 0
// is the variable of the listed pair of i and s/r, whose point r scales back to s: s/r is a rear
// point at the radius one (plane_sector.SectorRearPointsScaleDown), so the pair of i and s/r is one of the pairs,
// ι numbers it below N and δ lists it there, and r times s/r is s.
var ConeRearPairListed = coneRearPairListedThm{family.Add(registry.ProofEntry{
	Name: "ConeRearPairListed",
	Key:  "prop_babd59e78b0838c2",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀ι:(prod(num, num → real) → num). " +
			"∀N:num. " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀i:num.",
		Hypotheses: []string{
			"∀d:prod(num, num → real). d ∈ «pairs» ⇒ ι(d) < N ∧ δ(ι(d)) = d",
			"&0 < r",
			"i < C.arity",
			"s ∈ sector_rear_points(C.sector(i), r)",
		},
		Conclusion: "«index» < N ∧ fst(δ(«index»)) = i ∧ (λk:num. r * snd(δ(«index»), k)) = s",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
			{Name: "index", Text: "ι((i, λh:num. s(h) / r))"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		ι *Arrow[Prod[Nat, Fun[Nat, Real]], Nat],
		N *Expr[Nat],
		r *Expr[Real],
		s *Expr[Fun[Nat, Real]],
		i *Expr[Nat],
		indexed, positive, variable, rear Fact,
	) {
		unitPoint := a.TermAs[Fun[Nat, Real]]("λh:num. s(h) / r")
		down := a.Have(
			"s/r is a rear point at the radius one",
			"(λh:num. s(h) / r) ∈ sector_rear_points(C.sector(i), &1)",
			By(positive, rear, plane_sector.SectorRearPointsScaleDown))
		pairIn := a.Have(
			"so the pair of i and s/r is listed",
			"(i, λh:num. s(h) / r) ∈ «pairs»",
			BySets(variable, down, pairs.Fst, pairs.Snd))
		numbered := a.Conjuncts(
			GroupPremises(pairIn, indexed.At(a.TermAs[Prod[Nat, Fun[Nat, Real]]]("(i, λh:num. s(h) / r)"))),
			"ι numbers it below N",
			"and δ lists it there")
		back := a.Have(
			"r times its point is s",
			"(λk:num. r * snd(δ(«index»), k)) = s",
			Simp(Fwd(numbered[1]), Fwd(pairs.Snd)),
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Nat]("k")
				b.Show(
					"r times s(k) divided by r",
					ByArith(positive))
			}))
		a.Show(
			"the listed pair of i and s/r has the variable i",
			By(numbered[0], numbered[1], back, pairs.Fst.At(i, unitPoint)))
	}),
})}

// ConeRearPlacementEval — the evaluation of cone_rear_placement, where it puts an index: a leg j at its site
// z(j), and the rear index C.legs + j of the pair δ(j), j < N, at r times the point of the pair.
var ConeRearPlacementEval = coneRearPlacementEvalThm{family.Add(registry.ProofEntry{
	Name: "ConeRearPlacementEval",
	Key:  "prop_a2c1ab2d51b34e24",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num. " +
			"∀z:(num → num → real). " +
			"∀r:real. " +
			"∀j:num.",
		Conclusion: "(j < C.legs ⇒ cone_rear_placement(C, δ, N, z, r, j) = z(j)) ∧ " +
			"(j < N ⇒ cone_rear_placement(C, δ, N, z, r, C.legs + j) = (λk:num. r * snd(δ(j), k)))",
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		z *Arrow[Nat, Fun[Nat, Real]],
		r *Expr[Real],
		j *Expr[Nat],
	) {
		a.Show(
			"the placement reads z at a leg, and at a rear index r times the point of the pair it numbers",
			Simp(Fwd(ConeRearPlacementDef)),
			ByArith())
	}),
})}

// ConeRelabelPair — relabeling a label of the tensor with rear taps of a context placed by z, at
// the radius r, as a label of the placed F: the pair, at a site s, of the pack of t with the rear
// word of q at s becomes the pack of the labels of the indices placed at s, t's at
// the legs and q's letter of each rear index's variable at the rear indices. A pair of labels keeps
// its first label at the even places 2n and its second at the odd places 2n + 1, and a pack keeps
// the label of the index j at the places num_pair(j, k); so «relabel» reads a leg j by label_unpack,
// at the even places 2·num_pair(j, k), which gives t's label back (LabelUnpackPair), and a rear index
// at the odd places 2·num_pair(i, k) + 1, in the rear word at the place of its variable i. A rear
// index placed at s carries a variable whose sector has s among its rear points at r, s being r
// times the point of the index's pair (ConeRearPlacementEval, ConeListedPairRear), so the rear word of q at
// s holds that variable's letter there.
var ConeRelabelPair = coneRelabelPairThm{family.Add(registry.ProofEntry{
	Name: "ConeRelabelPair",
	Key:  "prop_383105002b5e1dcc",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num. " +
			"∀z:(num → num → real). " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀t:(num → num → num). " +
			"∀q:(num → num).",
		Hypotheses: []string{
			"∀l:num. l < N ⇒ δ(l) ∈ «pairs»",
			"&0 < r",
		},
		Conclusion: "«relabel»(s, «pair») = label_pack(«indexLabels»)",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
			{Name: "pair", Text: "label_pair(label_pack(t), cone_rear_word(C, r, q, s))"},
			{Name: "indexLabels", Text: "λj:num. " +
				"    COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, " +
				"        COND(j < C.legs, t(j), number_label(q(fst(δ(j - C.legs))))), " +
				"        λk:num. 0)"},
			{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
				"    label_pack(λj:num. " +
				"            COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, " +
				"                COND(j < C.legs, " +
				"                    label_unpack(w, j), " +
				"                    λk:num. w(2 * num_pair(fst(δ(j - C.legs)), k) + 1)), " +
				"                λk:num. 0))"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		z *Arrow[Nat, Fun[Nat, Real]],
		r *Expr[Real],
		s *Expr[Fun[Nat, Real]],
		t *Arrow2[Nat, Nat, Nat],
		q *Arrow[Nat, Nat],
		listed, positive Fact,
	) {
		rearActive := a.Have(
			"a rear index placed at s carries a variable with s among the rear points of its sector at r",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"cone_rear_placement(C, δ, N, z, r, j) = s",
					"C.legs ≤ j",
					"j < C.legs + N",
				},
				Conclusion: "fst(δ(j - C.legs)) < C.arity ∧ " +
					"s ∈ sector_rear_points(C.sector(fst(δ(j - C.legs))), r)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"j is placed at s",
					"past the legs",
					"and below the rear ones")
				offset := b.Have(
					"j less the legs numbers a pair, and j is the legs plus it",
					"j - C.legs < N ∧ C.legs + (j - C.legs) = j",
					ByArith(given[1], given[2]))
				b.Show(
					"s is r times that pair's point, a rear point of the pair's variable at the radius r",
					By(
						given[0],
						given[1],
						given[2],
						ConeRearPlacementEval.At(C, δ, N, z, r, b.TermAs[Nat]("j - C.legs")),
						offset,
						listed,
						positive,
						ConeListedPairRear.At(C, δ, N, r, b.TermAs[Nat]("j - C.legs"))))
			}))
		each := a.Have(
			"index by index the relabeled pair reads t at a leg and q's letter at a rear index placed at s",
			"∀j:num. "+
				"    COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, "+
				"        COND(j < C.legs, "+
				"            label_unpack(«pair», j), "+
				"            λk:num. «pair»(2 * num_pair(fst(δ(j - C.legs)), k) + 1)), "+
				"        λk:num. 0) = "+
				"    «indexLabels»(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N"))
				b.When(
					"j is an index placed at s",
					func(c *Argument, here Fact) {
						c.Cases(c.Term("j < C.legs"))
						c.When(
							"a leg reads, at the even places, its label in the pack of t",
							func(d *Argument, leg Fact) {
								d.Show(
									"t's label of the leg on both sides",
									Simp(Fwd(index_placement.LabelUnpackPair)),
									By(leg, here))
							})
						c.Otherwise(
							"a rear index reads, at the odd places, the rear word at its variable, active at s",
							func(d *Argument, rear Fact) {
								d.Show(
									"q's letter of the variable on both sides",
									Simp(Fwd(site_tensor.LabelPairEval), Fwd(index_placement.LabelPackEval), Fwd(ConeRearWordDef)),
									ByArith(rear, here, rearActive.At(j)))
							})
					})
				b.Otherwise(
					"any other index reads λk. 0",
					func(c *Argument, away Fact) {
						c.Show(
							"on both sides",
							By(away))
					})
			}))
		a.Show(
			"so the two packs agree",
			Simp(Fwd(each)),
			Refl())
	}),
})}

// ConeIndexLabelsChoice — the labels the relabeling gives the numbered indices placed at s, read off
// a choice t of the body's labels on the legs at s and an assignment q, are a choice of the labels of
// the one tensor F on those indices. F has the body's labels at a leg and the letters of a rear
// index's variable there (ConeLetteredLabels). A leg placed at s carries t's label, one of the
// body's; a rear index carries the letter q gives its variable, one of the variable's alphabet; an
// index past the rear ones carries λk. 0, the one label F has there.
var ConeIndexLabelsChoice = coneIndexLabelsChoiceThm{family.Add(registry.ProofEntry{
	Name: "ConeIndexLabelsChoice",
	Key:  "prop_7578abe838b8d9fd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num. " +
			"∀z:(num → num → real). " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀t:(num → num → num). " +
			"∀q:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
			"q ∈ cone_assignments(C)",
			"t ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(q).labels)",
		},
		Conclusion: "«indexLabels» ∈ " +
			"indexed_functions({j:num | cone_rear_placement(C, δ, N, z, r, j) = s}, " +
			"    λj:num. λk:num. 0, " +
			"    cone_lettered(K, C, δ, N).labels)",
		Abbrev: Abbrev{
			{Name: "letters", Text: "λl:num. " +
				"    COND(l < N, {number_label(a) | a | a ∈ C.alphabet(fst(δ(l)))}, {λk:num. 0})"},
			{Name: "indexLabels", Text: "λj:num. " +
				"    COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, " +
				"        COND(j < C.legs, t(j), number_label(q(fst(δ(j - C.legs))))), " +
				"        λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		z *Arrow[Nat, Fun[Nat, Real]],
		r *Expr[Real],
		s *Expr[Fun[Nat, Real]],
		t *Arrow2[Nat, Nat, Nat],
		q *Arrow[Nat, Nat],
		context, variables, qIn, tChoice Fact,
	) {
		labelsF := a.Have(
			"F has the body's labels at a leg and the letters of a rear index's variable at a rear index",
			"cone_lettered(K, C, δ, N).labels = "+
				"(λj:num. COND(j < C.legs, C.body(q).labels(j), «letters»(j - C.legs)))",
			By(context, qIn, ConeLetteredLabels))
		placed := a.Have(
			"an index placed at s carries one of F's labels there",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"cone_rear_placement(C, δ, N, z, r, j) = s",
				},
				Conclusion: "«indexLabels»(j) ∈ COND(j < C.legs, C.body(q).labels(j), «letters»(j - C.legs))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				at := b.Assume()
				b.Cases(b.Term("j < C.legs"))
				b.When(
					"a leg placed at s has z(j) = s, where t takes one of the body's labels",
					func(c *Argument, leg Fact) {
						c.Show(
							"t's label of the leg",
							ByArith(
								leg,
								at,
								ConeRearPlacementEval.At(C, δ, N, z, r, j),
								tChoice,
								indexed_functions.IndexedFunctionsCoordinate))
					})
				b.Otherwise(
					"an index past the legs is a rear index or one past them",
					func(c *Argument, rear Fact) {
						c.Cases(c.Term("j < C.legs + N"))
						c.When(
							"a rear index carries q's letter of its variable, a letter of the variable's alphabet",
							func(d *Argument, inRange Fact) {
								offset := d.Have(
									"its offset numbers a pair",
									"j - C.legs < N",
									ByArith(rear, inRange))
								assigned := d.Unfolded(qIn, cone_context.ConeAssignmentsDef)
								letter := d.Have(
									"q gives it a letter of its alphabet, its variable being one of the context's",
									"q(fst(δ(j - C.legs))) ∈ C.alphabet(fst(δ(j - C.legs)))",
									ByIndex(offset, variables.At(d.TermAs[Nat]("j - C.legs")), assigned))
								d.Show(
									"the letters of the variable are F's labels at the index",
									Simp(Fwd(rear), Fwd(inRange), Fwd(offset), Fwd(at)),
									BySets(letter))
							})
						c.Otherwise(
							"an index past the rear ones carries λk. 0, the one label F has there",
							func(d *Argument, beyond Fact) {
								offset := d.Have(
									"its offset numbers no pair",
									"¬(j - C.legs < N)",
									ByArith(beyond))
								d.Show(
									"λk. 0 is the one label there",
									Simp(Fwd(rear), Fwd(beyond), Fwd(offset)),
									BySets())
							})
					})
			}))
		unplaced := a.Have(
			"an index placed elsewhere carries λk. 0",
			"∀j:num. ¬(cone_rear_placement(C, δ, N, z, r, j) = s) ⇒ «indexLabels»(j) = (λk:num. 0)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				away := b.Assume()
				b.Show(
					"the index is not placed at s",
					By(away))
			}))
		a.Show(
			"so the labels are a choice of F's on the indices placed at s",
			Simp(Fwd(labelsF), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(unplaced, placed))
	}),
})}

// ConeRelabelInto — relabeling a label of the tensor with rear taps of the context placed by z, at
// the radius r, at a site s gives a label of the placed F there: the label pairs the pack of a choice t
// of the body's labels at the legs placed at s with the rear word of an assignment q
// (ConeBackedPlaceLabels), its relabeling is the pack of the labels ℓ of the indices placed at s
// (ConeRelabelPair), and ℓ is a choice of F's labels on those indices (ConeIndexLabelsChoice), whose
// pack is a label of the placed F at s (index_placement.SiteGroupLabelPack).
var ConeRelabelInto = coneRelabelIntoThm{family.Add(registry.ProofEntry{
	Name: "ConeRelabelInto",
	Key:  "prop_b802f2091bfe2ee4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num. " +
			"∀z:(num → num → real). " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"∀l:num. l < N ⇒ δ(l) ∈ «pairs»",
			"&0 < r",
			"w ∈ cone_backed(K, cone_place(C, z), r).labels(s)",
		},
		Conclusion: "«relabel»(s, w) ∈ «placed».labels(s)",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
			{Name: "placed", Text: "site_group(field_ring(K), " +
				"    cone_lettered(K, C, δ, N), " +
				"    cone_rear_placement(C, δ, N, z, r))"},
			{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
				"    label_pack(λj:num. " +
				"            COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, " +
				"                COND(j < C.legs, " +
				"                    label_unpack(w, j), " +
				"                    λk:num. w(2 * num_pair(fst(δ(j - C.legs)), k) + 1)), " +
				"                λk:num. 0))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		z *Arrow[Nat, Fun[Nat, Real]],
		r *Expr[Real],
		s *Expr[Fun[Nat, Real]],
		w *Expr[Fun[Nat, Nat]],
		context, listed, positive, member Fact,
	) {
		t, q, chosen := a.Obtain2As[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]](
			"w pairs the pack of a choice t at the body of an assignment q with q's rear word at s",
			"∃t:(num → num → num). ∃q:(num → num). "+
				"    q ∈ cone_assignments(C) ∧ "+
				"    t ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(q).labels) ∧ "+
				"    w = label_pair(label_pack(t), cone_rear_word(C, r, q, s))",
			By(member, context, ConeBackedPlaceLabels.At(K, ν, C, z, r, s, w)),
			Named("t", "q"))
		parts := a.Conjuncts(
			chosen,
			"q is an assignment",
			"t is a choice of the body's labels at s",
			"w is their pair")
		labels, labelsDef := a.LetAs[Fun2[Nat, Nat, Nat]](
			"ℓ",
			"λj:num. "+
				"    COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, "+
				"        COND(j < C.legs, t(j), number_label(q(fst(δ(j - C.legs))))), "+
				"        λk:num. 0)")
		relabeled := a.Have(
			"relabeling w gives the pack of the labels ℓ of the indices placed at s",
			"«relabel»(s, w) = label_pack(ℓ)",
			By(labelsDef, parts[2], listed, positive, ConeRelabelPair.At(C, δ, N, z, r, s, t, q)))
		choice := a.Have(
			"ℓ is a choice of F's labels on the indices placed at s",
			"ℓ ∈ "+
				"indexed_functions({j:num | cone_rear_placement(C, δ, N, z, r, j) = s}, "+
				"    λj:num. λk:num. 0, "+
				"    cone_lettered(K, C, δ, N).labels)",
			By(
				labelsDef,
				context,
				listed,
				parts[0],
				parts[1],
				ConeIndexLabelsChoice.At(K, ν, C, δ, N, z, r, s, t, q)))
		a.Show(
			"so the relabeled w, the pack of ℓ, is a label of the placed F at s",
			By(
				relabeled,
				choice,
				index_placement.SiteGroupLabelPack.At(
					a.TermAs[RingOps[A]]("field_ring(K)"),
					a.TermAs[SiteTensor[A, Nat]]("cone_lettered(K, C, δ, N)"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("cone_rear_placement(C, δ, N, z, r)"),
					s,
					labels)))
	}),
})}

// ConeRelabelOnto — every label of the placed tensor F at a site s is the relabeling of a label of
// the tensor with rear taps of the context placed by z, at the radius r. The label is the pack of a
// choice y of F's labels on the indices placed at s. Let t read y at the legs, and let q give each
// variable with s among its rear points at r the letter y carries at the rear index of the pair of
// the variable and s/r (ConeRearPairListed), and the letter of a fixed assignment x₀ to every other
// variable. Then q is an assignment whose letters y carries at the rear indices placed at s, t is a
// choice of the body's labels at the legs placed at s, and the pair of the pack of t with the rear
// word of q at s is a label of the tensor with rear taps, whose relabeling reads y index by index
// (ConeRelabelPair).
var ConeRelabelOnto = coneRelabelOntoThm{family.Add(registry.ProofEntry{
	Name: "ConeRelabelOnto",
	Key:  "prop_330cd659034e78de",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀ι:(prod(num, num → real) → num). " +
			"∀N:num. " +
			"∀z:(num → num → real). " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"∀l:num. l < N ⇒ δ(l) ∈ «pairs» ∧ ι(δ(l)) = l",
			"∀d:prod(num, num → real). d ∈ «pairs» ⇒ ι(d) < N ∧ δ(ι(d)) = d",
			"&0 < r",
			"w ∈ «placed».labels(s)",
		},
		Conclusion: "∃u:(num → num). " +
			"    u ∈ cone_backed(K, cone_place(C, z), r).labels(s) ∧ «relabel»(s, u) = w",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
			{Name: "letters", Text: "λl:num. " +
				"    COND(l < N, {number_label(a) | a | a ∈ C.alphabet(fst(δ(l)))}, {λk:num. 0})"},
			{Name: "placed", Text: "site_group(field_ring(K), " +
				"    cone_lettered(K, C, δ, N), " +
				"    cone_rear_placement(C, δ, N, z, r))"},
			{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
				"    label_pack(λj:num. " +
				"            COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, " +
				"                COND(j < C.legs, " +
				"                    label_unpack(w, j), " +
				"                    λk:num. w(2 * num_pair(fst(δ(j - C.legs)), k) + 1)), " +
				"                λk:num. 0))"},

			// What a choice y of F's labels gives back: its labels at the legs, and the assignment
			// that reads y's letters at the variables with s among their rear points and x elsewhere.
			{Name: "legPart", Text: "λy:(num → num → num). λj:num. COND(j < C.legs, y(j), λk:num. 0)"},
			{Name: "rearPart", Text: "λx:(num → num). λy:(num → num → num). λi:num. " +
				"    COND(i < C.arity ∧ s ∈ sector_rear_points(C.sector(i), r), " +
				"        y(C.legs + ι((i, λh:num. s(h) / r)), 0), " +
				"        x(i))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			legChoice := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀C:cone_context(A). " +
					"∀δ:(num → prod(num, num → real)). " +
					"∀N:num. " +
					"∀z:(num → num → real). " +
					"∀r:real. " +
					"∀s:(num → real). " +
					"∀q:(num → num). " +
					"∀y:(num → num → num).",
				Hypotheses: []string{
					"cone_context_on(K, ν, C)",
					"q ∈ cone_assignments(C)",
					"y ∈ " +
						"indexed_functions({j:num | cone_rear_placement(C, δ, N, z, r, j) = s}, " +
						"    λj:num. λk:num. 0, " +
						"    cone_lettered(K, C, δ, N).labels)",
				},
				Conclusion: "«legPart»(y) ∈ " +
					"indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(q).labels)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					C *Expr[ConeContext[A]],
					δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
					N *Expr[Nat],
					z *Arrow[Nat, Fun[Nat, Real]],
					r *Expr[Real],
					s *Expr[Fun[Nat, Real]],
					q *Arrow[Nat, Nat],
					y *Arrow2[Nat, Nat, Nat],
					context, qIn, yChoice Fact,
				) {
					labelsF := a.Have(
						"F has the body's labels at a leg",
						"cone_lettered(K, C, δ, N).labels = "+
							"(λj:num. COND(j < C.legs, C.body(q).labels(j), «letters»(j - C.legs)))",
						By(context, qIn, ConeLetteredLabels))
					choice := a.Simplified(yChoice, Fwd(labelsF))
					active := a.Have(
						"at an index placed at s, y takes one of F's labels",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"cone_rear_placement(C, δ, N, z, r, j) = s",
							},
							Conclusion: "y(j) ∈ COND(j < C.legs, C.body(q).labels(j), «letters»(j - C.legs))",
						},
						ByIndex(choice))
					inactive := a.Have(
						"at any other index, y takes λk. 0",
						"∀j:num. ¬(cone_rear_placement(C, δ, N, z, r, j) = s) ⇒ y(j) = (λk:num. 0)",
						ByIndex(choice))
					atLeg := a.Have(
						"a leg stands at its site z(i): at s, y gives it one of the body's labels, and elsewhere λk. 0",
						"∀i:num. i < C.legs ⇒ (z(i) = s ⇒ y(i) ∈ C.body(q).labels(i)) ∧ (z(i) ≠ s ⇒ y(i) = (λk:num. 0))",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							leg := b.Assume()
							at := b.Have(
								"the leg is placed at its site",
								"cone_rear_placement(C, δ, N, z, r, i) = z(i)",
								By(leg, ConeRearPlacementEval.At(C, δ, N, z, r, i)))
							b.Show(
								"and F has the body's labels at a leg",
								By(leg, at, active.At(i), inactive.At(i)))
						}))
					pastLegs := a.Have(
						"past the legs the body has the one label λk. 0",
						"∀i:num. ¬(i < C.legs) ⇒ C.body(q).labels(i) = {λk:num. 0}",
						By(context, qIn, cone_context.ConeBodyOffLegs))
					a.Show(
						"which the leg part of y takes there",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(atLeg, pastLegs))
				})
			rearAssignment := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀C:cone_context(A). " +
					"∀δ:(num → prod(num, num → real)). " +
					"∀ι:(prod(num, num → real) → num). " +
					"∀N:num. " +
					"∀z:(num → num → real). " +
					"∀r:real. " +
					"∀s:(num → real). " +
					"∀x:(num → num). " +
					"∀y:(num → num → num).",
				Hypotheses: []string{
					"cone_context_on(K, ν, C)",
					"∀l:num. l < N ⇒ δ(l) ∈ «pairs» ∧ ι(δ(l)) = l",
					"∀d:prod(num, num → real). d ∈ «pairs» ⇒ ι(d) < N ∧ δ(ι(d)) = d",
					"&0 < r",
					"x ∈ cone_assignments(C)",
					"y ∈ " +
						"indexed_functions({j:num | cone_rear_placement(C, δ, N, z, r, j) = s}, " +
						"    λj:num. λk:num. 0, " +
						"    cone_lettered(K, C, δ, N).labels)",
				},
				Conclusion: "«rearPart»(x, y) ∈ cone_assignments(C) ∧ " +
					"(∀j:num. " +
					"    C.legs ≤ j ∧ j < C.legs + N ∧ cone_rear_placement(C, δ, N, z, r, j) = s ⇒ " +
					"    number_label(«rearPart»(x, y, fst(δ(j - C.legs)))) = y(j))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					C *Expr[ConeContext[A]],
					δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
					ι *Arrow[Prod[Nat, Fun[Nat, Real]], Nat],
					N *Expr[Nat],
					z *Arrow[Nat, Fun[Nat, Real]],
					r *Expr[Real],
					s *Expr[Fun[Nat, Real]],
					x *Arrow[Nat, Nat],
					y *Arrow2[Nat, Nat, Nat],
					context, listed, indexed, positive, xIn, yChoice Fact,
				) {
					labelsF := a.Have(
						"F has the letters of a rear index's variable at a rear index",
						"cone_lettered(K, C, δ, N).labels = "+
							"(λj:num. COND(j < C.legs, C.body(x).labels(j), «letters»(j - C.legs)))",
						By(context, xIn, ConeLetteredLabels))
					choice := a.Simplified(yChoice, Fwd(labelsF))
					_, qDef := a.LetAs[Fun[Nat, Nat]]("q", "«rearPart»(x, y)")
					rearLetter := a.Have(
						"at a rear index placed at s, q gives the index's variable "+
							"a letter of its alphabet, whose label y carries there",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"C.legs ≤ j",
								"j < C.legs + N",
								"cone_rear_placement(C, δ, N, z, r, j) = s",
							},
							Conclusion: "q(fst(δ(j - C.legs))) ∈ C.alphabet(fst(δ(j - C.legs))) ∧ " +
								"number_label(q(fst(δ(j - C.legs)))) = y(j)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							given := b.Conjuncts(
								b.Assume(),
								"j is past the legs",
								"and below the rear ones",
								"and placed at s")
							l := b.TermAs[Nat]("j - C.legs")
							labelled := b.Have(
								"y carries there the label of a letter of the variable of j's pair",
								"y(j) ∈ {number_label(a) | a | a ∈ C.alphabet(fst(δ(j - C.legs)))}",
								ByArith(given[0], given[1], given[2], choice, indexed_functions.IndexedFunctionsCoordinate))
							_, letter := b.UnpackAs[Nat](labelled, "a")
							offset := b.Have(
								"j less the legs numbers a pair, and j is the legs plus it",
								"j - C.legs < N ∧ C.legs + (j - C.legs) = j",
								ByArith(given[0], given[1]))
							sIs := b.Have(
								"s is r times the pair's point, j being placed there",
								"s = (λk:num. r * snd(δ(j - C.legs), k))",
								By(given[2], offset, ConeRearPlacementEval.At(C, δ, N, z, r, l)))
							rearAt := b.Have(
								"a rear point of the sector of the pair's variable at r, the variable one of the context's",
								"fst(δ(j - C.legs)) < C.arity ∧ s ∈ sector_rear_points(C.sector(fst(δ(j - C.legs))), r)",
								By(sIs, offset, listed, positive, ConeListedPairRear.At(C, δ, N, r, l)))
							down := b.Have(
								"and s/r is the pair's point",
								"(λh:num. s(h) / r) = snd(δ(j - C.legs))",
								Derive(func(c *Argument) {
									c.Do(Funext())
									c.FixAs[Nat]("h")
									c.Show(
										"r times the point, divided by r",
										ByArith(positive, sIs))
								}))
							pairIs := b.Have(
								"the pair of the variable and s/r is the pair of j",
								"(fst(δ(j - C.legs)), λh:num. s(h) / r) = δ(j - C.legs)",
								By(Normalized, down, pairs.PairEta.At(b.TermAs[Prod[Nat, Fun[Nat, Real]]]("δ(j - C.legs)"))))
							read := b.Have(
								"q reads y at the rear index of the pair of the variable and s/r",
								"q(fst(δ(j - C.legs))) = y(C.legs + ι((fst(δ(j - C.legs)), λh:num. s(h) / r)), 0)",
								By(qDef, rearAt))
							b.Show(
								"that rear index is j, ι numbering j's pair by j less "+
									"the legs, and the label of a letter reads it at 0",
								By(letter, site_tensor.NumberLabelDef, read, pairIs, offset, listed.At(l)))
						}))
					letterActive := a.Have(
						"q gives a variable with s among its rear points the letter y carries at its pair's rear index",
						"∀i:num. i < C.arity ∧ s ∈ sector_rear_points(C.sector(i), r) ⇒ q(i) ∈ C.alphabet(i)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							given := b.Conjuncts(
								b.Assume(),
								"i is a variable",
								"with s among its rear points at r")
							pair := b.Conjuncts(
								GroupPremises(indexed, positive, given[0], given[1], ConeRearPairListed.At(C, δ, ι, N, r, s, i)),
								"ι numbers the pair of i and s/r below N",
								"its variable is i",
								"and r times its point is s")
							rearIndex := b.TermAs[Nat]("C.legs + ι((i, λh:num. s(h) / r))")
							placedAt := b.Have(
								"its rear index is placed at r times the pair's point, which is s",
								"cone_rear_placement(C, δ, N, z, r, C.legs + ι((i, λh:num. s(h) / r))) = s",
								ByArith(
									pair[0],
									pair[2],
									ConeRearPlacementEval.At(C, δ, N, z, r, b.TermAs[Nat]("ι((i, λh:num. s(h) / r))"))))
							b.Show(
								"a letter of the alphabet of the pair's variable, which is i",
								ByArith(pair[0], pair[1], placedAt, rearLetter.At(rearIndex)))
						}))
					elsewhere := a.Have(
						"and to every other variable, and past the variables, what x gives",
						"∀i:num. ¬(i < C.arity ∧ s ∈ sector_rear_points(C.sector(i), r)) ⇒ q(i) = x(i)",
						By(qDef))
					assignment := a.Have(
						"so q is an assignment, as x is",
						"q ∈ cone_assignments(C)",
						Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(
							letterActive,
							elsewhere,
							a.Simplified(
								xIn,
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(indexed_functions.IndexedFunctionsDef))))
					a.Show(
						"an assignment whose letters at the rear indices placed at s are the ones y carries",
						By(qDef, assignment, rearLetter))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					C *Expr[ConeContext[A]],
					δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
					ι *Arrow[Prod[Nat, Fun[Nat, Real]], Nat],
					N *Expr[Nat],
					z *Arrow[Nat, Fun[Nat, Real]],
					r *Expr[Real],
					s *Expr[Fun[Nat, Real]],
					w *Expr[Fun[Nat, Nat]],
					context, listed, indexed, positive, member Fact,
				) {
					x0, inA := a.ObtainAs[Fun[Nat, Nat]](
						"an assignment x₀, the context having one",
						"∃x:(num → num). x ∈ cone_assignments(C)",
						BySets(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)),
						Named("x₀"))
					y, chosen := a.ObtainAs[Fun2[Nat, Nat, Nat]](
						"w is the pack of a choice y of F's labels on the indices placed at s",
						"∃y:(num → num → num). "+
							"    y ∈ "+
							"    indexed_functions({j:num | cone_rear_placement(C, δ, N, z, r, j) = s}, "+
							"        λj:num. λk:num. 0, "+
							"        cone_lettered(K, C, δ, N).labels) ∧ "+
							"    w = label_pack(y)",
						By(member, index_placement.SiteGroupLabel),
						Named("y"))
					choice := a.Conjuncts(
						chosen,
						"y is a choice of F's labels at s",
						"w is its pack")
					yChoice, packed := choice[0], choice[1]
					t, tDef := a.LetAs[Fun2[Nat, Nat, Nat]]("t", "«legPart»(y)")
					q, qDef := a.LetAs[Fun[Nat, Nat]]("q", "«rearPart»(x₀, y)")
					rear := a.Have(
						"q is an assignment, and at a rear index placed at s "+
							"the label of its letter of the index's variable is y's",
						"q ∈ cone_assignments(C) ∧ "+
							"(∀j:num. "+
							"    C.legs ≤ j ∧ j < C.legs + N ∧ cone_rear_placement(C, δ, N, z, r, j) = s ⇒ "+
							"    number_label(q(fst(δ(j - C.legs)))) = y(j))",
						qDef.Rw(),
						By(
							context,
							listed,
							indexed,
							positive,
							inA,
							yChoice,
							At(rearAssignment, K, ν, C, δ, ι, N, z, r, s, x0, y)))
					tIn := a.Have(
						"t is a choice of the body's labels on the legs placed at s",
						"t ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(q).labels)",
						tDef.Rw(),
						By(context, rear, yChoice, At(legChoice, K, ν, C, δ, N, z, r, s, q, y)))
					u := a.TermAs[Fun[Nat, Nat]]("label_pair(label_pack(t), cone_rear_word(C, r, q, s))")
					uIn := a.Have(
						"u, the pair of the pack of t with the rear word of q at s, is a label of the tensor at s",
						"label_pair(label_pack(t), cone_rear_word(C, r, q, s)) ∈ "+
							"cone_backed(K, cone_place(C, z), r).labels(s)",
						By(context, rear, tIn, ConeBackedPlaceLabels.At(K, ν, C, z, r, s, u)))
					labelsF := a.Have(
						"F has the letters of a rear index's variable at a "+
							"rear index, and the one label λk. 0 past the rear ones",
						"cone_lettered(K, C, δ, N).labels = "+
							"(λj:num. COND(j < C.legs, C.body(x₀).labels(j), «letters»(j - C.legs)))",
						By(context, inA, ConeLetteredLabels))
					active := a.Have(
						"at an index placed at s, y takes one of F's labels",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"cone_rear_placement(C, δ, N, z, r, j) = s",
							},
							Conclusion: "y(j) ∈ COND(j < C.legs, C.body(x₀).labels(j), «letters»(j - C.legs))",
						},
						ByIndex(a.Simplified(yChoice, Fwd(labelsF))))
					inactive := a.Have(
						"at any other index, y takes λk. 0",
						"∀j:num. ¬(cone_rear_placement(C, δ, N, z, r, j) = s) ⇒ y(j) = (λk:num. 0)",
						ByIndex(yChoice))
					_, labelsDef := a.LetAs[Fun2[Nat, Nat, Nat]](
						"ℓ",
						"λj:num. "+
							"    COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, "+
							"        COND(j < C.legs, t(j), number_label(q(fst(δ(j - C.legs))))), "+
							"        λk:num. 0)")
					perIndex := a.Have(
						"the labels ℓ the relabeling gives the indices placed at s are y's, index by index",
						"ℓ = y",
						labelsDef.Rw(),
						Funext(),
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							b.Cases(b.Term("cone_rear_placement(C, δ, N, z, r, j) = s"))
							b.When(
								"an index placed at s",
								func(c *Argument, at Fact) {
									c.Cases(c.Term("j < C.legs"))
									c.When(
										"a leg reads y through t",
										func(d *Argument, leg Fact) {
											d.Show(
												"t is y at a leg",
												ByArith(at, leg, tDef))
										})
									c.Otherwise(
										"past the legs",
										func(d *Argument, past Fact) {
											d.Cases(d.Term("j < C.legs + N"))
											d.When(
												"a rear index reads the label of q's letter, which is y's label there",
												func(e *Argument, inRange Fact) {
													e.Show(
														"q's letter is the one y carries",
														ByArith(at, past, inRange, rear))
												})
											d.Otherwise(
												"an index past the rear ones reads λk. 0, F's one label there",
												func(e *Argument, beyond Fact) {
													offset := e.Have(
														"its offset numbers no pair",
														"¬(j - C.legs < N)",
														ByArith(past, beyond))
													only := e.Have(
														"y takes the one label λk. 0 there",
														"y(j) = (λk:num. 0)",
														BySets(e.Simplified(GroupPremises(at, active.At(j)), Fwd(past), Fwd(offset))))
													e.Show(
														"both read λk. 0",
														By(Normalized, beyond, only))
												})
										})
								})
							b.Otherwise(
								"an index placed elsewhere reads λk. 0, as y does",
								func(c *Argument, away Fact) {
									c.Show(
										"y takes λk. 0 there",
										By(away, inactive.At(j)))
								})
						}))
					relabelPair := a.Have(
						"relabeling u gives the pack of ℓ",
						"«relabel»(s, label_pair(label_pack(t), cone_rear_word(C, r, q, s))) = label_pack(ℓ)",
						By(labelsDef, listed, positive, ConeRelabelPair.At(C, δ, N, z, r, s, t, q)))
					a.Take(u)
					a.Show(
						"u is a label of the tensor with rear taps that relabels to the pack of ℓ, which is y's pack w",
						By(uIn, relabelPair, perIndex, packed))
				})
		}),
})}

// ConeRearWordsAgree — the rear words at r of a family Q of assignments, read at each site s at
// Q(s), are those of one assignment x exactly when Q at r times the point of each listed pair gives
// the pair's variable x's letter. At a site the two rear words agree exactly when the letters of the
// variables with s among their rear points do (PackedLetters); a listed pair's variable has r times
// its point among them (ConeListedPairRear), and a variable with s among them is the variable of a
// listed pair whose point r scales to s (ConeRearPairListed).
var ConeRearWordsAgree = coneRearWordsAgreeThm{family.Add(registry.ProofEntry{
	Name: "ConeRearWordsAgree",
	Key:  "prop_8f2bbb21a20c74af",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀ι:(prod(num, num → real) → num). " +
			"∀N:num. " +
			"∀r:real. " +
			"∀Q:((num → real) → num → num). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"∀l:num. l < N ⇒ δ(l) ∈ «pairs»",
			"∀d:prod(num, num → real). d ∈ «pairs» ⇒ ι(d) < N ∧ δ(ι(d)) = d",
			"&0 < r",
		},
		Conclusion: "(λs:(num → real). cone_rear_word(C, r, Q(s), s)) = cone_rear_word(C, r, x) ⇔ " +
			"(∀l:num. l < N ⇒ Q(λk:num. r * snd(δ(l), k), fst(δ(l))) = x(fst(δ(l))))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
		},
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		ι *Arrow[Prod[Nat, Fun[Nat, Real]], Nat],
		N *Expr[Nat],
		r *Expr[Real],
		Q *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
		x *Arrow[Nat, Nat],
		listed, indexed, positive Fact,
	) {
		atSite := a.Have(
			"at a site s two rear words agree exactly when the "+
				"letters of the variables with s among their rear points do",
			"∀s:(num → real). ∀u:(num → num). "+
				"    cone_rear_word(C, r, u, s) = cone_rear_word(C, r, x, s) ⇔ "+
				"    (∀i:num. i < C.arity ∧ s ∈ sector_rear_points(C.sector(i), r) ⇒ u(i) = x(i))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("s")
				b.FixAs[Fun[Nat, Nat]]("u")
				b.Show(
					"the rear words pack the letters of those variables",
					Simp(Fwd(ConeRearWordDef)),
					By(Where(
						index_placement.PackedLetters,
						"P",
						b.TermAs[Fun[Nat, Bool]]("λi:num. i < C.arity ∧ s ∈ sector_rear_points(C.sector(i), r)"))))
			}))
		a.Iff()
		a.Forward(
			"at r times the point of a listed pair the rear words agree, "+
				"and the pair's variable has that site among its rear points",
			func(b *Argument, agree Fact) {
				l := b.FixAs[Nat]("l")
				inRange := b.Assume()
				site := b.TermAs[Fun[Nat, Real]]("λk:num. r * snd(δ(l), k)")
				words := b.Have(
					"the rear words agree there",
					"cone_rear_word(C, r, Q(λk:num. r * snd(δ(l), k)), λk:num. r * snd(δ(l), k)) = "+
						"cone_rear_word(C, r, x, λk:num. r * snd(δ(l), k))",
					By(Normalized, agree))
				b.Show(
					"so the letters of the pair's variable agree",
					By(
						inRange,
						listed,
						positive,
						ConeListedPairRear.At(C, δ, N, r, l),
						words,
						atSite.At(site, Q.Apply(site))))
			})
		a.Backward(
			"at a site s, a variable with s among its rear points is "+
				"the variable of a listed pair whose point r scales to s",
			func(b *Argument, agrees Fact) {
				b.Do(Funext())
				s := b.FixAs[Fun[Nat, Real]]("s")
				letters := b.Have(
					"Q(s) and x agree at the variables with s among their rear points",
					"∀i:num. i < C.arity ∧ s ∈ sector_rear_points(C.sector(i), r) ⇒ Q(s, i) = x(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						given := c.Conjuncts(
							c.Assume(),
							"i is a variable",
							"with s among its rear points at r")
						pair := c.Conjuncts(
							GroupPremises(indexed, positive, given[0], given[1], ConeRearPairListed.At(C, δ, ι, N, r, s, i)),
							"ι numbers the pair of i and s/r below N",
							"its variable is i",
							"and r times its point is s")
						c.Show(
							"Q at s gives i x's letter, by the pair's agreement",
							By(pair[1], pair[2], GroupPremises(pair[0], agrees.At(c.TermAs[Nat]("ι((i, λh:num. s(h) / r))")))))
					}))
				b.Show(
					"so the rear words agree at s",
					By(letters, atSite.At(s, Q.Apply(s))))
			})
	}),
})}

// ConeRelabelLabelCoefficients — at every choice y of the labels of the tensor with rear taps of the
// context placed by z, at the radius r, the tensor reads the coefficient the placed F reads at the
// relabeled choice. Each label of y pairs the pack of a choice T(s) of the body's labels at the legs
// placed at s with the rear word of an assignment Q(s) (ConeBackedPlaceLabels); choose T and Q at
// every site at once. Both coefficients at those pairs are sums over the assignments. The term at x
// reads the body at x at the choice T makes on the legs, times whether Q's rear words are x's
// (site_tensor.ProductCoeffPairing, index_placement.GroupCoeffPacking). The relabeled pair at s packs
// the labels of the indices placed at s (ConeRelabelPair), a choice of F's labels there
// (ConeIndexLabelsChoice), so the piece at x reads the body at x at the same choice, T taking λk. 0
// past the legs (cone_context.ConeBodyOffLegs), times whether the letters at the rear indices are x's; Q's rear
// words are x's exactly when they are (ConeRearWordsAgree).
var ConeRelabelLabelCoefficients = coneRelabelLabelCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "ConeRelabelLabelCoefficients",
	Key:  "prop_4ab2ed93556c7591",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀ι:(prod(num, num → real) → num). " +
			"∀N:num. " +
			"∀z:(num → num → real). " +
			"∀r:real. " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"∀l:num. l < N ⇒ δ(l) ∈ «pairs»",
			"∀d:prod(num, num → real). d ∈ «pairs» ⇒ ι(d) < N ∧ δ(ι(d)) = d",
			"&0 < r",
			"∀s:(num → real). y(s) ∈ cone_backed(K, cone_place(C, z), r).labels(s)",
		},
		Conclusion: "cone_backed(K, cone_place(C, z), r).coeff(y) = " +
			"«placed».coeff(λs:(num → real). «relabel»(s, y(s)))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
			{Name: "letters", Text: "λl:num. " +
				"    COND(l < N, {number_label(a) | a | a ∈ C.alphabet(fst(δ(l)))}, {λk:num. 0})"},
			{Name: "spelled", Text: "λx:(num → num). λl:num. " +
				"    COND(l < N, number_label(x(fst(δ(l)))), λk:num. 0)"},
			{Name: "piece", Text: "λx:(num → num). " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs, " +
				"        C.body(x), " +
				"        site_word(field_ring(K), «letters», «spelled»(x)))"},
			{Name: "placed", Text: "site_group(field_ring(K), " +
				"    cone_lettered(K, C, δ, N), " +
				"    cone_rear_placement(C, δ, N, z, r))"},
			{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
				"    label_pack(λj:num. " +
				"            COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, " +
				"                COND(j < C.legs, " +
				"                    label_unpack(w, j), " +
				"                    λk:num. w(2 * num_pair(fst(δ(j - C.legs)), k) + 1)), " +
				"                λk:num. 0))"},

			// The pairs of the packs of T with the rear words of Q, the rear words the assignments
			// have at a site, and the term of the tensor with rear taps at an assignment.
			{Name: "paired", Text: "λT:((num → real) → num → num → num). " +
				"λQ:((num → real) → num → num). " +
				"λs:(num → real). " +
				"    label_pair(label_pack(T(s)), cone_rear_word(C, r, Q(s), s))"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, u, d) | u | u ∈ cone_assignments(C)}"},
			{Name: "term", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), C.body(x), z), " +
				"        site_word(field_ring(K), «word», cone_rear_word(C, r, x)))"},

			{Name: "decomposes", Text: "λs:(num → real). λt:(num → num → num). λq:(num → num). " +
				"    q ∈ cone_assignments(C) ∧ " +
				"    t ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(q).labels) ∧ " +
				"    y(s) = label_pair(label_pack(t), cone_rear_word(C, r, q, s))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			termCoefficient := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀C:cone_context(A). " +
					"∀z:(num → num → real). " +
					"∀r:real. " +
					"∀T:((num → real) → num → num → num). " +
					"∀Q:((num → real) → num → num). " +
					"∀x:(num → num).",
				Hypotheses: []string{
					"cone_context_on(K, ν, C)",
					"∀s:(num → real). " +
						"    Q(s) ∈ cone_assignments(C) ∧ " +
						"    T(s) ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(Q(s)).labels)",
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "«term»(x).coeff(«paired»(T, Q)) = " +
					"C.body(x).coeff(λi:num. T(z(i), i)) * " +
					"COND((λs:(num → real). cone_rear_word(C, r, Q(s), s)) = cone_rear_word(C, r, x), " +
					"    field_ring(K).one, " +
					"    field_ring(K).zero)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					C *Expr[ConeContext[A]],
					z *Arrow[Nat, Fun[Nat, Real]],
					r *Expr[Real],
					T *Arrow[Fun[Nat, Real], Fun2[Nat, Nat, Nat]],
					Q *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
					x *Arrow[Nat, Nat],
					context cone_context.ConeContextFact[on.K],
					choices, xIn Fact,
				) {
					fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
					body := a.TermAs[SiteTensor[A, Nat]]("C.body(x)")
					atX := a.Have(
						"T chooses labels of the body at x, the body having one format",
						"∀s:(num → real). "+
							"    T(s) ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(x).labels)",
						Derive(func(b *Argument) {
							s := b.FixAs[Fun[Nat, Real]]("s")
							at := b.Conjuncts(
								choices.At(s),
								"Q(s) is an assignment",
								"T(s) a choice at the body there")
							format := b.Have(
								"the bodies at Q(s) and at x have one format",
								"C.body(Q(s)).labels = C.body(x).labels",
								By(at[0], xIn, cone_context.ConeOneFormat.Read(context).At(Q.Apply(s), x)))
							b.Show(
								"so T(s) chooses labels of the body at x",
								By(at[1], format))
						}))
					packs := a.Have(
						"so each pack of T is a label of the body at x grouped at z",
						"∀s:(num → real). label_pack(T(s)) ∈ site_group(field_ring(K), C.body(x), z).labels(s)",
						By(atX, At(index_placement.SiteGroupLabelPack, fieldRing, body, z)))
					words := a.Have(
						"each rear word of Q is a rear word of an assignment",
						"∀s:(num → real). cone_rear_word(C, r, Q(s), s) ∈ «word»(s)",
						Derive(func(b *Argument) {
							s := b.FixAs[Fun[Nat, Real]]("s")
							b.Show(
								"Q(s) is an assignment",
								BySets(choices.At(s)))
						}))
					group := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), C.body(x), z)")
					rear := a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
						"site_word(field_ring(K), «word», cone_rear_word(C, r, x))")
					pairing := a.Have(
						"the product reads its factors at the two halves of the pairs",
						"«term»(x).coeff(«paired»(T, Q)) = "+
							"site_group(field_ring(K), C.body(x), z).coeff(λs:(num → real). label_pack(T(s))) * "+
							"site_word(field_ring(K), «word», cone_rear_word(C, r, x)).coeff( "+
							"    λs:(num → real). cone_rear_word(C, r, Q(s), s))",
						By(
							packs,
							words,
							site_tensor.SiteWordDef,
							site_tensor.SiteLabelsDef,
							site_tensor.ProductCoeffPairing.At(
								fieldRing,
								group,
								rear,
								a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). label_pack(T(s))"),
								a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). cone_rear_word(C, r, Q(s), s)"))))
					packing := a.Have(
						"the grouped body reads the body at the choice T makes, leg by leg",
						"site_group(field_ring(K), C.body(x), z).coeff(λs:(num → real). label_pack(T(s))) = "+
							"C.body(x).coeff(λi:num. T(z(i), i))",
						By(atX, index_placement.GroupCoeffPacking.At(fieldRing, body, z, T)))
					a.Show(
						"and the basis tensor of x's rear taps reads whether Q's rear words are x's",
						pairing.Rw(),
						packing.Rw(),
						Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteCoeffDef)),
						Refl())
				})
			pairedCoefficients := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀C:cone_context(A). " +
					"∀δ:(num → prod(num, num → real)). " +
					"∀ι:(prod(num, num → real) → num). " +
					"∀N:num. " +
					"∀z:(num → num → real). " +
					"∀r:real. " +
					"∀T:((num → real) → num → num → num). " +
					"∀Q:((num → real) → num → num).",
				Hypotheses: []string{
					"cone_context_on(K, ν, C)",
					"∀l:num. l < N ⇒ δ(l) ∈ «pairs»",
					"∀d:prod(num, num → real). d ∈ «pairs» ⇒ ι(d) < N ∧ δ(ι(d)) = d",
					"&0 < r",
					"∀s:(num → real). " +
						"    Q(s) ∈ cone_assignments(C) ∧ " +
						"    T(s) ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(Q(s)).labels)",
				},
				Conclusion: "cone_backed(K, cone_place(C, z), r).coeff(«paired»(T, Q)) = " +
					"«placed».coeff(λs:(num → real). «relabel»(s, «paired»(T, Q, s)))",
				Abbrev: Abbrev{
					{Name: "labelsAt", Text: "λs:(num → real). λj:num. " +
						"    COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, " +
						"        COND(j < C.legs, T(s, j), number_label(Q(s, fst(δ(j - C.legs))))), " +
						"        λk:num. 0)"},
					{Name: "read", Text: "λj:num. «labelsAt»(cone_rear_placement(C, δ, N, z, r, j), j)"},
				},
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					C *Expr[ConeContext[A]],
					δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
					ι *Arrow[Prod[Nat, Fun[Nat, Real]], Nat],
					N *Expr[Nat],
					z *Arrow[Nat, Fun[Nat, Real]],
					r *Expr[Real],
					T *Arrow[Fun[Nat, Real], Fun2[Nat, Nat, Nat]],
					Q *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
					context, listed, indexed, positive, choices Fact,
				) {
					fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
					backedCoeff := a.Have(
						"the tensor with rear taps reads its coefficient at the pairs as the sum of its terms'",
						"cone_backed(K, cone_place(C, z), r).coeff(«paired»(T, Q)) = "+
							"module_sum(field_ring(K).add, "+
							"    field_ring(K).zero, "+
							"    cone_assignments(C), "+
							"    λx:(num → num). «term»(x).coeff(«paired»(T, Q)))",
						Simp(Fwd(ConeBackedPlace), Fwd(tensor_family.SiteFamilySumDef), Fwd(site_tensor.SiteCoeffDef)),
						Refl())
					placedCoeff := a.Have(
						"the placed F reads, at the relabeled pairs, F at the labels of each index at its site",
						"«placed».coeff(λs:(num → real). «relabel»(s, «paired»(T, Q, s))) = "+
							"cone_lettered(K, C, δ, N).coeff(«read»)",
						Derive(func(b *Argument) {
							relabelEach := b.Have(
								"the relabeled pair at s packs the labels of the indices placed at s",
								"∀s:(num → real). «relabel»(s, «paired»(T, Q, s)) = label_pack(«labelsAt»(s))",
								Derive(func(c *Argument) {
									s := c.FixAs[Fun[Nat, Real]]("s")
									c.Show(
										"by the relabeling of a pair",
										By(listed, positive, ConeRelabelPair.At(C, δ, N, z, r, s, T.Apply(s), Q.Apply(s))))
								}))
							labelsChoice := b.Have(
								"those labels are a choice of F's on the indices placed at s",
								"∀s:(num → real). "+
									"    «labelsAt»(s) ∈ "+
									"    indexed_functions({j:num | cone_rear_placement(C, δ, N, z, r, j) = s}, "+
									"        λj:num. λk:num. 0, "+
									"        cone_lettered(K, C, δ, N).labels)",
								Derive(func(c *Argument) {
									s := c.FixAs[Fun[Nat, Real]]("s")
									at := c.Conjuncts(
										choices.At(s),
										"Q(s) is an assignment",
										"T(s) a choice at the body there")
									c.Show(
										"by the choice the labels of the indices make",
										By(
											context,
											listed,
											at[0],
											at[1],
											ConeIndexLabelsChoice.At(K, ν, C, δ, N, z, r, s, T.Apply(s), Q.Apply(s))))
								}))
							b.Show(
								"the grouped F reads F at the choice the packs unpack to",
								Simp(Fwd(relabelEach)),
								By(
									labelsChoice,
									index_placement.GroupCoeffPacking.At(
										fieldRing,
										b.TermAs[SiteTensor[A, Nat]]("cone_lettered(K, C, δ, N)"),
										b.TermAs[Fun[Nat, Fun[Nat, Real]]]("cone_rear_placement(C, δ, N, z, r)"),
										b.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Nat]]("«labelsAt»"))))
						}))
					sumCoeff := a.Have(
						"which is the sum of the pieces'",
						"cone_lettered(K, C, δ, N).coeff(«read») = "+
							"module_sum(field_ring(K).add, "+
							"    field_ring(K).zero, "+
							"    cone_assignments(C), "+
							"    λx:(num → num). «piece»(x).coeff(«read»))",
						Simp(Fwd(ConeLetteredDef), Fwd(tensor_family.SiteFamilySumDef), Fwd(site_tensor.SiteCoeffDef)),
						Refl())
					pieceCoeff := a.Have(
						"the piece at x reads the body at x on the legs, "+
							"times whether the letters at the rear indices are x's",
						"∀x:(num → num). "+
							"    «piece»(x).coeff(«read») = "+
							"    C.body(x).coeff(λj:num. COND(j < C.legs, «read»(j), λk:num. 0)) * "+
							"    COND((λl:num. «read»(C.legs + l)) = «spelled»(x), field_ring(K).one, field_ring(K).zero)",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("x")
							b.Show(
								"the body beside the basis tensor of x's letters",
								Simp(
									Fwd(tensor_family.SiteJuxtaposeDef),
									Fwd(site_tensor.SiteWordDef),
									Fwd(site_tensor.SiteCoeffDef)),
								Refl())
						}))
					bodyArg := a.Have(
						"on the legs the piece reads the body at the choice T makes, T taking λk. 0 past the legs",
						"(λj:num. COND(j < C.legs, «read»(j), λk:num. 0)) = (λi:num. T(z(i), i))",
						Derive(func(b *Argument) {
							b.Do(Funext())
							j := b.FixAs[Nat]("j")
							b.Cases(b.Term("j < C.legs"))
							b.When(
								"a leg reads T at its site",
								func(c *Argument, leg Fact) {
									at := c.Have(
										"the leg stands at z(j)",
										"cone_rear_placement(C, δ, N, z, r, j) = z(j)",
										By(leg, ConeRearPlacementEval.At(C, δ, N, z, r, j)))
									c.Show(
										"so it reads T at z(j)",
										Simp(Fwd(at)),
										ByArith(leg))
								})
							b.Otherwise(
								"past the legs T takes the body's one label λk. 0",
								func(c *Argument, past Fact) {
									site := c.TermAs[Fun[Nat, Real]]("z(j)")
									at := c.Conjuncts(
										choices.At(site),
										"Q(z(j)) is an assignment",
										"T(z(j)) a choice at the body there")
									label := c.Have(
										"T(z(j)) takes a label of the body at j",
										"T(z(j), j) ∈ C.body(Q(z(j))).labels(j)",
										ByIndex(at[1]))
									only := c.Have(
										"the one label there, λk. 0",
										"T(z(j), j) = (λk:num. 0)",
										BySets(
											label,
											GroupPremises(context, at[0], past, cone_context.ConeBodyOffLegs.At(K, ν, C, Q.Apply(site), j))))
									c.Show(
										"both read λk. 0",
										By(past, only))
								})
						}))
					readRear := a.Have(
						"at a rear index the piece reads the label of Q's letter at r times the pair's point",
						"∀l:num. "+
							"    «read»(C.legs + l) = "+
							"    COND(l < N, number_label(Q(λk:num. r * snd(δ(l), k), fst(δ(l)))), λk:num. 0)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("l")
							b.Cases(b.Term("l < N"))
							b.When(
								"an index of a pair is placed at r times the pair's point",
								func(c *Argument, inRange Fact) {
									at := c.Have(
										"the index stands at r times the pair's point",
										"cone_rear_placement(C, δ, N, z, r, C.legs + l) = (λk:num. r * snd(δ(l), k))",
										By(inRange, ConeRearPlacementEval.At(C, δ, N, z, r, c.TermAs[Nat]("l"))))
									c.Show(
										"past the legs, below the rear ones",
										Simp(Fwd(at)),
										ByArith(inRange))
								})
							b.Otherwise(
								"an index past the pairs reads λk. 0",
								func(c *Argument, beyond Fact) {
									c.Show(
										"past the rear indices",
										ByArith(beyond))
								})
						}))
					lettersAgree := a.Have(
						"the letters at the rear indices are x's exactly when Q gives each pair's variable x's letter",
						"∀x:(num → num). "+
							"    (λl:num. «read»(C.legs + l)) = «spelled»(x) ⇔ "+
							"    (∀l:num. l < N ⇒ Q(λk:num. r * snd(δ(l), k), fst(δ(l))) = x(fst(δ(l))))",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("x")
							b.Do(Simp(Fwd(readRear)))
							b.Iff()
							b.Forward(
								"equal labels of letters have equal letters",
								func(c *Argument, same Fact) {
									c.FixAs[Nat]("l")
									inRange := c.Assume()
									at := c.Have(
										"the labels agree at l",
										"number_label(Q(λk:num. r * snd(δ(l), k), fst(δ(l)))) = number_label(x(fst(δ(l))))",
										By(inRange, same))
									c.Show(
										"and a label of a letter reads the letter at 0",
										By(at, site_tensor.NumberLabelDef))
								})
							b.Backward(
								"equal letters give equal labels",
								func(c *Argument, agree Fact) {
									c.Do(Funext())
									l := c.FixAs[Nat]("l")
									c.Cases(c.Term("l < N"))
									c.When(
										"at a pair's index",
										func(d *Argument, inRange Fact) {
											d.Show(
												"the letters agree",
												By(inRange, agree.At(l)))
										})
									c.Otherwise(
										"past the pairs both read λk. 0",
										func(d *Argument, beyond Fact) {
											d.Show(
												"λk. 0 on both sides",
												By(beyond))
										})
								})
						}))
					termsAgree := a.Have(
						"at each assignment the term reads what the piece does",
						Statement{
							Binders: "∀x:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(C)",
							},
							Conclusion: "«term»(x).coeff(«paired»(T, Q)) = «piece»(x).coeff(«read»)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							xIn := b.Assume()
							termCoeff := b.Have(
								"the term at x reads the body at x at the choice T "+
									"makes on the legs, times whether Q's rear words are x's",
								"«term»(x).coeff(«paired»(T, Q)) = "+
									"C.body(x).coeff(λi:num. T(z(i), i)) * "+
									"COND((λs:(num → real). cone_rear_word(C, r, Q(s), s)) = cone_rear_word(C, r, x), "+
									"    field_ring(K).one, "+
									"    field_ring(K).zero)",
								By(context, choices, xIn, At(termCoefficient, K, ν, C, z, r, T, Q, x)))
							indicators := b.Have(
								"Q's rear words are x's exactly when the letters at the rear indices are",
								"(λs:(num → real). cone_rear_word(C, r, Q(s), s)) = cone_rear_word(C, r, x) ⇔ "+
									"(λl:num. «read»(C.legs + l)) = «spelled»(x)",
								By(listed, indexed, positive, ConeRearWordsAgree.At(C, δ, ι, N, r, Q, x), lettersAgree.At(x)))
							b.Show(
								"the same body coefficient times the same indicator",
								By(termCoeff, pieceCoeff.At(x), bodyArg, indicators))
						}))
					sums := a.Have(
						"so the two sums agree term by term",
						"module_sum(field_ring(K).add, "+
							"    field_ring(K).zero, "+
							"    cone_assignments(C), "+
							"    λx:(num → num). «term»(x).coeff(«paired»(T, Q))) = "+
							"module_sum(field_ring(K).add, "+
							"    field_ring(K).zero, "+
							"    cone_assignments(C), "+
							"    λx:(num → num). «piece»(x).coeff(«read»))",
						ByModuleSum(termsAgree))
					a.Show(
						"the two coefficients are those sums",
						By(backedCoeff, sums, sumCoeff, placedCoeff))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					C *Expr[ConeContext[A]],
					δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
					ι *Arrow[Prod[Nat, Fun[Nat, Real]], Nat],
					N *Expr[Nat],
					z *Arrow[Nat, Fun[Nat, Real]],
					r *Expr[Real],
					y *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
					context, listed, indexed, positive, labeled Fact,
				) {
					T, Q, split := a.Obtain2As[Fun[Fun[Nat, Real], Fun2[Nat, Nat, Nat]], Fun[Fun[Nat, Real], Fun[Nat, Nat]]](
						"each label of y pairs the pack of a choice T(s) at an "+
							"assignment Q(s) with Q(s)'s rear word, chosen at every site",
						"∃T:((num → real) → num → num → num). ∃Q:((num → real) → num → num). ∀s:(num → real). "+
							"    «decomposes»(s, T(s), Q(s))",
						Derive(func(b *Argument) {
							each := b.Have(
								"each label of y is such a pair",
								"∀s:(num → real). ∃t:(num → num → num). ∃q:(num → num). «decomposes»(s, t, q)",
								Derive(func(c *Argument) {
									s := c.FixAs[Fun[Nat, Real]]("s")
									c.Show(
										"y(s) is a label of the tensor at s",
										By(context, labeled.At(s), ConeBackedPlaceLabels.At(K, ν, C, z, r, s, y.Apply(s))))
								}))
							b.Take(b.Term("λs:(num → real). εt:(num → num → num). ∃q:(num → num). «decomposes»(s, t, q)"))
							b.Take(b.Term("λs:(num → real). εq:(num → num). " +
								"    «decomposes»(s, εt:(num → num → num). ∃q:(num → num). «decomposes»(s, t, q), q)"))
							b.Show(
								"the chosen ones",
								By(each))
						}),
						Named("T", "Q"))
					asPairs := a.Have(
						"so y is the pairs of the packs of T with the rear words of Q",
						"y = «paired»(T, Q)",
						Derive(func(b *Argument) {
							b.Do(Funext())
							s := b.FixAs[Fun[Nat, Real]]("s")
							b.Show(
								"at every site",
								By(split.At(s)))
						}))
					choices := a.Have(
						"Q gives assignments and T choices of their bodies' labels",
						"∀s:(num → real). "+
							"    Q(s) ∈ cone_assignments(C) ∧ "+
							"    T(s) ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, C.body(Q(s)).labels)",
						By(split))
					a.Show(
						"where the coefficients agree",
						asPairs.Rw(),
						By(
							context,
							listed,
							indexed,
							positive,
							choices,
							At(pairedCoefficients, K, ν, C, δ, ι, N, z, r, T, Q)))
				})
		}),
})}

// ConeLetteredNonzero — the one tensor F is not zero, for δ mapping the numbers below N onto the
// pairs. Its inverse there numbers each pair back. Place the legs of C at their own sites and the
// rear indices at the radius one: the tensor with rear taps of that placement is a nonzero tensor
// (ConePlacedOnSites), and at a choice of its labels where it is not zero the placed F reads the
// same coefficient at the relabeled choice (ConeRelabelLabelCoefficients), so the placed F is not
// zero, and neither is F (index_placement.GroupSiteNonzeroConverse).
var ConeLetteredNonzero = coneLetteredNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ConeLetteredNonzero",
	Key:  "prop_6d5741fc083f072d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
			"image(δ, {l:num | l < N}) = «pairs»",
		},
		Conclusion: "site_nonzero(field_ring(K), cone_lettered(K, C, δ, N))",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
			{Name: "placed", Text: "site_group(field_ring(K), " +
				"    cone_lettered(K, C, δ, N), " +
				"    cone_rear_placement(C, δ, N, C.site, &1))"},
			{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
				"    label_pack(λj:num. " +
				"            COND(cone_rear_placement(C, δ, N, C.site, &1, j) = s ∧ j < C.legs + N, " +
				"                COND(j < C.legs, " +
				"                    label_unpack(w, j), " +
				"                    λk:num. w(2 * num_pair(fst(δ(j - C.legs)), k) + 1)), " +
				"                λk:num. 0))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		isField Fact,
		context cone_context.ConeContextFact[on.K],
		finiteLegs, onto Fact,
	) {
		below := a.TermAs[Set[Nat]]("{l:num | l < N}")
		ι := a.TermAs[Fun[Prod[Nat, Fun[Nat, Real]], Nat]]("inverse_on({l:num | l < N}, δ)")
		listed := a.Have(
			"δ lists pairs below N",
			"∀l:num. l < N ⇒ δ(l) ∈ «pairs»",
			BySets(onto))
		indexed := a.Have(
			"and every pair is δ at its number below N under the inverse",
			Statement{
				Binders:    "∀d:prod(num, num → real).",
				Hypotheses: []string{"d ∈ «pairs»"},
				Conclusion: "inverse_on({l:num | l < N}, δ, d) < N ∧ δ(inverse_on({l:num | l < N}, δ, d)) = d",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Prod[Nat, Fun[Nat, Real]]]("d")
				inImage := b.Have(
					"a pair is in the image of the numbers below N",
					"d ∈ image(δ, {l:num | l < N})",
					By(onto, b.Assume()))
				b.Show(
					"so its number under the inverse is below N, and δ there is d",
					BySets(inImage, functions.InverseOnIn.At(below, δ, d), functions.InverseOnRight.At(below, δ, d)))
			}))
		ownSites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")
		one := a.TermAs[Real]("&1")
		inPlane := cone_context.ConeLegsInPlane.Read(context)
		backed := a.Have(
			"the tensor with rear taps of C placed at its own sites, "+
				"at the radius one, is a nonzero tensor on its sites",
			"site_tensor_on(field_ring(K), "+
				"    cone_sites(cone_place(C, C.site), &1), "+
				"    cone_backed(K, cone_place(C, C.site), &1)) ∧ "+
				"site_nonzero(field_ring(K), cone_backed(K, cone_place(C, C.site), &1))",
			By(isField, context, finiteLegs, inPlane, ConePlacedOnSites.At(K, ν, C, ownSites, one)))
		y, nonzeroAt := a.ObtainAs[Fun2[Fun[Nat, Real], Nat, Nat]](
			"a choice y of labels at which it is not zero",
			"∃y:((num → real) → num → num). "+
				"    cone_backed(K, cone_place(C, C.site), &1).coeff(y) ≠ field_ring(K).zero",
			By(backed, site_tensor.SiteNonzeroDef),
			Named("y"))
		labeled := a.Have(
			"y chooses one of its labels at every site",
			"∀s:(num → real). y(s) ∈ cone_backed(K, cone_place(C, C.site), &1).labels(s)",
			By(backed, nonzeroAt, site_tensor.NonzeroAtLabels))
		coefficient := a.Have(
			"the placed F reads that coefficient at the relabeled choice",
			"cone_backed(K, cone_place(C, C.site), &1).coeff(y) = "+
				"«placed».coeff(λs:(num → real). «relabel»(s, y(s)))",
			By(
				context,
				listed,
				indexed,
				labeled,
				real_order_ring.ZeroLessThanOne,
				ConeRelabelLabelCoefficients.At(
					K,
					ν,
					C,
					δ,
					ι,
					N,
					ownSites,
					one,
					y)))
		placedNonzero := a.Have(
			"so the placed F is not zero",
			"site_nonzero(field_ring(K), «placed»)",
			Simp(Fwd(site_tensor.SiteNonzeroDef)),
			Derive(func(b *Argument) {
				b.Take(b.Term("λs:(num → real). «relabel»(s, y(s))"))
				b.Show(
					"at the relabeled choice",
					By(nonzeroAt, coefficient))
			}))
		a.Show(
			"and neither is F",
			By(placedNonzero, index_placement.GroupSiteNonzeroConverse))
	}),
})}

// ConeBackedPlacedValue — the value of the tensor with rear taps of the context placed by z in the
// plane, at the radius r, is the value of the one tensor F with its legs placed by z and its rear
// indices at r times their pairs' points, for δ mapping the numbers below N one-to-one onto the
// pairs; its inverse there numbers each pair back. The tensor is a nonzero tensor on the sites of
// the legs, the rear points at r and the origin (ConePlacedOnSites), a finite nonempty set of the
// plane (plane_sector.SectorRearPointsInPlane, euclidean.OriginInPlane) where the indices of F, a
// tensor on the legs and the rear indices, are placed (ConeLetteredOn, ConeRearPlacementEval,
// ConeListedPairRear); the relabeling carries its labels onto those of the placed F
// (ConeRelabelInto, ConeRelabelOnto) and keeps the coefficients (ConeRelabelLabelCoefficients), so
// the functional takes one value at both (tensor_functional.RelabeledPlacedValue).
var ConeBackedPlacedValue = coneBackedPlacedValueThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedPlacedValue",
	Key:  "prop_5d2939eaae79458f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num. " +
			"∀z:(num → num → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
			"bijective_on({l:num | l < N}, «pairs», δ)",
			"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
			"&0 < r",
		},
		Conclusion: "p(cone_backed(K, cone_place(C, z), r)) = p(«placed»)",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{w:prod(num, num → real) | " +
				"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
			{Name: "placed", Text: "site_group(field_ring(K), " +
				"    cone_lettered(K, C, δ, N), " +
				"    cone_rear_placement(C, δ, N, z, r))"},
			{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
				"    label_pack(λj:num. " +
				"            COND(cone_rear_placement(C, δ, N, z, r, j) = s ∧ j < C.legs + N, " +
				"                COND(j < C.legs, " +
				"                    label_unpack(w, j), " +
				"                    λk:num. w(2 * num_pair(fst(δ(j - C.legs)), k) + 1)), " +
				"                λk:num. 0))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		z *Arrow[Nat, Fun[Nat, Real]],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context, finiteLegs, listing, sites, positive Fact,
	) {
		below := a.TermAs[Set[Nat]]("{l:num | l < N}")
		ι := a.TermAs[Fun[Prod[Nat, Fun[Nat, Real]], Nat]]("inverse_on({l:num | l < N}, δ)")
		oneToOne := a.Unfolded(listing, functions.BijectiveOnDef)
		listed := a.Have(
			"δ lists pairs below N, its inverse there numbering each back",
			"∀l:num. l < N ⇒ δ(l) ∈ «pairs» ∧ inverse_on({l:num | l < N}, δ, δ(l)) = l",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				inBelow := b.Have(
					"l is a number below N",
					"l ∈ {l:num | l < N}",
					BySets(b.Assume()))
				b.Show(
					"δ(l) lies in the image, and the inverse returns l",
					By(
						oneToOne,
						inBelow,
						set_image.FunInImage.At(δ, below, l),
						functions.InverseOnLeft.At(below, δ, l)))
			}))
		indexed := a.Have(
			"and every pair is δ at its number below N",
			Statement{
				Binders:    "∀d:prod(num, num → real).",
				Hypotheses: []string{"d ∈ «pairs»"},
				Conclusion: "inverse_on({l:num | l < N}, δ, d) < N ∧ δ(inverse_on({l:num | l < N}, δ, d)) = d",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Prod[Nat, Fun[Nat, Real]]]("d")
				inImage := b.Have(
					"a pair is in the image of the numbers below N",
					"d ∈ image(δ, {l:num | l < N})",
					By(oneToOne, b.Assume()))
				b.Show(
					"so its number under the inverse is below N, and δ there is d",
					BySets(inImage, functions.InverseOnIn.At(below, δ, d), functions.InverseOnRight.At(below, δ, d)))
			}))
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		backed := a.Have(
			"the tensor with rear taps is a nonzero tensor on the sites of the placed context",
			"site_tensor_on(field_ring(K), "+
				"    cone_sites(cone_place(C, z), r), "+
				"    cone_backed(K, cone_place(C, z), r)) ∧ "+
				"site_nonzero(field_ring(K), cone_backed(K, cone_place(C, z), r))",
			By(isField, context, finiteLegs, sites, ConePlacedOnSites.At(K, ν, C, z, r)))
		lettered := a.Have(
			"F is a tensor on the legs and the rear indices",
			"site_tensor_on(field_ring(K), {j:num | j < C.legs + N}, cone_lettered(K, C, δ, N))",
			By(isField, context, finiteLegs, listed, ConeLetteredOn.At(K, ν, C, δ, N)))
		placedContext := a.Have(
			"placing the legs in the plane gives a context",
			"cone_context_on(K, ν, cone_place(C, z))",
			By(context, sites, cone_context.ConePlaceContext))
		placedSites := a.Conjuncts(
			Read(ConeSitesFinite, placedContext).At(r),
			"the sites of the placed context are finitely many",
			"points of the plane",
			"and not none")
		inPlane, notEmpty := placedSites[1], placedSites[2]
		siteSet := a.Have(
			"they are the sites z(j) of the legs and the rear sites of C",
			"cone_sites(cone_place(C, z), r) = {z(j) | j | j < C.legs} ∪ cone_rear_sites(C, r)",
			Simp(
				Fwd(ConeSitesDef),
				Fwd(ConeRearSitesDef),
				Fwd(cone_context.ConePlaceDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef)),
			Basic())
		indicesPlaced := a.Have(
			"the indices of F are placed at sites: a leg at its own, a rear index at a rear point at r",
			"image(cone_rear_placement(C, δ, N, z, r), {j:num | j < C.legs + N}) ⊆ "+
				"cone_sites(cone_place(C, z), r)",
			siteSet.Rw(),
			Simp(Fwd(ConeRearSitesDef), Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inI := b.Assume()
				b.Cases(b.Term("j < C.legs"))
				b.When(
					"a leg is placed at its site",
					func(c *Argument, leg Fact) {
						c.Show(
							"a site of a leg",
							BySets(leg, ConeRearPlacementEval.At(C, δ, N, z, r, j)))
					})
				b.Otherwise(
					"a rear index is placed at r times its pair's point",
					func(c *Argument, rear Fact) {
						offset := c.Have(
							"its offset numbers a pair, and it is the legs plus its offset",
							"j - C.legs < N ∧ C.legs + (j - C.legs) = j",
							ByArith(rear, inI))
						at := c.Have(
							"the index stands at r times the point of that pair",
							"cone_rear_placement(C, δ, N, z, r, j) = (λk:num. r * snd(δ(j - C.legs), k))",
							By(offset, ConeRearPlacementEval.At(C, δ, N, z, r, c.TermAs[Nat]("j - C.legs"))))
						c.Show(
							"a rear point at r of the sector of the pair's variable, one of the context's",
							BySets(
								at,
								offset,
								listed,
								positive,
								ConeListedPairRear.At(C, δ, N, r, c.TermAs[Nat]("j - C.legs"))))
					})
			}))
		into := a.Have(
			"the relabeling carries a label of the tensor at a site to a label of the placed F there",
			Statement{
				Binders: "∀s:(num → real). ∀w:(num → num).",
				Hypotheses: []string{
					"w ∈ cone_backed(K, cone_place(C, z), r).labels(s)",
				},
				Conclusion: "«relabel»(s, w) ∈ «placed».labels(s)",
			},
			By(context, listed, positive, ConeRelabelInto))
		onto := a.Have(
			"every label of the placed F is reached",
			Statement{
				Binders: "∀s:(num → real). ∀w:(num → num).",
				Hypotheses: []string{
					"w ∈ «placed».labels(s)",
				},
				Conclusion: "∃u:(num → num). " +
					"    u ∈ cone_backed(K, cone_place(C, z), r).labels(s) ∧ «relabel»(s, u) = w",
			},
			By(context, listed, indexed, positive, At(ConeRelabelOnto, K, ν, C, δ, ι, N, z, r)))
		coefficients := a.Have(
			"and at a choice of the tensor's labels the placed F "+
				"reads the tensor's coefficient at the relabeled choice",
			Statement{
				Binders: "∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"∀s:(num → real). y(s) ∈ cone_backed(K, cone_place(C, z), r).labels(s)",
				},
				Conclusion: "cone_backed(K, cone_place(C, z), r).coeff(y) = " +
					"«placed».coeff(λs:(num → real). «relabel»(s, y(s)))",
			},
			By(context, listed, indexed, positive, At(ConeRelabelLabelCoefficients, K, ν, C, δ, ι, N, z, r)))
		relabeling := a.Have(
			"so the relabeling carries the tensor with rear taps onto the placed F",
			"site_relabeling(«relabel», cone_backed(K, cone_place(C, z), r), «placed»)",
			Simp(Fwd(site_tensor.SiteRelabelingDef)),
			By(into, onto, coefficients))
		a.Show(
			"so the functional takes one value at the tensor and the placed F",
			By(
				functional,
				inPlane,
				notEmpty,
				backed,
				lettered,
				indicesPlaced,
				relabeling,
				tensor_functional.RelabeledPlacedValue.At(
					K,
					ν,
					p,
					a.TermAs[Set[Fun[Nat, Real]]]("cone_sites(cone_place(C, z), r)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("cone_backed(K, cone_place(C, z), r)"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs + N}"),
					a.TermAs[SiteTensor[A, Nat]]("cone_lettered(K, C, δ, N)"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("cone_rear_placement(C, δ, N, z, r)"),
					a.TermAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]]("«relabel»"))))
	}),
})}

// ConeBackedPlacement — the value of the tensor with rear taps of a context whose legs have
// finitely many labels, its legs placed anywhere in the plane and its rear taps at the radius r,
// is the value of one fixed nonzero tensor on numbered indices placed at the sites of the legs
// and at r times fixed points of the plane. The pairs of a variable with a rear point of its sector
// at the radius one are finitely many; δ maps the numbers below their number one-to-one onto them
// (num_segment.FiniteListing, functions.TwoSidedInverseBijection).
// The tensor F is the sum over the assignments of the body beside the basis tensor of the
// assignment's letters on one rear index for each listed pair, placed at r times the pair's point: a
// nonzero tensor on the legs and the rear indices (ConeLetteredOn, ConeLetteredNonzero), whose
// placement has the value of the tensor with rear taps (ConeBackedPlacedValue).
var ConeBackedPlacement = coneBackedPlacementThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedPlacement",
	Key:  "prop_bf248a2cab851530",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
		},
		Conclusion: "∃I:set(num). ∃F:site_tensor(A, num). ∃e:(num → num → real). " +
			"    site_tensor_on(field_ring(K), I, F) ∧ " +
			"    site_nonzero(field_ring(K), F) ∧ " +
			"    (∀i:num. e(i) ∈ vec_plane) ∧ " +
			"    (∀z:(num → num → real). ∀r:real. " +
			"        (∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane) ∧ &0 < r ⇒ " +
			"        p(cone_backed(K, cone_place(C, z), r)) = " +
			"        p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, z(i, k), r * e(i, k)))))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			listedPlacement := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀C:cone_context(A). " +
					"∀δ:(num → prod(num, num → real)). " +
					"∀N:num.",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, C)",
					"cone_finite_legs(C)",
					"bijective_on({l:num | l < N}, «pairs», δ)",
				},
				Conclusion: "∃I:set(num). ∃F:site_tensor(A, num). ∃e:(num → num → real). " +
					"    site_tensor_on(field_ring(K), I, F) ∧ " +
					"    site_nonzero(field_ring(K), F) ∧ " +
					"    (∀i:num. e(i) ∈ vec_plane) ∧ " +
					"    (∀z:(num → num → real). ∀r:real. " +
					"        (∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane) ∧ &0 < r ⇒ " +
					"        p(cone_backed(K, cone_place(C, z), r)) = " +
					"        p(site_group(field_ring(K), F, λi:num. λk:num. COND(i < C.legs, z(i, k), r * e(i, k)))))",
				Abbrev: Abbrev{
					{Name: "pairs", Text: "{w:prod(num, num → real) | " +
						"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}"},
					{Name: "e", Text: "λj:num. COND(j - C.legs < N, snd(δ(j - C.legs)), λk:num. &0)"},
				},
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
					N *Expr[Nat],
					functional tensor_functional.TensorFunctionalFact[on.K],
					context, finiteLegs, listing Fact,
				) {
					a.Take(a.TermAs[Set[Nat]]("{j:num | j < C.legs + N}"))
					a.Take(a.TermAs[SiteTensor[A, Nat]]("cone_lettered(K, C, δ, N)"))
					a.Take(a.TermAs[Fun2[Nat, Nat, Real]]("«e»"))
					isField := ultrametric_log_abs.LogAbsField.Read(
						tensor_functional.TensorFunctionalValuation.Read(functional))
					onto := a.Have(
						"the pairs are those δ lists below N",
						"image(δ, {l:num | l < N}) = «pairs»",
						By(listing, functions.BijectiveOnDef))
					listed := a.Have(
						"so δ lists pairs below N",
						"∀l:num. l < N ⇒ δ(l) ∈ «pairs»",
						BySets(onto))
					lettered := a.Have(
						"F is a tensor on the legs and the rear indices, and is not zero",
						"site_tensor_on(field_ring(K), {j:num | j < C.legs + N}, cone_lettered(K, C, δ, N)) ∧ "+
							"site_nonzero(field_ring(K), cone_lettered(K, C, δ, N))",
						By(
							isField,
							context,
							finiteLegs,
							listed,
							onto,
							ConeLetteredOn.At(K, ν, C, δ, N),
							ConeLetteredNonzero.At(K, ν, C, δ, N)))
					points := a.Have(
						"the point of a rear index is a rear point at the radius one, and past them the origin",
						"∀i:num. «e»(i) ∈ vec_plane",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Cases(b.Term("i - C.legs < N"))
							b.When(
								"the point of a listed pair, a rear point at the radius one",
								func(c *Argument, inRange Fact) {
									c.Show(
										"which lies in the plane",
										BySets(
											inRange,
											listed.At(c.TermAs[Nat]("i - C.legs")),
											plane_sector.SectorRearPointsInPlane.At(
												c.TermAs[Prod[Real, Real]]("C.sector(fst(δ(i - C.legs)))"),
												c.TermAs[Real]("&1"))))
								})
							b.Otherwise(
								"the origin",
								func(c *Argument, beyond Fact) {
									c.Show(
										"the origin lies in the plane",
										By(beyond, euclidean.OriginInPlane))
								})
						}))
					values := a.Have(
						"and its placement has the value of the tensor with rear taps",
						Statement{
							Binders: "∀z:(num → num → real). ∀r:real.",
							Hypotheses: []string{
								"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
								"&0 < r",
							},
							Conclusion: "p(cone_backed(K, cone_place(C, z), r)) = " +
								"p(site_group(field_ring(K), cone_lettered(K, C, δ, N), cone_rear_placement(C, δ, N, z, r)))",
						},
						Derive(func(b *Argument) {
							z := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("z")
							r := b.FixAs[Real]("r")
							given := b.Conjuncts(
								b.Assume(),
								"the legs are placed in the plane",
								"the radius is positive")
							b.Show(
								"by the value of the placement",
								By(
									functional,
									context,
									finiteLegs,
									listing,
									given[0],
									given[1],
									ConeBackedPlacedValue.At(K, ν, p, C, δ, N, z, r)))
						}))
					a.Show(
						"F on its indices, nonzero, its points in the plane, its placements of the tensor's value",
						By(lettered, points, a.Simplified(values, Fwd(ConeRearPlacementDef))))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					functional, context, finiteLegs Fact,
				) {
					pairsSet := a.TermAs[Set[Prod[Nat, Fun[Nat, Real]]]](
						"{w:prod(num, num → real) | fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}")
					byVariable := a.TermAs[Fun[Nat, Set[Prod[Nat, Fun[Nat, Real]]]]](
						"λi:num. image(λv:(num → real). (i, v), sector_rear_points(C.sector(i), &1))")
					variables := a.TermAs[Set[Nat]]("{i:num | i < C.arity}")
					cover := a.Have(
						"each pair is the pair of its variable with a rear point of that variable's sector",
						"{w:prod(num, num → real) | "+
							"    fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)} ⊆ "+
							"⋃image(λi:num. image(λv:(num → real). (i, v), sector_rear_points(C.sector(i), &1)), "+
							"    {i:num | i < C.arity})",
						BySets(pairs.PairEta))
					eachFinite := a.Have(
						"each variable has finitely many such pairs, its sector finitely many rear points",
						Statement{
							Binders: "∀t:set(prod(num, num → real)).",
							Hypotheses: []string{
								"t ∈ " +
									"image(λi:num. image(λv:(num → real). (i, v), sector_rear_points(C.sector(i), &1)), " +
									"    {i:num | i < C.arity})",
							},
							Conclusion: "finite(t)",
						},
						Simp(Fwd(set_image.ForallInImage)),
						By(plane_sector.SectorRearPointsFinite, finite_set.FiniteImage))
					pairsFinite := a.Have(
						"so the pairs are finitely many",
						"finite({w:prod(num, num → real) | "+
							"        fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)})",
						By(
							cover,
							eachFinite,
							finite_set.FiniteUnions,
							finite_set.FiniteImage.At(byVariable, variables),
							num_segment.FiniteBelowStrict,
							finite_set.FiniteSubset))
					δ, ι, listing := a.Unpack2As[Fun[Nat, Prod[Nat, Fun[Nat, Real]]], Fun[Prod[Nat, Fun[Nat, Real]], Nat]](
						GroupPremises(pairsFinite, num_segment.FiniteListing.At(pairsSet)),
						"δ",
						"ι")
					count := a.TermAs[Nat](
						"card({w:prod(num, num → real) | " +
							"        fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)})")
					below := a.TermAs[Set[Nat]](
						"{l:num | " +
							"    l < " +
							"    card({w:prod(num, num → real) | " +
							"            fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)})}")
					bijective := a.Have(
						"so δ maps the numbers below the number of pairs one-to-one onto the pairs, ι undoing it",
						"bijective_on({l:num | "+
							"        l < "+
							"        card({w:prod(num, num → real) | "+
							"                fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)})}, "+
							"    {w:prod(num, num → real) | "+
							"        fst(w) < C.arity ∧ snd(w) ∈ sector_rear_points(C.sector(fst(w)), &1)}, "+
							"    δ)",
						By(listing, functions.TwoSidedInverseBijection.At(below, pairsSet, δ, ι), functions.BijectiveOnDef))
					a.Show(
						"by the placement of the pairs δ lists below their number",
						By(functional, context, finiteLegs, bijective, At(listedPlacement, K, ν, p, C, δ, count)))
				})
		}),
})}

// ConeBackedTruncateLabels — at a level n of a context X, a label at the site s of the tensor with
// rear taps of X truncated at n is the pack of a choice t of the truncated body's labels on the
// legs at s, at an assignment q, paired with q's rear word at s, and every such pair is one. The
// truncation is a context, and placing its legs at X's sites changes nothing, so its labels are
// those of a placed context (ConeBackedPlaceLabels); it has X's assignments and rear words, and its
// body is the truncated body.
var ConeBackedTruncateLabels = coneBackedTruncateLabelsThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedTruncateLabels",
	Key:  "prop_4a43a2d00eb25c6b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:cone_context(A). " +
			"∀n:num. " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, X)",
			"cone_level(K, X, n)",
		},
		Conclusion: "w ∈ cone_backed(K, cone_truncate(K, n, X), r).labels(s) ⇔ " +
			"∃t:(num → num → num). ∃q:(num → num). " +
			"    q ∈ cone_assignments(X) ∧ " +
			"    t ∈ " +
			"    indexed_functions({i:num | X.site(i) = s}, " +
			"        λi:num. λk:num. 0, " +
			"        site_truncate(field_ring(K), n, X.body(q)).labels) ∧ " +
			"    w = label_pair(label_pack(t), cone_rear_word(X, r, q, s))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[ConeContext[A]],
		n *Expr[Nat],
		r *Expr[Real],
		s *Expr[Fun[Nat, Real]],
		w *Expr[Fun[Nat, Nat]],
		context cone_context.ConeContextFact[on.K],
		level Fact,
	) {
		truncated := a.Have(
			"the truncation is a context",
			"cone_context_on(K, ν, cone_truncate(K, n, X))",
			By(context, level, cone_context.ConeTruncateContext.At(K, ν, n, X)))
		kept := a.Have(
			"the truncation keeps X's variables, legs and sites, so placing its "+
				"legs at X's sites changes nothing; its body is the truncated body",
			"cone_place(cone_truncate(K, n, X), X.site) = cone_truncate(K, n, X) ∧ "+
				"cone_assignments(cone_truncate(K, n, X)) = cone_assignments(X) ∧ "+
				"(∀q:(num → num). cone_truncate(K, n, X).body(q) = site_truncate(field_ring(K), n, X.body(q))) ∧ "+
				"(∀q:(num → num). ∀d:(num → real). "+
				"    cone_rear_word(cone_truncate(K, n, X), r, q, d) = cone_rear_word(X, r, q, d))",
			Simp(
				Fwd(cone_context.ConePlaceDef),
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(ConeRearWordDef),
				Fwd(cone_context.ConeTruncateDef)),
			Basic())
		a.Show(
			"so its labels are those of the truncation placed at X's sites",
			By(
				truncated,
				kept,
				ConeBackedPlaceLabels.At(
					K,
					ν,
					a.TermAs[ConeContext[A]]("cone_truncate(K, n, X)"),
					a.TermAs[Fun2[Nat, Nat, Real]]("X.site"),
					r,
					s,
					w)))
	}),
})}
