// tap_terms.go — the terms of a tapped context: its fields and the label a term carries on the
// tap's leg; the word a tap puts beside the body, grouped at the tap's site; the sites of the legs,
// the rear points, the origin and the tap's site, finitely many points of the plane; at a level the
// terms of the tensor with rear taps, of the context and of the tapped context, on a finite set of
// sites; and the words of the taps of two values, one a function of the other, restrict from each
// other.

package cone_tap

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapPartOn — at a level n of a context D, on a finite set S of sites that holds the sites of
// the legs, the site b of one more tap and the rear points of the sectors at r, the
// terms of the tensor with rear taps of the tapped context are tensors on S of one format, and their
// sum over a nonempty part P of the assignments is not zero. The tapped context is a context at the
// level n (ConeTapStructure, ConeTapLevel) whose legs stand at the sites of D and at b, with the
// sectors of D, so ConeBackedPartOn reads there; its assignments and rear words are those of D
// (ConeTapFields).
var ConeTapPartOn = coneTapPartOnThm{family.Add(registry.ProofEntry{
	Name: "ConeTapPartOn",
	Key:  "prop_a2cd5405d060235c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀D:cone_context(A). " +
			"∀g:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀P:set(num → num). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, D)",
			"b ∈ vec_plane",
			"cone_level(K, D, n)",
			"finite(S)",
			"∀j:num. j < D.legs ⇒ D.site(j) ∈ S",
			"b ∈ S",
			"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ S",
			"P ⊆ cone_assignments(D)",
			"P ≠ ∅",
		},
		Conclusion: "(∀x:(num → num). " +
			"    x ∈ cone_assignments(D) ⇒ site_tensor_on(field_ring(K), S, «term»(x))) ∧ " +
			"(∀x y:(num → num). " +
			"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ⇒ «term»(x).labels = «term»(y).labels) ∧ " +
			"site_nonzero(field_ring(K), site_family_sum(field_ring(K), P, «term»))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "cone_tap(K, D, g, b)"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(D, r, y, d) | y | y ∈ cone_assignments(D)}"},
			{Name: "term", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), n, «tap».body(x)), «tap».site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(D, r, x)))"},
			// The term in the tap's own spelling, with the rear words and the assignments of the tap.
			{Name: "tapTerm", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), n, «tap».body(x)), «tap».site), " +
				"        site_word(field_ring(K), " +
				"            λd:(num → real). " +
				"                {cone_rear_word(«tap», r, y, d) | y | y ∈ cone_assignments(«tap»)}, " +
				"            cone_rear_word(«tap», r, x)))"},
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
		r *Expr[Real],
		isField, context, plane, level, finiteS, legsIn, tapIn, rearIn, inAssignments, nonempty Fact,
	) {
		tap := a.TermAs[ConeContext[A]]("«tap»")
		fields := TapFieldClauses(a, At(ConeTapFields, K, D, g, b))
		tapContext := a.Have(
			"the context with one more tap is a context",
			"cone_context_on(K, ν, «tap»)",
			By(isField, context, plane, At(ConeTapStructure, K, ν, D, g, b)))
		tapLevel := a.Have(
			"at the level n",
			"cone_level(K, «tap», n)",
			By(isField, context, level, At(ConeTapLevel, K, ν, D, g, b, n)))
		tapSites := a.Have(
			"its legs stand in S: the legs of D at their sites, the new leg at b",
			"∀j:num. j < «tap».legs ⇒ «tap».site(j) ∈ S",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				c.Assume()
				c.Cases(c.TermAs[Bool]("j < D.legs"))
				c.When(
					"a leg of D stands at its site",
					func(d *Argument, below Fact) {
						d.Show(
							"which lies in S",
							By(fields.Sites, legsIn, below))
					})
				c.Otherwise(
					"the new leg stands at b",
					func(d *Argument, notBelow Fact) {
						d.Show(
							"which lies in S",
							By(fields.Sites, tapIn, notBelow))
					})
			}))
		tapRear := a.Have(
			"the rear points of its sectors, those of D, lie in S",
			"∀i:num. i < «tap».arity ⇒ sector_rear_points(«tap».sector(i), r) ⊆ S",
			By(fields.Arity, fields.Sectors, rearIn))
		partOfTap := a.Have(
			"and P is a part of its assignments",
			"P ⊆ cone_assignments(«tap»)",
			By(Normalized, fields.Assignments, inAssignments))
		atTap := a.Have(
			"so the terms of the tap, in its own spelling, are "+
				"tensors on S of one format, with a nonzero sum over P",
			"(∀x:(num → num). "+
				"    x ∈ cone_assignments(«tap») ⇒ site_tensor_on(field_ring(K), S, «tapTerm»(x))) ∧ "+
				"(∀x y:(num → num). "+
				"    x ∈ cone_assignments(«tap») ∧ y ∈ cone_assignments(«tap») ⇒ "+
				"    «tapTerm»(x).labels = «tapTerm»(y).labels) ∧ "+
				"site_nonzero(field_ring(K), site_family_sum(field_ring(K), P, «tapTerm»))",
			By(
				isField,
				tapContext,
				tapLevel,
				finiteS,
				tapSites,
				tapRear,
				partOfTap,
				nonempty,
				At(ConeBackedPartOn, K, ν, tap, P, S, n, r)))
		a.Do(fields.Assignments.Rw(), fields.RearWords.At(r).Rw())
		a.Show(
			"which, with the assignments and the rear words of D, is the claim",
			By(atTap))
	}),
})}

// ConeTapTermLabel — a nonzero coefficient of a term of the tensor with rear taps of a context
// with one more tap of f, at an assignment x, carries the label of f(x) on the tap's leg: at the
// site b, the labels of the leg numbered C.legs within the packed label. A nonzero coefficient of the
// truncated body grouped at the sites times a basis tensor comes from a nonzero coefficient of the
// truncated body at the unpacked labels (cone_value.GroupedWordProductCoeff), so of the body itself, which
// reads the label of f(x) on the new leg (ConeTapStructure); and that leg stands at b.
var ConeTapTermLabel = coneTapTermLabelThm{family.Add(registry.ProofEntry{
	Name: "ConeTapTermLabel",
	Key:  "prop_d92c97350bfddec9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀n:num. " +
			"∀x:(num → num). " +
			"∀L:((num → real) → set(num → num)). " +
			"∀w y:((num → real) → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
			"x ∈ cone_assignments(C)",
			"site_product(field_ring(K), " +
				"    site_group(field_ring(K), «cut», «tap».site), " +
				"    site_word(field_ring(K), L, w)).coeff(y) ≠ " +
				"K.zero",
		},
		Conclusion: "(λj:num. y(b, 2 * num_pair(C.legs, j))) = number_label(f(x))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "cone_tap(K, C, f, b)"},
			{Name: "cut", Text: "site_truncate(field_ring(K), n, «tap».body(x))"},
			{Name: "unpacked", Text: "λi:num. λj:num. y(«tap».site(i), 2 * num_pair(i, j))"},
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
		L *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
		w, y *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
		isField, context, plane, assignment, nonzero Fact,
	) {
		tap := a.TermAs[ConeContext[A]]("«tap»")
		unpacked := a.TermAs[Fun2[Nat, Nat, Nat]]("«unpacked»")
		structure := a.Conjuncts(
			a.Have(
				"the tap is a context with the assignments of C, its new leg at b, "+
					"where a nonzero coefficient of its body at x carries the label of f(x)",
				"cone_context_on(K, ν, «tap») ∧ "+
					"cone_assignments(«tap») = cone_assignments(C) ∧ "+
					"«tap».site(C.legs) = b ∧ "+
					"(∀u:(num → num → num). «tap».body(x).coeff(u) ≠ K.zero ⇒ u(C.legs) = number_label(f(x)))",
				ByArith(
					isField,
					context,
					plane,
					assignment,
					At(ConeTapStructure, K, ν, C, f, b),
					At(ConeTapFields, K, C, f, b))),
			"the tap is a context",
			"with the assignments of C",
			"its new leg stands at b",
			"a nonzero coefficient of its body carries the label of f(x) on the new leg")
		onLegs := a.Have(
			"the truncated body of the tap is a tensor on its legs",
			"site_tensor_on(field_ring(K), {j:num | j < «tap».legs}, «cut»)",
			By(structure[0], structure[1], assignment, At(cone_context.ConeTruncateOnLegs, K, ν, tap, n, x)))
		cutNonzero := a.Have(
			"a nonzero coefficient of the term comes from one of the truncated body at the unpacked labels",
			"«cut».coeff(«unpacked») ≠ K.zero",
			By(
				isField,
				onLegs,
				nonzero,
				At(cone_value.GroupedWordProductCoeff,
					K,
					a.TermAs[Set[Nat]]("{j:num | j < «tap».legs}"),
					a.TermAs[SiteTensor[A, Nat]]("«cut»"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«tap».site"),
					L,
					w,
					y)))
		bodyNonzero := a.Have(
			"so of the body, the truncation keeping a coefficient or setting it to zero",
			"«tap».body(x).coeff(«unpacked») ≠ K.zero",
			By(
				cutNonzero,
				tensor_family.SiteTruncateDef,
				site_tensor.SiteCoeffDef,
				field.FieldRingDef,
				module_record.RingZeroDef))
		a.Show(
			"which carries the label of f(x) on the new leg, standing at b",
			By(structure[3].At(unpacked), bodyNonzero, structure[2]))
	}),
})}

// ConeTapRearSites — the sites a tensor with rear taps of a tap of the context at b reads at a radius:
// the sites of the context and b, finitely many points of the plane, among which stand the legs of
// the context, b, the origin and the rear points of every sector. The sites of the context are
// finitely many points of the plane (cone_value.ConeSitesFinite), and b is one more.
var ConeTapRearSites = coneTapRearSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeTapRearSites",
	Key:  "prop_9b9d6e22ba6c7674",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀D:cone_context(A). ∀b:(num → real). ∀r:real.",
		Hypotheses: []string{
			"cone_context_on(K, ν, D)",
			"b ∈ vec_plane",
		},
		Conclusion: "finite(«sites») ∧ " +
			"«sites» ⊆ vec_plane ∧ " +
			"(∀j:num. j < D.legs ⇒ D.site(j) ∈ «sites») ∧ " +
			"b ∈ «sites» ∧ " +
			"(λk:num. &0) ∈ «sites» ∧ " +
			"(∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ «sites»)",
		Abbrev: Abbrev{
			// The sites of D at the radius r, and b.
			{Name: "sites", Text: "cone_sites(D, r) ∪ {b}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		D *Expr[ConeContext[A]],
		b *Arrow[Nat, Real],
		r *Expr[Real],
		context, inPlane Fact,
	) {
		sitesOfD := a.Conjuncts(
			GroupPremises(context, At(cone_value.ConeSitesFinite, K, ν, D, r)),
			"the sites of D are finitely many",
			"points of the plane",
			"and there is one")
		a.Show(
			"the sites of D and b serve the tap",
			SplitConjAll(
				Case(
					"they are finitely many, b being one more",
					By(sitesOfD[0], finite_set.FiniteUnion, finite_set.FiniteSing)),
				Case(
					"they are points of the plane, as b is",
					By(inPlane, sitesOfD[1], set_order.UnionSubset, set_order.SingSubset)),
				Case(
					"a leg of the context stands at one of them",
					Simp(Fwd(cone_value.ConeSitesDef), Fwd(cone_value.ConeRearSitesDef)),
					BySets()),
				Case(
					"b is one of them",
					BySets()),
				Case(
					"and so is the origin",
					Simp(Fwd(cone_value.ConeSitesDef), Fwd(cone_value.ConeRearSitesDef)),
					BySets()),
				Case(
					"the rear points of a sector are among them",
					Simp(Fwd(cone_value.ConeSitesDef), Fwd(cone_value.ConeRearSitesDef)),
					BySets())))
	}),
})}

// ConeBackedPartOn — at a level n of a context C, on a finite set S of sites that holds the sites of
// the legs and the rear points of the sectors at r, the terms of the tensor with rear
// taps — the truncated body grouped at the sites, times the basis tensor of the rear taps — are
// tensors on S of one format, and their sum over a nonempty part P of the assignments is not zero.
// The grouped body is a tensor on S, which holds the sites of the legs (cone_context.ConeGroupedBodyFormat), and
// so is the basis tensor, S holding the rear points (cone_value.ConeRearWordFormat). The labels of a term read
// the labels of the truncated body, one format for all assignments. For an assignment a of P the term is a product of two nonzero tensors, so not zero
// at some choice z of labels; a term that is not zero at z has its truncated body not zero at the
// unpacking of z (cone_value.GroupedWordProductCoeff), where the taps tell the assignments apart
// (cone_context.ConeTapsSeparate), so every other term of the part vanishes at z and the sum reads the term of a.
var ConeBackedPartOn = coneBackedPartOnThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedPartOn",
	Key:  "prop_85b07d6e0c5c6bfb",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀P:set(num → num). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_level(K, C, n)",
			"finite(S)",
			"∀j:num. j < C.legs ⇒ C.site(j) ∈ S",
			"∀i:num. i < C.arity ⇒ sector_rear_points(C.sector(i), r) ⊆ S",
			"P ⊆ cone_assignments(C)",
			"P ≠ ∅",
		},
		Conclusion: "(∀x:(num → num). " +
			"    x ∈ cone_assignments(C) ⇒ site_tensor_on(field_ring(K), S, «term»(x))) ∧ " +
			"(∀x y:(num → num). " +
			"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ «term»(x).labels = «term»(y).labels) ∧ " +
			"site_nonzero(field_ring(K), site_family_sum(field_ring(K), P, «term»))",
		Abbrev: Abbrev{
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "term", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), «truncated»(n, x), C.site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(C, r, x)))"},
			{Name: "group", Text: "λx:(num → num). site_group(field_ring(K), «truncated»(n, x), C.site)"},
			{Name: "rear", Text: "λx:(num → num). site_word(field_ring(K), «word», cone_rear_word(C, r, x))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		P *Expr[Set[Fun[Nat, Nat]]],
		S *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		r *Expr[Real],
		isField, context, level, finiteS, legsIn, rearIn, inAssignments, nonempty Fact,
	) {
		ring := field.RingOn.Read(isField)
		F := arg.TermAs[RingOps[A]]("field_ring(K)")
		legs := arg.TermAs[Set[Nat]]("{j:num | j < C.legs}")
		sites := arg.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")
		assignments := arg.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
		terms := arg.Unfolded(level, cone_context.ConeLevelDef)

		// The terms are tensors on S.
		legSites := arg.Have(
			"the sites of the legs lie in S",
			"image(C.site, {j:num | j < C.legs}) ⊆ S",
			BySets(legsIn, set_image.ImageSubsetIff))
		grouped := arg.Conjuncts(
			GroupPremises(
				isField, context, level, finiteS, legSites, At(cone_context.ConeGroupedBodyFormat, K, ν, C, n, S)),
			"the truncated bodies have one format",
			"each truncated body grouped at its sites is a tensor on S",
			"and the grouped bodies have one format")
		truncatedFormat, groupOn := grouped[0], grouped[1]
		rearWords := arg.Conjuncts(
			GroupPremises(isField, context, finiteS, rearIn, At(cone_value.ConeRearWordFormat, K, ν, C, r, S)),
			"the rear words are finitely many at each site",
			"the empty label alone off S",
			"and the basis tensor of an assignment's rear taps is a tensor on S")
		rearOn := rearWords[2]
		termOn := arg.Have(
			"so each term is a tensor on S",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_tensor_on(field_ring(K), S, «term»(x))",
			By(groupOn, rearOn, site_tensor.ProductOn.Read(ring)))

		// The terms have one format.
		format := arg.Have(
			"the terms have one format",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
				},
				Conclusion: "«term»(x).labels = «term»(y).labels",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				given := b.Assume()
				truncations := b.Have(
					"the truncated bodies at x and y have the same labels",
					"«truncated»(n, x).labels = «truncated»(n, y).labels",
					By(given, truncatedFormat.At(x, y)))
				b.Show(
					"and a term's labels read those of its truncated body and the rear words of all assignments",
					Simp(
						Fwd(site_tensor.SiteProductDef),
						Fwd(index_placement.SiteGroupDef),
						Fwd(site_tensor.SiteLabelsDef)),
					truncations.Rw(),
					Basic())
			}))

		// The term of an assignment of the part is not zero at some choice of labels.
		a, inP := arg.ObtainAs[Fun[Nat, Nat]](
			"an assignment a of the part",
			"∃a:(num → num). a ∈ P",
			BySets(nonempty),
			Named("a"))
		inA := arg.Have(
			"a is an assignment",
			"a ∈ cone_assignments(C)",
			BySets(inP, inAssignments))
		groupNonzero := arg.Have(
			"the grouped truncated body at a is not zero",
			"site_nonzero(field_ring(K), «group»(a))",
			By(
				terms.At(a),
				inA,
				At(index_placement.GroupSiteNonzero,
					F,
					legs,
					arg.TermAs[SiteTensor[A, Nat]]("«truncated»(n, a)"),
					sites)))
		rearNonzero := arg.Have(
			"nor is the basis tensor of its rear taps, which reads one at its own word",
			"site_nonzero(field_ring(K), «rear»(a))",
			By(
				site_tensor.SiteNonzeroDef,
				site_tensor.SiteWordDef,
				site_tensor.SiteCoeffDef,
				field.OneNotZeroOn.Read(isField)))
		termNonzero := arg.Have(
			"so the term of a, their product over a field, is not zero",
			"site_nonzero(field_ring(K), «term»(a))",
			By(
				groupOn.At(a),
				rearOn.At(a),
				inA,
				groupNonzero,
				rearNonzero,
				At(site_tensor.SiteProductNonzero.Read(field.FieldIntegralDomain.Read(isField)),
					S,
					arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«group»(a)"),
					arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«rear»(a)"))))
		z, atZ := arg.ObtainAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]](
			"a choice z of labels where it does not vanish",
			"∃z:((num → real) → num → num). «term»(a).coeff(z) ≠ field_ring(K).zero",
			By(termNonzero, site_tensor.SiteNonzeroDef),
			Named("z"))

		// Every other term of the part vanishes at z.
		unpacked := arg.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λj:num. z(C.site(i), 2 * num_pair(i, j))")
		reads := arg.Have(
			"a term that is not zero at z has its truncated body not zero at the unpacking of z",
			Statement{
				Binders: "∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(C)",
					"«term»(y).coeff(z) ≠ K.zero",
				},
				Conclusion: "«truncated»(n, y).coeff(λi:num. λj:num. z(C.site(i), 2 * num_pair(i, j))) ≠ K.zero",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]("y")
				given := b.Assume()
				b.Show(
					"a nonzero coefficient of a grouped tensor times a basis tensor",
					By(
						isField,
						terms.At(y),
						given,
						At(cone_value.GroupedWordProductCoeff,
							K,
							legs,
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, y)"),
							sites,
							b.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«word»"),
							b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("cone_rear_word(C, r, y)"),
							z)))
			}))
		zero := arg.Have(
			"the zero of the field's ring is the zero of the field",
			"field_ring(K).zero = K.zero",
			By(field.FieldRingDef, module_record.RingZeroDef))
		others := arg.Have(
			"the taps tell a from every other assignment of the part, whose term then vanishes at z",
			"∀y:(num → num). y ∈ P ∧ y ≠ a ⇒ «term»(y).coeff(z) = field_ring(K).zero",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]("y")
				other := b.Assume()
				inAy := b.Have(
					"y is an assignment",
					"y ∈ cone_assignments(C)",
					BySets(other, inAssignments))
				b.Show(
					"else the truncated bodies at y and at a would both be nonzero at the unpacking of z",
					By(
						other,
						inAy,
						inA,
						reads.At(y),
						reads.At(a),
						atZ,
						zero,
						At(cone_context.ConeTapsSeparate.Read(context), n, y, a, unpacked)))
			}))

		// So the sum over the part reads the term of a there.
		inField := arg.Have(
			"the coefficients of the terms lie in the field",
			"∀y:(num → num). y ∈ P ⇒ «term»(y).coeff(z) ∈ field_ring(K).carrier",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Nat]]("y")
				inPy := b.Assume()
				inAy := b.Have(
					"y is an assignment",
					"y ∈ cone_assignments(C)",
					BySets(inPy, inAssignments))
				b.Show(
					"a coefficient of a tensor on S",
					By(termOn.At(y), inAy, site_tensor.OnCoeffIn.Read(ring)))
			}))
		finiteP := arg.Have(
			"the part is finite, the assignments being so",
			"finite(P)",
			By(
				cone_context.ConeAssignmentsFinite.Read(context),
				inAssignments,
				finite_set.FiniteSubset.At(P, assignments)))
		sumCoeff := arg.Have(
			"at z the sum adds the coefficients of the terms of the part",
			"site_family_sum(field_ring(K), P, «term»).coeff(z) = "+
				"module_sum(field_ring(K).add, field_ring(K).zero, P, λy:(num → num). «term»(y).coeff(z))",
			By(
				At(tensor_family.SiteFamilySumDef,
					F,
					P,
					arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»")),
				site_tensor.SiteCoeffDef))
		onlyA := arg.Have(
			"of which only a's is not zero",
			"module_sum(field_ring(K).add, field_ring(K).zero, P, λy:(num → num). «term»(y).coeff(z)) = "+
				"«term»(a).coeff(z)",
			ByModuleSum(ring, finiteP, inP, inField, others))
		arg.Show(
			"tensors on S of one format, their sum over the part not zero at z",
			By(termOn, format, sumCoeff, onlyA, atZ, site_tensor.SiteNonzeroDef))
	}),
})}

// ConeTapWordsRelabel — over a set P of assignments on which a value G determines a value F, the
// words the taps of F put beside the body, grouped at the tap's site b, restrict simultaneously, on
// a finite set S of sites holding b, from the words of the taps of G. Grouped at b the word of a tap
// is the basis tensor of its packed letter (ConeTapWordPlaced), and basis tensors restrict
// simultaneously once the letter of the first is determined by the letter of the second at each
// site (simultaneous_restriction.SimultaneousRestrictionWords). At b the packed letter of G reads, at the
// places of its one leg, the label of the value of G, which determines that value and so the value
// of F; at any other site both packed letters are the pack of empty labels.
var ConeTapWordsRelabel = coneTapWordsRelabelThm{family.Add(registry.ProofEntry{
	Name: "ConeTapWordsRelabel",
	Key:  "prop_282ff16a4413f1b4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀D:cone_context(A). " +
			"∀F G:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀P:set(num → num). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, D)",
			"finite(S)",
			"b ∈ S",
			"P ⊆ cone_assignments(D)",
			"∀x y:(num → num). x ∈ P ∧ y ∈ P ∧ G(x) = G(y) ⇒ F(x) = F(y)",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    P, " +
			"    λe:(num → num). site_group(field_ring(K), «tapWord»(D, F, e), λj:num. b), " +
			"    λe:(num → num). site_group(field_ring(K), «tapWord»(D, G, e), λj:num. b))",
		Abbrev: Abbrev{
			// The letter the tap of g sets at x: the label of g(x) on its one leg, the empty label past it.
			{Name: "letter", Text: "λg:((num → num) → num). λx:(num → num). λj:num. " +
				"    COND(j = 0, number_label(g(x)), λk:num. 0)"},
			// The labels at a site of the word of g grouped at b: the packed choices of the legs standing there.
			{Name: "packs", Text: "λg:((num → num) → num). λs:(num → real). " +
				"    {label_pack(y) | " +
				"        y | " +
				"        y ∈ indexed_functions({i:num | b = s}, λi:num. λk:num. 0, «tapLabels»(D, g))}"},
			// The packed letter of g at an assignment: at b the letter, elsewhere the pack of empty labels.
			{Name: "pack", Text: "λg:((num → num) → num). λx:(num → num). λs:(num → real). " +
				"    label_pack(λi:num. COND(b = s, «letter»(g, x, i), λk:num. 0))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		D *Expr[ConeContext[A]],
		F, G *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		P *Expr[Set[Fun[Nat, Nat]]],
		S *Expr[Set[Fun[Nat, Real]]],
		isField, valuationOne, context, finiteS, tapIn, inAssignments, determined Fact,
	) {
		// Grouped at b, the word of a tap is the basis tensor of its packed letter.
		ofG := a.Conjuncts(
			GroupPremises(isField, context, At(ConeTapWordPlaced, K, ν, D, G, b)),
			"the packed labels of G are finitely many at each site",
			"and off b the empty label alone",
			"the packed letter of G at an assignment is one of the packed labels at each site",
			"and the word of G grouped at b is the basis tensor of its packed letter")
		finiteG, offTapG, letterG, wordG := ofG[0], ofG[1], ofG[2], ofG[3]
		ofF := a.Conjuncts(
			GroupPremises(isField, context, At(ConeTapWordPlaced, K, ν, D, F, b)),
			"the packed labels of F are finitely many at each site",
			"and off b the empty label alone",
			"the packed letter of F at an assignment is one of the packed labels at each site",
			"and the word of F grouped at b is the basis tensor of its packed letter")
		finiteF, offTapF, letterF, wordF := ofF[0], ofF[1], ofF[2], ofF[3]
		offS := a.Have(
			"a site off S is not b, which lies in S, so both formats hold the empty label alone there",
			"∀s:(num → real). s ∉ S ⇒ «packs»(G, s) = {λk:num. 0} ∧ «packs»(F, s) = {λk:num. 0}",
			Derive(func(c *Argument) {
				s := c.FixAs[Fun[Nat, Real]]("s")
				outside := c.Assume()
				c.Show(
					"s is not the tap's site",
					By(outside, tapIn, offTapG.At(s), offTapF.At(s)))
			}))
		assigned := a.Have(
			"an assignment of P is an assignment",
			"∀e:(num → num). e ∈ P ⇒ e ∈ cone_assignments(D)",
			BySets(inAssignments))
		lettersG := a.Have(
			"the packed letter of G at an assignment of P is one of the packed labels of G at every site",
			"∀e:(num → num). ∀s:(num → real). e ∈ P ⇒ «pack»(G, e, s) ∈ «packs»(G, s)",
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				s := c.FixAs[Fun[Nat, Real]]("s")
				inP := c.Assume()
				c.Show(
					"the format of the grouped word of G at e",
					By(assigned.At(e), inP, letterG.At(e, s)))
			}))
		lettersF := a.Have(
			"the packed letter of F at an assignment of P is one of the packed labels of F at every site",
			"∀e:(num → num). ∀s:(num → real). e ∈ P ⇒ «pack»(F, e, s) ∈ «packs»(F, s)",
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				s := c.FixAs[Fun[Nat, Real]]("s")
				inP := c.Assume()
				c.Show(
					"the format of the grouped word of F at e",
					By(assigned.At(e), inP, letterF.At(e, s)))
			}))
		basis := a.Have(
			"on P the grouped words are the basis tensors of the packed letters",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: "site_group(field_ring(K), «tapWord»(D, F, e), λj:num. b) = " +
					"site_word(field_ring(K), «packs»(F), «pack»(F, e)) ∧ " +
					"site_group(field_ring(K), «tapWord»(D, G, e), λj:num. b) = " +
					"site_word(field_ring(K), «packs»(G), «pack»(G, e))",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				inP := c.Assume()
				c.Show(
					"the grouped words of F and of G at e",
					By(assigned.At(e), inP, wordF.At(e), wordG.At(e)))
			}))

		// The packed letter of F is determined by that of G.
		follows := a.Have(
			"at a site of S the packed letter of G at an assignment of P determines that of F",
			Statement{
				Binders:    "∀e f:(num → num). ∀s:(num → real).",
				Hypotheses: []string{"e ∈ P", "f ∈ P", "s ∈ S", "«pack»(G, e, s) = «pack»(G, f, s)"},
				Conclusion: "«pack»(F, e, s) = «pack»(F, f, s)",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				f := c.FixAs[Fun[Nat, Nat]]("f")
				c.FixAs[Fun[Nat, Real]]("s")
				given := c.Conjuncts(
					c.Assume(),
					"e is an assignment of P",
					"and so is f",
					"s is a site of S",
					"the packed letters of G at e and at f agree at s")
				eInP, fInP, agree := given[0], given[1], given[3]
				c.Cases(c.TermAs[Bool]("b = s"))
				c.When(
					"at the tap's site the packed letters read the labels of the values",
					func(d *Argument, atTap Fact) {
						labels := d.Have(
							"read at the places of the one leg, the packed letters of G are the labels of G(e) and of G(f)",
							"number_label(G(e)) = number_label(G(f))",
							Funext(),
							Derive(func(l *Argument) {
								j := l.FixAs[Nat]("j")
								zero := l.TermAs[Nat]("0")
								l.Show(
									"the two packs agree at the place j of the leg 0",
									By(
										agree,
										atTap,
										index_placement.LabelPackEval.At(
											l.TermAs[Op[Nat]]("λi:num. COND(b = s, «letter»(G, e, i), λk:num. 0)"), zero, j),
										index_placement.LabelPackEval.At(
											l.TermAs[Op[Nat]]("λi:num. COND(b = s, «letter»(G, f, i), λk:num. 0)"), zero, j)))
							}))
						sameValue := d.Have(
							"a label determines its number, and on P the value of G determines that of F",
							"F(e) = F(f)",
							By(
								labels,
								eInP,
								fInP,
								determined.At(e, f),
								At(site_tensor.NumberLabelInjective, G.Apply(e), G.Apply(f))))
						d.Show(
							"so the packed letters of F agree",
							By(Normalized, sameValue))
					})
				c.Otherwise(
					"at any other site both packed letters are the pack of empty labels",
					func(d *Argument, elsewhere Fact) {
						d.Show(
							"no letter of the tap is read there",
							By(Normalized, elsewhere))
					})
			}))

		// The basis tensors restrict simultaneously, and on P they are the grouped words.
		words := a.Have(
			"the basis tensors of the packed letters of F restrict simultaneously from those of G",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    S, "+
				"    P, "+
				"    λe:(num → num). site_word(field_ring(K), «packs»(F), «pack»(F, e)), "+
				"    λe:(num → num). site_word(field_ring(K), «packs»(G), «pack»(G, e)))",
			By(
				isField,
				valuationOne,
				finiteS,
				finiteG,
				finiteF,
				offS,
				lettersG,
				lettersF,
				follows,
				At(simultaneous_restriction.SimultaneousRestrictionWords,
					K,
					ν,
					S,
					P,
					a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«packs»(G)"),
					a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«packs»(F)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«pack»(G)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«pack»(F)"))))
		a.Show(
			"families that agree on the index set restrict as the families they agree with",
			By(
				words,
				basis,
				simultaneous_restriction.SimultaneousRestrictionOnIndexSet.At(
					K,
					ν,
					S,
					P,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λe:(num → num). site_word(field_ring(K), «packs»(F), «pack»(F, e))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λe:(num → num). site_word(field_ring(K), «packs»(G), «pack»(G, e))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λe:(num → num). site_group(field_ring(K), «tapWord»(D, F, e), λj:num. b)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λe:(num → num). site_group(field_ring(K), «tapWord»(D, G, e), λj:num. b)"))))
	}),
})}

// ConeTapWordPlaced — the word a tap of the value f puts beside the body at an assignment x, grouped
// at the one site b, is the basis tensor of a word of one format: at a site s the format holds the
// packs of the choices of the tap's labels on the legs placed at s, all legs where s is b and none
// elsewhere, and the word reads the pack of the tap's letters at b and the pack of empty labels elsewhere
// (index_placement.GroupWord). The format has finitely many labels at every site and the label of
// zero off b, as the placed word is a tensor on the site b (ConeTapWord, index_placement.GroupOn),
// and the word of every assignment reads a label of it at every site
// (index_placement.SiteGroupLabelPack).
var ConeTapWordPlaced = coneTapWordPlacedThm{family.Add(registry.ProofEntry{
	Name: "ConeTapWordPlaced",
	Key:  "prop_d12776e5792f03fd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "(∀s:(num → real). finite(«placedLabels»(s))) ∧ " +
			"(∀s:(num → real). s ≠ b ⇒ «placedLabels»(s) = {λk:num. 0}) ∧ " +
			"(∀x:(num → num). ∀s:(num → real). " +
			"    x ∈ cone_assignments(C) ⇒ «placedWord»(x, s) ∈ «placedLabels»(s)) ∧ " +
			"(∀x:(num → num). " +
			"    x ∈ cone_assignments(C) ⇒ " +
			"    site_group(field_ring(K), «tapWord»(C, f, x), λj:num. b) = " +
			"    site_word(field_ring(K), «placedLabels», «placedWord»(x)))",
		Abbrev: Abbrev{
			// The letter the tap sets at x on its one leg.
			{Name: "tapLetter", Text: "λx:(num → num). λj:num. COND(j = 0, number_label(f(x)), λk:num. 0)"},
			// The format and the word of the tap placed at b: the packs of the legs placed at a site.
			{Name: "placedLabels", Text: "λs:(num → real). " +
				"    {label_pack(y) | " +
				"        y | " +
				"        y ∈ indexed_functions({i:num | b = s}, λi:num. λk:num. 0, «tapLabels»(C, f))}"},
			{Name: "placedWord", Text: "λx:(num → num). λs:(num → real). " +
				"    label_pack(λi:num. COND(b = s, «tapLetter»(x, i), λk:num. 0))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		isField, context Fact,
	) {
		ring := field.RingOn.Read(isField)
		R := a.TermAs[RingOps[A]]("field_ring(K)")
		atB := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. b")
		oneLeg := a.TermAs[Set[Nat]]("{i:num | i < 1}")
		tapLabels := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«tapLabels»(C, f)")
		finitelyMany := a.Have(
			"there are finitely many assignments, and at least one",
			"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
			By(cone_context.ConeAssignmentsFinite.Read(context)))
		labels := a.Have(
			"the tap's format has finitely many labels on every leg",
			"∀j:num. finite(«tapLabels»(C, f, j))",
			By(isField, context, At(ConeTapWord, K, ν, C, f)))
		outside := a.Have(
			"off the one leg the format has the empty label alone",
			"∀j:num. j ∉ {i:num | i < 1} ⇒ «tapLabels»(C, f, j) = {λk:num. 0}",
			ByArith())
		everyLetter := a.Have(
			"at an assignment the tap reads a label of its format on every leg",
			"∀x:(num → num). ∀i:num. x ∈ cone_assignments(C) ⇒ «tapLetter»(x, i) ∈ «tapLabels»(C, f, i)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				c.FixAs[Nat]("i")
				inA := c.Assume()
				value := c.Have(
					"the label of f(x) is the label of a value of f",
					"number_label(f(x)) ∈ {number_label(f(y)) | y | y ∈ cone_assignments(C)}",
					BySets(inA))
				c.Cases(c.TermAs[Bool]("i = 0"))
				c.When(
					"on the leg 0 it reads the label of f(x)",
					func(d *Argument, first Fact) {
						d.Show(
							"a label of a value of f",
							By(first, value))
					})
				c.Otherwise(
					"on the other legs it reads the empty label, the one label there",
					func(d *Argument, other Fact) {
						d.Show(
							"the one label of the format there",
							BySets(other))
					})
			}))
		choice := a.Have(
			"so the tap's letters are a choice of its format on the one leg",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "«tapLetter»(x) ∈ " +
					"indexed_functions({i:num | i < 1}, λi:num. λk:num. 0, «tapLabels»(C, f))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				inA := c.Assume()
				offLeg := c.Have(
					"off the leg the tap reads the empty label",
					"∀i:num. ¬(i < 1) ⇒ «tapLetter»(x, i) = λk:num. 0",
					ByArith())
				c.Show(
					"and on it a label of the format",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(inA, everyLetter.At(x), offLeg))
			}))
		grouped := a.Have(
			"the tap's word placed at b is the word of the packs of its letters",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
				},
				Conclusion: "site_group(field_ring(K), «tapWord»(C, f, x), λj:num. b) = " +
					"site_word(field_ring(K), «placedLabels», «placedWord»(x))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				inA := c.Assume()
				c.Show(
					"a word of a finite format, grouped, is the word of the packs",
					By(
						labels,
						outside,
						choice.At(x),
						inA,
						num_segment.FiniteBelowStrict.At(c.TermAs[Nat]("1")),
						At(
							Read(index_placement.GroupWord, ring),
							oneLeg,
							tapLabels,
							c.TermAs[Fun2[Nat, Nat, Nat]]("«tapLetter»(x)"),
							atB)))
			}))
		member := a.Have(
			"at each site the placed word of an assignment reads a label of the placed format",
			"∀x:(num → num). ∀s:(num → real). x ∈ cone_assignments(C) ⇒ «placedWord»(x, s) ∈ «placedLabels»(s)",
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				s := c.FixAs[Fun[Nat, Real]]("s")
				inA := c.Assume()
				tapWord := c.TermAs[SiteTensor[A, Nat]]("«tapWord»(C, f, x)")
				placedFormat := c.Have(
					"the tap's word placed at b has the placed format",
					"site_group(field_ring(K), «tapWord»(C, f, x), λj:num. b).labels(s) = «placedLabels»(s)",
					By(inA, grouped.At(x), site_tensor.SiteWordDef, site_tensor.SiteLabelsDef))
				tapFormat := c.Have(
					"and the tap's word the tap's format",
					"«tapWord»(C, f, x).labels = «tapLabels»(C, f)",
					Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteLabelsDef)),
					Basic())
				c.Cases(c.TermAs[Bool]("b = s"))
				c.When(
					"at the site b every leg is placed, and the word reads the pack of the tap's letters",
					func(d *Argument, atTap Fact) {
						all := d.Have(
							"the tap's letters are a choice of its format on all legs",
							"«tapLetter»(x) ∈ indexed_functions({i:num | b = s}, λi:num. λk:num. 0, «tapLabels»(C, f))",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							By(atTap, inA, everyLetter.At(x)))
						reads := d.Have(
							"the placed word reads their pack",
							"«placedWord»(x, s) = label_pack(«tapLetter»(x))",
							By(atTap))
						d.Show(
							"the pack of a choice is a label of the grouped tensor",
							By(
								reads,
								all,
								placedFormat,
								tapFormat,
								index_placement.SiteGroupLabelPack.At(
									R, tapWord, atB, s, d.TermAs[Fun2[Nat, Nat, Nat]]("«tapLetter»(x)"))))
					})
				c.Otherwise(
					"elsewhere no leg is placed, and the word reads the pack of empty labels",
					func(d *Argument, off Fact) {
						none := d.Have(
							"the empty labels are the choice on no leg",
							"(λi:num. λk:num. 0) ∈ indexed_functions({i:num | b = s}, λi:num. λk:num. 0, «tapLabels»(C, f))",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							By(off))
						reads := d.Have(
							"the placed word reads their pack",
							"«placedWord»(x, s) = label_pack(λi:num. λk:num. 0)",
							By(Normalized, off))
						d.Show(
							"the pack of a choice is a label of the grouped tensor",
							By(
								reads,
								none,
								placedFormat,
								tapFormat,
								index_placement.SiteGroupLabelPack.At(
									R, tapWord, atB, s, d.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0"))))
					})
			}))
		q, some := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment q",
			"∃q:(num → num). q ∈ cone_assignments(C)",
			BySets(finitelyMany))
		tapOn := a.Have(
			"the tap's word at q is a tensor on one leg",
			"site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(C, f, q))",
			By(isField, context, some, At(ConeTapWord, K, ν, C, f)))
		placedOn := a.Have(
			"so placed at b it is a tensor on the site b alone",
			"site_tensor_on(field_ring(K), "+
				"    image(λj:num. b, {j:num | j < 1}), "+
				"    site_word(field_ring(K), «placedLabels», «placedWord»(q)))",
			By(tapOn, grouped.At(q), some, index_placement.GroupOn.Read(ring)))
		format := a.Conjuncts(
			a.Unfolded(placedOn, site_tensor.SiteTensorOnDef),
			"the placed leg has one site",
			"the placed format has finitely many labels at every site",
			"and the empty label off the site of the placed leg",
			"the placed word's coefficients lie in K",
			"and vanish off the choices of the format")
		offTap := a.Have(
			"off b the placed format has the empty label alone",
			"∀s:(num → real). s ≠ b ⇒ «placedLabels»(s) = {λk:num. 0}",
			Derive(func(c *Argument) {
				s := c.FixAs[Fun[Nat, Real]]("s")
				apart := c.Assume()
				notPlaced := c.Have(
					"s is not the site of the placed leg",
					"s ∉ image(λj:num. b, {j:num | j < 1})",
					BySets(apart))
				c.Show(
					"where the format has the empty label",
					By(format[2].At(s), notPlaced))
			}))
		a.Show(
			"the format, its words, and the placed word",
			By(format[1], offTap, member, grouped))
	}),
})}
