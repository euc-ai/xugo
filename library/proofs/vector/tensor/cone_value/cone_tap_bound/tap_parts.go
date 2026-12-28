// tap_parts.go — the part of the tensor with rear taps of a tapped context over the assignments
// where the tapped value is not 0 is an integral restriction of the whole tensor.
//
// A part of the tensor with rear taps of a tapped context as an integral restriction of the same
// part for a tap that determines the first on the part.
//
// The part of a tap of F on which a coarser value G is not 0 is worth at most the tap of G.
//
// A part of the tensor with rear taps of a tapped context against the untapped context and the
// share of the part among the assignments.
//
// The tensor with rear taps of a tapped context at a level, split over two classes of the
// assignments.
//
// The class split: a tap of a value against the tap of a value that determines it where it is not
// 0, at a level and a radius.

package cone_tap_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/numbered_words"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapPartKept — at a level of a context D with one more tap of a value G at b, on a finite set
// S of sites holding the sites of the legs, b and the rear points of the sectors at r,
// the sum of the terms of the tensor with rear taps over the assignments with G ≠ 0 is an integral
// restriction of the sum over all assignments. The terms are tensors on S of one format
// (cone_tap.ConeTapPartOn). A nonzero coefficient of the term of an assignment e carries the label of G(e) on
// the tap's leg at b (cone_tap.ConeTapTermLabel), the label of 0 exactly when G(e) = 0, so the labels at b
// that carry another label on that leg tell the part from the rest
// (simultaneous_restriction.SimultaneousRestrictionSumPart).
var ConeTapPartKept = coneTapPartKeptThm{family.Add(registry.ProofEntry{
	Name: "ConeTapPartKept",
	Key:  "prop_226c0cb17a9fa05f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀D:cone_context(A). " +
			"∀G:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, D)",
			"b ∈ vec_plane",
			"cone_level(K, D, n)",
			"finite(S)",
			"∀j:num. j < D.legs ⇒ D.site(j) ∈ S",
			"b ∈ S",
			"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ S",
			"«kept» ≠ ∅",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    {0}, " +
			"    λi:num. site_family_sum(field_ring(K), «kept», «term»), " +
			"    λi:num. site_family_sum(field_ring(K), cone_assignments(D), «term»))",
		Abbrev: Abbrev{
			{Name: "kept", Text: "{x:num → num | x ∈ cone_assignments(D) ∧ G(x) ≠ 0}"},
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(D, r, y, d) | y | y ∈ cone_assignments(D)}"},
			{Name: "term", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), " +
				"            site_truncate(field_ring(K), n, cone_tap(K, D, G, b).body(x)), " +
				"            cone_tap(K, D, G, b).site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(D, r, x)))"},
			// The labels at b that carry, on the tap's leg, a label other than that of 0.
			{Name: "marked", Text: "{u:num → num | (λj:num. u(2 * num_pair(D.legs, j))) ≠ number_label(0)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		D *Expr[ConeContext[A]],
		G *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		S *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		r *Expr[Real],
		isField, integralOne, context, plane, level, finiteS, legsIn, tapIn, rearIn, nonempty Fact,
	) {
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)")
		counted := a.Conjuncts(
			cone_context.ConeAssignmentsFinite.Read(context),
			"the assignments are finitely many",
			"and at least one")
		whole := a.Have(
			"the assignments are a part of themselves",
			"cone_assignments(D) ⊆ cone_assignments(D)",
			BySets())
		terms := a.Conjuncts(
			a.Have(
				"the terms are tensors on S of one format",
				"(∀x:(num → num). x ∈ cone_assignments(D) ⇒ site_tensor_on(field_ring(K), S, «term»(x))) ∧ "+
					"(∀x y:(num → num). "+
					"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ⇒ «term»(x).labels = «term»(y).labels)",
				By(
					isField,
					context,
					plane,
					level,
					finiteS,
					legsIn,
					tapIn,
					rearIn,
					whole,
					counted[1],
					At(cone_tap.ConeTapPartOn, K, ν, D, G, b, assignments, S, n, r))),
			"the terms are tensors on S",
			"of one format")
		label := a.Have(
			"a nonzero coefficient of the term of e carries the label of G(e) on the tap's leg at b",
			Statement{
				Binders: "∀e:(num → num). ∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"e ∈ cone_assignments(D)",
					"«term»(e).coeff(y) ≠ K.zero",
				},
				Conclusion: "(λj:num. y(b, 2 * num_pair(D.legs, j))) = number_label(G(e))",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				y := c.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("y")
				given := c.Assume()
				c.Show(
					"the label a term of a tap carries",
					By(
						isField,
						context,
						plane,
						given,
						At(cone_tap.ConeTapTermLabel,
							K,
							ν,
							D,
							G,
							b,
							n,
							e,
							c.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«word»"),
							c.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("cone_rear_word(D, r, e)"),
							y)))
			}))
		inside := a.Have(
			"where G is not 0 that is not the label of 0",
			Statement{
				Binders: "∀e:(num → num). ∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"e ∈ «kept»",
					"«term»(e).coeff(y) ≠ K.zero",
				},
				Conclusion: "y(b) ∈ «marked»",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				y := c.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("y")
				given := c.Assume()
				c.Show(
					"the labels of two numbers being those of one number only where the numbers are equal",
					By(
						label.At(e, y),
						given,
						At(site_tensor.NumberLabelInjective, c.TermAs[Nat]("G(e)"), c.TermAs[Nat]("0"))))
			}))
		outside := a.Have(
			"and where G is 0 it is the label of 0",
			Statement{
				Binders: "∀e:(num → num). ∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"e ∈ cone_assignments(D)",
					"e ∉ «kept»",
					"«term»(e).coeff(y) ≠ K.zero",
				},
				Conclusion: "y(b) ∉ «marked»",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				y := c.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("y")
				given := c.Assume()
				c.Show(
					"the label the term carries",
					By(label.At(e, y), given))
			}))
		part := a.Have(
			"the assignments with G ≠ 0 are a part of the assignments",
			"«kept» ⊆ cone_assignments(D)",
			BySets())
		a.Show(
			"so the labels at b tell the part from the rest",
			By(
				isField,
				integralOne,
				counted[0],
				part,
				nonempty,
				tapIn,
				terms[0],
				terms[1],
				inside,
				outside,
				At(simultaneous_restriction.SimultaneousRestrictionSumPart,
					K,
					ν,
					S,
					assignments,
					a.TermAs[Set[Fun[Nat, Nat]]]("«kept»"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»"),
					b,
					a.TermAs[Set[Fun[Nat, Nat]]]("«marked»"))))
	}),
})}

// ConeTapPartRelabel — at a level n of a context D, on a finite set S of sites that holds the sites
// of the legs, the tap's site b and the rear points of the sectors at r, the sum over a nonempty
// part P of the assignments of the terms of the tensor with rear taps of the tap of F is an integral
// restriction of the same sum for the tap of G, once G determines F on P. A term is the truncated
// tapped body grouped at its sites times the basis tensor of the rear taps, and the truncated tapped
// body is the truncated body beside the tap's word; grouped, that juxtaposition restricts from, and
// to, the grouped body times the tap's word placed at b (cone_tap.ConeTapTermSplit); the placed words of F
// restrict from those of G
// (cone_tap.ConeTapWordsRelabel) and the grouped bodies from themselves, so the products do
// (simultaneous_restriction.SimultaneousRestrictionProduct); and the three restrictions, composed over P,
// pass to the sums beside the rear words (simultaneous_restriction.SimultaneousRestrictionSum).
var ConeTapPartRelabel = coneTapPartRelabelThm{family.Add(registry.ProofEntry{
	Name: "ConeTapPartRelabel",
	Key:  "prop_e35ed306967cac21",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀D:cone_context(A). " +
			"∀F G:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀P:set(num → num). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, D)",
			"cone_level(K, D, n)",
			"finite(S)",
			"∀j:num. j < D.legs ⇒ D.site(j) ∈ S",
			"b ∈ S",
			"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ S",
			"P ⊆ cone_assignments(D)",
			"P ≠ ∅",
			"∀x y:(num → num). x ∈ P ∧ y ∈ P ∧ G(x) = G(y) ⇒ F(x) = F(y)",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    {0}, " +
			"    λi:num. site_family_sum(field_ring(K), P, «term»(F)), " +
			"    λi:num. site_family_sum(field_ring(K), P, «term»(G)))",
		Abbrev: Abbrev{
			// The rear words of the assignments at a site, and a term of the tensor with rear taps of the tap of g.
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(D, r, y, d) | y | y ∈ cone_assignments(D)}"},
			{Name: "term", Text: "λg:((num → num) → num). λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), " +
				"            site_truncate(field_ring(K), n, cone_tap(K, D, g, b).body(x)), " +
				"            cone_tap(K, D, g, b).site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(D, r, x)))"},
			// The truncated body of an assignment, and grouped at the sites of the legs.
			{Name: "cut", Text: "λx:(num → num). site_truncate(field_ring(K), n, D.body(x))"},
			{Name: "grouped", Text: "λx:(num → num). site_group(field_ring(K), «cut»(x), D.site)"},
			// The word of the tap of g on its one leg, and placed at b.
			{Name: "tapWord", Text: "λg:((num → num) → num). λx:(num → num). " +
				"    site_word(field_ring(K), " +
				"        λj:num. COND(j = 0, {number_label(g(y)) | y | y ∈ cone_assignments(D)}, {λk:num. 0}), " +
				"        λj:num. COND(j = 0, number_label(g(x)), λk:num. 0))"},
			{Name: "placed", Text: "λg:((num → num) → num). λx:(num → num). " +
				"    site_group(field_ring(K), «tapWord»(g, x), λj:num. b)"},
			// The truncated body beside the tap's word, grouped; and the two grouped apart.
			{Name: "beside", Text: "λg:((num → num) → num). λx:(num → num). " +
				"    site_group(field_ring(K), " +
				"        site_juxtapose(field_ring(K), D.legs, «cut»(x), «tapWord»(g, x)), " +
				"        λj:num. COND(j < D.legs, D.site(j), b))"},
			{Name: "apart", Text: "λg:((num → num) → num). λx:(num → num). " +
				"    site_product(field_ring(K), «grouped»(x), «placed»(g, x))"},
			// The basis tensor of the rear taps, and the sum over P of the grouped juxtapositions beside it.
			{Name: "rearWord", Text: "λx:(num → num). " +
				"    site_word(field_ring(K), «word», cone_rear_word(D, r, x))"},
			{Name: "besideSum", Text: "λg:((num → num) → num). " +
				"    site_family_sum(field_ring(K), " +
				"        P, " +
				"        λe:(num → num). site_product(field_ring(K), «beside»(g, e), «rearWord»(e)))"},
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
		n *Expr[Nat],
		r *Expr[Real],
		isField, valuationOne, context, level, finiteS, legsIn, tapIn, rearIn, inAssignments, nonempty, determined Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(K)")
		grouped := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«grouped»")
		besideF := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«beside»(F)")
		besideG := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«beside»(G)")
		apartF := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«apart»(F)")
		apartG := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«apart»(G)")

		// The sites and the formats on them.
		legImage := a.Have(
			"the sites of the legs lie in S",
			"image(D.site, {j:num | j < D.legs}) ⊆ S",
			BySets(legsIn, set_image.ImageSubsetIff))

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
		rearOn := a.Have(
			"the basis tensor of an assignment's rear taps is a tensor on S",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ site_tensor_on(field_ring(K), S, «rearWord»(x))",
			By(isField, context, finiteS, rearIn, At(cone_value.ConeRearWordFormat, K, ν, D, r, S)))

		// The terms of a tap, split: the truncated body beside the tap's word against the grouped body
		// times the placed word.
		split := a.Have(
			"the grouped tapped body is the body beside the tap's word, which "+
				"restricts from, and to, the grouped body times the placed word",
			"∀g:((num → num) → num). "+
				"    (∀x:(num → num). "+
				"        x ∈ P ⇒ "+
				"        site_group(field_ring(K), "+
				"            site_truncate(field_ring(K), n, cone_tap(K, D, g, b).body(x)), "+
				"            cone_tap(K, D, g, b).site) = "+
				"        «beside»(g, x)) ∧ "+
				"    simultaneous_restriction(K, ν, S, P, «beside»(g), «apart»(g)) ∧ "+
				"    simultaneous_restriction(K, ν, S, P, «apart»(g), «beside»(g))",
			Derive(func(c *Argument) {
				g := c.FixAs[Fun[Fun[Nat, Nat], Nat]]("g")
				c.Show(
					"the split of the terms of the tap of g",
					By(
						isField,
						valuationOne,
						context,
						level,
						finiteS,
						legImage,
						tapIn,
						inAssignments,
						At(cone_tap.ConeTapTermSplit, K, ν, D, g, b, P, S, n),
						simultaneous_restriction.MutualSimultaneousRestrictionDef))
			}))
		ofF := a.Conjuncts(
			split.At(F),
			"the grouped tapped body of F is the body beside the word of F",
			"which restricts from the grouped body times the placed word of F",
			"and back")
		besideFromApartF := ofF[1]
		ofG := a.Conjuncts(
			split.At(G),
			"the grouped tapped body of G is the body beside the word of G",
			"which restricts from the grouped body times the placed word of G",
			"and back")
		besideFromApartG, apartFromBesideG := ofG[1], ofG[2]

		// The grouped bodies times the placed words restrict from F to G.
		placedWords := a.Have(
			"the placed words of F restrict from those of G, which determines F on P",
			"simultaneous_restriction(K, ν, S, P, «placed»(F), «placed»(G))",
			By(
				isField,
				valuationOne,
				context,
				finiteS,
				tapIn,
				inAssignments,
				determined,
				At(cone_tap.ConeTapWordsRelabel, K, ν, D, F, G, b, P, S)))
		groupedSelf := a.Have(
			"the grouped bodies of the members of P, tensors on S, restrict from themselves by no map at all",
			"simultaneous_restriction(K, ν, S, P, «grouped», «grouped»)",
			Unfold(simultaneous_restriction.SimultaneousRestrictionDef),
			Unfold(closure.ReflexiveTransitiveClosureDef),
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				inP := c.Assume()
				c.Show(
					"the grouped body of an assignment is a tensor on S",
					By(assigned.At(e), inP, bodies[1].At(e)))
			}))
		placedFormat := a.Have(
			"the placed words of G have one format",
			"∀x y:(num → num). «placed»(G, x).labels = «placed»(G, y).labels",
			Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteWordDef)),
			Basic())
		factorFormats := a.Have(
			"over P the grouped bodies have one format, and so have the placed words of G",
			Statement{
				Binders:    "∀x y:(num → num).",
				Hypotheses: []string{"x ∈ P", "y ∈ P"},
				Conclusion: "«grouped»(x).labels = «grouped»(y).labels ∧ " +
					"«placed»(G, x).labels = «placed»(G, y).labels",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				y := c.FixAs[Fun[Nat, Nat]]("y")
				both := c.Conjuncts(
					c.Assume(),
					"x is a member of P",
					"and so is y")
				c.Show(
					"the formats of two assignments",
					By(assigned.At(x), assigned.At(y), both[0], both[1], bodies[2].At(x, y), placedFormat.At(x, y)))
			}))
		products := a.Have(
			"so the grouped bodies times the placed words of F restrict from those times the placed words of G",
			"simultaneous_restriction(K, ν, S, P, «apart»(F), «apart»(G))",
			By(
				isField,
				valuationOne,
				groupedSelf,
				placedWords,
				factorFormats,
				At(simultaneous_restriction.SimultaneousRestrictionProduct,
					K,
					ν,
					S,
					P,
					grouped,
					grouped,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«placed»(F)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«placed»(G)"))))

		// The three restrictions compose over P.
		chained := a.Have(
			"grouped, the truncated body beside the word of F restricts from the one beside the word of G",
			"simultaneous_restriction(K, ν, S, P, «beside»(F), «beside»(G))",
			By(
				besideFromApartF,
				products,
				apartFromBesideG,
				simultaneous_restriction.SimultaneousRestrictionCompose.At(K, ν, S, P, besideF, apartF, apartG),
				simultaneous_restriction.SimultaneousRestrictionCompose.At(K, ν, S, P, besideF, apartG, besideG)))

		// The format of the grouped juxtapositions for G, read off the products they restrict from.
		productFormat := a.Have(
			"the grouped bodies times the placed words of G have one format over P",
			"∀x y:(num → num). x ∈ P ∧ y ∈ P ⇒ «apart»(G, x).labels = «apart»(G, y).labels",
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				y := c.FixAs[Fun[Nat, Nat]]("y")
				both := c.Assume()
				sameBodies := c.Have(
					"the grouped bodies have the same labels",
					"«grouped»(x).labels = «grouped»(y).labels",
					By(factorFormats.At(x, y), both))
				c.Show(
					"the labels of a product are read off those of its "+
						"factors, and every placed word of G has the same",
					Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
					sameBodies.Rw(),
					Basic())
			}))
		besideFormat := a.Have(
			"so the grouped juxtapositions for G, which restrict from them, have one format over P",
			"∀x y:(num → num). x ∈ P ∧ y ∈ P ⇒ «beside»(G, x).labels = «beside»(G, y).labels",
			By(
				isField,
				besideFromApartG,
				productFormat,
				At(simultaneous_restriction.SimultaneousRestrictionTargetFormat, K, ν, S, P, besideG, apartG)))

		// Summed over P beside the rear words.
		rearFormat := a.Have(
			"the basis tensors of the rear taps have one format",
			"∀x y:(num → num). «rearWord»(x).labels = «rearWord»(y).labels",
			Simp(Fwd(site_tensor.SiteWordDef)),
			Basic())
		rearOnP := a.Have(
			"the basis tensor of the rear taps of a member of P is a tensor on S",
			"∀e:(num → num). e ∈ P ⇒ site_tensor_on(field_ring(K), S, «rearWord»(e))",
			Derive(func(c *Argument) {
				e := c.FixAs[Fun[Nat, Nat]]("e")
				inP := c.Assume()
				c.Show(
					"as that of an assignment",
					By(assigned.At(e), inP, rearOn.At(e)))
			}))
		sumFormats := a.Have(
			"the two factors of the sum have one format over P",
			Statement{
				Binders:    "∀x y:(num → num).",
				Hypotheses: []string{"x ∈ P", "y ∈ P"},
				Conclusion: "«beside»(G, x).labels = «beside»(G, y).labels ∧ " +
					"«rearWord»(x).labels = «rearWord»(y).labels",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				y := c.FixAs[Fun[Nat, Nat]]("y")
				both := c.Assume()
				c.Show(
					"the grouped juxtapositions and the rear words at two members of P",
					By(besideFormat.At(x, y), both, rearFormat.At(x, y)))
			}))
		finiteP := a.Have(
			"the part is finite, the assignments being so",
			"finite(P)",
			By(
				cone_context.ConeAssignmentsFinite.Read(context),
				inAssignments,
				finite_set.FiniteSubset.At(P, a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)"))))
		whole := a.Have(
			"S holds itself",
			"S ⊆ S",
			BySets())
		summed := a.Have(
			"summed over P beside the rear words, the restriction passes to the sums",
			"simultaneous_restriction(K, ν, S, {0}, λi:num. «besideSum»(F), λi:num. «besideSum»(G))",
			By(
				isField,
				whole,
				finiteS,
				finiteP,
				nonempty,
				rearOnP,
				sumFormats,
				chained,
				At(simultaneous_restriction.SimultaneousRestrictionSum,
					K,
					ν,
					S,
					S,
					P,
					besideF,
					besideG,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«rearWord»"))))

		// The sums of the terms are those sums.
		sums := a.Have(
			"the sum of the terms of a tap is the sum of the grouped juxtapositions beside the rear words",
			"∀g:((num → num) → num). site_family_sum(field_ring(K), P, «term»(g)) = «besideSum»(g)",
			Derive(func(c *Argument) {
				g := c.FixAs[Fun[Fun[Nat, Nat], Nat]]("g")
				termEq := c.Have(
					"at a member of P the term is the grouped juxtaposition beside the rear word",
					"∀e:(num → num). e ∈ P ⇒ «term»(g, e) = site_product(field_ring(K), «beside»(g, e), «rearWord»(e))",
					Derive(func(l *Argument) {
						e := l.FixAs[Fun[Nat, Nat]]("e")
						inP := l.Assume()
						tapped := l.Conjuncts(
							split.At(g),
							"the grouped tapped body is the body beside the tap's word",
							"which restricts from the grouped body times the placed word",
							"and back")
						l.Show(
							"the grouped tapped body of the term",
							By(inP, tapped[0].At(e)))
					}))
				c.Show(
					"sums of families that agree on P",
					By(
						termEq,
						tensor_family.SiteFamilySumCongruence.At(
							R,
							P,
							c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»(g)"),
							c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
								"λe:(num → num). site_product(field_ring(K), «beside»(g, e), «rearWord»(e))"))))
			}))
		a.Show(
			"so the sum for the tap of F restricts from the sum for the tap of G",
			Simp(Fwd(sums)),
			By(summed))
	}),
})}

// ConeTapPartCoarser — at a level n of a context D and a radius r, for a value G that determines F
// where G is not 0, the functional at the sum, over the assignments with G ≠ 0, of the terms of the
// tensor with rear taps of the tap of F is at most the value of the tap of G at r plus the rear
// reference of D at r. On the sites of the legs, the tap, the origin and the rear points at r
// (cone_tap.ConeTapRearSites) that sum is an integral restriction of the same sum for the tap of G
// (ConeTapPartRelabel), itself one of the sum over all the assignments (ConeTapPartKept), and the
// functional falls along an integral restriction of nonzero tensors (tensor_functional.TensorFunctionalRestriction).
// The sum over all the assignments is the tensor with rear taps of the tap of G truncated at n
// (cone_value.ConeBackedTruncation), whose value is the functional there less the rear reference
// (cone_value.ConeBackedValueTruncation) and, n being a level of the tap (cone_tap.ConeTapLevel), at most the value of
// the tap at r (cone_value.ConeLevelValueBelowRear).
var ConeTapPartCoarser = coneTapPartCoarserThm{family.Add(registry.ProofEntry{
	Name: "ConeTapPartCoarser",
	Key:  "prop_2e7e5d6ca8a4d796",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀F G:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"b ∈ vec_plane",
			"cone_level(K, D, n)",
			"«kept» ≠ ∅",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ∧ G(x) = G(y) ∧ G(x) ≠ 0 ⇒ F(x) = F(y)",
		},
		Conclusion: "p(«part»(F, «kept»)) ≤ cone_rear_value(K, p, «tap», r) + cone_rear_reference(D, r)",
		Abbrev: Abbrev{
			// The assignments at which G is not 0, and the tap of G.
			{Name: "kept", Text: "{x:num → num | x ∈ cone_assignments(D) ∧ G(x) ≠ 0}"},
			{Name: "tap", Text: "cone_tap(K, D, G, b)"},
			// The rear words of the assignments at a site, a term of the tensor with rear taps of the tap
			// of g, and the sum of the terms over a part of the assignments.
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(D, r, y, d) | y | y ∈ cone_assignments(D)}"},
			{Name: "term", Text: "λg:((num → num) → num). λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), " +
				"            site_truncate(field_ring(K), n, cone_tap(K, D, g, b).body(x)), " +
				"            cone_tap(K, D, g, b).site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(D, r, x)))"},
			{Name: "part", Text: "λg:((num → num) → num). λP:set(num → num). " +
				"    site_family_sum(field_ring(K), P, «term»(g))"},
			// The sites of D at r and the tap's site.
			{Name: "sites", Text: "cone_sites(D, r) ∪ {b}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		D *Expr[ConeContext[A]],
		F, G *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		n *Expr[Nat],
		r *Expr[Real],
		functional, context, plane, level, nonempty, coarser Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
		kept := a.TermAs[Set[Fun[Nat, Nat]]]("«kept»")
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)")
		tap := a.TermAs[ConeContext[A]]("«tap»")
		partF := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«part»(F, «kept»)")
		wholeG := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«part»(G, cone_assignments(D))")

		// The field and its valuation, the sites, and the assignments kept.
		isField := a.Have(
			"the functional is one of tensors over a field",
			"field_on(K)",
			By(ultrametric_log_abs.LogAbsField.Read(valuation)))
		ring := field.RingOn.Read(isField)
		valuationOne := a.Have(
			"whose valuation is zero at one",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		onSites := a.Conjuncts(
			GroupPremises(context, plane, At(cone_tap.ConeTapRearSites, K, ν, D, b, r)),
			"the sites of the legs, the rear points at r, the origin and the tap's site are finitely many",
			"points of the plane",
			"the legs stand at them",
			"and so does the tap",
			"the origin is one of them",
			"and so are the rear points of every sector")
		finiteSites, sitesInPlane, legsOn, tapOn, rearOn :=
			onSites[0], onSites[1], onSites[2], onSites[3], onSites[5]
		keptIn := a.Have(
			"the assignments kept are assignments",
			"«kept» ⊆ cone_assignments(D)",
			BySets())
		determined := a.Have(
			"on them G determines F",
			"∀x y:(num → num). x ∈ «kept» ∧ y ∈ «kept» ∧ G(x) = G(y) ⇒ F(x) = F(y)",
			BySets(coarser))

		// The part for F restricts from the whole sum for G.
		relabeled := a.Have(
			"over the assignments kept, the sum for the tap of F restricts from the sum for the tap of G",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    «sites», "+
				"    {0}, "+
				"    λi:num. «part»(F, «kept»), "+
				"    λi:num. «part»(G, «kept»))",
			By(
				isField,
				valuationOne,
				context,
				level,
				finiteSites,
				legsOn,
				tapOn,
				rearOn,
				keptIn,
				nonempty,
				determined,
				At(ConeTapPartRelabel, K, ν, D, F, G, b, kept, sites, n, r)))
		keptPart := a.Have(
			"which restricts from the sum over all the assignments, told apart by the label of the tap",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    «sites», "+
				"    {0}, "+
				"    λi:num. «part»(G, «kept»), "+
				"    λi:num. «part»(G, cone_assignments(D)))",
			By(
				isField,
				valuationOne,
				context,
				plane,
				level,
				finiteSites,
				legsOn,
				tapOn,
				rearOn,
				nonempty,
				At(ConeTapPartKept, K, ν, D, G, b, sites, n, r)))
		restricted := a.Have(
			"so the part for F restricts from the whole sum for G",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    «sites», "+
				"    {0}, "+
				"    λi:num. «part»(F, «kept»), "+
				"    λi:num. «part»(G, cone_assignments(D)))",
			By(
				relabeled,
				keptPart,
				simultaneous_restriction.SimultaneousRestrictionCompose.At(
					K,
					ν,
					sites,
					a.TermAs[Set[Nat]]("{0}"),
					a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «part»(F, «kept»)"),
					a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «part»(G, «kept»)"),
					a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «part»(G, cone_assignments(D))"))))

		// Both are nonzero tensors on the sites, so the functional falls.
		counted := a.Conjuncts(
			cone_context.ConeAssignmentsFinite.Read(context),
			"the assignments are finitely many",
			"and at least one")
		keptFinite := a.Have(
			"so the assignments kept are finitely many",
			"finite(«kept»)",
			By(counted[0], keptIn, finite_set.FiniteSubset.At(kept, assignments)))
		whole := a.Have(
			"the assignments are a part of themselves",
			"cone_assignments(D) ⊆ cone_assignments(D)",
			BySets())
		ofF := a.Conjuncts(
			GroupPremises(
				isField,
				context,
				plane,
				level,
				finiteSites,
				legsOn,
				tapOn,
				rearOn,
				keptIn,
				nonempty,
				At(cone_tap.ConeTapPartOn, K, ν, D, F, b, kept, sites, n, r)),
			"the terms of the tap of F are tensors on the sites",
			"of one format",
			"and their sum over the assignments kept is not zero")
		ofG := a.Conjuncts(
			GroupPremises(
				isField,
				context,
				plane,
				level,
				finiteSites,
				legsOn,
				tapOn,
				rearOn,
				whole,
				counted[1],
				At(cone_tap.ConeTapPartOn, K, ν, D, G, b, assignments, sites, n, r)),
			"the terms of the tap of G are tensors on the sites",
			"of one format",
			"and their sum over the assignments is not zero")
		keptTerms := a.Have(
			"the terms of the tap of F at the assignments kept are tensors on the sites",
			"∀x:(num → num). x ∈ «kept» ⇒ site_tensor_on(field_ring(K), «sites», «term»(F, x))",
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				inKept := c.Assume()
				assigned := c.Have(
					"x is an assignment",
					"x ∈ cone_assignments(D)",
					BySets(inKept))
				c.Show(
					"the term of an assignment",
					By(ofF[0].At(x), assigned))
			}))
		partOn := a.Have(
			"so their sum, the part for F, is a tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», «part»(F, «kept»))",
			By(
				keptFinite,
				nonempty,
				keptTerms,
				tensor_family.SiteFamilySumOn.Read(ring).At(
					sites,
					kept,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»(F)"))))
		wholeOn := a.Have(
			"and so is the whole sum for G",
			"site_tensor_on(field_ring(K), «sites», «part»(G, cone_assignments(D)))",
			By(
				counted[0],
				counted[1],
				ofG[0],
				tensor_family.SiteFamilySumOn.Read(ring).At(
					sites,
					assignments,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»(G)"))))
		sitesNonempty := a.Have(
			"the sites, the tap's among them, are at least one",
			"«sites» ≠ ∅",
			BySets(context, cone_value.ConeSitesFinite.At(K, ν, D, r)))
		compared := a.Have(
			"the functional falls along the restriction",
			"p(«part»(F, «kept»)) ≤ p(«part»(G, cone_assignments(D)))",
			By(
				sitesInPlane,
				sitesNonempty,
				partOn,
				ofF[2],
				wholeOn,
				ofG[2],
				restricted,
				tensor_functional.TensorFunctionalRestriction.Read(functional).At(sites, partF, wholeG)))

		// The whole sum is the tensor with rear taps of the tap of G at the level n, worth at most the tap.
		tapReads := a.Conjuncts(
			a.Have(
				"the tap of G has the assignments, the rear words and the rear reference of D",
				"cone_assignments(«tap») = cone_assignments(D) ∧ "+
					"cone_rear_word(«tap», r) = cone_rear_word(D, r) ∧ "+
					"cone_rear_reference(«tap», r) = cone_rear_reference(D, r)",
				By(At(cone_tap.ConeTapFields, K, D, G, b))),
			"the tap has the assignments of D",
			"its rear words",
			"and its rear reference")
		backed := a.Have(
			"so the whole sum for G is the tensor with rear taps of the tap of G truncated at n",
			"cone_backed(K, cone_truncate(K, n, «tap»), r) = «part»(G, cone_assignments(D))",
			By(tapReads[0], tapReads[1], cone_value.ConeBackedTruncation.At(K, tap, n, r)))
		tapContext := a.Have(
			"the context with one more tap is a context",
			"cone_context_on(K, ν, «tap»)",
			By(isField, context, plane, At(cone_tap.ConeTapStructure, K, ν, D, G, b)))
		tapLevel := a.Have(
			"of which n is a level",
			"cone_level(K, «tap», n)",
			By(isField, context, level, At(cone_tap.ConeTapLevel, K, ν, D, G, b, n)))
		tapTerms := a.Unfolded(tapLevel, cone_context.ConeLevelDef)
		tapNonzero := a.Have(
			"so its truncated bodies are not zero",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«tap»)"},
				Conclusion: "site_nonzero(field_ring(K), site_truncate(field_ring(K), n, «tap».body(x)))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				inTap := c.Assume()
				c.Show(
					"a truncated body of the level",
					By(tapTerms.At(x), inTap))
			}))
		below := a.Have(
			"and the value of the tap truncated at n is at most the value of the tap at r",
			"cone_backed_value(K, p, cone_truncate(K, n, «tap»), r) ≤ cone_rear_value(K, p, «tap», r)",
			By(functional, tapContext, tapNonzero, At(cone_value.ConeLevelValueBelowRear, K, ν, p, tap, n, r)))
		a.Show(
			"the functional at the whole sum is the truncated tap's "+
				"value plus the rear reference of the tap, which is D's",
			ByArith(
				compared,
				backed,
				below,
				tapReads[2],
				cone_value.ConeBackedValueTruncation.At(K, p, tap, n, r)))
	}),
})}

// ConeTapPartBound — the part of the tensor with rear taps of a tapped context that keeps a
// nonempty set P of assignments, at a level and radii s ≤ r, is worth at most the rear reference
// at r, the value of the untapped context at s with its rear reference, and the width of the
// origin with the tap's site times log card(P), less r, the distance of the origin from the foot
// (0, -r), times log(1/σ), σ the share of P among the assignments. Share the letters of P at the
// sites Z(i) of each variable i — the origin, the foot and the rear points of its sector at s and
// at r — and the tap's value at the origin and b, by the word W that packs, at a site, the
// letters placed there beside the value: W tells two assignments apart exactly as those letters
// and that value do (index_placement.PackedLetters, site_tensor.LabelPairInjective). The part is
// then worth at most the tensor sharing the letters plus the untapped tensor at s
// (ConePartLettersBound), the latter at most the value at s with its rear reference
// (cone_value.ConeLevelValueBelowRear); the tensor sharing the letters is bounded by numbered_words.SharedLettersPartBound
// with the origin and the foot for the two common points, where the widths of the Z(i) are those
// of the rear reference at r (plane_sector.SectorRearFootWidth) and the logs of the alphabets' sizes add up to
// the log of the number of assignments (cone_copies.ConeAssignmentsLogCard).
var ConeTapPartBound = coneTapPartBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapPartBound",
	Key:  "prop_db10aff7e588cb3a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀g:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀P:set(num → num). " +
			"∀n:num. " +
			"∀r s:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"b ∈ vec_plane",
			"cone_level(K, D, n)",
			"&0 < s",
			"s ≤ r",
			"P ⊆ cone_assignments(D)",
			"P ≠ ∅",
		},
		Conclusion: "p(«part») ≤ " +
			"cone_rear_reference(D, r) + " +
			"cone_rear_value(K, p, D, s) + " +
			"cone_rear_reference(D, s) + " +
			"plane_width({λk:num. &0, b}) * log(&card(P)) - " +
			"r * (log(&card(cone_assignments(D))) - log(&card(P)))",
		Abbrev: Abbrev{
			{Name: "part", Text: "site_family_sum(field_ring(K), " +
				"    P, " +
				"    λx:(num → num). " +
				"        site_product(field_ring(K), " +
				"            site_group(field_ring(K), " +
				"                site_truncate(field_ring(K), n, cone_tap(K, D, g, b).body(x)), " +
				"                cone_tap(K, D, g, b).site), " +
				"            site_word(field_ring(K), " +
				"                λd:(num → real). {cone_rear_word(D, r, y, d) | y | y ∈ cone_assignments(D)}, " +
				"                cone_rear_word(D, r, x))))"},
			// Where the letter of the variable i is shared.
			{Name: "shareSites", Text: "λi:num. " +
				"    {λk:num. &0, depth_site(-r)} ∪ " +
				"    sector_rear_points(D.sector(i), s) ∪ " +
				"    sector_rear_points(D.sector(i), r)"},
			// All the sites where a letter or the tap's value is shared.
			{Name: "allSites", Text: "{b} ∪ {depth_site(-r)} ∪ cone_rear_sites(D, s) ∪ cone_rear_sites(D, r)"},
			// The word of an assignment: at one of those sites the letters placed there, packed, beside the
			// tap's value where the site is the origin or b.
			{Name: "letterWord", Text: "λx:(num → num). λd:(num → real). " +
				"    COND(d ∈ «allSites», " +
				"        label_pair(label_pack(λi:num. " +
				"                    COND(i < D.arity ∧ d ∈ «shareSites»(i), number_label(x(i)), λk:num. 0)), " +
				"            COND(d ∈ {λk:num. &0, b}, number_label(g(x)), λk:num. 0)), " +
				"        λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		D *Expr[ConeContext[A]],
		g *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		P *Expr[Set[Fun[Nat, Nat]]],
		n *Expr[Nat],
		r, s *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		inPlane, level, positive, below, inAssignments, nonempty Fact,
	) {
		origin := a.TermAs[Fun[Nat, Real]]("λk:num. &0")
		foot := a.TermAs[Fun[Nat, Real]]("depth_site(-r)")
		plane := a.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
		atB := a.TermAs[Set[Fun[Nat, Real]]]("{b}")
		atFoot := a.TermAs[Set[Fun[Nat, Real]]]("{depth_site(-r)}")
		rearS := a.TermAs[Set[Fun[Nat, Real]]]("cone_rear_sites(D, s)")
		rearR := a.TermAs[Set[Fun[Nat, Real]]]("cone_rear_sites(D, r)")
		Z := a.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("«shareSites»")
		Y := a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0, b}")
		J := a.TermAs[Set[Fun[Nat, Real]]]("«allSites»")
		W := a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«letterWord»")
		rearSites := a.Have(
			"the origin with the rear points of the sectors, at "+
				"s and at r, are finitely many points of the plane",
			"finite(cone_rear_sites(D, s)) ∧ "+
				"cone_rear_sites(D, s) ⊆ vec_plane ∧ "+
				"finite(cone_rear_sites(D, r)) ∧ "+
				"cone_rear_sites(D, r) ⊆ vec_plane",
			By(cone_value.ConeRearSites.At(D, s), cone_value.ConeRearSites.At(D, r)))
		finiteJ := a.Have(
			"so J, which adds b and the foot, is finite",
			"finite(«allSites»)",
			By(
				rearSites,
				finite_set.FiniteSing.At(b),
				finite_set.FiniteSing.At(foot),
				finite_set.FiniteUnion.At(atB, atFoot),
				finite_set.FiniteUnion.At(a.TermAs[Set[Fun[Nat, Real]]]("{b} ∪ {depth_site(-r)}"), rearS),
				finite_set.FiniteUnion.At(
					a.TermAs[Set[Fun[Nat, Real]]]("{b} ∪ {depth_site(-r)} ∪ cone_rear_sites(D, s)"), rearR)))
		planeJ := a.Have(
			"and lies in the plane",
			"«allSites» ⊆ vec_plane",
			By(
				rearSites,
				inPlane,
				At(plane_sector.DepthSiteInPlane, a.TermAs[Real]("-r")),
				set_order.SingSubset.At(plane, b),
				set_order.SingSubset.At(plane, foot),
				set_order.UnionSubset.At(atB, atFoot, plane),
				set_order.UnionSubset.At(a.TermAs[Set[Fun[Nat, Real]]]("{b} ∪ {depth_site(-r)}"), rearS, plane),
				set_order.UnionSubset.At(
					a.TermAs[Set[Fun[Nat, Real]]]("{b} ∪ {depth_site(-r)} ∪ cone_rear_sites(D, s)"), rearR, plane)))
		sectors := a.Have(
			"for each variable Z lies in J and holds the rear points "+
				"of its sector at s and at r, the origin and the foot",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < D.arity"},
				Conclusion: "«shareSites»(i) ⊆ «allSites» ∧ " +
					"sector_rear_points(D.sector(i), s) ⊆ «shareSites»(i) ∧ " +
					"sector_rear_points(D.sector(i), r) ⊆ «shareSites»(i) ∧ " +
					"(λk:num. &0) ∈ «shareSites»(i) ∧ " +
					"depth_site(-r) ∈ «shareSites»(i)",
			},
			Simp(Fwd(cone_value.ConeRearSitesDef)),
			BySets())
		tapSites := a.Have(
			"the origin and b lie in J, and so does the foot",
			"{λk:num. &0, b} ⊆ «allSites» ∧ "+
				"b ∈ {λk:num. &0, b} ∧ "+
				"(λk:num. &0) ∈ {λk:num. &0, b} ∧ "+
				"(λk:num. &0) ∈ «allSites» ∧ "+
				"depth_site(-r) ∈ «allSites»",
			Simp(Fwd(cone_value.ConeRearSitesDef)),
			BySets())
		trivial := a.Have(
			"off J the word of an assignment carries the trivial label",
			"∀x:(num → num). ∀d:(num → real). x ∈ P ∧ d ∉ «allSites» ⇒ «letterWord»(x, d) = λk:num. 0",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				c.FixAs[Fun[Nat, Real]]("d")
				outside := c.Assume()
				c.Show(
					"W is defined so",
					By(outside))
			}))
		separates := a.Have(
			"at a site of J the words of two assignments agree exactly "+
				"where the letters placed there and the value placed there do",
			Statement{
				Binders: "∀x y:(num → num). ∀d:(num → real).",
				Hypotheses: []string{
					"x ∈ P",
					"y ∈ P",
					"d ∈ «allSites»",
				},
				Conclusion: "«letterWord»(x, d) = «letterWord»(y, d) ⇔ " +
					"(∀i:num. i < D.arity ∧ d ∈ «shareSites»(i) ⇒ x(i) = y(i)) ∧ (d ∈ {λk:num. &0, b} ⇒ g(x) = g(y))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				y := c.FixAs[Fun[Nat, Nat]]("y")
				c.FixAs[Fun[Nat, Real]]("d")
				inJ := c.Assume()
				values := c.Have(
					"the labels of the value agree exactly where the "+
						"site is none of the origin and b or the values agree",
					"COND(d ∈ {λk:num. &0, b}, number_label(g(x)), λk:num. 0) = "+
						"COND(d ∈ {λk:num. &0, b}, number_label(g(y)), λk:num. 0) ⇔ "+
						"(d ∈ {λk:num. &0, b} ⇒ g(x) = g(y))",
					By(At(site_tensor.NumberLabelInjective, c.TermAs[Nat]("g(x)"), c.TermAs[Nat]("g(y)"))))
				c.Show(
					"packed letters agree exactly where the letters do, and a pair of labels where both halves do",
					By(
						inJ,
						values,
						index_placement.PackedLetters.At(
							c.TermAs[Fun[Nat, Bool]]("λi:num. i < D.arity ∧ d ∈ «shareSites»(i)"), x, y),
						site_tensor.LabelPairInjective.At(
							c.TermAs[Fun[Nat, Nat]](
								"label_pack(λi:num. COND(i < D.arity ∧ d ∈ «shareSites»(i), number_label(x(i)), λk:num. 0))"),
							c.TermAs[Fun[Nat, Nat]]("COND(d ∈ {λk:num. &0, b}, number_label(g(x)), λk:num. 0)"),
							c.TermAs[Fun[Nat, Nat]](
								"label_pack(λi:num. COND(i < D.arity ∧ d ∈ «shareSites»(i), number_label(y(i)), λk:num. 0))"),
							c.TermAs[Fun[Nat, Nat]]("COND(d ∈ {λk:num. &0, b}, number_label(g(y)), λk:num. 0)"))))
			}))
		partBound := a.Have(
			"the part is worth at most the tensor sharing the letters of P plus the untapped tensor at s",
			"p(«part») ≤ "+
				"p(site_indicator(field_ring(K), P, «letterWord»)) + p(cone_backed(K, cone_truncate(K, n, D), s))",
			By(
				functional,
				context,
				level,
				positive,
				inAssignments,
				nonempty,
				finiteJ,
				planeJ,
				sectors,
				tapSites,
				trivial,
				separates,
				At(ConePartLettersBound, K, ν, p, D, g, b, P, W, Z, Y, J, n, r, s)))
		alphabets := a.Have(
			"each variable has a finite nonempty alphabet, and Z of it lies in J with the origin and the foot",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < D.arity"},
				Conclusion: "finite(D.alphabet(i)) ∧ " +
					"D.alphabet(i) ≠ ∅ ∧ " +
					"«shareSites»(i) ⊆ «allSites» ∧ " +
					"(λk:num. &0) ∈ «shareSites»(i) ∧ " +
					"depth_site(-r) ∈ «shareSites»(i)",
			},
			By(sectors, cone_context.ConeAlphabets.Read(context)))
		choices := a.Have(
			"the assignments of P are choices of letters of the alphabets",
			"P ⊆ indexed_functions({i:num | i < D.arity}, λi:num. 0, D.alphabet)",
			Simp(Rev(cone_context.ConeAssignmentsDef)),
			By(inAssignments))
		lettersBound := a.Have(
			"the letters cost their widths at the Z(i) and the value its width at "+
				"the origin and b, less the share of P across the origin and the foot",
			"p(site_indicator(field_ring(K), P, «letterWord»)) ≤ "+
				"(Σ_{i<D.arity} plane_width(«shareSites»(i)) * log(&card(D.alphabet(i)))) + "+
				"plane_width({λk:num. &0, b}) * log(&card(P)) - "+
				"plane_width({λk:num. &0, depth_site(-r)}) * "+
				"((Σ_{i<D.arity} log(&card(D.alphabet(i)))) - log(&card(P)))",
			By(
				functional,
				finiteJ,
				planeJ,
				tapSites,
				alphabets,
				choices,
				nonempty,
				trivial,
				separates,
				At(
					numbered_words.SharedLettersPartBound,
					K,
					ν,
					p,
					a.TermAs[Nat]("D.arity"),
					a.TermAs[Fun[Nat, Set[Nat]]]("D.alphabet"),
					Z,
					Y,
					g,
					P,
					W,
					J,
					origin,
					foot)))
		termwise := a.Have(
			"the foot and the rear points at s add no width to the origin with the rear points at r",
			"∀i:num. "+
				"    plane_width(«shareSites»(i)) * log(&card(D.alphabet(i))) = "+
				"    log(&card(D.alphabet(i))) * plane_width({λk:num. &0} ∪ sector_rear_points(D.sector(i), r))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				c.Show(
					"the two widths agree",
					ByArith(
						below,
						positive,
						At(plane_sector.SectorRearFootWidth, c.TermAs[Prod[Real, Real]]("D.sector(i)"), r, s)))
			}))
		reference := a.Have(
			"so the widths of the Z(i) times the logs of the "+
				"alphabets' sizes add up to the rear reference at r",
			"(Σ_{i<D.arity} plane_width(«shareSites»(i)) * log(&card(D.alphabet(i)))) = "+
				"cone_rear_reference(D, r)",
			By(termwise, cone_value.ConeRearReferenceDef))
		terms := a.Have(
			"at the level n every truncated term of D is nonzero",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(D)"},
				Conclusion: "site_nonzero(field_ring(K), site_truncate(field_ring(K), n, D.body(x)))",
			},
			By(level, cone_context.ConeLevelDef))
		untapped := a.Have(
			"the untapped tensor at s is worth the value of the level there plus "+
				"the rear reference, at most the value of D at s plus the rear reference",
			"p(cone_backed(K, cone_truncate(K, n, D), s)) ≤ "+
				"cone_rear_value(K, p, D, s) + cone_rear_reference(D, s)",
			ByArith(
				functional,
				context,
				terms,
				cone_value.ConeBackedValueTruncation.At(K, p, D, n, s),
				At(cone_value.ConeLevelValueBelowRear, K, ν, p, D, n, s)))
		logs := a.Have(
			"the logs of the alphabets' sizes add up to the log of the number of assignments",
			"log(&card(cone_assignments(D))) = Σ_{i<D.arity} log(&card(D.alphabet(i)))",
			By(alphabets, At(cone_copies.ConeAssignmentsLogCard, D)))
		a.Show(
			"the three bounds add up, the origin and the foot being r apart",
			ByArith(
				reference,
				untapped,
				partBound,
				lettersBound,
				logs,
				positive,
				below,
				At(plane_sector.PlaneFootWidth, r)))
	}),
})}

// ConeTapSplitBound — at a level n of a context D, on a finite set S of sites of the plane that
// holds the sites of the legs, the tap's site b and the rear points of the sectors at r,
// split the assignments into two nonempty classes P and Q: the functional at the sum over all the
// assignments of the terms of the tensor with rear taps of the tap of g is at most the larger of
// its values at the sums over P and over Q, plus the width of S times log 2. The terms are tensors
// on S of one format (cone_tap.ConeTapPartOn), so the sum over a nonempty class is a nonzero tensor on S of
// that format (tensor_family.SiteFamilySumOn, SiteFamilySumLabels) and the sum over the assignments
// is the sum of the two (tensor_family.SiteFamilySumDisjointUnion), nonzero too: the bound is that
// of a sum of two tensors of one format (tensor_functional.FunctionalSumBound).
var ConeTapSplitBound = coneTapSplitBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapSplitBound",
	Key:  "prop_109d28dbef3f4f3b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀g:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀P Q:set(num → num). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"b ∈ vec_plane",
			"cone_level(K, D, n)",
			"finite(S)",
			"S ⊆ vec_plane",
			"∀j:num. j < D.legs ⇒ D.site(j) ∈ S",
			"b ∈ S",
			"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ S",
			"P ≠ ∅",
			"Q ≠ ∅",
			"disjoint(P, Q)",
			"P ∪ Q = cone_assignments(D)",
		},
		Conclusion: "p(«part»(cone_assignments(D))) ≤ " +
			"max(p(«part»(P)), p(«part»(Q))) + plane_width(S) * log(&2)",
		Abbrev: Abbrev{
			// The rear words of the assignments at a site, a term of the tensor with rear taps of the tap
			// of g, and the sum of the terms over a class of assignments.
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(D, r, y, d) | y | y ∈ cone_assignments(D)}"},
			{Name: "term", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), " +
				"            site_truncate(field_ring(K), n, cone_tap(K, D, g, b).body(x)), " +
				"            cone_tap(K, D, g, b).site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(D, r, x)))"},
			{Name: "part", Text: "λC:set(num → num). site_family_sum(field_ring(K), C, «term»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		D *Expr[ConeContext[A]],
		g *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		P, Q *Expr[Set[Fun[Nat, Nat]]],
		S *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		r *Expr[Real],
		functional, context, plane, level, finiteS, inPlane, legsIn, tapIn, rearIn, nonemptyP, nonemptyQ, apart, union Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(K)")
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)")
		term := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«term»")
		isField := a.Have(
			"the functional is one of tensors over a field",
			"field_on(K)",
			By(ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))))
		ring := field.RingOn.Read(isField)

		// The terms, and their sum over a nonempty class of assignments.
		counted := a.Conjuncts(
			cone_context.ConeAssignmentsFinite.Read(context),
			"the assignments are finitely many",
			"and at least one")
		whole := a.Have(
			"the assignments are a part of themselves",
			"cone_assignments(D) ⊆ cone_assignments(D)",
			BySets())
		terms := a.Conjuncts(
			GroupPremises(
				isField,
				context,
				plane,
				level,
				finiteS,
				legsIn,
				tapIn,
				rearIn,
				whole,
				counted[1],
				At(cone_tap.ConeTapPartOn, K, ν, D, g, b, assignments, S, n, r)),
			"the terms are tensors on S",
			"of one format",
			"and their sum over the assignments is not zero")
		classSum := a.Have(
			"the sum over a nonempty class of assignments is "+
				"a nonzero tensor on S with the labels of the terms",
			Statement{
				Binders:    "∀C:set(num → num). ∀e:(num → num).",
				Hypotheses: []string{"C ⊆ cone_assignments(D)", "e ∈ C"},
				Conclusion: "site_tensor_on(field_ring(K), S, «part»(C)) ∧ " +
					"site_nonzero(field_ring(K), «part»(C)) ∧ " +
					"«part»(C).labels = «term»(e).labels",
			},
			Derive(func(c *Argument) {
				C := c.FixAs[Set[Fun[Nat, Nat]]]("C")
				e := c.FixAs[Fun[Nat, Nat]]("e")
				given := c.Conjuncts(
					c.Assume(),
					"C is a class of assignments",
					"that holds e")
				inhabited := c.Have(
					"C is not empty",
					"C ≠ ∅",
					BySets(given[1]))
				finiteC := c.Have(
					"and finite, the assignments being so",
					"finite(C)",
					By(counted[0], given[0], finite_set.FiniteSubset.At(C, assignments)))
				assigned := c.Have(
					"a member of C is an assignment",
					"∀x:(num → num). x ∈ C ⇒ x ∈ cone_assignments(D)",
					BySets(given[0]))
				termsOn := c.Have(
					"the terms of C are tensors on S",
					"∀x:(num → num). x ∈ C ⇒ site_tensor_on(field_ring(K), S, «term»(x))",
					Derive(func(l *Argument) {
						x := l.FixAs[Fun[Nat, Nat]]("x")
						inC := l.Assume()
						l.Show(
							"the term of an assignment",
							By(assigned.At(x), inC, terms[0].At(x)))
					}))
				termLabels := c.Have(
					"with the labels of the term of e",
					"∀x:(num → num). x ∈ C ⇒ «term»(x).labels = «term»(e).labels",
					Derive(func(l *Argument) {
						x := l.FixAs[Fun[Nat, Nat]]("x")
						inC := l.Assume()
						l.Show(
							"the terms of two assignments",
							By(assigned.At(x), inC, assigned.At(e), given[1], terms[1].At(x, e)))
					}))
				c.Show(
					"a finite nonempty sum of tensors on S of one format, not zero by the taps",
					By(
						finiteC,
						inhabited,
						termsOn,
						termLabels,
						given[1],
						isField,
						context,
						plane,
						level,
						finiteS,
						legsIn,
						tapIn,
						rearIn,
						given[0],
						tensor_family.SiteFamilySumOn.Read(ring).At(S, C, term),
						At(cone_tap.ConeTapPartOn, K, ν, D, g, b, C, S, n, r),
						tensor_family.SiteFamilySumLabels.At(R, C, term, e)))
			}))

		// The two classes.
		inP := a.Have(
			"P is a class of assignments",
			"P ⊆ cone_assignments(D)",
			BySets(union))
		inQ := a.Have(
			"and so is Q",
			"Q ⊆ cone_assignments(D)",
			BySets(union))
		u, inU := a.ObtainAs[Fun[Nat, Nat]](
			"a member u of P",
			"∃u:(num → num). u ∈ P",
			BySets(nonemptyP),
			Named("u"))
		v, inV := a.ObtainAs[Fun[Nat, Nat]](
			"a member v of Q",
			"∃v:(num → num). v ∈ Q",
			BySets(nonemptyQ),
			Named("v"))
		ofP := a.Conjuncts(
			GroupPremises(inP, inU, classSum.At(P, u)),
			"the sum over P is a tensor on S",
			"not zero",
			"with the labels of the term of u")
		ofQ := a.Conjuncts(
			GroupPremises(inQ, inV, classSum.At(Q, v)),
			"the sum over Q is a tensor on S",
			"not zero",
			"with the labels of the term of v")
		members := a.Have(
			"u and v are assignments",
			"u ∈ cone_assignments(D) ∧ v ∈ cone_assignments(D)",
			BySets(inU, inV, inP, inQ))
		sameFormat := a.Have(
			"so the two sums have one format",
			"«part»(P).labels = «part»(Q).labels",
			By(ofP[2], ofQ[2], terms[1].At(u, v), members))

		// The sum over the assignments is the sum of the two.
		finiteParts := a.Have(
			"the two classes, whose union is finite, are finite",
			"finite(P) ∧ finite(Q)",
			By(Normalized, counted[0], union, finite_set.FiniteUnion.At(P, Q)))
		unionLabels := a.Have(
			"the terms of the two classes have one format",
			"∀d e:(num → num). d ∈ P ∪ Q ∧ e ∈ P ∪ Q ⇒ «term»(d).labels = «term»(e).labels",
			union.Rw(),
			By(terms[1]))
		unionCoeffs := a.Have(
			"and coefficients in the field",
			Statement{
				Binders:    "∀d:(num → num).",
				Hypotheses: []string{"d ∈ P ∪ Q"},
				Conclusion: "∀y:((num → real) → num → num). «term»(d).coeff(y) ∈ field_ring(K).carrier",
			},
			union.Rw(),
			Derive(func(c *Argument) {
				d := c.FixAs[Fun[Nat, Nat]]("d")
				assigned := c.Assume()
				y := c.FixAs[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]("y")
				c.Show(
					"a coefficient of a tensor on S",
					By(
						terms[0].At(d),
						assigned,
						site_tensor.OnCoeffIn.Read(ring).At(S, c.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«term»(d)"), y)))
			}))
		split := a.Have(
			"so the sum over the assignments is the sum of the sums over P and over Q",
			"«part»(cone_assignments(D)) = site_sum(field_ring(K), «part»(P), «part»(Q))",
			By(
				union,
				finiteParts,
				nonemptyP,
				apart,
				unionLabels,
				unionCoeffs,
				At(Read(tensor_family.SiteFamilySumDisjointUnion, ring), P, Q, term)))
		sumNonzero := a.Have(
			"which is therefore not zero",
			"site_nonzero(field_ring(K), site_sum(field_ring(K), «part»(P), «part»(Q)))",
			By(terms[2], split))

		// The functional at a sum of two nonzero tensors of one format.
		sitesNonempty := a.Have(
			"the sites are at least one",
			"S ≠ ∅",
			BySets(tapIn))
		bound := a.Have(
			"the functional at the sum of the two is at most the "+
				"larger of its values plus the width of S times log 2",
			"p(site_sum(field_ring(K), «part»(P), «part»(Q))) ≤ "+
				"max(p(«part»(P)), p(«part»(Q))) + plane_width(S) * log(&2)",
			By(
				functional,
				inPlane,
				sitesNonempty,
				ofP[0],
				ofP[1],
				ofQ[0],
				ofQ[1],
				sameFormat,
				sumNonzero,
				At(tensor_functional.FunctionalSumBound,
					K,
					ν,
					p,
					S,
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«part»(P)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«part»(Q)"))))
		a.Show(
			"and that sum is the sum over the assignments",
			By(bound, split))
	}),
})}

// ConeTapRefineBound — at a level n of a context D and radii s ≤ r, on a finite set S of sites of
// the plane that holds the sites of the legs, the tap's site b and the rear points of
// the sectors at r, the value of the tap of F truncated at n is at most the value at r of the tap
// of a value G that determines F where G is not 0, or at most the bound of the assignments with
// G = 0, either way up to the width of S times log 2. The tensor with rear taps of the truncated
// tap is the sum over the assignments of its terms (cone_value.ConeBackedTruncation), and its value the
// functional there less the rear reference of D (cone_value.ConeBackedValueTruncation). The sum over the
// assignments with G ≠ 0 is worth at most the tap of G (ConeTapPartCoarser) and the sum over those
// with G = 0 at most the bound of their shared letters (ConeTapPartBound). Where one class is empty
// the sum is the other part; where both are inhabited the functional at the sum is at most the
// larger of its values at the two parts plus the width of S times log 2 (ConeTapSplitBound).
var ConeTapRefineBound = coneTapRefineBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeTapRefineBound",
	Key:  "prop_d315485d0307de42",
	Reading: "At a level and radii s ≤ r, a tap of F is worth at most the tap of a value G " +
		"that determines F where G is not 0, or at most a bound that falls by r·log(1/σ), σ the " +
		"share of the assignments with G = 0; either way up to the width of the sites times log 2.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀F G:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀r s:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"b ∈ vec_plane",
			"cone_level(K, D, n)",
			"&0 < s",
			"s ≤ r",
			"finite(S)",
			"S ⊆ vec_plane",
			"∀j:num. j < D.legs ⇒ D.site(j) ∈ S",
			"b ∈ S",
			"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ S",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ∧ G(x) = G(y) ∧ G(x) ≠ 0 ⇒ F(x) = F(y)",
		},
		Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, cone_tap(K, D, F, b)), r) ≤ " +
			"cone_rear_value(K, p, cone_tap(K, D, G, b), r) + plane_width(S) * log(&2) ∨ " +
			"«rare» ≠ ∅ ∧ " +
			"cone_backed_value(K, p, cone_truncate(K, n, cone_tap(K, D, F, b)), r) ≤ " +
			"cone_rear_value(K, p, D, s) + " +
			"cone_rear_reference(D, s) + " +
			"plane_width({λk:num. &0, b}) * log(&card(«rare»)) - " +
			"r * (log(&card(cone_assignments(D))) - log(&card(«rare»))) + " +
			"plane_width(S) * log(&2)",
		Abbrev: Abbrev{
			{Name: "rare", Text: "{x:num → num | x ∈ cone_assignments(D) ∧ G(x) = 0}"},
			// The assignments at which G is not 0.
			{Name: "kept", Text: "{x:num → num | x ∈ cone_assignments(D) ∧ G(x) ≠ 0}"},
			// The rear words of the assignments at a site, a term of the tensor with rear taps of the tap
			// of F, and the sum of the terms over a class of assignments.
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(D, r, y, d) | y | y ∈ cone_assignments(D)}"},
			{Name: "term", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), " +
				"            site_truncate(field_ring(K), n, cone_tap(K, D, F, b).body(x)), " +
				"            cone_tap(K, D, F, b).site), " +
				"        site_word(field_ring(K), «word», cone_rear_word(D, r, x)))"},
			{Name: "part", Text: "λC:set(num → num). site_family_sum(field_ring(K), C, «term»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		D *Expr[ConeContext[A]],
		F, G *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		S *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		r, s *Expr[Real],
		functional, context, plane, level, positive, below, finiteS, inPlane, legsIn, tapIn, rearIn, finer Fact,
	) {
		tap := a.TermAs[ConeContext[A]]("cone_tap(K, D, F, b)")
		kept := a.TermAs[Set[Fun[Nat, Nat]]]("«kept»")
		rare := a.TermAs[Set[Fun[Nat, Nat]]]("«rare»")

		// The value of the truncated tap of F, through the sum of its terms.
		tapReads := a.Conjuncts(
			a.Have(
				"the tap of F has the assignments, the rear words and the rear reference of D",
				"cone_assignments(cone_tap(K, D, F, b)) = cone_assignments(D) ∧ "+
					"cone_rear_word(cone_tap(K, D, F, b), r) = cone_rear_word(D, r) ∧ "+
					"cone_rear_reference(cone_tap(K, D, F, b), r) = cone_rear_reference(D, r)",
				By(At(cone_tap.ConeTapFields, K, D, F, b))),
			"the tap has the assignments of D",
			"its rear words",
			"and its rear reference")
		backed := a.Have(
			"so the tensor with rear taps of the tap of F truncated "+
				"at n is the sum of the terms over the assignments",
			"cone_backed(K, cone_truncate(K, n, cone_tap(K, D, F, b)), r) = «part»(cone_assignments(D))",
			By(tapReads[0], tapReads[1], cone_value.ConeBackedTruncation.At(K, tap, n, r)))
		value := a.Have(
			"and its value is the functional at that sum less the rear reference of D",
			"cone_backed_value(K, p, cone_truncate(K, n, cone_tap(K, D, F, b)), r) = "+
				"p(«part»(cone_assignments(D))) - cone_rear_reference(D, r)",
			By(backed, tapReads[2], cone_value.ConeBackedValueTruncation.At(K, p, tap, n, r)))
		sitesNonempty := a.Have(
			"the sites are at least one",
			"S ≠ ∅",
			BySets(tapIn))
		widthNonneg := a.Have(
			"so the width of S times log 2 is not negative",
			"&0 ≤ plane_width(S) * log(&2)",
			ByArith(
				functional,
				finiteS,
				inPlane,
				sitesNonempty,
				tensor_functional.PlaneWidthNonneg.At(K, ν, p, S),
				real_exp_log.LogNonneg.At(a.TermAs[Real]("&2"))))

		// G is nowhere 0: the sum is the part where G is not 0.
		some := a.Unless(
			a.TermAs[Bool]("«rare» = ∅"),
			"with G nowhere 0 the sum runs over the assignments with G ≠ 0, worth at most the tap of G",
			Given(func(c *Argument, none Fact) {
				all := c.Have(
					"every assignment has G ≠ 0",
					"«kept» = cone_assignments(D)",
					BySets(none))
				inhabited := c.Have(
					"and there is one",
					"«kept» ≠ ∅",
					BySets(all, cone_context.ConeAssignmentsFinite.Read(context)))
				coarse := c.Have(
					"the sum over the assignments with G ≠ 0 is worth at most the tap of G",
					"p(«part»(«kept»)) ≤ cone_rear_value(K, p, cone_tap(K, D, G, b), r) + cone_rear_reference(D, r)",
					By(
						functional,
						context,
						plane,
						level,
						inhabited,
						finer,
						At(ConeTapPartCoarser, K, ν, p, D, F, G, b, n, r)))
				c.Show(
					"the first bound, the rear reference of D cancelling",
					ByArith(value, all, coarse, widthNonneg))
			}))

		// G is 0 somewhere: the part where it is, and the case where it is 0 everywhere.
		rareIn := a.Have(
			"the assignments with G = 0 are assignments",
			"«rare» ⊆ cone_assignments(D)",
			BySets())
		rareBound := a.Have(
			"the sum over the assignments with G = 0 is bounded through the letters they share",
			"p(«part»(«rare»)) ≤ "+
				"cone_rear_reference(D, r) + "+
				"cone_rear_value(K, p, D, s) + "+
				"cone_rear_reference(D, s) + "+
				"plane_width({λk:num. &0, b}) * log(&card(«rare»)) - "+
				"r * (log(&card(cone_assignments(D))) - log(&card(«rare»)))",
			By(
				functional,
				context,
				plane,
				level,
				positive,
				below,
				rareIn,
				some,
				At(ConeTapPartBound, K, ν, p, D, F, b, rare, n, r, s)))
		keptSome := a.Unless(
			a.TermAs[Bool]("«kept» = ∅"),
			"with G everywhere 0 the sum runs over the assignments with G = 0",
			Given(func(c *Argument, none Fact) {
				all := c.Have(
					"every assignment has G = 0",
					"«rare» = cone_assignments(D)",
					BySets(none))
				c.Show(
					"the second bound, the rear reference of D at r cancelling",
					ByArith(some, value, all, rareBound, widthNonneg))
			}))

		// Both classes are inhabited: the sum splits over them.
		apart := a.Have(
			"no assignment is in both classes",
			"disjoint(«kept», «rare»)",
			BySets())
		together := a.Have(
			"and every assignment is in one",
			"«kept» ∪ «rare» = cone_assignments(D)",
			BySets())
		split := a.Have(
			"the functional at the sum is at most the larger of its "+
				"values at the two parts, plus the width of S times log 2",
			"p(«part»(cone_assignments(D))) ≤ "+
				"max(p(«part»(«kept»)), p(«part»(«rare»))) + plane_width(S) * log(&2)",
			By(
				functional,
				context,
				plane,
				level,
				finiteS,
				inPlane,
				legsIn,
				tapIn,
				rearIn,
				keptSome,
				some,
				apart,
				together,
				At(ConeTapSplitBound, K, ν, p, D, F, b, kept, rare, S, n, r)))
		coarse := a.Have(
			"the sum over the assignments with G ≠ 0 is worth at most the tap of G",
			"p(«part»(«kept»)) ≤ cone_rear_value(K, p, cone_tap(K, D, G, b), r) + cone_rear_reference(D, r)",
			By(
				functional,
				context,
				plane,
				level,
				keptSome,
				finer,
				At(ConeTapPartCoarser, K, ν, p, D, F, G, b, n, r)))
		a.Show(
			"the first bound where the part with G ≠ 0 is worth "+
				"the more, the second where the part with G = 0 is",
			ByArith(some, value, split, coarse, rareBound))
	}),
})}
