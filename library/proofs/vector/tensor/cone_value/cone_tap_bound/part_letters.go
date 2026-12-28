// part_letters.go — a part of the tensor with rear taps against the tensor sharing the letters of
// its assignments.
//
// A part of the tensor with rear taps of a tapped context as an integral restriction of the tensor
// sharing the letters of its assignments times the untapped tensor with rear taps.

package cone_tap_bound

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConePartLettersBound — a functional is at most as large on the part of the tensor with rear taps
// of a tapped context that keeps a set P of assignments as on the tensor sharing the letters of P
// plus on the untapped tensor with rear taps. The part is an integral restriction of the product
// of the two on the sites of J, of the legs and the origin (ConePartLettersRestriction); a
// functional does not grow under such a restriction between nonzero tensors on a nonempty set of
// sites of the plane, and it adds over such a product. So what is shown is that the three are
// nonzero tensors on those sites: the part as the target of the restriction and by cone_tap.ConeTapPartOn,
// the sites holding the tap's site and the rear points at r; the tensor sharing the letters as P is
// finite and not empty and its letter words vanish off J; the untapped tensor with rear taps on its
// own sites (cone_value.ConeBackedOnSites), whose rear points at s lie in the Z(i), so in J.
var ConePartLettersBound = conePartLettersBoundThm{family.Add(registry.ProofEntry{
	Name: "ConePartLettersBound",
	Key:  "prop_e919b7af2c4f2ef2",

	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀D:cone_context(A). " +
			"∀g:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀P:set(num → num). " +
			"∀W:((num → num) → (num → real) → num → num). " +
			"∀Z:(num → set(num → real)). " +
			"∀Y J:set(num → real). " +
			"∀n:num. " +
			"∀r s:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, D)",
			"cone_level(K, D, n)",
			"&0 < s",
			"P ⊆ cone_assignments(D)",
			"P ≠ ∅",
			"finite(J)",
			"J ⊆ vec_plane",
			"∀i:num. " +
				"    i < D.arity ⇒ " +
				"    Z(i) ⊆ J ∧ " +
				"    sector_rear_points(D.sector(i), s) ⊆ Z(i) ∧ " +
				"    sector_rear_points(D.sector(i), r) ⊆ Z(i)",
			"Y ⊆ J",
			"b ∈ Y",
			"∀x:(num → num). ∀d:(num → real). x ∈ P ∧ d ∉ J ⇒ W(x, d) = λk:num. 0",
			"∀x y:(num → num). ∀d:(num → real). " +
				"    x ∈ P ∧ y ∈ P ∧ d ∈ J ⇒ " +
				"    (W(x, d) = W(y, d) ⇔ (∀i:num. i < D.arity ∧ d ∈ Z(i) ⇒ x(i) = y(i)) ∧ (d ∈ Y ⇒ g(x) = g(y)))",
		},
		Conclusion: "p(«part») ≤ " +
			"p(site_indicator(field_ring(K), P, W)) + p(cone_backed(K, cone_truncate(K, n, D), s))",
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
			// The sites: J, the sites of the legs and the origin.
			{Name: "sites", Text: "J ∪ {D.site(j) | j | j < D.legs} ∪ {λk:num. &0}"},
			// The product the part restricts from.
			{Name: "source", Text: "site_product(field_ring(K), " +
				"    site_indicator(field_ring(K), P, W), " +
				"    cone_backed(K, cone_truncate(K, n, D), s))"},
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
		W *Expr[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]],
		Z *Arrow[Nat, Set[Fun[Nat, Real]]],
		Y, J *Expr[Set[Fun[Nat, Real]]],
		n *Expr[Nat],
		r, s *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		level, positive, inAssignments, nonempty, finiteJ, inPlane, shared, inJ, tapAt, offJ, tells Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
		part := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«part»")
		source := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«source»")

		// The part: a nonzero tensor on the sites.
		restriction := a.Have(
			"the part restricts from the tensor sharing the letters times the "+
				"untapped tensor with rear taps, the valuation being zero at one",
			"simultaneous_restriction(K, ν, «sites», {0}, λe:num. «part», λe:num. «source»)",
			ByArith(
				isField,
				ultrametric_log_abs.LogAbsOne.Read(valuation),
				context,
				level,
				positive,
				inAssignments,
				nonempty,
				finiteJ,
				shared,
				inJ,
				tapAt,
				offJ,
				tells,
				At(ConePartLettersRestriction, K, ν, D, g, b, P, W, Z, Y, J, n, r, s)))
		partOn := a.Have(
			"so the part, the target of a restriction on the sites, is a tensor on them",
			"site_tensor_on(field_ring(K), «sites», «part»)",
			BySets(
				isField,
				restriction,
				At(simultaneous_restriction.SimultaneousRestrictionTargetFormat,
					K,
					ν,
					sites,
					a.TermAs[Set[Nat]]("{0}"),
					a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λe:num. «part»"),
					a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λe:num. «source»"))))
		finiteSites := a.Have(
			"and the sites are finitely many",
			"finite(«sites»)",
			ByStructure(partOn))
		holds := a.Have(
			"the sites hold the sites of the legs, the tap's site b, a point of Y, and the rear points at r",
			"(∀j:num. j < D.legs ⇒ D.site(j) ∈ «sites») ∧ "+
				"b ∈ «sites» ∧ "+
				"(∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ «sites»)",
			BySets(shared, inJ, tapAt))
		tapInPlane := a.Have(
			"the tap's site b, a point of Y, lies in J, so in the plane",
			"b ∈ vec_plane",
			BySets(tapAt, inJ, inPlane))
		partNonzero := a.Have(
			"so the part, a sum of the terms of the tapped context "+
				"over a nonempty set of assignments, is not zero",
			"site_nonzero(field_ring(K), «part»)",
			By(
				isField,
				context,
				tapInPlane,
				level,
				finiteSites,
				holds,
				inAssignments,
				nonempty,
				At(cone_tap.ConeTapPartOn, K, ν, D, g, b, P, sites, n, r)))

		// The sites: a nonempty set of the plane.
		legsInPlane := a.Have(
			"the sites of the legs lie in the plane",
			"{D.site(j) | j | j < D.legs} ⊆ vec_plane",
			BySets(cone_context.ConeLegsInPlane.Read(context)))
		planar := a.Have(
			"so the sites are a set of the plane, and the origin is one of them",
			"«sites» ⊆ vec_plane ∧ «sites» ≠ ∅",
			BySets(inPlane, legsInPlane, euclidean.OriginInPlane))

		// The two factors and their product: nonzero tensors on the sites.
		lettersOff := a.Have(
			"off the sites, so off J, the letter words of P are zero",
			"∀x:(num → num). ∀t:(num → real). x ∈ P ∧ t ∉ «sites» ⇒ W(x, t) = λk:num. 0",
			BySets(offJ))
		letters := a.Have(
			"P is finite and not empty and one is not zero in a field, so the "+
				"tensor sharing the letters of P is a nonzero tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», site_indicator(field_ring(K), P, W)) ∧ "+
				"site_nonzero(field_ring(K), site_indicator(field_ring(K), P, W))",
			ByStructure(
				ring,
				field.OneNotZeroOn.Read(isField),
				finiteSites,
				nonempty,
				lettersOff,
				cone_context.ConeAssignmentsFinite.Read(context),
				inAssignments,
				finite_set.FiniteSubset))
		backedSites := a.Have(
			"the sites of the context at s are sites, its rear points at s lying in the Z(i)",
			"cone_sites(D, s) ⊆ «sites»",
			Simp(Fwd(cone_value.ConeSitesDef), Fwd(cone_value.ConeRearSitesDef)),
			BySets(shared))
		backed := a.Have(
			"so the untapped tensor with rear taps at s, a nonzero tensor on those, is one on the sites",
			"site_tensor_on(field_ring(K), «sites», cone_backed(K, cone_truncate(K, n, D), s)) ∧ "+
				"site_nonzero(field_ring(K), cone_backed(K, cone_truncate(K, n, D), s))",
			By(
				isField,
				context,
				level,
				backedSites,
				finiteSites,
				cone_value.ConeBackedOnSites.At(K, ν, D, n, s),
				site_tensor.OnMono))
		product := a.Have(
			"and so is the product of the two, a field having no zero divisors",
			"site_tensor_on(field_ring(K), «sites», «source») ∧ site_nonzero(field_ring(K), «source»)",
			ByStructure(field.FieldIntegralDomain.Read(isField), ring, letters, backed))

		a.Show(
			"the functional does not grow under the restriction, and it adds over the product",
			ByArith(
				planar,
				partOn,
				partNonzero,
				letters,
				backed,
				product,
				restriction,
				tensor_functional.TensorFunctionalRestriction.Read(functional).At(sites, part, source),
				tensor_functional.TensorFunctionalProduct.Read(functional).At(
					sites,
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_indicator(field_ring(K), P, W)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("cone_backed(K, cone_truncate(K, n, D), s)"))))
	}),
})}

// ConePartLettersRestriction — the part of the tensor with rear taps of a tapped context that keeps
// a set P of assignments, at a level and the radius r, is an integral restriction of the tensor
// sharing the letters of P times the untapped tensor with rear taps at the radius s, on the sites
// of J, of the legs and the origin. Four restrictions on those sites compose. The truncated tapped
// body is the truncated body beside the tap's word, so grouped it restricts from the grouped body
// times the tap's word placed at b (cone_tap.ConeTapTermSplit), summed beside the rear words at r. The placed tap word is a word (cone_tap.ConeTapWordPlaced), and the two words of a term
// fuse into the word of their pairs (SimultaneousRestrictionPairedWords). That paired word is
// determined, site by site, by the mark of the assignment, its letter word W beside its rear word at
// s: W tells the letters of the variables with the site in Z(i) and, at the sites of Y, the tap's
// value, which give the rear word at r and the placed tap word (SimultaneousRestrictionWords). And
// the sum over P of the marks times the grouped bodies is the diagonal of the indicator of the
// letter words of P against the untapped tensor with rear taps at s, whose rear words tell the
// assignments apart (cone_value.ConeRearWordInjective, SimultaneousRestrictionIndicatorDiagonal).
var ConePartLettersRestriction = conePartLettersRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConePartLettersRestriction",
	Key:  "prop_805f9deb774b2c7c",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀D:cone_context(A). " +
			"∀g:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀P:set(num → num). " +
			"∀W:((num → num) → (num → real) → num → num). " +
			"∀Z:(num → set(num → real)). " +
			"∀Y J:set(num → real). " +
			"∀n:num. " +
			"∀r s:real.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, D)",
			"cone_level(K, D, n)",
			"&0 < s",
			"P ⊆ cone_assignments(D)",
			"P ≠ ∅",
			"finite(J)",
			"∀i:num. " +
				"    i < D.arity ⇒ " +
				"    Z(i) ⊆ J ∧ " +
				"    sector_rear_points(D.sector(i), s) ⊆ Z(i) ∧ " +
				"    sector_rear_points(D.sector(i), r) ⊆ Z(i)",
			"Y ⊆ J",
			"b ∈ Y",
			"∀x:(num → num). ∀d:(num → real). x ∈ P ∧ d ∉ J ⇒ W(x, d) = λk:num. 0",
			"∀x y:(num → num). ∀d:(num → real). " +
				"    x ∈ P ∧ y ∈ P ∧ d ∈ J ⇒ " +
				"    (W(x, d) = W(y, d) ⇔ (∀i:num. i < D.arity ∧ d ∈ Z(i) ⇒ x(i) = y(i)) ∧ (d ∈ Y ⇒ g(x) = g(y)))",
		},
		Conclusion: "simultaneous_restriction(K, ν, «sites», {0}, λe:num. «part», λe:num. «source»)",
		Abbrev: Abbrev{
			// The sites: J, the sites of the legs and the origin.
			{Name: "sites", Text: "J ∪ {D.site(j) | j | j < D.legs} ∪ {λk:num. &0}"},
			// The part of the tapped tensor with rear taps at r, and the product it restricts from.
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
			{Name: "source", Text: "site_product(field_ring(K), " +
				"    site_indicator(field_ring(K), P, W), " +
				"    cone_backed(K, cone_truncate(K, n, D), s))"},
			// The truncated body of an assignment grouped at the sites of the legs; the tapped one.
			{Name: "grouped", Text: "λx:(num → num). " +
				"    site_group(field_ring(K), site_truncate(field_ring(K), n, D.body(x)), D.site)"},
			{Name: "tapped", Text: "λx:(num → num). " +
				"    site_group(field_ring(K), " +
				"        site_truncate(field_ring(K), n, cone_tap(K, D, g, b).body(x)), " +
				"        cone_tap(K, D, g, b).site)"},
			// The rear words at a radius: their format, and the basis tensor of an assignment's.
			{Name: "rear", Text: "λρ:real. λd:(num → real). " +
				"    {cone_rear_word(D, ρ, y, d) | y | y ∈ cone_assignments(D)}"},
			{Name: "rearWord", Text: "λρ:real. λx:(num → num). " +
				"    site_word(field_ring(K), " +
				"        λd:(num → real). {cone_rear_word(D, ρ, y, d) | y | y ∈ cone_assignments(D)}, " +
				"        cone_rear_word(D, ρ, x))"},
			// The tap's word on its one leg, and its format and word once placed at b.
			{Name: "tapWord", Text: "λx:(num → num). " +
				"    site_word(field_ring(K), " +
				"        λj:num. COND(j = 0, {number_label(g(y)) | y | y ∈ cone_assignments(D)}, {λk:num. 0}), " +
				"        λj:num. COND(j = 0, number_label(g(x)), λk:num. 0))"},
			{Name: "placedLabels", Text: "λt:(num → real). " +
				"    {label_pack(y) | " +
				"        y | " +
				"        y ∈ " +
				"        indexed_functions({i:num | b = t}, " +
				"            λi:num. λk:num. 0, " +
				"            λj:num. " +
				"                COND(j = 0, {number_label(g(y)) | y | y ∈ cone_assignments(D)}, {λk:num. 0}))}"},
			{Name: "placedWord", Text: "λx:(num → num). λt:(num → real). " +
				"    label_pack(λi:num. COND(b = t, COND(i = 0, number_label(g(x)), λk:num. 0), λk:num. 0))"},
			// The truncated body beside the tap's word, grouped; and the two grouped apart.
			{Name: "beside", Text: "λx:(num → num). " +
				"    site_group(field_ring(K), " +
				"        site_juxtapose(field_ring(K), " +
				"            D.legs, " +
				"            site_truncate(field_ring(K), n, D.body(x)), " +
				"            «tapWord»(x)), " +
				"        λj:num. COND(j < D.legs, D.site(j), b))"},
			{Name: "apart", Text: "λx:(num → num). " +
				"    site_product(field_ring(K), " +
				"        «grouped»(x), " +
				"        site_group(field_ring(K), «tapWord»(x), λj:num. b))"},
			// The placed tap word paired with the rear word at r, and the letter word paired with the
			// rear word at s: the formats and the words.
			{Name: "pairs", Text: "λd:(num → real). " +
				"    {label_pair(u, v) | u, v | u ∈ «placedLabels»(d) ∧ v ∈ «rear»(r, d)}"},
			{Name: "pair", Text: "λx:(num → num). λd:(num → real). " +
				"    label_pair(«placedWord»(x, d), cone_rear_word(D, r, x, d))"},
			{Name: "marks", Text: "λd:(num → real). " +
				"    {label_pair(W(a, d), cone_rear_word(D, s, a, d)) | a | a ∈ P}"},
			{Name: "mark", Text: "λa:(num → num). λd:(num → real). " +
				"    label_pair(W(a, d), cone_rear_word(D, s, a, d))"},
			// The sums over P the restriction passes through.
			{Name: "split", Text: "site_family_sum(field_ring(K), " +
				"    P, " +
				"    λa:(num → num). " +
				"        site_product(field_ring(K), " +
				"            site_product(field_ring(K), " +
				"                «grouped»(a), " +
				"                site_group(field_ring(K), «tapWord»(a), λj:num. b)), " +
				"            «rearWord»(r, a)))"},
			{Name: "turned", Text: "site_family_sum(field_ring(K), " +
				"    P, " +
				"    λa:(num → num). " +
				"        site_product(field_ring(K), " +
				"            site_product(field_ring(K), " +
				"                «grouped»(a), " +
				"                site_word(field_ring(K), «placedLabels», «placedWord»(a))), " +
				"            «rearWord»(r, a)))"},
			{Name: "fused", Text: "site_family_sum(field_ring(K), " +
				"    P, " +
				"    λa:(num → num). " +
				"        site_product(field_ring(K), site_word(field_ring(K), «pairs», «pair»(a)), «grouped»(a)))"},
			{Name: "diagonal", Text: "site_family_sum(field_ring(K), " +
				"    P, " +
				"    λa:(num → num). " +
				"        site_product(field_ring(K), site_word(field_ring(K), «marks», «mark»(a)), «grouped»(a)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The facts on the sites and the formats that the sections share.
		type partFrame struct {
			finiteSites     Fact // the sites are finitely many
			sitesSelf       Fact // and hold themselves
			legsIn          Fact // the sites of the legs are sites
			tapIn           Fact // and so is the tap's site b
			tapImage        Fact // where the one leg of the tap is placed
			rearInS         Fact // the rear points at s are sites
			finitelyMany    Fact // there are finitely many assignments, at least one
			finiteP         Fact // so P is finite
			rearFiniteR     Fact // at each site the rear words at r are finitely many
			rearOffR        Fact // off the sites they are the empty label alone
			rearOnR         Fact // and the rear word at r of an assignment is a tensor on the sites
			rearFiniteS     Fact // at each site the rear words at s are finitely many
			rearOffS        Fact // off the sites they are the empty label alone
			truncatedFormat Fact // the truncated bodies have one format
			groupedOn       Fact // the grouped bodies are tensors on the sites
			groupedFormat   Fact // and have one format
			placedFinite    Fact // the placed format has finitely many labels at each site
			placedOff       Fact // and the empty label alone off b
			placedLetters   Fact // the placed word of an assignment reads a label of it at each site
			placedWord      Fact // and the tap's word placed at b is the basis tensor of the placed word
		}
		// The sites and the formats on them: the rear words at r and at s, the grouped bodies and the
		// tap's word placed at b.
		frame := func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			D *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			P *Expr[Set[Fun[Nat, Nat]]],
			J *Expr[Set[Fun[Nat, Real]]],
			n *Expr[Nat],
			r *Expr[Real],
			s *Expr[Real],
			isField, context, level, inAssignments, finiteJ, shared, inJ, tapAt Fact,
		) partFrame {
			sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
			assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)")
			site := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("D.site")
			legs := a.TermAs[Set[Nat]]("{j:num | j < D.legs}")
			legsFinite := a.Have(
				"the legs have finitely many sites",
				"finite({D.site(j) | j | j < D.legs})",
				By(
					set_image.SimpleImageGen.At(site, a.TermAs[Set[Nat]]("λj:num. j < D.legs")),
					finite_set.FiniteImage.At(site, legs),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("D.legs"))))
			finiteSites := a.Have(
				"so the sites, with J and the origin, are finitely many",
				"finite(«sites»)",
				By(
					finiteJ,
					legsFinite,
					finite_set.FiniteUnion.At(J, a.TermAs[Set[Fun[Nat, Real]]]("{D.site(j) | j | j < D.legs}")),
					finite_set.FiniteUnion.At(
						a.TermAs[Set[Fun[Nat, Real]]]("J ∪ {D.site(j) | j | j < D.legs}"),
						a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0}")),
					finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Real]]("λk:num. &0"))))
			sitesSelf := a.Have(
				"the sites hold themselves",
				"«sites» ⊆ «sites»",
				BySets())
			legsIn := a.Have(
				"the sites of the legs are sites",
				"image(D.site, {j:num | j < D.legs}) ⊆ «sites»",
				BySets())
			tapIn := a.Have(
				"and so is the tap's site b, a point of Y",
				"b ∈ «sites»",
				BySets(tapAt, inJ))
			tapImage := a.Have(
				"so the one leg of the tap is placed at a site",
				"image(λj:num. b, {j:num | j < 1}) ⊆ «sites»",
				BySets(tapIn))
			rearInR := a.Have(
				"the rear points at r, which lie in the Z(i), are sites",
				"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ «sites»",
				BySets(shared))
			rearInS := a.Have(
				"and so are those at s",
				"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), s) ⊆ «sites»",
				BySets(shared))
			finitelyMany := a.Have(
				"there are finitely many assignments, and at least one",
				"finite(cone_assignments(D)) ∧ cone_assignments(D) ≠ ∅",
				By(cone_context.ConeAssignmentsFinite.Read(context)))
			finiteP := a.Have(
				"so P is finite",
				"finite(P)",
				By(finitelyMany, inAssignments, finite_set.FiniteSubset.At(P, assignments)))
			rearR := a.Conjuncts(
				a.Have(
					"the rear words at r are words of one format on the sites",
					"(∀d:(num → real). finite(«rear»(r, d))) ∧ "+
						"(∀d:(num → real). d ∉ «sites» ⇒ «rear»(r, d) = {λk:num. 0}) ∧ "+
						"(∀x:(num → num). "+
						"    x ∈ cone_assignments(D) ⇒ site_tensor_on(field_ring(K), «sites», «rearWord»(r, x)))",
					By(isField, context, finiteSites, rearInR, At(cone_value.ConeRearWordFormat, K, ν, D, r, sites))),
				"at each site the rear words at r are finitely many",
				"off the sites they are the one label of zero",
				"and the rear word at r of an assignment is a tensor on the sites")
			rearS := a.Conjuncts(
				a.Have(
					"and so are the rear words at s",
					"(∀d:(num → real). finite(«rear»(s, d))) ∧ "+
						"(∀d:(num → real). d ∉ «sites» ⇒ «rear»(s, d) = {λk:num. 0}) ∧ "+
						"(∀x:(num → num). "+
						"    x ∈ cone_assignments(D) ⇒ site_tensor_on(field_ring(K), «sites», «rearWord»(s, x)))",
					By(isField, context, finiteSites, rearInS, At(cone_value.ConeRearWordFormat, K, ν, D, s, sites))),
				"at each site the rear words at s are finitely many",
				"off the sites they are the one label of zero",
				"and the rear word at s of an assignment is a tensor on the sites")
			bodies := a.Conjuncts(
				a.Have(
					"the truncated bodies have one format and, grouped, are tensors of one format on the sites",
					"(∀x y:(num → num). "+
						"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ⇒ "+
						"    site_truncate(field_ring(K), n, D.body(x)).labels = "+
						"    site_truncate(field_ring(K), n, D.body(y)).labels) ∧ "+
						"(∀x:(num → num). "+
						"    x ∈ cone_assignments(D) ⇒ site_tensor_on(field_ring(K), «sites», «grouped»(x))) ∧ "+
						"(∀x y:(num → num). "+
						"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ⇒ "+
						"    «grouped»(x).labels = «grouped»(y).labels)",
					By(
						isField,
						context,
						level,
						finiteSites,
						legsIn,
						At(cone_context.ConeGroupedBodyFormat, K, ν, D, n, sites))),
				"the truncated bodies have one format",
				"the grouped bodies are tensors on the sites",
				"and have one format")
			placed := a.Conjuncts(
				a.Have(
					"the tap's word placed at b is a word of one format",
					"(∀t:(num → real). finite(«placedLabels»(t))) ∧ "+
						"(∀t:(num → real). t ≠ b ⇒ «placedLabels»(t) = {λk:num. 0}) ∧ "+
						"(∀x:(num → num). ∀t:(num → real). "+
						"    x ∈ cone_assignments(D) ⇒ «placedWord»(x, t) ∈ «placedLabels»(t)) ∧ "+
						"(∀x:(num → num). "+
						"    x ∈ cone_assignments(D) ⇒ "+
						"    site_group(field_ring(K), «tapWord»(x), λj:num. b) = "+
						"    site_word(field_ring(K), «placedLabels», «placedWord»(x)))",
					By(isField, context, At(cone_tap.ConeTapWordPlaced, K, ν, D, g, b))),
				"the placed format has finitely many labels at each site",
				"and the one label of zero off b",
				"the placed word of an assignment reads a label of it at each site",
				"and the tap's word placed at b is the basis tensor of the placed word")

			return partFrame{
				finiteSites:     finiteSites,
				sitesSelf:       sitesSelf,
				legsIn:          legsIn,
				tapIn:           tapIn,
				tapImage:        tapImage,
				rearInS:         rearInS,
				finitelyMany:    finitelyMany,
				finiteP:         finiteP,
				rearFiniteR:     rearR[0],
				rearOffR:        rearR[1],
				rearOnR:         rearR[2],
				rearFiniteS:     rearS[0],
				rearOffS:        rearS[1],
				truncatedFormat: bodies[0],
				groupedOn:       bodies[1],
				groupedFormat:   bodies[2],
				placedFinite:    placed[0],
				placedOff:       placed[1],
				placedLetters:   placed[2],
				placedWord:      placed[3],
			}
		}
		// At a member of P the truncated body is a tensor on the legs, the tap's word one on its leg.
		legFormatsOf := func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			D *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			isField, context, level, inAssignments Fact,
		) Fact {
			legFormats := a.Have(
				"at a member of P the truncated body is a tensor on the legs and the tap's word one on its leg",
				Statement{
					Binders: "∀e:(num → num).",
					Hypotheses: []string{
						"e ∈ P",
					},
					Conclusion: "site_tensor_on(field_ring(K), " +
						"    {j:num | j < D.legs}, " +
						"    site_truncate(field_ring(K), n, D.body(e))) ∧ " +
						"site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(e))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("e")
					inP := c.Assume()
					assigned := c.Have(
						"e is an assignment",
						"e ∈ cone_assignments(D)",
						BySets(inP, inAssignments))
					c.Show(
						"the first by the level, the second as the word of a tap",
						By(
							isField,
							context,
							level,
							assigned,
							cone_context.ConeLevelDef,
							At(cone_tap.ConeTapWord, K, ν, D, g)))
				}))
			return legFormats
		}
		// The grouped bodies and the two words of the members of P: tensors on the sites of one format,
		// the words reading labels of their formats.
		membersOfP := func(
			a *Argument,
			fr partFrame,
			inAssignments Fact,
		) (Fact, Fact, Fact) {
			bodiesOnP := a.Have(
				"the grouped body of a member of P is a tensor on the sites",
				"∀e:(num → num). e ∈ P ⇒ site_tensor_on(field_ring(K), «sites», «grouped»(e))",
				BySets(inAssignments, fr.groupedOn))
			bodiesLabelsP := a.Have(
				"and the grouped bodies of the members of P have one format",
				"∀d e:(num → num). d ∈ P ∧ e ∈ P ⇒ «grouped»(d).labels = «grouped»(e).labels",
				BySets(inAssignments, fr.groupedFormat))
			wordsIn := a.Have(
				"the placed word and the rear word at r of a member of P read labels of the two formats",
				Statement{
					Binders: "∀e:(num → num). ∀t:(num → real).",
					Hypotheses: []string{
						"e ∈ P",
					},
					Conclusion: "«placedWord»(e, t) ∈ «placedLabels»(t) ∧ cone_rear_word(D, r, e, t) ∈ «rear»(r, t)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("e")
					c.FixAs[Fun[Nat, Real]]("t")
					inP := c.Assume()
					assigned := c.Have(
						"e is an assignment",
						"e ∈ cone_assignments(D)",
						BySets(inP, inAssignments))
					rearLabel := c.Have(
						"its rear word at t is one of the rear words there",
						"cone_rear_word(D, r, e, t) ∈ «rear»(r, t)",
						BySets(assigned))
					c.Show(
						"and its placed word a label of the placed format",
						By(assigned, fr.placedLetters, rearLabel))
				}))
			return bodiesOnP, bodiesLabelsP, wordsIn
		}
		// The rear points at r and at s lie in the Z(i), so members of P with one letter word at a site
		// have one rear word there, at either radius.
		rearWordsApart := func(
			a *Argument,
			D *Expr[ConeContext[A]],
			shared, tells Fact,
		) (Fact, Fact, Fact) {
			rearPoints := a.Conjuncts(
				a.Have(
					"the rear points at r and at s lie in the Z(i)",
					"(∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), r) ⊆ Z(i)) ∧ "+
						"(∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), s) ⊆ Z(i))",
					By(shared)),
				"the rear points at r lie in the Z(i)",
				"and so do those at s")
			rearApart := a.Have(
				"members of P with one letter word at a site have one "+
					"rear word there, at a radius with rear points in the Z(i)",
				Statement{
					Binders: "∀ρ:real.",
					Hypotheses: []string{
						"∀i:num. i < D.arity ⇒ sector_rear_points(D.sector(i), ρ) ⊆ Z(i)",
					},
					Conclusion: "∀x y:(num → num). ∀t:(num → real). " +
						"    x ∈ P ∧ y ∈ P ∧ W(x, t) = W(y, t) ⇒ cone_rear_word(D, ρ, x, t) = cone_rear_word(D, ρ, y, t)",
				},
				Derive(func(c *Argument) {
					ρ := c.FixAs[Real]("ρ")
					within := c.Assume()
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					t := c.FixAs[Fun[Nat, Real]]("t")
					given := c.Conjuncts(
						c.Assume(),
						"x is a member of P",
						"and so is y",
						"and their letter words agree at t")
					c.Cases(c.TermAs[Bool]("t ∈ J"))
					c.When(
						"at a site of J the letter words tell the letters of "+
							"the variables with t in Z(i), which the rear words pack",
						func(d *Argument, inside Fact) {
							agree := d.Have(
								"the two give one letter to every variable with t in its Z(i)",
								"∀i:num. i < D.arity ∧ t ∈ Z(i) ⇒ x(i) = y(i)",
								By(given[0], given[1], inside, given[2], tells.At(x, y, t)))
							letters := d.Have(
								"so to every variable with t among its rear points at ρ",
								"∀i:num. i < D.arity ∧ t ∈ sector_rear_points(D.sector(i), ρ) ⇒ x(i) = y(i)",
								BySets(agree, within))
							d.Show(
								"and the rear words pack those letters",
								By(
									letters,
									cone_value.ConeRearWordDef.At(D, ρ, x, t),
									cone_value.ConeRearWordDef.At(D, ρ, y, t),
									index_placement.PackedLetters.At(
										d.TermAs[Set[Nat]]("λi:num. i < D.arity ∧ t ∈ sector_rear_points(D.sector(i), ρ)"),
										x,
										y)))
						})
					c.Otherwise(
						"off J no variable has a rear tap at t, and both rear words are the label of zero",
						func(d *Argument, outside Fact) {
							noTap := d.Have(
								"t is a rear point of no sector at ρ",
								"∀i:num. i < D.arity ⇒ t ∉ sector_rear_points(D.sector(i), ρ)",
								BySets(outside, within, shared))
							d.Show(
								"so both rear words are the pack of zeros",
								By(
									Normalized,
									noTap,
									cone_value.ConeRearWordOff.At(D, ρ, x, t),
									cone_value.ConeRearWordOff.At(D, ρ, y, t)))
						})
				}))
			return rearPoints[0], rearPoints[1], rearApart
		}
		// The part restricts from the grouped bodies times the tap words grouped at b, beside the rear
		// words: the truncated tapped body is the truncated body beside the tap's word.
		splitTerms := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀D:cone_context(A). " +
				"∀g:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀P:set(num → num). " +
				"∀W:((num → num) → (num → real) → num → num). " +
				"∀Z:(num → set(num → real)). " +
				"∀Y J:set(num → real). " +
				"∀n:num. " +
				"∀r s:real.",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"cone_context_on(K, ν, D)",
				"cone_level(K, D, n)",
				"P ⊆ cone_assignments(D)",
				"P ≠ ∅",
				"finite(J)",
				"∀i:num. " +
					"    i < D.arity ⇒ " +
					"    Z(i) ⊆ J ∧ " +
					"    sector_rear_points(D.sector(i), s) ⊆ Z(i) ∧ " +
					"    sector_rear_points(D.sector(i), r) ⊆ Z(i)",
				"Y ⊆ J",
				"b ∈ Y",
			},
			Conclusion: "simultaneous_restriction(K, ν, «sites», {0}, λi:num. «part», λi:num. «split»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			D *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			P *Expr[Set[Fun[Nat, Nat]]],
			W *Expr[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]],
			Z *Arrow[Nat, Set[Fun[Nat, Real]]],
			Y *Expr[Set[Fun[Nat, Real]]],
			J *Expr[Set[Fun[Nat, Real]]],
			n *Expr[Nat],
			r *Expr[Real],
			s *Expr[Real],
			isField, unit, context, level, inAssignments, nonempty, finiteJ, shared, inJ, tapAt Fact,
		) {
			fr := frame(
				a,
				K,
				ν,
				D,
				g,
				b,
				P,
				J,
				n,
				r,
				s,
				isField,
				context,
				level,
				inAssignments,
				finiteJ,
				shared,
				inJ,
				tapAt)
			R := a.TermAs[RingOps[A]]("field_ring(K)")
			sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
			beside := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«beside»")
			apart := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«apart»")
			split := a.Conjuncts(
				GroupPremises(
					isField,
					unit,
					context,
					level,
					fr.finiteSites,
					fr.legsIn,
					fr.tapIn,
					inAssignments,
					At(cone_tap.ConeTapTermSplit, K, ν, D, g, b, P, sites, n)),
				"at a member of P the grouped tapped body is the body beside the tap's word, grouped",
				"which restricts from the grouped body times the placed tap word and back")
			tappedBeside := split[0]
			juxtaposed := a.Conjuncts(
				a.Unfolded(split[1], simultaneous_restriction.MutualSimultaneousRestrictionDef),
				"the body beside the tap's word restricts from the grouped body times the placed tap word",
				"and back")[0]
			placedLabelsSame := a.Have(
				"the placed tap words have one format",
				"∀d e:(num → num). "+
					"    site_group(field_ring(K), «tapWord»(d), λj:num. b).labels = "+
					"    site_group(field_ring(K), «tapWord»(e), λj:num. b).labels",
				Simp(
					Fwd(index_placement.SiteGroupDef),
					Fwd(site_tensor.SiteWordDef),
					Fwd(site_tensor.SiteLabelsDef)),
				Basic())
			rearLabelsSame := a.Have(
				"and so have the rear words at one radius",
				"∀ρ:real. ∀d e:(num → num). «rearWord»(ρ, d).labels = «rearWord»(ρ, e).labels",
				Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteLabelsDef)),
				Basic())
			apartLabels := a.Have(
				"the products of a grouped body and a placed tap word have one format over P",
				"∀d e:(num → num). d ∈ P ∧ e ∈ P ⇒ «apart»(d).labels = «apart»(e).labels",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("d")
					c.FixAs[Fun[Nat, Nat]]("e")
					both := c.Assume()
					sameBodies := c.Have(
						"the grouped bodies have the same labels",
						"«grouped»(d).labels = «grouped»(e).labels",
						BySets(both, inAssignments, fr.groupedFormat))
					c.Show(
						"and the labels of a product are read off the labels of its factors",
						Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
						sameBodies.Rw(),
						By(placedLabelsSame))
				}))
			rearOnP := a.Have(
				"the rear word at r of a member of P is a tensor on the sites",
				"∀e:(num → num). e ∈ P ⇒ site_tensor_on(field_ring(K), «sites», «rearWord»(r, e))",
				BySets(inAssignments, fr.rearOnR))
			sumLabels := a.Have(
				"the two factors of the sum have one format over P",
				Statement{
					Binders: "∀d e:(num → num).",
					Hypotheses: []string{
						"d ∈ P",
						"e ∈ P",
					},
					Conclusion: "«apart»(d).labels = «apart»(e).labels ∧ " +
						"«rearWord»(r, d).labels = «rearWord»(r, e).labels",
				},
				By(apartLabels, rearLabelsSame))
			summed := a.Have(
				"summed over P beside the rear words at r, the restriction passes to the sums",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    «sites», "+
					"    {0}, "+
					"    λi:num. "+
					"        site_family_sum(field_ring(K), "+
					"            P, "+
					"            λe:(num → num). site_product(field_ring(K), «beside»(e), «rearWord»(r, e))), "+
					"    λi:num. «split»)",
				By(
					isField,
					fr.sitesSelf,
					fr.finiteSites,
					fr.finiteP,
					nonempty,
					rearOnP,
					sumLabels,
					juxtaposed,
					At(
						simultaneous_restriction.SimultaneousRestrictionSum,
						K,
						ν,
						sites,
						sites,
						P,
						beside,
						apart,
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«rearWord»(r)"))))
			termEq := a.Have(
				"at a member of P the term of the part is the grouped juxtaposition beside the rear word",
				Statement{
					Binders: "∀e:(num → num).",
					Hypotheses: []string{
						"e ∈ P",
					},
					Conclusion: "site_product(field_ring(K), «tapped»(e), «rearWord»(r, e)) = " +
						"site_product(field_ring(K), «beside»(e), «rearWord»(r, e))",
				},
				Derive(func(c *Argument) {
					e := c.FixAs[Fun[Nat, Nat]]("e")
					inP := c.Assume()
					c.Show(
						"the grouped tapped body of the term",
						By(inP, tappedBeside.At(e)))
				}))
			partEq := a.Have(
				"so the part is the sum of the grouped juxtapositions beside the rear words",
				"«part» = "+
					"site_family_sum(field_ring(K), "+
					"    P, "+
					"    λe:(num → num). site_product(field_ring(K), «beside»(e), «rearWord»(r, e)))",
				By(
					termEq,
					At(tensor_family.SiteFamilySumCongruence,
						R,
						P,
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λe:(num → num). site_product(field_ring(K), «tapped»(e), «rearWord»(r, e))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λe:(num → num). site_product(field_ring(K), «beside»(e), «rearWord»(r, e))"))))
			a.Show(
				"the part restricts from the grouped bodies times the placed tap words, beside the rear words",
				By(partEq, summed))

		})
		// The placed tap word and the rear word at r of a term fuse into the word of their pairs.
		fuseWords := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀D:cone_context(A). " +
				"∀g:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀P:set(num → num). " +
				"∀W:((num → num) → (num → real) → num → num). " +
				"∀Z:(num → set(num → real)). " +
				"∀Y J:set(num → real). " +
				"∀n:num. " +
				"∀r s:real.",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"cone_context_on(K, ν, D)",
				"cone_level(K, D, n)",
				"P ⊆ cone_assignments(D)",
				"P ≠ ∅",
				"finite(J)",
				"∀i:num. " +
					"    i < D.arity ⇒ " +
					"    Z(i) ⊆ J ∧ " +
					"    sector_rear_points(D.sector(i), s) ⊆ Z(i) ∧ " +
					"    sector_rear_points(D.sector(i), r) ⊆ Z(i)",
				"Y ⊆ J",
				"b ∈ Y",
			},
			Conclusion: "simultaneous_restriction(K, ν, «sites», {0}, λi:num. «split», λi:num. «fused»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			D *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			P *Expr[Set[Fun[Nat, Nat]]],
			W *Expr[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]],
			Z *Arrow[Nat, Set[Fun[Nat, Real]]],
			Y *Expr[Set[Fun[Nat, Real]]],
			J *Expr[Set[Fun[Nat, Real]]],
			n *Expr[Nat],
			r *Expr[Real],
			s *Expr[Real],
			isField, unit, context, level, inAssignments, nonempty, finiteJ, shared, inJ, tapAt Fact,
		) {
			fr := frame(
				a,
				K,
				ν,
				D,
				g,
				b,
				P,
				J,
				n,
				r,
				s,
				isField,
				context,
				level,
				inAssignments,
				finiteJ,
				shared,
				inJ,
				tapAt)
			bodiesOnP, bodiesLabelsP, wordsIn := membersOfP(a, fr, inAssignments)
			R := a.TermAs[RingOps[A]]("field_ring(K)")
			sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
			G := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«grouped»")
			placedEq := a.Have(
				"at a member of P the placed tap word is the basis tensor of its placed word",
				Statement{
					Binders: "∀e:(num → num).",
					Hypotheses: []string{
						"e ∈ P",
					},
					Conclusion: "site_product(field_ring(K), «apart»(e), «rearWord»(r, e)) = " +
						"site_product(field_ring(K), " +
						"    site_product(field_ring(K), " +
						"        «grouped»(e), " +
						"        site_word(field_ring(K), «placedLabels», «placedWord»(e))), " +
						"    «rearWord»(r, e))",
				},
				Derive(func(c *Argument) {
					e := c.FixAs[Fun[Nat, Nat]]("e")
					inP := c.Assume()
					assigned := c.Have(
						"e is an assignment",
						"e ∈ cone_assignments(D)",
						BySets(inP, inAssignments))
					c.Show(
						"where the tap's word placed at b is the word of the packs",
						By(assigned, fr.placedWord.At(e)))
				}))
			splitEq := a.Have(
				"so the sum has the placed words for its middle factors",
				"«split» = «turned»",
				By(
					placedEq,
					At(tensor_family.SiteFamilySumCongruence,
						R,
						P,
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λe:(num → num). site_product(field_ring(K), «apart»(e), «rearWord»(r, e))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λe:(num → num). "+
								"    site_product(field_ring(K), "+
								"        site_product(field_ring(K), "+
								"            «grouped»(e), "+
								"            site_word(field_ring(K), «placedLabels», «placedWord»(e))), "+
								"        «rearWord»(r, e))"))))
			placedOff := a.Have(
				"off the sites, where b is not, the placed format has the one label of zero",
				"∀t:(num → real). t ∉ «sites» ⇒ «placedLabels»(t) = {λk:num. 0}",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Real]]("t")
					off := c.Assume()
					notTap := c.Have(
						"t is not b, a site",
						"t ≠ b",
						BySets(off, fr.tapIn))
					c.Show(
						"and off b the placed format has the label of zero",
						By(notTap, fr.placedOff))
				}))
			finiteBoth := a.Have(
				"the placed format and the rear words at r have finitely many labels at each site",
				"∀t:(num → real). finite(«placedLabels»(t)) ∧ finite(«rear»(r, t))",
				By(fr.placedFinite, fr.rearFiniteR))
			offBoth := a.Have(
				"and the one label of zero off the sites",
				"∀t:(num → real). t ∉ «sites» ⇒ «placedLabels»(t) = {λk:num. 0} ∧ «rear»(r, t) = {λk:num. 0}",
				By(placedOff, fr.rearOffR))
			fusedWords := a.Have(
				"the two words of each term fuse into the word of their pairs",
				"simultaneous_restriction(K, ν, «sites», {0}, λi:num. «turned», λi:num. «fused»)",
				By(
					isField,
					unit,
					fr.finiteSites,
					fr.finiteP,
					nonempty,
					bodiesOnP,
					bodiesLabelsP,
					finiteBoth,
					offBoth,
					wordsIn,
					At(simultaneous_restriction.SimultaneousRestrictionPairedWords,
						K,
						ν,
						sites,
						P,
						G,
						a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«placedLabels»"),
						a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«rear»(r)"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«placedWord»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]](
							"λa:(num → num). cone_rear_word(D, r, a)"))))
			a.Show(
				"so the sum beside the rear words restricts from the sum of the paired words times the bodies",
				By(splitEq, fusedWords))
		})
		// The mark of an assignment, its letter word beside its rear word at s, determines the pair of
		// its placed tap word and its rear word at r, site by site.
		readMarks := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀D:cone_context(A). " +
				"∀g:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀P:set(num → num). " +
				"∀W:((num → num) → (num → real) → num → num). " +
				"∀Z:(num → set(num → real)). " +
				"∀Y J:set(num → real). " +
				"∀n:num. " +
				"∀r s:real.",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"cone_context_on(K, ν, D)",
				"cone_level(K, D, n)",
				"P ⊆ cone_assignments(D)",
				"P ≠ ∅",
				"finite(J)",
				"∀i:num. " +
					"    i < D.arity ⇒ " +
					"    Z(i) ⊆ J ∧ " +
					"    sector_rear_points(D.sector(i), s) ⊆ Z(i) ∧ " +
					"    sector_rear_points(D.sector(i), r) ⊆ Z(i)",
				"Y ⊆ J",
				"b ∈ Y",
				"∀x:(num → num). ∀d:(num → real). x ∈ P ∧ d ∉ J ⇒ W(x, d) = λk:num. 0",
				"∀x y:(num → num). ∀d:(num → real). " +
					"    x ∈ P ∧ y ∈ P ∧ d ∈ J ⇒ " +
					"    (W(x, d) = W(y, d) ⇔ (∀i:num. i < D.arity ∧ d ∈ Z(i) ⇒ x(i) = y(i)) ∧ (d ∈ Y ⇒ g(x) = g(y)))",
			},
			Conclusion: "simultaneous_restriction(K, ν, «sites», {0}, λi:num. «fused», λi:num. «diagonal»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			D *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			P *Expr[Set[Fun[Nat, Nat]]],
			W *Expr[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]],
			Z *Arrow[Nat, Set[Fun[Nat, Real]]],
			Y *Expr[Set[Fun[Nat, Real]]],
			J *Expr[Set[Fun[Nat, Real]]],
			n *Expr[Nat],
			r *Expr[Real],
			s *Expr[Real],
			isField, unit, context, level, inAssignments, nonempty, finiteJ, shared, inJ, tapAt, offJ, tells Fact,
		) {
			fr := frame(
				a,
				K,
				ν,
				D,
				g,
				b,
				P,
				J,
				n,
				r,
				s,
				isField,
				context,
				level,
				inAssignments,
				finiteJ,
				shared,
				inJ,
				tapAt)
			legFormats := legFormatsOf(a, K, ν, D, g, isField, context, level, inAssignments)
			bodiesOnP, bodiesLabelsP, wordsIn := membersOfP(a, fr, inAssignments)
			rearPointsR, _, rearApart := rearWordsApart(a, D, shared, tells)
			ring := field.RingOn.Read(isField)
			R := a.TermAs[RingOps[A]]("field_ring(K)")
			sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
			G := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«grouped»")
			tapApart := a.Have(
				"and one placed tap word",
				Statement{
					Binders: "∀x y:(num → num). ∀t:(num → real).",
					Hypotheses: []string{
						"x ∈ P",
						"y ∈ P",
						"W(x, t) = W(y, t)",
					},
					Conclusion: "«placedWord»(x, t) = «placedWord»(y, t)",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					t := c.FixAs[Fun[Nat, Real]]("t")
					given := c.Conjuncts(
						c.Assume(),
						"x is a member of P",
						"and so is y",
						"and their letter words agree at t")
					c.Cases(c.TermAs[Bool]("b = t"))
					c.When(
						"at the tap's site, a point of Y, the letter words tell the tap's values apart",
						func(d *Argument, atTap Fact) {
							inY := d.Have(
								"t lies in J and in Y",
								"t ∈ J ∧ t ∈ Y",
								BySets(atTap, tapAt, inJ))
							values := d.Have(
								"so the tap has one value at the two",
								"g(x) = g(y)",
								By(given[0], given[1], inY, given[2], tells.At(x, y, t)))
							d.Show(
								"and the placed words read one label",
								By(Normalized, values))
						})
					c.Otherwise(
						"elsewhere both placed words read the pack of zeros",
						func(d *Argument, off Fact) {
							d.Show(
								"no leg is placed at t",
								By(Normalized, off))
						})
				}))
			marksFinite := a.Have(
				"the marks of the members of P at a site are finitely many",
				"∀d:(num → real). finite(«marks»(d))",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Real]]("d")
					reading := c.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
						"λa:(num → num). label_pair(W(a, d), cone_rear_word(D, s, a, d))")
					c.Show(
						"the image of the finite set P",
						By(fr.finiteP, set_image.SimpleImage.At(reading, P), finite_set.FiniteImage.At(reading, P)))
				}))
			marksOff := a.Have(
				"off the sites the marks are the one label of zero",
				"∀d:(num → real). d ∉ «sites» ⇒ «marks»(d) = {λk:num. 0}",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Real]]("d")
					off := c.Assume()
					outside := c.Have(
						"d is not in J",
						"d ∉ J",
						BySets(off))
					noTap := c.Have(
						"and is a rear point of no sector at s",
						"∀i:num. i < D.arity ⇒ d ∉ sector_rear_points(D.sector(i), s)",
						BySets(off, fr.rearInS))
					rearZero := c.Have(
						"so every rear word at s is the label of zero there",
						"∀a:(num → num). cone_rear_word(D, s, a, d) = λk:num. 0",
						By(noTap, cone_value.ConeRearWordOff))
					markZero := c.Have(
						"and so is the mark of a member of P, whose letter word is zero off J",
						"∀a:(num → num). a ∈ P ⇒ «mark»(a, d) = λk:num. 0",
						By(outside, rearZero, offJ, site_tensor.LabelPairZero))
					c.Show(
						"and P has a member",
						BySets(markZero, nonempty))
				}))
			q, qIn := a.ObtainAs[Fun[Nat, Nat]](
				"a member q of P",
				"∃q:(num → num). q ∈ P",
				BySets(nonempty))
			qAssigned := a.Have(
				"q is an assignment",
				"q ∈ cone_assignments(D)",
				BySets(qIn, inAssignments))
			tapOn := a.Have(
				"the tap's word at q is a tensor on one leg",
				"site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(q))",
				By(qIn, legFormats.At(q)))
			groupedOn := a.Have(
				"so placed at b, a site, it is a tensor on the sites",
				"site_tensor_on(field_ring(K), «sites», site_group(field_ring(K), «tapWord»(q), λj:num. b))",
				By(
					tapOn,
					fr.finiteSites,
					fr.tapImage,
					index_placement.GroupOn.Read(ring),
					site_tensor.OnMono.At(
						R,
						a.TermAs[Set[Fun[Nat, Real]]]("image(λj:num. b, {j:num | j < 1})"),
						sites,
						a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), «tapWord»(q), λj:num. b)"))))
			placedOn := a.Have(
				"which is the basis tensor of the placed word of q",
				"site_tensor_on(field_ring(K), «sites», site_word(field_ring(K), «placedLabels», «placedWord»(q)))",
				By(groupedOn, qAssigned, fr.placedWord.At(q)))
			rearOn := a.Have(
				"the rear word of q at r is a tensor on the sites too",
				"site_tensor_on(field_ring(K), «sites», «rearWord»(r, q))",
				By(qAssigned, fr.rearOnR))
			productOn := a.Have(
				"so their product is a tensor on the sites, with the pairs for its labels",
				"site_tensor_on(field_ring(K), "+
					"    «sites», "+
					"    site_product(field_ring(K), "+
					"        site_word(field_ring(K), «placedLabels», «placedWord»(q)), "+
					"        «rearWord»(r, q)))",
				By(placedOn, rearOn, site_tensor.ProductOn.Read(ring)))
			pairsFormat := a.Conjuncts(
				a.Unfolded(productOn, site_tensor.SiteTensorOnDef),
				"the sites are finitely many",
				"the pairs at a site are finitely many",
				"off the sites the pairs are the one label of zero",
				"the product's coefficients lie in K",
				"and vanish off the choices of pairs")
			pairLabel := a.Have(
				"a pair of labels of two sets is a label of their pairs",
				Statement{
					Binders: "∀L M:set(num → num). ∀u v:(num → num).",
					Hypotheses: []string{
						"u ∈ L",
						"v ∈ M",
					},
					Conclusion: "label_pair(u, v) ∈ {label_pair(l, m) | l, m | l ∈ L ∧ m ∈ M}",
				},
				BySets())
			finiteFormats := a.Have(
				"the marks and the pairs are finitely many at each site",
				"∀t:(num → real). finite(«marks»(t)) ∧ finite(«pairs»(t))",
				By(marksFinite, pairsFormat[1]))
			offFormats := a.Have(
				"and the one label of zero off the sites",
				"∀t:(num → real). t ∉ «sites» ⇒ «marks»(t) = {λk:num. 0} ∧ «pairs»(t) = {λk:num. 0}",
				By(marksOff, pairsFormat[2]))
			formatWords := a.Have(
				"the mark and the paired word of a member of P read labels of the two formats",
				"∀e:(num → num). ∀t:(num → real). e ∈ P ⇒ «mark»(e, t) ∈ «marks»(t) ∧ «pair»(e, t) ∈ «pairs»(t)",
				Derive(func(c *Argument) {
					e := c.FixAs[Fun[Nat, Nat]]("e")
					t := c.FixAs[Fun[Nat, Real]]("t")
					inP := c.Assume()
					marked := c.Have(
						"its mark is one of the marks",
						"«mark»(e, t) ∈ «marks»(t)",
						BySets(inP))
					pairedLabel := c.Have(
						"and its paired word pairs a label of each of the two formats",
						"«pair»(e, t) ∈ «pairs»(t)",
						By(
							inP,
							wordsIn.At(e, t),
							pairLabel.At(
								c.TermAs[Set[Fun[Nat, Nat]]]("«placedLabels»(t)"),
								c.TermAs[Set[Fun[Nat, Nat]]]("«rear»(r, t)"),
								c.TermAs[Fun[Nat, Nat]]("«placedWord»(e, t)"),
								c.TermAs[Fun[Nat, Nat]]("cone_rear_word(D, r, e, t)"))))
					c.Show(
						"the two memberships",
						By(marked, pairedLabel))
				}))
			determined := a.Have(
				"the mark of a member of P at a site determines its paired word there",
				Statement{
					Binders: "∀e f:(num → num). ∀t:(num → real).",
					Hypotheses: []string{
						"e ∈ P",
						"f ∈ P",
						"t ∈ «sites»",
						"«mark»(e, t) = «mark»(f, t)",
					},
					Conclusion: "«pair»(e, t) = «pair»(f, t)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("e")
					c.FixAs[Fun[Nat, Nat]]("f")
					c.FixAs[Fun[Nat, Real]]("t")
					given := c.Conjuncts(
						c.Assume(),
						"e is a member of P",
						"and so is f",
						"t is a site",
						"and the marks of e and f agree at t")
					sameLetters := c.Have(
						"equal marks have equal letter words",
						"W(e, t) = W(f, t)",
						By(
							given[3],
							site_tensor.LabelPairInjective.At(
								c.TermAs[Fun[Nat, Nat]]("W(e, t)"),
								c.TermAs[Fun[Nat, Nat]]("cone_rear_word(D, s, e, t)"),
								c.TermAs[Fun[Nat, Nat]]("W(f, t)"),
								c.TermAs[Fun[Nat, Nat]]("cone_rear_word(D, s, f, t)"))))
					sameRear := c.Have(
						"so the two have one rear word at r there",
						"cone_rear_word(D, r, e, t) = cone_rear_word(D, r, f, t)",
						By(given[0], given[1], sameLetters, rearPointsR, rearApart.At(r)))
					sameTap := c.Have(
						"and one placed tap word",
						"«placedWord»(e, t) = «placedWord»(f, t)",
						By(given[0], given[1], sameLetters, tapApart))
					c.Show(
						"and the paired word pairs the two",
						By(sameRear, sameTap))
				}))
			relabelled := a.Have(
				"so the paired words restrict from the marks, by one relabeling at each site",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    «sites», "+
					"    P, "+
					"    λe:(num → num). site_word(field_ring(K), «pairs», «pair»(e)), "+
					"    λe:(num → num). site_word(field_ring(K), «marks», «mark»(e)))",
				By(
					isField,
					unit,
					fr.finiteSites,
					finiteFormats,
					offFormats,
					formatWords,
					determined,
					At(simultaneous_restriction.SimultaneousRestrictionWords,
						K,
						ν,
						sites,
						P,
						a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«marks»"),
						a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«pairs»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«mark»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]]("«pair»"))))
			a.Show(
				"and, summed over P beside the grouped bodies, the sum of the paired words from that of the marks",
				By(
					isField,
					fr.sitesSelf,
					fr.finiteSites,
					fr.finiteP,
					nonempty,
					bodiesOnP,
					bodiesLabelsP,
					relabelled,
					At(simultaneous_restriction.SimultaneousRestrictionSum,
						K,
						ν,
						sites,
						sites,
						P,
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λe:(num → num). site_word(field_ring(K), «pairs», «pair»(e))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λe:(num → num). site_word(field_ring(K), «marks», «mark»(e))"),
						G)))

		})
		// The sum over P of the marks times the grouped bodies is the diagonal of the indicator of the
		// letter words against the tensor with rear taps at s.
		sumMarks := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀D:cone_context(A). " +
				"∀g:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀P:set(num → num). " +
				"∀W:((num → num) → (num → real) → num → num). " +
				"∀Z:(num → set(num → real)). " +
				"∀Y J:set(num → real). " +
				"∀n:num. " +
				"∀r s:real.",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"cone_context_on(K, ν, D)",
				"cone_level(K, D, n)",
				"&0 < s",
				"P ⊆ cone_assignments(D)",
				"P ≠ ∅",
				"finite(J)",
				"∀i:num. " +
					"    i < D.arity ⇒ " +
					"    Z(i) ⊆ J ∧ " +
					"    sector_rear_points(D.sector(i), s) ⊆ Z(i) ∧ " +
					"    sector_rear_points(D.sector(i), r) ⊆ Z(i)",
				"Y ⊆ J",
				"b ∈ Y",
				"∀x:(num → num). ∀d:(num → real). x ∈ P ∧ d ∉ J ⇒ W(x, d) = λk:num. 0",
				"∀x y:(num → num). ∀d:(num → real). " +
					"    x ∈ P ∧ y ∈ P ∧ d ∈ J ⇒ " +
					"    (W(x, d) = W(y, d) ⇔ (∀i:num. i < D.arity ∧ d ∈ Z(i) ⇒ x(i) = y(i)) ∧ (d ∈ Y ⇒ g(x) = g(y)))",
			},
			Conclusion: "simultaneous_restriction(K, ν, «sites», {0}, λi:num. «diagonal», λi:num. «source»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			D *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			P *Expr[Set[Fun[Nat, Nat]]],
			W *Expr[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]],
			Z *Arrow[Nat, Set[Fun[Nat, Real]]],
			Y *Expr[Set[Fun[Nat, Real]]],
			J *Expr[Set[Fun[Nat, Real]]],
			n *Expr[Nat],
			r *Expr[Real],
			s *Expr[Real],
			isField, unit, context, level, positive, inAssignments, nonempty, finiteJ, shared, inJ, tapAt, offJ, tells Fact,
		) {
			fr := frame(
				a,
				K,
				ν,
				D,
				g,
				b,
				P,
				J,
				n,
				r,
				s,
				isField,
				context,
				level,
				inAssignments,
				finiteJ,
				shared,
				inJ,
				tapAt)
			_, rearPointsS, rearApart := rearWordsApart(a, D, shared, tells)
			sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
			assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)")
			G := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«grouped»")
			rearLabelS := a.Have(
				"the rear word at s of an assignment reads one of the rear words at each site",
				Statement{
					Binders: "∀x:(num → num). ∀t:(num → real).",
					Hypotheses: []string{
						"x ∈ cone_assignments(D)",
					},
					Conclusion: "cone_rear_word(D, s, x, t) ∈ «rear»(s, t)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("x")
					c.FixAs[Fun[Nat, Real]]("t")
					assigned := c.Assume()
					c.Show(
						"its own",
						BySets(assigned))
				}))
			rearInjective := a.Have(
				"the rear words at the positive radius s tell the assignments apart",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(D)",
						"y ∈ cone_assignments(D)",
						"cone_rear_word(D, s, x) = cone_rear_word(D, s, y)",
					},
					Conclusion: "x = y",
				},
				By(positive, cone_value.ConeRearWordInjective))
			lettersOff := a.Have(
				"off the sites, so off J, the letter words of P are zero",
				"∀x:(num → num). ∀t:(num → real). x ∈ P ∧ t ∉ «sites» ⇒ W(x, t) = λk:num. 0",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]("x")
					c.FixAs[Fun[Nat, Real]]("t")
					given := c.Conjuncts(
						c.Assume(),
						"x is a member of P",
						"and t is no site")
					outside := c.Have(
						"t is not in J",
						"t ∉ J",
						BySets(given[1]))
					c.Show(
						"where the letter words vanish",
						By(given[0], outside, offJ))
				}))
			rearShared := a.Have(
				"members of P with one letter word at a site have one rear word at s there",
				Statement{
					Binders: "∀x y:(num → num). ∀t:(num → real).",
					Hypotheses: []string{
						"x ∈ P",
						"y ∈ P",
						"W(x, t) = W(y, t)",
					},
					Conclusion: "cone_rear_word(D, s, x, t) = cone_rear_word(D, s, y, t)",
				},
				By(rearPointsS, rearApart.At(s)))
			diagonal := a.Have(
				"the sum of the marks times the bodies restricts "+
					"from the indicator times the sum over all assignments",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    «sites», "+
					"    {0}, "+
					"    λi:num. «diagonal», "+
					"    λi:num. "+
					"        site_product(field_ring(K), "+
					"            site_indicator(field_ring(K), P, W), "+
					"            site_family_sum(field_ring(K), "+
					"                cone_assignments(D), "+
					"                λx:(num → num). site_product(field_ring(K), «grouped»(x), «rearWord»(s, x)))))",
				By(
					isField,
					unit,
					fr.finiteSites,
					fr.finitelyMany,
					inAssignments,
					nonempty,
					fr.groupedOn,
					fr.groupedFormat,
					fr.rearFiniteS,
					fr.rearOffS,
					rearLabelS,
					rearInjective,
					lettersOff,
					rearShared,
					At(simultaneous_restriction.SimultaneousRestrictionIndicatorDiagonal,
						K,
						ν,
						sites,
						P,
						assignments,
						W,
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]](
							"λx:(num → num). cone_rear_word(D, s, x)"),
						a.TermAs[Fun[Fun[Nat, Real], Set[Fun[Nat, Nat]]]]("«rear»(s)"),
						G)))
			a.Show(
				"and that sum is the untapped tensor with rear taps at s",
				By(diagonal, cone_value.ConeBackedTruncation.At(K, D, n, s)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			D *Expr[ConeContext[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			P *Expr[Set[Fun[Nat, Nat]]],
			W *Expr[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Fun[Nat, Nat]]],
			Z *Arrow[Nat, Set[Fun[Nat, Real]]],
			Y *Expr[Set[Fun[Nat, Real]]],
			J *Expr[Set[Fun[Nat, Real]]],
			n *Expr[Nat],
			r *Expr[Real],
			s *Expr[Real],
			isField, unit, context, level, positive, inAssignments, nonempty, finiteJ, shared, inJ, tapAt, offJ, tells Fact,
		) {
			sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
			single := a.TermAs[Set[Nat]]("{0}")
			partFamily := a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «part»")
			toSplit := a.Have(
				"the part restricts from the grouped bodies times the placed tap words, beside the rear words",
				"simultaneous_restriction(K, ν, «sites», {0}, λi:num. «part», λi:num. «split»)",
				By(
					isField,
					unit,
					context,
					level,
					inAssignments,
					nonempty,
					finiteJ,
					shared,
					inJ,
					tapAt,
					At(splitTerms, K, ν, D, g, b, P, W, Z, Y, J, n, r, s)))
			toFused := a.Have(
				"that sum restricts from the sum of the paired words times the bodies",
				"simultaneous_restriction(K, ν, «sites», {0}, λi:num. «split», λi:num. «fused»)",
				By(
					isField,
					unit,
					context,
					level,
					inAssignments,
					nonempty,
					finiteJ,
					shared,
					inJ,
					tapAt,
					At(fuseWords, K, ν, D, g, b, P, W, Z, Y, J, n, r, s)))
			toDiagonal := a.Have(
				"the sum of the paired words from that of the marks",
				"simultaneous_restriction(K, ν, «sites», {0}, λi:num. «fused», λi:num. «diagonal»)",
				By(
					isField,
					unit,
					context,
					level,
					inAssignments,
					nonempty,
					finiteJ,
					shared,
					inJ,
					tapAt,
					offJ,
					tells,
					At(readMarks, K, ν, D, g, b, P, W, Z, Y, J, n, r, s)))
			toSource := a.Have(
				"and the sum of the marks is the indicator of the letter "+
					"words times the untapped tensor with rear taps at s",
				"simultaneous_restriction(K, ν, «sites», {0}, λi:num. «diagonal», λi:num. «source»)",
				By(
					isField,
					unit,
					context,
					level,
					positive,
					inAssignments,
					nonempty,
					finiteJ,
					shared,
					inJ,
					tapAt,
					offJ,
					tells,
					At(sumMarks, K, ν, D, g, b, P, W, Z, Y, J, n, r, s)))
			a.Show(
				"the four restrictions compose",
				By(
					toSplit,
					toFused,
					toDiagonal,
					toSource,
					At(simultaneous_restriction.SimultaneousRestrictionCompose,
						K,
						ν,
						sites,
						single,
						partFamily,
						a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «split»"),
						a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «fused»")),
					At(simultaneous_restriction.SimultaneousRestrictionCompose,
						K,
						ν,
						sites,
						single,
						partFamily,
						a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «fused»"),
						a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «diagonal»")),
					At(simultaneous_restriction.SimultaneousRestrictionCompose,
						K,
						ν,
						sites,
						single,
						partFamily,
						a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «diagonal»"),
						a.TermAs[Fun[Nat, SiteTensor[A, Fun[Nat, Real]]]]("λi:num. «source»"))))
		})
	}),
})}
