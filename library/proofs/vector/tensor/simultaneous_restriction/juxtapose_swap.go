// juxtapose_swap.go — two families of tensors set side by side in one order and in the other, each
// leg keeping its site, are simultaneous restrictions of each other; and so are two families set side
// by side after a third, in one order and in the other.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupJuxtaposeSwap — two families of tensors on numbered legs, each with common labels, the first on
// its m legs placed by v and the second on its n legs placed by w, all at sites of S: the second
// family set before the first and the first set before the second, each leg at its own site, grouped
// at the sites, are simultaneous restrictions of each other. Each grouped juxtaposition restricts to
// and from the product of the two blocks' groupings in its order (GroupJuxtaposeProduct), and the
// products in the two orders restrict to each other (SimultaneousRestrictionProductSwap).
var GroupJuxtaposeSwap = groupJuxtaposeSwapThm{family.Add(registry.ProofEntry{
	Name: "GroupJuxtaposeSwap",
	Key:  "prop_e4207930e39e7bf6",
	Reading: "Exchanging the two blocks of legs of a juxtaposition, each leg keeping " +
		"its site, is a renaming of labels at each site, the same for every member.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀T U:(D → site_tensor(A, num)). " +
			"∀v w:(num → B). " +
			"∀m n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(S)",
			"image(v, {j:num | j < m}) ⊆ S",
			"image(w, {j:num | j < n}) ⊆ S",
			"∀e:D. " +
				"    e ∈ E ⇒ " +
				"    site_tensor_on(field_ring(K), {j:num | j < m}, T(e)) ∧ " +
				"    site_tensor_on(field_ring(K), {j:num | j < n}, U(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ T(d).labels = T(e).labels ∧ U(d).labels = U(e).labels",
		},
		Conclusion: "mutual_simultaneous_restriction(K, ν, S, E, «UT», «TU»)",
		Abbrev: Abbrev{
			// U before T and T before U, each leg at its own site, grouped at the sites.
			{Name: "UT", Text: "λe:D. " +
				"    site_group(field_ring(K), " +
				"        site_juxtapose(field_ring(K), n, U(e), T(e)), " +
				"        λj:num. COND(j < n, w(j), v(j - n)))"},
			{Name: "TU", Text: "λe:D. " +
				"    site_group(field_ring(K), " +
				"        site_juxtapose(field_ring(K), m, T(e), U(e)), " +
				"        λj:num. COND(j < m, v(j), w(j - m)))"},
			// The products of the two blocks' groupings, U's first and T's first.
			{Name: "productUT", Text: "λe:D. " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), U(e), w), " +
				"        site_group(field_ring(K), T(e), v))"},
			{Name: "productTU", Text: "λe:D. " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), T(e), v), " +
				"        site_group(field_ring(K), U(e), w))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S *Expr[Set[B]],
		finiteS Fact,
		E *Expr[Set[D]],
		T, U *Arrow[D, SiteTensor[A, Nat]],
		v, w *Arrow[Nat, B],
		m, n *Expr[Nat],
		firstSites, secondSites, onLegs, formats Fact,
	) {
		groupsOn := a.Have(
			"each block grouped at its sites is a tensor on S",
			Statement{
				Binders:    "∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "site_tensor_on(field_ring(K), S, site_group(field_ring(K), T(e), v)) ∧ " +
					"site_tensor_on(field_ring(K), S, site_group(field_ring(K), U(e), w))",
			},
			By(
				finiteS,
				onLegs,
				firstSites,
				secondSites,
				index_placement.GroupOn.Read(field.RingOn.Read(isField)),
				site_tensor.OnMono))
		groupFormats := a.Have(
			"and each block's grouping carries one format",
			Statement{
				Binders:    "∀d e:D.",
				Hypotheses: []string{"d ∈ E", "e ∈ E"},
				Conclusion: "site_group(field_ring(K), T(d), v).labels = " +
					"site_group(field_ring(K), T(e), v).labels ∧ " +
					"site_group(field_ring(K), U(d), w).labels = site_group(field_ring(K), U(e), w).labels",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[D]("d")
				e := b.FixAs[D]("e")
				indices := b.Assume()
				ops := b.Term("field_ring(K)")
				b.Show(
					"a grouping reads only the labels of the tensor it groups",
					By(
						indices,
						formats.At(d, e),
						At(index_placement.GroupSameLabels, ops, b.Term("T(d)"), b.Term("T(e)"), v),
						At(index_placement.GroupSameLabels, ops, b.Term("U(d)"), b.Term("U(e)"), w)))
			}))
		groupedT := a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), T(e), v)")
		groupedU := a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), U(e), w)")
		swapped := a.Have(
			"the products of the two groupings in the two orders restrict to each other",
			"mutual_simultaneous_restriction(K, ν, S, E, «productUT», «productTU»)",
			Unfold(MutualSimultaneousRestrictionDef),
			By(
				isField,
				oneIntegral,
				groupFormats,
				groupsOn,
				At(SimultaneousRestrictionProductSwap, K, ν, S, E, groupedU, groupedT),
				At(SimultaneousRestrictionProductSwap, K, ν, S, E, groupedT, groupedU)))
		throughUT := a.Have(
			"U before T, grouped, and the product of U's grouping by T's restrict to each other",
			"mutual_simultaneous_restriction(K, ν, S, E, «UT», «productUT»)",
			By(
				isField,
				oneIntegral,
				finiteS,
				firstSites,
				secondSites,
				onLegs,
				formats,
				At(GroupJuxtaposeProduct, K, ν, S, E, U, T, w, v, n, m)))
		throughTU := a.Have(
			"and so do T before U, grouped, and the product of T's grouping by U's",
			"mutual_simultaneous_restriction(K, ν, S, E, «TU», «productTU»)",
			By(
				isField,
				oneIntegral,
				finiteS,
				firstSites,
				secondSites,
				onLegs,
				formats,
				At(GroupJuxtaposeProduct, K, ν, S, E, T, U, v, w, m, n)))
		fromUT := a.Unfolded(throughUT, MutualSimultaneousRestrictionDef)
		products := a.Unfolded(swapped, MutualSimultaneousRestrictionDef)
		fromTU := a.Unfolded(throughTU, MutualSimultaneousRestrictionDef)
		a.Show(
			"each order, grouped, passes to its product, to the product swapped, and on to the other order",
			Simp(Fwd(MutualSimultaneousRestrictionDef)),
			SplitConj(
				Case(
					"from T before U to U before T",
					By(fromUT, products, fromTU, SimultaneousRestrictionCompose)),
				Case(
					"and back",
					By(fromUT, products, fromTU, SimultaneousRestrictionCompose))))
	}),
})}

// GroupJuxtaposeSwapAfter — three families of tensors on numbered legs, each with common labels, on l, m
// and n legs placed by s, v and w at sites of S: O's legs first and then U's before T's, and O's legs
// first and then T's before U's, each leg at its own site, grouped at the sites, are simultaneous
// restrictions of each other. Each grouped juxtaposition restricts to and from the product of O's
// grouping by the pair after it, grouped (GroupJuxtaposeProduct); the pairs U, T and T, U grouped
// restrict to each other (GroupJuxtaposeSwap) and O's grouping restricts from itself, so the two
// products restrict to each other (SimultaneousRestrictionProduct).
var GroupJuxtaposeSwapAfter = groupJuxtaposeSwapAfterThm{family.Add(registry.ProofEntry{
	Name: "GroupJuxtaposeSwapAfter",
	Key:  "prop_c8df432c73dd4d1b",
	Reading: "Exchanging two blocks of legs that stand after a third, each leg " +
		"keeping its site, is a renaming of labels at each site, the same for every member.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀O T U:(D → site_tensor(A, num)). " +
			"∀s v w:(num → B). " +
			"∀l m n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(S)",
			"image(s, {j:num | j < l}) ⊆ S",
			"image(v, {j:num | j < m}) ⊆ S",
			"image(w, {j:num | j < n}) ⊆ S",
			"∀e:D. " +
				"    e ∈ E ⇒ " +
				"    site_tensor_on(field_ring(K), {j:num | j < l}, O(e)) ∧ " +
				"    site_tensor_on(field_ring(K), {j:num | j < m}, T(e)) ∧ " +
				"    site_tensor_on(field_ring(K), {j:num | j < n}, U(e))",
			"∀d e:D. " +
				"    d ∈ E ∧ e ∈ E ⇒ " +
				"    O(d).labels = O(e).labels ∧ T(d).labels = T(e).labels ∧ U(d).labels = U(e).labels",
		},
		Conclusion: "mutual_simultaneous_restriction(K, ν, S, E, «afterUT», «afterTU»)",
		Abbrev: Abbrev{
			// The sites of the legs of the pair U, T and of the pair T, U.
			{Name: "wv", Text: "λj:num. COND(j < n, w(j), v(j - n))"},
			{Name: "vw", Text: "λj:num. COND(j < m, v(j), w(j - m))"},
			// The sites of the legs with O's first and then those of either pair.
			{Name: "sitesUT", Text: "λj:num. COND(j < l, s(j), COND(j - l < n, w(j - l), v(j - l - n)))"},
			{Name: "sitesTU", Text: "λj:num. COND(j < l, s(j), COND(j - l < m, v(j - l), w(j - l - m)))"},
			// O before either pair, grouped at the sites.
			{Name: "afterUT", Text: "λe:D. " +
				"    site_group(field_ring(K), " +
				"        site_juxtapose(field_ring(K), l, O(e), site_juxtapose(field_ring(K), n, U(e), T(e))), " +
				"        «sitesUT»)"},
			{Name: "afterTU", Text: "λe:D. " +
				"    site_group(field_ring(K), " +
				"        site_juxtapose(field_ring(K), l, O(e), site_juxtapose(field_ring(K), m, T(e), U(e))), " +
				"        «sitesTU»)"},
			// O's grouping, each pair grouped, and the products of O's grouping by them.
			{Name: "groupedO", Text: "λe:D. site_group(field_ring(K), O(e), s)"},
			{Name: "pairUT", Text: "λe:D. " +
				"    site_group(field_ring(K), site_juxtapose(field_ring(K), n, U(e), T(e)), «wv»)"},
			{Name: "pairTU", Text: "λe:D. " +
				"    site_group(field_ring(K), site_juxtapose(field_ring(K), m, T(e), U(e)), «vw»)"},
			{Name: "productUT", Text: "λe:D. " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), O(e), s), " +
				"        site_group(field_ring(K), site_juxtapose(field_ring(K), n, U(e), T(e)), «wv»))"},
			{Name: "productTU", Text: "λe:D. " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), O(e), s), " +
				"        site_group(field_ring(K), site_juxtapose(field_ring(K), m, T(e), U(e)), «vw»))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S *Expr[Set[B]],
		finiteS Fact,
		E *Expr[Set[D]],
		O, T, U *Arrow[D, SiteTensor[A, Nat]],
		s, v, w *Arrow[Nat, B],
		l, m, n *Expr[Nat],
		sitesO, sitesT, sitesU, onLegs, formats Fact,
	) {
		ring := field.RingOn.Read(isField)
		ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		pairsOn := a.Have(
			"either pair of the last two blocks, set side by side, is a tensor on its legs",
			Statement{
				Binders:    "∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    {j:num | j < n + m}, " +
					"    site_juxtapose(field_ring(K), n, U(e), T(e))) ∧ " +
					"site_tensor_on(field_ring(K), {j:num | j < m + n}, site_juxtapose(field_ring(K), m, T(e), U(e)))",
			},
			By(onLegs, tensor_family.SiteJuxtaposeOn.Read(ring)))
		pairFormats := a.Have(
			"and carries one format, its blocks having one",
			Statement{
				Binders:    "∀d e:D.",
				Hypotheses: []string{"d ∈ E", "e ∈ E"},
				Conclusion: "site_juxtapose(field_ring(K), n, U(d), T(d)).labels = " +
					"site_juxtapose(field_ring(K), n, U(e), T(e)).labels ∧ " +
					"site_juxtapose(field_ring(K), m, T(d), U(d)).labels = " +
					"site_juxtapose(field_ring(K), m, T(e), U(e)).labels",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[D]("d")
				e := b.FixAs[D]("e")
				both := b.Assume()
				b.Show(
					"a juxtaposition reads the labels of its blocks",
					Simp(Fwd(tensor_family.SiteJuxtaposeDef), Fwd(site_tensor.SiteLabelsDef)),
					By(both, formats.At(d, e)))
			}))
		pastFirst := a.Have(
			"a leg of either pair past the first block's legs is a leg of the second",
			"∀j:num. (j < n + m ∧ ¬(j < n) ⇒ j - n < m) ∧ (j < m + n ∧ ¬(j < m) ⇒ j - m < n)",
			ByArith())
		pairSites := a.Have(
			"so the legs of either pair stand at sites of S",
			"image(«wv», {j:num | j < n + m}) ⊆ S ∧ image(«vw», {j:num | j < m + n}) ⊆ S",
			BySets(pastFirst, sitesT, sitesU))
		firstProduct := a.Have(
			"O with U before T, grouped, and O's grouping times the pair U, T grouped restrict to each other",
			"mutual_simultaneous_restriction(K, ν, S, E, «afterUT», «productUT»)",
			By(
				isField,
				oneIntegral,
				finiteS,
				sitesO,
				pairSites,
				onLegs,
				pairsOn,
				formats,
				pairFormats,
				At(
					GroupJuxtaposeProduct,
					K,
					ν,
					S,
					E,
					O,
					a.TermAs[Fun[D, SiteTensor[A, Nat]]]("λe:D. site_juxtapose(field_ring(K), n, U(e), T(e))"),
					s,
					a.TermAs[Fun[Nat, B]]("«wv»"),
					l,
					a.TermAs[Nat]("n + m"))))
		lastProduct := a.Have(
			"and so do O with T before U, grouped, and O's grouping times the pair T, U grouped",
			"mutual_simultaneous_restriction(K, ν, S, E, «afterTU», «productTU»)",
			By(
				isField,
				oneIntegral,
				finiteS,
				sitesO,
				pairSites,
				onLegs,
				pairsOn,
				formats,
				pairFormats,
				At(
					GroupJuxtaposeProduct,
					K,
					ν,
					S,
					E,
					O,
					a.TermAs[Fun[D, SiteTensor[A, Nat]]]("λe:D. site_juxtapose(field_ring(K), m, T(e), U(e))"),
					s,
					a.TermAs[Fun[Nat, B]]("«vw»"),
					l,
					a.TermAs[Nat]("m + n"))))
		groupedOOn := a.Have(
			"O's grouping is a tensor on S",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, site_group(field_ring(K), O(e), s))",
			By(finiteS, onLegs, sitesO, index_placement.GroupOn.Read(ring), site_tensor.OnMono))
		groupFormats := a.Have(
			"O's grouping and either pair grouped each carry one format",
			Statement{
				Binders:    "∀d e:D.",
				Hypotheses: []string{"d ∈ E", "e ∈ E"},
				Conclusion: "site_group(field_ring(K), O(d), s).labels = " +
					"site_group(field_ring(K), O(e), s).labels ∧ " +
					"«pairUT»(d).labels = «pairUT»(e).labels ∧ " +
					"«pairTU»(d).labels = «pairTU»(e).labels",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[D]("d")
				e := b.FixAs[D]("e")
				both := b.Assume()
				b.Show(
					"a grouping reads the labels of the tensor it groups",
					By(
						both,
						formats.At(d, e),
						pairFormats.At(d, e),
						At(
							index_placement.GroupSameLabels,
							ops,
							b.TermAs[SiteTensor[A, Nat]]("O(d)"),
							b.TermAs[SiteTensor[A, Nat]]("O(e)"),
							s),
						At(
							index_placement.GroupSameLabels,
							ops,
							b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), n, U(d), T(d))"),
							b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), n, U(e), T(e))"),
							b.TermAs[Fun[Nat, B]]("«wv»")),
						At(
							index_placement.GroupSameLabels,
							ops,
							b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), m, T(d), U(d))"),
							b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), m, T(e), U(e))"),
							b.TermAs[Fun[Nat, B]]("«vw»"))))
			}))
		groupedO := a.TermAs[Fun[D, SiteTensor[A, B]]]("«groupedO»")
		ownGrouping := a.Have(
			"O's grouping restricts from itself, by no map at all",
			"simultaneous_restriction(K, ν, S, E, «groupedO», «groupedO»)",
			By(groupedOOn, At(SimultaneousRestrictionRefl, K, ν, S, E, groupedO, groupedO)))
		pairSwap := a.Have(
			"the pairs U before T and T before U, grouped, restrict to each other",
			"mutual_simultaneous_restriction(K, ν, S, E, «pairUT», «pairTU»)",
			By(
				isField,
				oneIntegral,
				finiteS,
				sitesT,
				sitesU,
				onLegs,
				formats,
				At(GroupJuxtaposeSwap, K, ν, S, E, T, U, v, w, m, n)))
		pairUT := a.TermAs[Fun[D, SiteTensor[A, B]]]("«pairUT»")
		pairTU := a.TermAs[Fun[D, SiteTensor[A, B]]]("«pairTU»")
		pairs := a.Unfolded(pairSwap, MutualSimultaneousRestrictionDef)
		products := a.Have(
			"so O's grouping times either pair grouped restricts to O's grouping times the other",
			"mutual_simultaneous_restriction(K, ν, S, E, «productUT», «productTU»)",
			Simp(Fwd(MutualSimultaneousRestrictionDef)),
			By(
				isField,
				oneIntegral,
				ownGrouping,
				pairs,
				groupFormats,
				At(SimultaneousRestrictionProduct, K, ν, S, E, groupedO, groupedO, pairUT, pairTU),
				At(SimultaneousRestrictionProduct, K, ν, S, E, groupedO, groupedO, pairTU, pairUT)))
		fromUT := a.Unfolded(firstProduct, MutualSimultaneousRestrictionDef)
		across := a.Unfolded(products, MutualSimultaneousRestrictionDef)
		fromTU := a.Unfolded(lastProduct, MutualSimultaneousRestrictionDef)
		a.Show(
			"each juxtaposition, grouped, passes to its product, to the other product, and on to the other",
			Simp(Fwd(MutualSimultaneousRestrictionDef)),
			SplitConj(
				Case(
					"from O with T before U to O with U before T",
					By(fromUT, across, fromTU, SimultaneousRestrictionCompose)),
				Case(
					"and back",
					By(fromUT, across, fromTU, SimultaneousRestrictionCompose))))
	}),
})}
