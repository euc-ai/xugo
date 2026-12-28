// index_sets.go — simultaneous restrictions under changes of the index set and of the sites: a
// restriction holds for each member, along a reindexing, on a larger set of sites, and with the
// target's format; labels off the sites are kept; and the sites of a family can be renamed.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionMember — a simultaneous restriction of two families restricts each member
// of the first to the same member of the second: Y(d) is a tensor on S, families that agree on the
// index set have the same member at d, and one site map applied to every member is that map applied
// to the member at d, so being a restriction of Y(d) at d passes back along the restriction of the
// families.
var SimultaneousRestrictionMember = simultaneousRestrictionMemberThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionMember",
	Key:  "prop_7881fa8dbc57e3c2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, B)). " +
			"∀d:D.",
		Hypotheses: []string{
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"d ∈ E",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λe:num. X(d), λe:num. Y(d))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		d *Expr[D],
		restricted, member Fact,
	) {
		one := a.TermAs[Set[Nat]]("{0}")
		atD := a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. Y(d)")
		sourceOn := a.Have(
			"Y(d) is a tensor on S",
			"∀e:num. e ∈ {0} ⇒ site_tensor_on(field_ring(K), S, Y(d))",
			By(restricted, member, SimultaneousRestrictionSourceOn))
		atY := a.Have(
			"Y(d) restricts from itself",
			"simultaneous_restriction(K, ν, S, {0}, λe:num. Y(d), λe:num. Y(d))",
			By(sourceOn, At(SimultaneousRestrictionRefl, K, ν, S, one, atD, atD)))
		onIndexSet := a.Have(
			"families that agree on E have the same member at d",
			Statement{
				Binders: "∀U V:(D → site_tensor(A, B)).",
				Hypotheses: []string{
					"∀e:D. e ∈ E ⇒ U(e) = V(e)",
					"simultaneous_restriction(K, ν, S, {0}, λe:num. V(d), λe:num. Y(d))",
				},
				Conclusion: "simultaneous_restriction(K, ν, S, {0}, λe:num. U(d), λe:num. Y(d))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("U")
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				given := b.Conjuncts(
					b.Assume(),
					"U and V agree on E",
					"V(d) restricts from Y(d)")
				agree, fromV := given[0], given[1]
				same := b.Have(
					"U(d) is V(d)",
					"U(d) = V(d)",
					By(agree, member))
				b.Show(
					"so U(d) restricts from Y(d)",
					same.Rw(),
					By(fromV))
			}))
		mapped := a.Have(
			"one site map applied to every member is that map applied to the member at d",
			Statement{
				Binders: "∀V:(D → site_tensor(A, B)). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{
					"s ∈ S",
					"finite(L)",
					"∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)",
					"simultaneous_restriction(K, ν, S, {0}, λe:num. V(d), λe:num. Y(d))",
				},
				Conclusion: "simultaneous_restriction(K, " +
					"    ν, " +
					"    S, " +
					"    {0}, " +
					"    λe:num. site_map(field_ring(K), s, L, M, V(d)), " +
					"    λe:num. Y(d))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				s := b.FixAs[B]("s")
				L := b.FixAs[Set[Fun[Nat, Nat]]]("L")
				M := b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
				b.Show(
					"the map at s applied to V(d)",
					By(
						b.Assume(),
						At(
							SimultaneousRestrictionMap,
							K,
							ν,
							S,
							one,
							s,
							L,
							M,
							b.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. site_map(field_ring(K), s, L, M, V(d))"),
							b.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. V(d)"),
							atD)))
			}))
		a.Show(
			"being a restriction of Y(d) at d passes back along the restriction of the families, from Y to X",
			By(
				onIndexSet,
				mapped,
				restricted,
				atY,
				At(
					SimultaneousRestrictionInduction,
					K,
					ν,
					S,
					E,
					a.TermAs[Set[Fun[D, SiteTensor[A, B]]]](
						"λU:(D → site_tensor(A, B)). simultaneous_restriction(K, ν, S, {0}, λe:num. U(d), λe:num. Y(d))"),
					X,
					Y)))
	}),
})}

// SimultaneousRestrictionReindex — a simultaneous integral restriction over the index set F gives
// one over any index set E sent into F, the families read along the map: families that agree on F
// agree along the map on E, and one site map applied to every member of a family over F is that map
// applied to every member read along the map, so being a restriction of Y read along the map passes
// back along the restriction over F.
var SimultaneousRestrictionReindex = simultaneousRestrictionReindexThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionReindex",
	Key:  "prop_69a84e53dc28ddc8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(C). " +
			"∀F:set(D). " +
			"∀f:(C → D). " +
			"∀X Y:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"∀e:C. e ∈ E ⇒ f(e) ∈ F",
			"simultaneous_restriction(K, ν, S, F, X, Y)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, E, λe:C. X(f(e)), λe:C. Y(f(e)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[C]],
		F *Expr[Set[D]],
		f *Arrow[C, D],
		into Fact,
		X, Y *Arrow[D, SiteTensor[A, B]],
		restricted Fact,
	) {
		alongY := a.TermAs[Fun[C, SiteTensor[A, B]]]("λe:C. Y(f(e))")
		sourceOn := a.Have(
			"the members of Y at the images of E are tensors on S",
			"∀e:C. e ∈ E ⇒ site_tensor_on(field_ring(K), S, Y(f(e)))",
			By(restricted, into, SimultaneousRestrictionSourceOn))
		atY := a.Have(
			"Y read along f restricts from itself",
			"simultaneous_restriction(K, ν, S, E, λe:C. Y(f(e)), λe:C. Y(f(e)))",
			By(sourceOn, At(SimultaneousRestrictionRefl, K, ν, S, E, alongY, alongY)))
		onIndexSet := a.Have(
			"families that agree on F agree along f on E, where a restriction reads them",
			Statement{
				Binders: "∀U V:(D → site_tensor(A, B)).",
				Hypotheses: []string{
					"∀e:D. e ∈ F ⇒ U(e) = V(e)",
					"simultaneous_restriction(K, ν, S, E, λe:C. V(f(e)), λe:C. Y(f(e)))",
				},
				Conclusion: "simultaneous_restriction(K, ν, S, E, λe:C. U(f(e)), λe:C. Y(f(e)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("U")
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				given := b.Conjuncts(
					b.Assume(),
					"U and V agree on F",
					"V read along f restricts from Y read along f")
				agree, alongV := given[0], given[1]
				b.Show(
					"U read along f replaces V read along f",
					By(
						agree,
						into,
						alongV,
						At(
							SimultaneousRestrictionOnIndexSet,
							K,
							ν,
							S,
							E,
							b.TermAs[Fun[C, SiteTensor[A, B]]]("λe:C. V(f(e))"),
							alongY,
							b.TermAs[Fun[C, SiteTensor[A, B]]]("λe:C. U(f(e))"),
							alongY)))
			}))
		mapped := a.Have(
			"one site map applied to every member over F is that map applied to every member read along f",
			Statement{
				Binders: "∀V:(D → site_tensor(A, B)). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{
					"s ∈ S",
					"finite(L)",
					"∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)",
					"simultaneous_restriction(K, ν, S, E, λe:C. V(f(e)), λe:C. Y(f(e)))",
				},
				Conclusion: "simultaneous_restriction(K, " +
					"    ν, " +
					"    S, " +
					"    E, " +
					"    λe:C. site_map(field_ring(K), s, L, M, V(f(e))), " +
					"    λe:C. Y(f(e)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				s := b.FixAs[B]("s")
				L := b.FixAs[Set[Fun[Nat, Nat]]]("L")
				M := b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
				b.Show(
					"the map at s applied to every member of V read along f",
					By(
						b.Assume(),
						At(
							SimultaneousRestrictionMap,
							K,
							ν,
							S,
							E,
							s,
							L,
							M,
							b.TermAs[Fun[C, SiteTensor[A, B]]]("λe:C. site_map(field_ring(K), s, L, M, V(f(e)))"),
							b.TermAs[Fun[C, SiteTensor[A, B]]]("λe:C. V(f(e))"),
							alongY)))
			}))
		a.Show(
			"being a restriction of Y read along f passes back along the restriction over F, from Y to X",
			By(
				onIndexSet,
				mapped,
				restricted,
				atY,
				At(
					SimultaneousRestrictionInduction,
					K,
					ν,
					S,
					F,
					a.TermAs[Set[Fun[D, SiteTensor[A, B]]]](
						"λU:(D → site_tensor(A, B)). simultaneous_restriction(K, ν, S, E, λe:C. U(f(e)), λe:C. Y(f(e)))"),
					X,
					Y)))
	}),
})}

// SimultaneousRestrictionSites — a simultaneous integral restriction on the sites S is one on every
// finite set of sites containing S: the source's members are tensors on the larger set, and a map at
// a site of S is a map at a site of the larger set, so being a restriction of the source on the
// larger set passes back along the restriction on S.
var SimultaneousRestrictionSites = simultaneousRestrictionSitesThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionSites",
	Key:  "prop_bb7a7721a04bab69",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S T:set(B). ∀E:set(D). ∀X Y:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"S ⊆ T",
			"finite(T)",
			"simultaneous_restriction(K, ν, S, E, X, Y)",
		},
		Conclusion: "simultaneous_restriction(K, ν, T, E, X, Y)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S, T *Expr[Set[B]],
		inside, finiteT Fact,
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		restricted Fact,
	) {
		onT := a.Have(
			"the members of Y are tensors on S, so on the finite set T containing S",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), T, Y(e))",
			By(restricted, SimultaneousRestrictionSourceOn, inside, finiteT, site_tensor.OnMono))
		atY := a.Have(
			"Y restricts from itself on T",
			"simultaneous_restriction(K, ν, T, E, Y, Y)",
			By(onT, At(SimultaneousRestrictionRefl, K, ν, T, E, Y, Y)))
		onIndexSet := a.Have(
			"a restriction of Y on T reads its family on E only",
			Statement{
				Binders: "∀U V:(D → site_tensor(A, B)).",
				Hypotheses: []string{
					"∀e:D. e ∈ E ⇒ U(e) = V(e)",
					"simultaneous_restriction(K, ν, T, E, V, Y)",
				},
				Conclusion: "simultaneous_restriction(K, ν, T, E, U, Y)",
			},
			Derive(func(b *Argument) {
				U := b.FixAs[Fun[D, SiteTensor[A, B]]]("U")
				V := b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				b.Show(
					"U replaces V, which it agrees with on E",
					By(b.Assume(), SimultaneousRestrictionOnIndexSet.At(K, ν, T, E, V, Y, U, Y)))
			}))
		mapped := a.Have(
			"an integral map at a site of S is one at a site of T, and keeps a restriction of Y on T",
			Statement{
				Binders: "∀V:(D → site_tensor(A, B)). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{
					"s ∈ S",
					"finite(L)",
					"∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)",
					"simultaneous_restriction(K, ν, T, E, V, Y)",
				},
				Conclusion: "simultaneous_restriction(K, ν, T, E, λe:D. site_map(field_ring(K), s, L, M, V(e)), Y)",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				s := b.FixAs[B]("s")
				L := b.FixAs[Set[Fun[Nat, Nat]]]("L")
				M := b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
				given := b.Assume()
				siteOfT := b.Have(
					"s is a site of T",
					"s ∈ T",
					BySets(given, inside))
				b.Show(
					"the map at s applied to every member of V",
					By(
						given,
						siteOfT,
						At(
							SimultaneousRestrictionMap,
							K,
							ν,
							T,
							E,
							s,
							L,
							M,
							b.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_map(field_ring(K), s, L, M, V(e))"),
							V,
							Y)))
			}))
		a.Show(
			"being a restriction of Y on T passes back along the restriction on S, from Y to X",
			By(
				onIndexSet,
				mapped,
				restricted,
				atY,
				At(
					SimultaneousRestrictionInduction,
					K,
					ν,
					S,
					E,
					a.TermAs[Set[Fun[D, SiteTensor[A, B]]]](
						"λU:(D → site_tensor(A, B)). simultaneous_restriction(K, ν, T, E, U, Y)"),
					X,
					Y)))
	}),
})}

// SimultaneousRestrictionLabelsOff — off the sites S a simultaneous restriction on S changes no
// labels: every map of its chain acts at a site of S, and a site map keeps the labels at the other
// sites.
var SimultaneousRestrictionLabelsOff = simultaneousRestrictionLabelsOffThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionLabelsOff",
	Key:  "prop_fc7ac3ad50aa3bb4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, B)). " +
			"∀e:D. " +
			"∀t:B.",
		Hypotheses: []string{
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"e ∈ E",
			"t ∉ S",
		},
		Conclusion: "X(e).labels(t) = Y(e).labels(t)",
		Abbrev: Abbrev{
			// A family that carries Y's labels at every site outside S, member by member.
			{Name: "keepsOff", Text: "λV:(D → site_tensor(A, B)). ∀e:D. ∀t:B. " +
				"    e ∈ E ∧ t ∉ S ⇒ V(e).labels(t) = Y(e).labels(t)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		e *Expr[D],
		t *Expr[B],
		restricted, member, away Fact,
	) {
		onIndexSet := a.Have(
			"a family that agrees on E with one carrying Y's labels off S carries them",
			"∀U V:(D → site_tensor(A, B)). (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∧ «keepsOff»(V) ⇒ «keepsOff»(U)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("U")
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				given := b.Conjuncts(
					b.Assume(),
					"U and V agree on E",
					"off S V carries Y's labels")
				agree, offV := given[0], given[1]
				b.Show(
					"U is V on E",
					By(Normalized, agree, offV))
			}))
		mapped := a.Have(
			"a site map at a site of S keeps the labels at the sites outside S",
			Statement{
				Binders: "∀V:(D → site_tensor(A, B)). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{
					"s ∈ S",
					"finite(L)",
					"∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)",
					"«keepsOff»(V)",
				},
				Conclusion: "«keepsOff»(λe:D. site_map(field_ring(K), s, L, M, V(e)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				b.FixAs[B]("s")
				b.FixAs[Set[Fun[Nat, Nat]]]("L")
				b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
				given := b.Conjuncts(
					b.Assume(),
					"s is a site of S",
					"L is finite",
					"M has integral entries in K",
					"off S V carries Y's labels")
				site, offV := given[0], given[3]
				b.Show(
					"a site outside S is not s, and away from s the map keeps V's labels",
					By(site, offV, site_tensor.SiteMapLabels))
			}))
		offS := a.Have(
			"so the labels off S pass back along the restriction, from Y to X",
			"«keepsOff»(X)",
			By(
				onIndexSet,
				mapped,
				restricted,
				At(
					SimultaneousRestrictionInduction,
					K,
					ν,
					S,
					E,
					a.TermAs[Set[Fun[D, SiteTensor[A, B]]]]("«keepsOff»"),
					X,
					Y)))
		a.Show(
			"at e and t",
			By(offS, member, away))
	}),
})}

// SimultaneousRestrictionTargetFormat — a simultaneous integral restriction of a family of tensors
// on S with common labels is itself a family of tensors on S with common labels: families that
// agree on the index set share both properties, and one site map at a site of S applied to every
// member keeps each member a tensor on S and gives every member at s the labels L of the map and
// elsewhere the labels it had; so both properties pass back along the restriction.
var SimultaneousRestrictionTargetFormat = simultaneousRestrictionTargetFormatThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionTargetFormat",
	Key:  "prop_cf1b999f4d1a69e3",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀E:set(D). ∀X Y:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"field_on(K)",
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ Y(d).labels = Y(e).labels",
		},
		Conclusion: "(∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, X(e))) ∧ " +
			"(∀d e:D. d ∈ E ∧ e ∈ E ⇒ X(d).labels = X(e).labels)",
		Abbrev: Abbrev{
			// A family of tensors on S with common labels over the index set E.
			{Name: "formatted", Text: "λV:(D → site_tensor(A, B)). " +
				"    (∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, V(e))) ∧ " +
				"    (∀d e:D. d ∈ E ∧ e ∈ E ⇒ V(d).labels = V(e).labels)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		restricted, sameLabels Fact,
	) {
		ring := field.RingOn.Read(isField)
		sourceOn := a.Have(
			"the members of Y are tensors on S",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, Y(e))",
			By(restricted, SimultaneousRestrictionSourceOn))
		onIndexSet := a.Have(
			"a family that agrees on E with a family of tensors on S with common labels is one",
			"∀U V:(D → site_tensor(A, B)). (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∧ «formatted»(V) ⇒ «formatted»(U)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("U")
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				given := b.Conjuncts(
					b.Assume(),
					"U and V agree on E",
					"the members of V are tensors on S",
					"and all carry the same labels")
				agree, onV, sameV := given[0], given[1], given[2]
				b.Show(
					"U is V on E",
					By(agree, onV, sameV))
			}))
		mapped := a.Have(
			"one site map at a site of S applied to every member of such a family gives one",
			Statement{
				Binders: "∀V:(D → site_tensor(A, B)). " +
					"∀s:B. " +
					"∀L:set(num → num). " +
					"∀M:((num → num) → (num → num) → A).",
				Hypotheses: []string{
					"s ∈ S",
					"finite(L)",
					"∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)",
					"«formatted»(V)",
				},
				Conclusion: "«formatted»(λe:D. site_map(field_ring(K), s, L, M, V(e)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				b.FixAs[B]("s")
				b.FixAs[Set[Fun[Nat, Nat]]]("L")
				b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
				given := b.Conjuncts(
					b.Assume(),
					"s is a site of S",
					"L is finite",
					"M has integral entries in K",
					"the members of V are tensors on S",
					"and all carry the same labels")
				site, finiteL, integral, onV, sameV := given[0], given[1], given[2], given[3], given[4]
				labels := b.Have(
					"every mapped member carries L at s and V's labels elsewhere",
					Statement{
						Binders:    "∀d e:D.",
						Hypotheses: []string{"d ∈ E", "e ∈ E"},
						Conclusion: "site_map(field_ring(K), s, L, M, V(d)).labels = " +
							"site_map(field_ring(K), s, L, M, V(e)).labels",
					},
					Derive(func(c *Argument) {
						c.FixAs[D]("d")
						c.FixAs[D]("e")
						indices := c.Assume()
						sameAt := c.Have(
							"V(d) carries the labels of V(e)",
							"V(d).labels = V(e).labels",
							By(sameV, indices))
						c.Show(
							"the map's labels are L at s and V's elsewhere, the same at d and e",
							Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
							sameAt.Rw(),
							Basic())
					}))
				onMapped := b.Have(
					"a site map keeps each member a tensor on S",
					"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, site_map(field_ring(K), s, L, M, V(e)))",
					By(onV, site, finiteL, integral, site_tensor.MapOn.Read(ring)))
				b.Show(
					"the mapped members lie on S and carry the same labels",
					By(onMapped, labels))
			}))
		a.Show(
			"Y is a family of tensors on S with common labels, and both pass back along the restriction",
			By(
				onIndexSet,
				mapped,
				restricted,
				sourceOn,
				sameLabels,
				At(
					SimultaneousRestrictionInduction,
					K,
					ν,
					S,
					E,
					a.TermAs[Set[Fun[D, SiteTensor[A, B]]]]("«formatted»"),
					X,
					Y)))
	}),
})}

// SimultaneousRestrictionRenameSites — renaming every site b as τ(b), for a map τ with inverse ρ,
// keeps a simultaneous integral restriction, on the image of the sites: a tensor on S renamed is a
// tensor on the image of S, its choices of labels being the old ones read through τ, and a map at
// the site s renamed is the same map at τ(s), so the chain of steps from Y to X renamed is a chain
// of steps of the renamed families.
var SimultaneousRestrictionRenameSites = simultaneousRestrictionRenameSitesThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionRenameSites",
	Key:  "prop_1aeaefcb0b9478ef",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, B)). " +
			"∀τ:(B → C). " +
			"∀ρ:(C → B).",
		Hypotheses: []string{
			"simultaneous_restriction(K, ν, S, E, X, Y)",
			"∀b:B. ρ(τ(b)) = b",
			"∀c:C. τ(ρ(c)) = c",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    image(τ, S), " +
			"    E, " +
			"    λe:D. «renamed»(X(e)), " +
			"    λe:D. «renamed»(Y(e)))",
		Abbrev: Abbrev{
			// One step of the renamed families: no change on E, or one integral site map at a site of
			// the image of S applied to every member.
			{Name: "renamedStep", Text: "λU V:(D → site_tensor(A, C)). " +
				"    (∀e:D. e ∈ E ⇒ U(e) = V(e)) ∨ " +
				"    (∃s:C. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
				"        s ∈ image(τ, S) ∧ " +
				"        finite(L) ∧ " +
				"        (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
				"        (∀e:D. e ∈ E ⇒ U(e) = site_map(field_ring(K), s, L, M, V(e))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, B]],
		restricted Fact,
		τ *Arrow[B, C],
		ρ *Arrow[C, B],
		back, forth Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(restricted, SimultaneousRestrictionDef),
			"the members of Y are tensors on S",
			"a chain of family steps at sites of S runs from Y to X")
		sourceOn, chainOnS := parts[0], parts[1]
		inverse := a.Have(
			"τ(u) is c exactly when u is ρ(c), and ρ(c) is u exactly when c is τ(u)",
			"(∀u:B. ∀c:C. τ(u) = c ⇔ u = ρ(c)) ∧ (∀c:C. ∀u:B. ρ(c) = u ⇔ c = τ(u))",
			By(back, forth))
		mapRenamed := a.Have(
			"a map at the site s, renamed, is the same map at τ(s) applied to the renamed tensor",
			"∀s:B. ∀L:set(num → num). ∀M:((num → num) → (num → num) → A). ∀V:site_tensor(A, B). "+
				"    «renamed»(site_map(field_ring(K), s, L, M, V)) = "+
				"    site_map(field_ring(K), τ(s), L, M, «renamed»(V))",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				b.FixAs[Set[Fun[Nat, Nat]]]("L")
				b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
				b.FixAs[SiteTensor[A, B]]("V")
				b.Show(
					"the labels agree site by site, and a choice of labels off τ(s) is, read through τ, one off s",
					Simp(
						Fwd(site_tensor.SiteMapDef),
						Fwd(site_tensor.SiteTensorData.Inj),
						Fwd(inverse),
						Fwd(back),
						Fwd(forth)),
					By(inverse, back, forth))
			}))
		onRenamed := a.Have(
			"a tensor on S, renamed, is a tensor on the image of S",
			Statement{
				Binders:    "∀T:site_tensor(A, B).",
				Hypotheses: []string{"site_tensor_on(field_ring(K), S, T)"},
				Conclusion: "site_tensor_on(field_ring(K), image(τ, S), «renamed»(T))",
			},
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[A, B]]("T")
				on := b.Assume()
				choices := b.Have(
					"a choice of labels on the image of S is, read through τ, a choice of labels on S",
					"∀z:(C → num → num). "+
						"    z ∈ indexed_functions(image(τ, S), λc:C. λk:num. 0, λc:C. T.labels(ρ(c))) ⇔ "+
						"    (λb:B. z(τ(b))) ∈ indexed_functions(S, λb:B. λk:num. 0, T.labels)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef), Fwd(set_basic.InImage)),
					By(back, forth))
				clauses := b.Conjuncts(
					b.Unfolded(on, site_tensor.SiteTensorOnDef),
					"S is finite",
					"T has finitely many labels at each site",
					"off S T carries the zero label alone",
					"at a choice of its labels the coefficient lies in the ring",
					"elsewhere it is zero")
				finiteSites, finiteLabels, zeroOffS, coefficientIn, zeroElsewhere :=
					clauses[0], clauses[1], clauses[2], clauses[3], clauses[4]
				b.Show(
					"the image of S is finite, and each clause reads T at the old sites",
					Unfold(site_tensor.SiteTensorOnDef),
					By(
						finiteSites,
						finiteLabels,
						zeroOffS,
						coefficientIn,
						zeroElsewhere,
						forth,
						choices,
						finite_set.FiniteImage,
						set_basic.InImage))
			}))
		steps := a.Have(
			"a step of the families, renamed, is a step of the renamed families",
			Statement{
				Binders:    "∀U V:(D → site_tensor(A, B)).",
				Hypotheses: []string{"«familyStep»(U, V)"},
				Conclusion: "reflexive_transitive_closure(«renamedStep», " +
					"    λe:D. «renamed»(U(e)), " +
					"    λe:D. «renamed»(V(e)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[D, SiteTensor[A, B]]]("U")
				b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
				b.Show(
					"the step is no change or one site map",
					b.Assume().SplitDisj(
						LeftHolds(
							"no change on E, so no change of the renamed members",
							Given(func(c *Argument, same Fact) {
								noChange := c.Have(
									"the renamed families agree on E, a step of no change",
									"«renamedStep»(λe:D. «renamed»(U(e)), λe:D. «renamed»(V(e)))",
									Derive(func(d *Argument) {
										d.Do(Left())
										d.Show(
											"the members agree, so do the renamed members",
											By(Normalized, same))
									}))
								c.Show(
									"one step",
									By(noChange, closure.ReflexiveTransitiveClosureStep))
							})),
						RightHolds(
							"a map at s in S applied to every member, so the map at τ(s) to every renamed member",
							Given(func(c *Argument, mapped Fact) {
								s, L, M, local := c.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
									mapped, "s", "L", "M")
								site := c.Conjuncts(
									local,
									"s lies in S",
									"L is finite",
									"the entries of M are integral",
									"every member of E is mapped")
								siteS, finiteL, integralM, mappedOnE := site[0], site[1], site[2], site[3]
								renamedMap := c.Have(
									"each renamed member is the map at τ(s) of the renamed member",
									"∀e:D. e ∈ E ⇒ «renamed»(U(e)) = site_map(field_ring(K), τ(s), L, M, «renamed»(V(e)))",
									Derive(func(d *Argument) {
										e := d.FixAs[D]("e")
										inE := d.Assume()
										d.Do(GroupPremises(inE, mappedOnE.At(e)).Rw())
										d.Show(
											"a map renamed",
											By(mapRenamed))
									}))
								oneMap := c.Have(
									"the map at τ(s) is one step of the renamed families",
									"«renamedStep»(λe:D. «renamed»(U(e)), λe:D. «renamed»(V(e)))",
									Derive(func(d *Argument) {
										d.Do(Right())
										d.Take(τ.Apply(s))
										d.Take(L)
										d.Take(M)
										d.Show(
											"τ(s) lies in the image of S",
											By(renamedMap, finiteL, integralM, At(set_image.FunInImage, τ, S, s), siteS))
									}))
								c.Show(
									"one step",
									By(oneMap, closure.ReflexiveTransitiveClosureStep))
							}))))
			}))
		chain := a.Have(
			"the chain from Y to X, renamed, runs by steps of the renamed families",
			"reflexive_transitive_closure(«renamedStep», λe:D. «renamed»(X(e)), λe:D. «renamed»(Y(e)))",
			By(
				chainOnS,
				steps,
				Where(
					closure.ReflexiveTransitiveClosureMap,
					"f",
					a.TermAs[Fun[Fun[D, SiteTensor[A, B]], Fun[D, SiteTensor[A, C]]]](
						"λU:(D → site_tensor(A, B)). λe:D. «renamed»(U(e))")).
					Where("x", X).
					Where("y", Y)))
		a.Show(
			"the renamed members of Y lie on the image of S, and the renamed chain runs from them to X renamed",
			Unfold(SimultaneousRestrictionDef),
			By(sourceOn, onRenamed, chain))
	}),
})}
