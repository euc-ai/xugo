// restriction.go — the restriction order: T is a restriction of U on the
// sites J when U is a tensor on J and finitely many linear maps, each at
// one site of J, take U to T. Its laws are read off the definition's two
// halves, the tensor U and the reflexive–transitive closure of one map,
// and by that closure a property of U that passes to each map at a site of
// J holds at every restriction of U (RestrictionInduction). Two criteria
// give a restriction outright, one matrix at each site
// (RestrictionByMatrices) and a renaming of labels
// (RestrictionByLabelMap), and by them every tensor is equivalent to one
// labelled by numbers (LabelNumbering).

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictionRefl — every tensor on J is a restriction of itself on J: it
// is a tensor on J by hypothesis, and it comes from itself by no linear
// maps at all, the reflexive half of the closure.
var RestrictionRefl = restrictionReflThm{family.Add(registry.ProofEntry{
	Name:       "RestrictionRefl",
	Key:        "prop_e43fad20eb83ca35",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
		},
		Conclusion: "site_restriction(R, J, T, T)",
	}, func(a *Argument, R *Expr[RingOps[A]], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]], onJ Fact) {
		a.Show(
			"T is a tensor on J, and it reaches itself in no steps, the closure's equality disjunct",
			Unfold(SiteRestrictionDef),
			By(onJ, closure.ReflexiveTransitiveClosureDef))
	}),
})}

// RestrictionTrans — restriction is transitive: a restriction of a
// restriction of V is a restriction of V. Read by the definition, V is a
// tensor on J by the second restriction, and the linear maps that take V
// to U followed by those that take U to T take V to T, the closure's
// transitivity.
var RestrictionTrans = restrictionTransThm{family.Add(registry.ProofEntry{
	Name:       "RestrictionTrans",
	Key:        "prop_af7d0b9ce980ca4e",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀T U V:site_tensor(A, B).",
		Hypotheses: []string{
			"site_restriction(R, J, T, U)",
			"site_restriction(R, J, U, V)",
		},
		Conclusion: "site_restriction(R, J, T, V)",
	}, Opening(Unfold(SiteRestrictionDef), func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		T, U, V *Expr[SiteTensor[A, B]],
		restrictions Fact,
	) {
		a.Show(
			"V is a tensor on J by the second restriction, and the maps from V to U and from U to T compose",
			By(restrictions, closure.ReflexiveTransitiveClosureTransitive))
	})),
})}

// RestrictionMap — a linear map at a site of J applied to a restriction of
// U is again a restriction of U. Read by the definition, the map at s is
// one step of the closure, its site, labels and entries the step's
// witnesses; the maps that take U to T followed by that step take U to the
// mapped tensor, the closure's transitivity, and U is a tensor on J as
// before.
var RestrictionMap = restrictionMapThm{family.Add(registry.ProofEntry{
	Name: "RestrictionMap",
	Key:  "prop_2958ae3b4f7c6cac",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀J:set(B). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_restriction(R, J, T, U)",
			"s ∈ J",
			"finite(L)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
		},
		Conclusion: "site_restriction(R, J, site_map(R, s, L, M, T), U)",
		Abbrev: Abbrev{
			{Name: "oneMap", Text: "λX:site_tensor(A, B). " +
				"λY:site_tensor(A, B). " +
				"∃t:B. " +
				"∃K:set(num → num). " +
				"∃N:((num → num) → (num → num) → A). " +
				"    t ∈ J ∧ finite(K) ∧ (∀v u:(num → num). N(v, u) ∈ R.carrier) ∧ X = site_map(R, t, K, N, Y)"},
		},
	}, Opening(Unfold(SiteRestrictionDef), func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		T, U *Expr[SiteTensor[A, B]],
		onJ, maps, sInJ, finiteL, entries Fact,
	) {
		oneMap := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«oneMap»")
		step := a.Have(
			"the map at s is one step of the closure",
			"reflexive_transitive_closure(«oneMap», site_map(R, s, L, M, T), T)",
			By(
				sInJ,
				finiteL,
				entries,
				closure.TransitiveClosureRules.At(oneMap),
				closure.ReflexiveTransitiveClosureDef.Inst[SiteTensor[A, B]]().At(oneMap)))
		a.Show(
			"U is a tensor on J by the restriction, and the maps from "+
				"U to T followed by the map at s take U to the mapped tensor",
			By(onJ, maps, step, closure.ReflexiveTransitiveClosureTransitive))
	})),
})}

// RestrictionInduction — over a commutative ring, a property of tensors that holds at U and passes
// from a tensor on the sites J to every local map of it at a site of J holds at every restriction of U:
// a restriction is a chain of local maps ending at U, the tensors along it lie on the sites, and the
// property passes back along the chain from U.
var RestrictionInduction = restrictionInductionThm{family.Add(registry.ProofEntry{
	Name: "RestrictionInduction",
	Key:  "prop_5970b872692e95ca",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J:set(B). ∀P:(site_tensor(A, B) → bool). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀X:site_tensor(A, B). ∀s:B. ∀L:set(num → num). ∀M:((num → num) → (num → num) → A). " +
				"    site_tensor_on(R, J, X) ∧ " +
				"    s ∈ J ∧ " +
				"    finite(L) ∧ " +
				"    (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ " +
				"    P(X) ⇒ " +
				"    P(site_map(R, s, L, M, X))",
			"site_restriction(R, J, T, U)",
			"P(U)",
		},
		Conclusion: "P(T)",
		// X is Y carried by one linear map M at a single site s of J, over finitely many target labels L.
		Abbrev: Abbrev{
			{Name: "localStep", Text: "λX Y:site_tensor(A, B). " +
				"∃s:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → A). " +
				"    s ∈ J ∧ finite(L) ∧ (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J *Expr[Set[B]],
		P *Expr[Set[SiteTensor[A, B]]],
		T, U *Expr[SiteTensor[A, B]],
		ring comm_ring.CommRingFact[on.R],
		passes, restricts, atU Fact,
	) {
		chain := a.Conjuncts(
			a.Unfolded(restricts, SiteRestrictionDef),
			"U lies on the sites",
			"a chain of local maps runs from U to T")
		eachStep := a.Have(
			"a local map of a tensor on the sites with the property lies on the sites and has the property",
			Statement{
				Binders: "∀X Y:site_tensor(A, B).",
				Hypotheses: []string{
					"«localStep»(X, Y)",
					"site_tensor_on(R, J, Y)",
					"P(Y)",
				},
				Conclusion: "site_tensor_on(R, J, X) ∧ P(X)",
			},
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[A, B]]("X")
				Y := b.FixAs[SiteTensor[A, B]]("Y")
				premises := b.Conjuncts(
					b.Assume(),
					"X is a local map of Y",
					"Y lies on the sites",
					"Y has the property")
				s, L, M, local := b.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
					premises[0], "s", "L", "M")
				data := b.Conjuncts(
					local,
					"s is a site of J",
					"L is finite",
					"M has its entries in R",
					"X is the map of Y")
				b.Show(
					"the map of Y at s lies on the sites, and it has the property",
					data[3].Rw(),
					By(
						premises[1],
						premises[2],
						data[0],
						data[1],
						data[2],
						MapOn.Read(ring).At(J, s, L, M, Y),
						passes.At(Y, s, L, M)))
			}))
		a.Show(
			"the property and lying on the sites pass back along the chain from U to T",
			By(
				eachStep,
				chain[0],
				chain[1],
				atU,
				closure.ReflexiveTransitiveClosureReflects.At(
					a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«localStep»"),
					a.TermAs[Set[SiteTensor[A, B]]]("λX:site_tensor(A, B). site_tensor_on(R, J, X) ∧ P(X)"),
					T,
					U)))
	}),
})}

// OperationPreservesRestriction — over a commutative ring, an operation F on tensors that sends each
// local map at a site of J of a tensor on the sites to a restriction of the images preserves
// restriction to a tensor U whose image lies on the sites: by induction along the restriction, a
// local map composes with the restriction of the images carried so far, and at U the image restricts
// to itself.
var OperationPreservesRestriction = operationPreservesRestrictionThm{family.Add(registry.ProofEntry{
	Name: "OperationPreservesRestriction",
	Key:  "prop_739f17e903057013",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀F:(site_tensor(A, B) → site_tensor(A, B)). " +
			"∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, F(U))",
			"∀X:site_tensor(A, B). ∀s:B. ∀L:set(num → num). ∀M:((num → num) → (num → num) → A). " +
				"    site_tensor_on(R, J, X) ∧ s ∈ J ∧ finite(L) ∧ (∀u v:(num → num). M(u, v) ∈ R.carrier) ⇒ " +
				"    site_restriction(R, J, F(site_map(R, s, L, M, X)), F(X))",
			"site_restriction(R, J, T, U)",
		},
		Conclusion: "site_restriction(R, J, F(T), F(U))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		F *Arrow[SiteTensor[A, B], SiteTensor[A, B]],
		T, U *Expr[SiteTensor[A, B]],
		onImage, localMaps, restricts Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		a.Show(
			"by induction along the restriction of T to U",
			ByInduction(
				RestrictionInduction.At(
					ops,
					J,
					a.TermAs[Set[SiteTensor[A, B]]]("λX:site_tensor(A, B). site_restriction(R, J, F(X), F(U))"),
					T,
					U),
				R,
				restricts,
				Case(
					"F sends a local map to a restriction, which composes with the restriction carried so far",
					Derive(func(b *Argument) {
						X := b.FixAs[SiteTensor[A, B]]("X")
						s := b.FixAs[B]("s")
						L := b.FixAs[Set[Fun[Nat, Nat]]]("L")
						M := b.FixAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
						carried := b.Assume()
						b.Show(
							"compose the restriction of the mapped image with the one carried",
							ByStructure(carried, localMaps.At(X, s, L, M)))
					})),
				Case(
					"at U the image restricts to itself",
					ByStructure(onImage))))
	}),
})}

// SiteSliceRestriction — contracting a site s of a tensor against the indicator of a set K of its
// labels gives a restriction of the tensor that lives on the remaining sites, keeps the labels
// elsewhere, and whose coefficient at a word is the sum of the tensor's coefficients over the labels
// of K at s.
var SiteSliceRestriction = siteSliceRestrictionThm{family.Add(registry.ProofEntry{
	Name: "SiteSliceRestriction",
	Key:  "prop_995b3dc793c5e682",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀s:B. ∀K:set(num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"s ∈ J",
			"K ⊆ T.labels(s)",
		},
		Conclusion: "∃U:site_tensor(A, B). " +
			"    site_tensor_on(R, J ∖ {s}, U) ∧ " +
			"    site_restriction(R, J, U, T) ∧ " +
			"    (∀t:B. t ≠ s ⇒ U.labels(t) = T.labels(t)) ∧ " +
			"    (∀y:(B → num → num). y ∈ «words»(J ∖ {s}, U.labels) ⇒ U.coeff(y) = «sliceSum»(R, T, s, K, y))",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
			{Name: "update", Text: "λx:(B → num → num). λs:B. λu:(num → num). λt:B. COND(t = s, u, x(t))"},
			{Name: "sliceSum", Text: "λR:ring_ops(A). " +
				"λT:site_tensor(A, B). " +
				"λs:B. " +
				"λK:set(num → num). " +
				"λx:(B → num → num). " +
				"    module_sum(R.add, R.zero, K, λu:(num → num). T.coeff(«update»(x, s, u)))"},
			{Name: "slice", Text: "λR:ring_ops(A). λs:B. λK:set(num → num). λT:site_tensor(A, B). " +
				"    site_map(R, s, {λk:num. 0}, λv u:(num → num). COND(u ∈ K, R.one, R.zero), T)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		K *Expr[Set[Fun[Nat, Nat]]],
		onT, active, selected Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		emptyOnly := a.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}")
		row := a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
			"λv u:(num → num). COND(u ∈ K, R.one, R.zero)")
		slice := a.TermAs[SiteTensor[A, B]]("«slice»(R, s, K, T)")
		finiteEmpty := finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Nat]]("λk:num. 0"))
		rowEntries := a.Have(
			"the indicator row of K has its entries in the carrier",
			"∀u:(num → num). COND(u ∈ K, R.one, R.zero) ∈ R.carrier",
			By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
		sliceOnJ := a.Have(
			"the slice is a tensor on J",
			"site_tensor_on(R, J, «slice»(R, s, K, T))",
			By(onT, active, rowEntries, finiteEmpty, MapOn.Read(R).AsFact().At(J, s, emptyOnly, row, T)))
		labels := a.Have(
			"the slice has the empty label alone at s and the labels of T elsewhere",
			"«slice»(R, s, K, T).labels = λt:B. COND(t = s, {λk:num. 0}, T.labels(t))",
			Simp(Fwd(SiteMapDef), Fwd(SiteLabelsDef)),
			Refl())
		sliceOnRemaining := a.Have(
			"so s can be dropped from its sites",
			"site_tensor_on(R, J ∖ {s}, «slice»(R, s, K, T))",
			By(sliceOnJ, labels, EmptySiteRemovable.At(ring, J, slice, s)))
		restricts := a.Have(
			"a map at one site of T is a restriction of T",
			"site_restriction(R, J, «slice»(R, s, K, T), T)",
			By(
				onT,
				active,
				rowEntries,
				finiteEmpty,
				RestrictionRefl.At(ring, J, T),
				RestrictionMap.At(ring, J, s, emptyOnly, row, T, T)))
		sameLabels := a.Have(
			"away from s the slice keeps the labels of T",
			"∀t:B. t ≠ s ⇒ «slice»(R, s, K, T).labels(t) = T.labels(t)",
			By(labels))
		coefficients := a.Have(
			"on its words the slice reads the sums over K",
			Statement{
				Binders:    "∀y:(B → num → num).",
				Hypotheses: []string{"y ∈ «words»(J ∖ {s}, «slice»(R, s, K, T).labels)"},
				Conclusion: "«slice»(R, s, K, T).coeff(y) = «sliceSum»(R, T, s, K, y)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				word := b.Assume()
				clauses := b.Conjuncts(
					b.Simplified(word, Fwd(indexed_functions.IndexedFunctionsDef)),
					"on the sites of J ∖ {s} y takes labels of the slice",
					"off them y takes the empty label")
				onSites, offSites := clauses[0], clauses[1]
				atS := b.Have(
					"s is no site of J ∖ {s}, so y takes the empty label there",
					"y(s) ∈ {λk:num. 0}",
					BySets(offSites.At(s)))
				elsewhere := b.Have(
					"away from s, y takes a label of T: the slice keeps them on J, and off J both are the empty label",
					"∀t:B. t ≠ s ⇒ y(t) ∈ T.labels(t)",
					Derive(func(c *Argument) {
						t := c.FixAs[B]("t")
						apart := c.Assume()
						c.Show(
							"read y at t on J ∖ {s} or off it",
							BySets(apart, onSites.At(t), offSites.At(t), onT, OnOutside.At(ring, J, T, t)))
					}))
				weighted := b.Have(
					"so the map weighs every label of T at s by the indicator of K",
					"«slice»(R, s, K, T).coeff(y) = "+
						"module_sum(R.add, "+
						"    R.zero, "+
						"    T.labels(s), "+
						"    λu:(num → num). COND(u ∈ K, R.one, R.zero) * T.coeff(«update»(y, s, u)))",
					Simp(Fwd(SiteMapDef), Fwd(SiteCoeffDef)),
					By(atS, elsewhere))
				sliceTerms := b.Have(
					"every coefficient of T lies in the carrier",
					"∀u:(num → num). T.coeff(«update»(y, s, u)) ∈ R.carrier",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("u")
						c.Show(
							"a coefficient of a tensor on J",
							By(onT, OnCoeffIn.Read(R).AsFact().At(J, T, c.TermAs[Fun2[B, Nat, Nat]]("«update»(y, s, u)"))))
					}))
				b.Show(
					"and the weighted sum over the labels of T is the sum over K",
					By(
						R,
						onT,
						weighted,
						selected,
						sliceTerms,
						OnLabelsFinite.At(ring, J, T, s),
						comm_ring.IndicatorWeightedSum.At(
							ring,
							b.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)"),
							K,
							b.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). T.coeff(«update»(y, s, u))"))))
			}))
		a.Take(slice)
		a.Show(
			"the slice is the required tensor",
			By(sliceOnRemaining, restricts, sameLabels, coefficients))
	}),
})}

// RestrictionMono — a restriction on J is a restriction on every finite set
// of sites containing J. Read by the definition, U is a tensor on K by
// OnMono, and a map at a site of J is a map at a site of K, so the maps that
// take U to T one site of J at a time take it there one site of K at a time:
// the closure grows with the relation it closes.
var RestrictionMono = restrictionMonoThm{family.Add(registry.ProofEntry{
	Name: "RestrictionMono",
	Key:  "prop_f037141f8ff20897",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀J K:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_restriction(R, J, T, U)",
			"J ⊆ K",
			"finite(K)",
		},
		Conclusion: "site_restriction(R, K, T, U)",
		Abbrev: Abbrev{
			{Name: "oneMapIn", Text: "λI:set(B). " +
				"λX:site_tensor(A, B). " +
				"λY:site_tensor(A, B). " +
				"∃s:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → A). " +
				"    s ∈ I ∧ finite(L) ∧ (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)"},
		},
	}, Opening(Unfold(SiteRestrictionDef), func(
		a *Argument,
		R *Expr[RingOps[A]],
		J, K *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onJ, maps, inK, finiteK Fact,
	) {
		oneMapInJ := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«oneMapIn»(J)")
		oneMapInK := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«oneMapIn»(K)")
		steps := a.Have(
			"a map at a site of J is a map at a site of K",
			"∀X Y:site_tensor(A, B). «oneMapIn»(J, X, Y) ⇒ «oneMapIn»(K, X, Y)",
			BySets(inK))
		a.Show(
			"U is a tensor on K, and the maps over J that take U to T are maps over K",
			By(
				onJ,
				inK,
				finiteK,
				maps,
				steps,
				At(OnMono, R, J, K, U),
				closure.ReflexiveTransitiveClosureMonotone.At(oneMapInJ, oneMapInK, T, U)))
	})),
})}

// RestrictionOn — a restriction on J is a tensor on J. Read by the
// definition, U is a tensor on J, and T is U or comes from U by maps applied
// one after another, each at a site of J. A single such map takes a tensor
// on J to a tensor on J (MapOn), and rule induction along the closure
// carries that through any number of them.
var RestrictionOn = restrictionOnThm{family.Add(registry.ProofEntry{
	Name: "RestrictionOn",
	Key:  "prop_a21d0eb158209483",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_restriction(R, J, T, U)",
		},
		Conclusion: "site_tensor_on(R, J, T)",
		Abbrev: Abbrev{
			{Name: "oneMap", Text: "λX:site_tensor(A, B). " +
				"λY:site_tensor(A, B). " +
				"∃t:B. " +
				"∃K:set(num → num). " +
				"∃N:((num → num) → (num → num) → A). " +
				"    t ∈ J ∧ finite(K) ∧ (∀v u:(num → num). N(v, u) ∈ R.carrier) ∧ X = site_map(R, t, K, N, Y)"},
		},
	}, Opening(Unfold(SiteRestrictionDef), func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onJ, maps Fact,
	) {
		oneMap := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«oneMap»")
		mapsKeep := a.Have(
			"maps at sites of J, applied one after another, take a tensor on J to a tensor on J",
			Statement{
				Binders: "∀X Y:site_tensor(A, B).",
				Hypotheses: []string{
					"transitive_closure(«oneMap», X, Y)",
					"site_tensor_on(R, J, Y)",
				},
				Conclusion: "site_tensor_on(R, J, X)",
			},
			ByInduction(closure.TransitiveClosureInduct,
				Case(
					"a single map at a site of J takes a tensor on J to a tensor on J",
					By(Read(MapOn, R))),
				Case(
					"and two runs of such maps, one after the other, are one run that does",
					Derive(func(b *Argument) {
						b.FixAs[SiteTensor[A, B]]()
						b.FixAs[SiteTensor[A, B]]()
						b.FixAs[SiteTensor[A, B]]()
						runs := b.Assume()
						start := b.Assume()
						b.Show(
							"the run applied first takes the tensor on J to one "+
								"on J, and the run applied next takes that one on",
							By(runs, start))
					}))))
		a.Show(
			"T is U, or comes from U by such maps, and U is a tensor on J",
			By(onJ, maps, mapsKeep.At(T, U), closure.ReflexiveTransitiveClosureDef.At(oneMap, T, U)))
	})),
})}

// RestrictionNonzero — a tensor with a nonzero restriction is nonzero. Read by
// the definition, T is U or comes from U by maps at sites of J. A map at a site
// takes a tensor on J whose coefficients all vanish to one whose coefficients
// vanish, each a finite sum of entries times vanishing coefficients, and rule
// induction along the closure carries that through any number of maps: were U's
// coefficients all zero, so would T's be.
var RestrictionNonzero = restrictionNonzeroThm{family.Add(registry.ProofEntry{
	Name:       "RestrictionNonzero",
	Key:        "prop_1ae8a2a78a108692",
	Structural: true,
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_restriction(R, J, T, U)",
			"site_nonzero(R, T)",
		},
		Conclusion: "site_nonzero(R, U)",
		Abbrev: Abbrev{
			{Name: "oneMap", Text: "λX:site_tensor(A, B). " +
				"λY:site_tensor(A, B). " +
				"∃t:B. " +
				"∃K:set(num → num). " +
				"∃N:((num → num) → (num → num) → A). " +
				"    t ∈ J ∧ finite(K) ∧ (∀v u:(num → num). N(v, u) ∈ R.carrier) ∧ X = site_map(R, t, K, N, Y)"},
		},
	}, Opening(Unfold(SiteRestrictionDef), func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onJ, maps, nonzero Fact,
	) {
		oneMap := a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«oneMap»")
		mapsKeepZero := a.Have(
			"maps at sites of J, applied one after another, take a tensor "+
				"on J whose coefficients all vanish to another such tensor",
			Statement{
				Binders: "∀X Y:site_tensor(A, B).",
				Hypotheses: []string{
					"transitive_closure(«oneMap», X, Y)",
				},
				Conclusion: "site_tensor_on(R, J, Y) ∧ (∀y:(B → num → num). Y.coeff(y) = R.zero) ⇒ " +
					"site_tensor_on(R, J, X) ∧ (∀y:(B → num → num). X.coeff(y) = R.zero)",
			},
			ByInduction(closure.TransitiveClosureInduct,
				Case(
					"a single map at a site of J does",
					Derive(func(b *Argument) {
						b.FixAs[SiteTensor[A, B]]("X")
						Y := b.FixAs[SiteTensor[A, B]]("Y")
						t, K, N, mapped := b.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
							b.Assume(), "t", "K", "N")
						single := b.Conjuncts(
							mapped,
							"t is a site of J",
							"K is finite",
							"the entries of N lie in the carrier",
							"X is the map N at t applied to Y")
						zero := b.Conjuncts(
							b.Assume(),
							"Y is a tensor on J",
							"and its coefficients all vanish")
						finiteLabels := OnLabelsFinite.Read(zero[0]).At(t)
						mappedZero := b.Have(
							"each coefficient of the map sums, over Y's labels at "+
								"t, entries of N times coefficients of Y, which vanish",
							"∀z:(B → num → num). site_map(R, t, K, N, Y).coeff(z) = R.zero",
							Simp(Fwd(zero[1]), Fwd(SiteMapDef), Fwd(SiteCoeffDef)),
							Derive(func(c *Argument) {
								c.FixAs[Fun2[B, Nat, Nat]]("z")
								c.Show(
									"an entry times zero is zero, and a sum of zeros over finitely many labels is zero",
									By(
										finiteLabels,
										single[2],
										comm_ring.MulRightZeroOn.Read(R),
										finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).At(
											c.TermAs[Set[Fun[Nat, Nat]]]("Y.labels(t)"),
											c.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). N(z(t), u) * R.zero"))))
							}))
						b.Show(
							"and the map at t takes a tensor on J to a tensor on J",
							By(
								Normalized,
								single[0],
								single[1],
								single[2],
								single[3],
								zero[0],
								mappedZero,
								Read(MapOn, R).At(J, t, K, N, Y)))
					})),
				Case(
					"and two runs of such maps, one after the other, are one run that does",
					Derive(func(b *Argument) {
						b.FixAs[SiteTensor[A, B]]()
						b.FixAs[SiteTensor[A, B]]()
						b.FixAs[SiteTensor[A, B]]()
						runs := b.Assume()
						start := b.Assume()
						b.Show(
							"the run applied first takes the vanishing tensor on J "+
								"to another, and the run applied next takes that one on",
							By(runs, start))
					}))))
		a.Show(
			"were U's coefficients all zero, so would T's be, T being U or coming from U by such maps",
			By(
				onJ,
				maps,
				nonzero,
				SiteNonzeroDef,
				mapsKeepZero.At(T, U),
				closure.ReflexiveTransitiveClosureDef.At(oneMap, T, U)))
	})),
})}

// RestrictionByMatrices — T is a restriction of U on J when one matrix at
// each site of a set K ⊆ J takes U to T: off K the two have the same labels,
// and T's coefficient at a choice y of its labels sums, over the choices z of
// U's labels on K, the product over K of the entries M(s, y(s), z(s)) times
// U's coefficient at y with z laid on K. By induction on K, for every U at
// once. With no site the formula reads T's coefficients as U's, so T is U.
// With one more site, the matrix at a applied to U is a restriction V of U,
// and summing out the labels at a turns the formula over insert(a, S) against
// U into the formula over S against V (peel); the induction makes T a
// restriction of V, and restriction is transitive.
var RestrictionByMatrices = restrictionByMatricesThm{family.Add(registry.ProofEntry{
	Name: "RestrictionByMatrices",
	Key:  "prop_f382ab5f1afb78a9",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J K:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀M:(B → (num → num) → (num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"K ⊆ J",
			"∀s:B. s ∉ K ⇒ T.labels(s) = U.labels(s)",
			"∀s:B. ∀v u:(num → num). M(s, v, u) ∈ R.carrier",
			"∀y:(B → num → num). " +
				"    y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ " +
				"    T.coeff(y) = " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        indexed_functions(K, λs:B. λk:num. 0, U.labels), " +
				"        λz:(B → num → num). " +
				"            module_sum(R.mul, R.one, K, λs:B. M(s, y(s), z(s))) * " +
				"            U.coeff(λs:B. COND(s ∈ K, z(s), y(s))))",
		},
		Conclusion: "site_restriction(R, J, T, U)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		peel := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J K:set(B). " +
				"∀a:B. " +
				"∀L:set(num → num). " +
				"∀U:site_tensor(A, B). " +
				"∀M:(B → (num → num) → (num → num) → A). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, U)",
				"finite(K)",
				"a ∉ K",
				"∀s:B. ∀v u:(num → num). M(s, v, u) ∈ R.carrier",
				"y(a) ∈ L",
				"∀t:B. t ∉ insert(a, K) ⇒ y(t) ∈ U.labels(t)",
			},
			Conclusion: "module_sum(R.add, " +
				"    R.zero, " +
				"    indexed_functions(insert(a, K), λs:B. λk:num. 0, U.labels), " +
				"    λz:(B → num → num). " +
				"        module_sum(R.mul, R.one, insert(a, K), λs:B. M(s, y(s), z(s))) * " +
				"        U.coeff(λs:B. COND(s ∈ insert(a, K), z(s), y(s)))) = " +
				"module_sum(R.add, " +
				"    R.zero, " +
				"    indexed_functions(K, λs:B. λk:num. 0, «mapped».labels), " +
				"    λz:(B → num → num). " +
				"        module_sum(R.mul, R.one, K, λs:B. M(s, y(s), z(s))) * " +
				"        «mapped».coeff(λs:B. COND(s ∈ K, z(s), y(s))))",
			Abbrev: Abbrev{
				{Name: "mapped", Text: "site_map(R, a, L, λv:(num → num). λu:(num → num). M(a, v, u), U)"},
				{Name: "weight", Text: "λf:(B → num → num). module_sum(R.mul, R.one, K, λt:B. M(t, y(t), f(t)))"},
				{Name: "choice", Text: "λv:(num → num). λf:(B → num → num). λt:B. " +
					"    COND(t = a, v, COND(t ∈ K, f(t), y(t)))"},
				{Name: "laid", Text: "λv:(num → num). λf:(B → num → num). " +
					"    module_sum(R.mul, R.one, insert(a, K), λt:B. M(t, y(t), COND(t = a, v, f(t)))) * " +
					"    U.coeff(λt:B. COND(t ∈ insert(a, K), COND(t = a, v, f(t)), y(t)))"},
			},
		}, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			J, K *Expr[Set[B]],
			a *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			U *Expr[SiteTensor[A, B]],
			M *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
			y *Arrow[B, Fun[Nat, Nat]],
			onU, finiteK, fresh, entries, yAtA, yAway Fact,
		) {
			finiteLabels := OnLabelsFinite.Read(onU)
			products := finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R))
			coeffs := arg.Have(
				"every coefficient of U lies in the carrier",
				"∀w:(B → num → num). U.coeff(w) ∈ R.carrier",
				By(onU, OnCoeffIn.Read(R)))
			weights := arg.Have(
				"the weight of a choice, a finite product of entries, lies in the carrier",
				"∀f:(B → num → num). «weight»(f) ∈ R.carrier",
				By(finiteK, entries, products))
			summands := arg.Have(
				"each term of the sum over the choices on insert(a, K) lies in the carrier",
				"∀z:(B → num → num). "+
					"    module_sum(R.mul, R.one, insert(a, K), λs:B. M(s, y(s), z(s))) * "+
					"    U.coeff(λs:B. COND(s ∈ insert(a, K), z(s), y(s))) ∈ "+
					"    R.carrier",
				By(coeffs, finiteK, entries, comm_ring.MulIn.Read(R), products, finite_set.FiniteInsert))
			laidTerms := arg.Have(
				"so is each term at a label v laid at a over a choice f on K",
				"∀v:(num → num). ∀f:(B → num → num). «laid»(v, f) ∈ R.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]()
					b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					b.Show(
						"it is the term at the choice that lays v at a over f",
						By(summands.At(b.TermAs[Fun[B, Fun[Nat, Nat]]]("λi:B. COND(i = a, v, f(i))"))))
				}))
			factor := arg.Have(
				"the product over insert(a, K) at v laid over f is the entry at a times the weight of f",
				"∀v:(num → num). ∀f:(B → num → num). "+
					"    module_sum(R.mul, R.one, insert(a, K), λs:B. M(s, y(s), COND(s = a, v, f(s)))) = "+
					"    M(a, y(a), v) * «weight»(f)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]()
					b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					onK := b.Have(
						"on K, which a is not in, the laid choice is f",
						"module_sum(R.mul, R.one, K, λs:B. M(s, y(s), COND(s = a, v, f(s)))) = «weight»(f)",
						By(fresh, finite_sum.ModuleSumCongruence))
					b.Show(
						"the factor at a peels off the product over insert(a, K)",
						By(finiteK, fresh, entries, onK, finite_sum.ModuleSumInsert.Read(comm_ring.MulMonoidOn.Read(R))))
				}))
			relaid := arg.Have(
				"laying v at a over f on K, y elsewhere, is one choice whichever site is read first",
				"∀v:(num → num). ∀f:(B → num → num). "+
					"    (λs:B. COND(s ∈ insert(a, K), COND(s = a, v, f(s)), y(s))) = «choice»(v, f)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]()
					b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					b.Show(
						"site by site: at a, at a site of K, and off insert(a, K)",
						Funext(),
						BySets())
				}))
			regroup := arg.Have(
				"each laid term is the weight of f times the entry at a times U's coefficient at the choice",
				"∀v:(num → num). ∀f:(B → num → num). "+
					"    «laid»(v, f) = «weight»(f) * (M(a, y(a), v) * U.coeff(«choice»(v, f)))",
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Nat]]()
					f := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					b.Show(
						"peel the factor at a, read the choice the other way, and regroup three factors of the ring",
						Simp(Fwd(factor), Fwd(relaid)),
						ByArith(
							R,
							weights.At(f),
							entries.At(a, y.Apply(a), v),
							coeffs.At(b.TermAs[Fun[B, Fun[Nat, Nat]]]("«choice»(v, f)"))))
				}))
			mappedAt := arg.Have(
				"at a choice f on K kept as y elsewhere, the mapped coefficient sums the entries at a against U's",
				Statement{
					Binders:    "∀f:(B → num → num).",
					Hypotheses: []string{"f ∈ indexed_functions(K, λs:B. λk:num. 0, U.labels)"},
					Conclusion: "«mapped».coeff(λs:B. COND(s ∈ K, f(s), y(s))) = " +
						"module_sum(R.add, R.zero, U.labels(a), λv:(num → num). M(a, y(a), v) * U.coeff(«choice»(v, f)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					onK := b.Unfolded(b.Assume(), indexed_functions.IndexedFunctionsDef)
					away := b.Have(
						"away from a the choice has U's labels: f's on K, y's off insert(a, K)",
						"∀t:B. t ≠ a ⇒ COND(t ∈ K, f(t), y(t)) ∈ U.labels(t)",
						BySets(yAway, onK))
					b.Show(
						"y(a) lies in L and the rest in U's labels, so the map's sum is taken",
						Simp(Fwd(SiteMapDef)),
						By(away, yAtA))
				}))
			perChoice := arg.Have(
				"at each choice f on K the inner sum is the weight of f times the mapped coefficient",
				Statement{
					Binders:    "∀f:(B → num → num).",
					Hypotheses: []string{"f ∈ indexed_functions(K, λs:B. λk:num. 0, U.labels)"},
					Conclusion: "module_sum(R.add, R.zero, U.labels(a), λv:(num → num). «laid»(v, f)) = " +
						"«weight»(f) * «mapped».coeff(λs:B. COND(s ∈ K, f(s), y(s)))",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
					onK := b.Assume()
					terms := b.Have(
						"each term, an entry times a coefficient, lies in the carrier",
						"∀v:(num → num). M(a, y(a), v) * U.coeff(«choice»(v, f)) ∈ R.carrier",
						By(entries, coeffs, comm_ring.MulIn.Read(R)))
					b.Show(
						"regroup each term, pass the weight out of the sum, and read the map's coefficient",
						CalcEq(
							Leg(
								b.TermAs[A](
									"module_sum(R.add, "+
										"    R.zero, "+
										"    U.labels(a), "+
										"    λv:(num → num). «weight»(f) * (M(a, y(a), v) * U.coeff(«choice»(v, f))))"),
								"each laid term regroups",
								By(regroup, finite_sum.ModuleSumCongruence)),
							Leg(
								b.TermAs[A](
									"«weight»(f) * "+
										"module_sum(R.add, R.zero, U.labels(a), λv:(num → num). M(a, y(a), v) * U.coeff(«choice»(v, f)))"),
								"the weight passes out of the finite sum",
								By(
									finiteLabels,
									terms,
									ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R)).At(
										b.TermAs[Set[Fun[Nat, Nat]]]("U.labels(a)"),
										b.MemberOf[on.R](b.TermAs[A]("«weight»(f)"), weights.At(f)),
										b.TermAs[Fun[Fun[Nat, Nat], A]]("λv:(num → num). M(a, y(a), v) * U.coeff(«choice»(v, f))")))),
							FinalLeg(
								"which is the mapped coefficient",
								By(mappedAt.At(f), onK))))
				}))
			sameLabels := arg.Have(
				"at a site of K, which is not a, the mapped tensor keeps U's labels",
				"∀i:B. i ∈ K ⇒ «mapped».labels(i) = U.labels(i)",
				By(fresh, SiteMapDef))
			sameChoices := arg.Have(
				"so its choices of labels on K are U's",
				"indexed_functions(K, λs:B. λk:num. 0, «mapped».labels) = "+
					"indexed_functions(K, λs:B. λk:num. 0, U.labels)",
				By(sameLabels, indexed_functions.IndexedFunctionsCongruence))
			arg.Show(
				"split each choice on insert(a, K) at a, swap the two sums, and sum the map's coefficients over K",
				CalcEq(
					Leg(
						arg.TermAs[A]("module_sum(R.add, "+
							"    R.zero, "+
							"    U.labels(a), "+
							"    λv:(num → num). "+
							"        module_sum(R.add, "+
							"            R.zero, "+
							"            indexed_functions(K, λs:B. λk:num. 0, U.labels), "+
							"            λf:(B → num → num). «laid»(v, f)))"),
						"a choice on insert(a, K) is a label v at a laid over a choice f on K",
						By(
							finiteK,
							fresh,
							finiteLabels,
							summands,
							Read(finite_sum.ModuleSumIndexedFunctionsInsert, comm_ring.AddMonoidOn.Read(R)))),
					Leg(
						arg.TermAs[A]("module_sum(R.add, "+
							"    R.zero, "+
							"    indexed_functions(K, λs:B. λk:num. 0, U.labels), "+
							"    λf:(B → num → num). module_sum(R.add, R.zero, U.labels(a), λv:(num → num). «laid»(v, f)))"),
						"the two finite sums are swapped",
						By(
							finiteK,
							finiteLabels,
							indexed_functions.IndexedFunctionsFinite,
							laidTerms,
							finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(R)).At(
								arg.TermAs[Set[Fun[Nat, Nat]]]("U.labels(a)"),
								arg.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("indexed_functions(K, λs:B. λk:num. 0, U.labels)"),
								arg.TermAs[Fun2[Fun[Nat, Nat], Fun[B, Fun[Nat, Nat]], A]]("«laid»")))),
					Leg(
						arg.TermAs[A]("module_sum(R.add, "+
							"    R.zero, "+
							"    indexed_functions(K, λs:B. λk:num. 0, U.labels), "+
							"    λf:(B → num → num). «weight»(f) * «mapped».coeff(λs:B. COND(s ∈ K, f(s), y(s))))"),
						"at each choice f on K the inner sum is the weight of f times the mapped coefficient",
						By(perChoice, finite_sum.ModuleSumCongruence)),
					FinalLeg(
						"and the choices on K of the mapped tensor's labels are U's",
						By(sameChoices))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			J, K *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]],
			onT, inJ Fact,
		) {
			finiteJ, finiteLabels, vanishT :=
				OnFinite.Read(onT), OnLabelsFinite.Read(onT), OnOffChoiceZero.Read(onT)
			finiteK := arg.Have(
				"K is finite, a subset of the finite J",
				"finite(K)",
				By(inJ, finiteJ, finite_set.FiniteSubset))
			arg.Show(
				"by induction on the finite set K, for every U at once",
				ByInduction(finite_set.FiniteInductFresh, finiteK, Generalizing(inJ),
					Case(
						"with no site mapped, the formula reads T's coefficients as U's, so T is U",
						Derive(func(b *Argument) {
							b.Assume() // ∅ ⊆ J: K ⊆ J at no site, which this case does not read
							b.FixAs[SiteTensor[A, B]]("U")
							b.FixAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
							given := b.Conjuncts(
								b.Assume(),
								"U is a tensor on J",
								"no site is mapped, so T and U have the same labels everywhere",
								"the entries lie in the carrier",
								"and T's coefficients are given by the formula over no sites")
							onU, sameAt, formula := given[0], given[1], given[3]
							coeffs := b.Have(
								"every coefficient of U lies in the carrier",
								"∀w:(B → num → num). U.coeff(w) ∈ R.carrier",
								By(onU, OnCoeffIn.Read(R)))
							sameLabels := b.Have(
								"T and U have the same labels",
								"T.labels = U.labels",
								By(sameAt, set_basic.NotInEmpty))
							noSites := b.Have(
								"so the formula over no sites is one times U's coefficient",
								"∀y:(B → num → num). "+
									"    module_sum(R.add, "+
									"        R.zero, "+
									"        indexed_functions(∅, λs:B. λk:num. 0, U.labels), "+
									"        λz:(B → num → num). "+
									"            module_sum(R.mul, R.one, ∅, λs:B. M(s, y(s), z(s))) * "+
									"            U.coeff(λs:B. COND(s ∈ ∅, z(s), y(s)))) = "+
									"    R.one * U.coeff(y)",
								Derive(func(c *Argument) {
									c.FixAs[Fun[B, Fun[Nat, Nat]]]()
									term := c.Have(
										"one times U's coefficient lies in the carrier",
										"R.one * U.coeff(y) ∈ R.carrier",
										By(comm_ring.OneIn.Read(R), coeffs, comm_ring.MulIn.Read(R)))
									c.Show(
										"the sum has its one term at λs. λk. 0, where the empty product is one and y is kept",
										Simp(
											Fwd(indexed_functions.IndexedFunctionsEmpty),
											Fwd(finite_sum.ModuleSumEmpty),
											Fwd(set_basic.NotInEmpty)),
										By(
											term,
											set_basic.InSing,
											finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(R)).At(
												c.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("{λs:B. λk:num. 0}"),
												c.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. 0"),
												c.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]]("λz:(B → num → num). R.one * U.coeff(y)")),
											set_order.SubsetRefl))
								}))
							coeffsAgree := b.Have(
								"T and U have the same coefficients",
								"∀y:(B → num → num). T.coeff(y) = U.coeff(y)",
								Derive(func(c *Argument) {
									y := c.FixAs[Fun[B, Fun[Nat, Nat]]]()
									c.Cases(c.Term("y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)"))
									c.When(
										"at a choice of T's labels the formula gives one times U's coefficient",
										func(d *Argument, isChoice Fact) {
											d.Show(
												"and one is the identity of the product",
												By(
													isChoice,
													formula.At(y),
													noSites.At(y),
													coeffs.At(y),
													comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R))))
										})
									c.Otherwise(
										"elsewhere both vanish, T and U having the same choices",
										func(d *Argument, offChoice Fact) {
											d.Show(
												"T's coefficient and U's are zero",
												By(offChoice, sameLabels, vanishT, OnOffChoiceZero.Read(onU)))
										})
								}))
							same := b.Have(
								"so T is U",
								"T = U",
								By(sameLabels, coeffsAgree, SiteTensorData.Ext))
							b.Show(
								"and U is a restriction of itself",
								same.Rw(),
								ByStructure(onU))
						}),
					),
					Case(
						"one more site: the matrix at a makes of U a restriction "+
							"V, and against V T satisfies the formula over the rest",
						Derive(func(b *Argument) {
							a := b.FixAs[B]("a")
							S := b.FixAs[Set[B]]("S")
							given := b.Conjuncts(
								b.Assume(),
								"the formula over S makes T a restriction of every tensor it holds against",
								"a is a new site",
								"S is finite")
							induction, fresh, finiteS := given[0], given[1], given[2]
							inside := b.Assume()
							U := b.FixAs[SiteTensor[A, B]]("U")
							M := b.FixAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]("M")
							hyps := b.Conjuncts(
								b.Assume(),
								"U is a tensor on J",
								"off insert(a, S), T and U have the same labels",
								"the entries lie in the carrier",
								"and T's coefficients are given by the formula over insert(a, S)")
							onU, sameAt, entries, formula := hyps[0], hyps[1], hyps[2], hyps[3]
							outsideU := OnOutside.Read(onU)
							aInJ := b.Have(
								"a is a site of J",
								"a ∈ J",
								BySets(inside))
							sInJ := b.Have(
								"and S lies in J",
								"S ⊆ J",
								BySets(inside))
							_, isV := b.LetAs[SiteTensor[A, B]](
								"V", "site_map(R, a, T.labels(a), λv:(num → num). λu:(num → num). M(a, v, u), U)")
							onV := b.Have(
								"the matrix at a takes U to a tensor V on J",
								"site_tensor_on(R, J, V)",
								By(Normalized, isV, onU, aInJ, finiteLabels, entries, Read(MapOn, R)))
							fromU := b.Have(
								"V is a restriction of U, one map at a site of J away",
								"site_restriction(R, J, V, U)",
								By(Normalized, isV, onU, aInJ, finiteLabels, entries, RestrictionRefl, RestrictionMap))
							labels := b.Have(
								"off S, T and V have the same labels: T's own at a, U's elsewhere",
								"∀s:B. s ∉ S ⇒ T.labels(s) = V.labels(s)",
								Simp(Fwd(isV), Fwd(SiteMapDef)),
								BySets(sameAt))
							overS := b.Have(
								"T satisfies the formula over S against V",
								Statement{
									Binders:    "∀y:(B → num → num).",
									Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)"},
									Conclusion: "T.coeff(y) = " +
										"module_sum(R.add, " +
										"    R.zero, " +
										"    indexed_functions(S, λs:B. λk:num. 0, V.labels), " +
										"    λz:(B → num → num). " +
										"        module_sum(R.mul, R.one, S, λs:B. M(s, y(s), z(s))) * " +
										"        V.coeff(λs:B. COND(s ∈ S, z(s), y(s))))",
								},
								Derive(func(c *Argument) {
									y := c.FixAs[Fun[B, Fun[Nat, Nat]]]()
									isChoice := c.Assume()
									sites := c.Unfolded(isChoice, indexed_functions.IndexedFunctionsDef)
									away := c.Have(
										"off insert(a, S) y has U's labels: T's on J, and the one label λk. 0 off J",
										"∀t:B. t ∉ insert(a, S) ⇒ y(t) ∈ U.labels(t)",
										BySets(sites, sameAt, outsideU))
									c.Show(
										"the formula over insert(a, S), with the labels at a summed out",
										Simp(Fwd(isV)),
										By(
											isChoice,
											formula.At(y),
											onU,
											finiteS,
											fresh,
											entries,
											aInJ,
											indexed_functions.IndexedFunctionsCoordinate,
											away,
											Read(peel, R).At(J, S, a, c.TermAs[Set[Fun[Nat, Nat]]]("T.labels(a)"), U, M, y)))
								}))
							toV := b.Have(
								"so by the induction T is a restriction of V",
								"site_restriction(R, J, T, V)",
								By(induction, sInJ, onV, labels, entries, overS))
							b.Show(
								"and restriction is transitive",
								ByStructure(toV, fromU))
						}),
					)))
		})
	}),
})}

// RestrictionByMatricesEverySite — RestrictionByMatrices with a matrix at every
// site of J: T is a restriction of U on J when T's coefficient at a choice y of
// its labels sums, over the choices z of U's labels on J, the product over J of
// the entries M(s, y(s), z(s)) times U's coefficient at z. Off J both tensors
// carry the one label λk. 0, and so do y and z, so z laid over y on J is z.
var RestrictionByMatricesEverySite = restrictionByMatricesEverySiteThm{family.Add(registry.ProofEntry{
	Name: "RestrictionByMatricesEverySite",
	Key:  "prop_8e57ed079a261f5b",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀M:(B → (num → num) → (num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀s:B. ∀v u:(num → num). M(s, v, u) ∈ R.carrier",
			"∀y:(B → num → num). " +
				"    y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ " +
				"    T.coeff(y) = " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        indexed_functions(J, λs:B. λk:num. 0, U.labels), " +
				"        λz:(B → num → num). «weight»(y, z) * U.coeff(z))",
		},
		Conclusion: "site_restriction(R, J, T, U)",
		Abbrev: Abbrev{
			{Name: "weight", Text: "λy:(B → num → num). λz:(B → num → num). " +
				"    module_sum(R.mul, R.one, J, λs:B. M(s, y(s), z(s)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		M *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
		onT, onU, entries, formula Fact,
	) {
		sameOff := a.Have(
			"off J, T and U have the same labels, the one label λk. 0",
			"∀s:B. s ∉ J ⇒ T.labels(s) = U.labels(s)",
			By(Normalized, OnOutside.Read(onT), OnOutside.Read(onU)))
		laidFormula := a.Have(
			"so T's coefficients are given by the formula with z laid over y on J",
			Statement{
				Binders:    "∀y:(B → num → num).",
				Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)"},
				Conclusion: "T.coeff(y) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    indexed_functions(J, λs:B. λk:num. 0, U.labels), " +
					"    λz:(B → num → num). «weight»(y, z) * U.coeff(λs:B. COND(s ∈ J, z(s), y(s))))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
				isChoice := b.Assume()
				terms := b.Have(
					"at a choice z of U's labels, z laid over y on J is z",
					Statement{
						Binders:    "∀z:(B → num → num).",
						Hypotheses: []string{"z ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)"},
						Conclusion: "«weight»(y, z) * U.coeff(λs:B. COND(s ∈ J, z(s), y(s))) = «weight»(y, z) * U.coeff(z)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[B, Fun[Nat, Nat]]]("z")
						zIn := c.Assume()
						laid := c.Have(
							"site by site: z at a site of J, and off J both y and z are λk. 0",
							"(λs:B. COND(s ∈ J, z(s), y(s))) = z",
							Funext(),
							ByIndex(isChoice, zIn))
						c.Show(
							"so the two terms are one",
							laid.Rw(),
							Basic())
					}))
				b.Show(
					"so the formula's terms are the terms laid over y",
					By(
						isChoice,
						formula.At(y),
						terms,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("indexed_functions(J, λs:B. λk:num. 0, U.labels)"),
							b.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]](
								"λz:(B → num → num). «weight»(y, z) * U.coeff(λs:B. COND(s ∈ J, z(s), y(s)))"),
							b.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]]("λz:(B → num → num). «weight»(y, z) * U.coeff(z)"))))
			}))
		a.Show(
			"one matrix at each site of J, K = J in RestrictionByMatrices",
			By(
				onT,
				onU,
				sameOff,
				entries,
				laidFormula,
				set_order.SubsetRefl.At(J),
				Read(RestrictionByMatrices, R).At(J, J, T, U, M)))
	}),
})}

// RestrictionAtSite — T is a restriction of U on J when one matrix M at a site o of J takes U to T:
// off o the labels agree, and T's coefficient at y sums, over U's labels u at o, M(y(o), u) times
// U's coefficient at y with u laid at o. It is RestrictionByMatrices at the one site o: a choice of
// U's labels on {o} is a label at o laid over the one choice on no sites
// (finite_sum.ModuleSumIndexedFunctionsInsert), and the product over {o} is its one factor.
var RestrictionAtSite = restrictionAtSiteThm{family.Add(registry.ProofEntry{
	Name: "RestrictionAtSite",
	Key:  "prop_bc3a2a030223a41b",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀o:B. " +
			"∀T U:site_tensor(A, B). " +
			"∀M:((num → num) → (num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"o ∈ J",
			"∀s:B. s ≠ o ⇒ T.labels(s) = U.labels(s)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
			"∀y:(B → num → num). y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ T.coeff(y) = «row»(y)",
		},
		Conclusion: "site_restriction(R, J, T, U)",
		Abbrev: Abbrev{
			{Name: "row", Text: "λy:(B → num → num). " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        U.labels(o), " +
				"        λu:(num → num). M(y(o), u) * U.coeff(λs:B. COND(s = o, u, y(s))))"},
			{Name: "summand", Text: "λy z:(B → num → num). " +
				"    module_sum(R.mul, R.one, {o}, λs:B. M(y(s), z(s))) * " +
				"    U.coeff(λs:B. COND(s ∈ {o}, z(s), y(s)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		o *Expr[B],
		T, U *Expr[SiteTensor[A, B]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		onT, onU, oIn, sameOff, entries, coefficients Fact,
	) {
		additive, multiplicative := comm_ring.AddMonoidOn.Read(R), comm_ring.MulMonoidOn.Read(R)
		none := a.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. 0")
		site := a.TermAs[Set[B]]("{o}")
		atO := a.Have(
			"o is the one site of {o}",
			"o ∈ {o}",
			By(set_basic.InSing))
		regroup := a.Have(
			"the sum over the choices of U's labels on {o} is the sum over its labels at o",
			"∀y:(B → num → num). "+
				"    module_sum(R.add, "+
				"        R.zero, "+
				"        indexed_functions({o}, λs:B. λk:num. 0, U.labels), "+
				"        «summand»(y)) = "+
				"    «row»(y)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
				summands := b.Have(
					"every summand lies in R",
					"∀z:(B → num → num). «summand»(y, z) ∈ R.carrier",
					By(
						entries,
						onU,
						comm_ring.MulIn.Read(R),
						finite_sum.ModuleSumIn.Read(multiplicative),
						finite_set.FiniteSing,
						OnCoeffIn.Read(R)))
				expand := b.Have(
					"a choice on {o} is a label v at o laid over the one choice on no sites",
					"module_sum(R.add, R.zero, indexed_functions({o}, λs:B. λk:num. 0, U.labels), «summand»(y)) = "+
						"module_sum(R.add, "+
						"    R.zero, "+
						"    U.labels(o), "+
						"    λv:(num → num). "+
						"        module_sum(R.add, "+
						"            R.zero, "+
						"            indexed_functions(∅, λs:B. λk:num. 0, U.labels), "+
						"            λf:(B → num → num). «summand»(y, λi:B. COND(i = o, v, f(i)))))",
					By(
						summands,
						onU,
						finite_set.FiniteRules,
						set_basic.NotInEmpty,
						OnLabelsFinite,
						finite_sum.ModuleSumIndexedFunctionsInsert.Read(additive).At(
							b.TermAs[Set[B]]("∅"),
							o,
							none,
							b.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("U.labels"),
							b.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]]("«summand»(y)"))))
				terms := b.Have(
					"at each label v the inner sum is its one term, v laid at o",
					"∀v:(num → num). "+
						"    module_sum(R.add, "+
						"        R.zero, "+
						"        indexed_functions(∅, λs:B. λk:num. 0, U.labels), "+
						"        λf:(B → num → num). «summand»(y, λi:B. COND(i = o, v, f(i)))) = "+
						"    M(y(o), v) * U.coeff(λs:B. COND(s = o, v, y(s)))",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("v")
						product := c.Have(
							"the product over {o} is its one factor",
							"module_sum(R.mul, R.one, {o}, λs:B. M(y(s), COND(s = o, v, λk:num. 0))) = M(y(o), v)",
							By(
								entries,
								atO,
								set_order.SubsetRefl.At(site),
								finite_sum.ModuleSumSingle.Read(multiplicative).At(
									site,
									o,
									c.TermAs[Fun[B, A]]("λs:B. M(y(s), COND(s = o, v, λk:num. 0))"))))
						laid := c.Have(
							"the summand at v laid at o lies in R",
							"«summand»(y, λi:B. COND(i = o, v, λk:num. 0)) ∈ R.carrier",
							By(summands))
						chosen := c.Have(
							"λs. λk. 0 is the one choice",
							"(λs:B. λk:num. 0) ∈ {λs:B. λk:num. 0}",
							By(set_basic.InSing))
						outer := c.Have(
							"a sum over one choice is its term",
							"module_sum(R.add, "+
								"    R.zero, "+
								"    {λs:B. λk:num. 0}, "+
								"    λf:(B → num → num). «summand»(y, λi:B. COND(i = o, v, f(i)))) = "+
								"«summand»(y, λi:B. COND(i = o, v, λk:num. 0))",
							By(
								laid,
								chosen,
								set_order.SubsetRefl.At(c.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("{λs:B. λk:num. 0}")),
								finite_sum.ModuleSumSingle.Read(additive).At(
									c.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("{λs:B. λk:num. 0}"),
									none,
									c.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]](
										"λf:(B → num → num). «summand»(y, λi:B. COND(i = o, v, f(i)))"))))
						c.Show(
							"v laid at o and then over y is y with v at o",
							Simp(Fwd(indexed_functions.IndexedFunctionsEmpty)),
							outer.Rw(),
							product.Rw(),
							Simp(Fwd(set_basic.InSing)),
							Basic())
					}))
				b.Show(
					"so the two sums agree term by term",
					By(expand, terms, finite_sum.ModuleSumCongruence))
			}))
		inside := a.Have(
			"the site o lies in J",
			"{o} ⊆ J",
			BySets(oIn))
		offSite := a.Have(
			"off {o} the labels agree",
			"∀s:B. s ∉ {o} ⇒ T.labels(s) = U.labels(s)",
			By(Normalized, sameOff, set_basic.InSing))
		formula := a.Have(
			"T's coefficients are the sums over the choices of U's labels on {o}",
			Statement{
				Binders:    "∀y:(B → num → num).",
				Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)"},
				Conclusion: "T.coeff(y) = " +
					"module_sum(R.add, R.zero, indexed_functions({o}, λs:B. λk:num. 0, U.labels), «summand»(y))",
			},
			By(regroup, coefficients))
		a.Show(
			"one matrix at the site o",
			By(
				onT,
				onU,
				inside,
				offSite,
				entries,
				formula,
				Read(RestrictionByMatrices, R).At(
					J,
					site,
					T,
					U,
					a.Term("λs:B. M"))))
	}),
})}

// RestrictionByLabelMap — T is a restriction of U on J when a map φ takes each
// label of T at a site of J to a label of U there, and T's coefficient at a
// choice y of its labels is U's coefficient at the copy of y, the labels φ sends
// y's to, site by site; φ need not be one-to-one. The maps are the copy
// matrices, one at each site of J, with entry one where u = φ(s, v) and zero
// elsewhere, and RestrictionByMatricesEverySite asks for T's coefficient at y
// as a sum over the choices z of U's labels. The copy of y is one of them. The
// product of the entries over J is one there, and zero at any other choice,
// which differs from the copy at a site of J where the entry is zero; so the sum
// keeps its one term at the copy, U's coefficient there, which is T's at y.
var RestrictionByLabelMap = restrictionByLabelMapThm{family.Add(registry.ProofEntry{
	Name: "RestrictionByLabelMap",
	Key:  "prop_3a15b6966c7aa977",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀φ:(B → (num → num) → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀s:B. ∀u:(num → num). s ∈ J ∧ u ∈ T.labels(s) ⇒ φ(s, u) ∈ U.labels(s)",
			"∀y:(B → num → num). " +
				"    y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ " +
				"    T.coeff(y) = U.coeff(λs:B. COND(s ∈ J, φ(s, y(s)), λk:num. 0))",
		},
		Conclusion: "site_restriction(R, J, T, U)",
		Abbrev: Abbrev{
			{Name: "copy", Text: "λy:(B → num → num). λs:B. COND(s ∈ J, φ(s, y(s)), λk:num. 0)"},
			{Name: "weight", Text: "λy:(B → num → num). λz:(B → num → num). " +
				"    module_sum(R.mul, R.one, J, λs:B. COND(z(s) = φ(s, y(s)), R.one, R.zero))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		φ *Arrow2[B, Fun[Nat, Nat], Fun[Nat, Nat]],
		onT, onU, labels, coeffsAt Fact,
	) {
		finiteJ, finiteLabels := OnFinite.Read(onU), OnLabelsFinite.Read(onU)
		coeffs := a.Have(
			"every coefficient of U lies in the carrier",
			"∀w:(B → num → num). U.coeff(w) ∈ R.carrier",
			By(onU, OnCoeffIn.Read(R)))
		entries := a.Have(
			"the entries of the copy matrices, one and zero, lie in the carrier",
			"∀s:B. ∀v u:(num → num). COND(u = φ(s, v), R.one, R.zero) ∈ R.carrier",
			By(comm_ring.OneIn.Read(R), comm_ring.ZeroIn.Read(R)))
		formula := a.Have(
			"T's coefficient at y sums, over U's choices z on J, "+
				"the product of the copy entries times U's coefficient",
			Statement{
				Binders:    "∀y:(B → num → num).",
				Hypotheses: []string{"y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)"},
				Conclusion: "T.coeff(y) = " +
					"module_sum(R.add, " +
					"    R.zero, " +
					"    indexed_functions(J, λs:B. λk:num. 0, U.labels), " +
					"    λz:(B → num → num). «weight»(y, z) * U.coeff(z))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[B, Fun[Nat, Nat]]]()
				isChoice := b.Assume()
				copied := b.TermAs[Fun[B, Fun[Nat, Nat]]]("«copy»(y)")
				choices := b.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("indexed_functions(J, λs:B. λk:num. 0, U.labels)")
				copyIn := b.Have(
					"the copy of y is a choice of U's labels: φ takes y's labels on J to U's, and off J it is λk. 0",
					"«copy»(y) ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(isChoice, labels, indexed_functions.IndexedFunctionsCoordinate))
				terms := b.Have(
					"each term of the sum is U's coefficient at the copy "+
						"where z is the copy, and zero at every other choice",
					Statement{
						Binders:    "∀z:(B → num → num).",
						Hypotheses: []string{"z ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)"},
						Conclusion: "«weight»(y, z) * U.coeff(z) = COND(z = «copy»(y), U.coeff(«copy»(y)), R.zero)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[B, Fun[Nat, Nat]]]()
						choice := c.Assume()
						c.Cases(c.Term("z = «copy»(y)"))
						c.When(
							"at the copy every entry is one",
							func(d *Argument, isCopy Fact) {
								ones := d.Have(
									"every factor of the product over J is one",
									"«weight»(y, «copy»(y)) = R.one",
									By(finiteJ, finite_sum.ModuleSumIdentity.Read(comm_ring.MulMonoidOn.Read(R))))
								d.Show(
									"so the term is one times U's coefficient at the copy",
									isCopy.Rw(),
									By(ones, coeffs, comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R))))
							})
						c.Otherwise(
							"any other choice differs from the copy at a site t of J, where the entry is zero",
							func(d *Argument, other Fact) {
								t, apart := d.ObtainAs[B](
									"a site of J where z and the copy differ",
									"∃t:B. t ∈ J ∧ z(t) ≠ φ(t, y(t))",
									ByIndex(other, choice, copyIn))
								factors := d.TermAs[Fun[B, A]]("λs:B. COND(z(s) = φ(s, y(s)), R.one, R.zero)")
								zero := d.Have(
									"the factor at t is zero, and so is the product over J",
									"«weight»(y, z) = R.zero",
									By(
										finiteJ,
										apart,
										comm_ring.OneIn.Read(R),
										comm_ring.ZeroIn.Read(R),
										comm_ring.MulLeftZeroOn.Read(R),
										finite_sum.ModuleSumAbsorbing.Read(comm_ring.MulMonoidOn.Read(R)).At(
											J,
											t,
											d.TermAs[A]("R.zero"),
											factors)))
								d.Show(
									"and zero times U's coefficient is zero",
									By(other, zero, coeffs, comm_ring.MulLeftZeroOn.Read(R)))
							})
					}))
				delta := b.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]](
					"λz:(B → num → num). COND(z = «copy»(y), U.coeff(«copy»(y)), R.zero)")
				b.Show(
					"the sum keeps its one term, at the copy, where it is U's coefficient, which is T's at y",
					CalcEq(
						Leg(
							b.TermAs[A]("U.coeff(«copy»(y))"),
							"T's coefficient at y is U's at the copy, by hypothesis",
							By(coeffsAt.At(y), isChoice)),
						Leg(
							b.TermAs[A](
								"module_sum(R.add, "+
									"    R.zero, "+
									"    indexed_functions(J, λs:B. λk:num. 0, U.labels), "+
									"    λz:(B → num → num). COND(z = «copy»(y), U.coeff(«copy»(y)), R.zero))"),
							"a finite sum over U's choices whose one nonzero term is at the copy",
							By(
								copyIn,
								finiteJ,
								finiteLabels,
								coeffs,
								indexed_functions.IndexedFunctionsFinite,
								comm_ring.ZeroIn.Read(R),
								finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).At(
									choices, copied, delta))),
						FinalLeg(
							"and each of its terms is the term of the sum over the copy matrices",
							By(
								terms,
								finite_sum.ModuleSumCongruence.At(
									b.TermAs[Op[A]]("R.add"),
									b.TermAs[A]("R.zero"),
									choices,
									delta,
									b.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]](
										"λz:(B → num → num). «weight»(y, z) * U.coeff(z)"))))))
			}))
		a.Show(
			"the copy matrices at the sites of J take U to T",
			By(
				onT,
				onU,
				entries,
				formula,
				Read(RestrictionByMatricesEverySite, R).At(
					J,
					T,
					U,
					a.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
						"λs:B. λv:(num → num). λu:(num → num). COND(u = φ(s, v), R.one, R.zero)"))))
	}),
})}

// RestrictionBothWays — two tensors on J restrict to each other when a map φ
// renames T's labels at each site of J as U's, a map ψ renames U's back as T's
// with φ undoing ψ, and T's coefficient at each choice of its labels is U's at
// the renamed choice. One way it is RestrictionByLabelMap along φ. The other way
// a choice z of U's labels is the renaming under φ of its renaming under ψ, a
// choice of T's labels, so U's coefficient at z is T's there:
// RestrictionByLabelMap along ψ.
var RestrictionBothWays = restrictionBothWaysThm{family.Add(registry.ProofEntry{
	Name: "RestrictionBothWays",
	Key:  "prop_c989038dddc67653",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀φ ψ:(B → (num → num) → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀s:B. ∀w:(num → num). s ∈ J ∧ w ∈ T.labels(s) ⇒ φ(s, w) ∈ U.labels(s)",
			"∀s:B. ∀w:(num → num). s ∈ J ∧ w ∈ U.labels(s) ⇒ ψ(s, w) ∈ T.labels(s) ∧ φ(s, ψ(s, w)) = w",
			"∀y:(B → num → num). " +
				"    y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ " +
				"    T.coeff(y) = U.coeff(λs:B. COND(s ∈ J, φ(s, y(s)), λk:num. 0))",
		},
		Conclusion: "site_restriction(R, J, T, U) ∧ site_restriction(R, J, U, T)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		φ, ψ *Arrow2[B, Fun[Nat, Nat], Fun[Nat, Nat]],
		onT, onU, forth, back, coefficients Fact,
	) {
		returned := a.Have(
			"at a choice z of U's labels U's coefficient is T's at the copy of z under ψ",
			Statement{
				Binders:    "∀z:(B → num → num).",
				Hypotheses: []string{"z ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)"},
				Conclusion: "U.coeff(z) = T.coeff(λs:B. COND(s ∈ J, ψ(s, z(s)), λk:num. 0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("z")
				choice := b.Assume()
				copied := b.TermAs[Fun2[B, Nat, Nat]]("λs:B. COND(s ∈ J, ψ(s, z(s)), λk:num. 0)")
				copyIn := b.Have(
					"ψ takes z's labels on J to T's, so the copy of z is a choice of T's labels",
					"(λs:B. COND(s ∈ J, ψ(s, z(s)), λk:num. 0)) ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(choice, back, indexed_functions.IndexedFunctionsCoordinate))
				undone := b.Have(
					"φ undoes ψ, so the copy of that copy under φ is z again",
					"(λs:B. COND(s ∈ J, φ(s, COND(s ∈ J, ψ(s, z(s)), λk:num. 0)), λk:num. 0)) = z",
					Funext(),
					Derive(func(c *Argument) {
						s := c.FixAs[B]("s")
						c.FixAs[Nat]("k")
						c.Cases(c.Term("s ∈ J"))
						c.When(
							"at a site of J, φ undoes ψ at z's label there",
							func(d *Argument, inJ Fact) {
								d.Show(
									"z's label at s is one of U's",
									ByIndex(Normalized, inJ, choice, back.At(s, d.TermAs[Fun[Nat, Nat]]("z(s)"))))
							})
						c.Otherwise(
							"off J both are λk. 0",
							func(d *Argument, offJ Fact) {
								d.Show(
									"a choice over J is λk. 0 off J",
									ByIndex(Normalized, offJ, choice))
							})
					}))
				b.Show(
					"so z is the copy under φ of a choice of T's labels, where U's coefficient is T's",
					By(coefficients.At(copied), copyIn, undone))
			}))
		a.Show(
			"φ and ψ carry the labels each way, and the coefficients agree along each",
			By(
				onT,
				onU,
				forth,
				back,
				coefficients,
				returned,
				Read(RestrictionByLabelMap, R).At(J, T, U, φ),
				Read(RestrictionByLabelMap, R).At(J, U, T, ψ)))
	}),
})}

// ZeroRestriction — over a commutative ring, two tensors on J whose
// coefficients all vanish are restrictions of each other. The zero matrix at
// every site of J takes either to the other (RestrictionByMatricesEverySite):
// each term of its formula is a product of entries, which lies in the ring,
// times a coefficient of the tensor it starts from, which is zero, so the
// formula sums zeros over the finitely many choices of labels and gives zero,
// the coefficient of the tensor it is to reach.
var ZeroRestriction = zeroRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ZeroRestriction",
	Key:  "prop_5279d4f455a870dd",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀y:(B → num → num). T.coeff(y) = R.zero",
			"∀y:(B → num → num). U.coeff(y) = R.zero",
		},
		Conclusion: "site_restriction(R, J, T, U) ∧ site_restriction(R, J, U, T)",
		Abbrev: Abbrev{
			// The product over J of the zero matrix's entries.
			{Name: "product", Text: "module_sum(R.mul, R.one, J, λs:B. R.zero)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		onT, onU, zeroT, zeroU Fact,
	) {
		finiteJ := OnFinite.Read(onT)
		zeroMatrix := a.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]](
			"λs:B. λv:(num → num). λu:(num → num). R.zero")
		product := a.Have(
			"the product over J of the zero matrix's entries lies in the ring",
			"«product» ∈ R.carrier",
			By(finiteJ, comm_ring.ZeroIn.Read(R), finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R))))
		sums := a.Have(
			"so at a tensor on J whose coefficients vanish, the zero "+
				"matrix's formula sums zeros, over finitely many choices of labels",
			Statement{
				Binders: "∀X:site_tensor(A, B).",
				Hypotheses: []string{
					"site_tensor_on(R, J, X)",
					"∀y:(B → num → num). X.coeff(y) = R.zero",
				},
				Conclusion: "module_sum(R.add, " +
					"    R.zero, " +
					"    indexed_functions(J, λs:B. λk:num. 0, X.labels), " +
					"    λz:(B → num → num). «product» * X.coeff(z)) = " +
					"R.zero",
			},
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[A, B]]("X")
				given := b.Conjuncts(
					b.Assume(),
					"X is a tensor on J",
					"whose coefficients vanish")
				b.Show(
					"each term is the product times zero",
					By(
						finiteJ,
						product,
						given[1],
						OnLabelsFinite.Read(given[0]),
						comm_ring.MulRightZeroOn.Read(R),
						indexed_functions.IndexedFunctionsFinite,
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).At(
							b.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("indexed_functions(J, λs:B. λk:num. 0, X.labels)"),
							b.TermAs[Fun[Fun[B, Fun[Nat, Nat]], A]](
								"λz:(B → num → num). «product» * X.coeff(z)"))))
			}))
		a.Show(
			"the zero matrix at every site of J takes either tensor to the other",
			By(
				onT,
				onU,
				zeroT,
				zeroU,
				sums,
				comm_ring.ZeroIn.Read(R),
				Read(RestrictionByMatricesEverySite, R).At(J, T, U, zeroMatrix),
				Read(RestrictionByMatricesEverySite, R).At(J, U, T, zeroMatrix)))
	}),
})}

// LabelNumbering — every tensor on J is a restriction of a tensor whose labels
// at each site of J are the first numbers, and that tensor is a restriction of
// it: renumbering the local bases changes a tensor only up to restriction both
// ways. At each site s the numbers below the count of T's labels, read as
// labels, correspond one to one with T's labels by two maps E(s) and D(s)
// inverse to each other. U has those numbers as its labels on J, and at a
// choice z of them T's coefficient at the labels E sends z to. So U is T with
// its labels renamed by E, and D renames them back, E undoing D:
// RestrictionBothWays.
var LabelNumbering = labelNumberingThm{family.Add(registry.ProofEntry{
	Name: "LabelNumbering",
	Key:  "prop_df0dd27bc9a6d2b1",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
		},
		Conclusion: "∃U:site_tensor(A, B). " +
			"    site_tensor_on(R, J, U) ∧ " +
			"    (∀s:B. s ∈ J ⇒ U.labels(s) = number_labels(card(T.labels(s)))) ∧ " +
			"    site_restriction(R, J, T, U) ∧ " +
			"    site_restriction(R, J, U, T)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		onT Fact,
	) {
		finiteJ, finiteLabels := OnFinite.Read(onT), OnLabelsFinite.Read(onT)
		_, numbersDef := a.LetAs[Fun[B, Set[Fun[Nat, Nat]]]](
			"N", "λs:B. number_labels(card(T.labels(s)))")
		correspond := a.Have(
			"at each site the numbers below the count of T's labels correspond one to one with them",
			"∀s:B. ∃e d:((num → num) → num → num). "+
				"    (∀v:(num → num). v ∈ N(s) ⇒ e(v) ∈ T.labels(s) ∧ d(e(v)) = v) ∧ "+
				"    (∀u:(num → num). u ∈ T.labels(s) ⇒ d(u) ∈ N(s) ∧ e(d(u)) = u)",
			Simp(Fwd(numbersDef)),
			By(finiteLabels, NumberLabelsBijection))
		E, D, inverses := a.Obtain2As[Fun2[B, Fun[Nat, Nat], Fun[Nat, Nat]], Fun2[B, Fun[Nat, Nat], Fun[Nat, Nat]]](
			"choose such a pair of maps E(s) and D(s) at every site",
			"∃E D:(B → (num → num) → num → num). ∀s:B. "+
				"    (∀v:(num → num). v ∈ N(s) ⇒ E(s, v) ∈ T.labels(s) ∧ D(s, E(s, v)) = v) ∧ "+
				"    (∀u:(num → num). u ∈ T.labels(s) ⇒ D(s, u) ∈ N(s) ∧ E(s, D(s, u)) = u)",
			By(correspond))
		U, UDef := a.LetAs[SiteTensor[A, B]](
			"U",
			"site_tensor_of(λs:B. COND(s ∈ J, N(s), {λk:num. 0}), "+
				"    λz:(B → num → num). "+
				"        COND(z ∈ indexed_functions(J, λs:B. λk:num. 0, λs:B. COND(s ∈ J, N(s), {λk:num. 0})), "+
				"            T.coeff(λs:B. COND(s ∈ J, E(s, z(s)), λk:num. 0)), "+
				"            R.zero))")
		numbered := a.Have(
			"U's labels at a site of J are the numbers below the count of T's",
			"∀s:B. s ∈ J ⇒ U.labels(s) = N(s)",
			Simp(Fwd(UDef), Fwd(SiteLabelsDef)),
			a.ForEach(func(_ *Expr[B]) Action {
				return Basic()
			}))
		coefficientsOfU := a.Have(
			"at a choice z of U's labels its coefficient is T's at the labels E sends z to",
			Statement{
				Binders:    "∀z:(B → num → num).",
				Hypotheses: []string{"z ∈ indexed_functions(J, λs:B. λk:num. 0, U.labels)"},
				Conclusion: "U.coeff(z) = T.coeff(λs:B. COND(s ∈ J, E(s, z(s)), λk:num. 0))",
			},
			Simp(Fwd(UDef), Fwd(SiteCoeffDef), Fwd(SiteLabelsDef)),
			a.ForEach(func(_ *Expr[Fun[B, Fun[Nat, Nat]]]) Action {
				return Basic()
			}))
		onU := a.Have(
			"U is a tensor on J",
			"site_tensor_on(R, J, U)",
			Simp(Fwd(SiteTensorOnDef), Fwd(UDef)),
			SplitConjAll(
				Case(
					"J is finite",
					By(finiteJ)),
				Case(
					"the labels are the numbers below a count at a site of J "+
						"and the one label λk. 0 elsewhere, finitely many either way",
					Simp(Fwd(numbersDef)),
					By(NumberLabelsCard, finite_set.FiniteSing)),
				Case(
					"a site outside J has the one label λk. 0",
					a.ForEach(func(_ *Expr[B]) Action {
						return Basic()
					})),
				Case(
					"a coefficient is one of T's or zero, in the carrier either way",
					By(onT, OnCoeffIn.Read(R), comm_ring.ZeroIn.Read(R))),
				Case(
					"off the choices of U's labels the coefficient is zero",
					a.ForEach(func(_ *Expr[Fun[B, Fun[Nat, Nat]]]) Action {
						return Basic()
					})),
			))
		forth := a.Have(
			"E sends the labels of U at a site of J, the numbers there, to labels of T",
			"∀s:B. ∀u:(num → num). s ∈ J ∧ u ∈ U.labels(s) ⇒ E(s, u) ∈ T.labels(s)",
			By(Normalized, numbered, inverses))
		back := a.Have(
			"D sends the labels of T at a site of J to numbers, labels of U, and E undoes D",
			"∀s:B. ∀u:(num → num). s ∈ J ∧ u ∈ T.labels(s) ⇒ D(s, u) ∈ U.labels(s) ∧ E(s, D(s, u)) = u",
			By(Normalized, numbered, inverses))
		a.Take(U)
		a.Show(
			"U is a tensor on J numbered at each site of J, and E and D "+
				"rename each one's labels as the other's, keeping the coefficients",
			By(
				onU,
				onT,
				numbered,
				forth,
				back,
				coefficientsOfU,
				Read(RestrictionBothWays, R).At(J, U, T, E, D)))
	}),
})}
