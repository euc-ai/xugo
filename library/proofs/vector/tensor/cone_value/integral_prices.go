// integral_prices.go — the integral elements of a tensor functional's field
// and the prices over them: the integral elements form a subring; a
// restriction over them is an integral restriction of the one-member
// families, and conversely an integral restriction is one over the field;
// the valuation vanishes at one, the functional prices the unit at zero and
// the diagonal with two labels at the width times log 2, and the width of two
// points is their distance; the site operations over the integral elements
// are those over the field; the width of a set dominates the distance of any
// two of its points and is not negative; and
// over the integral elements the functional is a spectral price whose
// distance is the Euclidean one times log 2.

package cone_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralElementsSubring — under a tensor functional, the elements of K that are zero or
// where ν is at most zero form a subring of K: ν vanishes at one and at minus one, since each
// is its own square up to sign, so negation keeps ν; ν adds on products of nonzero elements;
// and a sum of two nonzero summands that does not vanish has ν at most the larger of theirs.
var IntegralElementsSubring = integralElementsSubringThm{family.Add(registry.ProofEntry{
	Name: "IntegralElementsSubring",
	Key:  "prop_a172da33890a6c7d",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀p:(site_tensor(A, num → real) → real).",
		Hypotheses: []string{"tensor_functional(K, ν, p)"},
		Conclusion: "subring(field_ring(K), «integral»)",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		functional Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")
		isField, valuation := parts[0], parts[1]
		ring := field.RingOn.Read(isField)
		one := comm_ring.OneIn.Read(ring)
		oneNotZero := field.OneNotZeroOn.Read(isField)
		unit := a.TermAs[A]("K.one")
		minusUnit := a.TermAs[A]("-K.one")
		valueOne := a.Have(
			"ν vanishes at one, which is its own square",
			"ν(K.one) = &0",
			ByArith(one, oneNotZero, valuation.At(unit, unit)))
		valueMinusOne := a.Have(
			"ν vanishes at minus one, whose square is one",
			"ν(-K.one) = &0",
			ByArith(
				one,
				oneNotZero,
				valuation.At(minusUnit, minusUnit),
				valueOne,
				At(comm_ring.NegIn.Read(ring), unit)))
		a.Show(
			"the integral elements lie in K and are closed under the ring operations",
			Unfold(comm_ring.SubringDef),
			SplitConjAll(
				Case(
					"they are elements of K",
					BySets()),
				Case(
					"zero is integral",
					BySets(comm_ring.ZeroIn.Read(ring))),
				Case(
					"one is integral",
					ByArith(one, valueOne)),
				Case(
					"a sum of integral elements is integral",
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						both := b.Assume()
						sum := At(comm_ring.AddIn.Read(ring), x, y)
						b.Cases(b.TermAs[Bool]("x = K.zero"))
						b.When(
							"with x zero the sum is y",
							func(c *Argument, zero Fact) {
								c.Show(
									"y is integral",
									ByArith(zero, both, sum))
							})
						b.Otherwise(
							"x is not zero",
							func(c *Argument, nonzeroX Fact) {
								c.Cases(c.TermAs[Bool]("y = K.zero"))
								c.When(
									"with y zero the sum is x",
									func(d *Argument, zero Fact) {
										d.Show(
											"x is integral",
											ByArith(zero, both, sum))
									})
								c.Otherwise(
									"with both summands nonzero ν of the sum is at most the larger of theirs",
									func(d *Argument, nonzeroY Fact) {
										d.Show(
											"so it is at most zero",
											ByArith(nonzeroX, nonzeroY, both, valuation.At(x, y), sum))
									})
							})
					})),
				Case(
					"the negative of an integral element is integral",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						in := b.Assume()
						b.Cases(b.TermAs[Bool]("x = K.zero"))
						b.When(
							"the negative of zero is zero",
							func(c *Argument, zero Fact) {
								c.Show(
									"zero is integral",
									ByArith(comm_ring.ZeroIn.Read(ring), zero))
							})
						b.Otherwise(
							"otherwise -x is minus one times x, and ν adds",
							func(c *Argument, nonzero Fact) {
								c.Show(
									"so ν(-x) is ν(x)",
									ByArith(
										one,
										oneNotZero,
										nonzero,
										in,
										valueMinusOne,
										valuation.At(minusUnit, x),
										At(comm_ring.NegIn.Read(ring), unit),
										At(comm_ring.NegOneMulOn.Read(ring), x),
										At(comm_ring.NegIn.Read(ring), x)))
							})
					})),
				Case(
					"a product of integral elements is integral, ν adding on nonzero factors",
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						both := b.Assume()
						b.Show(
							"a vanishing product has a vanishing factor, and otherwise the values add",
							ByArith(
								both,
								valuation.At(x, y),
								At(comm_ring.MulIn.Read(ring), x, y),
								At(field.MulEqZeroOn.Read(isField), x, y)))
					}))))
	}),
})}

// IntegralRestrictionSimultaneous — a restriction over the integral elements of K is an
// integral restriction of the one-member families: each site map of the chain from T to U
// has integral entries, and over the integral elements it is the same map as over K, since a
// site map reads only the ring's operations; so prepending the maps one at a time to the
// empty chain at U builds the chain of the simultaneous restriction.
var IntegralRestrictionSimultaneous = integralRestrictionSimultaneousThm{family.Add(registry.ProofEntry{
	Name: "IntegralRestrictionSimultaneous",
	Key:  "prop_e947c74ce849180f",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"site_restriction(restrict_ring(field_ring(K), «integral»), S, T, U)"},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U)",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
			{Name: "step", Text: "λX Y:(num → site_tensor(A, B)). " +
				"    (∀e:num. e ∈ {0} ⇒ X(e) = Y(e)) ∨ " +
				"    (∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
				"        s ∈ S ∧ " +
				"        finite(L) ∧ " +
				"        (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
				"        (∀e:num. e ∈ {0} ⇒ X(e) = site_map(field_ring(K), s, L, M, Y(e))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		restriction Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(restriction, site_tensor.SiteRestrictionDef),
			"U is a tensor on S with integral coefficients",
			"T comes from U by a chain of integral site maps")
		onParts := a.Conjuncts(
			a.Unfolded(parts[0], site_tensor.SiteTensorOnDef),
			"S is finite",
			"each site carries finitely many labels",
			"the sites off S carry the one label",
			"the coefficients at the choices of labels are integral",
			"the other coefficients vanish")
		onField := a.Have(
			"so U is a tensor on S over K",
			"site_tensor_on(field_ring(K), S, U)",
			Unfold(site_tensor.SiteTensorOnDef),
			BySets(onParts[0], onParts[1], onParts[2], onParts[3], onParts[4]))
		sameMap := a.Have(
			"a site map reads only the ring's operations, which the integral elements share with K",
			"∀s:B. ∀L:set(num → num). ∀M:((num → num) → (num → num) → A). ∀Y:site_tensor(A, B). "+
				"    site_map(«integers», s, L, M, Y) = site_map(field_ring(K), s, L, M, Y)",
			Simp(
				Fwd(site_tensor.SiteMapDef),
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingAddDef),
				Fwd(module_record.RingZeroDef),
				Fwd(module_record.RingMulDef)),
			StripQuant(),
			Refl())
		prepend := a.Have(
			"an integral site map put in front of a simultaneous restriction to U gives one",
			Statement{
				Binders: "∀X Y:site_tensor(A, B).",
				Hypotheses: []string{
					"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
						"    s ∈ S ∧ " +
						"    finite(L) ∧ " +
						"    (∀v u:(num → num). M(v, u) ∈ «integral») ∧ " +
						"    X = site_map(«integers», s, L, M, Y)",
					"reflexive_transitive_closure(«step», λe:num. Y, λe:num. U)",
				},
				Conclusion: "reflexive_transitive_closure(«step», λe:num. X, λe:num. U)",
			},
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[A, B]]("X")
				Y := b.FixAs[SiteTensor[A, B]]("Y")
				given := b.Conjuncts(
					b.Assume(),
					"X is an integral site map of Y",
					"the families at Y restrict the family at U")
				s, L, M, mapped := b.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
					given[0], "s", "L", "M")
				single := b.Have(
					"the same map over K, with the same integral entries, is one step of the families",
					"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
						"    s ∈ S ∧ "+
						"    finite(L) ∧ "+
						"    (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ "+
						"    (∀e:num. e ∈ {0} ⇒ X = site_map(field_ring(K), s, L, M, Y))",
					Derive(func(c *Argument) {
						c.Take(s)
						c.Take(L)
						c.Take(M)
						c.Show(
							"the site, the labels and the entries are those of the map over the integral elements",
							SplitConjAll(
								Case(
									"the site is in S",
									BySets(mapped)),
								Case(
									"the labels are finitely many",
									BySets(mapped)),
								Case(
									"the entries are integral",
									BySets(mapped)),
								Case(
									"the map is the same",
									By(mapped, sameMap.At(s, L, M, Y)))))
					}))
				relation := b.TermAs[Fun2[Fun[Nat, SiteTensor[A, B]], Fun[Nat, SiteTensor[A, B]], Bool]]("«step»")
				atX := b.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. X")
				atY := b.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. Y")
				atU := b.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. U")
				once := b.Have(
					"so the family at X restricts the family at Y",
					"reflexive_transitive_closure(«step», λe:num. X, λe:num. Y)",
					By(single, closure.ReflexiveTransitiveClosureStep.At(relation, atX, atY)))
				b.Show(
					"followed by the chain from Y to U",
					By(once, given[1], closure.ReflexiveTransitiveClosureTransitive.At(relation, atX, atY, atU)))
			}))
		empty := a.Have(
			"the empty chain at U",
			"reflexive_transitive_closure(«step», λe:num. U, λe:num. U)",
			By(closure.ReflexiveTransitiveClosureDef))
		a.Show(
			"U is on S over K, and a chain of site maps over K runs from the family at T to the family at U",
			Unfold(SimultaneousRestrictionDef),
			SplitConj(
				Case(
					"the family at U is on S over K",
					By(onField)),
				Case(
					"prepend the maps of the chain from T to U one at a time",
					By(
						prepend,
						parts[1],
						empty,
						Where(
							closure.ReflexiveTransitiveClosureReflects,
							"P",
							a.TermAs[Fun[SiteTensor[A, B], Bool]](
								"λX:site_tensor(A, B). reflexive_transitive_closure(«step», λe:num. X, λe:num. U)"))))))
	}),
})}

// SimultaneousRestrictionOverField — an integral restriction of one tensor to another is a
// restriction over the field: integral entries are entries of K, so read at the one index each step
// of the chain of one-member families is no change or a site map over K, and the chain from T to U
// is built backwards from the empty chain at U one step at a time.
var SimultaneousRestrictionOverField = simultaneousRestrictionOverFieldThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionOverField",
	Key:  "prop_cc5cabd0b543fe95",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U)"},
		Conclusion: "site_restriction(field_ring(K), S, T, U)",
		Abbrev: Abbrev{
			{Name: "siteStep", Text: "λX Y:site_tensor(A, B). " +
				"∃s:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → A). " +
				"    s ∈ S ∧ " +
				"    finite(L) ∧ " +
				"    (∀v u:(num → num). M(v, u) ∈ K.carrier) ∧ " +
				"    X = site_map(field_ring(K), s, L, M, Y)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		restricted Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(restricted, SimultaneousRestrictionDef),
			"U is a tensor on S over K",
			"the family at T comes from the family at U by a chain of integral steps")
		backwards := a.Have(
			"a step of the families, read at the index 0, prepends "+
				"no map or one site map over K to a chain ending at U",
			Statement{
				Binders: "∀X Y:(num → site_tensor(A, B)).",
				Hypotheses: []string{
					"(∀e:num. e ∈ {0} ⇒ X(e) = Y(e)) ∨ " +
						"(∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
						"    s ∈ S ∧ " +
						"    finite(L) ∧ " +
						"    (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
						"    (∀e:num. e ∈ {0} ⇒ X(e) = site_map(field_ring(K), s, L, M, Y(e))))",
					"reflexive_transitive_closure(«siteStep», Y(0), U)",
				},
				Conclusion: "reflexive_transitive_closure(«siteStep», X(0), U)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, SiteTensor[A, B]]]("X")
				b.FixAs[Fun[Nat, SiteTensor[A, B]]]("Y")
				given := b.Conjuncts(
					b.Assume(),
					"the families take one step",
					"the chain from Y(0) to U")
				b.Show(
					"the step is no change or a site map",
					given[0].SplitDisj(
						LeftHolds(
							"no change at the index 0: the chain from Y(0) is one from X(0)",
							Given(func(c *Argument, same Fact) {
								atZero := c.Have(
									"X and Y agree at the index 0",
									"X(0) = Y(0)",
									BySets(same))
								c.Show(
									"so the chain from Y(0) starts at X(0)",
									By(atZero, given[1]))
							})),
						RightHolds(
							"a site map with integral entries: it is one step over K in front of the chain",
							Given(func(c *Argument, mapped Fact) {
								s, L, M, step := c.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
									mapped, "s", "L", "M")
								single := c.Have(
									"read at the index 0 it is a site map over K",
									"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
										"    s ∈ S ∧ "+
										"    finite(L) ∧ "+
										"    (∀v u:(num → num). M(v, u) ∈ K.carrier) ∧ "+
										"    X(0) = site_map(field_ring(K), s, L, M, Y(0))",
									Derive(func(d *Argument) {
										d.Take(s)
										d.Take(L)
										d.Take(M)
										d.Show(
											"the site, the labels and the entries are those of the step",
											BySets(step))
									}))
								relation := c.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«siteStep»")
								source := c.TermAs[SiteTensor[A, B]]("X(0)")
								target := c.TermAs[SiteTensor[A, B]]("Y(0)")
								c.Show(
									"one step followed by the chain from Y(0) to U",
									By(
										single,
										given[1],
										closure.ReflexiveTransitiveClosureStep.At(relation, source, target),
										closure.ReflexiveTransitiveClosureTransitive.At(relation, source, target, U)))
							}))))
			}))
		empty := a.Have(
			"the empty chain at U",
			"reflexive_transitive_closure(«siteStep», U, U)",
			By(closure.ReflexiveTransitiveClosureDef))
		a.Show(
			"U is a tensor on S over K, and the chain of the families read at the index 0 runs from T to U",
			Unfold(site_tensor.SiteRestrictionDef),
			SplitConj(
				Case(
					"U is a tensor on S over K",
					BySets(parts[0])),
				Case(
					"build the chain backwards from U",
					By(
						backwards,
						parts[1],
						empty,
						Where(
							closure.ReflexiveTransitiveClosureReflects,
							"P",
							a.TermAs[Fun[Fun[Nat, SiteTensor[A, B]], Bool]](
								"λX:(num → site_tensor(A, B)). reflexive_transitive_closure(«siteStep», X(0), U)")).
							Where("u", a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. T")).
							Where("v", a.TermAs[Fun[Nat, SiteTensor[A, B]]]("λe:num. U"))))))
	}),
})}

// TensorFunctionalUnitValue — the valuation of a tensor functional vanishes
// at one: one is a nonzero element of the field and its own square, so
// ν(1) = ν(1 · 1) = ν(1) + ν(1).
var TensorFunctionalUnitValue = tensorFunctionalUnitValueThm{family.Add(registry.ProofEntry{
	Name:    "TensorFunctionalUnitValue",
	Key:     "prop_1d3899f8b1b90966",
	Reading: "The field of a tensor functional has one integral, of value zero.",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀p:(site_tensor(A, num → real) → real).",
		Hypotheses: []string{"tensor_functional(K, ν, p)"},
		Conclusion: "field_on(K) ∧ ν(K.one) = &0",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		functional Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")
		isField, valuation := parts[0], parts[1]
		unit := a.TermAs[A]("K.one")
		a.Show(
			"one is a nonzero element and its own square, so ν(1) = ν(1) + ν(1)",
			ByArith(
				isField,
				comm_ring.OneIn.Read(field.RingOn.Read(isField)),
				field.OneNotZeroOn.Read(isField),
				valuation.At(unit, unit)))
	}),
})}

// TensorFunctionalDiagonal — a tensor functional prices the unit at zero and the diagonal with
// two labels on a finite nonempty set S of the plane at the width of S times log 2: the unit is
// the scalar one, where p is ν(1) = 0; the direct sum of two units on S is the diagonal with the
// two tagged labels, priced at the soft maximum of two zeros, w·log 2 at the width w; and that
// diagonal and the one with two numbered labels restrict each other over the integral elements.
var TensorFunctionalDiagonal = tensorFunctionalDiagonalThm{family.Add(registry.ProofEntry{
	Name: "TensorFunctionalDiagonal",
	Key:  "prop_13bf3fdca84c6029",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ vec_plane",
		},
		Conclusion: "p(site_unit(field_ring(K))) = &0 ∧ " +
			"p(site_diagonal(field_ring(K), S, number_labels(2))) = plane_width(S) * log(&2)",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
			{Name: "tagged", Text: "{label_pair(number_label(0), λk:num. 0), " +
				"    label_pair(number_label(1), λk:num. 0)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		functional, finite, nonempty, plane Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")
		isField, valuation, scalars, clauses := parts[0], parts[1], parts[2], parts[3]
		ring := field.RingOn.Read(isField)
		one := comm_ring.OneIn.Read(ring)
		oneNotZero := field.OneNotZeroOn.Read(isField)
		unitK := a.TermAs[A]("K.one")
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		unit := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_unit(field_ring(K))")
		emptyLabel := a.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}")
		two := a.TermAs[Nat]("2")
		numbered := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(2)")
		tagged := a.TermAs[Set[Fun[Nat, Nat]]]("«tagged»")

		unitScalar := a.Have(
			"the unit tensor is the scalar one",
			"site_unit⟨A:A, B:num → real⟩(field_ring(K)) = site_scalar(field_ring(K), K.one)",
			Simp(
				Fwd(site_tensor.SiteUnitDef),
				Fwd(SiteScalarDef),
				Fwd(field.FieldRingDef),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingZeroDef)),
			Refl())
		unitPrice := a.Have(
			"so p prices it at ν(1), which is zero, one being its own square",
			"p(site_unit⟨A:A, B:num → real⟩(field_ring(K))) = &0",
			ByArith(unitScalar, scalars.At(unitK), valuation.At(unitK, unitK), one, oneNotZero))
		unitOn := a.Have(
			"the unit is a nonzero tensor on S",
			"site_tensor_on(field_ring(K), S, site_unit(field_ring(K))) ∧ "+
				"site_nonzero(field_ring(K), site_unit⟨A:A, B:num → real⟩(field_ring(K)))",
			By(
				finite,
				At(site_tensor.UnitOn.Read(ring), S),
				At(site_tensor.UnitDiagonal, F, S),
				At(site_tensor.DiagonalNonzero, F, S, emptyLabel),
				oneNotZero,
				At(
					set_algebra.InsertNotEmpty,
					a.TermAs[Set[Fun[Nat, Nat]]]("∅"),
					a.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
		sumOfUnits := a.Have(
			"the direct sum of two units on S is the diagonal with the two tagged labels",
			"site_direct_sum(field_ring(K), S, site_unit(field_ring(K)), site_unit(field_ring(K))) = "+
				"site_diagonal(field_ring(K), "+
				"    S, "+
				"    {label_pair(number_label(0), u) | u | u ∈ {λk:num. 0}} ∪ "+
				"    {label_pair(number_label(1), v) | v | v ∈ {λk:num. 0}})",
			By(
				nonempty,
				At(site_tensor.UnitDiagonal, F, S),
				At(site_tensor.DiagonalDirectSum, F, S, emptyLabel, emptyLabel)))
		taggedPair := a.Have(
			"those labels are the two tags of the empty label",
			"{label_pair(number_label(0), u) | u | u ∈ {λk:num. 0}} ∪ "+
				"{label_pair(number_label(1), v) | v | v ∈ {λk:num. 0}} = "+
				"«tagged»",
			BySets())
		soft := a.Have(
			"the soft maximum of two zeros at a width w is w·log 2",
			"∀w:real. local_tensor_soft(w, &0, &0) = w * log(&2)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("w")
				b.Do(Simp(Fwd(tensor_local_price.LocalTensorSoftDef)))
				b.Cases(b.TermAs[Bool]("w = &0"))
				b.When(
					"at width zero it is the maximum of two zeros",
					func(c *Argument, zero Fact) {
						c.Show(
							"which is zero",
							ByArith(zero, real_exp_log.ExpZero))
					})
				b.Otherwise(
					"otherwise it is w·log(e⁰ + e⁰)",
					func(c *Argument, nonzero Fact) {
						c.Show(
							"and e⁰ is one",
							ByArith(nonzero, real_exp_log.ExpZero))
					})
			}))
		sumPrice := a.Have(
			"p prices the direct sum of the two units at the soft maximum of their prices",
			"p(site_direct_sum(field_ring(K), S, site_unit(field_ring(K)), site_unit(field_ring(K)))) = "+
				"local_tensor_soft(plane_width(S), &0, &0)",
			By(nonempty, plane, unitOn, unitPrice, clauses.At(S, unit, unit)))
		label0 := a.TermAs[Fun[Nat, Nat]]("label_pair(number_label(0), λk:num. 0)")
		label1 := a.TermAs[Fun[Nat, Nat]]("label_pair(number_label(1), λk:num. 0)")
		single := a.TermAs[Set[Fun[Nat, Nat]]]("{label_pair(number_label(1), λk:num. 0)}")
		apart := a.Have(
			"the two tags differ",
			"label_pair(number_label(0), λk:num. 0) ∉ {label_pair(number_label(1), λk:num. 0)}",
			BySets(At(
				site_tensor.TaggedLabelsApart,
				a.TermAs[Fun[Nat, Nat]]("λk:num. 0"),
				a.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
		counted := a.Have(
			"so there are two of them",
			"finite(«tagged») ∧ card(«tagged») = 2",
			SplitConj(
				Case(
					"two labels are finitely many",
					By(At(finite_set.FiniteInsert, label0, single), At(finite_set.FiniteSing, label1))),
				Case(
					"one more than the one tag",
					ByArith(
						apart,
						At(cardinality.InsertCountsOneMore, single, label0),
						At(finite_set.FiniteSing, label1),
						At(cardinality.CardSing, label1)))))
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(
				functional,
				At(IntegralElementsSubring, K, ν, p),
				At(comm_ring.SubringRingOn.Read(ring), a.TermAs[Set[A]]("«integral»"))))
		sameDiagonal := a.Have(
			"a diagonal reads only one and zero, which the integral elements share with K",
			"∀L:set(num → num). site_diagonal(«integers», S, L) = site_diagonal(field_ring(K), S, L)",
			Simp(
				Fwd(site_tensor.SiteDiagonalDef),
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingZeroDef)),
			StripQuant(),
			Refl())
		numberedCount := site_tensor.NumberLabelsCard.At(two)
		numberedNonempty := a.Have(
			"there are numbered labels",
			"number_labels(2) ≠ ∅",
			ByArith(numberedCount, At(cardinality.CardEqZero, numbered)))
		taggedNonempty := a.Have(
			"and tagged ones",
			"«tagged» ≠ ∅",
			By(At(set_algebra.InsertNotEmpty, single, label0)))
		sizes := GroupPremises(finite, counted, numberedCount, At(set_order.SubsetRefl, S))
		down := a.Have(
			"the diagonal with two numbered labels restricts the tagged one over the integral elements",
			"site_restriction(«integers», "+
				"    S, "+
				"    site_diagonal(field_ring(K), S, number_labels(2)), "+
				"    site_diagonal(field_ring(K), S, «tagged»))",
			ByArith(
				sizes,
				numberedNonempty,
				sameDiagonal.At(numbered),
				sameDiagonal.At(tagged),
				At(site_tensor.DiagonalBelow.Read(integers), S, S, numbered, tagged)))
		up := a.Have(
			"and the tagged one restricts it",
			"site_restriction(«integers», "+
				"    S, "+
				"    site_diagonal(field_ring(K), S, «tagged»), "+
				"    site_diagonal(field_ring(K), S, number_labels(2)))",
			ByArith(
				sizes,
				taggedNonempty,
				sameDiagonal.At(numbered),
				sameDiagonal.At(tagged),
				At(site_tensor.DiagonalBelow.Read(integers), S, S, tagged, numbered)))
		diagonals := GroupPremises(
			finite,
			counted,
			numberedCount,
			numberedNonempty,
			taggedNonempty,
			oneNotZero,
			At(set_order.SubsetRefl, S),
			At(site_tensor.DiagonalOn.Read(ring), S, S, numbered),
			At(site_tensor.DiagonalOn.Read(ring), S, S, tagged),
			At(site_tensor.DiagonalNonzero, F, S, numbered),
			At(site_tensor.DiagonalNonzero, F, S, tagged))
		numberedDiagonal := a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
			"site_diagonal(field_ring(K), S, number_labels(2))")
		taggedDiagonal := a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
			"site_diagonal(field_ring(K), S, «tagged»)")
		samePrice := a.Have(
			"a restriction each way, the two diagonals cost the same",
			"p(site_diagonal(field_ring(K), S, number_labels(2))) = "+
				"p(site_diagonal(field_ring(K), S, «tagged»))",
			ByArith(
				nonempty,
				plane,
				diagonals,
				At(IntegralRestrictionSimultaneous, K, ν, S, numberedDiagonal, taggedDiagonal),
				At(IntegralRestrictionSimultaneous, K, ν, S, taggedDiagonal, numberedDiagonal),
				down,
				up,
				clauses.At(S, numberedDiagonal, taggedDiagonal),
				clauses.At(S, taggedDiagonal, numberedDiagonal)))
		a.Show(
			"the unit costs nothing, and the diagonal with two labels costs as much as two units summed",
			SplitConj(
				Case(
					"the unit",
					By(unitPrice)),
				Case(
					"the diagonal",
					ByArith(samePrice, sumOfUnits, taggedPair, sumPrice, soft.At(a.TermAs[Real]("plane_width(S)"))))))
	}),
})}

// PlanePairWidth — the mean width of two points is their distance: with b − a = r·(cos θ, sin θ),
// r ≥ 0, the half-turn of directions centred on θ sees b at least as far out as a, since b
// exceeds a there by r·cos(t − θ) ≥ 0, and the opposite half-turn sees a; so the two half-turns
// are a fan of the pair with vertices b and a, whose perimeter, twice the width, runs from b to
// a and back.
var PlanePairWidth = planePairWidthThm{family.Add(registry.ProofEntry{
	Name: "PlanePairWidth",
	Key:  "prop_f1322395a35dee7e",
	Build: family.Theorem("∀a b:(num → real). plane_width({a, b}) = dist⟨2⟩(a, b)",
		func(arg *Argument, a, b *Arrow[Nat, Real]) {
			_, θ, polar := arg.Obtain2As[Real, Real](
				"the difference b − a has a length r and a direction θ",
				"∃r θ:real. &0 ≤ r ∧ b(0) - a(0) = r * cos(θ) ∧ b(1) - a(1) = r * sin(θ)",
				Derive(func(c *Argument) {
					c.Cases(c.TermAs[Bool]("b(0) - a(0) ≠ &0 ∨ b(1) - a(1) ≠ &0"))
					c.When(
						"a nonzero difference has polar coordinates",
						func(d *Argument, nonzero Fact) {
							ρ, t, coordinates := d.Obtain2As[Real, Real](
								"a positive radius and an angle",
								"∃r t:real. &0 < r ∧ &0 ≤ t ∧ t < &2 * π ∧ b(0) - a(0) = r * cos(t) ∧ b(1) - a(1) = r * sin(t)",
								By(
									nonzero,
									At(
										real_trigonometry.PlanePolarCoordinates,
										d.TermAs[Real]("b(0) - a(0)"),
										d.TermAs[Real]("b(1) - a(1)"))))
							d.Take(ρ)
							d.Take(t)
							d.Show(
								"the radius is positive",
								ByArith(coordinates))
						})
					c.Otherwise(
						"a zero difference has length zero in any direction",
						func(d *Argument, zero Fact) {
							d.Take(d.TermAs[Real]("&0"))
							d.Take(d.TermAs[Real]("&0"))
							d.Show(
								"both coordinates vanish",
								ByArith(zero))
						})
				}))
			length := arg.Conjuncts(
				polar,
				"the length is not negative",
				"the first coordinate of b − a",
				"the second coordinate of b − a")[0]
			difference := arg.Have(
				"in the direction t, b exceeds a by r·cos(t − θ)",
				"∀t:real. "+
					"    dot⟨2⟩(real_add, real_mul, b, polar_direction(t)) - "+
					"    dot⟨2⟩(real_add, real_mul, a, polar_direction(t)) = "+
					"    r * cos(t - θ)",
				Derive(func(c *Argument) {
					t := c.FixAs[Real]("t")
					direction := c.TermAs[Fun[Nat, Real]]("polar_direction(t)")
					c.Show(
						"expand the dot products and the cosine of the difference",
						ByArith(
							polar,
							At(finite_polyhedra.PlaneDotCoordinates, b, direction),
							At(finite_polyhedra.PlaneDotCoordinates, a, direction),
							polar_coordinates.PolarDirectionDef,
							At(real_trigonometry.CosSub, t, θ)))
				}))
			support := arg.Have(
				"the support of the pair in a direction is the larger of the two values",
				"∀u:(num → real). "+
					"    plane_support({a, b}, u) = "+
					"    max(dot⟨2⟩(real_add, real_mul, a, u), dot⟨2⟩(real_add, real_mul, b, u))",
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Real]]("u")
					values := c.Have(
						"the pair takes the two values",
						"{dot⟨2⟩(real_add, real_mul, w, u):real | w:num → real | w ∈ {a, b}} = "+
							"{dot⟨2⟩(real_add, real_mul, a, u), dot⟨2⟩(real_add, real_mul, b, u)}",
						BySets())
					c.Show(
						"and the supremum of two values is the larger",
						Simp(Fwd(finite_polyhedra.PlaneSupportDef)),
						values.Rw(),
						Cite(real_sup_inf.SupPairIsMax))
				}))
			fan := arg.Have(
				"the half-turn centred on θ, where b supports, and the "+
					"opposite half-turn, where a supports, are a fan of the pair",
				"polygon_fan({a, b}, 2, λi:num. θ - π / &2 + &i * π, λi:num. COND(i = 1, a, b))",
				Unfold(tensor_mean_width.PolygonFanDef),
				SplitConjAll(
					Case(
						"there are two arcs",
						ByArith()),
					Case(
						"the last angle closes the turn",
						ByArith()),
					Case(
						"the last vertex is the first",
						ByArith()),
					Case(
						"on each arc its vertex is a point of the pair attaining the support",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							below := c.Assume()
							c.Cases(c.TermAs[Bool]("i = 0"))
							c.When(
								"on the first half-turn cos(t − θ) ≥ 0, so b supports",
								func(d *Argument, first Fact) {
									d.Show(
										"the arc from θ − π/2 to θ + π/2",
										Simp(Fwd(first)),
										SplitConjAll(
											Case(
												"b is a point of the pair",
												BySets()),
											Case(
												"the arc has positive length",
												ByArith(real_trigonometry.PiBounds)),
											Case(
												"at each of its directions b is at least as far out as a",
												Derive(func(e *Argument) {
													t := e.FixAs[Real]("t")
													within := e.Assume()
													e.Show(
														"r and cos(t − θ) are not negative",
														ByArith(
															At(support, e.TermAs[Fun[Nat, Real]]("polar_direction(t)")),
															At(difference, t),
															length,
															within,
															At(real_trigonometry.CosNonnegHalfPi, e.TermAs[Real]("t - θ"))))
												}))))
								})
							c.Otherwise(
								"on the second half-turn cos(t − θ) ≤ 0, so a supports",
								func(d *Argument, notFirst Fact) {
									second := d.Have(
										"it is the second arc",
										"i = 1",
										ByArith(notFirst, below))
									d.Show(
										"the arc from θ + π/2 to θ + 3π/2",
										Simp(Fwd(second)),
										SplitConjAll(
											Case(
												"a is a point of the pair",
												BySets()),
											Case(
												"the arc has positive length",
												ByArith(real_trigonometry.PiBounds)),
											Case(
												"at each of its directions a is at least as far out as b",
												Derive(func(e *Argument) {
													t := e.FixAs[Real]("t")
													within := e.Assume()
													turned := e.TermAs[Real]("t - θ - π")
													e.Show(
														"cos(t − θ) is minus the cosine of t − θ − π, which is not negative",
														ByArith(
															At(support, e.TermAs[Fun[Nat, Real]]("polar_direction(t)")),
															At(difference, t),
															length,
															within,
															At(real_trigonometry.CosNonnegHalfPi, turned),
															At(real_trigonometry.CosAddPi, turned)))
												}))))
								})
						}))))
			pair := arg.Have(
				"the pair is finite and not empty",
				"finite({a, b}) ∧ {a, b} ≠ ∅",
				SplitConj(
					Case(
						"two points are finitely many",
						By(
							At(finite_set.FiniteInsert.Inst[Fun[Nat, Real]](), a, arg.TermAs[Set[Fun[Nat, Real]]]("{b}")),
							At(finite_set.FiniteSing.Inst[Fun[Nat, Real]](), b))),
					Case(
						"and a is one of them",
						By(At(
							set_algebra.InsertNotEmpty.Inst[Fun[Nat, Real]](), arg.TermAs[Set[Fun[Nat, Real]]]("{b}"), a)))))
			perimeter := arg.Have(
				"twice the width is the perimeter of the fan",
				"&2 * plane_width({a, b}) = Σ_{i<2} dist⟨2⟩(COND(i = 1, a, b), COND(i + 1 = 1, a, b))",
				By(
					pair,
					fan,
					At(
						tensor_mean_width.PlaneWidth,
						arg.TermAs[Set[Fun[Nat, Real]]]("{a, b}"),
						arg.TermAs[Nat]("2"),
						arg.TermAs[Fun[Nat, Real]]("λi:num. θ - π / &2 + &i * π"),
						arg.TermAs[Fun2[Nat, Nat, Real]]("λi:num. COND(i = 1, a, b)"))))
			arg.Show(
				"which runs from b to a and back",
				ByArith(
					perimeter,
					At(
						real_sum.BelowClauses,
						arg.TermAs[Fun[Nat, Real]]("λi:num. dist⟨2⟩(COND(i = 1, a, b), COND(i + 1 = 1, a, b))")),
					At(euclidean.DistSym, arg.TermAs[Nat]("2"), a, b)))
		}),
})}

// IntegralSiteOperations — over the integral elements of K the unit tensor, the tensor product,
// the direct sum, the diagonals and the test for a nonzero tensor are those over K, and a tensor
// over the integral elements is one over K: each of them reads only the ring's zero, one and
// multiplication, which the restriction keeps, and an integral coefficient lies in K.
var IntegralSiteOperations = integralSiteOperationsThm{family.Add(registry.ProofEntry{
	Name: "IntegralSiteOperations",
	Key:  "prop_d719fcb5fa7e0b84",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real).",
		Conclusion: "site_unit⟨A:A, B:B⟩(«integers») = site_unit(field_ring(K)) ∧ " +
			"(∀T U:site_tensor(A, B). site_product(«integers», T, U) = site_product(field_ring(K), T, U)) ∧ " +
			"(∀J:set(B). ∀T U:site_tensor(A, B). " +
			"    site_direct_sum(«integers», J, T, U) = site_direct_sum(field_ring(K), J, T, U)) ∧ " +
			"(∀J:set(B). ∀L:set(num → num). " +
			"    site_diagonal(«integers», J, L) = site_diagonal(field_ring(K), J, L)) ∧ " +
			"(∀T:site_tensor(A, B). site_nonzero(«integers», T) ⇔ site_nonzero(field_ring(K), T)) ∧ " +
			"(∀J:set(B). ∀T:site_tensor(A, B). " +
			"    site_tensor_on(«integers», J, T) ⇒ site_tensor_on(field_ring(K), J, T))",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[A]], ν *Arrow[A, Real]) {
		a.Show(
			"each operation reads only the ring's zero, one and multiplication",
			SplitConjAll(
				Case(
					"the unit reads one and zero",
					Simp(
						Fwd(site_tensor.SiteUnitDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingZeroDef),
						Fwd(module_record.RingOneDef)),
					Refl()),
				Case(
					"the product reads multiplication and zero",
					Simp(
						Fwd(site_tensor.SiteProductDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingZeroDef),
						Fwd(module_record.RingMulDef)),
					StripQuant(),
					Refl()),
				Case(
					"the direct sum reads zero",
					Simp(
						Fwd(site_tensor.SiteDirectSumDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingZeroDef)),
					StripQuant(),
					Refl()),
				Case(
					"a diagonal reads one and zero",
					Simp(
						Fwd(site_tensor.SiteDiagonalDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingOneDef),
						Fwd(module_record.RingZeroDef)),
					StripQuant(),
					Refl()),
				Case(
					"a nonzero tensor has a coefficient other than zero",
					Simp(
						Fwd(site_tensor.SiteNonzeroDef),
						Fwd(module_record.RestrictRingDef),
						Fwd(module_record.RingZeroDef)),
					Basic()),
				Case(
					"an integral coefficient lies in K",
					Derive(func(b *Argument) {
						b.FixAs[Set[B]]("J")
						b.FixAs[SiteTensor[A, B]]("T")
						integral := b.Assume()
						b.Show(
							"the zero is K's and the carrier lies in K's",
							By(
								Normalized,
								integral,
								site_tensor.SiteTensorOnDef,
								module_record.RestrictRingDef,
								module_record.RingZeroDef,
								module_record.RingCarrierDef))
					}))))
	}),
})}

// WidthDominatesPair — under a tensor functional, the width of a finite set S of the plane is at
// least the distance of any two of its points a and b: over the integral elements the direct sum
// of two units formed over {a, b} is a restriction of the one formed over S, so p prices it no
// higher; p prices the direct sum of two units over a set of sites at its width times log 2, and
// the width of {a, b} is their distance. The statement is plane geometry, and the tensor
// functional is the device that proves it: there is no lemma that the width grows with its set.
var WidthDominatesPair = widthDominatesPairThm{family.Add(registry.ProofEntry{
	Name: "WidthDominatesPair",
	Key:  "prop_e05916ff6a6d06dd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(S)",
			"S ⊆ vec_plane",
			"a ∈ S",
			"b ∈ S",
		},
		Conclusion: "dist⟨2⟩(a, b) ≤ plane_width(S)",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
			{Name: "units", Text: "λJ:set(num → real). " +
				"    site_direct_sum(field_ring(K), J, site_unit(field_ring(K)), site_unit(field_ring(K)))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		a, b *Arrow[Nat, Real],
		functional, finite, plane, inA, inB Fact,
	) {
		parts := arg.Conjuncts(
			arg.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")
		isField, clauses := parts[0], parts[3]
		ring := field.RingOn.Read(isField)
		F := arg.TermAs[RingOps[A]]("field_ring(K)")
		Z := arg.TermAs[RingOps[A]]("«integers»")
		unit := arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_unit(field_ring(K))")
		integralUnit := arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_unit(«integers»)")
		pair := arg.TermAs[Set[Fun[Nat, Real]]]("{a, b}")
		rest := arg.TermAs[Set[Fun[Nat, Real]]]("S ∖ {a, b}")
		same := At(IntegralSiteOperations, K, ν)
		integers := arg.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(
				functional,
				At(IntegralElementsSubring, K, ν, p),
				At(comm_ring.SubringRingOn.Read(ring), arg.TermAs[Set[A]]("«integral»"))))
		unitNonzero := arg.Have(
			"the unit is a nonzero tensor",
			"site_nonzero(field_ring(K), site_unit⟨A:A, B:num → real⟩(field_ring(K)))",
			By(
				At(site_tensor.UnitDiagonal, F, S),
				At(site_tensor.DiagonalNonzero, F, S, arg.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}")),
				field.OneNotZeroOn.Read(isField),
				At(
					set_algebra.InsertNotEmpty,
					arg.TermAs[Set[Fun[Nat, Nat]]]("∅"),
					arg.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
		nonempty := arg.Have(
			"S is not empty",
			"S ≠ ∅",
			BySets(inA))
		unitPrice := arg.Have(
			"p prices the unit at zero",
			"p(site_unit⟨A:A, B:num → real⟩(field_ring(K))) = &0",
			By(functional, finite, plane, nonempty, At(TensorFunctionalDiagonal, K, ν, p, S)))
		soft := arg.Have(
			"the soft maximum of two zeros at a width w is w·log 2",
			"∀w:real. local_tensor_soft(w, &0, &0) = w * log(&2)",
			Derive(func(c *Argument) {
				c.FixAs[Real]("w")
				c.Do(Simp(Fwd(tensor_local_price.LocalTensorSoftDef)))
				c.Cases(c.TermAs[Bool]("w = &0"))
				c.When(
					"at width zero it is the maximum of two zeros",
					func(d *Argument, zero Fact) {
						d.Show(
							"which is zero",
							ByArith(zero, real_exp_log.ExpZero))
					})
				c.Otherwise(
					"otherwise it is w·log(e⁰ + e⁰)",
					func(d *Argument, nonzero Fact) {
						d.Show(
							"and e⁰ is one",
							ByArith(nonzero, real_exp_log.ExpZero))
					})
			}))
		units := arg.Have(
			"on a finite nonempty set J of the plane the sum of two units "+
				"is a nonzero tensor on J priced at the width of J times log 2",
			Statement{
				Binders:    "∀J:set(num → real).",
				Hypotheses: []string{"finite(J)", "J ≠ ∅", "J ⊆ vec_plane"},
				Conclusion: "site_tensor_on(field_ring(K), J, «units»(J)) ∧ " +
					"site_nonzero(field_ring(K), «units»(J)) ∧ " +
					"p(«units»(J)) = plane_width(J) * log(&2)",
			},
			Derive(func(c *Argument) {
				J := c.FixAs[Set[Fun[Nat, Real]]]("J")
				sites := c.Assume()
				unitOn := site_tensor.UnitOn.Read(ring).At(J)
				sum := c.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«units»(J)")
				c.Show(
					"the unit embeds in the sum, and p reads the sum as a soft maximum",
					SplitConjAll(
						Case(
							"a direct sum of tensors on J",
							By(sites, unitOn, site_tensor.DirectSumOn.Read(ring).At(J, unit, unit))),
						Case(
							"the nonzero unit restricts to it",
							By(
								sites,
								unitOn,
								unitNonzero,
								tensor_restriction.LeftSummandRestricts.Read(ring).At(J, unit, unit),
								site_tensor.RestrictionNonzero.Read(ring).At(J, unit, sum))),
						Case(
							"the soft maximum of two zero prices",
							ByArith(
								sites,
								unitOn,
								unitNonzero,
								unitPrice,
								clauses.At(J, unit, unit),
								soft.At(c.TermAs[Real]("plane_width(J)"))))))
			}))
		pairInS := arg.Have(
			"the pair lies in S",
			"{a, b} ⊆ S",
			By(
				inA,
				inB,
				At(set_order.InsertSubset, arg.TermAs[Set[Fun[Nat, Real]]]("{b}"), S, a),
				At(set_order.SingSubset, S, b)))
		pairFinite := arg.Have(
			"the pair is finite and not empty",
			"finite({a, b}) ∧ {a, b} ≠ ∅",
			SplitConj(
				Case(
					"a part of a finite set",
					By(finite, pairInS, At(finite_set.FiniteSubset, pair, S))),
				Case(
					"it holds a",
					By(At(set_algebra.InsertNotEmpty, arg.TermAs[Set[Fun[Nat, Real]]]("{b}"), a)))))
		moreSites := arg.Have(
			"over the integral elements the sum of two units formed over the pair "+
				"is a restriction of the one formed over the pair and the rest of S",
			"site_restriction(«integers», "+
				"    {a, b} ∪ (S ∖ {a, b}), "+
				"    site_direct_sum(«integers», {a, b}, site_unit(«integers»), site_unit(«integers»)), "+
				"    site_direct_sum(«integers», "+
				"        {a, b} ∪ (S ∖ {a, b}), "+
				"        site_unit(«integers»), "+
				"        site_unit(«integers»)))",
			By(
				integers,
				finite,
				pairFinite,
				At(site_tensor.UnitOn, Z, pair),
				At(finite_set.FiniteDiff, S, pair),
				arg.Have(
					"the rest of S lies outside the pair",
					"∀z:(num → real). z ∈ S ∖ {a, b} ⇒ z ∉ {a, b}",
					BySets()),
				At(
					finite_spectral_geometry.DirectSumRestrictsFromMoreSites,
					Z,
					pair,
					integralUnit,
					integralUnit,
					rest)))
		restriction := arg.Have(
			"that is, the sum over the pair restricts the sum over S, both read over K",
			"site_restriction(«integers», S, «units»({a, b}), «units»(S))",
			By(
				moreSites,
				same,
				arg.Have(
					"the pair and the rest of S make up S",
					"{a, b} ∪ (S ∖ {a, b}) = S",
					BySets(pairInS))))
		pairSum := arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«units»({a, b})")
		wholeSum := arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«units»(S)")
		pairPlane := arg.Have(
			"the pair lies in the plane",
			"{a, b} ⊆ vec_plane",
			By(
				pairInS,
				plane,
				At(set_order.SubsetTrans, pair, S, arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane"))))
		pairOnS := arg.Have(
			"the sum over the pair is a tensor on S",
			"site_tensor_on(field_ring(K), S, «units»({a, b}))",
			By(
				finite,
				pairInS,
				pairFinite,
				pairPlane,
				units.At(pair),
				At(site_tensor.OnMono, F, pair, S, pairSum)))
		cheaper := arg.Have(
			"so p prices the sum over the pair no higher than the sum over S",
			"plane_width({a, b}) * log(&2) ≤ plane_width(S) * log(&2)",
			ByArith(
				finite,
				nonempty,
				plane,
				pairFinite,
				pairPlane,
				pairOnS,
				units.At(pair),
				units.At(S),
				restriction,
				At(IntegralRestrictionSimultaneous, K, ν, S, pairSum, wholeSum),
				clauses.At(S, pairSum, wholeSum)))
		arg.Show(
			"log 2 is positive and the width of the pair is the distance",
			ByArith(cheaper, At(real_exp_log.LogPos, arg.TermAs[Real]("&2")), At(PlanePairWidth, a, b)))
	}),
})}

// PlaneWidthNonneg — under a tensor functional, the width of a finite nonempty set of the plane
// is not negative: it is at least the distance from any of its points to itself, which is zero.
var PlaneWidthNonneg = planeWidthNonnegThm{family.Add(registry.ProofEntry{
	Name: "PlaneWidthNonneg",
	Key:  "prop_19de1685d8b8d4b9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(S)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
		},
		Conclusion: "&0 ≤ plane_width(S)",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		functional, finite, plane, nonempty Fact,
	) {
		s, inS := arg.ObtainAs[Fun[Nat, Real]](
			"a point s of S",
			"∃s:num → real. s ∈ S",
			BySets(nonempty),
			Named("s"))
		point := arg.Have(
			"s is a point of the plane",
			"vec⟨2⟩(&0, s)",
			BySets(inS, plane))
		arg.Show(
			"the width is at least the distance from s to itself, which is zero",
			ByArith(
				functional,
				finite,
				plane,
				inS,
				point,
				At(WidthDominatesPair, K, ν, p, S, s, s),
				At(euclidean.DistEqZero, arg.TermAs[Nat]("2"), s, s)))
	}),
})}

// IntegralPriceSpectrum — on a finite set S of the plane with two distinct points, 2 to the power
// of a tensor functional's price over its diversity, and zero at the zero tensors, is a spectral
// point over the integral elements: the diversity is the width of S times log 2, and the width is
// positive as it is at least the distance of the two points; the power is not negative, is one
// at the unit, which p prices at zero, keeps the order of a restriction, which p does not
// increase, and turns p's sum over a product into a product; a direct sum with a zero summand
// and the other summand restrict each other, and on two nonzero summands the soft maximum at the
// width becomes a sum.
var IntegralPriceSpectrum = integralPriceSpectrumThm{family.Add(registry.ProofEntry{
	Name: "IntegralPriceSpectrum",
	Key:  "prop_bc3b3960491f8b9e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(S)",
			"S ⊆ vec_plane",
			"a ∈ S",
			"b ∈ S",
			"a ≠ b",
		},
		Conclusion: "asymptotic_spectrum(«integers», S, «power»)",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
			{Name: "power", Text: "λT:site_tensor(A, num → real). " +
				"    COND(site_nonzero(«integers», T), " +
				"        real_rpow(&2, p(T) / price_diversity(«integers», p, S)), " +
				"        &0)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		a, b *Arrow[Nat, Real],
		functional, finite, plane, inA, inB, distinct Fact,
	) {
		parts := arg.Conjuncts(
			arg.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")
		isField, clauses := parts[0], parts[3]
		ring := field.RingOn.Read(isField)
		Z := arg.TermAs[RingOps[A]]("«integers»")
		two := arg.TermAs[Real]("&2")
		w := arg.TermAs[Real]("plane_width(S)")
		same := arg.Conjuncts(
			At(
				arg.Ctx().AtTypeVars(
					IntegralSiteOperations, TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]()),
				K,
				ν),
			"the unit is K's",
			"so is the product",
			"so is the direct sum",
			"so are the diagonals",
			"a tensor is nonzero over the integral elements when it is over K",
			"a tensor over the integral elements is one over K")
		unitSame, productSame, sumSame, diagonalSame, nonzeroSame, onSame :=
			same[0], same[1], same[2], same[3], same[4], same[5]
		subring := At(IntegralElementsSubring, K, ν, p)
		integers := arg.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(functional, subring, At(comm_ring.SubringRingOn.Read(ring), arg.TermAs[Set[A]]("«integral»"))))
		domain := arg.Have(
			"and an integral domain, inside the field K",
			"integral_domain_on(«integers»)",
			By(
				functional,
				subring,
				field.SubringOfFieldDomain.Read(isField).At(arg.TermAs[Set[A]]("«integral»"))))
		nonempty := arg.Have(
			"S is not empty",
			"S ≠ ∅",
			BySets(inA))
		diagonalPrices := At(TensorFunctionalDiagonal, K, ν, p, S)
		diversity := arg.Have(
			"the diversity of S is its width times log 2",
			"price_diversity(«integers», p, S) = plane_width(S) * log(&2)",
			Simp(Fwd(spectral_prices.PriceDiversityDef)),
			By(functional, finite, nonempty, plane, diagonalSame, diagonalPrices))
		logTwo := At(real_exp_log.LogPos, two)
		points := arg.Have(
			"a and b are points of the plane",
			"vec⟨2⟩(&0, a) ∧ vec⟨2⟩(&0, b)",
			BySets(inA, inB, plane))
		dimension := arg.TermAs[Nat]("2")
		width := arg.Have(
			"the width of S is positive: it is at least the distance of a and b, which are distinct",
			"&0 < plane_width(S)",
			ByArith(
				functional,
				finite,
				plane,
				inA,
				inB,
				distinct,
				points,
				At(WidthDominatesPair, K, ν, p, S, a, b),
				At(euclidean.DistEqZero, dimension, a, b),
				At(euclidean.DistEqZero, dimension, a, a),
				At(euclidean.DistTriangle, dimension, a, b, a),
				At(euclidean.DistSym, dimension, a, b)))
		value := arg.Have(
			"at a nonzero tensor T the power is 2 to the p(T) over the width times log 2, and elsewhere zero",
			"∀T:site_tensor(A, num → real). "+
				"    (site_nonzero(«integers», T) ⇒ "+
				"        «power»(T) = real_rpow(&2, p(T) / (plane_width(S) * log(&2)))) ∧ "+
				"    (¬site_nonzero(«integers», T) ⇒ «power»(T) = &0)",
			By(diversity))
		nonnegative := arg.Have(
			"the power is not negative",
			"∀T:site_tensor(A, num → real). &0 ≤ «power»(T)",
			Derive(func(c *Argument) {
				T := c.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
				c.Show(
					"a real power is not negative",
					ByArith(
						value.At(T),
						At(real_rpow.RpowNonneg, two, c.TermAs[Real]("p(T) / (plane_width(S) * log(&2))"))))
			}))
		monotone := arg.Have(
			"the power keeps the order of a restriction over the integral elements",
			"∀T U:site_tensor(A, num → real). site_restriction(«integers», S, T, U) ⇒ «power»(T) ≤ «power»(U)",
			Derive(func(c *Argument) {
				T := c.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
				U := c.FixAs[SiteTensor[A, Fun[Nat, Real]]]("U")
				restriction := c.Assume()
				c.Cases(c.TermAs[Bool]("site_nonzero(«integers», T)"))
				c.When(
					"a nonzero T restricts only a nonzero U, and p does not increase",
					func(d *Argument, nonzeroT Fact) {
						nonzeroU := d.Have(
							"U is nonzero",
							"site_nonzero(«integers», U)",
							By(restriction, nonzeroT, site_tensor.RestrictionNonzero.Read(integers).At(S, T, U)))
						onU := d.Have(
							"U is a tensor on S",
							"site_tensor_on(«integers», S, U)",
							By(restriction, At(site_tensor.SiteRestrictionDef, Z, S, T, U)))
						onT := site_tensor.RestrictionOn.Read(integers).At(S, T, U)
						cheaper := d.Have(
							"p falls under an integral restriction",
							"p(T) ≤ p(U)",
							By(
								nonempty,
								plane,
								restriction,
								onT,
								onU,
								nonzeroT,
								nonzeroU,
								nonzeroSame.At(T),
								nonzeroSame.At(U),
								onSame.At(S, T),
								onSame.At(S, U),
								At(IntegralRestrictionSimultaneous, K, ν, S, T, U),
								clauses.At(S, T, U)))
						exponentT := d.TermAs[Real]("p(T) / (plane_width(S) * log(&2))")
						exponentU := d.TermAs[Real]("p(U) / (plane_width(S) * log(&2))")
						d.Show(
							"dividing by the positive width times log 2, then raising 2 to the power",
							ByArith(
								cheaper,
								width,
								logTwo,
								nonzeroT,
								nonzeroU,
								value.At(T),
								value.At(U),
								At(real_rpow.RpowLessEqExponent, two, exponentT, exponentU)))
					})
				c.Otherwise(
					"at a zero T the power is zero",
					func(d *Argument, zeroT Fact) {
						d.Show(
							"and the power at U is not negative",
							ByArith(zeroT, value.At(T), nonnegative.At(U)))
					})
			}))
		product := arg.Have(
			"the power turns products into products",
			Statement{
				Binders: "∀T U:site_tensor(A, num → real).",
				Hypotheses: []string{
					"site_tensor_on(«integers», S, T)",
					"site_tensor_on(«integers», S, U)",
				},
				Conclusion: "«power»(site_product(«integers», T, U)) = «power»(T) * «power»(U)",
			},
			Derive(func(c *Argument) {
				T := c.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
				U := c.FixAs[SiteTensor[A, Fun[Nat, Real]]]("U")
				on := c.Assume()
				TU := c.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_product(«integers», T, U)")
				c.Cases(c.TermAs[Bool]("site_nonzero(«integers», T) ∧ site_nonzero(«integers», U)"))
				c.When(
					"over the integral domain the product of nonzero tensors is nonzero, and p adds on it",
					func(d *Argument, nonzero Fact) {
						nonzeroTU := d.Have(
							"the product is nonzero",
							"site_nonzero(«integers», site_product(«integers», T, U))",
							By(domain, on, nonzero, At(tensor_mean_width.SiteProductNonzero, Z, S, T, U)))
						adds := d.Have(
							"p adds on the product",
							"p(site_product(«integers», T, U)) = p(T) + p(U)",
							By(
								nonempty,
								plane,
								on,
								nonzero,
								productSame.At(T, U),
								nonzeroSame.At(T),
								nonzeroSame.At(U),
								onSame.At(S, T),
								onSame.At(S, U),
								clauses.At(S, T, U)))
						d.Show(
							"2 to a sum of exponents is the product of the powers",
							ByArith(
								nonzero,
								nonzeroTU,
								adds,
								value.At(TU),
								value.At(T),
								value.At(U),
								At(
									real_rpow.RpowAdd,
									two,
									d.TermAs[Real]("p(T) / (plane_width(S) * log(&2))"),
									d.TermAs[Real]("p(U) / (plane_width(S) * log(&2))"))))
					})
				c.Otherwise(
					"a product with a zero factor is zero",
					func(d *Argument, notBoth Fact) {
						zeroFactor := d.Have(
							"one factor has only zero coefficients",
							"(∀x:(num → real) → num → num. T.coeff(x) = «integers».zero) ∨ "+
								"(∀x:(num → real) → num → num. U.coeff(x) = «integers».zero)",
							By(notBoth, At(site_tensor.SiteNonzeroDef, Z, T), At(site_tensor.SiteNonzeroDef, Z, U)))
						zeroTU := d.Have(
							"so has the product",
							"¬site_nonzero(«integers», site_product(«integers», T, U))",
							Derive(func(e *Argument) {
								vanish := e.Have(
									"each coefficient of the product has a zero factor",
									"∀y:(num → real) → num → num. site_product(«integers», T, U).coeff(y) = «integers».zero",
									Derive(func(f *Argument) {
										y := f.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
										f.Show(
											"a coefficient of a factor times one of the other",
											By(on, zeroFactor, tensor_restriction.ProductWithZeroFactorIsZero.Read(integers).At(S, T, U, y)))
									}))
								e.Show(
									"a tensor with only zero coefficients is not nonzero",
									By(vanish, At(site_tensor.SiteNonzeroDef, Z, TU)))
							}))
						d.Show(
							"so both sides are zero",
							ByArith(notBoth, zeroTU, value.At(TU), value.At(T), value.At(U)))
					})
			}))
		soft := arg.Have(
			"2 to the soft maximum at the width over the width times log 2 is the sum of the powers",
			"∀x y:real. "+
				"    real_rpow(&2, local_tensor_soft(plane_width(S), x, y) / (plane_width(S) * log(&2))) = "+
				"    real_rpow(&2, x / (plane_width(S) * log(&2))) + real_rpow(&2, y / (plane_width(S) * log(&2)))",
			Derive(func(c *Argument) {
				x := c.FixAs[Real]("x")
				y := c.FixAs[Real]("y")
				exponents := c.Have(
					"the soft maximum is the width times the logarithm of e^(x/w) + e^(y/w)",
					"local_tensor_soft(plane_width(S), x, y) / (plane_width(S) * log(&2)) * log(&2) = "+
						"log(exp(x / plane_width(S)) + exp(y / plane_width(S))) ∧ "+
						"x / (plane_width(S) * log(&2)) * log(&2) = x / plane_width(S) ∧ "+
						"y / (plane_width(S) * log(&2)) * log(&2) = y / plane_width(S)",
					ByArith(width, logTwo, At(tensor_local_price.LocalTensorSoftDef, w, x, y)))
				c.Show(
					"2 to a power t is e^(t·log 2)",
					ByArith(
						exponents,
						At(
							real_rpow.RpowExp,
							two,
							c.TermAs[Real]("local_tensor_soft(plane_width(S), x, y) / (plane_width(S) * log(&2))")),
						At(real_rpow.RpowExp, two, c.TermAs[Real]("x / (plane_width(S) * log(&2))")),
						At(real_rpow.RpowExp, two, c.TermAs[Real]("y / (plane_width(S) * log(&2))")),
						At(real_exp_log.ExpLog, c.TermAs[Real]("exp(x / plane_width(S)) + exp(y / plane_width(S))")),
						At(real_exp_log.ExpPositive, c.TermAs[Real]("x / plane_width(S)")),
						At(real_exp_log.ExpPositive, c.TermAs[Real]("y / plane_width(S)"))))
			}))
		sum := arg.Have(
			"the power turns direct sums into sums",
			Statement{
				Binders: "∀T U:site_tensor(A, num → real).",
				Hypotheses: []string{
					"site_tensor_on(«integers», S, T)",
					"site_tensor_on(«integers», S, U)",
				},
				Conclusion: "«power»(site_direct_sum(«integers», S, T, U)) = «power»(T) + «power»(U)",
			},
			Derive(func(c *Argument) {
				T := c.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
				U := c.FixAs[SiteTensor[A, Fun[Nat, Real]]]("U")
				on := c.Assume()
				TU := c.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_direct_sum(«integers», S, T, U)")
				c.Cases(c.TermAs[Bool]("site_nonzero(«integers», T) ∧ site_nonzero(«integers», U)"))
				c.When(
					"on two nonzero summands p is the soft maximum at the width",
					func(d *Argument, nonzero Fact) {
						nonzeroTU := d.Have(
							"T embeds in the sum, which is therefore nonzero",
							"site_nonzero(«integers», site_direct_sum(«integers», S, T, U))",
							By(
								on,
								nonzero,
								tensor_restriction.LeftSummandRestricts.Read(integers).At(S, T, U),
								site_tensor.RestrictionNonzero.Read(integers).At(S, T, TU)))
						softly := d.Have(
							"p is the soft maximum of the summands' prices",
							"p(site_direct_sum(«integers», S, T, U)) = local_tensor_soft(plane_width(S), p(T), p(U))",
							By(
								nonempty,
								plane,
								on,
								nonzero,
								sumSame.At(S, T, U),
								nonzeroSame.At(T),
								nonzeroSame.At(U),
								onSame.At(S, T),
								onSame.At(S, U),
								clauses.At(S, T, U)))
						d.Show(
							"which the power turns into a sum",
							ByArith(
								nonzero,
								nonzeroTU,
								softly,
								value.At(TU),
								value.At(T),
								value.At(U),
								soft.At(p.Apply(T), p.Apply(U))))
					})
				c.Otherwise(
					"a zero summand leaves the other",
					func(d *Argument, notBoth Fact) {
						d.Cases(d.TermAs[Bool]("site_nonzero(«integers», U)"))
						d.When(
							"T is zero, and the sum and U restrict each other",
							func(e *Argument, nonzeroU Fact) {
								zeroT := e.Have(
									"every coefficient of T is zero",
									"∀y:(num → real) → num → num. T.coeff(y) = «integers».zero",
									By(notBoth, nonzeroU, At(site_tensor.SiteNonzeroDef, Z, T)))
								mutual := At(tensor_restriction.DirectSumZeroSummand, Z, S, U, T)
								e.Show(
									"so the power at the sum is the power at U",
									ByArith(
										integers,
										nonempty,
										on,
										zeroT,
										mutual,
										notBoth,
										nonzeroU,
										value.At(T),
										monotone.At(TU, U),
										monotone.At(U, TU)))
							})
						d.Otherwise(
							"U is zero, and the sum and T restrict each other",
							func(e *Argument, zeroU Fact) {
								zeroCoefficients := e.Have(
									"every coefficient of U is zero",
									"∀y:(num → real) → num → num. U.coeff(y) = «integers».zero",
									By(zeroU, At(site_tensor.SiteNonzeroDef, Z, U)))
								mutual := At(tensor_restriction.DirectSumZeroSummand, Z, S, T, U)
								e.Show(
									"so the power at the sum is the power at T",
									ByArith(
										integers,
										nonempty,
										on,
										zeroCoefficients,
										mutual,
										zeroU,
										value.At(U),
										monotone.At(TU, T),
										monotone.At(T, TU)))
							})
					})
			}))
		unitZ := arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_unit(«integers»)")
		unitNonzero := arg.Have(
			"the unit is nonzero",
			"site_nonzero(«integers», site_unit⟨A:A, B:num → real⟩(«integers»))",
			By(
				unitSame,
				nonzeroSame.At(unitZ),
				At(site_tensor.UnitDiagonal, arg.TermAs[RingOps[A]]("field_ring(K)"), S),
				At(
					site_tensor.DiagonalNonzero,
					arg.TermAs[RingOps[A]]("field_ring(K)"),
					S,
					arg.TermAs[Set[Fun[Nat, Nat]]]("{λk:num. 0}")),
				field.OneNotZeroOn.Read(isField),
				At(
					set_algebra.InsertNotEmpty,
					arg.TermAs[Set[Fun[Nat, Nat]]]("∅"),
					arg.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
		arg.Show(
			"the five laws of a spectral point",
			Unfold(asymptotic_spectrum.AsymptoticSpectrumDef),
			SplitConjAll(
				Case(
					"not negative",
					By(nonnegative)),
				Case(
					"one at the unit, which p prices at zero",
					ByArith(
						functional,
						finite,
						nonempty,
						plane,
						unitSame,
						unitNonzero,
						diagonalPrices,
						value.At(unitZ),
						real_rpow.RpowZeroExponent.At(two))),
				Case(
					"monotone under restriction",
					By(monotone)),
				Case(
					"multiplicative",
					By(product)),
				Case(
					"additive on direct sums",
					By(sum))))
	}),
})}

// IntegralSpectralPrices — restricted to its valuation ring, a tensor functional is a spectral
// price on the plane whose price distance is the Euclidean distance times log 2: the integral
// elements form a subring of the field K, hence an integral domain; the diversity of two points
// is the width of the pair times log 2, and that width is their distance, so the price distance
// is a metric; and on a finite set of the plane with two distinct points 2 to the price over the
// diversity, zero at the zero tensors, is a spectral point.
var IntegralSpectralPrices = integralSpectralPricesThm{family.Add(registry.ProofEntry{
	Name: "IntegralSpectralPrices",
	Key:  "prop_5139bb053d382891",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀p:(site_tensor(A, num → real) → real).",
		Hypotheses: []string{"tensor_functional(K, ν, p)"},
		Conclusion: "integral_domain_on(«integers») ∧ " +
			"spectral_prices(«integers», vec_plane, p) ∧ " +
			"(∀a b:(num → real). " +
			"    a ∈ vec_plane ∧ b ∈ vec_plane ⇒ " +
			"    price_distance(«integers», p, a, b) = dist⟨2⟩(a, b) * log(&2))",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		functional Fact,
	) {
		isField := arg.Conjuncts(
			arg.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")[0]
		two := arg.TermAs[Nat]("2")
		logTwo := At(real_exp_log.LogPos, arg.TermAs[Real]("&2"))
		domain := arg.Have(
			"the integral elements form a subring of the field K, hence an integral domain",
			"integral_domain_on(«integers»)",
			By(
				functional,
				At(IntegralElementsSubring, K, ν, p),
				field.SubringOfFieldDomain.Read(isField).At(arg.TermAs[Set[A]]("«integral»"))))
		sameOperations := At(
			arg.Ctx().AtTypeVars(
				IntegralSiteOperations, TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]()),
			K,
			ν)
		distance := arg.Have(
			"the price distance of two points of the plane is their distance times log 2",
			Statement{
				Binders: "∀a b:(num → real).",
				Hypotheses: []string{
					"a ∈ vec_plane",
					"b ∈ vec_plane",
				},
				Conclusion: "price_distance(«integers», p, a, b) = dist⟨2⟩(a, b) * log(&2)",
			},
			Derive(func(c *Argument) {
				a := c.FixAs[Fun[Nat, Real]]("a")
				b := c.FixAs[Fun[Nat, Real]]("b")
				points := c.Assume()
				pair := c.TermAs[Set[Fun[Nat, Real]]]("{a, b}")
				single := c.TermAs[Set[Fun[Nat, Real]]]("{b}")
				pairFacts := c.Have(
					"the pair is a finite nonempty set of the plane",
					"finite({a, b}) ∧ {a, b} ≠ ∅ ∧ {a, b} ⊆ vec_plane",
					By(
						points,
						At(finite_set.FiniteInsert, a, single),
						At(finite_set.FiniteSing, b),
						At(set_algebra.InsertNotEmpty, single, a),
						At(set_order.InsertSubset, single, c.TermAs[Set[Fun[Nat, Real]]]("vec_plane"), a),
						At(set_order.SingSubset, c.TermAs[Set[Fun[Nat, Real]]]("vec_plane"), b)))
				c.Show(
					"the diversity of the pair is the width of the pair times log 2, and that width is the distance",
					Simp(Fwd(spectral_prices.PriceDistanceDef), Fwd(spectral_prices.PriceDiversityDef)),
					By(
						functional,
						pairFacts,
						sameOperations,
						At(TensorFunctionalDiagonal, K, ν, p, pair),
						At(PlanePairWidth, a, b)))
			}))
		metric := arg.Have(
			"so the price distance is a metric on the plane",
			"metric_space(vec_plane, price_distance(«integers», p))",
			Unfold(metric_space.MetricSpace),
			SplitConjAll(
				Case(
					"it vanishes exactly between equal points",
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Real]]("x")
						y := c.FixAs[Fun[Nat, Real]]("y")
						points := c.Assume()
						vectors := c.Have(
							"x and y are vectors of the plane",
							"vec⟨2⟩(&0, x) ∧ vec⟨2⟩(&0, y)",
							BySets(points))
						vanishing := At(euclidean.DistEqZero, two, x, y)
						c.Iff()
						c.Forward(
							"log 2 is positive, so the distance vanishes",
							func(d *Argument, zero Fact) {
								d.Show(
									"and only between equal points",
									By(
										vectors,
										vanishing,
										d.Have(
											"the distance is zero",
											"dist⟨2⟩(x, y) = &0",
											ByArith(zero, logTwo, distance.At(x, y), points))))
							})
						c.Backward(
							"between equal points the distance vanishes",
							func(d *Argument, equal Fact) {
								d.Show(
									"and so does its multiple",
									ByArith(
										distance.At(x, y),
										points,
										d.Have(
											"the distance is zero",
											"dist⟨2⟩(x, y) = &0",
											By(equal, vectors, vanishing))))
							})
					})),
				Case(
					"it is symmetric",
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Real]]("x")
						y := c.FixAs[Fun[Nat, Real]]("y")
						points := c.Assume()
						c.Show(
							"so is the distance",
							ByArith(points, distance.At(x, y), distance.At(y, x), At(euclidean.DistSym, two, x, y)))
					})),
				Case(
					"it satisfies the triangle inequality",
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Real]]("x")
						y := c.FixAs[Fun[Nat, Real]]("y")
						z := c.FixAs[Fun[Nat, Real]]("z")
						points := c.Assume()
						c.Show(
							"so does the distance, scaled by the positive log 2",
							ByArith(
								points,
								logTwo,
								distance.At(x, z),
								distance.At(x, y),
								distance.At(y, z),
								At(euclidean.DistTriangle, two, x, y, z)))
					}))))
		spectra := arg.Have(
			"on a finite set of the plane with two distinct "+
				"points the normalized power of p is a spectral point",
			Statement{
				Binders: "∀S:set(num → real).",
				Hypotheses: []string{
					"finite(S)",
					"S ⊆ vec_plane",
					"∃a b:(num → real). a ∈ S ∧ b ∈ S ∧ a ≠ b",
				},
				Conclusion: "∃φ:(site_tensor(A, num → real) → real). " +
					"    asymptotic_spectrum(«integers», S, φ) ∧ " +
					"    (∀T:site_tensor(A, num → real). " +
					"        site_tensor_on(«integers», S, T) ∧ site_nonzero(«integers», T) ⇒ " +
					"        φ(T) = real_rpow(&2, p(T) / price_diversity(«integers», p, S)))",
			},
			Derive(func(c *Argument) {
				S := c.FixAs[Set[Fun[Nat, Real]]]("S")
				sites := c.Assume()
				a, b, apart := c.Obtain2As[Fun[Nat, Real], Fun[Nat, Real]](
					"two distinct points of S",
					"∃a b:(num → real). a ∈ S ∧ b ∈ S ∧ a ≠ b",
					By(sites))
				c.Take(c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]](
					"λT:site_tensor(A, num → real). " +
						"    COND(site_nonzero(«integers», T), " +
						"        real_rpow(&2, p(T) / price_diversity(«integers», p, S)), " +
						"        &0)"))
				c.Show(
					"2 to the price over the diversity, zero at the zero tensors, is a spectral point",
					SplitConj(
						Case(
							"over the integral elements",
							By(functional, sites, apart, At(IntegralPriceSpectrum, K, ν, p, S, a, b))),
						Case(
							"and at a nonzero tensor it is 2 to the price over the diversity",
							Derive(func(d *Argument) {
								d.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
								nonzero := d.Assume()
								d.Show(
									"so the value is the first branch, 2 to the price over the diversity",
									By(nonzero))
							}))))
			}))
		arg.Show(
			"an integral domain, spectral prices, and the distance",
			SplitConjAll(
				Case(
					"the integral elements",
					By(domain)),
				Case(
					"spectral prices on the plane",
					Unfold(spectral_prices.SpectralPricesDef),
					By(metric, spectra)),
				Case(
					"the price distance",
					By(distance))))
	}),
})}
