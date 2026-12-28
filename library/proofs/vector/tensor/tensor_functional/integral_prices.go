// integral_prices.go — the integral elements of a field under the logarithm of a non-archimedean
// absolute value, and a tensor functional's prices over them: the integral elements form a subring,
// a ring under the field's operations. Site operations and placement of indices agree with those
// over the field. A restriction over the integral elements gives an integral restriction of
// one-member families. The functional takes one value at tensors that restrict each other over the
// integral elements, prices the unit at zero and the diagonal with two labels at the width times
// log 2; the width of two points is their distance, and the width of a set dominates the distance
// of any two of its points and is not negative; and over the integral elements the functional is a
// spectral price whose distance is the Euclidean one times log 2.
//
// The diagonal of q labels shared by a finite set of sites of the plane: a tensor functional prices
// it at the width of the set times log q.
//
// A tensor functional reads a tensor only through its coefficients: two tensors on the same sites
// with the same coefficients, one of them integral, take one value.
//
// A tensor functional does not see a relabeling: a tensor on a finite set of sites of the plane and
// the tensor a map of labels relabels it onto have one value, and so do a tensor on sites of the
// plane and a tensor on numbered legs grouped there that it is relabeled onto.

package tensor_functional

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/finite_spectral_geometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralSiteOperations — over the integral elements of K the unit tensor, the tensor product,
// the direct sum, the diagonals and the test for a nonzero tensor are those over K, and a tensor
// over the integral elements is one over K: the integral elements restrict K's ring, over which
// the operations are those over the ring (RestrictRingOperations), and an integral coefficient
// lies in K.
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
	}, func(a *Argument, K *Expr[FieldOps[A]], ν *Arrow[A, Real]) {
		inK := a.Have(
			"a tensor with integral coefficients is one over K: the zero is K's and the carrier lies in K's",
			Statement{
				Binders:    "∀J:set(B). ∀T:site_tensor(A, B).",
				Hypotheses: []string{"site_tensor_on(«integers», J, T)"},
				Conclusion: "site_tensor_on(field_ring(K), J, T)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[B]]("J")
				b.FixAs[SiteTensor[A, B]]("T")
				integral := b.Assume()
				b.Show(
					"an integral coefficient lies in K",
					By(
						integral,
						site_tensor.SiteTensorOnDef,
						module_record.RestrictRingDef,
						module_record.RingZeroDef,
						module_record.RingCarrierDef))
			}))
		a.Show(
			"the integral elements restrict K's ring, over which the operations are those over K",
			By(
				inK,
				site_tensor.RestrictRingOperations.At[A, B](
					a.TermAs[RingOps[A]]("field_ring(K)"),
					a.TermAs[Set[A]]("«integral»"))))
	}),
})}

// IntegralRestrictionSimultaneous — a restriction over the integral elements of K is an
// integral restriction of the one-member families: U is a tensor on S over K, and each site map
// of the chain from U to T has integral entries and is, over the integral elements, the same map
// as over K, a site map reading only the ring's operations (RestrictRingOperations); so the chain
// is one of integral site maps over K (SimultaneousRestrictionOneIndex).
var IntegralRestrictionSimultaneous = integralRestrictionSimultaneousThm{family.Add(registry.ProofEntry{
	Name: "IntegralRestrictionSimultaneous",
	Key:  "prop_e947c74ce849180f",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{"site_restriction(restrict_ring(field_ring(K), «integral»), S, T, U)"},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. U)",
		Abbrev: Abbrev{
			// One site map over the integral elements, and one integral site map over K.
			{Name: "integersStep", Text: "λX Y:site_tensor(A, B). " +
				"∃s:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → A). " +
				"    s ∈ S ∧ " +
				"    finite(L) ∧ " +
				"    (∀v u:(num → num). M(v, u) ∈ «integers».carrier) ∧ " +
				"    X = site_map(«integers», s, L, M, Y)"},
			{Name: "integralStep", Text: "λX Y:site_tensor(A, B). " +
				"∃s:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → A). " +
				"    s ∈ S ∧ " +
				"    finite(L) ∧ " +
				"    (∀u v:(num → num). M(u, v) ∈ «integral») ∧ " +
				"    X = site_map(field_ring(K), s, L, M, Y)"},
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
			"T comes from U by a chain of site maps over the integral elements")
		overField := a.Have(
			"a site map over the integral elements is an integral site map over K",
			"∀X Y:site_tensor(A, B). «integersStep»(X, Y) ⇒ «integralStep»(X, Y)",
			Derive(func(b *Argument) {
				b.FixAs[SiteTensor[A, B]]("X")
				b.FixAs[SiteTensor[A, B]]("Y")
				s, L, M, mapped := b.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
					b.Assume(), "s", "L", "M")
				b.Take(s)
				b.Take(L)
				b.Take(M)
				b.Show(
					"the entries lie in the carrier of the integral elements, and the map is the same over K",
					By(
						mapped,
						module_record.RestrictRingDef,
						module_record.RingCarrierDef,
						site_tensor.RestrictRingOperations.At[A, B](
							b.TermAs[RingOps[A]]("field_ring(K)"),
							b.TermAs[Set[A]]("«integral»"))))
			}))
		a.Show(
			"U is a tensor on S over K, and the chain from U to T is one of integral site maps over K",
			By(
				parts[0],
				parts[1],
				overField,
				IntegralSiteOperations.At[A, B](K, ν),
				closure.ReflexiveTransitiveClosureMonotone.At(
					a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«integersStep»"),
					a.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("«integralStep»"),
					T,
					U),
				simultaneous_restriction.SimultaneousRestrictionOneIndex.At(K, ν, S, T, U)))
	}),
})}

// MutualRestrictionValue — a tensor functional takes one value at two tensors on a nonempty set S
// of sites of the plane that restrict each other over the integral elements, one of them nonzero:
// both are tensors on S over K, the other is nonzero too, and each is an integral restriction of
// the other, under which the functional does not increase.
var MutualRestrictionValue = mutualRestrictionValueThm{family.Add(registry.ProofEntry{
	Name: "MutualRestrictionValue",
	Key:  "prop_38847025e19b9bed",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀T U:site_tensor(A, num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_restriction(«integers», S, T, U)",
			"site_restriction(«integers», S, U, T)",
			"site_nonzero(field_ring(K), T)",
		},
		Conclusion: "p(T) = p(U)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		T, U *Expr[SiteTensor[A, Fun[Nat, Real]]],
		functional TensorFunctionalFact[on.K],
		inPlane, nonempty, down, up, nonzero Fact,
	) {
		falls := TensorFunctionalRestriction.Read(functional)
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(TensorFunctionalValuation.Read(functional), ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		overField := a.Have(
			"both are tensors on S over the integral elements, and so over K",
			"site_tensor_on(field_ring(K), S, T) ∧ site_tensor_on(field_ring(K), S, U)",
			By(
				down,
				up,
				site_tensor.RestrictionOn.Read(integers).At(S, T, U),
				site_tensor.RestrictionOn.Read(integers).At(S, U, T),
				IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν)))
		otherNonzero := a.Have(
			"U is nonzero, the nonzero T being restricted from it",
			"site_nonzero(field_ring(K), U)",
			By(
				down,
				nonzero,
				site_tensor.RestrictionNonzero.Read(integers).At(S, T, U),
				IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν)))
		a.Show(
			"each is an integral restriction of the other, so p is no larger at either",
			ByArith(
				falls.At(S, T, U),
				falls.At(S, U, T),
				inPlane,
				nonempty,
				overField,
				nonzero,
				otherNonzero,
				down,
				up,
				IntegralRestrictionSimultaneous.At(K, ν, S, T, U),
				IntegralRestrictionSimultaneous.At(K, ν, S, U, T)))
	}),
})}

// TensorFunctionalDiagonal — a tensor functional prices the unit at zero and the diagonal with
// two labels on a finite nonempty set S of the plane at the width of S times log 2: the unit is
// the scalar one, where p is ν(1) = 0; the direct sum of two units on S is the diagonal with the
// two tagged labels, priced at the soft maximum of two zeros, w·log 2 at the width w; and that
// diagonal and the one with two numbered labels restrict each other over the integral elements,
// so they cost the same (MutualRestrictionValue).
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
			{Name: "tagged", Text: "{label_pair(number_label(0), λk:num. 0), " +
				"    label_pair(number_label(1), λk:num. 0)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		functional TensorFunctionalFact[on.K],
		finite, nonempty, plane Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		one := comm_ring.OneIn.Read(ring)
		oneNotZero := field.OneNotZeroOn.Read(isField)
		unitK := a.MemberOf[on.K](a.TermAs[A]("K.one"), one)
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
				Fwd(site_tensor.SiteScalarDef),
				Fwd(field.FieldRingDef),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingZeroDef)),
			Refl())
		unitPrice := a.Have(
			"so p prices it at ν(1), which is zero",
			"p(site_unit⟨A:A, B:num → real⟩(field_ring(K))) = &0",
			ByArith(
				unitScalar,
				TensorFunctionalScalar.Read(functional).At(unitK),
				oneNotZero,
				ultrametric_log_abs.LogAbsOne.Read(valuation)))
		unitOn := a.Have(
			"the unit is a nonzero tensor on S",
			"site_tensor_on(field_ring(K), S, site_unit(field_ring(K))) ∧ "+
				"site_nonzero(field_ring(K), site_unit⟨A:A, B:num → real⟩(field_ring(K)))",
			By(finite, At(site_tensor.UnitOn.Read(ring), S), At(site_tensor.UnitNonzero, F), oneNotZero))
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
			By(
				nonempty,
				plane,
				unitOn,
				unitPrice,
				TensorFunctionalDirectSum.Read(functional).At(S, unit, unit)))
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
			By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		sameDiagonal := a.Have(
			"a diagonal over the integral elements is the diagonal over K",
			"∀L:set(num → num). site_diagonal(«integers», S, L) = site_diagonal(field_ring(K), S, L)",
			By(IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν)))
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
		numberedDiagonal := a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
			"site_diagonal(field_ring(K), S, number_labels(2))")
		taggedDiagonal := a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
			"site_diagonal(field_ring(K), S, «tagged»)")
		samePrice := a.Have(
			"the diagonal with two numbered labels is nonzero, so with "+
				"a restriction each way the two diagonals cost the same",
			"p(site_diagonal(field_ring(K), S, number_labels(2))) = "+
				"p(site_diagonal(field_ring(K), S, «tagged»))",
			By(
				functional,
				plane,
				nonempty,
				down,
				up,
				numberedNonempty,
				oneNotZero,
				At(site_tensor.DiagonalNonzero, F, S, numbered),
				MutualRestrictionValue.At(K, ν, p, S, numberedDiagonal, taggedDiagonal)))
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
		functional TensorFunctionalFact[on.K],
		finite, plane, inA, inB Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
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
			By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		unitNonzero := arg.Have(
			"the unit is a nonzero tensor",
			"site_nonzero(field_ring(K), site_unit⟨A:A, B:num → real⟩(field_ring(K)))",
			By(At(site_tensor.UnitNonzero, F), field.OneNotZeroOn.Read(isField)))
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
								TensorFunctionalDirectSum.Read(functional).At(J, unit, unit),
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
			ByStructure(pairInS, plane))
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
				TensorFunctionalRestriction.Read(functional).At(S, pairSum, wholeSum)))
		arg.Show(
			"log 2 is positive and the width of the pair is the distance",
			ByArith(
				cheaper,
				At(real_exp_log.LogPos, arg.TermAs[Real]("&2")),
				At(tensor_mean_width.PlanePairWidth, a, b)))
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
		functional TensorFunctionalFact[on.K],
		finite, plane, inA, inB, distinct Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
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
		subring := ultrametric_log_abs.IntegralElementsSubring.At(K, ν)
		integers := arg.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		domain := arg.Have(
			"and an integral domain, inside the field K",
			"integral_domain_on(«integers»)",
			By(
				valuation,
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
								TensorFunctionalRestriction.Read(functional).At(S, T, U)))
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
							By(domain, on, nonzero, At(site_tensor.SiteProductNonzero, Z, S, T, U)))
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
								TensorFunctionalProduct.Read(functional).At(S, T, U)))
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
								TensorFunctionalDirectSum.Read(functional).At(S, T, U)))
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
				At(site_tensor.UnitNonzero, arg.TermAs[RingOps[A]]("field_ring(K)")),
				field.OneNotZeroOn.Read(isField)))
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
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		functional TensorFunctionalFact[on.K],
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		two := arg.TermAs[Nat]("2")
		logTwo := At(real_exp_log.LogPos, arg.TermAs[Real]("&2"))
		domain := arg.Have(
			"the integral elements form a subring of the field K, hence an integral domain",
			"integral_domain_on(«integers»)",
			By(
				valuation,
				ultrametric_log_abs.IntegralElementsSubring.At(K, ν),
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
						At(tensor_mean_width.PlanePairWidth, a, b)))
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

// DiagonalLettersValue — a tensor functional prices the diagonal with q labels on a finite
// nonempty set S of the plane at the width of S times log q. Over the ring of integral elements of
// K under ν, «integers» in the chapter's table, the functional is a spectral price (IntegralSpectralPrices), which prices the diagonal of q labels at
// log₂ q times the price of a bit shared by S (spectral_prices.PriceDiagonal); that bit is the
// binary diagonal, priced at the width of S times log 2 (TensorFunctionalDiagonal), and over the
// integral elements a diagonal is the one over the field.
var DiagonalLettersValue = diagonalLettersValueThm{family.Add(registry.ProofEntry{
	Name: "DiagonalLettersValue",
	Key:  "prop_519a3da7685e585e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀q:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(S)",
			"S ≠ ∅",
			"S ⊆ vec_plane",
			"0 < q",
		},
		Conclusion: "p(site_diagonal(field_ring(K), S, number_labels(q))) = plane_width(S) * log(&q)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		q *Expr[Nat],
		functional TensorFunctionalFact[on.K],
		finite, nonempty, plane, positive Fact,
	) {
		spectral := a.Conjuncts(
			a.Have(
				"over the integral elements the functional is a spectral price on the plane",
				"integral_domain_on(«integers») ∧ spectral_prices(«integers», vec_plane, p)",
				By(functional, IntegralSpectralPrices)),
			"the integral elements form an integral domain",
			"p is a spectral price over them")
		integralDomain, spectralPrice := spectral[0], spectral[1]
		letters := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)")
		count := At(site_tensor.NumberLabelsCard, q)
		integral := a.Have(
			"over the integral elements the q labels cost log₂ q bits shared by S",
			"p(site_diagonal(«integers», S, number_labels(q))) = "+
				"price_diversity(«integers», p, S) * log(&card(number_labels(q))) / log(&2)",
			ByArith(
				finite,
				positive,
				plane,
				spectralPrice,
				At(
					spectral_prices.PriceDiagonal.Read(integral_domain.Ring.Read(integralDomain)),
					a.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
					p,
					S,
					letters),
				euclidean.PlaneTwoPoints,
				count,
				At(cardinality.CardEqZero.Inst[Fun[Nat, Nat]](), letters)))
		bit := a.Have(
			"the shared bit is the binary diagonal, priced at the width times "+
				"log 2, and a diagonal over the integral elements is the field's",
			"price_diversity(«integers», p, S) = plane_width(S) * log(&2) ∧ "+
				"p(site_diagonal(«integers», S, number_labels(q))) = "+
				"p(site_diagonal(field_ring(K), S, number_labels(q)))",
			By(
				finite,
				nonempty,
				plane,
				functional,
				spectral_prices.PriceDiversityDef,
				At(IntegralSiteOperations, K, ν),
				At(TensorFunctionalDiagonal.Inst[A](), K, ν, p, S)))
		a.Show(
			"the factors log 2 cancel",
			ByArith(integral, bit, count, At(real_exp_log.LogPos, a.TermAs[Real]("&2"))))
	}),
})}

// SameCoefficientsValue — a tensor functional takes one value at two tensors on the same sites
// of the plane with the same coefficients, the second integral and the first nonzero. The
// coefficients of the second lie in the integral elements, so the first is an integral tensor
// too; each is a restriction of the other (site_tensor.SameCoefficientsRestriction), whatever
// labels they carry beside their nonzero coefficients, and p takes one value at mutual
// restrictions (MutualRestrictionValue).
var SameCoefficientsValue = sameCoefficientsValueThm{family.Add(registry.ProofEntry{
	Name: "SameCoefficientsValue",
	Key:  "prop_769319cb5c6179f4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀T U:site_tensor(A, num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(«integers», S, U)",
			"∀y:((num → real) → num → num). T.coeff(y) = U.coeff(y)",
		},
		Conclusion: "p(T) = p(U)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		T, U *Expr[SiteTensor[A, Fun[Nat, Real]]],
		functional TensorFunctionalFact[on.K],
		inPlane, nonempty, onT, nonzero, integralU, same Fact,
	) {
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(TensorFunctionalValuation.Read(functional), ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		integral := a.Have(
			"every coefficient of U, and so of T, is integral",
			"∀y:((num → real) → num → num). T.coeff(y) ∈ «integral»",
			a.ForEach(func(y *Expr[Fun[Fun[Nat, Real], Fun[Nat, Nat]]]) Action {
				return By(
					same.At(y),
					integralU,
					site_tensor.OnCoeffIn.Read(integers).At(S, U, y),
					module_record.RestrictRingDef)
			}))
		clauses := a.Unfolded(onT, site_tensor.SiteTensorOnDef)
		integralT := a.Have(
			"so T is an integral tensor on S as well",
			"site_tensor_on(«integers», S, T)",
			Simp(
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingCarrierDef),
				Fwd(module_record.RingZeroDef),
				Fwd(site_tensor.SiteTensorOnDef)),
			By(integral, clauses))
		a.Show(
			"each is a restriction of the other over the integral elements, where p takes one value",
			By(
				inPlane,
				nonempty,
				nonzero,
				integralT,
				integralU,
				same,
				Read(site_tensor.SameCoefficientsRestriction, integers),
				MutualRestrictionValue.At(K, ν, p, S, T, U),
				functional))
	}),
})}

// RelabeledValue — a tensor functional takes one value at a nonzero tensor T on a nonempty set of
// sites of the plane and at a tensor U on the same sites that φ relabels T onto: at each site φ
// sends the labels of T onto those of U, and U reads T's coefficients at the relabeled choices. A
// nonzero c clears the denominators of T: it is the inverse of a coefficient where ν is largest.
// Every nonzero coefficient of U is one of T's, read at a preimage under φ, so c·U is integral as
// c·T is; φ and the preimages convert the two scaled tensors into each other by integral
// restrictions, so p takes one value at them, and p at each is ν(c) more than at its tensor.
var RelabeledValue = relabeledValueThm{family.Add(registry.ProofEntry{
	Name: "RelabeledValue",
	Key:  "prop_994ccaf6d884114",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀T U:site_tensor(A, num → real). " +
			"∀φ:((num → real) → (num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), S, U)",
			"site_relabeling(φ, T, U)",
		},
		Conclusion: "p(T) = p(U)",
		Abbrev: Abbrev{
			{Name: "relabeled", Text: "λy:((num → real) → num → num). λs:(num → real). " +
				"    COND(s ∈ S, φ(s, y(s)), λk:num. 0)"},
			{Name: "preimage", Text: "λs:(num → real). λw:(num → num). inverse_on(T.labels(s), φ(s), w)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		clearing := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(num → real). ∀T:site_tensor(A, num → real).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"site_tensor_on(field_ring(K), S, T)",
				"site_nonzero(field_ring(K), T)",
			},
			Conclusion: "∃c:A. " +
				"    c ∈ K.carrier ∧ " +
				"    c ≠ K.zero ∧ " +
				"    (∀y:((num → real) → num → num). T.coeff(y) ≠ K.zero ⇒ c * T.coeff(y) ∈ «integral»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			S *Expr[Set[Fun[Nat, Real]]],
			T *Expr[SiteTensor[A, Fun[Nat, Real]]],
			onS, nonzero Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			largest := a.Have(
				"the values of ν at the nonzero coefficients of T are "+
					"finitely many and not none, so the largest of them is attained",
				"sup(image(λy:((num → real) → num → num). ν(T.coeff(y)), "+
					"        {y:(num → real) → num → num | T.coeff(y) ≠ K.zero})) ∈ "+
					"image(λy:((num → real) → num → num). ν(T.coeff(y)), "+
					"    {y:(num → real) → num → num | T.coeff(y) ≠ K.zero}) ∧ "+
					"(∀v:real. "+
					"    v ∈ "+
					"    image(λy:((num → real) → num → num). ν(T.coeff(y)), "+
					"        {y:(num → real) → num → num | T.coeff(y) ≠ K.zero}) ⇒ "+
					"    v ≤ "+
					"    sup(image(λy:((num → real) → num → num). ν(T.coeff(y)), "+
					"            {y:(num → real) → num → num | T.coeff(y) ≠ K.zero})))",
				By(
					site_tensor.SiteSupportFinite.At(fieldRing, S, T),
					onS,
					nonzero,
					real_sup_inf.SupFiniteAttained,
					finite_set.FiniteImageNonempty))
			w, top := a.ObtainAs[Fun2[Fun[Nat, Real], Nat, Nat]](
				"a choice of labels w where T's coefficient is nonzero and ν is largest",
				"∃w:((num → real) → num → num). "+
					"    T.coeff(w) ≠ K.zero ∧ "+
					"    (∀y:((num → real) → num → num). T.coeff(y) ≠ K.zero ⇒ ν(T.coeff(y)) ≤ ν(T.coeff(w)))",
				By(a.Simplified(largest, Fwd(set_basic.InImage), Fwd(set_image.ForallInImage))))
			c := a.TermAs[A]("K.inv(T.coeff(w))")
			inverse := a.Have(
				"the inverse of T's coefficient at w is an element of K other than zero",
				"T.coeff(w) ∈ K.carrier ∧ "+
					"K.inv(T.coeff(w)) ∈ K.carrier ∧ "+
					"K.inv(T.coeff(w)) ≠ K.zero ∧ "+
					"K.inv(T.coeff(w)) * T.coeff(w) = K.one",
				By(
					top,
					onS,
					site_tensor.OnCoeffIn.Read(ring).At(S, T, w),
					field.InvIn.Read(isField),
					field.InvEqZeroOn.Read(isField),
					field.MulLeftInverseOn.Read(isField)))
			shift := a.Have(
				"ν at an inverse is minus ν",
				"ν(K.inv(T.coeff(w))) + ν(T.coeff(w)) = &0",
				ByArith(
					top,
					inverse,
					ultrametric_log_abs.LogAbsInverse.Read(valuation).AsFact().At(a.TermAs[A]("T.coeff(w)"))))
			integral := a.Have(
				"it makes every nonzero coefficient integral: ν adds on the product, "+
					"and ν at the coefficient is at most ν at T's coefficient at w",
				"∀y:((num → real) → num → num). T.coeff(y) ≠ K.zero ⇒ K.inv(T.coeff(w)) * T.coeff(y) ∈ «integral»",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					coeffNonzero := b.Assume()
					b.Show(
						"so ν of the product is at most zero",
						ByArith(
							comm_ring.MulIn.Read(ring),
							coeffNonzero,
							ultrametric_log_abs.LogAbsProduct.Read(valuation).AsFact().At(c, b.TermAs[A]("T.coeff(y)")),
							shift,
							top,
							inverse,
							onS,
							site_tensor.OnCoeffIn.Read(ring).At(S, T, y)))
				}))
			a.Take(c)
			a.Show(
				"the inverse of T's coefficient at w clears the denominators of T",
				By(inverse, integral))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			S *Expr[Set[Fun[Nat, Real]]],
			T, U *Expr[SiteTensor[A, Fun[Nat, Real]]],
			φ *Arrow2[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat]],
			functional, inPlane, nonempty, onT, nonzero, onU, relabels Fact,
		) {
			relabeling := a.Conjuncts(
				a.Unfolded(relabels, site_tensor.SiteRelabelingDef),
				"φ sends the labels of T at each site to labels of U",
				"and reaches every label of U",
				"and U reads T's coefficient at each choice of its labels at the relabeled choice")
			into, onto, coefficients := relabeling[0], relabeling[1], relabeling[2]
			valuation := TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			zeroLabel := a.TermAs[Fun[Nat, Nat]]("λk:num. 0")
			c, scaling := a.UnpackAs[A](GroupPremises(valuation, onT, nonzero, At(clearing, K, ν, S, T)), "c")
			given := a.Conjuncts(
				scaling,
				"c lies in K",
				"c is not zero",
				"and c times a nonzero coefficient of T is integral")
			cIn, cNonzero, clears := given[0], given[1], given[2]

			offS := a.Have(
				"off S the map sends the one label of T, λk. 0, to the one label of U",
				"∀s:(num → real). s ∉ S ⇒ φ(s, λk:num. 0) = (λk:num. 0)",
				Derive(func(b *Argument) {
					s := b.FixAs[Fun[Nat, Real]]("s")
					off := b.Assume()
					b.Show(
						"both tensors have the one label λk. 0 there",
						BySets(
							off,
							onT,
							onU,
							into.At(s, zeroLabel),
							site_tensor.OnOutside.At(fieldRing, S, T, s),
							site_tensor.OnOutside.At(fieldRing, S, U, s)))
				}))
			matched := a.Have(
				"at a choice of T's labels on S, U reads T's coefficient at the relabeled choice",
				Statement{
					Binders:    "∀y:((num → real) → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(S, λs:(num → real). λk:num. 0, T.labels)"},
					Conclusion: "T.coeff(y) = U.coeff(«relabeled»(y))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					choice := b.Assume()
					word := b.Have(
						"y reads a label of T at every site, and λk. 0 off S",
						"(∀s:(num → real). y(s) ∈ T.labels(s)) ∧ (∀s:(num → real). s ∉ S ⇒ y(s) = (λk:num. 0))",
						By(choice, onT, site_tensor.WordsOfFormat.At(fieldRing, S, T)))
					relabeled := b.Have(
						"so the relabeled choice is φ at every site",
						"«relabeled»(y) = (λs:(num → real). φ(s, y(s)))",
						By(word, offS))
					b.Show(
						"where the coefficients agree",
						relabeled.Rw(),
						By(word, coefficients.At(y)))
				}))
			chosen := a.Have(
				"each label of U is φ at a label of T, so the one inverse_on chooses is",
				Statement{
					Binders:    "∀s:(num → real). ∀w:(num → num).",
					Hypotheses: []string{"w ∈ U.labels(s)"},
					Conclusion: "«preimage»(s, w) ∈ T.labels(s) ∧ φ(s, «preimage»(s, w)) = w",
				},
				By(onto, set_basic.InImage, functions.InverseOnRight, functions.InverseOnIn))
			fromT := a.Have(
				"a nonzero coefficient of U is T's coefficient at the preimages of its labels",
				Statement{
					Binders:    "∀z:((num → real) → num → num).",
					Hypotheses: []string{"U.coeff(z) ≠ K.zero"},
					Conclusion: "T.coeff(λs:(num → real). «preimage»(s, z(s))) = U.coeff(z)",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("z")
					coeffNonzero := b.Assume()
					word := b.Have(
						"z reads a label of U at every site, U vanishing off its choices",
						"∀s:(num → real). z(s) ∈ U.labels(s)",
						By(
							coeffNonzero,
							onU,
							site_tensor.WordsOfFormat.At(fieldRing, S, U),
							site_tensor.OnOffChoiceZero.At(fieldRing, S, U, z)))
					back := b.Have(
						"φ sends the preimages back to z",
						"(λs:(num → real). φ(s, «preimage»(s, z(s)))) = z",
						By(word, chosen))
					b.Show(
						"U reads T's coefficient at the preimages through φ",
						By(
							word,
							chosen,
							back,
							coefficients.At(b.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). «preimage»(s, z(s))"))))
				}))
			scaledT := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, T)")
			scaledU := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, U)")
			integralT := a.Have(
				"so c·T is a tensor on S with integral coefficients",
				"site_tensor_on(«integers», S, site_scale(field_ring(K), c, T))",
				By(isField, onT, cIn, clears, ScaledIntegralOn.At(K, ν, S, T, c)))
			integralU := a.Have(
				"and so is c·U, its nonzero coefficients being T's",
				"site_tensor_on(«integers», S, site_scale(field_ring(K), c, U))",
				By(isField, onU, cIn, clears, fromT, ScaledIntegralOn.At(K, ν, S, U, c)))
			integers := a.Have(
				"the integral elements form a ring",
				"comm_ring_on(«integers»)",
				By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
			scaledMatched := a.Have(
				"c times the coefficients agree as the coefficients do",
				Statement{
					Binders:    "∀y:((num → real) → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(S, λs:(num → real). λk:num. 0, T.labels)"},
					Conclusion: "site_scale(field_ring(K), c, T).coeff(y) = " +
						"site_scale(field_ring(K), c, U).coeff(«relabeled»(y))",
				},
				Simp(Fwd(site_tensor.SiteScaleCoeff)),
				By(matched))
			restrict := a.Have(
				"so c·T and c·U restrict to each other over the integral elements",
				"site_restriction(«integers», "+
					"    S, "+
					"    site_scale(field_ring(K), c, T), "+
					"    site_scale(field_ring(K), c, U)) ∧ "+
					"site_restriction(«integers», S, site_scale(field_ring(K), c, U), site_scale(field_ring(K), c, T))",
				By(
					integralT,
					integralU,
					into,
					chosen,
					scaledMatched,
					site_tensor.RestrictionBothWays.Read(integers).At(
						S,
						scaledT,
						scaledU,
						φ,
						a.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat]]]("«preimage»"))))
			scaledTNonzero := a.Have(
				"c·T is nonzero, c and T being nonzero over a field",
				"site_nonzero(field_ring(K), site_scale(field_ring(K), c, T))",
				By(
					onT,
					nonzero,
					cNonzero,
					site_tensor.SiteScaleNonzero.Read(field.FieldIntegralDomain.Read(isField)).At(
						S,
						T,
						a.MemberOf[on.Any](c, cIn))))
			t, coefficient := a.UnpackAs[Fun2[Fun[Nat, Real], Nat, Nat]](
				a.Unfolded(nonzero, site_tensor.SiteNonzeroDef), "t")
			nonzeroU := a.Have(
				"U is nonzero: it reads T's nonzero coefficient at t at the relabeled choice",
				"site_nonzero(field_ring(K), U)",
				Unfold(site_tensor.SiteNonzeroDef),
				Witness(a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("«relabeled»(t)")),
				By(coefficient, onT, site_tensor.OnOffChoiceZero.At(fieldRing, S, T, t), matched.At(t)))
			shifts := a.Have(
				"p at c·T and at c·U is ν(c) more than at T and at U",
				"p(site_scale(field_ring(K), c, T)) = ν(c) + p(T) ∧ "+
					"p(site_scale(field_ring(K), c, U)) = ν(c) + p(U)",
				By(
					functional,
					inPlane,
					nonempty,
					onT,
					onU,
					nonzero,
					nonzeroU,
					cIn,
					cNonzero,
					integralT,
					integralU,
					ScaledTensorValue.At(K, ν, p, S, T, c),
					ScaledTensorValue.At(K, ν, p, S, U, c)))
			a.Show(
				"p takes one value at the two scaled tensors, and each is ν(c) more than its tensor",
				ByArith(
					functional,
					inPlane,
					nonempty,
					restrict,
					scaledTNonzero,
					shifts,
					MutualRestrictionValue.At(K, ν, p, S, scaledT, scaledU)))
		})
	}),
})}

// RelabeledPlacedValue — a tensor functional takes one value at a nonzero tensor T on a finite
// nonempty set S of the plane and at a tensor F on numbered legs placed in S, when φ relabels T onto
// F grouped at the sites of its legs. Grouped at sites in S, F is a tensor on S, so this is
// RelabeledValue at the grouped F.
var RelabeledPlacedValue = relabeledPlacedValueThm{family.Add(registry.ProofEntry{
	Name: "RelabeledPlacedValue",
	Key:  "prop_8b7cf387df7cd922",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(A, num → real). " +
			"∀J:set(num). " +
			"∀F:site_tensor(A, num). " +
			"∀x:(num → num → real). " +
			"∀φ:((num → real) → (num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), J, F)",
			"image(x, J) ⊆ S",
			"site_relabeling(φ, T, «placed»)",
		},
		Conclusion: "p(T) = p(«placed»)",
		Abbrev: Abbrev{
			{Name: "placed", Text: "site_group(field_ring(K), F, x)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		T *Expr[SiteTensor[A, Fun[Nat, Real]]],
		J *Expr[Set[Nat]],
		F *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, Fun[Nat, Real]],
		φ *Arrow2[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat]],
		functional, inPlane, nonempty, onS, nonzero, onJ, placedInS, relabels Fact,
	) {
		ring := field.RingOn.Read(
			ultrametric_log_abs.LogAbsField.Read(TensorFunctionalValuation.Read(functional)))
		placedOn := a.Have(
			"F grouped at the sites of its legs, which lie in the finite S, is a tensor on S",
			"site_tensor_on(field_ring(K), S, «placed»)",
			By(
				onJ,
				placedInS,
				onS,
				site_tensor.OnFinite,
				index_placement.GroupOn.Read(ring),
				site_tensor.OnMono))
		a.Show(
			"so the functional takes one value at T and at the tensor φ relabels it onto",
			By(
				functional,
				inPlane,
				nonempty,
				onS,
				nonzero,
				placedOn,
				relabels,
				RelabeledValue.At(K, ν, p, S, T, a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«placed»"), φ)))
	}),
})}
