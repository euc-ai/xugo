// integral_scaling.go — scaling a tensor over the field of a tensor functional into the integral
// elements. The chapter's table names «integral», the elements of K that are zero or where ν is at
// most zero, and «integers», the ring they form under K's operations, `restrict_ring(field_ring(K),
// «integral»)`. The tensor T scaled by c, `site_scale(field_ring(K), c, T)`, keeps T's labels and
// has c times T's coefficients. A scaled tensor is one over the integral elements once its nonzero
// coefficients are integral; the functional prices it ν(c) more than the tensor; and every nonzero
// tensor has such a c, one for all placements of its legs in the plane.
//
// The functional under an integral restriction between a common multiple of two tensors over the
// field.

package tensor_functional

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ScaledIntegralOn — a tensor over the field K on S, scaled by c ∈ K, is a tensor over the integral
// elements when c times each of its nonzero coefficients is integral: c times zero is zero, which
// is integral, and off the choices of labels the coefficients stay zero.
var ScaledIntegralOn = scaledIntegralOnThm{family.Add(registry.ProofEntry{
	Name: "ScaledIntegralOn",
	Key:  "prop_e28538a27a448add",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(B). ∀G:site_tensor(A, B). ∀c:A.",
		Hypotheses: []string{
			"field_on(K)",
			"site_tensor_on(field_ring(K), S, G)",
			"c ∈ K.carrier",
			"∀y:(B → num → num). G.coeff(y) ≠ K.zero ⇒ c * G.coeff(y) ∈ «integral»",
		},
		Conclusion: "site_tensor_on(«integers», S, site_scale(field_ring(K), c, G))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		G *Expr[SiteTensor[A, B]],
		c *Expr[A],
		isField, onS, cIn, nonzeroIntegral Fact,
	) {
		ring := field.RingOn.Read(isField)
		integral := a.Have(
			"every coefficient of c·G is integral",
			"∀y:(B → num → num). c * G.coeff(y) ∈ «integral»",
			Derive(func(b *Argument) {
				b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
				b.Cases(b.TermAs[Bool]("G.coeff(y) = K.zero"))
				b.When(
					"a zero coefficient stays zero",
					func(d *Argument, zero Fact) {
						d.Show(
							"and zero is integral",
							ByArith(ring, comm_ring.ZeroIn.Read(ring), zero, cIn))
					})
				b.Otherwise(
					"a nonzero coefficient is integral once scaled by c",
					func(d *Argument, nonzero Fact) {
						d.Show(
							"by hypothesis",
							By(nonzero, nonzeroIntegral))
					})
			}))
		clauses := a.Unfolded(onS, site_tensor.SiteTensorOnDef)
		a.Show(
			"so c·G is a tensor on S with integral coefficients, zero off G's choices of labels",
			Simp(
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingCarrierDef),
				Fwd(module_record.RingZeroDef),
				Fwd(site_tensor.SiteTensorOnDef),
				Fwd(site_tensor.SiteScaleDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			BySets(clauses, integral, cIn, comm_ring.MulRightZeroOn.Read(ring)))
	}),
})}

// ScaledTensorValue — a tensor functional prices a nonzero tensor scaled by a nonzero c at ν(c)
// more, when the scaled tensor has integral coefficients: c·G times the unit tensor is G times
// the scalar c, so over the integral elements c·G and G ⊗ c restrict each other and p takes one
// value at them (MutualRestrictionValue); and p adds on the product and is ν(c) at the scalar. A
// label of a product carries the first factor's label at
// the even places 2k and the second's at the odd places 2k + 1, so the product with the unit or the
// scalar is read at the even half, where the odd half is the empty label.
var ScaledTensorValue = scaledTensorValueThm{family.Add(registry.ProofEntry{
	Name: "ScaledTensorValue",
	Key:  "prop_387a11708d71a8e9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀G:site_tensor(A, num → real). " +
			"∀c:A.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, G)",
			"site_nonzero(field_ring(K), G)",
			"c ∈ K.carrier",
			"c ≠ K.zero",
			"site_tensor_on(«integers», S, site_scale(field_ring(K), c, G))",
		},
		Conclusion: "p(site_scale(field_ring(K), c, G)) = ν(c) + p(G)",
		Abbrev: Abbrev{
			{Name: "product", Text: "site_product(field_ring(K), G, site_scalar(field_ring(K), c))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		G *Expr[SiteTensor[A, Fun[Nat, Real]]],
		c *Expr[A],
		functional, inPlane, nonempty, onS, nonzero, cIn, cNonzero, scaledIntegral Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		scaled := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, G)")
		product := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«product»")
		scalar := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scalar(field_ring(K), c)")
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		scalarOn := a.Have(
			"the scalar c is a tensor on S over K: one label at every site and the coefficient c at it",
			"site_tensor_on(field_ring(K), S, site_scalar(field_ring(K), c))",
			Simp(
				Fwd(site_tensor.SiteTensorOnDef),
				Fwd(site_tensor.SiteScalarDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(onS, cIn, site_tensor.OnFinite, finite_set.FiniteSing, comm_ring.ZeroIn.Read(ring)))
		scalarNonzero := a.Have(
			"and a nonzero one, c not being zero",
			"site_nonzero⟨A:A, B:num → real⟩(field_ring(K), site_scalar(field_ring(K), c))",
			By(
				cNonzero,
				site_tensor.SiteNonzeroDef,
				site_tensor.SiteScalarDef,
				site_tensor.SiteCoeffDef,
				field.FieldRingDef,
				module_record.RingZeroDef))
		pairing := a.Have(
			"c·G times the unit is G times c: both are c times G at the "+
				"even half of a label with the default odd half, else zero",
			"site_product(field_ring(K), site_scale(field_ring(K), c, G), site_unit(field_ring(K))) = "+
				"«product»",
			Simp(
				Fwd(site_tensor.SiteProductDef),
				Fwd(site_tensor.SiteUnitDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]())),
				Fwd(site_tensor.SiteScalarDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]())),
				Fwd(site_tensor.SiteScaleDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			Congr(),
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("z")
				even := b.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:num → real. λk:num. z(s, 2 * k)")
				coefficient := site_tensor.OnCoeffIn.Read(ring).At(S, G, even)
				b.Cases(b.TermAs[Bool]("∀s:num → real. ∀k:num. 0 = z(s, 2 * k + 1)"))
				b.When(
					"the odd half is the empty label, where the unit is one and the scalar is c",
					func(d *Argument, odd Fact) {
						d.Show(
							"so both sides are c times G's coefficient",
							ByArith(ring, odd, cIn, onS, coefficient))
					})
				b.Otherwise(
					"otherwise the unit and the scalar are both zero there",
					func(d *Argument, odd Fact) {
						d.Show(
							"so both sides vanish",
							By(odd, cIn, onS, coefficient, comm_ring.MulRightZeroOn.Read(ring), comm_ring.MulIn.Read(ring)))
					})
			}))
		restrictions := a.Have(
			"over the integral elements, whose product and unit are K's, c·G "+
				"and G times c restrict each other, as c·G and c·G times the unit do",
			"site_restriction(«integers», S, site_scale(field_ring(K), c, G), «product») ∧ "+
				"site_restriction(«integers», S, «product», site_scale(field_ring(K), c, G))",
			By(
				pairing,
				scaledIntegral,
				IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν),
				tensor_restriction.ProductUnitUpToRestriction.Read(integers).At(S, scaled)))
		scaledNonzero := a.Have(
			"c·G is nonzero, c and G being nonzero over a field",
			"site_nonzero(field_ring(K), site_scale(field_ring(K), c, G))",
			By(
				onS,
				nonzero,
				cNonzero,
				site_tensor.SiteScaleNonzero.Read(field.FieldIntegralDomain.Read(isField)).At(
					S,
					G,
					a.MemberOf[on.Any](c, cIn))))
		sameValue := a.Have(
			"so p takes one value at c·G and at G times the scalar c",
			"p(site_scale(field_ring(K), c, G)) = p(«product»)",
			By(
				functional,
				inPlane,
				nonempty,
				restrictions,
				scaledNonzero,
				MutualRestrictionValue.At(K, ν, p, S, scaled, product)))
		a.Show(
			"p adds on the product of G and the scalar c, and is ν(c) at the scalar",
			ByArith(
				sameValue,
				TensorFunctionalProduct.Read(functional).At(S, G, scalar),
				TensorFunctionalScalar.Read(functional).At(a.MemberOf[on.Any](c, cIn)),
				inPlane,
				nonempty,
				onS,
				nonzero,
				cIn,
				cNonzero,
				scalarOn,
				scalarNonzero))
	}),
})}

// IntegralScaling — a nonzero tensor over K scaled by a suitable nonzero c has integral
// coefficients, and the functional of every placement of the scaled tensor in the plane is ν(c)
// more than that of the tensor: c is the inverse of a nonzero coefficient where ν is largest,
// which there is, T having finitely many nonzero coefficients; ν adds on products, so every
// nonzero c·T(y) has ν at most zero, and c·T is integral (ScaledIntegralOn); and grouping the
// legs at their sites commutes with scaling (index_placement.GroupScaling), so ScaledTensorValue
// on the sites of the legs, with the origin added, gives the shift. The origin is added because J
// may be empty and ScaledTensorValue asks for a nonempty set of sites.
var IntegralScaling = integralScalingThm{family.Add(registry.ProofEntry{
	Name: "IntegralScaling",
	Key:  "prop_3782485c7042b7ac",
	Reading: "The scaled tensor keeps T's labels and multiplies every coefficient " +
		"by c. One c serves every placement x of the legs in the plane. ν is the " +
		"negative of the valuation, so c clears the denominators of T's coefficients.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀T:site_tensor(A, num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, T)",
			"site_nonzero(field_ring(K), T)",
		},
		Conclusion: "∃c:A. " +
			"    c ∈ K.carrier ∧ " +
			"    c ≠ K.zero ∧ " +
			"    site_tensor_on(«integers», J, site_scale(field_ring(K), c, T)) ∧ " +
			"    (∀x:(num → num → real). " +
			"        (∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane) ⇒ " +
			"        p(site_group(field_ring(K), site_scale(field_ring(K), c, T), x)) = " +
			"        ν(c) + p(site_group(field_ring(K), T, x)))",
		Abbrev: Abbrev{
			{Name: "support", Text: "{y:num → num → num | T.coeff(y) ≠ K.zero}"},
			{Name: "values", Text: "image(λy:num → num → num. ν(T.coeff(y)), «support»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		T *Expr[SiteTensor[A, Nat]],
		functional, onJ, nonzero Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		support := a.Have(
			"T has finitely many nonzero coefficients, and at least one, T being nonzero",
			"finite(«support») ∧ «support» ≠ ∅",
			By(onJ, nonzero, site_tensor.SiteSupportFinite.At(fieldRing, J, T)))
		largest := a.Have(
			"the values of ν at the nonzero coefficients are "+
				"finitely many, and the largest of them is attained",
			"sup(«values») ∈ «values» ∧ (∀v:real. v ∈ «values» ⇒ v ≤ sup(«values»))",
			By(support, real_sup_inf.SupFiniteAttained, finite_set.FiniteImageNonempty))
		w, top := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"a choice of labels w where T's coefficient is nonzero and ν is largest",
			"∃w:num → num → num. "+
				"    T.coeff(w) ≠ K.zero ∧ "+
				"    (∀y:num → num → num. T.coeff(y) ≠ K.zero ⇒ ν(T.coeff(y)) ≤ ν(T.coeff(w)))",
			By(a.Simplified(largest, Fwd(set_basic.InImage), Fwd(set_image.ForallInImage))))
		c, cDef := a.LetAs[A]("c", "K.inv(T.coeff(w))")
		inverse := a.Have(
			"c is an element of K other than zero, and c times T's coefficient at w is one",
			"T.coeff(w) ∈ K.carrier ∧ c ∈ K.carrier ∧ c ≠ K.zero ∧ c * T.coeff(w) = K.one",
			By(
				Normalized,
				cDef,
				top,
				onJ,
				site_tensor.OnCoeffIn.Read(ring).At(J, T, w),
				field.InvIn.Read(isField),
				field.InvEqZeroOn.Read(isField),
				field.MulLeftInverseOn.Read(isField)))
		shift := a.Have(
			"ν at an inverse is minus ν, so ν(c) is minus ν at T's coefficient at w",
			"ν(c) + ν(T.coeff(w)) = &0",
			ByArith(
				cDef,
				top,
				inverse,
				ultrametric_log_abs.LogAbsInverse.Read(valuation).AsFact().At(a.TermAs[A]("T.coeff(w)"))))
		nonzeroIntegral := a.Have(
			"c times a nonzero coefficient is integral: ν adds there, "+
				"and ν at the coefficient is at most ν at T's coefficient at w",
			"∀y:num → num → num. T.coeff(y) ≠ K.zero ⇒ c * T.coeff(y) ∈ «integral»",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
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
						onJ,
						site_tensor.OnCoeffIn.Read(ring).At(J, T, y)))
			}))
		integralOn := a.Have(
			"so c·T is a tensor on J with integral coefficients",
			"site_tensor_on(«integers», J, site_scale(field_ring(K), c, T))",
			By(isField, onJ, inverse, nonzeroIntegral, ScaledIntegralOn.At(K, ν, J, T, c)))
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		placements := a.Have(
			"every placement of the legs in the plane prices c·T at ν(c) more than T",
			Statement{
				Binders:    "∀x:(num → num → real).",
				Hypotheses: []string{"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane"},
				Conclusion: "p(site_group(field_ring(K), site_scale(field_ring(K), c, T), x)) = " +
					"ν(c) + p(site_group(field_ring(K), T, x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("x")
				plane := b.Assume()
				S, SDef := b.LetAs[Set[Fun[Nat, Real]]]("S", "insert(λk:num. &0, image(x, J))")
				planeSet := b.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
				legs := b.TermAs[Set[Fun[Nat, Real]]]("image(x, J)")
				sites := b.Have(
					"the sites of the legs and the origin form a finite nonempty set S of the plane",
					"finite(S) ∧ image(x, J) ⊆ S ∧ S ⊆ vec_plane ∧ S ≠ ∅",
					SplitConjAll(
						Case(
							"finitely many legs have finitely many sites",
							By(SDef, onJ, site_tensor.OnFinite, finite_set.FiniteImage, finite_set.FiniteInsert)),
						Case(
							"the sites of the legs are in S",
							BySets(SDef)),
						Case(
							"the sites of the legs are points of the plane, and so is the origin",
							By(
								SDef,
								plane,
								euclidean.OriginInPlane,
								set_image.ImageSubsetIff.At(x, J, planeSet),
								set_order.InsertSubset.At(legs, planeSet, b.TermAs[Fun[Nat, Real]]("λk:num. &0")))),
						Case(
							"S holds the origin",
							By(SDef, set_algebra.InsertNotEmpty))))
				grouped := b.Have(
					"T grouped at the sites of its legs is a nonzero tensor on S over K",
					"site_tensor_on(field_ring(K), S, site_group(field_ring(K), T, x)) ∧ "+
						"site_nonzero(field_ring(K), site_group(field_ring(K), T, x))",
					By(
						onJ,
						nonzero,
						sites,
						index_placement.GroupOn.Read(ring),
						site_tensor.OnMono,
						index_placement.GroupSiteNonzero))
				commute := b.Have(
					"grouping the legs commutes with scaling by c",
					"site_group(field_ring(K), site_scale(field_ring(K), c, T), x) = "+
						"site_scale(field_ring(K), c, site_group(field_ring(K), T, x))",
					By(inverse, index_placement.GroupScaling.Read(ring).AsFact().At(T, x, c)))
				scaledIntegral := b.Have(
					"c times the grouped T is integral on S because grouping c·T over "+
						"the integral elements gives the same tensor as grouping it over K",
					"site_tensor_on(«integers», S, site_scale(field_ring(K), c, site_group(field_ring(K), T, x)))",
					commute.RwRev(),
					By(
						sites,
						integralOn,
						index_placement.SameZeroGroupNonzero.At[A, Nat, Fun[Nat, Real]](
							b.TermAs[RingOps[A]]("«integers»"),
							b.TermAs[RingOps[A]]("field_ring(K)")),
						module_record.RestrictRingDef,
						module_record.RingZeroDef,
						index_placement.GroupOn.Read(integers),
						site_tensor.OnMono))
				b.Show(
					"scaling the grouped T shifts its value by ν(c)",
					commute.Rw(),
					By(
						functional,
						sites,
						grouped,
						inverse,
						scaledIntegral,
						ScaledTensorValue.At(
							K,
							ν,
							p,
							S,
							b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), T, x)"),
							c)))
			}))
		a.Take(c)
		a.Show(
			"c is a nonzero element of K, c·T is integral, and every placement shifts by ν(c)",
			By(inverse, integralOn, placements))
	}),
})}

// CommonMultipleRestrictionBound — let V and W be nonzero tensors over K on a nonempty set J of
// legs placed by x in the plane, and c a nonzero scalar that makes c·V and c·W integral. If the
// placed c·V is a restriction of the placed c·W over the integral elements, the functional at the
// placed V is at most that at the placed W. The functional does not increase under the integral
// restriction (TensorFunctionalRestriction, IntegralRestrictionSimultaneous); placing commutes with
// scaling (index_placement.GroupScaling), and c moves the functional at the placed V and at the
// placed W by ν(c) alike (ScaledTensorValue), so the two shifts cancel.
var CommonMultipleRestrictionBound = commonMultipleRestrictionBoundThm{family.Add(registry.ProofEntry{
	Name: "CommonMultipleRestrictionBound",
	Key:  "prop_ccd4c963a6b044c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀V W:site_tensor(A, num). " +
			"∀x:(num → num → real). " +
			"∀c:A.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, V)",
			"site_nonzero(field_ring(K), V)",
			"site_tensor_on(field_ring(K), J, W)",
			"site_nonzero(field_ring(K), W)",
			"J ≠ ∅",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane",
			"c ∈ K.carrier",
			"c ≠ K.zero",
			"site_tensor_on(«integers», J, site_scale(field_ring(K), c, V))",
			"site_tensor_on(«integers», J, site_scale(field_ring(K), c, W))",
			"site_restriction(«integers», image(x, J), «multipleV», «multipleW»)",
		},
		Conclusion: "p(site_group(field_ring(K), V, x)) ≤ p(site_group(field_ring(K), W, x))",
		Abbrev: Abbrev{
			// c·V and c·W with their legs placed by x.
			{Name: "multipleV", Text: "site_group(field_ring(K), site_scale(field_ring(K), c, V), x)"},
			{Name: "multipleW", Text: "site_group(field_ring(K), site_scale(field_ring(K), c, W), x)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		V, W *Expr[SiteTensor[A, Nat]],
		x *Arrow2[Nat, Nat, Real],
		c *Expr[A],
		functional TensorFunctionalFact[on.K],
		onV, nonzeroV, onW, nonzeroW, nonempty, placed, cIn, cNonzero, integralV, integralW, restricted Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		integersRing := a.TermAs[RingOps[A]]("«integers»")
		sites := a.TermAs[Set[Fun[Nat, Real]]]("image(x, J)")
		scaledV := a.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, V)")
		scaledW := a.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, W)")
		multipleV := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«multipleV»")
		multipleW := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«multipleW»")
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		inPlane := a.Have(
			"the legs stand at points of the plane, and there is one",
			"image(x, J) ⊆ vec_plane ∧ image(x, J) ≠ ∅",
			BySets(placed, nonempty, set_image.ImageEqEmpty.At(x, J)))
		scaled := a.Have(
			"c·V and c·W are nonzero tensors over K on J",
			"site_tensor_on(field_ring(K), J, site_scale(field_ring(K), c, V)) ∧ "+
				"site_nonzero(field_ring(K), site_scale(field_ring(K), c, V)) ∧ "+
				"site_tensor_on(field_ring(K), J, site_scale(field_ring(K), c, W)) ∧ "+
				"site_nonzero(field_ring(K), site_scale(field_ring(K), c, W))",
			ByStructure(
				field.FieldIntegralDomain.Read(isField),
				ring,
				cNonzero,
				cIn,
				nonzeroV,
				nonzeroW,
				onV,
				onW))
		groupedMultiples := a.Have(
			"and so are their placements, on the sites",
			"site_tensor_on(field_ring(K), image(x, J), «multipleV») ∧ "+
				"site_nonzero(field_ring(K), «multipleV») ∧ "+
				"site_tensor_on(field_ring(K), image(x, J), «multipleW») ∧ "+
				"site_nonzero(field_ring(K), «multipleW»)",
			By(scaled, index_placement.GroupOn.Read(ring), index_placement.GroupSiteNonzero))
		grouped := a.Have(
			"as are the placements of V and of W",
			"site_tensor_on(field_ring(K), image(x, J), site_group(field_ring(K), V, x)) ∧ "+
				"site_nonzero(field_ring(K), site_group(field_ring(K), V, x)) ∧ "+
				"site_tensor_on(field_ring(K), image(x, J), site_group(field_ring(K), W, x)) ∧ "+
				"site_nonzero(field_ring(K), site_group(field_ring(K), W, x))",
			By(
				onV,
				nonzeroV,
				onW,
				nonzeroW,
				index_placement.GroupOn.Read(ring),
				index_placement.GroupSiteNonzero))
		multipleBound := a.Have(
			"so the functional at the placed c·V is at most at the placed c·W",
			"p(«multipleV») ≤ p(«multipleW»)",
			By(
				inPlane,
				groupedMultiples,
				restricted,
				TensorFunctionalRestriction.Read(functional).At(sites, multipleV, multipleW),
				IntegralRestrictionSimultaneous.At(K, ν, sites, multipleV, multipleW)))
		placedMultipleV := a.Have(
			"placing c·V is scaling the placed V by c, an integral tensor on the sites",
			"site_scale(field_ring(K), c, site_group(field_ring(K), V, x)) = «multipleV» ∧ "+
				"site_tensor_on(«integers», image(x, J), «multipleV»)",
			By(
				cIn,
				integralV,
				At(index_placement.GroupScaling.Read(ring), V, x, c),
				index_placement.GroupOn.Read(integers).At(J, scaledV, x),
				At(index_placement.SameZeroGroupNonzero, integersRing, fieldRing),
				module_record.RestrictRingDef))
		shiftV := a.Have(
			"so c moves the functional at the placed V by ν(c)",
			"p(«multipleV») = ν(c) + p(site_group(field_ring(K), V, x))",
			By(
				functional,
				cNonzero,
				cIn,
				placedMultipleV,
				inPlane,
				grouped,
				ScaledTensorValue.At(
					K,
					ν,
					p,
					sites,
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), V, x)"),
					c)))
		placedMultipleW := a.Have(
			"placing c·W is scaling the placed W by c, an integral tensor on the sites",
			"site_scale(field_ring(K), c, site_group(field_ring(K), W, x)) = «multipleW» ∧ "+
				"site_tensor_on(«integers», image(x, J), «multipleW»)",
			By(
				cIn,
				integralW,
				At(index_placement.GroupScaling.Read(ring), W, x, c),
				index_placement.GroupOn.Read(integers).At(J, scaledW, x),
				At(index_placement.SameZeroGroupNonzero, integersRing, fieldRing),
				module_record.RestrictRingDef))
		shiftW := a.Have(
			"and at the placed W by ν(c) as well",
			"p(«multipleW») = ν(c) + p(site_group(field_ring(K), W, x))",
			By(
				functional,
				cNonzero,
				cIn,
				placedMultipleW,
				inPlane,
				grouped,
				ScaledTensorValue.At(
					K,
					ν,
					p,
					sites,
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), W, x)"),
					c)))
		a.Show(
			"the two shifts by ν(c) cancel in the bound",
			ByArith(shiftV, shiftW, multipleBound))
	}),
})}
