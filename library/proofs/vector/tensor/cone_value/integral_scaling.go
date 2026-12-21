package cone_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ScaledTensorValue — a tensor functional prices a nonzero tensor scaled by a nonzero c at ν(c)
// more, when the scaled tensor has integral coefficients: c·G times the unit tensor is G times
// the scalar c, so over the integral elements c·G and G ⊗ c restrict each other, and p adds on
// the product and is ν(c) at the scalar. A label of a product carries the first factor's label at
// the even places 2k and the second's at the odd places 2k + 1, so the product with the unit or the
// scalar is read at the even half, where the odd half is the default label.
var ScaledTensorValue = scaledTensorValueThm{family.Add(registry.ProofEntry{
	Name: "ScaledTensorValue",
	Key:  "prop_d253d6152b1ab8fc",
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
			"site_tensor_on(«integers», S, «scaled»)",
		},
		Conclusion: "p(«scaled») = ν(c) + p(G)",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
			{Name: "scaled", Text: "site_tensor_of(G.labels, λy:(num → real) → num → num. c * G.coeff(y))"},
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
		clauses := a.Conjuncts(
			a.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")
		isField, scalars, products := clauses[0], clauses[2], clauses[3]
		ring := field.RingOn.Read(isField)
		scaled := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«scaled»")
		product := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«product»")
		scalar := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scalar(field_ring(K), c)")
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(functional, IntegralElementsSubring, comm_ring.SubringRingOn.Read(ring)))
		scalarOn := a.Have(
			"the scalar c is a tensor on S over K: one label at every site and the coefficient c at it",
			"site_tensor_on(field_ring(K), S, site_scalar(field_ring(K), c))",
			Simp(
				Fwd(site_tensor.SiteTensorOnDef),
				Fwd(SiteScalarDef),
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
				SiteScalarDef,
				site_tensor.SiteCoeffDef,
				field.FieldRingDef,
				module_record.RingZeroDef))
		pairing := a.Have(
			"c·G times the unit is G times c: both are c times G at the "+
				"even half of a label with the default odd half, else zero",
			"site_product(field_ring(K), «scaled», site_unit(field_ring(K))) = «product»",
			Simp(
				Fwd(site_tensor.SiteProductDef),
				Fwd(site_tensor.SiteUnitDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]())),
				Fwd(SiteScalarDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]())),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			Congr(),
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("z")
				even := b.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:num → real. λk:num. z(s, 2 * k)")
				coefficient := At(site_tensor.OnCoeffIn.Read(ring), S, G, even)
				b.Cases(b.TermAs[Bool]("∀s:num → real. ∀k:num. 0 = z(s, 2 * k + 1)"))
				b.When(
					"the odd half is the default label, where the unit is one and the scalar is c",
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
		sameProduct := a.Have(
			"the product with the unit reads only the multiplication, "+
				"one and zero, which the integral elements share with K",
			"site_product(«integers», «scaled», site_unit(«integers»)) = "+
				"site_product(field_ring(K), «scaled», site_unit(field_ring(K)))",
			By(site_tensor.SiteProductDef, site_tensor.SiteUnitDef, module_record.RestrictRingDef))
		restrictions := a.Have(
			"so over the integral elements c·G and G times the scalar c "+
				"restrict each other, as c·G and its product with the unit do",
			"site_restriction(«integers», S, «scaled», «product») ∧ "+
				"site_restriction(«integers», S, «product», «scaled»)",
			By(
				pairing,
				sameProduct,
				scaledIntegral,
				tensor_restriction.ProductUnitUpToRestriction.Read(integers)))
		integral := a.Have(
			"each is an integral restriction of the other",
			"simultaneous_restriction(K, ν, S, {0}, λe:num. «scaled», λe:num. «product») ∧ "+
				"simultaneous_restriction(K, ν, S, {0}, λe:num. «product», λe:num. «scaled»)",
			By(restrictions, IntegralRestrictionSimultaneous))
		scaledNonzero := a.Have(
			"c·G is nonzero: c times a nonzero coefficient of G is not zero",
			"site_nonzero(field_ring(K), «scaled»)",
			By(
				onS,
				nonzero,
				cIn,
				cNonzero,
				site_tensor.SiteNonzeroDef,
				site_tensor.SiteCoeffDef,
				field.MulEqZeroOn.Read(isField),
				site_tensor.OnCoeffIn.Read(ring)))
		scaledOn := a.Have(
			"an integral coefficient lies in K, and the two rings have one zero",
			"site_tensor_on(field_ring(K), S, «scaled»)",
			By(scaledIntegral, site_tensor.SiteTensorOnDef, module_record.RestrictRingDef))
		productOn := a.Have(
			"G times the scalar c is a tensor on S over K, and nonzero, being restricted from c·G",
			"site_tensor_on(field_ring(K), S, «product») ∧ site_nonzero(field_ring(K), «product»)",
			By(
				onS,
				scalarOn,
				scaledNonzero,
				restrictions,
				site_tensor.ProductOn.Read(ring),
				site_tensor.RestrictionNonzero.Read(integers),
				site_tensor.SiteNonzeroDef,
				module_record.RestrictRingDef))
		a.Show(
			"p does not move between c·G and G times the scalar "+
				"c, adds on that product, and is ν(c) at the scalar",
			ByArith(
				products.At(S, scaled, product),
				products.At(S, product, scaled),
				products.At(S, G, scalar),
				scalars.At(c),
				inPlane,
				nonempty,
				onS,
				nonzero,
				cIn,
				cNonzero,
				scalarOn,
				scalarNonzero,
				scaledNonzero,
				scaledOn,
				productOn,
				integral))
	}),
})}

// IntegralScaling — a nonzero tensor over K scaled by a suitable nonzero c has integral
// coefficients, and the functional of every placement of the scaled tensor in the plane is ν(c)
// more than that of the tensor: c is the inverse of a nonzero coefficient where ν is largest,
// which there is, T having finitely many nonzero coefficients; ν adds on products, so every
// c·T(y) has ν at most zero; and grouping the legs at their sites commutes with scaling, so
// ScaledTensorValue on the sites of the legs, with the origin added, gives the shift. The origin is
// added because J may be empty and ScaledTensorValue asks for a nonempty set of sites.
var IntegralScaling = integralScalingThm{family.Add(registry.ProofEntry{
	Name: "IntegralScaling",
	Key:  "prop_f6304374f3cd04e3",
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
			"    site_tensor_on(«integers», " +
			"        J, " +
			"        site_tensor_of(T.labels, λy:(num → num → num). c * T.coeff(y))) ∧ " +
			"    (∀x:(num → num → real). " +
			"        (∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane) ⇒ " +
			"        p(site_group(field_ring(K), " +
			"                site_tensor_of(T.labels, λy:(num → num → num). c * T.coeff(y)), " +
			"                x)) = " +
			"        ν(c) + p(site_group(field_ring(K), T, x)))",
		Abbrev: Abbrev{
			{Name: "integral", Text: "{c:A | c ∈ K.carrier ∧ (c = K.zero ∨ ν(c) ≤ &0)}"},
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
			{Name: "support", Text: "{y:num → num → num | T.coeff(y) ≠ K.zero}"},
			{Name: "values", Text: "image(λy:num → num → num. ν(T.coeff(y)), «support»)"},
			{Name: "words", Text: "indexed_functions(J, λi:num. λk:num. 0, T.labels)"},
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
		clauses := a.Conjuncts(
			a.Unfolded(functional, TensorFunctionalDef),
			"K is a field",
			"ν adds on products of nonzero elements and is ultrametric",
			"p is ν on scalars",
			"p adds on products, falls under integral restrictions and is a soft maximum on direct sums")
		isField, valuation := clauses[0], clauses[1]
		ring := field.RingOn.Read(isField)
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		unit := a.TermAs[A]("K.one")
		words := a.Have(
			"T's choices of labels are finitely many, and T vanishes off them",
			"finite(«words») ∧ «support» ⊆ «words»",
			BySets(
				onJ,
				At(site_tensor.WordsOfFormat.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()), F, J, T),
				At(site_tensor.OnOffChoiceZero.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()), F, J, T)))
		finiteSupport := a.Have(
			"so T has finitely many nonzero coefficients",
			"finite(«support»)",
			By(words, finite_set.FiniteSubset))
		someSupport := a.Have(
			"and at least one, T being nonzero",
			"«support» ≠ ∅",
			BySets(nonzero, site_tensor.SiteNonzeroDef))
		largest := a.Have(
			"the values of ν at the nonzero coefficients are "+
				"finitely many, and the largest of them is attained",
			"sup(«values») ∈ «values» ∧ (∀v:real. v ∈ «values» ⇒ v ≤ sup(«values»))",
			By(finiteSupport, someSupport, real_sup_inf.SupFiniteAttained, finite_set.FiniteImageNonempty))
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
				At(site_tensor.OnCoeffIn.Read(ring), J, T, w),
				field.InvIn.Read(isField),
				field.InvEqZeroOn.Read(isField),
				field.MulLeftInverseOn.Read(isField)))
		shift := a.Have(
			"ν vanishes at one, which is its own square, so ν(c) is minus ν at T's coefficient at w",
			"ν(c) + ν(T.coeff(w)) = &0",
			ByArith(
				ring,
				comm_ring.OneIn.Read(ring),
				field.OneNotZeroOn.Read(isField),
				valuation.At(unit, unit),
				valuation.At(c, a.TermAs[A]("T.coeff(w)")),
				top,
				inverse))
		integral := a.Have(
			"every coefficient of c·T is integral",
			"∀y:num → num → num. c * T.coeff(y) ∈ «integral»",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				b.Cases(b.TermAs[Bool]("T.coeff(y) = K.zero"))
				b.When(
					"a zero coefficient stays zero",
					func(d *Argument, zero Fact) {
						d.Show(
							"and zero is integral",
							ByArith(ring, comm_ring.ZeroIn.Read(ring), zero, inverse))
					})
				b.Otherwise(
					"at a nonzero coefficient ν adds, and ν at T's coefficient is at most ν at T's coefficient at w",
					func(d *Argument, coeffNonzero Fact) {
						d.Show(
							"so ν of the product is at most zero",
							ByArith(
								comm_ring.MulIn.Read(ring),
								coeffNonzero,
								valuation.At(c, d.TermAs[A]("T.coeff(y)")),
								shift,
								top,
								inverse,
								onJ,
								At(site_tensor.OnCoeffIn.Read(ring), J, T, y)))
					})
			}))
		onT := a.Unfolded(onJ, site_tensor.SiteTensorOnDef)
		integralOn := a.Have(
			"so c·T is a tensor on J with integral coefficients, zero off T's choices of labels",
			"site_tensor_on(«integers», J, site_tensor_of(T.labels, λy:num → num → num. c * T.coeff(y)))",
			Simp(
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingCarrierDef),
				Fwd(module_record.RingZeroDef),
				Fwd(site_tensor.SiteTensorOnDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)),
			BySets(onT, integral, inverse, comm_ring.MulRightZeroOn.Read(ring)))
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(functional, IntegralElementsSubring, comm_ring.SubringRingOn.Read(ring)))
		origin := a.Have(
			"the origin is a point of the plane",
			"(λk:num. &0) ∈ vec_plane",
			BySets(vec_space.VecDef))
		a.Take(c)
		a.Show(
			"c is a nonzero element of K, c·T is integral, and every placement shifts by ν(c)",
			SplitConjAll(
				Case(
					"c lies in K",
					By(inverse)),
				Case(
					"c is not zero",
					By(inverse)),
				Case(
					"c·T has integral coefficients",
					By(integralOn)),
				Case(
					"at the placement x the functional shifts by ν(c)",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Fun[Nat, Real]]]("x")
						plane := b.Assume()
						S, SDef := b.LetAs[Set[Fun[Nat, Real]]]("S", "insert(λk:num. &0, image(x, J))")
						planeSet := b.TermAs[Set[Fun[Nat, Real]]]("vec_plane")
						legs := b.TermAs[Set[Fun[Nat, Real]]]("image(x, J)")
						legsInPlane := b.Have(
							"the legs sit at points of the plane",
							"image(x, J) ⊆ vec_plane",
							By(plane, At(set_image.ImageSubsetIff, x, J, planeSet)))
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
									"they are points of the plane, and so is the origin",
									By(
										SDef,
										origin,
										legsInPlane,
										At(set_order.InsertSubset, legs, planeSet, b.TermAs[Fun[Nat, Real]]("λk:num. &0")))),
								Case(
									"S holds the origin",
									By(SDef, set_algebra.InsertNotEmpty))))
						G := b.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), T, x)")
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
							"grouping commutes with scaling, c times zero being zero",
							"site_group(field_ring(K), site_tensor_of(T.labels, λy:num → num → num. c * T.coeff(y)), x) = "+
								"site_tensor_of(site_group(field_ring(K), T, x).labels, "+
								"    λz:(num → real) → num → num. c * site_group(field_ring(K), T, x).coeff(z))",
							Simp(
								Fwd(index_placement.SiteGroupDef),
								Fwd(site_tensor.SiteLabelsDef),
								Fwd(site_tensor.SiteCoeffDef)),
							Congr(),
							Funext(),
							StripQuant(),
							By(inverse, comm_ring.MulRightZeroOn.Read(ring)))
						sameGroup := b.Have(
							"grouping reads only the zero, which the integral elements share with K",
							"site_group(«integers», site_tensor_of(T.labels, λy:num → num → num. c * T.coeff(y)), x) = "+
								"site_group(field_ring(K), site_tensor_of(T.labels, λy:num → num → num. c * T.coeff(y)), x)",
							By(index_placement.SiteGroupDef, module_record.RestrictRingDef))
						groupedIntegral := b.Have(
							"so c·T grouped at the sites of its legs is a tensor on S with integral coefficients",
							"site_tensor_on(«integers», "+
								"    S, "+
								"    site_group(field_ring(K), site_tensor_of(T.labels, λy:num → num → num. c * T.coeff(y)), x))",
							By(sameGroup, sites, integralOn, index_placement.GroupOn.Read(integers), site_tensor.OnMono))
						b.Show(
							"the grouped c·T is c times the grouped T, priced at ν(c) more",
							By(
								commute,
								sites,
								inverse,
								grouped,
								groupedIntegral,
								functional,
								At(ScaledTensorValue, K, ν, p, S, G, c)))
					}))))
	}),
})}
