// placed_values.go — the diagonal with q labels on numbered legs, its legs placed in the plane: a
// tensor functional prices it as the diagonal on the sites of its legs.
//
// A tensor functional adds over two tensors on numbered legs set side by side, each block of legs
// placed at its own sites of the plane.
//
// The letter of one leg of a numbered tensor moved by a map onto the letters that reads another leg
// placed at the same site: placed in the plane, the tensor keeps its value.
//
// The legs of a numbered tensor renumbered, each keeping its labels and its site: placed in the
// plane, the tensor keeps its value.

package tensor_functional

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupedDiagonalValue — a tensor functional prices the diagonal with q labels on a finite nonempty
// set J of numbered legs, its legs placed by w in the plane, at the width of the sites of the legs
// times log q. Grouped at its sites, the diagonal and the diagonal on those sites restrict to each
// other over the integral elements (index_placement.GroupDiagonal), so the functional takes one value
// at both (MutualRestrictionValue), and the diagonal on the sites is priced by DiagonalLettersValue.
var GroupedDiagonalValue = groupedDiagonalValueThm{family.Add(registry.ProofEntry{
	Name: "GroupedDiagonalValue",
	Key:  "prop_88444b6379f0e984",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀q:num. " +
			"∀w:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(J)",
			"J ≠ ∅",
			"∀i:num. i ∈ J ⇒ w(i) ∈ vec_plane",
			"0 < q",
		},
		Conclusion: "p(«placedDiagonal») = plane_width(image(w, J)) * log(&q)",
		Abbrev: Abbrev{
			{Name: "placedDiagonal", Text: "site_group(field_ring(K), " +
				"    site_diagonal(field_ring(K), J, number_labels(q)), " +
				"    w)"},
			{Name: "imageDiagonal", Text: "site_diagonal(field_ring(K), image(w, J), number_labels(q))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		q *Expr[Nat],
		w *Arrow2[Nat, Nat, Real],
		functional TensorFunctionalFact[on.K],
		finite, nonempty, plane, positive Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		integers := ultrametric_log_abs.IntegralElementsRing.Read(valuation)
		sites := a.TermAs[Set[Fun[Nat, Real]]]("image(w, J)")
		letters := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)")
		count := site_tensor.NumberLabelsCard.At(q)
		siteSet := a.Have(
			"the legs stand at finitely many sites of the plane, and at one at least",
			"finite(image(w, J)) ∧ image(w, J) ≠ ∅ ∧ image(w, J) ⊆ vec_plane",
			BySets(finite, nonempty, plane, finite_set.FiniteImageNonempty.At(J, w)))
		integral := a.Have(
			"over the integral elements the two diagonals and the grouping are those over K",
			"site_group(«integers», site_diagonal(«integers», J, number_labels(q)), w) = «placedDiagonal» ∧ "+
				"site_diagonal(«integers», image(w, J), number_labels(q)) = «imageDiagonal»",
			By(
				IntegralSiteOperations.At[A, Nat](K, ν),
				IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν),
				At(
					index_placement.SameZeroGroupNonzero,
					a.TermAs[RingOps[A]]("«integers»"),
					a.TermAs[RingOps[A]]("field_ring(K)")),
				module_record.RestrictRingDef))
		restrictions := a.Have(
			"grouped at its sites, the diagonal and the diagonal on the sites restrict to each other",
			"site_restriction(«integers», image(w, J), «placedDiagonal», «imageDiagonal») ∧ "+
				"site_restriction(«integers», image(w, J), «imageDiagonal», «placedDiagonal»)",
			By(finite, integral, count, index_placement.GroupDiagonal.Read(integers).At(J, letters, w)))
		nonzero := a.Have(
			"and the grouped diagonal is nonzero, a nonzero tensor on J grouped",
			"site_nonzero(field_ring(K), «placedDiagonal»)",
			ByArith(
				finite,
				positive,
				count,
				cardinality.CardEqZero.At(letters),
				index_placement.GroupSiteNonzero,
				site_tensor.NumberedDiagonalOn.Read(field.RingOn.Read(isField)),
				site_tensor.DiagonalNonzero,
				field.OneNotZeroOn.Read(isField)))
		a.Show(
			"so it has the value of the diagonal on the sites, the width of the sites times log q",
			ByArith(
				functional,
				positive,
				siteSet,
				nonzero,
				restrictions,
				MutualRestrictionValue.At(
					K,
					ν,
					p,
					sites,
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«placedDiagonal»"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«imageDiagonal»")),
				At(DiagonalLettersValue, K, ν, p, sites, q)))
	}),
})}

// JuxtaposedPlacedValue — a tensor functional takes at two nonzero tensors T and U on numbered legs,
// set side by side with T's legs placed by z and U's after them by w, the sum of its values at T
// placed by z and at U placed by w. On the sites of all the legs and the origin, a finite nonempty
// set of the plane, the side-by-side tensor grouped at its sites and the product of the two grouped
// tensors restrict to each other (simultaneous_restriction.GroupJuxtaposeProduct), so the functional takes
// one value at both, and at the product it adds.
var JuxtaposedPlacedValue = juxtaposedPlacedValueThm{family.Add(registry.ProofEntry{
	Name: "JuxtaposedPlacedValue",
	Key:  "prop_25c5d5f8d243b15",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m n:num. " +
			"∀T U:site_tensor(A, num). " +
			"∀z w:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), {j:num | j < n}, U)",
			"site_nonzero(field_ring(K), U)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"∀j:num. j < n ⇒ w(j) ∈ vec_plane",
		},
		Conclusion: "p(site_group(field_ring(K), site_juxtapose(field_ring(K), m, T, U), «placed»)) = " +
			"p(site_group(field_ring(K), T, z)) + p(site_group(field_ring(K), U, w))",
		Abbrev: Abbrev{
			// T's legs at z, U's legs after them at w.
			{Name: "placed", Text: "λj:num. COND(j < m, z(j), w(j - m))"},
			// The sites of both blocks of legs and the origin.
			{Name: "sites", Text: "image(z, {j:num | j < m}) ∪ image(w, {j:num | j < n}) ∪ {λk:num. &0}"},
			{Name: "grouped", Text: "site_group(field_ring(K), " +
				"    site_juxtapose(field_ring(K), m, T, U), " +
				"    «placed»)"},
			{Name: "paired", Text: "site_product(field_ring(K), " +
				"    site_group(field_ring(K), T, z), " +
				"    site_group(field_ring(K), U, w))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, n *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		z, w *Arrow2[Nat, Nat, Real],
		functional TensorFunctionalFact[on.K],
		onT, nonzeroT, onU, nonzeroU, planeZ, planeW Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		domain := field.FieldIntegralDomain.Read(isField)
		oneIntegral := a.Have(
			"one is integral, ν being the logarithm of an absolute value",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		finiteSites := a.Have(
			"finitely many legs stand at finitely many sites",
			"finite(«sites»)",
			By(
				finite_set.FiniteUnion,
				finite_set.FiniteSing,
				finite_set.FiniteImage,
				num_segment.FiniteBelowStrict))
		planeSites := a.Have(
			"the sites lie in the plane",
			"«sites» ⊆ vec_plane",
			Simp(Fwd(set_order.UnionSubset), Fwd(set_image.ImageSubsetIff)),
			BySets(planeZ, planeW, euclidean.OriginInPlane))
		nonempty := a.Have(
			"the origin is one of them",
			"«sites» ≠ ∅",
			BySets())
		blockSites := a.Have(
			"each block's legs stand at sites",
			"image(z, {j:num | j < m}) ⊆ «sites» ∧ image(w, {j:num | j < n}) ⊆ «sites»",
			BySets())
		placedSites := a.Have(
			"and so does each leg of the two blocks side by side",
			"image(«placed», {j:num | j < m + n}) ⊆ «sites»",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				within := b.Assume()
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"a leg of T stands where z places it",
					func(c *Argument, first Fact) {
						c.Show(
							"a site of T's legs",
							BySets(first))
					})
				b.Otherwise(
					"the leg j stands where w places U's leg j - m",
					func(c *Argument, second Fact) {
						offset := c.Have(
							"j - m is a leg of U",
							"j - m < n",
							ByArith(second, within))
						c.Show(
							"a site of U's legs",
							BySets(second, offset))
					})
			}))
		joined := a.Have(
			"side by side, T and U are a nonzero tensor on the legs below m + n",
			"site_tensor_on(field_ring(K), {j:num | j < m + n}, site_juxtapose(field_ring(K), m, T, U)) ∧ "+
				"site_nonzero(field_ring(K), site_juxtapose(field_ring(K), m, T, U))",
			By(
				tensor_family.SiteJuxtaposeOn.Read(ring),
				tensor_family.SiteJuxtaposeNonzero.Read(domain),
				onT,
				onU,
				nonzeroT,
				nonzeroU))
		grouped := a.Have(
			"grouped at their sites, a nonzero tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», «grouped») ∧ site_nonzero(field_ring(K), «grouped»)",
			By(
				placedSites,
				finiteSites,
				joined,
				index_placement.GroupOn.Read(ring),
				site_tensor.OnMono,
				index_placement.GroupSiteNonzero))
		factors := a.Have(
			"so are T and U, each grouped at its own sites",
			"site_tensor_on(field_ring(K), «sites», site_group(field_ring(K), T, z)) ∧ "+
				"site_nonzero(field_ring(K), site_group(field_ring(K), T, z)) ∧ "+
				"site_tensor_on(field_ring(K), «sites», site_group(field_ring(K), U, w)) ∧ "+
				"site_nonzero(field_ring(K), site_group(field_ring(K), U, w))",
			By(
				blockSites,
				finiteSites,
				onT,
				onU,
				nonzeroT,
				nonzeroU,
				index_placement.GroupOn.Read(ring),
				site_tensor.OnMono,
				index_placement.GroupSiteNonzero))
		paired := a.Have(
			"and their product",
			"site_tensor_on(field_ring(K), «sites», «paired») ∧ site_nonzero(field_ring(K), «paired»)",
			ByStructure(ring, domain, factors))
		sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
		restrictions := a.Have(
			"grouped at their sites, the two side by side and the product of the two restrict to each other",
			"mutual_simultaneous_restriction(K, ν, «sites», {0}, λe:num. «grouped», λe:num. «paired»)",
			By(
				isField,
				oneIntegral,
				finiteSites,
				blockSites,
				onT,
				onU,
				At(
					simultaneous_restriction.GroupJuxtaposeProduct,
					K,
					ν,
					sites,
					a.TermAs[Set[Nat]]("{0}"),
					a.TermAs[Fun[Nat, SiteTensor[A, Nat]]]("λe:num. T"),
					a.TermAs[Fun[Nat, SiteTensor[A, Nat]]]("λe:num. U"),
					z,
					w,
					m,
					n)))
		directions := a.Conjuncts(
			a.Unfolded(restrictions, simultaneous_restriction.MutualSimultaneousRestrictionDef),
			"the two side by side restrict to their product",
			"and the product to the two side by side")
		toProduct, fromProduct := directions[0], directions[1]
		groupedTerm := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«grouped»")
		pairedTerm := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«paired»")
		a.Show(
			"so the functional takes one value at both, and at the product it adds",
			ByArith(
				nonempty,
				planeSites,
				grouped,
				factors,
				paired,
				toProduct,
				fromProduct,
				TensorFunctionalRestriction.Read(functional).At(sites, groupedTerm, pairedTerm),
				TensorFunctionalRestriction.Read(functional).At(sites, pairedTerm, groupedTerm),
				TensorFunctionalProduct.Read(functional).At(
					sites,
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), T, z)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), U, w)"))))
	}),
})}

// LegRelabeledValue — a tensor functional takes one value at two numbered tensors X and Y with the
// same labels, both placed by x in the plane, Y a nonzero tensor on the legs J and X with its
// coefficients in K, when the leg m of Y carries the letters below q and X reads Y's coefficient
// with the letter of m moved by F, which maps the letters below q onto themselves and depends on
// the letter of a leg i placed at the site of m, a letter being the entry 0 of a label, whatever
// labels i carries. Let G choose preimages under F. At the site of m the map moving the letter of m
// sends the labels of Y grouped at its sites onto themselves, G moving them back; at every other
// site it keeps the labels. It carries the grouped Y onto the grouped X coefficient for coefficient,
// so the two have one value (RelabeledValue).
var LegRelabeledValue = legRelabeledValueThm{family.Add(registry.ProofEntry{
	Name: "LegRelabeledValue",
	Key:  "prop_9f3209bd23f2fd67",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀m i q:num. " +
			"∀X Y:site_tensor(A, num). " +
			"∀x:(num → num → real). " +
			"∀F:(num → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, Y)",
			"site_nonzero(field_ring(K), Y)",
			"X.labels = Y.labels",
			"∀y:(num → num → num). X.coeff(y) ∈ K.carrier",
			"∀j:num. j ∈ J ⇒ x(j) ∈ vec_plane",
			"m ∈ J",
			"i ≠ m",
			"x(i) = x(m)",
			"Y.labels(m) = number_labels(q)",
			"∀h c:num. c < q ⇒ F(h, c) < q",
			"∀h e:num. e < q ⇒ ∃c:num. c < q ∧ F(h, c) = e",
			"∀t:(num → num → num). " +
				"    (∀j:num. t(j) ∈ Y.labels(j)) ⇒ " +
				"    Y.coeff(t) = X.coeff(λj:num. λk:num. COND(j = m ∧ k = 0, F(t(i, 0), t(m, 0)), t(j, k)))",
		},
		Conclusion: "p(site_group(field_ring(K), X, x)) = p(site_group(field_ring(K), Y, x))",
		Abbrev: Abbrev{
			// At the site of the leg m, a label w with the letter c of m moved to H(h, c), h the letter
			// of the leg i; at every other site w itself.
			{Name: "relabel", Text: "λH:(num → num → num). λs:(num → real). λw:(num → num). " +
				"    COND(s = x(m), " +
				"        label_pack(λj:num. λk:num. " +
				"                COND(j = m ∧ k = 0, " +
				"                    H(w(num_pair(i, 0)), w(num_pair(m, 0))), " +
				"                    w(num_pair(j, k)))), " +
				"        w)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		m, i, q *Expr[Nat],
		X, Y *Expr[SiteTensor[A, Nat]],
		x *Arrow2[Nat, Nat, Real],
		F *Arrow2[Nat, Nat, Nat],
		functional TensorFunctionalFact[on.K],
		onY, nonzeroY, sameLabels, coefficientsX, plane, mIn, iNotM, sameSite, lettersM, fBelow,
		reaches, matched Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		ring := field.RingOn.Read(ultrametric_log_abs.LogAbsField.Read(valuation))
		G, inverse := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"a map G choosing, for each letter h read beside, a letter below q that F sends to e",
			"∃G:(num → num → num). ∀h e:num. e < q ⇒ G(h, e) < q ∧ F(h, G(h, e)) = e",
			By(reaches))
		finiteLegs := a.Have(
			"Y is a tensor on finitely many legs",
			"finite(J)",
			By(onY, site_tensor.OnFinite))
		finiteSites := a.Have(
			"which stand at finitely many sites",
			"finite(image(x, J))",
			By(finiteLegs, finite_set.FiniteImage))
		nonempty := a.Have(
			"and at one at least, the site of m",
			"image(x, J) ≠ ∅",
			Simp(Fwd(set_image.ImageEqEmpty)),
			BySets(mIn))
		inPlane := a.Have(
			"all of them in the plane",
			"image(x, J) ⊆ vec_plane",
			Simp(Fwd(set_image.ImageSubsetIff)),
			By(plane))
		groupedY := a.Have(
			"grouped at their sites, Y is a nonzero tensor on the sites",
			"site_tensor_on(field_ring(K), image(x, J), site_group(field_ring(K), Y, x)) ∧ "+
				"site_nonzero(field_ring(K), site_group(field_ring(K), Y, x))",
			By(onY, nonzeroY, index_placement.GroupOn.Read(ring), index_placement.GroupSiteNonzero))
		labelsX := a.Have(
			"X has Y's labels: finitely many at each leg, and the empty label alone off J",
			"∀j:num. finite(X.labels(j)) ∧ (j ∉ J ⇒ X.labels(j) = {λk:num. 0})",
			By(sameLabels, onY, site_tensor.OnLabelsFinite, site_tensor.OnOutside))
		coefficientsGroupedX := a.Have(
			"grouped, X keeps its coefficients in K",
			Statement{
				Binders: "∀w:((num → real) → num → num).",
				Hypotheses: []string{
					"∀s:(num → real). w(s) ∈ site_group(field_ring(K), X, x).labels(s)",
				},
				Conclusion: "site_group(field_ring(K), X, x).coeff(w) ∈ field_ring(K).carrier",
			},
			By(
				coefficientsX,
				index_placement.GroupLabelCoefficient,
				field.FieldRingDef,
				module_record.RingCarrierDef))
		groupedX := a.Have(
			"so grouped at the sites X is a tensor on them",
			"site_tensor_on(field_ring(K), image(x, J), site_group(field_ring(K), X, x))",
			By(
				labelsX,
				finiteSites,
				coefficientsGroupedX,
				finiteLegs,
				set_order.SubsetRefl,
				At(
					Read(index_placement.GroupOnWords, ring),
					J,
					a.TermAs[Set[Fun[Nat, Real]]]("image(x, J)"),
					X,
					x)))
		groupLabels := a.Have(
			"the grouped X and Y have the same labels, as X and Y do",
			"site_group(field_ring(K), X, x).labels = site_group(field_ring(K), Y, x).labels",
			Simp(Fwd(index_placement.SiteGroupDef), Fwd(site_tensor.SiteLabelsDef)),
			sameLabels.Rw(),
			Basic())
		into := a.Have(
			"moving the letter of m by a map that keeps the "+
				"letters below q sends a label of the grouped Y to one",
			Statement{
				Binders: "∀H:(num → num → num). ∀s:(num → real). ∀w:(num → num).",
				Hypotheses: []string{
					"∀h c:num. c < q ⇒ H(h, c) < q",
					"w ∈ site_group(field_ring(K), Y, x).labels(s)",
				},
				Conclusion: "«relabel»(H, s, w) ∈ site_group(field_ring(K), Y, x).labels(s)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("H")
				s := b.FixAs[Fun[Nat, Real]]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				assumed := b.Conjuncts(
					b.Assume(),
					"H keeps the letters below q",
					"w is a label of the grouped Y at s")
				keeps, label := assumed[0], assumed[1]
				b.Cases(b.TermAs[Bool]("s = x(m)"))
				b.When(
					"at the site of m the label is the pack of a choice of Y's labels, the letter of m moved",
					func(c *Argument, atM Fact) {
						_, packed := c.Obtain(
							"w is the pack of a choice y of Y's labels on the legs placed at s",
							"∃y:(num → num → num). "+
								"    y ∈ indexed_functions({j:num | x(j) = s}, λj:num. λk:num. 0, Y.labels) ∧ w = label_pack(y)",
							By(label, index_placement.SiteGroupLabel),
							Named("y"))
						parts := c.Conjuncts(
							packed,
							"y is a choice of Y's labels at s",
							"w is its pack")
						letterM := c.Have(
							"the leg m stands at s, so y carries a letter below q at m",
							"y(m) ∈ number_labels(q)",
							ByIndex(Normalized, lettersM, atM, parts[0]))
						_, letter := c.Obtain(
							"the letter c of m",
							"∃c:num. c < q ∧ y(m) = number_label(c)",
							BySets(letterM),
							Named("c"))
						first := c.Have(
							"the label of c reads c at the index 0",
							"y(m, 0) = c",
							By(letter, site_tensor.NumberLabelDef))
						moved := c.Have(
							"moving the letter of m in the pack moves it in y",
							"«relabel»(H, s, w) = label_pack(λj:num. λk:num. COND(j = m ∧ k = 0, H(y(i, 0), c), y(j, k)))",
							parts[1].Rw(),
							Simp(Fwd(index_placement.LabelPackEval)),
							atM.Rw(),
							first.Rw(),
							Basic())
						relettered := c.Have(
							"which gives m the label of the letter H(y(i, 0), c)",
							"(λj:num. λk:num. COND(j = m ∧ k = 0, H(y(i, 0), c), y(j, k))) = "+
								"(λj:num. COND(j = m, number_label(H(y(i, 0), c)), y(j)))",
							Funext(),
							By(letter, site_tensor.NumberLabelDef))
						choice := c.Have(
							"a letter below q, so the moved y is still a choice of Y's labels at s",
							"(λj:num. COND(j = m, number_label(H(y(i, 0), c)), y(j))) ∈ "+
								"indexed_functions({j:num | x(j) = s}, λj:num. λk:num. 0, Y.labels)",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							parts[0].Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(keeps.At(c.TermAs[Nat]("y(i, 0)"), c.TermAs[Nat]("c")), lettersM, atM, letter, parts[0]))
						c.Show(
							"whose pack is a label of the grouped Y at s",
							By(
								moved,
								relettered,
								choice,
								At(
									index_placement.SiteGroupLabelPack,
									c.TermAs[RingOps[A]]("field_ring(K)"),
									Y,
									x,
									s,
									c.TermAs[Op[Nat]]("λj:num. COND(j = m, number_label(H(y(i, 0), c)), y(j))"))))
					})
				b.Otherwise(
					"at any other site the label is kept",
					func(c *Argument, elsewhere Fact) {
						c.Show(
							"w itself",
							By(elsewhere, label))
					})
			}))
		undone := a.Have(
			"F moves back the letter G moved, at each label of the grouped Y",
			Statement{
				Binders: "∀s:(num → real). ∀w:(num → num).",
				Hypotheses: []string{
					"w ∈ site_group(field_ring(K), Y, x).labels(s)",
				},
				Conclusion: "«relabel»(F, s, «relabel»(G, s, w)) = w",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("s")
				b.FixAs[Fun[Nat, Nat]]("w")
				label := b.Assume()
				b.Cases(b.TermAs[Bool]("s = x(m)"))
				b.When(
					"at the site of m, F undoes G on the letter of m, the letter of i being kept",
					func(c *Argument, atM Fact) {
						_, packed := c.Obtain(
							"w is the pack of a choice y of Y's labels on the legs placed at s",
							"∃y:(num → num → num). "+
								"    y ∈ indexed_functions({j:num | x(j) = s}, λj:num. λk:num. 0, Y.labels) ∧ w = label_pack(y)",
							By(label, index_placement.SiteGroupLabel),
							Named("y"))
						parts := c.Conjuncts(
							packed,
							"y is a choice of Y's labels at s",
							"w is its pack")
						letterM := c.Have(
							"the leg m stands at s, so y carries a letter below q at m",
							"y(m) ∈ number_labels(q)",
							ByIndex(Normalized, lettersM, atM, parts[0]))
						below := c.Have(
							"the letter of m is below q",
							"y(m, 0) < q",
							By(letterM, site_tensor.NumberLabelsDef, site_tensor.NumberLabelDef))
						c.Show(
							"so the label comes back to the pack of y",
							parts[1].Rw(),
							Simp(Fwd(index_placement.LabelPackEval)),
							Congr(),
							Funext(),
							By(iNotM, below, inverse.At(c.TermAs[Nat]("y(i, 0)"), c.TermAs[Nat]("y(m, 0)"))))
					})
				b.Otherwise(
					"at any other site both maps keep the label",
					func(c *Argument, elsewhere Fact) {
						c.Show(
							"w itself",
							By(elsewhere))
					})
			}))
		onto := a.Have(
			"so every label of the grouped Y is reached, from the label G moves it to",
			Statement{
				Binders: "∀s:(num → real). ∀w:(num → num).",
				Hypotheses: []string{
					"w ∈ site_group(field_ring(K), Y, x).labels(s)",
				},
				Conclusion: "∃u:(num → num). " +
					"    u ∈ site_group(field_ring(K), Y, x).labels(s) ∧ «relabel»(F, s, u) = w",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				w := b.FixAs[Fun[Nat, Nat]]("w")
				label := b.Assume()
				b.Take(b.TermAs[Fun[Nat, Nat]]("«relabel»(G, s, w)"))
				b.Show(
					"G keeps the letters below q",
					By(label, inverse, into.At(G, s, w), undone.At(s, w)))
			}))
		labelsCarried := a.Have(
			"moving the letter of m by F sends the labels of the grouped Y onto those of the grouped X",
			"(∀s:(num → real). ∀w:(num → num). "+
				"    w ∈ site_group(field_ring(K), Y, x).labels(s) ⇒ "+
				"    «relabel»(F, s, w) ∈ site_group(field_ring(K), X, x).labels(s)) ∧ "+
				"(∀s:(num → real). ∀w:(num → num). "+
				"    w ∈ site_group(field_ring(K), X, x).labels(s) ⇒ "+
				"    ∃u:(num → num). u ∈ site_group(field_ring(K), Y, x).labels(s) ∧ «relabel»(F, s, u) = w)",
			groupLabels.Rw(),
			By(fBelow, into.At(F), onto))
		coefficients := a.Have(
			"and the coefficient of the grouped Y at a choice of "+
				"its labels is the grouped X's at the choice moved by F",
			Statement{
				Binders: "∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"∀s:(num → real). y(s) ∈ site_group(field_ring(K), Y, x).labels(s)",
				},
				Conclusion: "site_group(field_ring(K), Y, x).coeff(y) = " +
					"site_group(field_ring(K), X, x).coeff(λs:(num → real). «relabel»(F, s, y(s)))",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
				choice := b.Assume()
				moved := b.Have(
					"moved by F, y is a choice of labels of the grouped X",
					"∀s:(num → real). «relabel»(F, s, y(s)) ∈ site_group(field_ring(K), X, x).labels(s)",
					groupLabels.Rw(),
					Derive(func(c *Argument) {
						s := c.FixAs[Fun[Nat, Real]]("s")
						c.Show(
							"F keeps the letters below q",
							By(fBelow, choice.At(s), into.At(F, s, c.TermAs[Fun[Nat, Nat]]("y(s)"))))
					}))
				components := b.Have(
					"each leg reads in y a label of Y at its site",
					"∀j:num. (λk:num. y(x(j), num_pair(j, k))) ∈ Y.labels(j)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						_, packed := c.Obtain(
							"y at the site of j is the pack of a choice u of Y's labels on the legs placed there",
							"∃u:(num → num → num). "+
								"    u ∈ indexed_functions({l:num | x(l) = x(j)}, λl:num. λk:num. 0, Y.labels) ∧ "+
								"    y(x(j)) = label_pack(u)",
							By(choice.At(c.TermAs[Fun[Nat, Real]]("x(j)")), index_placement.SiteGroupLabel),
							Named("u"))
						parts := c.Conjuncts(
							packed,
							"u is a choice of Y's labels there",
							"y(x(j)) is its pack")
						c.Show(
							"whose component at j is u(j), a label of Y at j",
							parts[1].Rw(),
							Simp(Fwd(index_placement.LabelPackEval)),
							By(parts[0], indexed_functions.IndexedFunctionsCoordinate))
					}))
				pointwise := b.Have(
					"read at the legs, the moved choice is y with the letter of m moved, i and m sharing a site",
					"(λj:num. λk:num. «relabel»(F, x(j), y(x(j)), num_pair(j, k))) = "+
						"(λj:num. λk:num. "+
						"    COND(j = m ∧ k = 0, "+
						"        F(y(x(i), num_pair(i, 0)), y(x(m), num_pair(m, 0))), "+
						"        y(x(j), num_pair(j, k))))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.FixAs[Nat]("k")
						c.Cases(c.TermAs[Bool]("x(j) = x(m)"))
						c.When(
							"a leg at the site of m reads the pack with the letter of m moved",
							func(d *Argument, atM Fact) {
								d.Show(
									"its component",
									By(sameSite, atM, index_placement.LabelPackEval))
							})
						c.Otherwise(
							"a leg at another site is not m, and reads y",
							func(d *Argument, elsewhere Fact) {
								d.Show(
									"its component",
									By(elsewhere))
							})
					}))
				b.Show(
					"so the coefficients agree, as X reads Y's",
					By(
						choice,
						moved,
						components,
						pointwise,
						matched.At(b.TermAs[Op[Nat]]("λj:num. λk:num. y(x(j), num_pair(j, k))")),
						At(index_placement.GroupLabelCoefficient, b.TermAs[RingOps[A]]("field_ring(K)"), Y, x, y),
						At(
							index_placement.GroupLabelCoefficient,
							b.TermAs[RingOps[A]]("field_ring(K)"),
							X,
							x,
							b.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). «relabel»(F, s, y(s))"))))
			}))
		relabels := a.Have(
			"so moving the letter of m by F relabels the grouped Y onto the grouped X",
			"site_relabeling(«relabel»(F), site_group(field_ring(K), Y, x), site_group(field_ring(K), X, x))",
			Simp(Fwd(site_tensor.SiteRelabelingDef)),
			By(labelsCarried, coefficients))
		a.Show(
			"so the grouped X and Y have one value",
			By(
				functional,
				nonempty,
				inPlane,
				groupedY,
				groupedX,
				relabels,
				At(
					RelabeledValue,
					K,
					ν,
					p,
					a.TermAs[Set[Fun[Nat, Real]]]("image(x, J)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), Y, x)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), X, x)"),
					a.TermAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]]("«relabel»(F)"))))
	}),
})}

// PermutedLegsValue — let U be the nonzero tensor T on m > 0 numbered legs with its legs renumbered by
// a bijection σ of the legs below m, ρ its inverse: the leg j of U carries the labels of the leg σ(j)
// of T and stands at its site, and U reads T's coefficient at the choice that gives σ(j) the label of
// j. Grouped at their sites, U and T have one value. At each site the legs standing there are T's
// legs placed there, renumbered, so giving each leg j the label of σ(j) sends the labels of the
// grouped T onto those of the grouped U, ρ coming back, and carries the grouped T onto the grouped U
// coefficient for coefficient (RelabeledValue).
var PermutedLegsValue = permutedLegsValueThm{family.Add(registry.ProofEntry{
	Name: "PermutedLegsValue",
	Key:  "prop_777eaefeb642c7f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m:num. " +
			"∀T U:site_tensor(A, num). " +
			"∀z w:(num → num → real). " +
			"∀σ ρ:(num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"0 < m",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, U)",
			"∀j:num. j < m ⇒ σ(j) < m ∧ ρ(j) < m ∧ ρ(σ(j)) = j ∧ σ(ρ(j)) = j",
			"∀j:num. j < m ⇒ U.labels(j) = T.labels(σ(j))",
			"∀y:(num → num → num). " +
				"    (∀j:num. y(j) ∈ U.labels(j)) ⇒ U.coeff(y) = T.coeff(λi:num. COND(i < m, y(ρ(i)), λk:num. 0))",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane ∧ w(j) = z(σ(j))",
		},
		Conclusion: "p(site_group(field_ring(K), U, w)) = p(site_group(field_ring(K), T, z))",
		Abbrev: Abbrev{
			// At the site s, a label v of the grouped T with the label of each leg σ(j) placed there
			// given to the leg j.
			{Name: "move", Text: "λs:(num → real). λv:(num → num). " +
				"    label_pack(λj:num. λk:num. COND(w(j) = s ∧ j < m, v(num_pair(σ(j), k)), 0))"},
			// The sites of the legs.
			{Name: "sites", Text: "image(z, {j:num | j < m})"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m *Expr[Nat],
		T, U *Expr[SiteTensor[A, Nat]],
		z, w *Arrow2[Nat, Nat, Real],
		σ, ρ *Arrow[Nat, Nat],
		functional TensorFunctionalFact[on.K],
		positive, onT, nonzeroT, onU, bijection, labelsU, coefficientsU, placed Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		ring := field.RingOn.Read(ultrametric_log_abs.LogAbsField.Read(valuation))
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		finiteSites := a.Have(
			"the legs below m stand at finitely many sites",
			"finite(«sites»)",
			By(finite_set.FiniteImage, num_segment.FiniteBelowStrict))
		nonempty := a.Have(
			"and at one at least, the site of the leg 0",
			"«sites» ≠ ∅",
			Simp(Fwd(set_image.ImageEqEmpty)),
			BySets(positive))
		inPlane := a.Have(
			"all of them in the plane",
			"«sites» ⊆ vec_plane",
			Simp(Fwd(set_image.ImageSubsetIff)),
			By(placed))
		groupedT := a.Have(
			"grouped at its sites, T is a nonzero tensor on them",
			"site_tensor_on(field_ring(K), «sites», site_group(field_ring(K), T, z)) ∧ "+
				"site_nonzero(field_ring(K), site_group(field_ring(K), T, z))",
			By(onT, nonzeroT, index_placement.GroupOn.Read(ring), index_placement.GroupSiteNonzero))
		sameSites := a.Have(
			"the legs of U stand at sites of T's legs",
			"image(w, {j:num | j < m}) ⊆ «sites»",
			BySets(placed, bijection))
		groupedU := a.Have(
			"grouped at its sites, U is a tensor on T's sites",
			"site_tensor_on(field_ring(K), «sites», site_group(field_ring(K), U, w))",
			By(onU, sameSites, finiteSites, index_placement.GroupOn.Read(ring), site_tensor.OnMono))
		outsideT := a.Have(
			"past m, T has the one label λk. 0",
			"∀i:num. ¬(i < m) ⇒ T.labels(i) = {λk:num. 0}",
			By(onT, site_tensor.OnOutside))
		outsideU := a.Have(
			"and so has U",
			"∀j:num. ¬(j < m) ⇒ U.labels(j) = {λk:num. 0}",
			By(onU, site_tensor.OnOutside))

		into := a.Have(
			"renumbering the legs placed at a site sends a label of the grouped T to one of the grouped U",
			Statement{
				Binders:    "∀s:(num → real). ∀v:(num → num).",
				Hypotheses: []string{"v ∈ site_group(field_ring(K), T, z).labels(s)"},
				Conclusion: "«move»(s, v) ∈ site_group(field_ring(K), U, w).labels(s)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				b.FixAs[Fun[Nat, Nat]]("v")
				label := b.Assume()
				_, packed := b.ObtainAs[Fun2[Nat, Nat, Nat]](
					"v is the pack of a choice y of T's labels on the legs placed at s",
					"∃y:(num → num → num). "+
						"    y ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, T.labels) ∧ v = label_pack(y)",
					By(label, index_placement.SiteGroupLabel))
				parts := b.Conjuncts(
					packed,
					"y is a choice of T's labels at s",
					"v is its pack")
				yChoice, vPack := parts[0], parts[1]
				moved := b.Have(
					"renumbered, the pack of y gives each leg j at s the label y gives σ(j)",
					"«move»(s, v) = label_pack(λj:num. COND(w(j) = s ∧ j < m, y(σ(j)), λk:num. 0))",
					vPack.Rw(),
					Simp(Fwd(index_placement.LabelPackEval)),
					Congr(),
					Basic())
				onSite := b.Have(
					"a leg j below m placed at s carries the label of σ(j), which stands at s",
					"∀j:num. w(j) = s ∧ j < m ⇒ y(σ(j)) ∈ U.labels(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						given := c.Conjuncts(
							c.Assume(),
							"j stands at s",
							"j is a leg")
						jAtS, jLeg := given[0], given[1]
						c.Show(
							"y gives σ(j) a label of T there, which U's leg j carries",
							By(jAtS, jLeg, placed.At(j), labelsU.At(j), yChoice, indexed_functions.IndexedFunctionsCoordinate))
					}))
				choice := b.Have(
					"so the renumbered y is a choice of U's labels at s",
					"(λj:num. COND(w(j) = s ∧ j < m, y(σ(j)), λk:num. 0)) ∈ "+
						"indexed_functions({j:num | w(j) = s}, λj:num. λk:num. 0, U.labels)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(onSite, outsideU))
				b.Show(
					"whose pack is a label of the grouped U at s",
					By(
						moved,
						choice,
						At(
							index_placement.SiteGroupLabelPack,
							fieldRing,
							U,
							w,
							s,
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(w(j) = s ∧ j < m, y(σ(j)), λk:num. 0)"))))
			}))

		onto := a.Have(
			"every label of the grouped U is reached, from the label of T it renumbers back to",
			Statement{
				Binders:    "∀s:(num → real). ∀v:(num → num).",
				Hypotheses: []string{"v ∈ site_group(field_ring(K), U, w).labels(s)"},
				Conclusion: "∃u:(num → num). u ∈ site_group(field_ring(K), T, z).labels(s) ∧ «move»(s, u) = v",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				b.FixAs[Fun[Nat, Nat]]("v")
				label := b.Assume()
				_, packed := b.ObtainAs[Fun2[Nat, Nat, Nat]](
					"v is the pack of a choice y of U's labels on the legs placed at s",
					"∃y:(num → num → num). "+
						"    y ∈ indexed_functions({j:num | w(j) = s}, λj:num. λk:num. 0, U.labels) ∧ v = label_pack(y)",
					By(label, index_placement.SiteGroupLabel))
				parts := b.Conjuncts(
					packed,
					"y is a choice of U's labels at s",
					"v is its pack")
				yChoice, vPack := parts[0], parts[1]
				back := b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(z(i) = s ∧ i < m, y(ρ(i)), λk:num. 0)")
				onSite := b.Have(
					"a leg i below m placed at s takes the label of ρ(i), which stands at s",
					"∀i:num. z(i) = s ∧ i < m ⇒ y(ρ(i)) ∈ T.labels(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						given := c.Conjuncts(
							c.Assume(),
							"i stands at s",
							"i is a leg")
						iAtS, iLeg := given[0], given[1]
						c.Show(
							"y gives ρ(i) a label of U there, which T's leg i carries",
							By(
								iAtS,
								iLeg,
								bijection.At(i),
								placed.At(c.TermAs[Nat]("ρ(i)")),
								labelsU.At(c.TermAs[Nat]("ρ(i)")),
								yChoice,
								indexed_functions.IndexedFunctionsCoordinate))
					}))
				backChoice := b.Have(
					"so y renumbered back is a choice of T's labels at s",
					"(λi:num. COND(z(i) = s ∧ i < m, y(ρ(i)), λk:num. 0)) ∈ "+
						"indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, T.labels)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(onSite, outsideT))
				offSite := b.Have(
					"y carries λk. 0 at a leg off s, and at a leg past m",
					"∀j:num. ¬(w(j) = s ∧ j < m) ⇒ y(j) = (λk:num. 0)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						notBoth := c.Assume()
						c.Cases(c.TermAs[Bool]("w(j) = s"))
						c.When(
							"a leg at s is past m, where U's one label is λk. 0",
							func(d *Argument, atS Fact) {
								past := d.Have(
									"j is past m",
									"¬(j < m)",
									By(Normalized, notBoth, atS))
								member := d.Have(
									"y gives j a label of U",
									"y(j) ∈ U.labels(j)",
									By(atS, yChoice, indexed_functions.IndexedFunctionsCoordinate))
								d.Show(
									"λk. 0",
									BySets(past, outsideU.At(j), member))
							})
						c.Otherwise(
							"off s a choice is λk. 0",
							func(d *Argument, offS Fact) {
								outside := d.Have(
									"j is not among the legs placed at s",
									"j ∉ {j:num | w(j) = s}",
									BySets(offS))
								d.Show(
									"λk. 0",
									BySets(IndexLaws(yChoice, outside)))
							})
					}))
				pointwise := b.Have(
					"a leg j at s below m gets back the label y gives it, σ(j) "+
						"standing at s and ρ(σ(j)) being j, and any other leg carries λk. 0",
					"∀j k:num. "+
						"    COND(w(j) = s ∧ j < m, COND(z(σ(j)) = s ∧ σ(j) < m, y(ρ(σ(j))), λk:num. 0, k), 0) = y(j, k)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.FixAs[Nat]("k")
						c.Cases(c.TermAs[Bool]("w(j) = s ∧ j < m"))
						c.When(
							"a leg at s below m",
							func(d *Argument, both Fact) {
								d.Show(
									"gets its own label back",
									By(Normalized, both, placed.At(j), bijection.At(j)))
							})
						c.Otherwise(
							"any other leg",
							func(d *Argument, notBoth Fact) {
								d.Show(
									"carries λk. 0 in y",
									By(notBoth, offSite.At(j)))
							})
					}))
				returned := b.Have(
					"renumbered again, the pack of y renumbered back is v",
					"«move»(s, label_pack(λi:num. COND(z(i) = s ∧ i < m, y(ρ(i)), λk:num. 0))) = v",
					vPack.Rw(),
					Simp(Fwd(index_placement.LabelPackEval)),
					Congr(),
					By(pointwise))
				b.Take(b.TermAs[Fun[Nat, Nat]]("label_pack(λi:num. COND(z(i) = s ∧ i < m, y(ρ(i)), λk:num. 0))"))
				b.Show(
					"whose pack is a label of the grouped T at s",
					By(returned, backChoice, At(index_placement.SiteGroupLabelPack, fieldRing, T, z, s, back)))
			}))

		coefficients := a.Have(
			"and the coefficient of the grouped T at a choice of "+
				"its labels is the grouped U's at the choice renumbered",
			Statement{
				Binders: "∀Y:((num → real) → num → num).",
				Hypotheses: []string{
					"∀s:(num → real). Y(s) ∈ site_group(field_ring(K), T, z).labels(s)",
				},
				Conclusion: "site_group(field_ring(K), T, z).coeff(Y) = " +
					"site_group(field_ring(K), U, w).coeff(λs:(num → real). «move»(s, Y(s)))",
			},
			Derive(func(b *Argument) {
				Y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("Y")
				choice := b.Assume()
				moved := b.Have(
					"renumbered, Y is a choice of labels of the grouped U",
					"∀s:(num → real). «move»(s, Y(s)) ∈ site_group(field_ring(K), U, w).labels(s)",
					Derive(func(c *Argument) {
						s := c.FixAs[Fun[Nat, Real]]("s")
						c.Show(
							"a label renumbered",
							By(choice.At(s), into.At(s, c.TermAs[Fun[Nat, Nat]]("Y(s)"))))
					}))
				components := b.Have(
					"each leg reads in Y a label of T at its site",
					"∀i:num. (λk:num. Y(z(i), num_pair(i, k))) ∈ T.labels(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						_, packed := c.Obtain(
							"Y at the site of i is the pack of a choice u of T's labels on the legs placed there",
							"∃u:(num → num → num). "+
								"    u ∈ indexed_functions({l:num | z(l) = z(i)}, λl:num. λk:num. 0, T.labels) ∧ "+
								"    Y(z(i)) = label_pack(u)",
							By(choice.At(c.TermAs[Fun[Nat, Real]]("z(i)")), index_placement.SiteGroupLabel),
							Named("u"))
						parts := c.Conjuncts(
							packed,
							"u is a choice of T's labels there",
							"Y(z(i)) is its pack")
						uChoice, packIs := parts[0], parts[1]
						c.Show(
							"whose component at i is u(i), a label of T at i",
							packIs.Rw(),
							Simp(Fwd(index_placement.LabelPackEval)),
							By(uChoice, indexed_functions.IndexedFunctionsCoordinate))
					}))
				movedComponents := b.Have(
					"the renumbered choice gives a leg j below m the component of Y at σ(j), which stands at j's site",
					"∀j k:num. «move»(w(j), Y(w(j)), num_pair(j, k)) = COND(j < m, Y(z(σ(j)), num_pair(σ(j), k)), 0)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.FixAs[Nat]("k")
						c.Do(Simp(Fwd(index_placement.LabelPackEval)))
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"a leg below m",
							func(d *Argument, below Fact) {
								d.Show(
									"reads Y at the site of σ(j)",
									By(Normalized, below, placed.At(j)))
							})
						c.Otherwise(
							"past m",
							func(d *Argument, past Fact) {
								d.Show(
									"reads 0",
									By(past))
							})
					}))
				readU := b.Have(
					"the grouped U reads U at the components of the renumbered choice",
					"site_group(field_ring(K), U, w).coeff(λs:(num → real). «move»(s, Y(s))) = "+
						"U.coeff(λj:num. λk:num. COND(j < m, Y(z(σ(j)), num_pair(σ(j), k)), 0))",
					By(
						moved,
						movedComponents,
						At(
							index_placement.GroupLabelCoefficient,
							fieldRing,
							U,
							w,
							b.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). «move»(s, Y(s))"))))
				renumbered := b.TermAs[Fun2[Nat, Nat, Nat]](
					"λj:num. λk:num. COND(j < m, Y(z(σ(j)), num_pair(σ(j), k)), 0)")
				labelled := b.Have(
					"which gives each leg j a label of U",
					"∀j:num. (λk:num. COND(j < m, Y(z(σ(j)), num_pair(σ(j), k)), 0)) ∈ U.labels(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("j < m"))
						c.When(
							"a leg below m reads the component of σ(j), a label of T at σ(j)",
							func(d *Argument, below Fact) {
								d.Show(
									"which U's leg j carries",
									By(below, labelsU.At(j), components.At(d.TermAs[Nat]("σ(j)"))))
							})
						c.Otherwise(
							"past m the label is λk. 0, U's one label there",
							func(d *Argument, past Fact) {
								d.Show(
									"λk. 0",
									BySets(past, outsideU.At(j)))
							})
					}))
				backAgain := b.Have(
					"read back through ρ, the components are Y's components at T's legs",
					"(λi:num. "+
						"    COND(i < m, "+
						"        (λj:num. λk:num. COND(j < m, Y(z(σ(j)), num_pair(σ(j), k)), 0))(ρ(i)), "+
						"        λk:num. 0)) = "+
						"(λi:num. λk:num. Y(z(i), num_pair(i, k)))",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < m"))
						c.When(
							"a leg below m: σ(ρ(i)) = i",
							func(d *Argument, below Fact) {
								d.Show(
									"its component",
									By(Normalized, below, bijection.At(i)))
							})
						c.Otherwise(
							"past m the component is a label of T there, λk. 0",
							func(d *Argument, past Fact) {
								zero := d.Have(
									"Y's component at i is a label of T at i, its one label λk. 0",
									"(λk:num. Y(z(i), num_pair(i, k))) = (λk:num. 0)",
									BySets(past, outsideT.At(i), components.At(i)))
								d.Show(
									"λk. 0",
									By(Normalized, past, zero))
							})
					}))
				b.Show(
					"so the coefficients agree, as U reads T's",
					By(
						choice,
						readU,
						labelled,
						backAgain,
						coefficientsU.At(renumbered),
						At(index_placement.GroupLabelCoefficient, fieldRing, T, z, Y)))
			}))

		relabels := a.Have(
			"so renumbering the legs at each site relabels the grouped T onto the grouped U",
			"site_relabeling(«move», site_group(field_ring(K), T, z), site_group(field_ring(K), U, w))",
			Simp(Fwd(site_tensor.SiteRelabelingDef)),
			By(into, onto, coefficients))
		a.Show(
			"so the grouped U and T have one value",
			By(
				functional,
				nonempty,
				inPlane,
				groupedT,
				groupedU,
				relabels,
				At(
					RelabeledValue,
					K,
					ν,
					p,
					a.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), T, z)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), U, w)"),
					a.TermAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Nat, Nat]]("«move»"))))
	}),
})}
