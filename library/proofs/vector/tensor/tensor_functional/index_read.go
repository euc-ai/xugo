// index_read.go — an index whose label is read off the labels placed at its own site does not raise
// the functional, whatever labels it carries beside the one it reads.
//
// An index that copies another adds nothing to the functional: summing the copy out does not raise
// it, and a copy placed at the site of the index it copies leaves it unchanged.
//
// An index that copies another, placed at the site of the index it copies, does not raise the
// functional, whatever labels it carries beside the copies.

package tensor_functional

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// copyFacts names the clauses of index_copy(field_ring(K), J, U, V, m, l), the index m of V
// copying the index l of U.
type copyFacts struct {
	mIn       Fact // m is an index of J
	lIn       Fact // and so is l
	distinct  Fact // l is not m
	emptyAtM  Fact // U has the empty label alone at m
	labelsAtM Fact // V has l's labels at m
	labelsOff Fact // and U's labels at every other index
	copied    Fact // V reads U with m's label dropped where m and l agree, and zero elsewhere
}

// copyClauses reads an index copy over the field ring of K apart.
func copyClauses(a *Argument, indexCopy Fact) copyFacts {
	c := a.Conjuncts(
		a.Unfolded(indexCopy, site_tensor.IndexCopyDef),
		"m is an index of J",
		"and so is l",
		"l is not m",
		"U has the empty label alone at m",
		"V has l's labels at m",
		"and U's labels at every other index",
		"V reads U's coefficient, the label at m dropped, "+
			"where the labels at m and l agree, and zero elsewhere")
	return copyFacts{
		mIn:       c[0],
		lIn:       c[1],
		distinct:  c[2],
		emptyAtM:  c[3],
		labelsAtM: c[4],
		labelsOff: c[5],
		copied:    c[6],
	}
}

// ReadIndexAtSiteBound — let the index m of a tensor V on numbered indices carry a label H read off
// the labels of a nonzero tensor U at the other indices placed at m's site, U having the one label
// λk. 0 at m and V U's labels off m: V reads U's coefficient where the label at m is H's, with the
// label at m dropped, and zero where it is not. Placed with m at that site, V is at most U under the
// functional. V is not zero where a nonzero choice of U has H's label written onto m. One integral map
// at the site of m writes that label onto m and takes U to V: a gate at the site of each index g of J
// passes the labels of U to V where g's label in V is U's at g, or H's for g = m, and the gates pass
// exactly the choice of U that is V's with the label at m dropped, when V's label at m is H's, and
// none otherwise (index_placement.NetworkRestriction). A scalar c that makes U integral
// (IntegralScaling) makes V integral, and the functional does not increase under an integral
// restriction between a common multiple (CommonMultipleRestrictionBound).
var ReadIndexAtSiteBound = readIndexAtSiteBoundThm{family.Add(registry.ProofEntry{
	Name: "ReadIndexAtSiteBound",
	Key:  "prop_376db5295c8a6013",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀U V:site_tensor(A, num). " +
			"∀m:num. " +
			"∀H:((num → num → num) → num → num). " +
			"∀x:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, U)",
			"site_tensor_on(field_ring(K), J, V)",
			"site_nonzero(field_ring(K), U)",
			"m ∈ J",
			"U.labels(m) = {λk:num. 0}",
			"∀j:num. j ≠ m ⇒ V.labels(j) = U.labels(j)",
			"∀w:(num → num → num). " +
				"    V.coeff(w) = COND(w(m) = H(w), U.coeff(λj:num. COND(j = m, λk:num. 0, w(j))), K.zero)",
			"∀w w':(num → num → num). (∀i:num. i ≠ m ∧ x(i) = x(m) ⇒ w(i) = w'(i)) ⇒ H(w) = H(w')",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane",
		},
		Conclusion: "p(site_group(field_ring(K), V, x)) ≤ p(site_group(field_ring(K), U, x))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		U, V *Expr[SiteTensor[A, Nat]],
		m *Expr[Nat],
		H *Arrow[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]],
		x *Arrow2[Nat, Nat, Real],
		functional TensorFunctionalFact[on.K],
		onU, onV, nonzeroU, mIn, emptyAtM, labelsOff, copied, local, placed Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		integersRing := a.TermAs[RingOps[A]]("«integers»")
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))

		_, nonzeroAt := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"a choice y where U is not zero, carrying U's one label λk. 0 at m",
			"∃y:(num → num → num). U.coeff(y) ≠ K.zero ∧ y(m) = (λk:num. 0)",
			BySets(
				emptyAtM,
				nonzeroU,
				onU,
				site_tensor.SiteNonzeroDef,
				site_tensor.NonzeroAtLabels,
				field.FieldRingDef,
				module_record.RingZeroDef))
		atY := a.Conjuncts(
			nonzeroAt,
			"U is not zero at y",
			"y carries λk. 0 at m")
		nonzeroAtY, zeroAtM := atY[0], atY[1]
		yRead := a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = m, H(y), y(j))")
		yBack := a.Have(
			"dropping H's label at y from m gives y back",
			"(λj:num. COND(j = m, λk:num. 0, COND(j = m, H(y), y(j)))) = y",
			Funext(),
			By(zeroAtM))
		sameRead := a.Have(
			"writing onto m leaves the other labels, so H reads the same label",
			"H(λj:num. COND(j = m, H(y), y(j))) = H(y)",
			By(local.At(yRead, a.TermAs[Fun2[Nat, Nat, Nat]]("y"))))
		nonzeroV := a.Have(
			"V is not zero where H's label at y is written onto m",
			"site_nonzero(field_ring(K), V)",
			Unfold(site_tensor.SiteNonzeroDef),
			Witness(yRead),
			By(nonzeroAtY, sameRead, yBack, copied.At(yRead)))

		c, scaling := a.UnpackAs[A](
			GroupPremises(functional, onU, nonzeroU, IntegralScaling.At(K, ν, p, J, U)), "c")
		given := a.Conjuncts(
			scaling,
			"c lies in K",
			"c is not zero",
			"c·U is an integral tensor on J",
			"and c moves the functional at each placement of U by ν(c)")
		cIn, cNonzero, integralU := given[0], given[1], given[2]
		scaledU := a.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, U)")
		scaledV := a.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, V)")
		integralCoefficients := a.Have(
			"c times a nonzero coefficient of V is integral, being c times one of U's",
			"∀w:(num → num → num). V.coeff(w) ≠ K.zero ⇒ c * V.coeff(w) ∈ «integral»",
			Derive(func(b *Argument) {
				w := b.FixAs[Fun2[Nat, Nat, Nat]]("w")
				nonzero := b.Assume()
				b.Show(
					"c·U is integral at w with the label at m dropped",
					By(
						nonzero,
						copied.At(w),
						integralU,
						site_tensor.OnCoeffIn.Read(integers).At(
							J,
							scaledU,
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = m, λk:num. 0, w(j))")),
						site_tensor.SiteScaleCoeff))
			}))
		integralV := a.Have(
			"so c·V is an integral tensor on J",
			"site_tensor_on(«integers», J, site_scale(field_ring(K), c, V))",
			By(isField, integralCoefficients, cIn, onV, ScaledIntegralOn.At(K, ν, J, V, c)))
		finite := a.Have(
			"J and the sites of its indices are finite",
			"finite(J) ∧ finite(image(x, J))",
			By(onU, site_tensor.OnFinite, finite_set.FiniteImage))
		mulMonoid := comm_ring.MulMonoidOn.Read(ring)

		gates := a.Have(
			"the product of the gates is one where every index of J passes and zero where one does not",
			"∀t u:(num → num → num). "+
				"    module_sum(K.mul, K.one, J, λg:num. COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero)) = "+
				"    COND(∀g:num. g ∈ J ⇒ t(g) = COND(g = m, H(u), u(g)), K.one, K.zero)",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				b.FixAs[Fun2[Nat, Nat, Nat]]("u")
				b.Cases(b.Term("∀g:num. g ∈ J ⇒ t(g) = COND(g = m, H(u), u(g))"))
				b.When(
					"every gate passes, and the product of ones is one",
					func(d *Argument, pass Fact) {
						ones := d.Have(
							"each factor is one",
							"module_sum(K.mul, K.one, J, λg:num. COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero)) = K.one",
							ByModuleSum(mulMonoid, finite, pass))
						d.Show(
							"so the product is one",
							By(pass, ones))
					})
				b.Otherwise(
					"some gate fails, and its factor zero makes the product zero",
					func(d *Argument, fails Fact) {
						g, failing := d.ObtainAs[Nat](
							"an index g of J whose gate fails",
							"∃g:num. g ∈ J ∧ t(g) ≠ COND(g = m, H(u), u(g))",
							By(fails))
						d.Show(
							"a product over a finite set with a zero factor is zero",
							By(
								failing,
								onU,
								fails,
								At(
									finite_sum.ModuleSumAbsorbing.Read(mulMonoid),
									J,
									g,
									d.TermAs[A]("K.zero"),
									d.TermAs[Fun[Nat, A]]("λg:num. COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero)")),
								site_tensor.OnFinite,
								comm_ring.MulLeftZeroOn.Read(ring),
								comm_ring.ZeroIn.Read(ring),
								comm_ring.OneIn.Read(ring)))
					})
			}))
		passing := a.Have(
			"every gate passes between choices t of V and u of U exactly "+
				"when u is t with the label at m dropped and t(m) = H(t)",
			Statement{
				Binders: "∀t u:(num → num → num).",
				Hypotheses: []string{
					"t ∈ indexed_functions(J, λi:num. λk:num. 0, V.labels)",
					"u ∈ indexed_functions(J, λi:num. λk:num. 0, U.labels)",
				},
				Conclusion: "(∀g:num. g ∈ J ⇒ t(g) = COND(g = m, H(u), u(g))) ⇔ " +
					"u = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ t(m) = H(t)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				u := b.FixAs[Fun2[Nat, Nat, Nat]]("u")
				choices := b.Conjuncts(
					b.Assume(),
					"t is a choice of V",
					"u is a choice of U")
				tChoice, uChoice := choices[0], choices[1]
				b.Iff()
				b.Forward(
					"where every gate passes, u agrees with t off m, "+
						"carries λk. 0 at m, and t(m) is H(u), which is H(t)",
					func(d *Argument, pass Fact) {
						uAtM := d.Have(
							"u carries U's one label at m",
							"u(m) = (λk:num. 0)",
							BySets(IndexLaws(uChoice, mIn), emptyAtM))
						off := d.Have(
							"off J both carry λk. 0",
							"∀i:num. i ∉ J ⇒ t(i) = (λk:num. 0) ∧ u(i) = (λk:num. 0)",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("i")
								outside := e.Assume()
								e.Show(
									"choices are λk. 0 off J",
									BySets(IndexLaws(tChoice, outside), IndexLaws(uChoice, outside)))
							}))
						dropped := d.Have(
							"u is t with the label at m dropped",
							"u = (λi:num. COND(i = m, λk:num. 0, t(i)))",
							Funext(),
							By(off, pass, uAtM, mIn))
						reads := d.Have(
							"u and t agree off m, so H reads one label at both",
							"H(u) = H(t)",
							By(dropped, local.At(u, t)))
						agree := d.Have(
							"t's label at m is H's at u, which is H's at t",
							"t(m) = H(t)",
							By(Normalized, mIn, pass.At(m), reads))
						d.Show(
							"both",
							By(dropped, agree))
					})
				b.Backward(
					"where u is t with the label at m dropped and t(m) = H(t), every gate passes",
					func(d *Argument, dropped Fact) {
						parts := d.Conjuncts(
							dropped,
							"u is t with the label at m dropped",
							"and t's label at m is H's at t")
						uDropped, readsH := parts[0], parts[1]
						reads := d.Have(
							"u and t agree off m, so H reads one label at both",
							"H(u) = H(t)",
							By(uDropped, local.At(u, t)))
						d.Show(
							"off m u is t, and at m H's label at u is t's",
							By(uDropped, readsH, reads))
					})
			}))
		network := a.Have(
			"at a choice t of c·V, c·V reads the sum over the choices "+
				"u of c·U of the product of the gates times c·U at u",
			Statement{
				Binders: "∀t:(num → num → num).",
				Hypotheses: []string{
					"t ∈ indexed_functions(J, λi:num. λk:num. 0, site_scale(field_ring(K), c, V).labels)",
				},
				Conclusion: "site_scale(field_ring(K), c, V).coeff(t) = " +
					"module_sum(K.add, " +
					"    K.zero, " +
					"    indexed_functions(J, λi:num. λk:num. 0, site_scale(field_ring(K), c, U).labels), " +
					"    λu:(num → num → num). " +
					"        module_sum(K.mul, " +
					"            K.one, " +
					"            J, " +
					"            λg:num. COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero)) * " +
					"        site_scale(field_ring(K), c, U).coeff(u))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				choice := b.Simplified(b.Assume(), Fwd(site_tensor.SiteScaleLabels))
				b.Do(Simp(Fwd(site_tensor.SiteScaleCoeff), Fwd(site_tensor.SiteScaleLabels)))
				agreement := b.Have(
					"term by term, the gates read as the test that u is t "+
						"with the label at m dropped and t's label at m is H's",
					Statement{
						Binders:    "∀u:(num → num → num).",
						Hypotheses: []string{"u ∈ indexed_functions(J, λi:num. λk:num. 0, U.labels)"},
						Conclusion: "module_sum(K.mul, " +
							"    K.one, " +
							"    J, " +
							"    λg:num. COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero)) * " +
							"(c * U.coeff(u)) = " +
							"COND(u = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ t(m) = H(t), K.one, K.zero) * (c * U.coeff(u))",
					},
					Derive(func(d *Argument) {
						u := d.FixAs[Fun2[Nat, Nat, Nat]]("u")
						uChoice := d.Assume()
						d.Show(
							"by the product of the gates",
							By(gates.At(t, u), passing.At(t, u), choice, uChoice))
					}))
				regated := b.Have(
					"so the sum is the sum of the tested terms",
					"module_sum(K.add, "+
						"    K.zero, "+
						"    indexed_functions(J, λi:num. λk:num. 0, U.labels), "+
						"    λu:(num → num → num). "+
						"        module_sum(K.mul, "+
						"            K.one, "+
						"            J, "+
						"            λg:num. COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero)) * "+
						"        (c * U.coeff(u))) = "+
						"module_sum(K.add, "+
						"    K.zero, "+
						"    indexed_functions(J, λi:num. λk:num. 0, U.labels), "+
						"    λu:(num → num → num). "+
						"        COND(u = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ t(m) = H(t), K.one, K.zero) * "+
						"        (c * U.coeff(u)))",
					ByModuleSum(ring, agreement))
				words := b.Have(
					"U has finitely many choices",
					"finite(indexed_functions(J, λi:num. λk:num. 0, U.labels))",
					By(onU, site_tensor.WordsOfFormat))
				b.Cases(b.Term("t(m) = H(t)"))
				b.When(
					"t's label at m is H's: one choice of U passes, t with the label at m dropped",
					func(d *Argument, agree Fact) {
						dropped := d.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i = m, λk:num. 0, t(i))")
						droppedIn := d.Have(
							"t with the label at m dropped is a choice of U",
							"(λi:num. COND(i = m, λk:num. 0, t(i))) ∈ indexed_functions(J, λi:num. λk:num. 0, U.labels)",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(labelsOff, emptyAtM, d.Simplified(choice, Fwd(indexed_functions.IndexedFunctionsDef)), mIn))
						vanish := d.Have(
							"every other choice's term is zero",
							Statement{
								Binders:    "∀u:(num → num → num).",
								Hypotheses: []string{"u ≠ (λi:num. COND(i = m, λk:num. 0, t(i)))"},
								Conclusion: "COND(u = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ t(m) = H(t), K.one, K.zero) * " +
									"(c * U.coeff(u)) = " +
									"K.zero",
							},
							Derive(func(e *Argument) {
								u := e.FixAs[Fun2[Nat, Nat, Nat]]("u")
								other := e.Assume()
								e.Show(
									"its test fails",
									ByArith(isField, other, cIn, onU, site_tensor.OnCoeffIn.Read(ring).At(J, U, u)))
							}))
						inK := d.Have(
							"every term lies in K",
							"∀u:(num → num → num). "+
								"    COND(u = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ t(m) = H(t), K.one, K.zero) * "+
								"    (c * U.coeff(u)) ∈ "+
								"    K.carrier",
							Derive(func(e *Argument) {
								u := e.FixAs[Fun2[Nat, Nat, Nat]]("u")
								e.Show(
									"products of elements of K",
									By(
										cIn,
										onU,
										site_tensor.OnCoeffIn.Read(ring).At(J, U, u),
										comm_ring.MulIn.Read(ring),
										comm_ring.OneIn.Read(ring),
										comm_ring.ZeroIn.Read(ring)))
							}))
						collapse := d.Have(
							"so the sum is the term of t with the label at m dropped",
							"module_sum(K.add, "+
								"    K.zero, "+
								"    indexed_functions(J, λi:num. λk:num. 0, U.labels), "+
								"    λu:(num → num → num). "+
								"        COND(u = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ t(m) = H(t), K.one, K.zero) * "+
								"        (c * U.coeff(u))) = "+
								"COND((λi:num. COND(i = m, λk:num. 0, t(i))) = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ "+
								"    t(m) = H(t), "+
								"    K.one, "+
								"    K.zero) * "+
								"(c * U.coeff(λi:num. COND(i = m, λk:num. 0, t(i))))",
							ByModuleSum(ring, droppedIn, words, vanish, inK))
						atCopy := d.Have(
							"where V reads U's coefficient at t with the label at m dropped",
							"V.coeff(t) = U.coeff(λi:num. COND(i = m, λk:num. 0, t(i))) ∧ "+
								"U.coeff(λi:num. COND(i = m, λk:num. 0, t(i))) ∈ K.carrier",
							By(agree, copied.At(t), onU, site_tensor.OnCoeffIn.Read(ring).At(J, U, dropped)))
						d.Show(
							"both sides are c times it",
							ByArith(isField, regated, collapse, agree, cIn, atCopy))
					})
				b.Otherwise(
					"t's label at m is not H's: V is zero at t, and no choice of U passes",
					func(d *Argument, differ Fact) {
						vanish := d.Have(
							"every term is zero",
							"∀u:(num → num → num). "+
								"    COND(u = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ t(m) = H(t), K.one, K.zero) * "+
								"    (c * U.coeff(u)) = "+
								"    K.zero",
							Derive(func(e *Argument) {
								u := e.FixAs[Fun2[Nat, Nat, Nat]]("u")
								e.Show(
									"its test fails",
									ByArith(isField, differ, cIn, onU, site_tensor.OnCoeffIn.Read(ring).At(J, U, u)))
							}))
						sumZero := d.Have(
							"so the sum is zero",
							"module_sum(K.add, "+
								"    K.zero, "+
								"    indexed_functions(J, λi:num. λk:num. 0, U.labels), "+
								"    λu:(num → num → num). "+
								"        COND(u = (λi:num. COND(i = m, λk:num. 0, t(i))) ∧ t(m) = H(t), K.one, K.zero) * "+
								"        (c * U.coeff(u))) = "+
								"K.zero",
							ByModuleSum(ring, words, vanish))
						zeroAtT := d.Have(
							"V is zero at t",
							"V.coeff(t) = K.zero",
							By(Normalized, differ, copied.At(t)))
						d.Show(
							"both sides are zero",
							ByArith(isField, zeroAtT, sumZero, regated, cIn))
					})
			}))
		readAtSite := a.Have(
			"H reads only the labels placed at the site of m",
			"∀u:(num → num → num). H(u) = H(λi:num. COND(x(i) = x(m), u(i), λk:num. 0))",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun2[Nat, Nat, Nat]]("u")
				b.Show(
					"u and its labels at the site of m agree there",
					By(local.At(u, b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(x(i) = x(m), u(i), λk:num. 0)"))))
			}))
		gateLocal := a.Have(
			"each gate reads only the labels placed at its site, m's gate H's label read there too",
			Statement{
				Binders:    "∀g:num. ∀t u:(num → num → num).",
				Hypotheses: []string{"g ∈ J"},
				Conclusion: "COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero) = " +
					"COND((λi:num. COND(x(i) = x(g), t(i), λk:num. 0))(g) = " +
					"    COND(g = m, " +
					"        H(λi:num. COND(x(i) = x(g), u(i), λk:num. 0)), " +
					"        (λi:num. COND(x(i) = x(g), u(i), λk:num. 0))(g)), " +
					"    K.one, " +
					"    K.zero)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("g")
				b.FixAs[Fun2[Nat, Nat, Nat]]("t")
				u := b.FixAs[Fun2[Nat, Nat, Nat]]("u")
				b.Assume()
				b.Cases(b.TermAs[Bool]("g = m"))
				b.When(
					"m's gate reads H, which reads the labels placed at the site of m",
					func(c *Argument, atM Fact) {
						c.Show(
							"H reads u there",
							By(Normalized, atM, readAtSite.At(u)))
					})
				b.Otherwise(
					"any other gate reads the label of its own index",
					func(c *Argument, other Fact) {
						c.Show(
							"which stands at its own site",
							By(Normalized, other))
					})
			}))
		nuOne := a.Have(
			"ν is zero at one",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		gatesIntegral := a.Have(
			"the gates are one or zero, both integral",
			"∀g:num. ∀t u:(num → num → num). COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero) ∈ «integral»",
			BySets(nuOne, comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring)))
		readAtM := a.Have(
			"so the placed c·V comes from the placed c·U by the gates, integral maps at the sites",
			"site_restriction(«integers», "+
				"    image(x, J), "+
				"    site_group(field_ring(K), site_scale(field_ring(K), c, V), x), "+
				"    site_group(field_ring(K), site_scale(field_ring(K), c, U), x))",
			By(
				network,
				gatesIntegral,
				gateLocal,
				finite,
				integralU,
				integralV,
				At(index_placement.SameZeroGroupNonzero, integersRing, fieldRing),
				module_record.RestrictRingDef,
				set_order.SubsetRefl.At(a.TermAs[Set[Fun[Nat, Real]]]("image(x, J)")),
				index_placement.NetworkRestriction.Read(integers).At(
					J,
					J,
					J,
					a.TermAs[Set[Fun[Nat, Real]]]("image(x, J)"),
					scaledV,
					scaledU,
					x,
					x,
					x,
					a.TermAs[Fun3[Nat, Fun2[Nat, Nat, Nat], Fun2[Nat, Nat, Nat], A]](
						"λg:num. λt u:(num → num → num). COND(t(g) = COND(g = m, H(u), u(g)), K.one, K.zero)"))))
		someIndex := a.Have(
			"J has an index, m",
			"J ≠ ∅",
			BySets(mIn))
		a.Show(
			"c is a common multiple, so the functional at the placed V is at most at the placed U",
			By(
				functional,
				onV,
				nonzeroV,
				onU,
				nonzeroU,
				someIndex,
				placed,
				cIn,
				cNonzero,
				integralV,
				integralU,
				readAtM,
				At(CommonMultipleRestrictionBound, K, ν, p, J, V, U, x, c)))
	}),
})}

// CopiedIndexForget — let the index m of a tensor V on numbered indices copy the index l of a
// nonzero tensor U (site_tensor.IndexCopyDef): U has the empty label alone at m, V has l's labels
// there and U's labels elsewhere, and V reads U's coefficient where the labels at m and l agree and
// zero where they do not. Then V is nonzero, and at every placement of the indices in the plane the
// functional at U is at most its value at V. U is V with the labels at m summed out, one integral
// map at the index m (site_tensor.RestrictionAtSite), and placing the indices at sites keeps the
// restriction (index_placement.GroupRestriction). A scalar c that makes V integral makes U
// integral, the nonzero coefficients of U being V's (IntegralScaling), and an integral restriction
// between the multiples by c bounds the functional (CommonMultipleRestrictionBound).
var CopiedIndexForget = copiedIndexForgetThm{family.Add(registry.ProofEntry{
	Name: "CopiedIndexForget",
	Key:  "prop_5d7e53cc8880a406",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀U V:site_tensor(A, num). " +
			"∀m l:num. " +
			"∀x:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, U)",
			"site_tensor_on(field_ring(K), J, V)",
			"site_nonzero(field_ring(K), U)",
			"index_copy(field_ring(K), J, U, V, m, l)",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane",
		},
		Conclusion: "site_nonzero(field_ring(K), V) ∧ " +
			"p(site_group(field_ring(K), U, x)) ≤ p(site_group(field_ring(K), V, x))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A nonzero coefficient of U sits at a choice of labels carrying the empty label at m, U's one
		// label there, and is V's coefficient at that choice with its label at l copied onto m.
		fromCopy := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀J:set(num). ∀U V:site_tensor(A, num). ∀m l:num.",
			Hypotheses: []string{
				"site_tensor_on(field_ring(K), J, U)",
				"index_copy(field_ring(K), J, U, V, m, l)",
			},
			Conclusion: "∀y:(num → num → num). " +
				"    U.coeff(y) ≠ K.zero ⇒ " +
				"    y(m) = (λk:num. 0) ∧ U.coeff(y) = V.coeff(λj:num. COND(j = m, y(l), y(j)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			J *Expr[Set[Nat]],
			U, V *Expr[SiteTensor[A, Nat]],
			m, l *Expr[Nat],
			onU, indexCopy Fact,
		) {
			clauses := copyClauses(a, indexCopy)
			distinct, emptyAtM, copied := clauses.distinct, clauses.emptyAtM, clauses.copied
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			y := a.FixAs[Fun2[Nat, Nat, Nat]]("y")
			nonzero := a.Assume()
			empty := a.Have(
				"y carries U's one label at m",
				"y(m) = (λk:num. 0)",
				BySets(nonzero, emptyAtM, onU, site_tensor.NonzeroAtLabels.At(fieldRing, J, U, y, m)))
			back := a.Have(
				"dropping the copy of y's label at l from m gives y back",
				"(λj:num. COND(j = m, λk:num. 0, COND(j = m, y(l), y(j)))) = y",
				Funext(),
				By(empty))
			a.Show(
				"V reads U's coefficient at y there",
				By(
					distinct,
					back,
					empty,
					copied.At(a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = m, y(l), y(j))"))))
		})
		// For c in K, the coefficient of c·U at a choice y of its labels is the sum, over the labels
		// u of c·V at m, of the coefficients of c·V at y with u laid at m: V vanishes unless u is y's
		// label at l, and reads U's coefficient at y there.
		marginal := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀J:set(num). ∀U V:site_tensor(A, num). ∀m l:num. ∀c:A.",
			Hypotheses: []string{
				"field_on(K)",
				"site_tensor_on(field_ring(K), J, U)",
				"site_tensor_on(field_ring(K), J, V)",
				"index_copy(field_ring(K), J, U, V, m, l)",
				"c ∈ K.carrier",
			},
			Conclusion: "∀y:(num → num → num). " +
				"    y ∈ indexed_functions(J, λi:num. λk:num. 0, site_scale(field_ring(K), c, U).labels) ⇒ " +
				"    site_scale(field_ring(K), c, U).coeff(y) = " +
				"    module_sum(K.add, " +
				"        K.zero, " +
				"        site_scale(field_ring(K), c, V).labels(m), " +
				"        λu:(num → num). " +
				"            K.one * site_scale(field_ring(K), c, V).coeff(λs:num. COND(s = m, u, y(s))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			J *Expr[Set[Nat]],
			U, V *Expr[SiteTensor[A, Nat]],
			m, l *Expr[Nat],
			c *Expr[A],
			isField field.FieldFact[on.K],
			onU, onV, indexCopy, cIn Fact,
		) {
			clauses := copyClauses(a, indexCopy)
			mIn, lIn, distinct, emptyAtM := clauses.mIn, clauses.lIn, clauses.distinct, clauses.emptyAtM
			labelsAtM, copied := clauses.labelsAtM, clauses.copied
			ring := field.RingOn.Read(isField)
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			y := a.FixAs[Fun2[Nat, Nat, Nat]]("y")
			choice := a.Simplified(a.Assume(), Fwd(site_tensor.SiteScaleLabels))
			a.Do(Simp(Fwd(site_tensor.SiteScaleCoeff), Fwd(site_tensor.SiteScaleLabels)))
			atML := a.Have(
				"y carries λk. 0 at m and a label of l at l",
				"y(m) = (λk:num. 0) ∧ y(l) ∈ U.labels(l)",
				BySets(IndexLaws(choice, lIn), IndexLaws(choice, mIn), emptyAtM))
			back := a.Have(
				"laying a label at m and dropping it again gives y back",
				"∀u:(num → num). (λj:num. COND(j = m, λk:num. 0, COND(j = m, u, y(j)))) = y",
				Derive(func(d *Argument) {
					d.FixAs[Fun[Nat, Nat]]("u")
					d.Show(
						"y carries λk. 0 at m",
						Funext(),
						By(atML))
				}))
			vanish := a.Have(
				"V vanishes where the label at m is not y's label at l",
				"∀u:(num → num). u ≠ y(l) ⇒ K.one * (c * V.coeff(λs:num. COND(s = m, u, y(s)))) = K.zero",
				Derive(func(d *Argument) {
					d.FixAs[Fun[Nat, Nat]]("u")
					other := d.Assume()
					zero := d.Have(
						"V's coefficient there is zero",
						"V.coeff(λs:num. COND(s = m, u, y(s))) = K.zero",
						By(other, distinct, copied.At(d.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. COND(s = m, u, y(s))"))))
					d.Show(
						"so the term is zero",
						ByArith(isField, zero, cIn))
				}))
			inK := a.Have(
				"every term lies in K",
				"∀u:(num → num). K.one * (c * V.coeff(λs:num. COND(s = m, u, y(s)))) ∈ K.carrier",
				Derive(func(d *Argument) {
					d.FixAs[Fun[Nat, Nat]]("u")
					d.Show(
						"products of elements of K",
						By(
							cIn,
							onV,
							site_tensor.OnCoeffIn.Read(ring).At(
								J,
								V,
								d.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. COND(s = m, u, y(s))")),
							comm_ring.MulIn.Read(ring),
							comm_ring.OneIn.Read(ring)))
				}))
			labelsHere := a.Have(
				"m has finitely many labels in V, y's label at l among them",
				"finite(V.labels(m)) ∧ y(l) ∈ V.labels(m)",
				By(Normalized, labelsAtM, atML, onV, site_tensor.OnLabelsFinite.At(fieldRing, J, V, m)))
			collapse := a.Have(
				"so the sum is its term at y's label at l",
				"module_sum(K.add, "+
					"    K.zero, "+
					"    V.labels(m), "+
					"    λu:(num → num). K.one * (c * V.coeff(λs:num. COND(s = m, u, y(s))))) = "+
					"K.one * (c * V.coeff(λs:num. COND(s = m, y(l), y(s))))",
				ByModuleSum(ring, labelsHere, vanish, inK))
			atCopy := a.Have(
				"where V reads U's coefficient at y",
				"V.coeff(λs:num. COND(s = m, y(l), y(s))) = U.coeff(y)",
				By(
					distinct,
					copied.At(a.TermAs[Fun2[Nat, Nat, Nat]]("λs:num. COND(s = m, y(l), y(s))")),
					back.At(a.TermAs[Fun[Nat, Nat]]("y(l)"))))
			a.Show(
				"c·U reads that term at y",
				ByArith(isField, collapse, cIn, atCopy, site_tensor.OnCoeffIn.Read(ring).At(J, U, y), onU))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			J *Expr[Set[Nat]],
			U, V *Expr[SiteTensor[A, Nat]],
			m, l *Expr[Nat],
			x *Arrow2[Nat, Nat, Real],
			functional TensorFunctionalFact[on.K],
			onU, onV, nonzeroU, indexCopy, placed Fact,
		) {
			clauses := copyClauses(a, indexCopy)
			mIn, emptyAtM, labelsOff := clauses.mIn, clauses.emptyAtM, clauses.labelsOff
			valuation := TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			integersRing := a.TermAs[RingOps[A]]("«integers»")
			integers := a.Have(
				"the integral elements form a ring",
				"comm_ring_on(«integers»)",
				By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
			t, nonzeroAt := a.ObtainAs[Fun2[Nat, Nat, Nat]](
				"a choice t where U is not zero, carrying U's one label λk. 0 at m",
				"∃t:(num → num → num). U.coeff(t) ≠ K.zero ∧ t(m) = (λk:num. 0)",
				BySets(
					emptyAtM,
					nonzeroU,
					onU,
					site_tensor.SiteNonzeroDef,
					site_tensor.NonzeroAtLabels,
					field.FieldRingDef,
					module_record.RingZeroDef))
			atT := a.Conjuncts(
				nonzeroAt,
				"U is not zero at t",
				"t carries λk. 0 at m")
			fromV := a.Simplified(GroupPremises(onU, indexCopy, At(fromCopy, K, J, U, V, m, l)))
			nonzeroV := a.Have(
				"V is not zero where t's label at l is copied onto m",
				"site_nonzero(field_ring(K), V)",
				Unfold(site_tensor.SiteNonzeroDef),
				Witness(a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = m, t(l), t(j))")),
				By(atT[0], fromV.At(t)))
			c, scaling := a.UnpackAs[A](
				GroupPremises(functional, onV, nonzeroV, IntegralScaling.At(K, ν, p, J, V)), "c")
			given := a.Conjuncts(
				scaling,
				"c lies in K",
				"c is not zero",
				"c·V is an integral tensor on J",
				"and c moves the functional at each placement of V by ν(c)")
			cIn, cNonzero, integralV := given[0], given[1], given[2]
			scaledU := a.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, U)")
			scaledV := a.TermAs[SiteTensor[A, Nat]]("site_scale(field_ring(K), c, V)")
			integralCoefficients := a.Have(
				"c times a nonzero coefficient of U is integral, being c times one of V's",
				"∀y:(num → num → num). U.coeff(y) ≠ K.zero ⇒ c * U.coeff(y) ∈ «integral»",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
					nonzero := b.Assume()
					b.Show(
						"c·V is integral at the choice with y's label at l copied onto m",
						By(
							nonzero,
							fromV.At(y),
							integralV,
							site_tensor.OnCoeffIn.Read(integers).At(
								J,
								scaledV,
								b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = m, y(l), y(j))")),
							site_tensor.SiteScaleCoeff))
				}))
			integralU := a.Have(
				"so c·U is an integral tensor on J",
				"site_tensor_on(«integers», J, site_scale(field_ring(K), c, U))",
				By(isField, integralCoefficients, cIn, onU, ScaledIntegralOn.At(K, ν, J, U, c)))
			summed := a.Simplified(
				GroupPremises(isField, onU, onV, indexCopy, cIn, At(marginal, K, J, U, V, m, l, c)))
			nuOne := a.Have(
				"ν is zero at one",
				"ν(K.one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
			oneIntegral := a.Have(
				"one is integral",
				"K.one ∈ «integral»",
				BySets(nuOne, comm_ring.OneIn.Read(ring)))
			forgetM := a.Have(
				"c·U comes from c·V by one integral map at the index m, which sums its labels",
				"site_restriction(«integers», J, site_scale(field_ring(K), c, U), site_scale(field_ring(K), c, V))",
				By(
					integralU,
					integralV,
					mIn,
					labelsOff,
					oneIntegral,
					summed,
					site_tensor.SiteScaleLabels,
					site_tensor.RestrictionAtSite.Read(integers).At(
						J,
						m,
						scaledU,
						scaledV,
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("λv u:(num → num). K.one"))))
			placedForget := a.Have(
				"placing the indices at x keeps the restriction",
				"site_restriction(«integers», "+
					"    image(x, J), "+
					"    site_group(field_ring(K), site_scale(field_ring(K), c, U), x), "+
					"    site_group(field_ring(K), site_scale(field_ring(K), c, V), x))",
				By(
					forgetM,
					index_placement.GroupRestriction.Read(integers).At(J, scaledU, scaledV, x),
					At(index_placement.SameZeroGroupNonzero, integersRing, fieldRing),
					module_record.RestrictRingDef))
			nonemptyJ := a.Have(
				"J holds the index m",
				"J ≠ ∅",
				BySets(mIn))
			bound := a.Have(
				"c makes U and V integral together, and the functional "+
					"does not increase under an integral restriction",
				"p(site_group(field_ring(K), U, x)) ≤ p(site_group(field_ring(K), V, x))",
				By(
					functional,
					onU,
					nonzeroU,
					onV,
					nonzeroV,
					nonemptyJ,
					placed,
					cIn,
					cNonzero,
					integralU,
					integralV,
					placedForget,
					At(CommonMultipleRestrictionBound, K, ν, p, J, U, V, x, c)))
			a.Show(
				"V is nonzero, and the placed U is at most the placed V",
				By(nonzeroV, bound))
		})
	}),
})}

// CopiedIndexAtSite — with the index m of V copying the index l of U, and m placed at the site of
// l, the functional takes one value at the two placed tensors. Summing the copy out does not raise
// it (CopiedIndexForget); and with the copy at the site of l the label at m is read there, so the
// placed V is at most the placed U (CopiedIndexAtSiteBound).
var CopiedIndexAtSite = copiedIndexAtSiteThm{family.Add(registry.ProofEntry{
	Name: "CopiedIndexAtSite",
	Key:  "prop_dba5877c393c95a0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀U V:site_tensor(A, num). " +
			"∀m l:num. " +
			"∀x:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, U)",
			"site_tensor_on(field_ring(K), J, V)",
			"site_nonzero(field_ring(K), U)",
			"index_copy(field_ring(K), J, U, V, m, l)",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane",
			"x(m) = x(l)",
		},
		Conclusion: "p(site_group(field_ring(K), V, x)) = p(site_group(field_ring(K), U, x))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		U, V *Expr[SiteTensor[A, Nat]],
		m, l *Expr[Nat],
		x *Arrow2[Nat, Nat, Real],
		functional TensorFunctionalFact[on.K],
		onU, onV, nonzeroU, indexCopy, placed, together Fact,
	) {
		clauses := copyClauses(a, indexCopy)
		mIn, distinct, emptyAtM, labelsOff, copied :=
			clauses.mIn, clauses.distinct, clauses.emptyAtM, clauses.labelsOff, clauses.copied
		lower := a.Have(
			"V is nonzero, and the placed U is at most the placed V",
			"site_nonzero(field_ring(K), V) ∧ "+
				"p(site_group(field_ring(K), U, x)) ≤ p(site_group(field_ring(K), V, x))",
			By(
				functional,
				onU,
				onV,
				nonzeroU,
				indexCopy,
				placed,
				At(CopiedIndexForget, K, ν, p, J, U, V, m, l, x)))
		upper := a.Have(
			"with m at the site of l, the placed V is at most the placed U",
			"p(site_group(field_ring(K), V, x)) ≤ p(site_group(field_ring(K), U, x))",
			By(
				functional,
				onU,
				onV,
				nonzeroU,
				mIn,
				distinct,
				emptyAtM,
				labelsOff,
				copied,
				placed,
				together,
				At(CopiedIndexAtSiteBound, K, ν, p, J, U, V, m, l, x)))
		a.Show(
			"the two bounds give one value",
			ByArith(lower, upper))
	}),
})}

// CopiedIndexAtSiteBound — let the index m of a tensor V on numbered indices repeat the index l of a
// nonzero tensor U, U having the empty label alone at m and V U's labels off m: V reads U's
// coefficient where the labels at m and l agree, with the label at m dropped, and zero where they
// do not. Placed with m at the site of l, V is at most U under the functional, whatever labels V
// carries at m: these are the clauses of an index copy (site_tensor.IndexCopyDef) but two, that l
// lie in J and that V carry l's labels at m. The label at l is read off the labels at the indices other than m placed at the
// site of m, l being one of them, and an index carrying such a label does not raise the functional
// (ReadIndexAtSiteBound).
var CopiedIndexAtSiteBound = copiedIndexAtSiteBoundThm{family.Add(registry.ProofEntry{
	Name: "CopiedIndexAtSiteBound",
	Key:  "prop_c68eed3606f882ae",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀U V:site_tensor(A, num). " +
			"∀m l:num. " +
			"∀x:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), J, U)",
			"site_tensor_on(field_ring(K), J, V)",
			"site_nonzero(field_ring(K), U)",
			"m ∈ J",
			"l ≠ m",
			"U.labels(m) = {λk:num. 0}",
			"∀j:num. j ≠ m ⇒ V.labels(j) = U.labels(j)",
			"∀w:(num → num → num). " +
				"    V.coeff(w) = COND(w(m) = w(l), U.coeff(λj:num. COND(j = m, λk:num. 0, w(j))), K.zero)",
			"∀i:num. i ∈ J ⇒ x(i) ∈ vec_plane",
			"x(m) = x(l)",
		},
		Conclusion: "p(site_group(field_ring(K), V, x)) ≤ p(site_group(field_ring(K), U, x))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		U, V *Expr[SiteTensor[A, Nat]],
		m, l *Expr[Nat],
		x *Arrow2[Nat, Nat, Real],
		functional TensorFunctionalFact[on.K],
		onU, onV, nonzeroU, mIn, distinct, emptyAtM, labelsOff, copied, placed, together Fact,
	) {
		local := a.Have(
			"the label at l is read at the site of m: l stands there and is not m",
			"∀w v:(num → num → num). (∀i:num. i ≠ m ∧ x(i) = x(m) ⇒ w(i) = v(i)) ⇒ w(l) = v(l)",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Nat]]("w")
				b.FixAs[Fun2[Nat, Nat, Nat]]("v")
				agree := b.Assume()
				b.Show(
					"the two choices agree at l",
					By(Normalized, agree.At(l), distinct, together))
			}))
		a.Show(
			"an index carrying a label read at its own site does not raise the functional",
			By(
				functional,
				onU,
				onV,
				nonzeroU,
				mIn,
				emptyAtM,
				labelsOff,
				copied,
				local,
				placed,
				At(
					ReadIndexAtSiteBound,
					K,
					ν,
					p,
					J,
					U,
					V,
					m,
					a.TermAs[Fun[Fun2[Nat, Nat, Nat], Fun[Nat, Nat]]]("λw:(num → num → num). w(l)"),
					x)))
	}),
})}
