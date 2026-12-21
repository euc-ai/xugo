package tensor_local_price

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralRestriction — at a finite place P of a number field K, integral restrictions of tensors
// over K are closed under the tensor product and compose. Composition is transitivity of the chain
// of integral maps. For the product, a common denominator of each target's finitely many
// coefficients makes both restrictions restrictions over the local ring at P, whose tensor products
// restrict to each other there; scaling by an element of K commutes with every map, so dividing the
// product of the two denominators back out returns an integral restriction of the products over K.
var IntegralRestriction = integralRestrictionThm{family.Add(registry.ProofEntry{
	Name: "IntegralRestriction",
	Key:  "prop_81bc1063b9a341f3",
	Reading: "Restrictions by matrices integral at a " +
		"finite place are closed under composition and products.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀S:set(B). ∀X Y Z U:site_tensor(complex, B).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"integral_restriction(K, P, S, X, Y)",
			"integral_restriction(K, P, S, Z, U)",
		},
		Conclusion: "integral_restriction(K, " +
			"    P, " +
			"    S, " +
			"    site_product(complex_ring, X, Z), " +
			"    site_product(complex_ring, Y, U)) ∧ " +
			"(integral_restriction(K, P, S, Y, Z) ⇒ integral_restriction(K, P, S, X, U))",
		// One step of an integral restriction: a map at a site of S by a matrix with entries in the
		// local ring at P, acting on a finite set of new labels.
		Abbrev: Abbrev{
			{Name: "step", Text: "λU V:site_tensor(complex, B). " +
				"∃i:B. " +
				"∃L:set(num → num). " +
				"∃M:((num → num) → (num → num) → complex). " +
				"    i ∈ S ∧ " +
				"    finite(L) ∧ " +
				"    (∀x y:(num → num). M(x, y) ∈ tensor_valuation_ring(K, P).carrier) ∧ " +
				"    U = site_map(field_ring(K), i, L, M, V)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		mapReadsRingOps := ctx.Lemma(
			"∀R:ring_ops(A). "+
				"∀X:set(A). "+
				"∀s:B. "+
				"∀L:set(num → num). "+
				"∀M:((num → num) → (num → num) → A). "+
				"∀T:site_tensor(A, B). "+
				"    site_map(restrict_ring(R, X), s, L, M, T) = site_map(R, s, L, M, T)",
			func(
				a *Argument,
				R *Expr[RingOps[A]],
				X *Expr[Set[A]],
				s *Expr[B],
				L *Expr[Set[Fun[Nat, Nat]]],
				M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
				T *Expr[SiteTensor[A, B]],
			) {
				a.Show(
					"a local map reads only the ring's addition, zero and multiplication",
					By(site_tensor.SiteMapDef, module_record.RestrictRingDef))
			})

		scaleThroughMap := ctx.Lemma(Statement{
			Binders: "∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → complex). " +
				"∀T:site_tensor(complex, B). " +
				"∀c:complex.",
			Hypotheses: []string{"finite(T.labels(s))"},
			Conclusion: "modular_scale(c, site_map(complex_ring, s, L, M, T)) = " +
				"site_map(complex_ring, s, L, M, modular_scale(c, T))",
		}, func(
			a *Argument,
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Complex],
			T *Expr[SiteTensor[Complex, B]],
			c *Expr[Complex],
			finiteAtS Fact,
		) {
			distributes := a.Have(
				"the scalar enters a finite sum of products through the second factors",
				Statement{
					Binders:    "∀I:set(num → num). ∀f g:((num → num) → complex).",
					Hypotheses: []string{"finite(I)"},
					Conclusion: "c * module_sum(complex_add, &0, I, λu:(num → num). f(u) * g(u)) = " +
						"module_sum(complex_add, &0, I, λu:(num → num). f(u) * (c * g(u)))",
				},
				Derive(func(b *Argument) {
					I := b.FixAs[Set[Fun[Nat, Nat]]]("I")
					b.FixAs[Fun[Fun[Nat, Nat], Complex]]("f")
					b.FixAs[Fun[Fun[Nat, Nat], Complex]]("g")
					finiteI := b.Assume()
					regroup := b.Have(
						"the scalar moves past the first factor",
						"∀u:(num → num). c * (f(u) * g(u)) = f(u) * (c * g(u))",
						ByArith())
					b.Show(
						"distribute the scalar over the sum, then regroup each term",
						BySets(
							finiteI,
							regroup,
							At(
								ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(complex_field.CommRingOn)),
								I,
								c,
								b.TermAs[Fun[Fun[Nat, Nat], Complex]]("λu:(num → num). f(u) * g(u)")),
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Fun[Nat, Nat]]()),
								b.TermAs[Op[Complex]]("complex_add"),
								b.TermAs[Complex]("complex_of_real(&0)"),
								I,
								b.TermAs[Fun[Fun[Nat, Nat], Complex]]("λu:(num → num). c * (f(u) * g(u))"),
								b.TermAs[Fun[Fun[Nat, Nat], Complex]]("λu:(num → num). f(u) * (c * g(u))"))))
				}))
			a.Do(Simp(
				Fwd(ModularScaleDef),
				Fwd(site_tensor.SiteMapDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(site_tensor.SiteTensorData.Inj)))
			a.Show(
				"both sides carry the labels of the map and scale its sums",
				SplitConj(
					Case(
						"the labels are those of the map",
						Refl()),
					Case(
						"the coefficients agree at every word",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
							b.Cases(b.TermAs[Bool]("∀t:B. y(s) ∈ L ∧ (s = t ∨ y(t) ∈ T.labels(t))"))
							b.When(
								"at a word of the map the scalar enters its finite sum",
								func(d *Argument, word Fact) {
									d.Show(
										"the scalar distributes over the sum at y(s)",
										By(
											finiteAtS,
											word,
											distributes.At(
												d.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)"),
												d.TermAs[Fun[Fun[Nat, Nat], Complex]]("λu:(num → num). M(y(s), u)"),
												d.TermAs[Fun[Fun[Nat, Nat], Complex]](
													"λu:(num → num). T.coeff(λt:B. COND(s = t, u, y(t)))"))))
								})
							b.Otherwise(
								"off the words both coefficients are zero",
								func(d *Argument, offWord Fact) {
									d.Show(
										"the scalar times zero is zero",
										By(offWord, comm_ring.MulRightZero.Read(complex_field.CommRing)))
								})
						}))))
		})

		integralAsLocalRestriction := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀S:set(B). ∀X Y:site_tensor(complex, B).",
			Hypotheses: []string{
				"site_tensor_on(field_ring(K), S, Y)",
				"site_tensor_on(tensor_valuation_ring(K, P), S, Y)",
			},
			Conclusion: "integral_restriction(K, P, S, X, Y) ⇔ " +
				"site_restriction(tensor_valuation_ring(K, P), S, X, Y)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			S *Expr[Set[B]],
			X, Y *Expr[SiteTensor[Complex, B]],
			onK, onLocal Fact,
		) {
			a.Do(Simp(
				Fwd(IntegralRestrictionDef),
				Fwd(site_tensor.SiteRestrictionDef),
				Fwd(site_tensor.SiteMapDef),
				Fwd(TensorValuationRingDef),
				Fwd(module_record.RestrictRingDef)))
			a.Show(
				"the two relations take the same steps, and Y lies on the sites over both rings",
				By(onK, onLocal, TensorValuationRingDef, module_record.RestrictRingDef))
		})

		localRing := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀P:set(complex).",
			Hypotheses: []string{"nf_host(K)", "nf_prime(K, P)"},
			Conclusion: "comm_ring_on(tensor_valuation_ring(K, P)) ∧ " +
				"ring_of_integers(field_ring(K)) ⊆ tensor_valuation_ring(K, P).carrier ∧ " +
				"tensor_valuation_ring(K, P).carrier ⊆ K.carrier",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			host, prime Fact,
		) {
			isField := a.Have(
				"K is a field",
				"field_on(K)",
				By(host, number_field_places.IntegersSubring.At(K)))
			isNumberField := a.Have(
				"K is a number field",
				"number_field(K)",
				By(host, number_field_places.IntegersSubring.At(K)))
			localization := a.Have(
				"the localization of the integers at P is a subring of K containing them",
				"subring(field_ring(K), "+
					"    subring_localization(field_ring(K), ring_of_integers(field_ring(K)), P)) ∧ "+
					"ring_of_integers(field_ring(K)) ⊆ "+
					"subring_localization(field_ring(K), ring_of_integers(field_ring(K)), P)",
				By(
					isNumberField,
					host,
					prime,
					subring_localization.LocalRingSubring.Read(isField),
					number_field_places.IntegersSubring.At(K),
					number_field_places.NfPrimeDef,
					number_field_places.NfIntegersDef))
			a.Show(
				"a subring of the commutative ring K is a commutative ring inside K",
				By(
					localization,
					comm_ring.SubringRingOn.Read(field.RingOn.Read(isField)),
					TensorValuationRingDef,
					module_record.RestrictRingDef))
		})

		scaledOn := ctx.Lemma(Statement{
			Binders: "∀R Q:ring_ops(complex). ∀J:set(B). ∀T:site_tensor(complex, B). ∀c:complex.",
			Hypotheses: []string{
				"site_tensor_on(R, J, T)",
				"R.zero = &0",
				"Q.zero = &0",
				"∀y:(B → num → num). y ∈ modular_indices(J, T) ⇒ c * T.coeff(y) ∈ Q.carrier",
			},
			Conclusion: "site_tensor_on(Q, J, modular_scale(c, T))",
		}, func(
			a *Argument,
			R, Q *Expr[RingOps[Complex]],
			J *Expr[Set[B]],
			T *Expr[SiteTensor[Complex, B]],
			c *Expr[Complex],
			onR, zeroR, zeroQ, scaledIn Fact,
		) {
			shape := a.Unfolded(onR, site_tensor.SiteTensorOnDef)
			scaledAtWords := a.Simplified(scaledIn, Fwd(ModularIndicesDef))
			a.Do(Simp(
				Fwd(site_tensor.SiteTensorOnDef),
				Fwd(ModularScaleDef),
				Fwd(ModularIndicesDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)))
			a.Show(
				"scaling keeps the labels, keeps the coefficients at the words in Q, and keeps zero off them",
				By(shape, zeroR, zeroQ, scaledAtWords, comm_ring.MulRightZero.Read(complex_field.CommRing)))
		})

		scaledOnField := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀S:set(B). ∀T:site_tensor(complex, B). ∀c:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"c ∈ K.carrier",
				"site_tensor_on(field_ring(K), S, T)",
			},
			Conclusion: "site_tensor_on(field_ring(K), S, modular_scale(c, T))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			S *Expr[Set[B]],
			T *Expr[SiteTensor[Complex, B]],
			c *Expr[Complex],
			host, cInK, onT Fact,
		) {
			isField := a.Have(
				"K is a field",
				"field_on(K)",
				By(host, number_field_places.IntegersSubring.At(K)))
			kRing := a.TermAs[RingOps[Complex]]("field_ring(K)")
			scaledIn := a.Have(
				"c times a coefficient at a word lies in K",
				"∀y:(B → num → num). y ∈ modular_indices(S, T) ⇒ c * T.coeff(y) ∈ field_ring(K).carrier",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
					word := b.Simplified(b.Assume(), Fwd(ModularIndicesDef))
					coefficientIn := b.Have(
						"the coefficient at a word lies in K",
						"T.coeff(y) ∈ field_ring(K).carrier",
						By(word, onT, At(site_tensor.OnChoiceCoeff, kRing, S, T, y)))
					b.Show(
						"K is closed under products",
						By(
							Normalized,
							host,
							cInK,
							coefficientIn,
							At(comm_ring.MulIn.Read(field.RingOn.Read(isField)), c, b.TermAs[Complex]("T.coeff(y)")),
							number_field_places.HostComplexArithmetic.At(K)))
				}))
			a.Show(
				"scale T inside K, whose zero is that of the complex numbers",
				By(
					host,
					onT,
					scaledIn,
					At(scaledOn, kRing, kRing, S, T, c),
					number_field_places.HostComplexArithmetic.At(K)))
		})

		scaleKeepsIntegral := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀P:set(complex). " +
				"∀S:set(B). " +
				"∀X Y:site_tensor(complex, B). " +
				"∀c:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"c ∈ K.carrier",
				"integral_restriction(K, P, S, X, Y)",
			},
			Conclusion: "integral_restriction(K, P, S, modular_scale(c, X), modular_scale(c, Y))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			S *Expr[Set[B]],
			X, Y *Expr[SiteTensor[Complex, B]],
			c *Expr[Complex],
			host, cInK, restricts Fact,
		) {
			kRing := a.TermAs[RingOps[Complex]]("field_ring(K)")
			step := a.TermAs[Fun2[SiteTensor[Complex, B], SiteTensor[Complex, B], Bool]]("«step»")
			scaledY := a.TermAs[SiteTensor[Complex, B]]("modular_scale(c, Y)")
			parts := a.Conjuncts(
				a.Have(
					"Y lies on the sites and X comes from Y by integral maps",
					"site_tensor_on(field_ring(K), S, Y) ∧ reflexive_transitive_closure(«step», X, Y)",
					By(restricts, IntegralRestrictionDef)),
				"Y lies on the sites",
				"X comes from Y by integral maps")
			onY, chain := parts[0], parts[1]
			scaledOnY := a.Have(
				"cY lies on the sites",
				"site_tensor_on(field_ring(K), S, modular_scale(c, Y))",
				By(host, cInK, onY, At(scaledOnField, K, S, Y, c)))
			stepScales := a.Have(
				"a map step onto a tensor with finite labels scales to a map step, and keeps the labels finite",
				Statement{
					Binders: "∀U V:site_tensor(complex, B).",
					Hypotheses: []string{
						"«step»(U, V)",
						"∀s:B. finite(V.labels(s))",
						"reflexive_transitive_closure(«step», modular_scale(c, V), modular_scale(c, Y))",
					},
					Conclusion: "(∀s:B. finite(U.labels(s))) ∧ " +
						"reflexive_transitive_closure(«step», modular_scale(c, U), modular_scale(c, Y))",
				},
				Derive(func(b *Argument) {
					b.FixAs[SiteTensor[Complex, B]]("U")
					V := b.FixAs[SiteTensor[Complex, B]]("V")
					hyps := b.Conjuncts(
						b.Assume(),
						"U is one map step from V",
						"V has finite labels",
						"cV comes from cY by integral maps")
					i, L, M, mapped := b.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Complex]](
						hyps[0], "i", "L", "M")
					mapParts := b.Conjuncts(
						mapped,
						"the map acts at a site of S",
						"its new labels are finitely many",
						"its entries are integral at P",
						"U is the map of V")
					scaledV := b.TermAs[SiteTensor[Complex, B]]("modular_scale(c, V)")
					scaledU := b.TermAs[SiteTensor[Complex, B]]("modular_scale(c, U)")
					scaledMap := b.Have(
						"scaling by c commutes with the map",
						"modular_scale(c, U) = site_map(field_ring(K), i, L, M, modular_scale(c, V))",
						By(
							host,
							hyps[1],
							mapParts[3],
							At(scaleThroughMap, i, L, M, V, c),
							number_field_places.HostComplexArithmetic.At(K),
							mapReadsRingOps))
					finiteU := b.Have(
						"U has finite labels: L at i and those of V elsewhere",
						"∀s:B. finite(U.labels(s))",
						Derive(func(d *Argument) {
							s := d.FixAs[B]("s")
							d.Show(
								"the map takes L at i and keeps the labels of V elsewhere",
								mapParts[3].Rw(),
								Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
								By(mapParts[1], hyps[1].At(s)))
						}))
					scaledStep := b.Have(
						"cU is one integral map from cV",
						"«step»(modular_scale(c, U), modular_scale(c, V))",
						By(mapParts[1], mapParts[2], scaledMap, mapParts[0]))
					b.Show(
						"prepend the scaled step to the scaled chain",
						By(
							finiteU,
							scaledStep,
							hyps[2],
							At(closure.ReflexiveTransitiveClosureStep.Inst[SiteTensor[Complex, B]](), step, scaledU, scaledV),
							At(
								closure.ReflexiveTransitiveClosureTransitive.Inst[SiteTensor[Complex, B]](),
								step,
								scaledU,
								scaledV,
								scaledY)))
				}))
			reflected := a.Have(
				"walking the chain back from Y, X has finite labels and cX comes from cY",
				"(∀s:B. finite(X.labels(s))) ∧ "+
					"reflexive_transitive_closure(«step», modular_scale(c, X), modular_scale(c, Y))",
				By(
					stepScales,
					chain,
					onY,
					At(
						closure.ReflexiveTransitiveClosureReflects.Inst[SiteTensor[Complex, B]](),
						step,
						a.TermAs[Fun[SiteTensor[Complex, B], Bool]]("λT:site_tensor(complex, B). "+
							"    (∀s:B. finite(T.labels(s))) ∧ "+
							"    reflexive_transitive_closure(«step», modular_scale(c, T), modular_scale(c, Y))"),
						X,
						Y),
					At(site_tensor.OnLabelsFinite, kRing, S, Y),
					At(closure.ReflexiveTransitiveClosureDef.Inst[SiteTensor[Complex, B]](), step, scaledY, scaledY)))
			a.Show(
				"cY lies on the sites and cX comes from it by integral maps",
				By(
					reflected,
					scaledOnY,
					IntegralRestrictionDef,
					TensorValuationRingDef,
					module_record.RestrictRingDef))
		})

		scaledProduct := ctx.Lemma(
			"∀x y:complex. ∀T U:site_tensor(complex, B). "+
				"    site_product(complex_ring, modular_scale(x, T), modular_scale(y, U)) = "+
				"    modular_scale(x * y, site_product(complex_ring, T, U))",
			func(a *Argument, x, y *Expr[Complex], T, U *Expr[SiteTensor[Complex, B]]) {
				a.Do(Simp(
					Fwd(ModularScaleDef),
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteLabelsDef),
					Fwd(site_tensor.SiteCoeffDef),
					Fwd(site_tensor.SiteTensorData.Inj)))
				a.Show(
					"both sides pair the labels and multiply the coefficients by xy",
					SplitConj(
						Case(
							"the labels pair those of T and U",
							Refl()),
						Case(
							"the coefficients agree at every word",
							Funext(),
							Derive(func(b *Argument) {
								b.FixAs[Fun[B, Fun[Nat, Nat]]]("w")
								b.Cases(b.TermAs[Bool]("∀s:B. ∃u v:(num → num). ∀k:num. " +
									"    w(s, k) = label_pair(u, v, k) ∧ u ∈ T.labels(s) ∧ v ∈ U.labels(s)"))
								b.When(
									"at a paired word both sides are xy times the product of the coefficients",
									func(d *Argument, paired Fact) {
										d.Show(
											"regroup the four factors",
											ByArith(paired))
									})
								b.Otherwise(
									"off the paired words both coefficients are zero",
									func(d *Argument, unpaired Fact) {
										d.Show(
											"xy times zero is zero",
											By(unpaired, comm_ring.MulRightZero.Read(complex_field.CommRing)))
									})
							}))))
			})

		scaleCancels := ctx.Lemma(Statement{
			Binders:    "∀x y:complex. ∀T:site_tensor(complex, B).",
			Hypotheses: []string{"x * y = &1"},
			Conclusion: "modular_scale(x, modular_scale(y, T)) = T",
		}, func(a *Argument, x, y *Expr[Complex], T *Expr[SiteTensor[Complex, B]], inverse Fact) {
			pointwise := a.Have(
				"each coefficient is multiplied by xy = 1",
				"∀w:(B → num → num). x * (y * T.coeff(w)) = T.coeff(w)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[B, Fun[Nat, Nat]]]("w")
					b.Show(
						"regroup and use xy = 1",
						ByArith(
							inverse,
							At(
								ring.MulAssoc.Read(comm_ring.Ring.Read(complex_field.CommRing)),
								x,
								y,
								b.TermAs[Complex]("T.coeff(w)"))))
				}))
			a.Do(Simp(
				Fwd(site_tensor.SiteTensorData.Ext),
				Fwd(ModularScaleDef),
				Fwd(site_tensor.SiteLabelsDef),
				Fwd(site_tensor.SiteCoeffDef)))
			a.Show(
				"the labels are kept and every coefficient comes back",
				By(pointwise))
		})

		commonDenominator := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀S:set(B). ∀Y:site_tensor(complex, B).",
			Hypotheses: []string{"nf_host(K)", "site_tensor_on(field_ring(K), S, Y)"},
			Conclusion: "∃d:complex. " +
				"    d ∈ ring_of_integers(field_ring(K)) ∧ " +
				"    d ≠ &0 ∧ " +
				"    (∀y:(B → num → num). " +
				"        y ∈ modular_indices(S, Y) ⇒ d * Y.coeff(y) ∈ ring_of_integers(field_ring(K)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			S *Expr[Set[B]],
			Y *Expr[SiteTensor[Complex, B]],
			host, onY Fact,
		) {
			kRing := a.TermAs[RingOps[Complex]]("field_ring(K)")
			coefficients := a.TermAs[Set[Complex]]("image(Y.coeff, modular_indices(S, Y))")
			isField := a.Have(
				"K is a field",
				"field_on(K)",
				By(host, number_field_places.IntegersSubring.At(K)))
			facts := a.Have(
				"K is a number field whose integers form a subring",
				"number_field(K) ∧ subring(field_ring(K), ring_of_integers(field_ring(K)))",
				By(host, number_field_places.IntegersSubring.At(K), number_field_places.NfIntegersDef))
			numberFacts := a.Conjuncts(
				facts,
				"K is a number field",
				"its integers form a subring")
			finitelyMany := a.Have(
				"Y has finitely many coefficients at its words",
				"finite(image(Y.coeff, modular_indices(S, Y)))",
				Simp(Fwd(ModularIndicesDef)),
				By(
					onY,
					At(site_tensor.WordsOfFormat, kRing, S, Y),
					At(
						finite_set.FiniteImage,
						a.TermAs[Fun[Fun[B, Fun[Nat, Nat]], Complex]]("Y.coeff"),
						a.TermAs[Set[Fun[B, Fun[Nat, Nat]]]]("indexed_functions(S, λs:B. λk:num. 0, Y.labels)"))))
			inK := a.Have(
				"they lie in K",
				"image(Y.coeff, modular_indices(S, Y)) ⊆ K.carrier",
				BySets(onY, At(site_tensor.OnChoiceCoeff, kRing, S, Y), ModularIndicesDef, field.FieldCarrierDef))
			cleared := a.Have(
				"the integers have fractions K, so finitely many elements of K have a common denominator",
				"∃d:complex. "+
					"    d ∈ ring_of_integers(field_ring(K)) ∧ "+
					"    d ≠ K.zero ∧ "+
					"    image(K.mul(d), image(Y.coeff, modular_indices(S, Y))) ⊆ ring_of_integers(field_ring(K))",
				By(
					numberFacts[0],
					numberFacts[1],
					finitelyMany,
					inK,
					At(
						integral_element.FiniteCommonDenominator.Read(isField),
						a.TermAs[Set[Complex]]("ring_of_integers(field_ring(K))"),
						coefficients),
					ring_of_integers.RingOfIntegersFractionField.Read(isField)))
			d, clears := a.UnpackAs[Complex](cleared, "d")
			a.Take(d)
			a.Show(
				"d clears the denominator of every coefficient at a word",
				BySets(host, clears, number_field_places.HostOperations.At(K)))
		})

		productsOverK := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(complex). ∀P:set(complex). ∀T U:site_tensor(complex, B).",
			Hypotheses: []string{"nf_host(K)"},
			Conclusion: "site_product(tensor_valuation_ring(K, P), T, U) = " +
				"site_product(complex_ring, T, U) ∧ " +
				"site_product(field_ring(K), T, U) = site_product(complex_ring, T, U)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			T, U *Expr[SiteTensor[Complex, B]],
			host Fact,
		) {
			hostRing := a.Have(
				"K takes its ring operations from the complex numbers",
				"field_ring(K) = restrict_ring(complex_ring, K.carrier)",
				By(host, number_field_places.HostComplexArithmetic.At(K)))
			a.Show(
				"a product reads only the ring's zero and multiplication, which K and its local ring keep",
				Simp(
					Fwd(TensorValuationRingDef),
					Fwd(hostRing),
					Fwd(module_record.RestrictRingTwice),
					Fwd(site_tensor.SiteProductDef),
					Fwd(module_record.RestrictRingDef)),
				Basic())
		})

		clearDenominators := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀S:set(B). ∀X Y:site_tensor(complex, B).",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_prime(K, P)",
				"integral_restriction(K, P, S, X, Y)",
			},
			Conclusion: "∃d:complex. " +
				"    d ∈ K.carrier ∧ " +
				"    d ≠ &0 ∧ " +
				"    site_restriction(tensor_valuation_ring(K, P), S, modular_scale(d, X), modular_scale(d, Y))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			S *Expr[Set[B]],
			X, Y *Expr[SiteTensor[Complex, B]],
			host, prime, restricts Fact,
		) {
			kRing := a.TermAs[RingOps[Complex]]("field_ring(K)")
			local := a.TermAs[RingOps[Complex]]("tensor_valuation_ring(K, P)")
			localFacts := a.Conjuncts(
				GroupPremises(host, prime, At(localRing, K, P)),
				"the local ring at P is a commutative ring",
				"it contains the integers",
				"it lies in K")
			onY := a.Have(
				"Y lies on the sites",
				"site_tensor_on(field_ring(K), S, Y)",
				By(restricts, IntegralRestrictionDef))
			d, denominator := a.UnpackAs[Complex](
				a.Have(
					"the coefficients of Y have a common denominator among the integers",
					"∃d:complex. "+
						"    d ∈ ring_of_integers(field_ring(K)) ∧ "+
						"    d ≠ &0 ∧ "+
						"    (∀y:(B → num → num). "+
						"        y ∈ modular_indices(S, Y) ⇒ d * Y.coeff(y) ∈ ring_of_integers(field_ring(K)))",
					By(host, onY, At(commonDenominator, K, S, Y))),
				"d")
			cleared := a.Conjuncts(
				denominator,
				"d is an integer of K",
				"d is not zero",
				"d clears the coefficients of Y into the integers")
			dInK := a.Have(
				"d lies in K",
				"d ∈ K.carrier",
				BySets(cleared[0], localFacts[1], localFacts[2]))
			scaled := a.Have(
				"dX restricts to dY integrally",
				"integral_restriction(K, P, S, modular_scale(d, X), modular_scale(d, Y))",
				By(host, dInK, restricts, At(scaleKeepsIntegral, K, P, S, X, Y, d)))
			scaledOnK := a.Have(
				"dY lies on the sites over K",
				"site_tensor_on(field_ring(K), S, modular_scale(d, Y))",
				By(scaled, IntegralRestrictionDef))
			integralCoefficients := a.Have(
				"the coefficients of dY at its words are integral at P",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ modular_indices(S, Y)"},
					Conclusion: "d * Y.coeff(y) ∈ tensor_valuation_ring(K, P).carrier",
				},
				BySets(cleared[2], localFacts[1]))
			scaledOnLocal := a.Have(
				"dY lies on the sites over the local ring",
				"site_tensor_on(tensor_valuation_ring(K, P), S, modular_scale(d, Y))",
				By(
					host,
					onY,
					integralCoefficients,
					At(scaledOn, kRing, local, S, Y, d),
					number_field_places.HostComplexArithmetic.At(K),
					TensorValuationRingDef,
					module_record.RestrictRingDef))
			a.Take(d)
			a.Show(
				"over the local ring dX restricts to dY",
				By(
					cleared[1],
					dInK,
					scaledOnK,
					scaledOnLocal,
					scaled,
					At(
						integralAsLocalRestriction,
						K,
						P,
						S,
						a.TermAs[SiteTensor[Complex, B]]("modular_scale(d, X)"),
						a.TermAs[SiteTensor[Complex, B]]("modular_scale(d, Y)"))))
		})

		restoreDenominator := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀P:set(complex). " +
				"∀S:set(B). " +
				"∀X Y:site_tensor(complex, B). " +
				"∀c:complex.",
			Hypotheses: []string{
				"nf_host(K)",
				"c ∈ K.carrier",
				"c ≠ &0",
				"site_tensor_on(field_ring(K), S, Y)",
				"site_restriction(tensor_valuation_ring(K, P), S, modular_scale(c, X), modular_scale(c, Y))",
			},
			Conclusion: "integral_restriction(K, P, S, X, Y)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			S *Expr[Set[B]],
			X, Y *Expr[SiteTensor[Complex, B]],
			c *Expr[Complex],
			host, cInK, nonzero, onY, restricts Fact,
		) {
			scaledX := a.TermAs[SiteTensor[Complex, B]]("modular_scale(c, X)")
			scaledY := a.TermAs[SiteTensor[Complex, B]]("modular_scale(c, Y)")
			inverse := a.TermAs[Complex]("complex_inv(c)")
			scaledOnK := a.Have(
				"cY lies on the sites over K",
				"site_tensor_on(field_ring(K), S, modular_scale(c, Y))",
				By(host, cInK, onY, At(scaledOnField, K, S, Y, c)))
			integral := a.Have(
				"over K, cX restricts to cY integrally",
				"integral_restriction(K, P, S, modular_scale(c, X), modular_scale(c, Y))",
				By(
					scaledOnK,
					restricts,
					site_tensor.SiteRestrictionDef,
					At(integralAsLocalRestriction, K, P, S, scaledX, scaledY)))
			isField := a.Have(
				"K is a field",
				"field_on(K)",
				By(host, number_field_places.IntegersSubring.At(K)))
			inverts := a.Have(
				"the inverse of c lies in K and undoes c",
				"complex_inv(c) ∈ K.carrier ∧ complex_inv(c) * c = &1",
				By(
					isField,
					host,
					cInK,
					nonzero,
					field.FieldOn.At(K),
					number_field_places.HostComplexArithmetic.At(K)))
			a.Show(
				"scale by the inverse of c",
				By(
					Normalized,
					host,
					inverts,
					integral,
					At(scaleKeepsIntegral, K, P, S, scaledX, scaledY, inverse),
					At(scaleCancels, inverse, c, X),
					At(scaleCancels, inverse, c, Y)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			S *Expr[Set[B]],
			X, Y, Z, U *Expr[SiteTensor[Complex, B]],
			host, prime, first, second Fact,
		) {
			a.Show(
				"the product of the restrictions restricts the products, and restrictions compose",
				SplitConj(
					Case(
						"the products restrict integrally",
						Derive(func(b *Argument) {
							d, liftedFirst := b.UnpackAs[Complex](
								b.Have(
									"a common denominator d lifts the first restriction to the local ring",
									"∃d:complex. "+
										"    d ∈ K.carrier ∧ "+
										"    d ≠ &0 ∧ "+
										"    site_restriction(tensor_valuation_ring(K, P), S, modular_scale(d, X), modular_scale(d, Y))",
									By(host, prime, first, At(clearDenominators, K, P, S, X, Y))),
								"d")
							e, liftedSecond := b.UnpackAs[Complex](
								b.Have(
									"a common denominator e lifts the second restriction to the local ring",
									"∃e:complex. "+
										"    e ∈ K.carrier ∧ "+
										"    e ≠ &0 ∧ "+
										"    site_restriction(tensor_valuation_ring(K, P), S, modular_scale(e, Z), modular_scale(e, U))",
									By(host, prime, second, At(clearDenominators, K, P, S, Z, U))),
								"e")
							dParts := b.Conjuncts(
								liftedFirst,
								"d lies in K",
								"d is not zero",
								"over the local ring dX restricts to dY")
							eParts := b.Conjuncts(
								liftedSecond,
								"e lies in K",
								"e is not zero",
								"over the local ring eZ restricts to eU")
							localCommutative := b.Have(
								"the local ring at P is a commutative ring",
								"comm_ring_on(tensor_valuation_ring(K, P))",
								By(host, prime, At(localRing, K, P)))
							localProduct := b.Have(
								"over the local ring the products restrict",
								"site_restriction(tensor_valuation_ring(K, P), "+
									"    S, "+
									"    site_product(tensor_valuation_ring(K, P), modular_scale(d, X), modular_scale(e, Z)), "+
									"    site_product(tensor_valuation_ring(K, P), modular_scale(d, Y), modular_scale(e, U)))",
								By(
									dParts[2],
									eParts[2],
									At(
										tensor_restriction.ProductPreservesBothRestrictions.Read(localCommutative),
										S,
										b.TermAs[SiteTensor[Complex, B]]("modular_scale(d, X)"),
										b.TermAs[SiteTensor[Complex, B]]("modular_scale(d, Y)"),
										b.TermAs[SiteTensor[Complex, B]]("modular_scale(e, Z)"),
										b.TermAs[SiteTensor[Complex, B]]("modular_scale(e, U)"))))
							productsOver := At(productsOverK, K, P)
							scaledProducts := b.Have(
								"those products are the products over K scaled by de",
								"site_restriction(tensor_valuation_ring(K, P), "+
									"    S, "+
									"    modular_scale(d * e, site_product(complex_ring, X, Z)), "+
									"    modular_scale(d * e, site_product(complex_ring, Y, U)))",
								By(host, localProduct, productsOver, At(scaledProduct, d, e, X, Z), At(scaledProduct, d, e, Y, U)))
							isField := b.Have(
								"K is a field",
								"field_on(K)",
								By(host, number_field_places.IntegersSubring.At(K)))
							targets := b.Conjuncts(
								b.Have(
									"Y and U lie on the sites",
									"site_tensor_on(field_ring(K), S, Y) ∧ site_tensor_on(field_ring(K), S, U)",
									By(first, second, IntegralRestrictionDef)),
								"Y lies on the sites",
								"U lies on the sites")
							onProduct := b.Have(
								"the product of the targets lies on the sites",
								"site_tensor_on(field_ring(K), S, site_product(complex_ring, Y, U))",
								By(
									Normalized,
									host,
									targets[0],
									targets[1],
									At(site_tensor.ProductOn.Read(field.RingOn.Read(isField)), S, Y, U),
									productsOver))
							denominator := b.Have(
								"de is a nonzero element of K",
								"d * e ∈ K.carrier ∧ d * e ≠ &0",
								ByArith(
									isField,
									host,
									dParts[0],
									eParts[0],
									dParts[1],
									eParts[1],
									At(comm_ring.MulIn.Read(field.RingOn.Read(isField)), d, e),
									number_field_places.HostComplexArithmetic.At(K)))
							b.Show(
								"divide de back out",
								By(
									host,
									denominator,
									onProduct,
									scaledProducts,
									At(
										restoreDenominator,
										K,
										P,
										S,
										b.TermAs[SiteTensor[Complex, B]]("site_product(complex_ring, X, Z)"),
										b.TermAs[SiteTensor[Complex, B]]("site_product(complex_ring, Y, U)"),
										b.TermAs[Complex]("d * e"))))
						})),
					Case(
						"restrictions compose along Y and Z",
						Derive(func(b *Argument) {
							middle := b.Assume()
							b.Show(
								"chain the three runs of integral maps; U lies on the sites",
								By(first, middle, second, IntegralRestrictionDef, closure.ReflexiveTransitiveClosureTransitive))
						}))))
		})
	}),
})}
