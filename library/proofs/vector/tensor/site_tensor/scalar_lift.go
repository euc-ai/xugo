// scalar_lift.go — the tensors with their coefficients carried along a map
// of scalars: along a ring homomorphism the lift keeps a tensor on its sites
// and commutes with the unit, the diagonals, the products, the direct sums,
// the one-site maps and the restrictions; a map that undoes the homomorphism
// on the ring undoes the lift.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/registry"
)

// ScalarLiftOn — lifting the coefficients of a tensor along a ring homomorphism
// keeps it a tensor on the same sites: the labels are untouched, the homomorphism
// keeps every coefficient in the target ring, and it sends the padding zero to zero.
var ScalarLiftOn = scalarLiftOnThm{family.Add(registry.ProofEntry{
	Name: "ScalarLiftOn",
	Key:  "prop_6846ddd82d5e4f69",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(C). ∀J:set(B). ∀i:(A → C). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
			"site_tensor_on(R, J, T)",
		},
		Conclusion: "site_tensor_on(S, J, «Lift»(i, T))",
		Abbrev: Abbrev{
			{Name: "Lift", Text: "λi:(A → C). λT:site_tensor(A, B). " +
				"    site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[C]],
		J *Expr[Set[B]],
		i *Arrow[A, C],
		T *Expr[SiteTensor[A, B]],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		onT Fact,
	) {
		liftedFormat := a.Have(
			"the lift keeps the labels of T and applies i to each coefficient",
			"site_tensor_on(S, J, «Lift»(i, T)) ⇔ "+
				"finite(J) ∧ "+
				"(∀s:B. finite(T.labels(s))) ∧ "+
				"(∀s:B. s ∉ J ⇒ T.labels(s) = {λk:num. 0}) ∧ "+
				"(∀y:(B → num → num). "+
				"    y ∈ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ i(T.coeff(y)) ∈ S.carrier) ∧ "+
				"(∀y:(B → num → num). "+
				"    y ∉ indexed_functions(J, λs:B. λk:num. 0, T.labels) ⇒ i(T.coeff(y)) = S.zero)",
			By(
				SiteTensorOnDef.At(S, J, a.TermAs[SiteTensor[C, B]]("«Lift»(i, T)")),
				SiteLabelsDef,
				SiteCoeffDef))
		a.Show(
			"i keeps the coefficients in S and sends the padding zero of R to the zero of S",
			liftedFormat.Rw(),
			onT.Simp(Fwd(SiteTensorOnDef)),
			By(hom, onT, ring_homomorphism.MapIn.Read(hom), ring_homomorphism.MapZero.Read(hom)))
	}),
})}

// ScalarLiftUnitDiagonal — lifting coefficients along a ring homomorphism sends
// the unit tensor and every diagonal tensor of R to the same tensor over S, since
// the homomorphism keeps one and zero.
var ScalarLiftUnitDiagonal = scalarLiftUnitDiagonalThm{family.Add(registry.ProofEntry{
	Name: "ScalarLiftUnitDiagonal",
	Key:  "prop_e0d33cb870eb6a45",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(C). ∀J:set(B). ∀i:(A → C). ∀L:set(num → num).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
		},
		Conclusion: "«Lift»(i, site_unit(R)) = site_unit(S) ∧ " +
			"«Lift»(i, site_diagonal(R, J, L)) = site_diagonal(S, J, L)",
		Abbrev: Abbrev{
			{Name: "Lift", Text: "λi:(A → C). λT:site_tensor(A, B). " +
				"    site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[C]],
		J *Expr[Set[B]],
		i *Arrow[A, C],
		L *Expr[Set[Fun[Nat, Nat]]],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
	) {
		a.Show(
			"the unit and the diagonal have one and zero as their only coefficients",
			SplitConj(
				Case(
					"the unit: i sends the one at the empty word to one and zero to zero",
					Simp(
						Fwd(SiteUnitDef),
						Fwd(SiteLabelsDef),
						Fwd(SiteCoeffDef),
						Fwd(SiteTensorData.Ext),
						Fwd(SiteUnitDef.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B]()))),
					By(hom, ring_homomorphism.MapOne.Read(hom), ring_homomorphism.MapZero.Read(hom))),
				Case(
					"the diagonal: i sends one on the diagonal to one and zero off it to zero",
					Simp(
						Fwd(SiteDiagonalDef),
						Fwd(SiteLabelsDef),
						Fwd(SiteCoeffDef),
						Fwd(SiteTensorData.Ext),
						Fwd(SiteDiagonalDef.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B]()))),
					By(hom, ring_homomorphism.MapOne.Read(hom), ring_homomorphism.MapZero.Read(hom)))))
	}),
})}

// ScalarLiftProductSum — lifting coefficients along a ring homomorphism commutes
// with the tensor product and the direct sum of two tensors on the same sites: a
// product coefficient is a product of coefficients, which the homomorphism keeps,
// and a direct-sum coefficient is a coefficient of one summand or zero.
var ScalarLiftProductSum = scalarLiftProductSumThm{family.Add(registry.ProofEntry{
	Name: "ScalarLiftProductSum",
	Key:  "prop_49ce46715029ae00",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(C). ∀J:set(B). ∀i:(A → C). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
		},
		Conclusion: "«Lift»(i, site_product(R, T, U)) = site_product(S, «Lift»(i, T), «Lift»(i, U)) ∧ " +
			"«Lift»(i, site_direct_sum(R, J, T, U)) = site_direct_sum(S, J, «Lift»(i, T), «Lift»(i, U))",
		Abbrev: Abbrev{
			{Name: "Lift", Text: "λi:(A → C). λT:site_tensor(A, B). " +
				"    site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[C]],
		J *Expr[Set[B]],
		i *Arrow[A, C],
		T, U *Expr[SiteTensor[A, B]],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		onT, onU Fact,
	) {
		source := ring_homomorphism.Source.Read(hom)
		a.Show(
			"compare the coefficients of the two products and of the two sums",
			SplitConj(
				Case(
					"a product coefficient is a product of coefficients of T and U, which i keeps",
					Simp(
						Fwd(SiteProductDef),
						Fwd(SiteLabelsDef),
						Fwd(SiteCoeffDef),
						Fwd(SiteTensorData.Ext),
						Fwd(SiteProductDef.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B]()))),
					By(
						hom,
						source,
						onT,
						onU,
						ring_homomorphism.MapZero.Read(hom),
						ring_homomorphism.MapMul.Read(hom),
						Read(OnCoeffIn, source).At(J, T),
						Read(OnCoeffIn, source).At(J, U))),
				Case(
					"a direct-sum coefficient is a coefficient of one summand or the zero i keeps",
					Simp(
						Fwd(SiteDirectSumDef),
						Fwd(SiteLabelsDef),
						Fwd(SiteCoeffDef),
						Fwd(SiteTensorData.Ext),
						Fwd(SiteDirectSumDef.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B]()))),
					By(hom, ring_homomorphism.MapZero.Read(hom)))))
	}),
})}

// ScalarLiftMap — lifting coefficients along a ring homomorphism commutes with a
// one-site map: the lift of site_map(R, s, L, M, T) is the map at s by the lifted
// matrix applied to the lift of T, since each coefficient of the map is a finite
// sum of products, which the homomorphism keeps term by term.
var ScalarLiftMap = scalarLiftMapThm{family.Add(registry.ProofEntry{
	Name: "ScalarLiftMap",
	Key:  "prop_7054fe0b5b7512f9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀S:ring_ops(C). " +
			"∀J:set(B). " +
			"∀i:(A → C). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
			"site_tensor_on(R, J, T)",
			"∀v u:(num → num). M(v, u) ∈ R.carrier",
		},
		Conclusion: "«Lift»(i, site_map(R, s, L, M, T)) = " +
			"site_map(S, s, L, λv:(num → num). λu:(num → num). i(M(v, u)), «Lift»(i, T))",
		Abbrev: Abbrev{
			{Name: "Lift", Text: "λi:(A → C). λT:site_tensor(A, B). " +
				"    site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[C]],
		J *Expr[Set[B]],
		i *Arrow[A, C],
		s *Expr[B],
		L *Expr[Set[Fun[Nat, Nat]]],
		M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
		T *Expr[SiteTensor[A, B]],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		onT, entries Fact,
	) {
		source := ring_homomorphism.Source.Read(hom)
		finiteLabels := a.Have(
			"T has finitely many labels at s",
			"finite(T.labels(s))",
			By(onT, OnLabelsFinite.At(R, J, T, s)))
		coefficients := a.Have(
			"the coefficients of T lie in R",
			"∀z:(B → num → num). T.coeff(z) ∈ R.carrier",
			By(onT, source, Read(OnCoeffIn, source).At(J, T)))
		liftedSums := a.Have(
			"i carries each coefficient sum of the map to the sum of the lifted products",
			"∀y:(B → num → num). "+
				"    i(module_sum(R.add, "+
				"            R.zero, "+
				"            T.labels(s), "+
				"            λu:(num → num). R.mul(M(y(s), u), T.coeff(λt:B. COND(t = s, u, y(t)))))) = "+
				"    module_sum(S.add, "+
				"        S.zero, "+
				"        T.labels(s), "+
				"        λu:(num → num). S.mul(i(M(y(s), u)), i(T.coeff(λt:B. COND(t = s, u, y(t))))))",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				terms := b.Have(
					"each term of the sum lies in R",
					"∀u:(num → num). M(y(s), u) * T.coeff(λt:B. COND(t = s, u, y(t))) ∈ R.carrier",
					By(source, entries, coefficients, comm_ring.MulIn.Read(source)))
				sum := b.Have(
					"i is additive on the finite sum over the labels at s",
					"i(module_sum(R.add, "+
						"        R.zero, "+
						"        T.labels(s), "+
						"        λu:(num → num). R.mul(M(y(s), u), T.coeff(λt:B. COND(t = s, u, y(t)))))) = "+
						"module_sum(S.add, "+
						"    S.zero, "+
						"    T.labels(s), "+
						"    λu:(num → num). i(R.mul(M(y(s), u), T.coeff(λt:B. COND(t = s, u, y(t))))))",
					By(
						hom,
						finiteLabels,
						terms,
						ring_homomorphism.MapSum.Read(hom).At(
							b.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)"),
							b.TermAs[Fun[Fun[Nat, Nat], A]](
								"λu:(num → num). M(y(s), u) * T.coeff(λt:B. COND(t = s, u, y(t)))"))))
				products := b.Have(
					"i is multiplicative on each term",
					"∀u:(num → num). "+
						"    i(R.mul(M(y(s), u), T.coeff(λt:B. COND(t = s, u, y(t))))) = "+
						"    S.mul(i(M(y(s), u)), i(T.coeff(λt:B. COND(t = s, u, y(t)))))",
					By(hom, entries, coefficients, ring_homomorphism.MapMul.Read(hom)))
				b.Show(
					"the two sums agree term by term",
					By(
						sum,
						products,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[C]]("S.add"),
							b.TermAs[C]("S.zero"),
							b.TermAs[Set[Fun[Nat, Nat]]]("T.labels(s)"),
							b.TermAs[Fun[Fun[Nat, Nat], C]](
								"λu:(num → num). i(M(y(s), u) * T.coeff(λt:B. COND(t = s, u, y(t))))"),
							b.TermAs[Fun[Fun[Nat, Nat], C]](
								"λu:(num → num). i(M(y(s), u)) * i(T.coeff(λt:B. COND(t = s, u, y(t))))"))))
			}))
		a.Show(
			"the lifted map has the labels of the map, and its coefficients are the lifted sums",
			Simp(
				Fwd(SiteMapDef),
				Fwd(SiteLabelsDef),
				Fwd(SiteCoeffDef),
				Fwd(SiteTensorData.Ext),
				Fwd(SiteMapDef.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[B]()))),
			By(hom, liftedSums, ring_homomorphism.MapZero.Read(hom)))
	}),
})}

// ScalarLiftRestriction — lifting coefficients along a ring homomorphism keeps
// restrictions: a restriction is a chain of one-site maps, and the lift of each
// map is the map by the lifted matrix, whose entries lie in the target ring.
var ScalarLiftRestriction = scalarLiftRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ScalarLiftRestriction",
	Key:  "prop_e62b81ab8ef966fa",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(C). ∀J:set(B). ∀i:(A → C). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"ring_homomorphism(R, S, i)",
			"site_restriction(R, J, T, U)",
		},
		Conclusion: "site_restriction(S, J, «Lift»(i, T), «Lift»(i, U))",
		Abbrev: Abbrev{
			{Name: "Lift", Text: "λi:(A → C). λT:site_tensor(A, B). " +
				"    site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[RingOps[C]],
		J *Expr[Set[B]],
		i *Arrow[A, C],
		T, U *Expr[SiteTensor[A, B]],
		hom ring_homomorphism.RingHomomorphismFact[on.R, on.S],
		restriction Fact,
	) {
		source := ring_homomorphism.Source.Read(hom)
		localMap, localMapDef := a.LetAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]]("localMap",
			"λX Y:site_tensor(A, B). ∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
				"    s ∈ J ∧ finite(L) ∧ (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ X = site_map(R, s, L, M, Y)")
		sourceOn := a.Have(
			"the source tensor has the given sites",
			"site_tensor_on(R, J, U)",
			By(restriction, SiteRestrictionDef.At(R, J, T, U)))
		path := a.Have(
			"the restriction is a chain of local maps",
			"reflexive_transitive_closure(localMap, T, U)",
			localMapDef.Rw(),
			By(restriction, SiteRestrictionDef.At(R, J, T, U)))
		a.Cases(a.TermAs[Bool]("T = U"))
		a.When(
			"a lift of the source restricts to itself",
			func(b *Argument, same Fact) {
				liftedSourceOn := b.Have(
					"the lifted source has the same sites",
					"site_tensor_on(S, J, «Lift»(i, U))",
					By(hom, sourceOn, ScalarLiftOn.At(R, S, J, i, U)))
				b.Show(
					"use the identity restriction of the lifted source",
					same.Rw(),
					By(liftedSourceOn, RestrictionRefl.At(S, J, b.TermAs[SiteTensor[C, B]]("«Lift»(i, U)"))))
			})
		a.Otherwise(
			"lift each map in a nonempty restriction chain",
			func(b *Argument, distinct Fact) {
				nonemptyPath := b.Have(
					"the original chain contains a local map",
					"transitive_closure(localMap, T, U)",
					By(path, distinct, closure.ReflexiveTransitiveClosureDef.At(localMap, T, U)))
				invariant := b.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]](
					"λX Y:site_tensor(A, B). " +
						"    site_tensor_on(R, J, Y) ⇒ " +
						"    site_tensor_on(R, J, X) ∧ site_restriction(S, J, «Lift»(i, X), «Lift»(i, Y))")
				liftedPath := b.Have(
					"the target stays on the sites and the lifted chain is a restriction",
					"site_tensor_on(R, J, T) ∧ site_restriction(S, J, «Lift»(i, T), «Lift»(i, U))",
					ByInduction(closure.TransitiveClosureInduct.At(localMap, invariant, T, U),
						nonemptyPath, sourceOn,
						Case(
							"lift one local map: its lift is the map by the lifted matrix",
							Derive(func(c *Argument) {
								c.FixAs[SiteTensor[A, B]]("target")
								original := c.FixAs[SiteTensor[A, B]]("source")
								mapStep := c.Assume()
								sourceFormat := c.Assume()
								site, labels, entries, stepData := c.Obtain3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
									"read the site, labels and matrix of the map",
									"∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). "+
										"    s ∈ J ∧ "+
										"    finite(L) ∧ "+
										"    (∀v u:(num → num). M(v, u) ∈ R.carrier) ∧ "+
										"    target = site_map(R, s, L, M, source)",
									localMapDef.Rw(),
									By(mapStep))
								parts := c.Conjuncts(
									stepData,
									"the map site is active",
									"the new labels are finite",
									"the matrix entries belong to the source ring",
									"the map gives the target")
								active, finiteLabels, inR, gives := parts[0], parts[1], parts[2], parts[3]
								liftedSource := c.Have(
									"the lifted source has the same sites",
									"site_tensor_on(S, J, «Lift»(i, source))",
									By(hom, sourceFormat, ScalarLiftOn.At(R, S, J, i, original)))
								liftedMap := c.Have(
									"the lift of the map is the map by the lifted matrix",
									"«Lift»(i, site_map(R, s, L, M, source)) = "+
										"site_map(S, s, L, λv:(num → num). λu:(num → num). i(M(v, u)), «Lift»(i, source))",
									By(hom, sourceFormat, inR, ScalarLiftMap.At(R, S, J, i, site, labels, entries, original)))
								liftedEntries := c.Have(
									"the lifted matrix entries lie in S",
									"∀v u:(num → num). i(M(v, u)) ∈ S.carrier",
									By(hom, inR, ring_homomorphism.MapIn.Read(hom)))
								c.Show(
									"the mapped tensor stays on the sites, and its lift restricts to the lifted source",
									gives.Rw(),
									SplitConj(
										Case(
											"a one-site map keeps a tensor on the sites",
											By(
												source,
												sourceFormat,
												active,
												finiteLabels,
												inR,
												Read(MapOn, source).At(J, site, labels, entries, original))),
										Case(
											"the lifted map restricts to the lifted source",
											By(
												liftedSource,
												active,
												finiteLabels,
												liftedEntries,
												liftedMap,
												RestrictionRefl.At(S, J, c.TermAs[SiteTensor[C, B]]("«Lift»(i, source)")),
												RestrictionMap.At(
													S,
													J,
													site,
													labels,
													c.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], C]]("λv:(num → num). λu:(num → num). i(M(v, u))"),
													c.TermAs[SiteTensor[C, B]]("«Lift»(i, source)"),
													c.TermAs[SiteTensor[C, B]]("«Lift»(i, source)"))))))
							})),
						Case(
							"compose the lifted restrictions",
							Derive(func(c *Argument) {
								c.FixAs[SiteTensor[A, B]]("first")
								c.FixAs[SiteTensor[A, B]]("middle")
								c.FixAs[SiteTensor[A, B]]("last")
								halves := c.Assume()
								lastFormat := c.Assume()
								c.Show(
									"the lifted first tensor restricts from the lifted last tensor",
									By(
										halves,
										lastFormat,
										RestrictionTrans.At(S, J,
											c.TermAs[SiteTensor[C, B]]("«Lift»(i, first)"),
											c.TermAs[SiteTensor[C, B]]("«Lift»(i, middle)"),
											c.TermAs[SiteTensor[C, B]]("«Lift»(i, last)"))))
							})),
					))
				b.Show(
					"retain the lifted restriction",
					By(liftedPath))
			})
	}),
})}

// ScalarLiftInverse — lifting the coefficients of a tensor along i and then along
// a map j that undoes i on the ring gives the tensor back: the labels never
// change, and every coefficient lies in the ring, where j undoes i.
var ScalarLiftInverse = scalarLiftInverseThm{family.Add(registry.ProofEntry{
	Name: "ScalarLiftInverse",
	Key:  "prop_d2919fdd2682391c",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀i:(A → C). ∀j:(C → A). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"∀a:A. a ∈ R.carrier ⇒ j(i(a)) = a",
		},
		Conclusion: "«Lift»(j, «Lift»(i, T)) = T",
		Abbrev: Abbrev{
			{Name: "Lift", Text: "λi:(A → C). λT:site_tensor(A, B). " +
				"    site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		i *Arrow[A, C],
		j *Arrow[C, A],
		T *Expr[SiteTensor[A, B]],
		onT, undoes Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		a.Show(
			"the two lifts keep the labels, and j undoes i on every coefficient",
			Simp(Fwd(SiteTensorData.Ext)),
			SplitConj(
				Case(
					"both lifts keep the labels of T",
					Refl()),
				Case(
					"j undoes i on each coefficient of T",
					Funext(),
					Derive(func(b *Argument) {
						y := b.FixAs[Fun2[B, Nat, Nat]]("y")
						inR := b.Have(
							"the coefficient of T at y lies in R",
							"T.coeff(y) ∈ R.carrier",
							By(R, onT, OnCoeffIn.At(ring, J, T, y)))
						b.Show(
							"so j undoes i there",
							By(undoes.At(b.TermAs[A]("T.coeff(y)")), inR))
					}))))
	}),
})}
