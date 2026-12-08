// generic_lying_over.go — generic lying over: a finitely generated ring S[G]
// inside a finite extension of the fraction field of S lies over every
// maximal ideal of S outside one nonzero member of S.

package ring_away

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// GenericLyingOver — let S be a subring of a field L whose fraction field is
// a subfield K of L with L finite over K, and G a finite subset of L. Then
// some nonzero d ∈ S makes every maximal ideal m of S that misses d the trace
// S ∩ n of a maximal ideal n of S[G]. L has a finite basis E over K through
// one, and the coordinate φ at one is K-linear and fixes one. A common
// denominator d ∈ S of the coordinates of the products g·e, g in G and e in
// E, puts them in S_d = S[1/d], so the S_d-span W of E holds each g·e and is
// stable under G; W holds one, so it holds S[G], and φ carries W into S_d.
// Lying over along φ, from S[G] to S_d, at the maximal ideal m of S with d
// inverted, gives n.
var GenericLyingOver = genericLyingOverThm{family.Add(registry.ProofEntry{
	Name: "GenericLyingOver",
	Key:  "prop_a9e2ce50e75b931b",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S G:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subring(field_ring(L), S)",
			"fraction_field_carrier(restrict_ring(field_ring(L), K), S)",
			"finite_extension(L, K, L.carrier)",
			"finite(G)",
			"G ⊆ L.carrier",
		},
		Conclusion: "∃d:A. " +
			"    d ∈ S ∧ " +
			"    d ≠ L.zero ∧ " +
			"    (∀m:set(A). " +
			"        maximal_ideal(restrict_ring(field_ring(L), S), m) ∧ d ∉ m ⇒ " +
			"        ∃n:set(A). maximal_ideal(restrict_ring(field_ring(L), «SG»), n) ∧ S ∩ n = m)",
		Abbrev: Abbrev{
			{Name: "SG", Text: "generated_subring(field_ring(L), S, G)"},
			{Name: "away", Text: "λc:A. ring_away(field_ring(L), S, c)"},
			{Name: "scalarsK", Text: "restrict_ring(field_ring(L), K)"},
			{Name: "vectors", Text: "regular_module(field_ring(L))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K, S, G *Expr[Set[A]],
		subK, subring, fractions, finiteExtension, finiteG, gInL Fact,
	) {
		ring := field.RingOn.Read(L)
		fieldOps := a.TermAs[FieldOps[A]]("L")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		vectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»")
		one := a.TermAs[A]("L.one")

		// A finite basis E of L over K through one.
		overK := a.Have(
			"L is a vector space over K",
			"module_on(«scalarsK», «vectors»)",
			By(subK, field_extension.SubfieldScalars.Read(L).At(K)))
		kField := field.SubfieldRingSubfield.Read(L).At(K, K)
		oneAlone := a.Have(
			"one alone is independent over K, as it is not zero",
			"module_independent(«scalarsK», «vectors», {L.one})",
			BySets(
				subK,
				kField,
				At(
					linear_independence.IndependentInsertIff.Read(overK),
					a.TermAs[Fun[A, A]]("L.inv"),
					a.TermAs[Set[A]]("∅"),
					one),
				linear_independence.IndependentEmpty,
				submodule.SpanEmpty.Read(overK),
				field.OneNotZeroOn.Read(L),
				comm_ring.OneIn.Read(ring)))
		E, throughOne := a.ObtainAs[Set[A]](
			"so one lies in a basis E of L over K, finite as L is finite over K",
			"∃E:set(A). finite(E) ∧ L.one ∈ E ∧ module_basis(«scalarsK», «vectors», E)",
			BySets(
				subK,
				oneAlone,
				finiteExtension,
				kField,
				field_extension.FiniteExtensionDef,
				module_record.RestrictModuleCarrier.At(vectors),
				linear_independence.BasisExtends.Read(overK).At(
					a.TermAs[Fun[A, A]]("L.inv"), a.TermAs[Set[A]]("{L.one}")),
				module_dimension.FiniteDimensionalBasis.Read(overK)),
			Named("E"))
		basisParts := a.Conjuncts(
			throughOne,
			"E is finite",
			"one lies in E",
			"E is a basis of L over K")
		finiteE, oneInE, basis := basisParts[0], basisParts[1], basisParts[2]
		eInL := a.Have(
			"E lies in L",
			"E ⊆ L.carrier",
			By(basis, linear_independence.BasisInCarrier))

		// The coordinate φ at one.
		φ, φDef := a.LetAs[Fun[A, A]](
			"φ", "λv:A. module_basis_coordinates(«scalarsK», «vectors», E, v, L.one)")
		linear := a.Have(
			"φ is K-linear",
			"module_homomorphism(«scalarsK», «vectors», regular_module(«scalarsK»), φ)",
			By(finiteE, φDef, oneInE, basis, module_dimension.BasisCoordinateLinear.Read(overK).At(E, one)))
		onBasis := a.Have(
			"φ is one at one and zero at the other vectors of E",
			"∀e:A. e ∈ E ⇒ φ(e) = COND(e = L.one, L.one, L.zero)",
			Derive(func(b *Argument) {
				e := b.FixAs[A]("e")
				eInE := b.Assume()
				b.Show(
					"the coordinates of a basis vector are one at it and zero elsewhere",
					By(finiteE, φDef, eInE, basis, module_dimension.BasisCoordinateDelta.Read(overK).At(E, e)))
			}))

		// A common denominator d of the coordinates of the products g·e.
		P, PDef := a.LetAs[Set[A]]("P", "{g * e | g:A, e:A | g ∈ G ∧ e ∈ E}")
		C, CDef := a.LetAs[Set[A]](
			"C",
			"{module_basis_coordinates(«scalarsK», «vectors», E, v, e) | v:A, e:A | v ∈ P ∧ e ∈ E}")
		finiteP := a.Have(
			"there are finitely many products g·e",
			"finite(P)",
			By(
				finiteG,
				finiteE,
				PDef,
				finite_set.FiniteProductDependent.At(
					a.TermAs[Op[A]]("L.mul"), G, a.TermAs[Fun2[A, A, Bool]]("λg:A. E"))))
		finiteC := a.Have(
			"and finitely many coordinates of them",
			"finite(C)",
			By(
				finiteE,
				finiteP,
				CDef,
				finite_set.FiniteProductDependent.At(
					a.TermAs[Op[A]]("λv:A. λe:A. module_basis_coordinates(«scalarsK», «vectors», E, v, e)"),
					P,
					a.TermAs[Fun2[A, A, Bool]]("λv:A. E"))))
		pInL := a.Have(
			"the products g·e lie in L",
			"P ⊆ L.carrier",
			BySets(PDef, gInL, eInL, comm_ring.MulIn.Read(ring)))
		cInK := a.Have(
			"their coordinates lie in K",
			"C ⊆ K",
			BySets(CDef, pInL, finiteE, basis, At(module_dimension.BasisCoordinatesSpec.Read(overK), E)))
		d, cleared := a.ObtainAs[A](
			"K being the fraction field of S, one nonzero d of S clears every coordinate in C",
			"∃d:A. d ∈ S ∧ d ≠ L.zero ∧ image(L.mul(d), C) ⊆ S",
			By(
				subK,
				subring,
				fractions,
				finiteC,
				cInK,
				integral_element.SubfieldCommonDenominator.Read(L).At(K, S, C)),
			Named("d"))
		denominator := a.Conjuncts(
			cleared,
			"d lies in S",
			"d is not zero",
			"d clears C into S")
		dInS, nonzero, clears := denominator[0], denominator[1], denominator[2]
		a.Take(d)
		away := a.TermAs[Set[A]]("«away»(d)")
		awayRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), «away»(d))")
		sInK := a.Have(
			"S lies in K, its fraction field",
			"S ⊆ K",
			By(fractions, field.FractionFieldCarrierDef))
		awaySubring := a.Have(
			"S_d is a subring of L holding S",
			"S ⊆ «away»(d) ∧ subring(field_ring(L), «away»(d))",
			By(ring, subring, dInS, RingAwaySubring.At(fieldRing, S, d)))
		awayInK := a.Have(
			"S_d lies in K, which holds S and the inverse of d",
			"«away»(d) ⊆ K",
			BySets(
				subK,
				sInK,
				dInS,
				nonzero,
				field.SubfieldSubring.Read(L).At(K),
				field.SubfieldInv.At(fieldOps, K, d),
				field.SubfieldSubset.At(fieldOps, K),
				At(RingAwayLeast.Read(L), S, K, d)))
		cInAway := a.Have(
			"the coordinates in C lie in S_d, d times each lying in S",
			"C ⊆ «away»(d)",
			BySets(
				clears,
				cInK,
				subK,
				sInK,
				dInS,
				field.SubfieldSubset.At(fieldOps, K),
				At(RingAwayMember, fieldRing, S, d),
				comm_monoid.PowOneOn.Read(comm_ring.MulMonoidOn.Read(ring))))

		// The S_d-span W of E, stable under G.
		W, WDef := a.LetAs[Set[A]](
			"W", "module_span(restrict_ring(field_ring(L), «away»(d)), «vectors», E)")
		overAway := a.Have(
			"L is a module over S_d",
			"module_on(restrict_ring(field_ring(L), «away»(d)), «vectors»)",
			By(awaySubring, module.RegularModuleOverSubring.Read(ring).At(away)))
		spanFacts := a.Have(
			"W is an S_d-submodule of L holding E",
			"submodule(restrict_ring(field_ring(L), «away»(d)), «vectors», W) ∧ E ⊆ W",
			By(
				WDef,
				eInL,
				submodule.SpanSubmodule.Read(overAway).At(E),
				submodule.SubsetSpan.At(awayRing, vectors, E)))
		productsInW := a.Have(
			"W holds each product g·e, the sum over E of its coordinates times the vectors of E",
			"∀v:A. v ∈ P ⇒ v ∈ W",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				vInP := b.Assume()
				vInL := b.Have(
					"v lies in L, as P does",
					"v ∈ L.carrier",
					BySets(pInL, vInP))
				terms := b.Have(
					"each coordinate of v lies in S_d, so each term lies in W",
					"∀e:A. e ∈ E ⇒ module_basis_coordinates(«scalarsK», «vectors», E, v, e) * e ∈ W",
					BySets(CDef, vInP, cInAway, spanFacts, At(submodule.SubmoduleSmul, awayRing, vectors, W)))
				b.Show(
					"v is the sum of those terms",
					By(
						vInL,
						finiteE,
						basis,
						spanFacts,
						terms,
						At(module_dimension.BasisCoordinatesSpec.Read(overK), E, v),
						submodule.SubmoduleModuleSum.Read(overAway).At(
							W,
							E,
							b.TermAs[Fun[A, A]]("λe:A. module_basis_coordinates(«scalarsK», «vectors», E, v, e) * e"))))
			}))
		stable := a.Have(
			"each g of G multiplies W into W, multiplication by g being S_d-linear",
			"∀g w:A. g ∈ G ∧ w ∈ W ⇒ g * w ∈ W",
			Derive(func(b *Argument) {
				g := b.FixAs[A]("g")
				b.FixAs[A]("w")
				given := b.Conjuncts(
					b.Assume(),
					"g lies in G",
					"w lies in W")
				gm := b.MemberOf[on.L](g, b.Have(
					"g lies in L",
					"g ∈ L.carrier",
					BySets(given[0], gInL)))
				onE := b.Have(
					"g·E lies in W, each g·e lying in P",
					"image(L.mul(g), E) ⊆ W",
					BySets(PDef, productsInW, given[0]))
				b.Show(
					"so g·W lies in W",
					BySets(
						WDef,
						given[1],
						eInL,
						awaySubring,
						spanFacts,
						onE,
						field_extension.ScaleLinear.Read(L).At(away, gm),
						linear_independence.HomSpanInSubmodule.At(
							awayRing, vectors, vectors, b.TermAs[Fun[A, A]]("L.mul(g)"), E, W)))
			}))

		// S[G] lies in W.
		generated := a.Have(
			"W holds one, a vector of E, and S[G] lies in S_d[G], which holds S and G",
			"L.one ∈ W ∧ «SG» ⊆ generated_subring(field_ring(L), «away»(d), G)",
			BySets(
				subring,
				gInL,
				oneInE,
				awaySubring,
				spanFacts,
				algebraic_element.GeneratedSubringStructure.Read(L).At(S, G),
				algebraic_element.GeneratedSubringStructure.Read(L).At(away, G)))
		inW := a.Have(
			"so S[G] lies in W, a submodule over S_d holding one and stable under G",
			"«SG» ⊆ W",
			BySets(
				gInL,
				awaySubring,
				spanFacts,
				stable,
				generated,
				algebraic_element.GeneratedSubringInStableSubmodule.Read(L).At(away, G, W)))

		// φ carries W into S_d.
		awayLinear := a.Have(
			"φ is S_d-linear, S_d lying in K",
			"module_homomorphism(restrict_ring(field_ring(L), «away»(d)), "+
				"    «vectors», "+
				"    regular_module(«scalarsK»), "+
				"    φ)",
			By(
				linear,
				awaySubring,
				awayInK,
				module_homomorphism.HomRestrictSubring.At(
					fieldRing,
					vectors,
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«scalarsK»)"),
					φ,
					K,
					away)))
		awayClosed := a.Unfolded(awaySubring, comm_ring.SubringDef)
		awayModule := a.Have(
			"S_d is an S_d-submodule of K",
			"submodule(restrict_ring(field_ring(L), «away»(d)), regular_module(«scalarsK»), «away»(d))",
			Simp(Fwd(submodule.SubmoduleDef), Fwd(group.SubgroupDef)),
			By(awayClosed, awayInK))
		valuesOnE := a.Have(
			"φ takes E to zero and one, members of S_d",
			"image(φ, E) ⊆ «away»(d)",
			BySets(
				onBasis,
				awaySubring,
				comm_ring.SubringZero.At(fieldRing, away),
				comm_ring.SubringOne.At(fieldRing, away)))
		valuesOnW := a.Have(
			"so φ carries W into S_d",
			"image(φ, W) ⊆ «away»(d)",
			By(
				WDef,
				eInL,
				awayLinear,
				awayModule,
				valuesOnE,
				linear_independence.HomSpanInSubmodule.At(
					awayRing,
					vectors,
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«scalarsK»)"),
					φ,
					E,
					away)))

		// Lying over along φ.
		generatedRing := a.Have(
			"S[G] is a subring of L holding S",
			"subring(field_ring(L), «SG») ∧ S ⊆ «SG» ∧ «SG» ⊆ L.carrier",
			BySets(
				subring,
				gInL,
				algebraic_element.GeneratedSubringStructure.Read(L).At(S, G),
				comm_ring.SubringSubset.At(fieldRing, a.TermAs[Set[A]]("«SG»"))))
		into := a.Have(
			"φ carries S[G] into S_d",
			"∀x:A. x ∈ «SG» ⇒ φ(x) ∈ «away»(d)",
			BySets(inW, valuesOnW))
		additive := a.Have(
			"φ is additive on S[G]",
			"∀x y:A. x ∈ «SG» ∧ y ∈ «SG» ⇒ φ(x + y) = φ(x) + φ(y)",
			BySets(generatedRing, module_homomorphism.HomAdd.Read(linear)))
		sLinear := a.Have(
			"and S-linear, S lying in K",
			"∀s x:A. s ∈ S ∧ x ∈ «SG» ⇒ φ(s * x) = s * φ(x)",
			BySets(generatedRing, sInK, module_homomorphism.HomSmul.Read(linear)))
		lift := a.Have(
			"every maximal ideal m of S missing d is the trace of a maximal ideal of S[G]",
			Statement{
				Binders: "∀m:set(A).",
				Hypotheses: []string{
					"maximal_ideal(restrict_ring(field_ring(L), S), m)",
					"d ∉ m",
				},
				Conclusion: "∃n:set(A). maximal_ideal(restrict_ring(field_ring(L), «SG»), n) ∧ S ∩ n = m",
			},
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				given := b.Conjuncts(
					b.Assume(),
					"m is a maximal ideal of S",
					"m misses d")
				M := b.TermAs[Set[A]]("ring_away(field_ring(L), m, d)")
				extended := b.Conjuncts(
					GroupPremises(subring, dInS, given[0], given[1], MaximalIdealAway.Read(L).At(S, m, d)),
					"m with d inverted is a maximal ideal of S_d",
					"whose trace on S is m")
				ideal := b.Have(
					"it is an ideal of S_d holding m and missing one",
					"ring_ideal(restrict_ring(field_ring(L), «away»(d)), ring_away(field_ring(L), m, d)) ∧ "+
						"m ⊆ ring_away(field_ring(L), m, d) ∧ "+
						"L.one ∉ ring_away(field_ring(L), m, d)",
					BySets(
						extended[0],
						extended[1],
						ring_ideal.MaximalIdealIdeal.At(awayRing, M),
						ring_ideal.MaximalIdealProper.At(awayRing, M)))
				b.Show(
					"lying over along φ, from S[G] to S_d, at m with d inverted",
					By(
						subring,
						awaySubring,
						generatedRing,
						into,
						additive,
						sLinear,
						oneInE,
						onBasis.At(one),
						given[0],
						ideal,
						ring_ideal.LyingOverLinearMap.Read(ring).At(S, away, a.TermAs[Set[A]]("«SG»"), m, M, φ)))
			}))
		a.Show(
			"d is a nonzero member of S under which every maximal ideal of S missing it lifts",
			By(dInS, nonzero, lift))
	}),
})}
