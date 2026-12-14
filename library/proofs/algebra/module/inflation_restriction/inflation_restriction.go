// The inflation–restriction sequence. On the host type of functions on
// sequences it is exact by induction on the degree, degree one directly and
// each later degree by the shift; a module of any type is carried there as
// constant functions and the sequence brought back across the coefficient
// isomorphism. Along an onto homomorphism it is carried from the quotient by
// the kernel, and when the subgroup has no cohomology up to n inflation is a
// bijection in degree n.

package inflation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// sameHostInflationRestrictionExact — inflation–restriction for a module
// whose vectors are functions on sequences, by induction on the degree:
// degree one by crossed maps, each later degree by the shift through the
// coinduced module, carried into the same type so the induction runs over
// one type of modules.
var sameHostInflationRestrictionExact = sameHostInflationRestrictionExactThm{family.Add(registry.ProofEntry{
	Name: "sameHostInflationRestrictionExact",
	Key:  "prop_40aa8d9be43257d",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A,(num→C)→B). " +
			"∀act:(C→((num→C)→B)→((num→C)→B)). " +
			"∀H:set(C). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module(R,G,M,act)",
			"normal_subgroup(G,H)",
			"0<n",
			"∀j:num. 0<j ∧ j<n ⇒ cocycles(«cochainsOfSubgroup»,j)=coboundaries(«cochainsOfSubgroup»,j)",
		},
		Conclusion: "group_module(R,quotient_group(G,H),«invariants»,coset_action(act)) ∧ " +
			"injective_on(cohomology(«cochainsOfQuotient»,n),cohomology_map(«cochains»,«inflation»,n)) ∧ " +
			"exact_at( " +
			"    coboundaries(«cochainsOfSubgroup»,n),cohomology(«cochainsOfQuotient»,n),cohomology(«cochains»,n),cohomology_map(«cochains»,«inflation»,n),cohomology_map( " +
			"        «cochainsOfSubgroup»,«restriction»,n))",
		Abbrev: Abbrev{
			{Name: "sameHostFixedVectors", Text: "group_invariants( " +
				"    restrict_group(G,H),«coinducedRecord».carrier,«coinducedStepAction»)"},
			{Name: "sameHostFixedModule", Text: "restrict_module(«coinducedRecord»,«sameHostFixedVectors»)"},
			{Name: "sameHostFixedCochains", Text: "group_cochain_complex( " +
				"    R,quotient_group(G,H),«sameHostFixedModule»,coset_action(«coinducedStepAction»))"},
			{Name: "shiftedCoefficients", Text: "restrict_module(«coinducedRecord»,group_kernel( " +
				"        M.zero,«coinducedRecord».carrier,«sameHostEvaluation»))"},
			{Name: "projectShifted", Text: "λx:((num→C)→B). " +
				"    «coinducedRecord».add(x,«coinducedRecord».neg(«sameHostEmbedding»(«sameHostEvaluation»(x))))"},
			{Name: "shiftedAction", Text: "λh:C. λx:((num→C)→B). «projectShifted»(«coinducedStepAction»(h,x))"},
			{Name: "sameHostGroupCochains", Text: "group_cochain_complex( " +
				"    R,G,«coinducedRecord»,«coinducedStepAction»)"},
			{Name: "sameHostSubgroupCochains", Text: "group_cochain_complex( " +
				"    R,restrict_group(G,H),«coinducedRecord»,«coinducedStepAction»)"},
			{Name: "cochains", Text: "group_cochain_complex(R,G,M,act)"},
			{Name: "cochainsOfSubgroup", Text: "group_cochain_complex(R,restrict_group(G,H),M,act)"},
			{Name: "invariants", Text: "restrict_module( " +
				"    M,group_invariants(restrict_group(G,H),M.carrier,act))"},
			{Name: "cochainsOfQuotient", Text: "group_cochain_complex( " +
				"    R,quotient_group(G,H),«invariants»,coset_action(act))"},
			{Name: "inflation", Text: "λd:num. group_cochain_pullback(G,M,coset_map(G.mul,H),d)"},
			{Name: "restriction", Text: "λd:num. group_cochain_pullback(restrict_group(G,H),M,λx:C. x,d)"},
			{Name: "shiftedAmbientCochains", Text: "group_cochain_complex( " +
				"    R,G,«shiftedCoefficients»,«shiftedAction»)"},
			{Name: "shiftedSubgroupCochains", Text: "group_cochain_complex( " +
				"    R,restrict_group(G,H),«shiftedCoefficients»,«shiftedAction»)"},
			{Name: "shiftedInvariants", Text: "restrict_module(«shiftedCoefficients»,group_invariants( " +
				"        restrict_group(G,H),«shiftedCoefficients».carrier,«shiftedAction»))"},
			{Name: "shiftedQuotientCochains", Text: "group_cochain_complex( " +
				"    R,quotient_group(G,H),«shiftedInvariants»,coset_action(«shiftedAction»))"},
			{Name: "shiftedInflation", Text: "λd:num. " +
				"    group_cochain_pullback(G,«shiftedCoefficients»,coset_map(G.mul,H),d)"},
			{Name: "shiftedRestriction", Text: "λd:num. " +
				"    group_cochain_pullback(restrict_group(G,H),«shiftedCoefficients»,λx:C. x,d)"},
			{Name: "shiftInclude", Text: "λd:num. λu:((num→C)→((num→C)→B)). λt:(num→C). " +
				"    «sameHostEmbedding»(u(t))"},
			{Name: "shiftProject", Text: "λd:num. λu:((num→C)→((num→C)→B)). λt:(num→C). " +
				"    «projectShifted»(u(t))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type Vectors = Fun[Fun[Nat, C], B]
		positiveDegrees := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀G:group_ops(C). " +
				"∀H:set(C). " +
				"∀k:num. " +
				"∀M:module_ops(A, (num → C) → B). " +
				"∀act:(C → ((num → C) → B) → (num → C) → B).",
			Hypotheses: []string{
				"group_module(R, G, M, act)",
				"normal_subgroup(G, H)",
				"∀j:num. " +
					"    0 < j ∧ j < k + 1 ⇒ cocycles(«cochainsOfSubgroup», j) = coboundaries(«cochainsOfSubgroup», j)",
			},
			Conclusion: "injective_on(cohomology(«cochainsOfQuotient», k + 1), " +
				"    cohomology_map(«cochains», «inflation», k + 1)) ∧ " +
				"exact_at(coboundaries(«cochainsOfSubgroup», k + 1), " +
				"    cohomology(«cochainsOfQuotient», k + 1), " +
				"    cohomology(«cochains», k + 1), " +
				"    cohomology_map(«cochains», «inflation», k + 1), " +
				"    cohomology_map(«cochainsOfSubgroup», «restriction», k + 1))",
		}, func(a *Argument, R *Expr[RingOps[A]], G *Expr[GroupOps[C]], H *Expr[Set[C]]) {
			a.Induct("k")
			a.Base(
				"degree one is the crossed-map computation",
				func(b *Argument) {
					M := b.FixAs[ModuleOps[A, Vectors]]("M")
					act := b.FixAs[Fun2[C, Vectors, Vectors]]("act")
					given := b.Assume()
					b.Show(
						"apply degree-one inflation–restriction",
						Simp(Fwd(nat_arith.AddLeftZeroClause)),
						By(given, At(oneInflationRestrictionExact, R, G, M, act, H)))
				})
			a.Step(
				"shift along a coinduced coefficient module",
				func(b *Argument, previous Fact) {
					M := b.FixAs[ModuleOps[A, Vectors]]("M")
					act := b.FixAs[Fun2[C, Vectors, Vectors]]("act")
					given := b.Conjuncts(
						b.Assume(),
						"the coefficient action",
						"the normal subgroup",
						"vanishing below the successor degree")
					d := b.TermAs[Nat]("k+1")
					next := b.TermAs[Nat]("(k+1)+1")
					positive := b.Have(
						"the preceding degree is positive",
						"0<k+1",
						ByArith())
					nextPositive := b.Have(
						"the current degree is positive",
						"0<(k+1)+1",
						ByArith())
					successor := b.Have(
						"express the successor with addition",
						"suc(k)+1=(k+1)+1",
						By(Normalized, nat_arith.Add1.At(b.TermAs[Nat]("k"))))
					oneBelow := b.Have(
						"degree one is strictly below the current degree",
						"0<1 ∧ 1<suc(k)+1",
						ByArith(positive, successor))
					firstVanishes := b.Have(
						"the subgroup has no first cohomology",
						"cocycles(«cochainsOfSubgroup»,1)=coboundaries(«cochainsOfSubgroup»,1)",
						By(oneBelow, given[2].At(b.Ctx().Nat(1))))
					shift := b.Have(
						"use the same-host coinduced coefficient row",
						"group_module_homomorphism(R,G,M,act,«coinducedRecord»,«coinducedStepAction»,«sameHostEmbedding») ∧ "+
							"group_module_homomorphism( "+
							"    R,G,«coinducedRecord»,«coinducedStepAction»,«shiftedCoefficients»,«shiftedAction»,«projectShifted») ∧ "+
							"short_exact_modules( "+
							"    R,M,«coinducedRecord»,«shiftedCoefficients»,«sameHostEmbedding»,«projectShifted») ∧ "+
							"group_module(R,G,«shiftedCoefficients»,«shiftedAction») ∧ "+
							"(∀m:num. 0<m ⇒ cocycles(«sameHostGroupCochains»,m)=coboundaries(«sameHostGroupCochains»,m)) ∧ "+
							"(∀m:num. "+
							"    0<m ⇒ cocycles(«sameHostSubgroupCochains»,m)=coboundaries(«sameHostSubgroupCochains»,m)) ∧ "+
							"(∀m:num. 0<m ⇒ cocycles(«sameHostFixedCochains»,m)=coboundaries(«sameHostFixedCochains»,m))",
						By(given[0], given[1], At(sameHostInflationShiftRow, R, G, M, act, H)))
					row := b.Conjuncts(
						shift,
						"equivariant inclusion",
						"equivariant projection",
						"short exact coefficient row",
						"shifted group module",
						"middle acyclic over G",
						"middle acyclic over H",
						"fixed middle acyclic over the quotient")
					P := b.TermAs[ModuleOps[A, Vectors]]("«coinducedRecord»")
					N := b.TermAs[ModuleOps[A, Vectors]]("«shiftedCoefficients»")
					beta := b.TermAs[Fun2[C, Vectors, Vectors]]("«coinducedStepAction»")
					gamma := b.TermAs[Fun2[C, Vectors, Vectors]]("«shiftedAction»")
					i := b.TermAs[Fun[Vectors, Vectors]]("«sameHostEmbedding»")
					p := b.TermAs[Fun[Vectors, Vectors]]("«projectShifted»")
					subgroupRow := b.Have(
						"the subgroup cochain complexes form a short exact row",
						"short_exact_cochain_complexes( "+
							"    R,«cochainsOfSubgroup»,«sameHostSubgroupCochains»,«shiftedSubgroupCochains»,«shiftInclude»,«shiftProject»)",
						By(
							row[0],
							row[1],
							row[2],
							given[1],
							firstVanishes,
							At(inflationRestrictionExactCochainRows, R, G, M, act, P, beta, N, gamma, H, i, p)))
					vanishShifted := b.Have(
						"shift subgroup vanishing down one degree",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"0 < j",
								"j < k + 1",
							},
							Conclusion: "cocycles(«shiftedSubgroupCochains», j) = coboundaries(«shiftedSubgroupCochains», j)",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							low := c.Assume()
							successorJ := c.TermAs[Nat]("j+1")
							ancestor := c.Have(
								"the successor remains below the original degree",
								"0<j+1 ∧ j+1<suc(k)+1",
								ByArith(low, successor))
							c.Show(
								"the connecting map is one-to-one into the vanishing degree j+1",
								By(
									GroupPremises(low, row[5].At(j)),
									GroupPremises(ancestor, given[2].At(successorJ)),
									c.Unfolded(
										cohomology_long_exact.CoconnectingVanishing.Read(subgroupRow).AsFact().At(j),
										cochain_complex.CochainExactAtDef)))
						}))
					previousExact := b.Have(
						"apply induction to the shifted coefficients",
						"injective_on(cohomology(«shiftedQuotientCochains»,k+1),cohomology_map( "+
							"        «shiftedAmbientCochains»,«shiftedInflation»,k+1)) ∧ "+
							"exact_at( "+
							"    coboundaries(«shiftedSubgroupCochains»,k+1),cohomology(«shiftedQuotientCochains»,k+1),cohomology(«shiftedAmbientCochains»,k+1),cohomology_map(«shiftedAmbientCochains»,«shiftedInflation»,k+1),cohomology_map( "+
							"        «shiftedSubgroupCochains»,«shiftedRestriction»,k+1))",
						By(row[3], given[1], vanishShifted, previous.At(N, gamma)))
					b.Show(
						"carry exactness through the connecting isomorphisms",
						By(
							successor,
							positive,
							nextPositive,
							row[0],
							row[1],
							row[2],
							given[1],
							firstVanishes,
							previousExact,
							row[4].At(d),
							row[4].At(next),
							row[5].At(d),
							row[6].At(next),
							At(inflationRestrictionDegreeShift, R, G, M, act, P, beta, N, gamma, H, i, p, d)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, Vectors]],
			act *Arrow2[C, Vectors, Vectors],
			H *Expr[Set[C]],
			n *Expr[Nat],
			given Fact,
		) {
			facts := a.Conjuncts(
				given,
				"ambient group module",
				"normal subgroup",
				"positive degree",
				"subgroup vanishing below this degree")
			nonzero := a.Have(
				"the degree is nonzero",
				"n≠0",
				ByArith(facts[2]))
			k, degree := a.ObtainAs[Nat](
				"write the degree as a successor",
				"∃k:num. n=k+1",
				By(nonzero, nat_arith.NonzeroIsSucc.At(n)))
			a.Show(
				"combine quotient equivariance with positive-degree exactness",
				By(
					given,
					degree,
					At(positiveDegrees, R, G, H, k, M, act),
					At(group_module.QuotientInvariantsModule, R, G, M, act, H)))
		})
	}),
})}

// InflationRestrictionQuotient — for a normal subgroup H with no
// cohomology in the degrees strictly between 0 and n, inflation from G/H,
// with values in the invariants of H, is one-to-one in degree n and its
// image is the kernel of restriction to H. The module is carried to
// constant functions on sequences, where the sequence is exact by induction
// on the degree, and back.
var InflationRestrictionQuotient = inflationRestrictionQuotientThm{family.Add(registry.ProofEntry{
	Name: "InflationRestrictionQuotient",
	Key:  "prop_801bc64cc03cc0e3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"normal_subgroup(G, H)",
			"0 < n",
			"∀i:num. 0 < i ∧ i < n ⇒ cocycles(«cochainsOfSubgroup», i) = coboundaries(«cochainsOfSubgroup», i)",
		},
		Conclusion: "group_module(R, quotient_group(G, H), «invariants», coset_action(act)) ∧ " +
			"injective_on(cohomology(«cochainsOfQuotient», n), cohomology_map(«cochains», «inflation», n)) ∧ " +
			"exact_at(coboundaries(«cochainsOfSubgroup», n), " +
			"    cohomology(«cochainsOfQuotient», n), " +
			"    cohomology(«cochains», n), " +
			"    cohomology_map(«cochains», «inflation», n), " +
			"    cohomology_map(«cochainsOfSubgroup», «restriction», n))",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "cochainsOfSubgroup", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "invariants", Text: "restrict_module(M, " +
				"    group_invariants(restrict_group(G, H), M.carrier, act))"},
			{Name: "cochainsOfQuotient", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «invariants», " +
				"    coset_action(act))"},
			{Name: "inflation", Text: "λm:num. group_cochain_pullback(G, M, coset_map(G.mul, H), m)"},
			{Name: "restriction", Text: "λm:num. group_cochain_pullback(restrict_group(G, H), M, λx:C. x, m)"},
			{Name: "embed", Text: "λx:B. λt:(num→C). x"},
			{Name: "evaluate", Text: "λu:((num→C)→B). u(λj:num. G.one)"},
			{Name: "sequence coefficients", Text: "mk_module( " +
				"    λx:((num→C)→B). λy:((num→C)→B). «embed»(M.add(«evaluate»(x),«evaluate»(y))), " +
				"    «embed»(M.zero), " +
				"    λx:((num→C)→B). «embed»(M.neg(«evaluate»(x))), " +
				"    λr:A. λx:((num→C)→B). «embed»(M.smul(r,«evaluate»(x))), " +
				"    λx:((num→C)→B). «evaluate»(x) ∈ M.carrier ∧ «embed»(«evaluate»(x)) = x)"},
			{Name: "sequence action", Text: "λh:C. λx:((num→C)→B). «embed»(act(h,«evaluate»(x)))"},
			{Name: "sequence fixed", Text: "restrict_module(«sequence coefficients», " +
				"    group_invariants(restrict_group(G,H),«sequence coefficients».carrier,«sequence action»))"},
			{Name: "sequence G", Text: "group_cochain_complex(R,G,«sequence coefficients»,«sequence action»)"},
			{Name: "sequence H", Text: "group_cochain_complex( " +
				"    R,restrict_group(G,H),«sequence coefficients»,«sequence action»)"},
			{Name: "sequence Q", Text: "group_cochain_complex( " +
				"    R,quotient_group(G,H),«sequence fixed»,coset_action(«sequence action»))"},
			{Name: "sequence inflate", Text: "cohomology_map( " +
				"    «sequence G»,λm:num. group_cochain_pullback(G,«sequence coefficients»,coset_map(G.mul,H),m),n)"},
			{Name: "sequence restrict", Text: "cohomology_map( " +
				"    «sequence H»,λm:num. group_cochain_pullback(restrict_group(G,H),«sequence coefficients»,λx:C. x,m),n)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		n *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the group module",
			"the normal subgroup",
			"positive degree",
			"vanishing below n on the subgroup")
		type Seq = Fun[Fun[Nat, C], B]
		N := b.TermAs[ModuleOps[A, Seq]]("«sequence coefficients»")
		β := b.TermAs[Fun2[C, Seq, Seq]]("«sequence action»")
		in := b.TermAs[Fun[B, Seq]]("«embed»")
		out := b.TermAs[Fun[Seq, B]]("«evaluate»")
		Hgroup := b.TermAs[GroupOps[C]]("restrict_group(G,H)")
		inOut := b.Have(
			"evaluation retracts the constant-sequence embedding",
			"∀u:B. «evaluate»(«embed»(u)) = u",
			StripQuant(),
			Refl())
		outIn := b.Have(
			"the constant-sequence embedding retracts evaluation on the transported carrier",
			"∀v:((num→C)→B). v ∈ «sequence coefficients».carrier ⇒ «embed»(«evaluate»(v)) = v",
			Simp(Fwd(module_record.ModCarrierDef)),
			BySets())
		iso := b.Conjuncts(
			b.Have(
				"the embedding and evaluation are equivariant coefficient maps",
				"group_module_homomorphism(R,G,M,act,«sequence coefficients»,«sequence action»,«embed») ∧ "+
					"group_module_homomorphism(R,G,«sequence coefficients»,«sequence action»,M,act,«evaluate»)",
				By(h[0], inOut, At(group_module.GroupModuleEmbeddingTransport, R, G, M, act, in, out))),
			"the embedding is a homomorphism of modules of G",
			"and so is evaluation")
		sequenceModule := group_module.GroupModuleHomTarget.Read(iso[0])
		sub := b.Have(
			"the normal subgroup is a subgroup",
			"subgroup(G,H)",
			By(h[1], group.NormalSubgroupSubgroup.At(G, H)))
		restrict := b.Have(
			"the two maps are equivariant for the subgroup",
			"group_module_homomorphism( "+
				"    R,restrict_group(G,H),M,act,«sequence coefficients»,«sequence action»,«embed») ∧ "+
				"group_module_homomorphism( "+
				"    R,restrict_group(G,H),«sequence coefficients»,«sequence action»,M,act,«evaluate»)",
			By(
				iso[0],
				iso[1],
				sub,
				At(group_module.GroupModuleHomRestrict, R, G, M, act, N, β, in, H),
				At(group_module.GroupModuleHomRestrict, R, G, N, β, M, act, out, H)))
		vanish := b.Have(
			"the transported subgroup cohomology vanishes in the same range",
			"∀i:num. 0 < i ∧ i < n ⇒ cocycles(«sequence H»,i) = coboundaries(«sequence H»,i)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Show(
					"the coefficient isomorphism transfers acyclicity at degree i",
					By(
						c.Assume(),
						h[3].At(i),
						restrict,
						outIn,
						At(group_cohomology.SplitCoefficientAcyclicity, R, Hgroup, M, N, act, β, in, out, i)))
			}))
		sameHost := b.Have(
			"inflation and restriction are exact for the sequence coefficients",
			"injective_on(cohomology(«sequence Q»,n),«sequence inflate») ∧ "+
				"exact_at( "+
				"    coboundaries(«sequence H»,n),cohomology(«sequence Q»,n),cohomology(«sequence G»,n),«sequence inflate»,«sequence restrict»)",
			By(sequenceModule, h[1], h[2], vanish, At(sameHostInflationRestrictionExact, R, G, N, β, H, n)))
		fixed := b.Have(
			"the original invariant coefficients are a quotient module",
			"group_module(R,quotient_group(G,H),«invariants»,coset_action(act))",
			By(h[0], h[1], At(group_module.QuotientInvariantsModule, R, G, M, act, H)))
		b.Show(
			"return the exact sequence to the original coefficients",
			By(
				fixed,
				iso[0],
				iso[1],
				inOut,
				outIn,
				h[1],
				sameHost,
				At(inflationRestrictionAcrossCoefficients, R, G, M, N, act, β, H, in, out, n)))
	}),

	Reading: "The hypothesis on the degrees strictly between 0 and n is empty at n = " +
		"1. Normality is what makes the invariants a module of the quotient and inflation " +
		"defined. The maps on cohomology are cohomology_map of the two pullbacks, " +
		"inflation along the coset map and restriction along the inclusion; the zero class " +
		"of the subgroup is its set of coboundaries. The degree n is positive: at n = 0 " +
		"inflation is onto the invariants of the whole group while restriction is injective.",
})}

// InflationRestrictionExact — inflation along an onto homomorphism φ: G → Q,
// with values in the invariants of its kernel N, is one-to-one and its image
// is the kernel of restriction to N, in each degree n > 0 below which N has
// no cohomology. φ induces an isomorphism ψ of G/N with Q, and pulling back
// along ψ⁻¹ carries the cohomology of G/N bijectively to that of Q, turning
// inflation along the projection into inflation along φ.
var InflationRestrictionExact = inflationRestrictionExactThm{family.Add(registry.ProofEntry{
	Name: "InflationRestrictionExact",
	Key:  "prop_b675411df4fe9254",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀Q:group_ops(D). " +
			"∀φ:(C → D). " +
			"∀N:set(C). " +
			"∀α:(D → B → B). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"group_homomorphism(G, Q, φ)",
			"image(φ, G.carrier) = Q.carrier",
			"group_kernel(Q.one, G.carrier, φ) = N",
			"∀g:C. ∀x:B. " +
				"    g ∈ G.carrier ∧ x ∈ group_invariants(restrict_group(G, N), M.carrier, act) ⇒ " +
				"    α(φ(g), x) = act(g, x)",
			"0 < n",
			"∀i:num. 0 < i ∧ i < n ⇒ cocycles(«cochainsOfKernel», i) = coboundaries(«cochainsOfKernel», i)",
		},
		Conclusion: "group_module(R, Q, «invariants», α) ∧ " +
			"injective_on(cohomology(«cochainsOfImage», n), cohomology_map(«cochains», «inflation», n)) ∧ " +
			"exact_at(coboundaries(«cochainsOfKernel», n), " +
			"    cohomology(«cochainsOfImage», n), " +
			"    cohomology(«cochains», n), " +
			"    cohomology_map(«cochains», «inflation», n), " +
			"    cohomology_map(«cochainsOfKernel», «restriction», n))",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "cochainsOfKernel", Text: "group_cochain_complex(R, restrict_group(G, N), M, act)"},
			{Name: "invariants", Text: "restrict_module(M, " +
				"    group_invariants(restrict_group(G, N), M.carrier, act))"},
			{Name: "cochainsOfImage", Text: "group_cochain_complex(R, Q, «invariants», α)"},
			{Name: "inflation", Text: "λm:num. group_cochain_pullback(G, M, φ, m)"},
			{Name: "restriction", Text: "λm:num. group_cochain_pullback(restrict_group(G, N), M, λx:C. x, m)"},
			{Name: "cochainsOfQuotient", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, N), " +
				"    «invariants», " +
				"    coset_action(act))"},
			{Name: "inflationOfQuotient", Text: "λm:num. group_cochain_pullback(G, M, coset_map(G.mul, N), m)"},
			{Name: "ψ⁻¹", Text: "inverse_on(quotient_group(G, N).carrier, induced_map(φ))"},
			{Name: "down", Text: "λm:num. group_cochain_pullback(Q, «invariants», «ψ⁻¹», m)"},
			{Name: "up", Text: "λm:num. " +
				"    group_cochain_pullback(quotient_group(G, N), «invariants», induced_map(φ), m)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		Q *Expr[GroupOps[D]],
		φ *Arrow[C, D],
		N *Expr[Set[C]],
		α *Arrow2[D, B, B],
		n *Expr[Nat],
		acted, hom, onto, kernel, compatible, positive, vanishing Fact,
	) {
		type Cochain = Fun[Fun[Nat, C], B]
		type QuotientCochain = Fun[Fun[Nat, Set[C]], B]
		type ImageCochain = Fun[Fun[Nat, D], B]
		GN := a.TermAs[GroupOps[Set[C]]]("quotient_group(G, N)")
		I := a.TermAs[ModuleOps[A, B]]("«invariants»")
		cosetAct := a.TermAs[Fun2[Set[C], B, B]]("coset_action(act)")
		ψ := a.TermAs[Fun[Set[C], D]]("induced_map(φ)")
		ψInverse := a.TermAs[Fun[D, Set[C]]]("«ψ⁻¹»")
		π := a.TermAs[Fun[C, Set[C]]]("coset_map(G.mul, N)")
		identityD := a.TermAs[Fun[D, D]]("λq:D. q")
		identityN := a.TermAs[Fun[Set[C], Set[C]]]("λx:set(C). x")
		quotientCarrier := a.TermAs[Set[Set[C]]]("quotient_group(G, N).carrier")
		carrier := a.TermAs[Set[C]]("G.carrier")
		ambientCochains := a.TermAs[chain_complex.ComplexOps[A, Cochain]]("«cochains»")
		kernelCochains := a.TermAs[chain_complex.ComplexOps[A, Cochain]]("«cochainsOfKernel»")
		imageCochains := a.TermAs[chain_complex.ComplexOps[A, ImageCochain]]("«cochainsOfImage»")
		downMap := a.TermAs[Fun2[Nat, QuotientCochain, ImageCochain]]("«down»")
		upMap := a.TermAs[Fun2[Nat, ImageCochain, QuotientCochain]]("«up»")
		inflationMap := a.TermAs[Fun2[Nat, ImageCochain, Cochain]]("«inflation»")
		quotientInflation := a.TermAs[Fun2[Nat, QuotientCochain, Cochain]]("«inflationOfQuotient»")
		restrictionMap := a.TermAs[Fun2[Nat, Cochain, Cochain]]("«restriction»")
		groupG := group_homomorphism.Source.Read(hom)
		action := group_module.GroupModuleAction.Read(acted)
		normal := a.Have(
			"the kernel N is normal",
			"normal_subgroup(G, N)",
			By(Normalized, hom, kernel, group_homomorphism.KernelNormal.At(G, Q, φ)))
		sub := a.Have(
			"so a subgroup",
			"subgroup(G, N)",
			By(group.NormalSubgroupSubgroup.Read(normal)))
		quotientRow := a.Conjuncts(
			a.Have(
				"inflation–restriction holds for the quotient by N",
				"group_module(R, quotient_group(G, N), «invariants», coset_action(act)) ∧ "+
					"injective_on(cohomology(«cochainsOfQuotient», n), "+
					"    cohomology_map(«cochains», «inflationOfQuotient», n)) ∧ "+
					"exact_at(coboundaries(«cochainsOfKernel», n), "+
					"    cohomology(«cochainsOfQuotient», n), "+
					"    cohomology(«cochains», n), "+
					"    cohomology_map(«cochains», «inflationOfQuotient», n), "+
					"    cohomology_map(«cochainsOfKernel», «restriction», n))",
				By(acted, normal, positive, vanishing, InflationRestrictionQuotient.At(R, G, M, act, N, n))),
			"G/N acts on the invariants",
			"inflation from G/N is one-to-one",
			"and its image is the kernel of restriction")
		quotientModule := quotientRow[0]
		projection := a.Conjuncts(
			GroupPremises(normal, quotient_group.QuotientProjectionOn.Read(groupG).At(N)),
			"the projection is a homomorphism",
			"onto G/N")
		self := a.Have(
			"restricting Q to its carrier gives Q",
			"restrict_group(Q, Q.carrier) = Q",
			Simp(group.GroupOpsData.Parts, Fwd(group.RestrictGroupDef)),
			Basic())
		iso := a.Have(
			"φ induces an isomorphism ψ of G/N with Q",
			"group_isomorphism(quotient_group(G, N), Q, induced_map(φ))",
			By(hom, kernel, onto, self, quotient_group.FirstIsomorphism.At(G, Q, φ)))
		isoParts := a.Conjuncts(
			a.Unfolded(iso, group_homomorphism.GroupIsomorphismDef),
			"ψ is a homomorphism",
			"one-to-one",
			"and onto Q")
		inverse := a.Have(
			"ψ⁻¹ is an isomorphism of Q with G/N",
			"group_isomorphism(Q, quotient_group(G, N), «ψ⁻¹»)",
			By(iso, group_isomorphism.IsomorphismInverse.At(GN, Q, ψ)))
		inverseHom := group_homomorphism.IsomorphismHomomorphism.Read(inverse)
		lift := a.Have(
			"ψ carries the coset of g to φ(g)",
			"∀g:C. g ∈ G.carrier ⇒ induced_map(φ)(coset_map(G.mul, N)(g)) = φ(g)",
			Derive(func(b *Argument) {
				g := b.FixAs[C]("g")
				b.Show(
					"the induced map reads φ at a representative",
					Simp(Fwd(group.CosetMapDef), Rev(kernel)),
					By(b.Assume(), hom, quotient_group.InducedMapCoset.At(G, Q, φ, g)))
			}))
		back := a.Have(
			"ψ⁻¹ carries φ(g) to the coset of g",
			"∀g:C. g ∈ G.carrier ⇒ «ψ⁻¹»(φ(g)) = coset_map(G.mul, N)(g)",
			Derive(func(b *Argument) {
				g := b.FixAs[C]("g")
				member := b.Assume()
				coset := b.TermAs[Set[C]]("coset_map(G.mul, N)(g)")
				b.Show(
					"ψ⁻¹ undoes ψ on G/N",
					By(
						Normalized,
						member,
						lift.At(g),
						isoParts[1],
						group_homomorphism.MapIn.Read(projection[0]).AsFact().At(g),
						functions.InverseOnLeft.At(quotientCarrier, ψ, coset)))
			}))
		invariants := a.Have(
			"the invariants module has the invariants as its carrier",
			"«invariants».carrier = group_invariants(restrict_group(G, N), M.carrier, act)",
			By(module_record.RestrictModuleFields))
		representative := a.Have(
			"a coset acts on an invariant through any representative",
			Statement{
				Binders: "∀g:C. ∀x:B.",
				Hypotheses: []string{
					"g ∈ G.carrier",
					"x ∈ «invariants».carrier",
				},
				Conclusion: "coset_action(act, coset_map(G.mul, N)(g), x) = act(g, x)",
			},
			Derive(func(b *Argument) {
				g, x := b.FixAs[C]("g"), b.FixAs[B]("x")
				b.Show(
					"read the coset action at the representative g",
					By(
						b.Assume(),
						invariants,
						action,
						sub,
						group_module.CosetActionOnRepresentative.At(G, b.TermAs[Set[B]]("M.carrier"), act, N, g, x)))
			}))
		downCompatible := a.Have(
			"Q acts on the invariants through ψ⁻¹ as G/N does",
			"∀q:D. ∀x:B. q ∈ Q.carrier ∧ x ∈ «invariants».carrier ⇒ coset_action(act, «ψ⁻¹»(q), x) = α(q, x)",
			Derive(func(b *Argument) {
				q, x := b.FixAs[D]("q"), b.FixAs[B]("x")
				members := b.Assume()
				g, pre := b.ObtainAs[C](
					"q is φ(g) for some g in G",
					"∃g:C. q = φ(g) ∧ g ∈ G.carrier",
					By(members, onto, set_basic.InImage.At(φ, carrier, q)))
				b.Show(
					"both act as g does",
					By(members, pre, invariants, back.At(g), representative.At(g, x), compatible.At(g, x)))
			}))
		upCompatible := a.Have(
			"G/N acts on the invariants through ψ as Q does",
			Statement{
				Binders: "∀y:set(C). ∀x:B.",
				Hypotheses: []string{
					"y ∈ quotient_group(G, N).carrier",
					"x ∈ «invariants».carrier",
				},
				Conclusion: "α(induced_map(φ)(y), x) = coset_action(act, y, x)",
			},
			Derive(func(b *Argument) {
				y, x := b.FixAs[Set[C]]("y"), b.FixAs[B]("x")
				members := b.Assume()
				g, pre := b.ObtainAs[C](
					"y is the coset of some g in G",
					"∃g:C. y = coset_map(G.mul, N)(g) ∧ g ∈ G.carrier",
					By(members, projection[1], set_basic.InImage.At(π, carrier, y)))
				b.Show(
					"both act as g does",
					By(members, pre, invariants, lift.At(g), representative.At(g, x), compatible.At(g, x)))
			}))
		throughInverse := a.Have(
			"Q acts on the invariants through ψ⁻¹",
			"group_module(R, Q, «invariants», λq:D. coset_action(act, «ψ⁻¹»(q)))",
			By(
				inverseHom,
				quotientModule,
				group_module.GroupModuleAlongHom.At(R, Q, GN, I, cosetAct, ψInverse)))
		imageModule := a.Have(
			"which is the action α",
			"group_module(R, Q, «invariants», α)",
			By(
				throughInverse,
				downCompatible,
				groupModuleCongruence.At(R, Q, I, a.TermAs[Fun2[D, B, B]]("λq:D. coset_action(act, «ψ⁻¹»(q))"), α)))
		invariantsModule := group_module.GroupModuleModule.Read(quotientModule)
		identity := a.Have(
			"the identity of the invariants is linear",
			"module_homomorphism(R, «invariants», «invariants», λx:B. x)",
			By(invariantsModule, module_homomorphism.HomIdentity.At(R, I), functions.IdentityApply))
		kernelModule := a.Have(
			"N acts on M",
			"group_module(R, restrict_group(G, N), M, act)",
			By(acted, sub, group_module.GroupModuleRestrict.At(R, G, M, act, N)))
		included := a.Have(
			"the invariants sit in M linearly",
			"module_homomorphism(R, «invariants», M, λx:B. x)",
			By(
				group_module.GroupModuleModule.Read(acted),
				group_module.GroupInvariantsSubmodule.Read(kernelModule),
				module_homomorphism.HomRestrictSource.At(R, M, M, a.TermAs[Fun[B, B]]("λx:B. x"),
					a.TermAs[Set[B]]("group_invariants(restrict_group(G, N), M.carrier, act)")),
				module_homomorphism.HomIdentity.At(R, M),
				functions.IdentityApply))
		down := a.Have(
			"pulling back along ψ⁻¹ is a cochain map from G/N to Q",
			"cochain_map(R, «cochainsOfQuotient», «cochainsOfImage», «down»)",
			By(
				imageModule,
				quotientModule,
				inverseHom,
				identity,
				downCompatible,
				InflationCochainMap.At(R, Q, I, α, GN, I, cosetAct, ψInverse)))
		up := a.Have(
			"pulling back along ψ is a cochain map from Q to G/N",
			"cochain_map(R, «cochainsOfImage», «cochainsOfQuotient», «up»)",
			By(
				quotientModule,
				imageModule,
				isoParts[0],
				identity,
				upCompatible,
				InflationCochainMap.At(R, GN, I, cosetAct, Q, I, α, ψ)))
		inflate := a.Have(
			"inflation along φ is a cochain map",
			"cochain_map(R, «cochainsOfImage», «cochains», «inflation»)",
			By(
				acted,
				imageModule,
				hom,
				included,
				invariants,
				compatible,
				InflationCochainMap.At(R, G, M, act, Q, I, α, φ)))
		inflateQuotient := a.Have(
			"inflation from G/N is a cochain map",
			"cochain_map(R, «cochainsOfQuotient», «cochains», «inflationOfQuotient»)",
			By(acted, normal, quotientInflationCochainMap.At(R, G, M, act, N)))
		ambientComplex := a.Have(
			"the cochains of G form a complex",
			"cochain_complex(R, «cochains»)",
			By(group_cohomology.GroupCochainComplex.Read(acted)))
		quotientComplex := a.Have(
			"so do those of G/N",
			"cochain_complex(R, «cochainsOfQuotient»)",
			By(group_cohomology.GroupCochainComplex.Read(quotientModule)))
		imageComplex := a.Have(
			"and those of Q",
			"cochain_complex(R, «cochainsOfImage»)",
			By(group_cohomology.GroupCochainComplex.Read(imageModule)))
		cancelOnQ := a.Have(
			"ψ undoes ψ⁻¹ on Q",
			"∀q:D. q ∈ Q.carrier ⇒ induced_map(φ)(«ψ⁻¹»(q)) = q",
			Derive(func(b *Argument) {
				q := b.FixAs[D]("q")
				b.Show(
					"Q is the image of ψ",
					By(b.Assume(), isoParts[2], functions.InverseOnRight.At(quotientCarrier, ψ, q)))
			}))
		cancelOnQuotient := a.Have(
			"ψ⁻¹ undoes ψ on G/N",
			"∀y:set(C). y ∈ quotient_group(G, N).carrier ⇒ «ψ⁻¹»(induced_map(φ)(y)) = y",
			Derive(func(b *Argument) {
				y := b.FixAs[Set[C]]("y")
				b.Show(
					"ψ is one-to-one",
					By(b.Assume(), isoParts[1], functions.InverseOnLeft.At(quotientCarrier, ψ, y)))
			}))
		roundTripQuotient := a.Have(
			"pulling back along ψ⁻¹ and then ψ is the identity on the cocycles of G/N",
			"∀u:((num → set(C)) → B). u ∈ cocycles(«cochainsOfQuotient», n) ⇒ «up»(n, «down»(n, u)) = u",
			Derive(func(b *Argument) {
				u := b.FixAs[QuotientCochain]("u")
				cocycle := b.Assume()
				b.Show(
					"ψ⁻¹ ∘ ψ is the identity on G/N",
					By(
						cocycle,
						isoParts[0],
						cancelOnQuotient,
						Read(group_homomorphism.Source, isoParts[0]),
						cochainPullbackCompose.At(GN, Q, I, I, ψ, ψInverse, identityN, n, u),
						cochainPullbackIdentity.At(GN, I, identityN, n, u),
						group_cohomology.GroupCocycleCondition.At(R, GN, I, cosetAct, n, u)))
			}))
		roundTripImage := a.Have(
			"pulling back along ψ and then ψ⁻¹ is the identity on the cocycles of Q",
			"∀v:((num → D) → B). v ∈ cocycles(«cochainsOfImage», n) ⇒ «down»(n, «up»(n, v)) = v",
			Derive(func(b *Argument) {
				v := b.FixAs[ImageCochain]("v")
				cocycle := b.Assume()
				b.Show(
					"ψ ∘ ψ⁻¹ is the identity on Q",
					By(
						cocycle,
						inverseHom,
						cancelOnQ,
						Read(group_homomorphism.Source, inverseHom),
						cochainPullbackCompose.At(Q, GN, I, I, ψInverse, ψ, identityD, n, v),
						cochainPullbackIdentity.At(Q, I, identityD, n, v),
						group_cohomology.GroupCocycleCondition.At(R, Q, I, α, n, v)))
			}))
		bijective := a.Conjuncts(
			a.Have(
				"so pulling back along ψ⁻¹ is a bijection of the classes of degree n",
				"image(cohomology_map(«cochainsOfImage», «down», n), cohomology(«cochainsOfQuotient», n)) = "+
					"cohomology(«cochainsOfImage», n) ∧ "+
					"injective_on(cohomology(«cochainsOfQuotient», n), cohomology_map(«cochainsOfImage», «down», n))",
				By(
					quotientComplex,
					imageComplex,
					down,
					up,
					roundTripQuotient,
					roundTripImage,
					cochain_complex.CohomologyMapBijective.Read(quotientComplex).AsFact().At(
						imageCochains, downMap, upMap, n))),
			"onto the classes of Q",
			"and one-to-one")
		square := a.Have(
			"inflation along φ after the pullback is inflation from G/N",
			Statement{
				Binders: "∀s:set((num → set(C)) → B).",
				Hypotheses: []string{
					"s ∈ cohomology(«cochainsOfQuotient», n)",
				},
				Conclusion: "cohomology_map(«cochains», «inflationOfQuotient», n, s) = " +
					"cohomology_map(«cochains», «inflation», n, cohomology_map(«cochainsOfImage», «down», n, s))",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Set[QuotientCochain]]("s")
				in := b.Assume()
				u, class := b.ObtainAs[QuotientCochain](
					"s is the class of a cocycle u",
					"∃u:((num → set(C)) → B). "+
						"    s = left_coset(«cochainsOfQuotient».add, u, coboundaries(«cochainsOfQuotient», n)) ∧ "+
						"    u ∈ cocycles(«cochainsOfQuotient», n)",
					By(in, cochain_complex.InCohomology.Read(quotientComplex).AsFact().At(n, s)))
				pulled := b.TermAs[ImageCochain]("«down»(n, u)")
				cochains := b.Have(
					"on the cochains: ψ⁻¹ ∘ φ is the projection on G",
					"«inflation»(n, «down»(n, u)) = «inflationOfQuotient»(n, u)",
					By(
						hom,
						back,
						invariants,
						module_record.RestrictModuleFields,
						cochainPullbackCompose.At(G, Q, M, I, φ, ψInverse, π, n, u)))
				b.Show(
					"each side is the class of the inflated cocycle",
					By(
						class,
						cochains,
						down,
						inflate,
						inflateQuotient,
						quotientComplex,
						imageComplex,
						ambientComplex,
						cochain_complex.CochainMapCocycles.Read(quotientComplex).AsFact().At(imageCochains, downMap, n),
						cochain_complex.CohomologyMapCoset.Read(quotientComplex).AsFact().At(imageCochains, downMap, n, u),
						cochain_complex.CohomologyMapCoset.Read(imageComplex).AsFact().At(
							ambientCochains, inflationMap, n, pulled),
						cochain_complex.CohomologyMapCoset.Read(quotientComplex).AsFact().At(
							ambientCochains, quotientInflation, n, u)))
			}))
		kernelComplex := group_cohomology.GroupCochainComplex.Read(kernelModule)
		restrict := a.Have(
			"restriction is a cochain map",
			"cochain_map(R, «cochains», «cochainsOfKernel», «restriction»)",
			By(acted, sub, group_cohomology.SubgroupRestrictionCochainMap.At(R, G, M, act, N)))
		classes := a.Have(
			"restriction carries classes to classes",
			Statement{
				Binders: "∀v:set((num → C) → B).",
				Hypotheses: []string{
					"v ∈ cohomology(«cochains», n)",
				},
				Conclusion: "cohomology_map(«cochainsOfKernel», «restriction», n, v) ∈ " +
					"cohomology(«cochainsOfKernel», n)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Set[Cochain]]("v")
				b.Show(
					"a cochain map carries classes to classes",
					By(
						b.Assume(),
						ambientComplex,
						kernelComplex,
						restrict,
						cochain_complex.CohomologyMapClass.Read(ambientComplex).AsFact().At(
							kernelCochains, restrictionMap, n, v)))
			}))
		zeroClass := a.Have(
			"the coboundaries of N are a class",
			"coboundaries(«cochainsOfKernel», n) ∈ cohomology(«cochainsOfKernel», n)",
			By(cochain_complex.CohomologyZeroClass.Read(kernelComplex).At(n)))
		ambientClasses := a.TermAs[Set[Set[Cochain]]]("cohomology(«cochains», n)")
		kernelClasses := a.TermAs[Set[Set[Cochain]]]("cohomology(«cochainsOfKernel», n)")
		kernelZero := a.TermAs[Set[Cochain]]("coboundaries(«cochainsOfKernel», n)")
		restrictionClass := a.TermAs[Fun[Set[Cochain], Set[Cochain]]](
			"cohomology_map(«cochainsOfKernel», «restriction», n)")
		identityClass := a.TermAs[Fun[Set[Cochain], Set[Cochain]]]("λv:set((num → C) → B). v")
		ambientOneToOne := a.Simplified(
			functions.IdentityInjective.At(ambientClasses),
			Fwd(functions.IdentityApply))
		kernelOneToOne := a.Simplified(
			functions.IdentityInjective.At(kernelClasses),
			Fwd(functions.IdentityApply))
		a.Show(
			"carry injectivity and exactness from G/N to Q across the bijection",
			By(
				imageModule,
				quotientRow[1],
				quotientRow[2],
				zeroClass,
				classes,
				bijective[0],
				bijective[1],
				ambientOneToOne,
				kernelOneToOne,
				set_image.ImageIdentity.At(ambientClasses),
				square,
				module_homomorphism.ExactAcrossBijections.At(
					a.TermAs[Set[Set[QuotientCochain]]]("cohomology(«cochainsOfQuotient», n)"),
					ambientClasses,
					kernelClasses,
					a.TermAs[Set[Set[ImageCochain]]]("cohomology(«cochainsOfImage», n)"),
					ambientClasses,
					kernelZero,
					kernelZero,
					a.TermAs[Fun[Set[QuotientCochain], Set[Cochain]]](
						"cohomology_map(«cochains», «inflationOfQuotient», n)"),
					restrictionClass,
					a.TermAs[Fun[Set[ImageCochain], Set[Cochain]]]("cohomology_map(«cochains», «inflation», n)"),
					restrictionClass,
					a.TermAs[Fun[Set[QuotientCochain], Set[ImageCochain]]](
						"cohomology_map(«cochainsOfImage», «down», n)"),
					identityClass,
					identityClass)))
	}),
	Reading: "The quotient is given as Q with an onto homomorphism φ: G → Q, so a group that " +
		"is only isomorphic to a quotient, as the Galois group of a subextension is the image of " +
		"restriction, applies directly; the quotient by a normal subgroup is the case φ = " +
		"coset_map(G.mul, N) (InflationRestrictionQuotient). Q acts on the invariants of the " +
		"kernel through φ: the action α is asked to agree with that of G there, which determines " +
		"it on Q.carrier and asks nothing off it. The hypothesis on the degrees strictly between " +
		"0 and n is empty at n = 1. The maps on cohomology are cohomology_map of the two " +
		"pullbacks, inflation along φ and restriction along the inclusion of the kernel; the " +
		"zero class of the kernel is its set of coboundaries. The degree n is positive: at n = 0 " +
		"inflation is onto the invariants of the whole group while restriction is injective.",
})}

// InflateVanishing — for a normal subgroup H with no cohomology in the
// degrees 1 to n, the quotient, with values in the invariants of H, has no
// cohomology in degree n exactly when the group has none: inflation is then
// a bijection of the classes of degree n.
var InflateVanishing = inflateVanishingThm{family.Add(registry.ProofEntry{
	Name: "InflateVanishing",
	Key:  "prop_cee3ac298d9577e9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀H:set(C). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"normal_subgroup(G, H)",
			"0 < n",
			"∀i:num. 0 < i ∧ i ≤ n ⇒ cocycles(«subCochains», i) = coboundaries(«subCochains», i)",
		},
		Conclusion: "group_module(R, quotient_group(G, H), «invariants», coset_action(act)) ∧ " +
			"((cocycles(«quotientCochains», n) = coboundaries(«quotientCochains», n)) ⇔ " +
			"    (cocycles(«ambientCochains», n) = coboundaries(«ambientCochains», n)))",
		Abbrev: Abbrev{
			{Name: "ambientCochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "subCochains", Text: "group_cochain_complex(R, restrict_group(G, H), M, act)"},
			{Name: "invariants", Text: "restrict_module(M, " +
				"    group_invariants(restrict_group(G, H), M.carrier, act))"},
			{Name: "quotientCochains", Text: "group_cochain_complex(R, " +
				"    quotient_group(G, H), " +
				"    «invariants», " +
				"    coset_action(act))"},
			{Name: "inflation", Text: "λk:num. group_cochain_pullback(G, M, coset_map(G.mul, H), k)"},
			{Name: "restriction", Text: "λk:num. group_cochain_pullback(restrict_group(G, H), M, λx:C. x, k)"},
			{Name: "inflateClass", Text: "cohomology_map(«ambientCochains», «inflation», n)"},
			{Name: "restrictClass", Text: "cohomology_map(«subCochains», «restriction», n)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		H *Expr[Set[C]],
		n *Expr[Nat],
		given Fact,
	) {
		type Cochain = Fun[Fun[Nat, C], B]
		type QuotientCochain = Fun[Fun[Nat, Set[C]], B]
		P := a.TermAs[chain_complex.ComplexOps[A, QuotientCochain]]("«quotientCochains»")
		Q := a.TermAs[chain_complex.ComplexOps[A, Cochain]]("«ambientCochains»")
		S := a.TermAs[chain_complex.ComplexOps[A, Cochain]]("«subCochains»")
		restriction := a.TermAs[Fun2[Nat, Cochain, Cochain]]("«restriction»")
		hypotheses := a.Conjuncts(
			given,
			"G acts on M",
			"H is normal",
			"the degree is positive",
			"H has no cohomology in the degrees 1 to n")
		acted, normal, positive, vanishing := hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		subgroup := a.Have(
			"a normal subgroup is a subgroup",
			"subgroup(G, H)",
			By(normal, group.NormalSubgroupSubgroup.At(G, H)))
		below := a.Have(
			"the subgroup cohomology vanishes below n",
			"∀i:num. 0 < i ∧ i < n ⇒ cocycles(«subCochains», i) = coboundaries(«subCochains», i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inRange := b.Assume()
				b.Show(
					"a degree below n is at most n",
					ByArith(inRange, vanishing.At(i)))
			}))
		atN := a.Have(
			"the subgroup cohomology vanishes at n",
			"cocycles(«subCochains», n) = coboundaries(«subCochains», n)",
			ByArith(positive, vanishing.At(n)))
		exact := a.Have(
			"inflation is injective with image the kernel of restriction",
			"group_module(R, quotient_group(G, H), «invariants», coset_action(act)) ∧ "+
				"injective_on(cohomology(«quotientCochains», n), «inflateClass») ∧ "+
				"exact_at(coboundaries(«subCochains», n), "+
				"    cohomology(«quotientCochains», n), "+
				"    cohomology(«ambientCochains», n), "+
				"    «inflateClass», "+
				"    «restrictClass»)",
			By(acted, normal, positive, below, InflationRestrictionQuotient.At(R, G, M, act, H, n)))
		pieces := a.Conjuncts(
			exact,
			"the quotient acts",
			"inflation is injective",
			"the image is the kernel")
		quotientModule, injective, exactness := pieces[0], pieces[1], pieces[2]
		ambient := a.Have(
			"the ambient cochains form a complex",
			"cochain_complex(R, «ambientCochains»)",
			By(group_cohomology.GroupCochainComplex.Read(acted)))
		sub := a.Have(
			"the subgroup cochains form a complex",
			"cochain_complex(R, «subCochains»)",
			By(group_cohomology.GroupCochainComplex.Read(a.Have(
				"H acts on M",
				"group_module(R, restrict_group(G, H), M, act)",
				By(acted, subgroup, group_module.GroupModuleRestrict)))))
		quot := a.Have(
			"the quotient cochains form a complex",
			"cochain_complex(R, «quotientCochains»)",
			By(group_cohomology.GroupCochainComplex.Read(quotientModule)))
		target := a.Have(
			"the subgroup cohomology is the zero class alone",
			"cohomology(«subCochains», n) = {coboundaries(«subCochains», n)}",
			By(
				atN,
				a.Unfolded(
					cochain_complex.CohomologyTrivialIffExact.Read(sub).AsFact().At(n),
					cochain_complex.CochainExactAtDef)))
		rMap := a.Have(
			"restriction is a cochain map",
			"cochain_map(R, «ambientCochains», «subCochains», «restriction»)",
			By(acted, subgroup, At(group_cohomology.SubgroupRestrictionCochainMap, R, G, M, act, H)))
		rHom := a.Have(
			"restriction of cohomology classes is linear",
			"module_homomorphism(R, "+
				"    cohomology_module(«ambientCochains», n), "+
				"    cohomology_module(«subCochains», n), "+
				"    «restrictClass»)",
			By(sub, rMap, cochain_complex.CohomologyMapHom.Read(ambient).AsFact().At(S, restriction, n)))
		kernel := a.Have(
			"every class restricts to the zero class",
			Statement{
				Binders: "∀x:set((num → C) → B).",
				Hypotheses: []string{
					"x ∈ cohomology(«ambientCochains», n)",
				},
				Conclusion: "«restrictClass»(x) = coboundaries(«subCochains», n)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Set[Cochain]]("x")
				member := b.Assume()
				premise := b.Have(
					"x lies in the cohomology module carrier",
					"x ∈ cohomology_module(«ambientCochains», n).carrier",
					By(member, At(cochain_complex.CohomologyClassCarrier, Q, n)))
				mapped := b.Have(
					"restriction carries the class to subgroup cohomology",
					"«restrictClass»(x) ∈ cohomology(«subCochains», n)",
					By(
						premise,
						rHom,
						At(cochain_complex.CohomologyClassCarrier, S, n),
						At(module_homomorphism.HomIn.Read(rHom), x)))
				b.Show(
					"the only subgroup class is zero",
					BySets(mapped, target))
			}))
		kernelSet := a.Have(
			"the restriction kernel is the ambient cohomology",
			"group_kernel(coboundaries(«subCochains», n), "+
				"    cohomology(«ambientCochains», n), "+
				"    «restrictClass») = "+
				"cohomology(«ambientCochains», n)",
			Simp(Fwd(group_homomorphism.GroupKernelDef)),
			BySets(kernel))
		imageKernel := a.Unfolded(exactness, module_homomorphism.ExactAtDef)
		surj := a.Have(
			"inflation has the whole ambient cohomology as image",
			"image(«inflateClass», cohomology(«quotientCochains», n)) = cohomology(«ambientCochains», n)",
			By(imageKernel, kernelSet))
		ambModule := a.Have(
			"ambient cohomology is a module",
			"module_on(R, cohomology_module(«ambientCochains», n))",
			By(cochain_complex.CohomologyModuleOn.Read(ambient).At(n)))
		quotModule := a.Have(
			"quotient cohomology is a module",
			"module_on(R, cohomology_module(«quotientCochains», n))",
			By(cochain_complex.CohomologyModuleOn.Read(quot).At(n)))
		ambZero := a.Have(
			"the ambient zero is a class",
			"coboundaries(«ambientCochains», n) ∈ cohomology(«ambientCochains», n)",
			By(
				At(cochain_complex.CohomologyClassCarrier, Q, n),
				group.OneIn.Read(module.AddGroupOn.Read(ambModule))))
		quotZero := a.Have(
			"the quotient zero is a class",
			"coboundaries(«quotientCochains», n) ∈ cohomology(«quotientCochains», n)",
			By(
				At(cochain_complex.CohomologyClassCarrier, P, n),
				group.OneIn.Read(module.AddGroupOn.Read(quotModule))))
		classes := a.Have(
			"the two cohomology class sets are singletons together",
			"(cohomology(«quotientCochains», n) = {coboundaries(«quotientCochains», n)}) ⇔ "+
				"(cohomology(«ambientCochains», n) = {coboundaries(«ambientCochains», n)})",
			By(injective, surj, ambZero, quotZero, functions.BijectiveOnSingleton))
		a.Show(
			"vanishing of the class sets is equivalent to equality of cocycles and coboundaries",
			By(
				quotientModule,
				classes,
				a.Unfolded(
					cochain_complex.CohomologyTrivialIffExact.Read(quot).AsFact().At(n),
					cochain_complex.CochainExactAtDef),
				a.Unfolded(
					cochain_complex.CohomologyTrivialIffExact.Read(ambient).AsFact().At(n),
					cochain_complex.CochainExactAtDef)))
	}),
})}
