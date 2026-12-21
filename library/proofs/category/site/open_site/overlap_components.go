package open_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/pointed_presheaf"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

type openOverlapTuple = Prod[Nat, Fun[Nat, Prod[inclusion, inclusion]]]

// representativeSource — the source of the canonical representative of an
// overlap of p + 1 inclusions is the intersection of their sources:
// unfold the representative and the source of an overlap tuple.
var representativeSource = representativeSourceThm{family.Add(registry.ProofEntry{
	Name: "representativeSource",
	Key:  "prop_d584363f65cc32b2",
	Build: family.Theorem("∀T:set(set(A)). ∀p:num. ∀f:(num → morphism_triple(set(A), bool)). "+
		"    overlap_source(open_site(T), open_overlap_tuple(p, f)) = "+
		"    ⋂{f(i).source:set(A) | i:num | i ≤ p}",
		func(a *Argument, T *Expr[Set[Set[A]]], p *Expr[Nat], f *Arrow[Nat, inclusion]) {
			a.Do(Simp(
				Fwd(OpenSiteDef),
				Fwd(OpenOverlapTupleDef),
				Fwd(cech_complex.OverlapSourceDef),
				Fwd(pairs.Snd)))
			a.Do(Simp(Fwd(nat_order.ZeroLessEq), Fwd(pairs.Snd), Fwd(category.TripleSourceDef)))
			a.Do(Basic())
		}),
})}

// intersectionMembership — a point lies in the intersection of the sets
// V(0), …, V(p) exactly when it lies in each of them.
var intersectionMembership = intersectionMembershipThm{family.Add(registry.ProofEntry{
	Name: "intersectionMembership",
	Key:  "prop_8d4b240803abffb9",
	Build: family.Theorem("∀V:(num → set(A)). ∀p:num. ∀x:A. "+
		"    x ∈ ⋂{V(i):set(A) | i:num | i ≤ p} ⇔ ∀i:num. i ≤ p ⇒ x ∈ V(i)",
		func(a *Argument, V *Arrow[Nat, Set[A]], p *Expr[Nat], x *Expr[A]) {
			a.Do(BySets())
		}),
})}

// membersDetermineRepresentative — two lists of inclusions that agree up to
// the degree p have the same representative in degree p: the intersections
// of their sources agree, and so does each coordinate, a member with its
// inclusion leg up to p and junk beyond it.
var membersDetermineRepresentative = membersDetermineRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "membersDetermineRepresentative",
	Key:  "prop_fdd8ba55adf3917c",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. ∀f g:(num → morphism_triple(set(A), bool)).",
		Hypotheses: []string{
			"∀j:num. j ≤ p ⇒ f(j) = g(j)",
		},
		Conclusion: "open_overlap_tuple(p, f) = open_overlap_tuple(p, g)",
	},
		func(a *Argument, p *Expr[Nat], f, g *Arrow[Nat, inclusion], agreeUpToP Fact) {
			sameMeet := a.Have(
				"Coordinate agreement gives the same intersection",
				"⋂{f(i).source:set(A) | i:num | i ≤ p} = ⋂{g(i).source:set(A) | i:num | i ≤ p}",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(set_basic.Extension)))
					x := b.FixAs[A]("x")
					b.Show(
						"A point lies in every f(i).source up to p exactly when it lies in every g(i).source",
						By(
							agreeUpToP,
							intersectionMembership.At(b.TermAs[Fun2[Nat, A, Bool]]("λi:num. f(i).source"), p, x),
							intersectionMembership.At(b.TermAs[Fun2[Nat, A, Bool]]("λi:num. g(i).source"), p, x)))
				}))
			a.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.PairEq)))
			a.Do(SplitConj(
				Case(
					"Both representatives have the same degree",
					Basic()),
				Case(
					"Compare their coordinate functions",
					Derive(func(b *Argument) {
						b.Do(Funext())
						j := b.FixAs[Nat]("j")
						b.Cases(b.TermAs[Bool]("j ≤ p"))
						b.When(
							"The bounded arrow and its leg agree",
							func(c *Argument, inRange Fact) {
								c.Show(
									"Within the degree f(j) = g(j), and the two intersections are equal",
									By(At(agreeUpToP, j), inRange, sameMeet))
							})
						b.Otherwise(
							"Both coordinate functions are junk beyond the degree",
							func(c *Argument, outsideRange Fact) {
								c.Show(
									"Past the degree the conditional selects junk on both sides",
									By(outsideRange))
							})
					}))))
		}),
})}

// OpenCoverOverlapComponents identifies the representatives of overlap tuples
// with inclusions from their members' intersection. Compatible identity-pushed
// lifts glue over that intersection, and deleting a coordinate pulls back the
// face representative along the inclusion from the original intersection.
var OpenCoverOverlapComponents = openCoverOverlapComponentsThm{family.Add(registry.ProofEntry{
	Name: "OpenCoverOverlapComponents",
	Key:  "prop_c6f8b30ed2fb7a98",
	Reading: "The members of S are morphisms into the one open set U: a family whose members have " +
		"two targets has no tuple pairing them, while its representatives would still pair them. A " +
		"representative may live over ∅. The hypotheses on P are those of the points (P(V) = V), of the " +
		"charts whose domain lies in V and of the simplices whose image lies in V, each pushed by the " +
		"identity; no site_copresheaf is asked, P(V ∩ W) = P(V) ∩ P(W) making P monotone. The deletion " +
		"identity holds for every i: an i past p + 1 deletes the last member, as i = p + 1 does.",
	Build: family.Sections(Statement{
		Binders: "∀T:set(set(A)).",
		Hypotheses: []string{
			"is_topology(T)",
		},
		Conclusion: "(∀U:set(A). ∀S:set(morphism_triple(set(A), bool)). ∀p:num. " +
			"    «into»(U, S) ⇒ overlap_decomposition(open_site(T), S, p, «components»(S, p))) ∧ " +
			"decomposable_coverage(open_site(T), open_site_coverage(T)) ∧ " +
			"(∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀P:(set(A) → set(Z)). " +
			"∀a:(morphism_triple(set(A), bool) → Z → Z). " +
			"∀p:num. " +
			"    «into»(U, S) ∧ " +
			"    (∀f:morphism_triple(set(A), bool). ∀z:Z. " +
			"        f ∈ open_site(T).morphisms ∧ z ∈ P(f.source) ⇒ a(f, z) = z) ∧ " +
			"    (∀V W:set(A). V ∈ T ∧ W ∈ T ⇒ P(V ∩ W) = P(V) ∩ P(W)) ⇒ " +
			"    overlap_fibre_decomposition(open_site(T), P, a, S, p, «components»(S, p))) ∧ " +
			"(∀p i:num. ∀f:(num → morphism_triple(set(A), bool)). " +
			"    overlap_delete(open_overlap_tuple(p + 1, f), i) = " +
			"    overlap_pull(open_site(T), " +
			"        open_overlap_tuple(p, λj:num. f(COND(j < i, j, j + 1))), " +
			"        «incl»(⋂{f(j).source:set(A) | j:num | j ≤ p + 1}, " +
			"            ⋂{f(COND(j < i, j, j + 1)).source:set(A) | j:num | j ≤ p})))",
		Abbrev: Abbrev{
			{Name: "into", Text: "λU:set(A). " +
				"λS:set(morphism_triple(set(A), bool)). " +
				"∀f:morphism_triple(set(A), bool). " +
				"    f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U"},
			{Name: "components", Text: "λS:set(morphism_triple(set(A), bool)). λp:num. " +
				"    {open_overlap_tuple(p, f) | " +
				"        f:(num → morphism_triple(set(A), bool)) | " +
				"        ∀j:num. j ≤ p ⇒ f(j) ∈ S}"},
			{Name: "meet", Text: "λp:num. λf:(num → morphism_triple(set(A), bool)). " +
				"    ⋂{f(i).source:set(A) | i:num | i ≤ p}"},
			{Name: "leg", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"λj:num. " +
				"    snd(snd(t, j))"},
			{Name: "frame", Text: "λp:num. λf:(num → morphism_triple(set(A), bool)). λW:set(A). " +
				"    (p, λj:num. COND(j ≤ p, (f(j), «incl»(W, f(j).source)), junk))"},
			{Name: "factor", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"λk:morphism_triple(set(A), bool). " +
				"    k ∈ open_site(T).morphisms ∧ " +
				"    k.source = overlap_source(open_site(T), t) ∧ " +
				"    k.target = overlap_source(open_site(T), c) ∧ " +
				"    t = overlap_pull(open_site(T), c, k)"},
			{Name: "identity push", Text: "λT:set(set(A)). " +
				"λP:(set(A) → set(Z)). " +
				"λa:(morphism_triple(set(A), bool) → Z → Z). " +
				"∀f:morphism_triple(set(A), bool). " +
				"∀z:Z. " +
				"    f ∈ open_site(T).morphisms ∧ z ∈ P(f.source) ⇒ a(f, z) = z"},
			{Name: "binary fibres", Text: "λT:set(set(A)). λP:(set(A) → set(Z)). ∀V W:set(A). " +
				"    V ∈ T ∧ W ∈ T ⇒ P(V ∩ W) = P(V) ∩ P(W)"},
			{Name: "compatible", Text: "λT:set(set(A)). " +
				"λS:set(morphism_triple(set(A), bool)). " +
				"λP:(set(A) → set(Z)). " +
				"λa:(morphism_triple(set(A), bool) → Z → Z). " +
				"λp:num. " +
				"λy:(num → prod(morphism_triple(set(A), bool), Z)). " +
				"∀j:num. " +
				"    j ≤ p ⇒ " +
				"    fst(y(j)) ∈ S ∧ " +
				"    snd(y(j)) ∈ P(open_site(T).source(fst(y(j)))) ∧ " +
				"    a(fst(y(j)), snd(y(j))) = a(fst(y(0)), snd(y(0)))"},
			{Name: "lift arrows", Text: "λy:(num → prod(morphism_triple(set(A), bool), Z)). λj:num. fst(y(j))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			tupleEntries := ctx.Lemma("∀p:num. ∀f:(num → morphism_triple(set(A), bool)). "+
				"    fst(open_overlap_tuple(p, f)) = p ∧ "+
				"    (∀j:num. "+
				"        j ≤ p ⇒ snd(open_overlap_tuple(p, f), j) = (f(j), «incl»(«meet»(p, f), f(j).source))) ∧ "+
				"    (∀j:num. p < j ⇒ snd(open_overlap_tuple(p, f), j) = junk)",
				func(a *Argument, p *Expr[Nat], f *Arrow[Nat, inclusion]) {
					a.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.Fst), Fwd(pairs.Snd)))
					a.Do(SplitConj(
						Case(
							"The representative has degree p and the stated coordinates",
							SplitConj(
								Case(
									"The first projection records the degree",
									Basic()),
								Case(
									"Each retained coordinate pairs the member with its inclusion leg",
									Derive(func(b *Argument) {
										b.FixAs[Nat]("j")
										inRange := b.Assume()
										b.Show(
											"For j ≤ p the conditional selects the member and its inclusion",
											By(inRange))
									})))),
						Case(
							"Coordinates above the degree are junk",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("j")
								pastEnd := b.Assume()
								b.Show(
									"Since p < j, the test j ≤ p fails and the conditional selects junk",
									ByArith(pastEnd))
							}))))
				})
			firstIntersection := ctx.Lemma("∀V:(num → set(A)). ⋂{V(i):set(A) | i:num | i ≤ 0} = V(0)",
				func(a *Argument, V *Arrow[Nat, Set[A]]) {
					a.Do(Simp(Fwd(set_basic.Extension)))
					x := a.FixAs[A]("x")
					a.Show(
						"At degree zero membership is membership in the first source",
						By(
							intersectionMembership.At(V, a.TermAs[Nat]("0"), x),
							nat_order.LessEqZeroClause,
							nat_order.ZeroLessEq))
				})
			extendIntersection := ctx.Lemma("∀V:(num → set(A)). ∀p:num. "+
				"    ⋂{V(i):set(A) | i:num | i ≤ p + 1} = ⋂{V(i):set(A) | i:num | i ≤ p} ∩ V(p + 1)",
				func(a *Argument, V *Arrow[Nat, Set[A]], p *Expr[Nat]) {
					a.Do(Simp(Fwd(set_basic.Extension)))
					x := a.FixAs[A]("x")
					boundedCases := a.Have(
						"The successor range adds exactly its last index",
						"∀i:num. i ≤ p + 1 ⇔ i ≤ p ∨ i = p + 1",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Show(
								"The successor range adds exactly its last index",
								ByArith())
						}))
					a.Show(
						"The successor intersection adds membership in the last source",
						By(
							boundedCases,
							intersectionMembership.At(V, p, x),
							intersectionMembership.At(V, a.TermAs[Nat]("p + 1"), x),
							set_basic.InInter))
				})
			intersectionOpen := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). ∀V:(num → set(A)). ∀p:num.",
				Hypotheses: []string{
					"is_topology(T)",
					"∀i:num. i ≤ p ⇒ V(i) ∈ T",
				},
				Conclusion: "⋂{V(i):set(A) | i:num | i ≤ p} ∈ T",
			}, func(
				a *Argument,
				T *Expr[Set[Set[A]]],
				V *Arrow[Nat, Set[A]],
				topology topological_space.IsTopologyFact[on.T],
			) {
				p := a.FixAs[Nat]("p")
				openSources := a.Assume()
				indices := a.TermAs[Set[Nat]]("{i:num | i ≤ p}")
				opens, opensDef := a.LetAs[Set[Set[A]]]("opens", "{V(i):set(A) | i:num | i ≤ p}")
				imageOfIndices := a.Have(
					"The source family is the image of the bounded index set",
					"opens = image(V, {i:num | i ≤ p})",
					BySets(opensDef))
				finiteOpens := a.Have(
					"A bounded index set has only finitely many source opens",
					"finite(opens)",
					By(imageOfIndices, num_segment.FiniteBelow.At(p), finite_set.FiniteImage.At(V, indices)))
				firstSource := a.Have(
					"The zeroth source belongs to the family",
					"V(0) ∈ opens",
					BySets(opensDef, nat_order.ZeroLessEq))
				openFamily := a.Have(
					"The source family is nonempty and consists of opens",
					"¬(opens = ∅) ∧ opens ⊆ T",
					BySets(opensDef, firstSource, openSources))
				a.Show(
					"The intersection of this finite nonempty family is open",
					By(opensDef, finiteOpens, openFamily, At(topological_space.IntersOpen.Read(topology), opens)))
			})
			intersectionFibre := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). ∀V:(num → set(A)). ∀P:(set(A) → set(Z)). ∀z:Z. ∀p:num.",
				Hypotheses: []string{
					"is_topology(T)",
					"«binary fibres»(T, P)",
					"∀i:num. i ≤ p ⇒ V(i) ∈ T ∧ z ∈ P(V(i))",
				},
				Conclusion: "z ∈ P(⋂{V(i):set(A) | i:num | i ≤ p})",
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					V *Arrow2[Nat, A, Bool],
					P *Arrow2[Set[A], Z, Bool],
					z *Expr[Z],
					h2 Fact,
				) {
					a.Do(ByInduction(peano.Induction,
						Case(
							"At degree zero the point already lies in the only fibre",
							Derive(func(b *Argument) {
								firstFibre := b.Assume()
								b.Show(
									"At degree zero the point already lies in the only fibre",
									By(
										At(
											firstFibre,
											b.TermAs[Nat]("0")),
										At(ctx.AtTypeVars(firstIntersection, TypeBinder.BindA[A]()), V),
										nat_order.LessEqRefl))
							})),
						Case(
							"Preservation of binary intersections gives the lift at the successor degree",
							Derive(func(b *Argument) {
								n := b.FixAs[Nat]("n")
								prefixFibre := b.Assume()
								throughNext := b.Assume()
								b.Do(Derive(func(e *Argument) {
									prefixLifts := e.Have(
										"The point lies over every member of the shorter family",
										"∀i:num. i ≤ n ⇒ V(i) ∈ T ∧ z ∈ P(V(i))",
										Derive(func(b *Argument) {
											i := b.FixAs[Nat]("i")
											prefixIndex := b.Assume()
											b.Show(
												"The point lies over every member of the shorter family",
												ByArith(At(throughNext, i), prefixIndex))
										}))
									successor := e.Have(
										"The next bound is the current bound plus one",
										"suc(n) = n + 1",
										ByArith())
									lastAndPrefix := e.Have(
										"The point lies over the open prefix intersection and the last open",
										"⋂{V(i):set(A) | i:num | i ≤ n} ∈ T ∧ "+
											"V(suc(n)) ∈ T ∧ "+
											"z ∈ P(⋂{V(i):set(A) | i:num | i ≤ n}) ∧ "+
											"z ∈ P(V(suc(n)))",
										Derive(func(b *Argument) {
											openPrefix := b.Have(
												"All members of the shorter family are open",
												"∀i:num. i ≤ n ⇒ V(i) ∈ T",
												Derive(func(b *Argument) {
													i := b.FixAs[Nat]("i")
													prefixIndex := b.Assume()
													b.Show(
														"All members of the shorter family are open",
														By(At(prefixLifts, i), prefixIndex))
												}))
											b.Show(
												"The point lies over the open prefix intersection and the last open",
												By(
													openPrefix,
													prefixLifts,
													At(
														throughNext,
														b.TermAs[Nat]("suc(n)")),
													prefixFibre,
													h2,
													At(ctx.AtTypeVars(intersectionOpen, TypeBinder.BindA[A]()), T, V),
													nat_order.LessEqRefl))
										}))
									meetAssumptions := e.Conjuncts(
										h2,
										"The ambient family is a topology",
										"The fibre operation preserves binary intersections")
									binaryLift := e.Have(
										"Binary intersection preservation places the point over their intersection",
										"z ∈ P(⋂{V(i):set(A) | i:num | i ≤ n} ∩ V(suc(n)))",
										By(
											At(
												meetAssumptions[1],
												b.TermAs[Set[A]]("⋂{V(i):set(A) | i:num | i ≤ n}"),
												b.TermAs[Set[A]]("V(suc(n))")),
											lastAndPrefix,
											At(
												set_basic.InInter.Inst[Z](),
												b.TermAs[Set[Z]]("P(⋂{V(i):set(A) | i:num | i ≤ n})"),
												b.TermAs[Set[Z]]("P(V(suc(n)))"),
												z)))
									e.Show(
										"The point lies over the successor intersection",
										By(successor, binaryLift, At(ctx.AtTypeVars(extendIntersection, TypeBinder.BindA[A]()), V, n)))
								}))
							}))))
				})
			deletionFace := ctx.Lemma("∀T:set(set(A)). ∀p i:num. ∀f:(num → morphism_triple(set(A), bool)). "+
				"    overlap_delete(open_overlap_tuple(p + 1, f), i) = "+
				"    overlap_pull(open_site(T), "+
				"        open_overlap_tuple(p, λj:num. f(COND(j < i, j, j + 1))), "+
				"        «incl»(«meet»(p + 1, f), «meet»(p, λiʹ:num. f(COND(iʹ < i, iʹ, iʹ + 1)))))",
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					p, i *Expr[Nat],
					f *Arrow[Nat, inclusion],
				) {
					a.Do(Simp(
						Fwd(OpenOverlapTupleDef),
						Fwd(cech_complex.OverlapDeleteDef),
						Fwd(cech_complex.OverlapPullDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd.Inst(
							TypeBinder.BindA[Nat](),
							TypeBinder.BindB[Fun[Nat, Prod[inclusion, inclusion]]]())),
						Fwd(pairs.PairEq),
						Fwd(carrier.TupleTakeDef),
						Fwd(carrier.TupleDeleteDef)))
					a.Do(SplitConj(Case(
						"Deleting one member reduces the degree by one",
						Derive(func(b *Argument) {
							b.Show(
								"Deleting one member reduces the degree by one",
								ByArith())
						})),
						Case(
							"Compare the retained coordinates with the pulled-back ones",
							Derive(func(b *Argument) {
								b.Do(Funext())
								j := b.FixAs[Nat]("j")
								b.Cases(b.TermAs[Bool]("j ≤ p"))
								b.When(
									"A bounded face coordinate selects one original member",
									func(b *Argument, inRange Fact) {
										b.Do(Derive(func(e *Argument) {
											inFace := e.Have(
												"The retained coordinate lies below the face cutoff",
												"j < p + 1",
												ByArith(inRange))
											e.Show(
												"The retained member has the original intersection as its new source",
												By(
													inFace,
													inRange,
													At(carrier.DeleteIndexBound, p, i, j),
													pairs.Fst,
													pairs.Snd,
													category.TripleTargetDef))
										}))
									})
								b.Otherwise(
									"Both sides are junk past the face degree",
									func(b *Argument, outsideRange Fact) {
										outsideFace := b.Have(
											"This index also lies beyond the face cutoff",
											"¬(j < p + 1)",
											ByArith(outsideRange))
										b.Show(
											"Both sides are junk past the face degree",
											By(outsideFace, outsideRange))
									})
							}))))
				})
			siteArrowData := ctx.Lemma("∀T:set(set(A)). ∀h:morphism_triple(set(A), bool). "+
				"    h ∈ open_site(T).morphisms ⇔ "+
				"    h.source ∈ T ∧ h.target ∈ T ∧ h.source ⊆ h.target ∧ h = «incl»(h.source, h.target)",
				func(a *Argument, T *Expr[Set[Set[A]]], h *Expr[inclusion]) {
					a.Show(
						"A site arrow is the inclusion between its two open ends",
						By(At(OpenSiteParts.Inst[A](), T)))
				})
			inclusionArrow := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). ∀W V:set(A).",
				Hypotheses: []string{
					"W ∈ T",
					"V ∈ T",
					"W ⊆ V",
				},
				Conclusion: "«incl»(W, V) ∈ open_site(T).morphisms",
			},
				func(a *Argument, T *Expr[Set[Set[A]]], W, V *Expr[Set[A]], h2 Fact) {
					a.Show(
						"An inclusion between opens is a site arrow",
						By(
							h2,
							At(
								ctx.AtTypeVars(siteArrowData, TypeBinder.BindA[A]()),
								T,
								a.TermAs[inclusion]("«incl»(W, V)")),
							category.TripleSourceDef,
							category.TripleTargetDef))
				})
			subsetIntersection := ctx.Lemma("∀V:(num → set(A)). ∀p:num. ∀W:set(A). "+
				"    W ⊆ ⋂{V(i):set(A) | i:num | i ≤ p} ⇔ ∀i:num. i ≤ p ⇒ W ⊆ V(i)",
				func(a *Argument, V *Arrow2[Nat, A, Bool], p *Expr[Nat], W *Expr[Set[A]]) {
					a.Do(BySets())
				})
			representativeOverlap := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀p:num. " +
					"∀f:(num → morphism_triple(set(A), bool)).",
				Hypotheses: []string{
					"is_topology(T)",
					"«into»(U, S)",
					"∀j:num. j ≤ p ⇒ f(j) ∈ S",
				},
				Conclusion: "open_overlap_tuple(p, f) ∈ overlap_tuples(open_site(T), S, p)",
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					U *Expr[Set[A]],
					S *Expr[Set[inclusion]],
					p *Expr[Nat],
					f *Arrow[Nat, inclusion],
					h2 Fact,
				) {
					a.Do(Simp(Fwd(cech_complex.InOverlapTuples)))
					a.Do(SplitConjAll(Case(
						"The representative records the degree",
						Derive(func(b *Argument) {
							b.Show(
								"The representative records the degree",
								By(At(ctx.AtTypeVars(tupleEntries, TypeBinder.BindA[A]()), p, f)))
						})),
						Case(
							"Each indexed member belongs to the family",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("j")
								inRange := b.Assume()
								b.Show(
									"Each indexed member belongs to the family",
									By(inRange, h2, At(ctx.AtTypeVars(tupleEntries, TypeBinder.BindA[A]()), p, f), pairs.Fst))
							})),
						Case(
							"The legs are inclusions between opens",
							Derive(func(b *Argument) {
								j := b.FixAs[Nat]("j")
								inRange := b.Assume()
								legGeometry := b.Have(
									"The open intersection lies in the open target of the leg",
									"«meet»(p, f) ∈ T ∧ f(j).source ∈ T ∧ «meet»(p, f) ⊆ f(j).source",
									Derive(func(b *Argument) {
										openCoverSources := b.Have(
											"Every source in the bounded family is open",
											"∀k:num. k ≤ p ⇒ f(k).source ∈ T",
											Derive(func(b *Argument) {
												k := b.FixAs[Nat]("k")
												sourceIndex := b.Assume()
												b.Show(
													"Every source in the bounded family is open",
													By(sourceIndex, h2, At(ctx.AtTypeVars(siteArrowData, TypeBinder.BindA[A]()), T, f.Apply(k))))
											}))
										b.Show(
											"The open intersection lies in the open target of the leg",
											SplitConjAll(Case(
												"The finite intersection is open",
												Derive(func(b *Argument) {
													b.Show(
														"The finite intersection is open",
														By(
															openCoverSources,
															h2,
															At(
																ctx.AtTypeVars(intersectionOpen, TypeBinder.BindA[A]()),
																T,
																b.TermAs[Fun2[Nat, A, Bool]]("λi:num. f(i).source"),
																p)))
												})),
												Case(
													"The coordinate source is open",
													Derive(func(b *Argument) {
														b.Show(
															"The coordinate source is open",
															By(At(openCoverSources, j), inRange))
													})),
												Case(
													"The intersection lies in the coordinate source",
													Derive(func(b *Argument) {
														b.Show(
															"The intersection lies in the coordinate source",
															BySets(
																inRange,
																At(
																	ctx.AtTypeVars(subsetIntersection, TypeBinder.BindA[A]()),
																	b.TermAs[Fun2[Nat, A, Bool]]("λi:num. f(i).source"),
																	p,
																	b.TermAs[Set[A]]("«meet»(p, f)"))))
													}))))
									}))
								b.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.Snd)))
								b.Show(
									"The legs are inclusions between opens",
									By(
										legGeometry,
										At(
											ctx.AtTypeVars(inclusionArrow, TypeBinder.BindA[A]()),
											T,
											b.TermAs[Set[A]]("«meet»(p, f)"),
											b.TermAs[Set[A]]("f(j).source"))))
							})),
						Case(
							"Each leg targets the source of its member",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("j")
								b.Assume()
								b.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(category.TripleTargetDef)))
								b.Show(
									"Each leg targets the source of its member",
									Basic())
							})),
						Case(
							"Every leg starts at the common intersection",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("j")
								b.Assume()
								b.Do(Simp(
									Fwd(OpenOverlapTupleDef),
									Fwd(nat_order.ZeroLessEq),
									Fwd(pairs.Snd),
									Fwd(category.TripleSourceDef)))
								b.Show(
									"Every leg starts at the common intersection",
									Basic())
							})),
						Case(
							"All composites are the inclusion into the common target",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("j")
								inRange := b.Assume()
								b.Do(Simp(
									Fwd(OpenOverlapTupleDef),
									Fwd(nat_order.ZeroLessEq),
									Fwd(pairs.Fst),
									Fwd(pairs.Snd),
									Fwd(category.TripleSourceDef)))
								membersAtEnds := b.Have(
									"The zeroth and current arrows belong to the family",
									"f(0) ∈ S ∧ f(j) ∈ S",
									By(inRange, h2, nat_order.ZeroLessEq))
								b.Show(
									"All composites are the inclusion into the common target",
									By(membersAtEnds, h2))
							})),
						Case(
							"The representative is junk beyond its degree",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("j")
								pastEnd := b.Assume()
								b.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.Snd)))
								b.Show(
									"The representative is junk beyond its degree",
									ByArith(pastEnd))
							}))))
				})
			overlapEntries := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀p:num. " +
					"∀t:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(open_site(T), S, p)",
				},
				Conclusion: "fst(t) = p ∧ " +
					"(∀j:num. p < j ⇒ snd(t, j) = junk) ∧ " +
					"(∀j:num. " +
					"    j ≤ p ⇒ " +
					"    «lift arrows»(snd(t), j) ∈ S ∧ " +
					"    «leg»(t, j) ∈ open_site(T).morphisms ∧ " +
					"    «leg»(t, j).source = overlap_source(open_site(T), t) ∧ " +
					"    «leg»(t, j).target = «lift arrows»(snd(t), j).source)",
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					S *Expr[Set[inclusion]],
					p *Expr[Nat],
					t *Expr[openOverlapTuple],
					h2 Fact,
				) {
					tupleData := a.Simplified(h2, Fwd(cech_complex.InOverlapTuples))
					a.Do(Simp(Fwd(OpenSiteDef), Fwd(cech_complex.OverlapSourceDef)))
					a.Show(
						"Read the degree and coordinate legs",
						By(tupleData))
				})
			tupleFromEntries := ctx.Lemma(Statement{
				Binders: "∀p:num. " +
					"∀f:(num → morphism_triple(set(A), bool)). " +
					"∀W:set(A). " +
					"∀t:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))).",
				Hypotheses: []string{
					"fst(t) = p",
					"∀j:num. j ≤ p ⇒ snd(t, j) = (f(j), «incl»(W, f(j).source))",
					"∀j:num. p < j ⇒ snd(t, j) = junk",
				},
				Conclusion: "t = «frame»(p, f, W)",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					f *Arrow[Nat, inclusion],
					W *Expr[Set[A]],
					t *Expr[openOverlapTuple],
					h2 Fact,
				) {
					sameEntries := a.Have(
						"The second projection is the prescribed coordinate function",
						"snd(t) = λj:num. COND(j ≤ p, (f(j), «incl»(W, f(j).source)), junk)",
						Derive(func(b *Argument) {
							b.Do(Funext())
							b.FixAs[Nat]("j")
							b.Cases(b.TermAs[Bool]("j ≤ p"))
							b.When(
								"Retained coordinates are prescribed by the frame",
								func(b *Argument, inRange Fact) {
									b.Show(
										"Retained coordinates are prescribed by the frame",
										By(inRange, h2))
								})
							b.Otherwise(
								"The discarded tail is junk",
								func(b *Argument, outsideRange Fact) {
									b.Show(
										"The discarded tail is junk",
										By(outsideRange, h2, nat_order.NotLessEq))
								})
						}))
					a.Show(
						"The degree and coordinate function recover the entire pair",
						By(
							sameEntries,
							h2,
							At(
								pairs.PairEta.Inst(
									TypeBinder.BindA[Nat](),
									TypeBinder.BindB[Fun[Nat, Prod[inclusion, inclusion]]]()),
								t)))
				})
			pullAlongArrow := ctx.Lemma("∀T:set(set(A)). "+
				"∀p:num. "+
				"∀f:(num → morphism_triple(set(A), bool)). "+
				"∀h:morphism_triple(set(A), bool). "+
				"    overlap_pull(open_site(T), open_overlap_tuple(p, f), h) = «frame»(p, f, h.source)",
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					p *Expr[Nat],
					f *Arrow[Nat, inclusion],
					h *Expr[inclusion],
				) {
					a.Do(Simp(
						Fwd(OpenOverlapTupleDef),
						Fwd(cech_complex.OverlapPullDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd.Inst(
							TypeBinder.BindA[Nat](),
							TypeBinder.BindB[Fun[Nat, Prod[inclusion, inclusion]]]())),
						Fwd(pairs.PairEq)))
					a.Do(SplitConj(Case(
						"Pullback leaves the degree unchanged",
						Derive(func(b *Argument) {
							b.Show(
								"Pullback leaves the degree unchanged",
								Basic())
						})),
						Case(
							"Pullback changes only the source of each kept leg",
							Derive(func(b *Argument) {
								b.Do(Funext())
								b.FixAs[Nat]("j")
								b.Cases(b.TermAs[Bool]("j ≤ p"))
								b.When(
									"The kept leg composes to the inclusion from the new source",
									func(b *Argument, inRange Fact) {
										b.Show(
											"The kept leg composes to the inclusion from the new source",
											By(inRange, pairs.Fst, pairs.Snd, category.TripleTargetDef))
									})
								b.Otherwise(
									"The tail is junk in both tuples",
									func(b *Argument, outsideRange Fact) {
										b.Show(
											"The tail is junk in both tuples",
											By(outsideRange))
									})
							}))))
				})
			firstFrameEntry := ctx.Lemma(Statement{
				Binders: "∀p:num. ∀f:(num → morphism_triple(set(A), bool)). ∀W:set(A). ∀j:num.",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "«lift arrows»(snd(«frame»(p, f, W)), j) = f(j)",
			},
				func(
					a *Argument,
					p *Expr[Nat],
					f *Arrow[Nat, inclusion],
					W *Expr[Set[A]],
					j *Expr[Nat],
					_ Fact,
				) {
					a.Do(Simp(Fwd(pairs.Snd), Fwd(pairs.Fst)))
					a.Do(Basic())
				})
			openSources := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀p:num. " +
					"∀f:(num → morphism_triple(set(A), bool)). " +
					"∀j:num.",
				Hypotheses: []string{
					"«into»(U, S)",
					"∀j:num. j ≤ p ⇒ f(j) ∈ S",
					"j ≤ p",
				},
				Conclusion: "f(j).source ∈ T",
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					U *Expr[Set[A]],
					S *Expr[Set[inclusion]],
					p *Expr[Nat],
					f *Arrow[Nat, inclusion],
					h2 Fact,
					j *Expr[Nat],
					h3 Fact,
				) {
					a.Show(
						"The source of each indexed site arrow is open",
						By(
							h3,
							h2,
							At(
								ctx.AtTypeVars(siteArrowData, TypeBinder.BindA[A]()), T, a.TermAs[inclusion]("f(j)"))))
				})
			tupleFrame := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀p:num. " +
					"∀t:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(open_site(T), S, p)",
				},
				Conclusion: "overlap_source(open_site(T), t) ∈ T ∧ " +
					"overlap_source(open_site(T), t) ⊆ «meet»(p, λi:num. «lift arrows»(snd(t), i)) ∧ " +
					"(∀j:num. j ≤ p ⇒ «lift arrows»(snd(t), j) ∈ S) ∧ " +
					"t = «frame»(p, λj:num. «lift arrows»(snd(t), j), overlap_source(open_site(T), t))",
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					S *Expr[Set[inclusion]],
					p *Expr[Nat],
					t *Expr[openOverlapTuple],
					overlap Fact,
				) {
					tupleData := a.Have(
						"Read the degree and legs of the overlap",
						"fst(t) = p ∧ "+
							"(∀j:num. p < j ⇒ snd(t, j) = junk) ∧ "+
							"(∀j:num. "+
							"    j ≤ p ⇒ "+
							"    «lift arrows»(snd(t), j) ∈ S ∧ "+
							"    «leg»(t, j) ∈ open_site(T).morphisms ∧ "+
							"    «leg»(t, j).source = overlap_source(open_site(T), t) ∧ "+
							"    «leg»(t, j).target = «lift arrows»(snd(t), j).source)",
						By(overlap, At(ctx.AtTypeVars(overlapEntries, TypeBinder.BindA[A]()), T, S, p, t)))
					coordinateLegs := a.Have(
						"Each leg is the inclusion of the common source into its member source",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j ≤ p",
							},
							Conclusion: "overlap_source(open_site(T), t) ∈ T ∧ " +
								"overlap_source(open_site(T), t) ⊆ «lift arrows»(snd(t), j).source ∧ " +
								"snd(t, j) = " +
								"(«lift arrows»(snd(t), j), " +
								"    «incl»(overlap_source(open_site(T), t), «lift arrows»(snd(t), j).source))",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							inRange := b.Assume()
							legEnds := b.Have(
								"The overlap leg lies in the site and has the prescribed ends",
								"«leg»(t, j) ∈ open_site(T).morphisms ∧ "+
									"«leg»(t, j).source = overlap_source(open_site(T), t) ∧ "+
									"«leg»(t, j).target = «lift arrows»(snd(t), j).source",
								By(inRange, tupleData))
							b.Show(
								"Each leg is the inclusion of the common source into its member source",
								By(
									legEnds,
									At(
										ctx.AtTypeVars(siteArrowData, TypeBinder.BindA[A]()),
										T,
										b.TermAs[inclusion]("«leg»(t, j)")),
									At(
										pairs.PairEta.Inst(
											TypeBinder.BindA[inclusion](), TypeBinder.BindB[inclusion]()),
										b.TermAs[Prod[inclusion, inclusion]]("snd(t, j)"))))
						}))
					a.Show(
						"Read the common source and the component frame",
						SplitConjAll(Case(
							"The zeroth leg shows the common source is open",
							Derive(func(b *Argument) {
								b.Show(
									"The zeroth leg shows the common source is open",
									By(At(coordinateLegs, b.TermAs[Nat]("0")), nat_order.ZeroLessEq))
							})),
							Case(
								"The common source lies in every member source",
								Derive(func(b *Argument) {
									b.Show(
										"The common source lies in every member source",
										By(
											coordinateLegs,
											At(
												ctx.AtTypeVars(subsetIntersection, TypeBinder.BindA[A]()),
												b.TermAs[Fun2[Nat, A, Bool]]("λi:num. (λj:num. «lift arrows»(snd(t), j))(i).source"),
												p,
												b.TermAs[Set[A]]("overlap_source(open_site(T), t)"))))
								})),
							Case(
								"Each bounded member belongs to the family",
								Derive(func(b *Argument) {
									b.Show(
										"Each bounded member belongs to the family",
										By(tupleData))
								})),
							Case(
								"The degree and the legs determine the framed tuple",
								Derive(func(b *Argument) {
									b.Show(
										"The degree and the legs determine the framed tuple",
										By(
											coordinateLegs,
											tupleData,
											At(
												ctx.AtTypeVars(tupleFromEntries, TypeBinder.BindA[A]()),
												p,
												b.TermAs[Fun[Nat, inclusion]]("λj:num. «lift arrows»(snd(t), j)"),
												b.TermAs[Set[A]]("overlap_source(open_site(T), t)"),
												t)))
								}))))
				})
			representativeMember := ctx.Lemma(Statement{
				Binders: "∀p j:num. ∀f:(num → morphism_triple(set(A), bool)).",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "«lift arrows»(snd(open_overlap_tuple(p, f)), j) = f(j)",
			},
				func(a *Argument, p, j *Expr[Nat], f *Arrow[Nat, inclusion], _ Fact) {
					a.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.Snd), Fwd(pairs.Fst)))
					a.Do(Basic())
				})
			factorOverlap := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀p:num. " +
					"∀t:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))).",
				Hypotheses: []string{
					"is_topology(T)",
					"«into»(U, S)",
					"t ∈ overlap_tuples(open_site(T), S, p)",
				},
				Conclusion: "∃c:prod(num, " +
					"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
					"∃k:morphism_triple(set(A), bool). " +
					"    c ∈ «components»(S, p) ∧ «factor»(t, c, k)",
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					U *Expr[Set[A]],
					S *Expr[Set[inclusion]],
					p *Expr[Nat],
					t *Expr[openOverlapTuple],
					h2 Fact,
				) {
					tupleGeometry := a.Have(
						"Read the given overlap as a tuple over a common open source",
						"overlap_source(open_site(T), t) ∈ T ∧ "+
							"overlap_source(open_site(T), t) ⊆ «meet»(p, λi:num. «lift arrows»(snd(t), i)) ∧ "+
							"(∀j:num. j ≤ p ⇒ «lift arrows»(snd(t), j) ∈ S) ∧ "+
							"t = «frame»(p, λj:num. «lift arrows»(snd(t), j), overlap_source(open_site(T), t))",
						By(h2, At(ctx.AtTypeVars(tupleFrame, TypeBinder.BindA[A]()), T, S, p, t)))
					a.Take(a.TermAs[openOverlapTuple](
						"open_overlap_tuple(p, λj:num. «lift arrows»(snd(t), j))"))
					a.Take(a.TermAs[inclusion](
						"«incl»(overlap_source(open_site(T), t), «meet»(p, λi:num. «lift arrows»(snd(t), i)))"))
					a.Do(SplitConjAll(Case(
						"The original member list gives a representative",
						Derive(func(b *Argument) {
							b.Show(
								"The original member list gives a representative",
								BySets(tupleGeometry))
						})),
						Case(
							"The given source includes into the open intersection",
							Derive(func(b *Argument) {
								b.Do(Derive(func(e *Argument) {
									sourcesOpen := e.Have(
										"The bounded list of member sources consists of opens",
										"∀j:num. j ≤ p ⇒ «lift arrows»(snd(t), j).source ∈ T",
										By(
											h2,
											tupleGeometry,
											At(
												ctx.AtTypeVars(openSources, TypeBinder.BindA[A]()),
												T,
												U,
												S,
												p,
												b.TermAs[Fun[Nat, inclusion]]("λj:num. «lift arrows»(snd(t), j)"))))
									meetOpen := e.Have(
										"Their finite intersection is open",
										"«meet»(p, λi:num. «lift arrows»(snd(t), i)) ∈ T",
										By(
											sourcesOpen,
											h2,
											At(
												ctx.AtTypeVars(intersectionOpen, TypeBinder.BindA[A]()),
												T,
												b.TermAs[Fun2[Nat, A, Bool]]("λj:num. (λj:num. «lift arrows»(snd(t), j))(j).source"),
												p)))
									e.Show(
										"The inclusion from the given source is a site arrow",
										By(
											meetOpen,
											tupleGeometry,
											At(
												ctx.AtTypeVars(inclusionArrow, TypeBinder.BindA[A]()),
												T,
												b.TermAs[Set[A]]("overlap_source(open_site(T), t)"),
												b.TermAs[Set[A]]("«meet»(p, λi:num. «lift arrows»(snd(t), i))"))))
								}))
							})),
						Case(
							"The factor starts at the source of the given overlap",
							Derive(func(b *Argument) {
								b.Show(
									"The factor starts at the source of the given overlap",
									By(At(
										category.TripleSourceDef.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindD[Bool]()),
										b.TermAs[Set[A]]("overlap_source(open_site(T), t)"),
										b.TermAs[Set[A]]("«meet»(p, λi:num. «lift arrows»(snd(t), i))"),
										b.TermAs[Bool]("⊤"))))
							})),
						Case(
							"The factor ends at the source of the representative",
							Derive(func(b *Argument) {
								b.Show(
									"The factor ends at the source of the representative",
									By(
										representativeSource.At(
											T,
											p,
											b.TermAs[Fun[Nat, inclusion]]("λj:num. «lift arrows»(snd(t), j)")),
										category.TripleTargetDef))
							})),
						Case(
							"Pulling back recovers the given overlap on every coordinate",
							Derive(func(b *Argument) {
								b.Show(
									"Pulling back recovers the given overlap on every coordinate",
									By(
										tupleGeometry,
										At(
											ctx.AtTypeVars(pullAlongArrow, TypeBinder.BindA[A]()),
											T,
											p,
											b.TermAs[Fun[Nat, inclusion]]("λj:num. «lift arrows»(snd(t), j)"),
											b.TermAs[inclusion](
												"«incl»(overlap_source(open_site(T), t), «meet»(p, λj:num. «lift arrows»(snd(t), j)))")),
										category.TripleSourceDef))
							}))))
				})
			factorsAgree := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀p:num. " +
					"∀t c d:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
					"∀k l:morphism_triple(set(A), bool).",
				Hypotheses: []string{
					"c ∈ «components»(S, p)",
					"d ∈ «components»(S, p)",
					"«factor»(t, c, k)",
					"«factor»(t, d, l)",
				},
				Conclusion: "c = d ∧ k = l",
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					S *Expr[Set[inclusion]],
					p *Expr[Nat],
					t, c, d *Expr[openOverlapTuple],
					k, l *Expr[inclusion],
					h2 Fact,
				) {
					factors := a.Conjuncts(
						h2,
						"The first tuple is a representative",
						"The second tuple is a representative",
						"The first factor is an arrow",
						"The first factor starts at the overlap source",
						"The first factor ends at its representative",
						"The first factor pulls back to the overlap",
						"The second factor is an arrow",
						"The second factor starts at the overlap source",
						"The second factor ends at its representative",
						"The second factor pulls back to the overlap")
					firstComponent, secondComponent := factors[0], factors[1]
					firstArrow, firstSource, firstTarget, firstPullback :=
						factors[2], factors[3], factors[4], factors[5]
					secondArrow, secondSource, secondTarget, secondPullback :=
						factors[6], factors[7], factors[8], factors[9]
					firstMembers, firstReading := a.UnpackAs[Fun[Nat, inclusion]](firstComponent, "f")
					secondMembers, secondReading := a.UnpackAs[Fun[Nat, inclusion]](secondComponent, "g")
					a.Do(Derive(func(e *Argument) {
						readings := e.Have(
							"Pullback to the common source gives both coordinate descriptions",
							"t = «frame»(p, f, k.source) ∧ t = «frame»(p, g, l.source)",
							By(
								firstPullback,
								secondPullback,
								firstReading,
								secondReading,
								At(ctx.AtTypeVars(pullAlongArrow, TypeBinder.BindA[A]()), T, p, firstMembers, k),
								At(ctx.AtTypeVars(pullAlongArrow, TypeBinder.BindA[A]()), T, p, secondMembers, l)))
						sameMembers := e.Have(
							"The two representatives have identical bounded members",
							"∀j:num. j ≤ p ⇒ f(j) = g(j)",
							Derive(func(b *Argument) {
								j := b.FixAs[Nat]("j")
								inRange := b.Assume()
								b.Show(
									"The two representatives have identical bounded members",
									By(
										Normalized,
										inRange,
										readings,
										At(
											ctx.AtTypeVars(firstFrameEntry, TypeBinder.BindA[A]()),
											p,
											firstMembers,
											a.TermAs[Set[A]]("k.source"),
											j),
										At(
											ctx.AtTypeVars(firstFrameEntry, TypeBinder.BindA[A]()),
											p,
											secondMembers,
											a.TermAs[Set[A]]("l.source"),
											j)))
							}))
						sameRepresentative := e.Have(
							"A representative depends only on the bounded members",
							"c = d",
							By(
								Normalized,
								sameMembers,
								firstReading,
								secondReading,
								membersDetermineRepresentative.At(p, firstMembers, secondMembers)))
						e.Show(
							"The two factor arrows have the same source and target",
							By(
								firstSource,
								secondSource,
								firstTarget,
								secondTarget,
								sameRepresentative,
								firstArrow,
								secondArrow,
								At(ctx.AtTypeVars(siteArrowData, TypeBinder.BindA[A]()), T, k),
								At(ctx.AtTypeVars(siteArrowData, TypeBinder.BindA[A]()), T, l)))
					}))
				})
			overlapComponents := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). ∀U:set(A). ∀S:set(morphism_triple(set(A), bool)). ∀p:num.",
				Hypotheses: []string{
					"is_topology(T)",
					"«into»(U, S)",
				},
				Conclusion: "overlap_decomposition(open_site(T), S, p, «components»(S, p))",
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					U *Expr[Set[A]],
					S *Expr[Set[inclusion]],
					p *Expr[Nat],
					h2 Fact,
				) {
					a.Do(Simp(Fwd(cech_complex.OverlapDecompositionDef)))
					a.Do(SplitConj(Case(
						"Every representative is an overlap tuple",
						Derive(func(b *Argument) {
							b.Do(Simp(Fwd(set_basic.SubsetDef)))
							b.FixAs[openOverlapTuple]("c")
							inComponents := b.Assume()
							members, firstReading := b.UnpackAs[Fun[Nat, inclusion]](inComponents, "f")
							b.Show(
								"Every representative is an overlap tuple",
								By(
									Normalized,
									h2,
									firstReading,
									At(ctx.AtTypeVars(representativeOverlap, TypeBinder.BindA[A]()), T, U, S, p, members)))
						})),
						Case(
							"Every overlap has a unique factorization",
							Derive(func(b *Argument) {
								t := b.FixAs[openOverlapTuple]("t")
								isOverlap := b.Assume()
								factorExists := b.Have(
									"The overlap factors through the intersection of its member sources",
									"∃c:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). "+
										"∃k:morphism_triple(set(A), bool). "+
										"    c ∈ «components»(S, p) ∧ "+
										"    (k ∈ open_site(T).morphisms ∧ "+
										"        k.source = overlap_source(open_site(T), t) ∧ "+
										"        k.target = overlap_source(open_site(T), c) ∧ "+
										"        t = overlap_pull(open_site(T), c, k))",
									By(h2, isOverlap, At(ctx.AtTypeVars(factorOverlap, TypeBinder.BindA[A]()), T, U, S, p, t)))
								c, k, chosenFactor := b.Unpack2As[openOverlapTuple, inclusion](factorExists, "c", "k")
								b.Take(c)
								b.Take(k)
								b.Show(
									"Every overlap has a unique factorization",
									SplitConjAll(Case(
										"The chosen tuple belongs to the representative family",
										Derive(func(b *Argument) {
											b.Show(
												"The chosen tuple belongs to the representative family",
												By(chosenFactor))
										})),
										Case(
											"The factor is an arrow of the site",
											Derive(func(b *Argument) {
												b.Show(
													"The factor is an arrow of the site",
													By(chosenFactor))
											})),
										Case(
											"The factor starts at the given overlap source",
											Derive(func(b *Argument) {
												b.Show(
													"The factor starts at the given overlap source",
													By(chosenFactor))
											})),
										Case(
											"The factor ends at the representative source",
											Derive(func(b *Argument) {
												b.Show(
													"The factor ends at the representative source",
													By(chosenFactor))
											})),
										Case(
											"Pullback along the factor gives the overlap",
											Derive(func(b *Argument) {
												b.Show(
													"Pullback along the factor gives the overlap",
													By(chosenFactor))
											})),
										Case(
											"A competing factor has the same representative",
											Derive(func(b *Argument) {
												d := b.FixAs[openOverlapTuple]("d")
												l := b.FixAs[inclusion]("l")
												otherFactor := b.Assume()
												b.Show(
													"A competing factor has the same representative",
													By(
														chosenFactor,
														otherFactor,
														At(ctx.AtTypeVars(factorsAgree, TypeBinder.BindA[A]()), T, S, p, t, d, c, l, k)))
											})),
										Case(
											"The factor arrow is unique between the two open sources",
											Derive(func(b *Argument) {
												d := b.FixAs[openOverlapTuple]("d")
												l := b.FixAs[inclusion]("l")
												otherFactor := b.Assume()
												b.Show(
													"The factor arrow is unique between the two open sources",
													By(
														chosenFactor,
														otherFactor,
														At(ctx.AtTypeVars(factorsAgree, TypeBinder.BindA[A]()), T, S, p, t, d, c, l, k)))
											}))))
							}))))
				})
			coverComponents := ctx.Lemma("∀T:is_topology(A). "+
				"    decomposable_coverage(open_site(T), open_site_coverage(T))",
				func(a *Argument, T topological_space.IsTopologyFact[on.T]) {
					a.Do(Simp(Fwd(cech_complex.DecomposableCoverageDef)))
					a.Do(SplitConj(Case(
						"The open inclusions form a coverage",
						Derive(func(b *Argument) {
							b.Show(
								"The open inclusions form a coverage",
								By(T, At(OpenSiteCoverage, b.TermAs[Set[Set[A]]]("T"))))
						})),
						Case(
							"A covering family has representatives in every degree",
							Derive(func(b *Argument) {
								U := b.FixAs[Set[A]]("U")
								S := b.FixAs[Set[inclusion]]("S")
								p := b.FixAs[Nat]("p")
								covering := b.Assume()
								b.Take(b.TermAs[Set[openOverlapTuple]](
									"«components»(S, p)"))
								arrowsInto := b.Have(
									"The members of a covering family have the indicated target",
									"∀f:morphism_triple(set(A), bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U",
									Derive(func(b *Argument) {
										coverageReading := b.Simplified(covering, Fwd(OpenSiteCoverageDef))
										b.Show(
											"The members of a covering family have the indicated target",
											BySets(coverageReading))
									}))
								b.Show(
									"A covering family has representatives in every degree",
									By(
										T,
										arrowsInto,
										At(
											ctx.AtTypeVars(overlapComponents, TypeBinder.BindA[A]()),
											b.TermAs[Set[Set[A]]]("T"),
											U,
											S,
											p)))
							}))))
				})
			commonLift := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀P:(set(A) → set(Z)). " +
					"∀a:(morphism_triple(set(A), bool) → Z → Z). " +
					"∀p:num. " +
					"∀y:(num → prod(morphism_triple(set(A), bool), Z)). " +
					"∀j:num.",
				Hypotheses: []string{
					"«into»(U, S)",
					"«identity push»(T, P, a)",
					"«compatible»(T, S, P, a, p, y)",
					"j ≤ p",
				},
				Conclusion: "«lift arrows»(y, j) ∈ S ∧ " +
					"«lift arrows»(y, j).source ∈ T ∧ " +
					"snd(y(0)) ∈ P(«lift arrows»(y, j).source) ∧ " +
					"snd(y(j)) = snd(y(0))",
			},
				func(
					arg *Argument,
					T *Expr[Set[Set[A]]],
					U *Expr[Set[A]],
					S *Expr[Set[inclusion]],
					P *Arrow2[Set[A], Z, Bool],
					a *Arrow2[inclusion, Z, Z],
					p *Expr[Nat],
					y *Arrow[Nat, Prod[inclusion, Z]],
					h2 Fact,
					j *Expr[Nat],
					h3 Fact,
				) {
					liftAssumptions := arg.Conjuncts(
						h2,
						"The arrows have a common target",
						"Pushforward acts as identity on the fibres",
						"The selected lifts have equal pushforward")
					twoLifts := arg.Have(
						"The current and zeroth lifts have the same pushforward",
						"«lift arrows»(y, j) ∈ S ∧ "+
							"«lift arrows»(y, 0) ∈ S ∧ "+
							"snd(y(j)) ∈ P(«lift arrows»(y, j).source) ∧ "+
							"snd(y(0)) ∈ P(«lift arrows»(y, 0).source) ∧ "+
							"a(«lift arrows»(y, j), snd(y(j))) = a(«lift arrows»(y, 0), snd(y(0)))",
						By(
							h3,
							At(liftAssumptions[2], j),
							At(liftAssumptions[2], arg.TermAs[Nat]("0")),
							nat_order.ZeroLessEq))
					twoArrows := arg.Have(
						"Both underlying arrows are site morphisms",
						"«lift arrows»(y, j) ∈ open_site(T).morphisms ∧ «lift arrows»(y, 0) ∈ open_site(T).morphisms",
						By(
							At(liftAssumptions[0], arg.TermAs[inclusion]("«lift arrows»(y, j)")),
							At(liftAssumptions[0], arg.TermAs[inclusion]("«lift arrows»(y, 0)")),
							twoLifts))
					samePoint := arg.Have(
						"Identity pushforward identifies the two lift values",
						"snd(y(j)) = snd(y(0))",
						By(
							twoArrows,
							twoLifts,
							At(
								liftAssumptions[1],
								arg.TermAs[inclusion]("«lift arrows»(y, j)"),
								arg.TermAs[Z]("snd(y(j))")),
							At(
								liftAssumptions[1],
								arg.TermAs[inclusion]("«lift arrows»(y, 0)"),
								arg.TermAs[Z]("snd(y(0))"))))
					arg.Show(
						"The common lift lies over the current member",
						By(
							samePoint,
							twoArrows,
							twoLifts,
							At(
								ctx.AtTypeVars(siteArrowData, TypeBinder.BindA[A]()),
								T,
								arg.TermAs[inclusion]("«lift arrows»(y, j)"))))
				})
			liftUnchanged := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀P:(set(A) → set(Z)). " +
					"∀a:(morphism_triple(set(A), bool) → Z → Z). " +
					"∀p:num. " +
					"∀c:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
					"∀z:Z. " +
					"∀j:num.",
				Hypotheses: []string{
					"«identity push»(T, P, a)",
					"c ∈ overlap_tuples(open_site(T), S, p)",
					"z ∈ P(overlap_source(open_site(T), c))",
					"j ≤ p",
				},
				Conclusion: "a(«leg»(c, j), z) = z",
			},
				func(
					arg *Argument,
					T *Expr[Set[Set[A]]],
					S *Expr[Set[inclusion]],
					P *Arrow[Set[A], Set[Z]],
					a *Arrow2[inclusion, Z, Z],
					p *Expr[Nat],
					c *Expr[openOverlapTuple],
					z *Expr[Z],
					h2 Fact,
					j *Expr[Nat],
					h3 Fact,
				) {
					liftGuards := arg.Conjuncts(
						h2,
						"The pushforward is the identity on fibres",
						"The tuple is an overlap",
						"The lift belongs to the fibre over the common source")
					coordinateLeg := arg.Have(
						"The coordinate leg is a site morphism from the overlap source",
						"«leg»(c, j) ∈ open_site(T).morphisms ∧ «leg»(c, j).source = overlap_source(open_site(T), c)",
						Derive(func(b *Argument) {
							overlapData := b.Have(
								"An overlap tuple has site arrows from its source at each bounded index",
								"fst(c) = p ∧ "+
									"(∀j:num. p < j ⇒ snd(c, j) = junk) ∧ "+
									"(∀j:num. "+
									"    j ≤ p ⇒ "+
									"    «lift arrows»(snd(c), j) ∈ S ∧ "+
									"    «leg»(c, j) ∈ open_site(T).morphisms ∧ "+
									"    «leg»(c, j).source = overlap_source(open_site(T), c) ∧ "+
									"    «leg»(c, j).target = «lift arrows»(snd(c), j).source)",
								By(liftGuards[1], At(ctx.AtTypeVars(overlapEntries, TypeBinder.BindA[A]()), T, S, p, c)))
							b.Show(
								"The coordinate leg is a site morphism from the overlap source",
								By(h3, overlapData))
						}))
					arg.Show(
						"The coordinate leg carries the lift to itself",
						By(liftGuards[2], coordinateLeg, At(liftGuards[0], arg.TermAs[inclusion]("«leg»(c, j)"), z)))
				})
			fibreComponents := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(set(A), bool)). " +
					"∀P:(set(A) → set(Z)). " +
					"∀a:(morphism_triple(set(A), bool) → Z → Z). " +
					"∀p:num.",
				Hypotheses: []string{
					"is_topology(T)",
					"«into»(U, S)",
					"«identity push»(T, P, a)",
					"«binary fibres»(T, P)",
				},
				Conclusion: "overlap_fibre_decomposition(open_site(T), P, a, S, p, «components»(S, p))",
			},
				func(
					arg *Argument,
					T *Expr[Set[Set[A]]],
					U *Expr[Set[A]],
					S *Expr[Set[inclusion]],
					P *Arrow2[Set[A], Z, Bool],
					a *Arrow2[inclusion, Z, Z],
					p *Expr[Nat],
					h2 Fact,
				) {
					arg.Do(Simp(Fwd(pointed_presheaf.OverlapFibreDecompositionDef)))
					arg.Do(SplitConj(Case(
						"The representatives give the overlap decomposition",
						Derive(func(b *Argument) {
							b.Show(
								"The representatives give the overlap decomposition",
								By(h2, At(ctx.AtTypeVars(overlapComponents, TypeBinder.BindA[A]()), T, U, S, p)))
						})),
						Case(
							"Compatible lifts have a unique representative and common lift value",
							Derive(func(b *Argument) {
								y := b.FixAs[Fun[Nat, Prod[inclusion, Z]]]("y")
								compatibleLifts := b.Assume()
								b.Do(Derive(func(e *Argument) {
									commonPoint := e.Have(
										"The zeroth lift value lies over every open member and equals every lift value",
										Statement{
											Binders: "∀j:num.",
											Hypotheses: []string{
												"j ≤ p",
											},
											Conclusion: "«lift arrows»(y, j) ∈ S ∧ " +
												"«lift arrows»(y, j).source ∈ T ∧ " +
												"snd(y(0)) ∈ P(«lift arrows»(y, j).source) ∧ " +
												"snd(y(j)) = snd(y(0))",
										},
										By(
											compatibleLifts,
											h2,
											At(
												ctx.AtTypeVars(commonLift, TypeBinder.BindA[A](), TypeBinder.BindZ[Z]()), T, U, S, P, a, p, y)))
									validTuple := e.Have(
										"The tuple of underlying arrows is an overlap",
										"open_overlap_tuple(p, λj:num. «lift arrows»(y, j)) ∈ overlap_tuples(open_site(T), S, p)",
										By(
											commonPoint,
											h2,
											At(
												ctx.AtTypeVars(representativeOverlap, TypeBinder.BindA[A]()),
												T,
												U,
												S,
												p,
												b.TermAs[Fun[Nat, inclusion]]("λj:num. «lift arrows»(y, j)"))))
									pointOverTuple := e.Have(
										"Finite intersection preservation gives the common lift over the representative",
										"snd(y(0)) ∈ P(overlap_source(open_site(T), open_overlap_tuple(p, λj:num. «lift arrows»(y, j))))",
										By(
											commonPoint,
											h2,
											At(
												ctx.AtTypeVars(intersectionFibre, TypeBinder.BindA[A](), TypeBinder.BindZ[Z]()),
												T,
												b.TermAs[Fun2[Nat, A, Bool]]("λj:num. (λj:num. «lift arrows»(y, j))(j).source"),
												P,
												b.TermAs[Z]("snd(y(0))"),
												p),
											representativeSource.At(
												T,
												p,
												b.TermAs[Fun[Nat, inclusion]]("λj:num. «lift arrows»(y, j)"))))
									e.Take(b.TermAs[openOverlapTuple](
										"open_overlap_tuple(p, λj:num. «lift arrows»(y, j))"))
									e.Take(b.TermAs[Z]("snd(y(0))"))
									e.Show(
										"Use the representative of the underlying tuple and the common lift",
										SplitConjAll(Case(
											"The underlying member arrows give a representative",
											Derive(func(b *Argument) {
												b.Show(
													"The underlying member arrows give a representative",
													BySets(commonPoint))
											})),
											Case(
												"The common lift lies over the representative source",
												Derive(func(b *Argument) {
													b.Show(
														"The common lift lies over the representative source",
														By(pointOverTuple))
												})),
											Case(
												"The representative has the required member in each coordinate",
												Derive(func(b *Argument) {
													j := b.FixAs[Nat]("j")
													inRange := b.Assume()
													b.Show(
														"The representative has the required member in each coordinate",
														By(
															inRange,
															At(
																ctx.AtTypeVars(representativeMember, TypeBinder.BindA[A]()),
																p,
																j,
																b.TermAs[Fun[Nat, inclusion]]("λj:num. «lift arrows»(y, j)"))))
												})),
											Case(
												"Pushing along any component leg preserves the common lift value",
												Derive(func(b *Argument) {
													j := b.FixAs[Nat]("j")
													inRange := b.Assume()
													b.Show(
														"Pushing along any component leg preserves the common lift value",
														By(
															At(commonPoint, j),
															inRange,
															pointOverTuple,
															validTuple,
															h2,
															At(
																ctx.AtTypeVars(liftUnchanged, TypeBinder.BindA[A](), TypeBinder.BindZ[Z]()),
																T,
																S,
																P,
																a,
																p,
																b.TermAs[openOverlapTuple](
																	"open_overlap_tuple(p, λj:num. «lift arrows»(y, j))"),
																b.TermAs[Z]("snd(y(0))"),
																j)))
												})),
											Case(
												"The bounded member arrows determine the competing representative",
												Derive(func(b *Argument) {
													b.FixAs[openOverlapTuple]("d")
													b.FixAs[Z]("w")
													otherLift := b.Assume()
													b.Do(Derive(func(m *Argument) {
														competingLift := m.Conjuncts(
															otherLift,
															"The competing tuple is a representative",
															"The competing lift belongs over its source",
															"The competing tuple has the prescribed member arrows",
															"The competing lift pushes to the prescribed values")
														members, firstReading := m.UnpackAs[Fun[Nat, inclusion]](competingLift[0], "f")
														sameMembers := m.Have(
															"At every bounded index the recorded members agree",
															"∀j:num. j ≤ p ⇒ f(j) = «lift arrows»(y, j)",
															Derive(func(b *Argument) {
																j := b.FixAs[Nat]("j")
																inRange := b.Assume()
																b.Show(
																	"At every bounded index the recorded members agree",
																	By(
																		Normalized,
																		At(competingLift[2], j),
																		inRange,
																		firstReading,
																		At(ctx.AtTypeVars(representativeMember, TypeBinder.BindA[A]()), p, j, members)))
															}))
														m.Show(
															"The competing tuple has the same bounded member list",
															By(
																Normalized,
																sameMembers,
																firstReading,
																membersDetermineRepresentative.At(
																	p,
																	members,
																	b.TermAs[Fun[Nat, inclusion]]("λj:num. «lift arrows»(y, j)"))))
													}))
												})),
											Case(
												"Its zeroth leg determines the competing lift value",
												Derive(func(b *Argument) {
													d := b.FixAs[openOverlapTuple]("d")
													w := b.FixAs[Z]("w")
													otherLift := b.Assume()
													otherOverlap := b.Have(
														"The competing representative is an overlap tuple",
														"d ∈ overlap_tuples(open_site(T), S, p)",
														Derive(func(m *Argument) {
															competingData := m.Conjuncts(
																otherLift,
																"The competing tuple is a representative",
																"The competing lift belongs over its source",
																"The competing tuple has the prescribed member arrows",
																"The competing lift pushes to the prescribed values")
															competingMembers := competingData[0]
															members, firstReading := m.UnpackAs[Fun[Nat, inclusion]](competingMembers, "f")
															m.Show(
																"The competing tuple is built from arrows in the covering family",
																By(
																	firstReading,
																	h2,
																	At(ctx.AtTypeVars(representativeOverlap, TypeBinder.BindA[A]()), T, U, S, p, members)))
														}))
													b.Show(
														"Its zeroth leg determines the competing lift value",
														By(
															otherOverlap,
															otherLift,
															h2,
															nat_order.ZeroLessEq,
															At(
																ctx.AtTypeVars(liftUnchanged, TypeBinder.BindA[A](), TypeBinder.BindZ[Z]()),
																T,
																S,
																P,
																a,
																p,
																d,
																w,
																b.TermAs[Nat]("0"))))
												}))))
								}))
							}))))
				})
			return ctx.Theorem(headline,
				func(a *Argument, _ topological_space.IsTopologyFact[on.T]) {
					a.Do(SplitConjAll(Case(
						"An overlap has a unique representative built from its member sources",
						Cite(overlapComponents)),
						Case(
							"Every open covering family has such representatives",
							Cite(coverComponents)),
						Case(
							"Compatible fibre values give a unique lift over the intersection",
							Cite(fibreComponents)),
						Case(
							"Deleting a member pulls back the corresponding face",
							Derive(func(b *Argument) {
								b.Show(
									"Deleting a member pulls back the corresponding face",
									By(At(ctx.AtTypeVars(deletionFace, TypeBinder.BindA[A]()), b.TermAs[Set[Set[A]]]("T"))))
							}))))
				})
		}),
})}
