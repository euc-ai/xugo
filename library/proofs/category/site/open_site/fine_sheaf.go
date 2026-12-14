package open_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cech_comparison"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// FineSheafAcyclic contracts positive Čech cochains by summing partition
// operators on overlaps with a new first member. Partitions on every cover
// then give acyclicity for Godement cohomology.
var FineSheafAcyclic = fineSheafAcyclicThm{family.Add(registry.ProofEntry{
	Name:    "FineSheafAcyclic",
	Reading: "The partition sums are formed locally and glued by the sheaf condition.",
	Key:     "prop_36c759b90f0bc2f",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), bool) → D → D).",
		Hypotheses: []string{
			"is_topology(T)",
			"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
		},
		Conclusion: "(∀U:set(A). " +
			"∀S:set(morphism_triple(set(A), bool)). " +
			"∀e:(morphism_triple(set(A), bool) → set(A) → D → D). " +
			"∀n:num. " +
			"    U ∈ T ∧ " +
			"    S ∈ open_site_coverage(T, U) ∧ " +
			"    open_partition_operators(R, T, F, res, U, S, e) ∧ " +
			"    0 < n ⇒ " +
			"    cocycles(«cech»(S), n) = coboundaries(«cech»(S), n)) ∧ " +
			"((∀U:set(A). ∀S:set(morphism_triple(set(A), bool)). " +
			"        U ∈ T ∧ S ∈ open_site_coverage(T, U) ⇒ " +
			"        (∃e:(morphism_triple(set(A), bool) → set(A) → D → D). " +
			"            open_partition_operators(R, T, F, res, U, S, e))) ⇒ " +
			"    sheaf_acyclic(R, open_site(T), ⋃T, open_site_lifts, «push», F, res))",
		Abbrev: Abbrev{
			{Name: "cech", Text: "λS:set(morphism_triple(set(A), bool)). " +
				"    site_cech_complex(R, open_site(T), F, res, S)"},

			{Name: "face", Text: "λn:num. " +
				"λi:num. " +
				"λα:(prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))) → D). " +
				"λt:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"    COND(t ∈ overlap_tuples(open_site(T), S, n + 1), " +
				"        α(overlap_delete(t, i)), " +
				"        F(overlap_source(open_site(T), t)).zero)"},
			{Name: "partition support", Text: "λV:set(A). λK:set(morphism_triple(set(A), bool)). " +
				"    finite(K) ∧ " +
				"    K ⊆ S ∧ " +
				"    (∀g:morphism_triple(set(A), bool). ∀Z:set(A). ∀v:D. " +
				"        g ∈ S ∧ g ∉ K ∧ Z ∈ T ∧ Z ⊆ V ∧ v ∈ F(Z ∩ g.source).carrier ⇒ e(g, Z, v) = F(Z).zero)"},
			{Name: "prepend", Text: "λg:morphism_triple(set(A), bool). " +
				"λf:(num → morphism_triple(set(A), bool)). " +
				"λj:num. " +
				"    COND(j = 0, g, f(j - 1))"},
			{Name: "reps", Text: "λS:set(morphism_triple(set(A), bool)). λn:num. " +
				"    {open_overlap_tuple(n, f) | " +
				"        f:(num → morphism_triple(set(A), bool)) | " +
				"        ∀j:num. j ≤ n ⇒ f(j) ∈ S}"},
			{Name: "skip", Text: "λf:(num → morphism_triple(set(A), bool)). λi:num. λj:num. " +
				"    f(COND(j < i, j, j + 1))"},
			{Name: "prep tuple", Text: "λp:num. " +
				"λf:(num → morphism_triple(set(A), bool)). " +
				"λg:morphism_triple(set(A), bool). " +
				"    open_overlap_tuple(p + 1, «prepend»(g, f))"},
			{Name: "source", Text: "λt:prod(num, " +
				"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"    overlap_source(open_site(T), t)"},
			{Name: "cut section", Text: "λV:set(A). λg:morphism_triple(set(A), bool). " +
				"    e(g, V, res(«incl»(V ∩ g.source, W ∩ g.source), v(g)))"},
			{Name: "partition sum", Text: "λV:set(A). λK:set(morphism_triple(set(A), bool)). " +
				"    module_sum(F(V).add, F(V).zero, K, «cut section»(V))"},
			{Name: "cochains", Text: "λn:num. site_cech_terms(open_site(T), F, res, S, n)"},
			{Name: "members of tuple", Text: "λc:prod(num, " +
				"        num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"λj:num. " +
				"    fst(snd(c, j))"},
			{Name: "local coordinate", Text: "λn:num. " +
				"λα:(prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))) → D). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"λV:set(A). " +
				"λK:set(morphism_triple(set(A), bool)). " +
				"    module_sum(F(V).add, " +
				"        F(V).zero, " +
				"        K, " +
				"        λg:morphism_triple(set(A), bool). " +
				"            e(g, " +
				"                V, " +
				"                res(«incl»(V ∩ g.source, «source»(c) ∩ g.source), " +
				"                    α(«prep tuple»(n, «members of tuple»(c), g)))))"},
			{Name: "weighted value", Text: "λn:num. " +
				"λα:(prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))) → D). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"λs:D. " +
				"    s ∈ F(«source»(c)).carrier ∧ " +
				"    (∀V:set(A). ∀K:set(morphism_triple(set(A), bool)). " +
				"        V ∈ T ∧ V ⊆ «source»(c) ∧ «partition support»(V, K) ⇒ " +
				"        res(«incl»(V, «source»(c)), s) = «local coordinate»(n, α, c, V, K))"},
			{Name: "coordinate choice", Text: "λn:num. " +
				"λα:(prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))) → D). " +
				"λc:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"εs:D. " +
				"    «weighted value»(n, α, c, s)"},
			{Name: "weighted summand", Text: "λW V:set(A). " +
				"λv:(morphism_triple(set(A), bool) → D). " +
				"λg:morphism_triple(set(A), bool). " +
				"    e(g, V, res(«incl»(V ∩ g.source, W ∩ g.source), v(g)))"},
			{Name: "weighted formula", Text: "λW:set(A). λv:(morphism_triple(set(A), bool) → D). λs:D. " +
				"    s ∈ F(W).carrier ∧ " +
				"    (∀V:set(A). ∀K:set(morphism_triple(set(A), bool)). " +
				"        V ∈ T ∧ V ⊆ W ∧ «partition support»(V, K) ⇒ " +
				"        res(«incl»(V, W), s) = module_sum(F(V).add, F(V).zero, K, «weighted summand»(W, V, v)))"},
			{Name: "face representative", Text: "λp i:num. " +
				"λc:prod(num, num → prod(morphism_triple(set(A), bool), morphism_triple(set(A), bool))). " +
				"    open_overlap_tuple(p, «skip»(«members of tuple»(c), i))"},
			{Name: "weighted local map", Text: "λV:set(A). λg:morphism_triple(set(A), bool). λx:E. " +
				"    e(g, V, res(«incl»(V ∩ g.source, W ∩ g.source), v(g, x)))"},
			{Name: "weighted local operator", Text: "λV:set(A). λK:set(morphism_triple(set(A), bool)). λx:E. " +
				"    module_sum(F(V).add, " +
				"        F(V).zero, " +
				"        K, " +
				"        λg:morphism_triple(set(A), bool). «weighted local map»(V, g, x))"},
			{Name: "degree module", Text: "λp:num. " +
				"    complex_module(site_cech_complex(R, open_site(T), F, res, S), p)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			prependIntersection := ctx.Lemma("∀p:num. ∀U:(num → set(A)). ∀V:set(A). "+
				"    ⋂{COND(j = 0, V, U(j - 1)):set(A) | j:num | j ≤ p + 1} = "+
				"    V ∩ ⋂{U(j):set(A) | j:num | j ≤ p}", func(
				a *Argument,
				p *Expr[Nat],
				U *Arrow2[Nat, A, Bool],
				V *Expr[Set[A]],
			) {
				claim1 := a.Have(
					"Prepending a set intersects it with the preceding intersection",
					"∀x:A. (∀j:num. j ≤ p + 1 ⇒ x ∈ COND(j = 0, V, U(j - 1))) ⇔ x ∈ V ∧ (∀j:num. j ≤ p ⇒ x ∈ U(j))",
					Derive(func(step2 *Argument) {
						step2.FixAs[A]("x")
						step2.Iff()
						step2.Forward(
							"A point in all prepended opens lies in both parts",
							func(direction3 *Argument, implication4 Fact) {
								direction3.Show(
									"Read the zeroth entry and the shifted original entries",
									SplitConj(Case(
										"The point lies in the prepended open",
										Derive(func(step5 *Argument) {
											step5.Show(
												"Use the zeroth entry of the prepended family",
												ByArith(At(implication4, step5.TermAs[Nat]("0"))))
										})),
										Case(
											"The point lies in all original opens",
											Derive(func(step6 *Argument) {
												step6.FixAs[Nat]("j")
												guard7 := step6.Assume()
												claim8 := step6.Have(
													"Prepending a set intersects it with the preceding intersection",
													"j + 1 ≤ p + 1 ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j",
													ByArith(guard7))
												step6.Show(
													"Use the next prepended index for each original open",
													By(claim8, At(implication4, step6.TermAs[Nat]("j + 1"))))
											}))))
							})
						step2.Backward(
							"A point in both parts lies in all prepended opens",
							func(d *Argument, h_4 Fact) {
								d.FixAs[Nat]("j")
								guard11 := d.Assume()
								d.Do(Derive(func(l *Argument) {
									memberData := l.Conjuncts(
										h_4,
										"The point is in the prepended open",
										"The point lies in all the original indexed opens")
									previousIndex := l.Have(
										"The preceding index is within the original degree",
										"j - 1 ≤ p",
										ByArith(guard11))
									l.Cases(l.TermAs[Bool]("j = 0"))
									l.When(
										"The zeroth entry is the prepended open",
										func(branch12 *Argument, indexCase13 Fact) {
											branch12.Show(
												"Use membership in the prepended open",
												By(indexCase13, memberData[0]))
										})
									l.Otherwise(
										"A positive index comes from the original list",
										func(branch14 *Argument, indexCase15 Fact) {
											branch14.Show(
												"Use membership at the preceding index",
												By(indexCase15, previousIndex, At(memberData[1], branch14.TermAs[Nat]("j - 1"))))
										})
								}))
							})
					}))
				a.Do(Simp(Fwd(set_basic.Extension)))
				x := a.FixAs[A]("x")
				a.Do(Derive(func(d *Argument) {
					prependedIntersectionMembership := d.Have(
						"Test membership in the prepended intersection on its indexed opens",
						"x ∈ ⋂{COND(j = 0, V, U(j - 1)):set(A) | j:num | j ≤ p + 1} ⇔ "+
							"∀j:num. j ≤ p + 1 ⇒ x ∈ COND(j = 0, V, U(j - 1))",
						Derive(func(step16 *Argument) {
							step16.Do(Simp(Fwd(set_basic.InInters)))
							step16.Iff()
							step16.Forward(
								"Membership in the intersection gives indexed membership",
								func(direction17 *Argument, implication18 Fact) {
									direction17.FixAs[Nat]("j")
									guard19 := direction17.Assume()
									claim20 := direction17.Have(
										"Prepending a set intersects it with the preceding intersection",
										"COND(j = 0, V, U(j - 1)) ∈ {COND(j = 0, V, U(j - 1)):set(A) | j:num | j ≤ p + 1}",
										BySets(guard19))
									direction17.Show(
										"The indexed open belongs to the prepended family",
										By(claim20, At(implication18, direction17.TermAs[Set[A]]("COND(j = 0, V, U(j - 1))"))))
								})
							step16.Backward(
								"Indexed membership gives membership in the intersection",
								func(direction21 *Argument, implication22 Fact) {
									direction21.FixAs[Set[A]]("u")
									guard23 := direction21.Assume()
									direction21.Do(Derive(func(l *Argument) {
										j, prependedIndex := l.ObtainAs[Nat](
											"Choose the index of this open in the prepended family",
											"∃j:num. j ≤ p + 1 ∧ u = COND(j = 0, V, U(j - 1))",
											BySets(guard23))
										l.Show(
											"Prepending a set intersects it with the preceding intersection",
											By(Normalized, prependedIndex, At(implication22, j)))
									}))
								})
						}))
					intersectionMembership := d.Have(
						"Test membership in the original intersection on its indexed opens",
						"x ∈ ⋂{U(j):set(A) | j:num | j ≤ p} ⇔ ∀j:num. j ≤ p ⇒ x ∈ U(j)",
						Derive(func(step24 *Argument) {
							step24.Do(Simp(Fwd(set_basic.InInters)))
							step24.Iff()
							step24.Forward(
								"Membership in the original intersection gives indexed membership",
								func(direction25 *Argument, implication26 Fact) {
									direction25.FixAs[Nat]("j")
									guard27 := direction25.Assume()
									claim28 := direction25.Have(
										"Prepending a set intersects it with the preceding intersection",
										"U(j) ∈ {U(j):set(A) | j:num | j ≤ p}",
										BySets(guard27))
									direction25.Show(
										"The indexed open belongs to the original family",
										By(claim28, At(implication26, direction25.TermAs[Set[A]]("U(j)"))))
								})
							step24.Backward(
								"Indexed membership gives membership in the original intersection",
								func(direction29 *Argument, implication30 Fact) {
									direction29.FixAs[Set[A]]("u")
									guard31 := direction29.Assume()
									direction29.Do(Derive(func(l *Argument) {
										j, memberIndex := l.ObtainAs[Nat](
											"Choose the index of this open in the original family",
											"∃j:num. j ≤ p ∧ u = U(j)",
											BySets(guard31))
										l.Show(
											"Prepending a set intersects it with the preceding intersection",
											By(Normalized, memberIndex, At(implication30, j)))
									}))
								})
						}))
					d.Show(
						"Prepending a set intersects it with the preceding intersection",
						By(At(claim1, x), prependedIntersectionMembership, intersectionMembership, set_basic.InInter))
				}))
			})

			codegeneracyExactness := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:((A → bool) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀H:(num → " +
					"        (prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D) → " +
					"        prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"        D). " +
					"∀n:num.",
				Hypotheses: []string{
					"module_site_presheaf(R, open_site(T), F, res)",
					"S ⊆ open_site(T).morphisms",
					"0 < n",
					"∀p:num. " +
						"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
						"        D). " +
						"    u ∈ «cech»(S).terms(p + 1) ⇒ H(p, u) ∈ «cech»(S).terms(p)",
					"∀p:num. module_homomorphism(R, «degree module»(p + 1), «degree module»(p), H(p))",
					"∀p:num. " +
						"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
						"        D). " +
						"    u ∈ «cech»(S).terms(p + 1) ⇒ " +
						"    H(p + 1, " +
						"        λt:prod(num, " +
						"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
						"            «face»(p + 1, 0, u, t)) = " +
						"    u",
					"∀p i:num. " +
						"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
						"        D). " +
						"    i ≤ p + 1 ∧ u ∈ «cech»(S).terms(p + 1) ⇒ " +
						"    H(p + 1, " +
						"        λt:prod(num, " +
						"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
						"            «face»(p + 1, i + 1, u, t)) = " +
						"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
						"        «face»(p, i, H(p, u), t)",
				},
				Conclusion: "cocycles(«cech»(S), n) = coboundaries(«cech»(S), n)",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				S *Expr[Set[inclusion]],
				H *Expr[Fun3[Nat, Fun[openOverlapTuple, D], openOverlapTuple, D]],
				n *Expr[Nat],
				h2 Fact,
			) {
				codegeneracyData := a.Conjuncts(
					h2,
					"The sections form a module presheaf",
					"The covering family lies in the site",
					"The degree is positive",
					"The codegeneracy sends cochains down one degree",
					"The codegeneracy is linear in every degree",
					"The first face gives the identity",
					"Later faces commute with the codegeneracy")
				cechIsComplex := a.Have(
					"The Čech construction is a cochain complex",
					"cochain_complex(R, «cech»(S))",
					By(
						codegeneracyData[0],
						codegeneracyData[1],
						At(
							cech_complex.SiteCechComplex.Inst(
								TypeBinder.BindA[Set[A]](),
								TypeBinder.BindB[B](),
								TypeBinder.BindD[D](),
								TypeBinder.BindM[inclusion]()),
							R,
							a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							F,
							res,
							S)))
				exactInSuccessorDegrees := a.Have(
					"The first codegeneracy contracts each successor degree",
					"∀p:num. cochain_exact_at(«cech»(S), p + 1)",
					Derive(func(step1 *Argument) {
						p := step1.FixAs[Nat]("p")
						step1.Do(Derive(func(d *Argument) {
							siteCategory := d.Have(
								"The open site is a category",
								"category(open_site(T))",
								By(h2, site.ModulePresheafSets, site.PresheafCategory))
							cofaceCochain := d.Have(
								"Each coface lands in the next cochain module",
								Statement{
									Binders: "∀k i:num. " +
										"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → D).",
									Hypotheses: []string{
										"u ∈ «cech»(S).terms(k)",
									},
									Conclusion: "(λt:prod(num, " +
										"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
										"    «face»(k, i, u, t)) ∈ " +
										"«cech»(S).terms(k + 1)",
								},
								Derive(func(step2 *Argument) {
									k := step2.FixAs[Nat]("k")
									i := step2.FixAs[Nat]("i")
									u := step2.FixAs[Fun[openOverlapTuple, D]]("u")
									guard3 := step2.Assume()
									step2.Show(
										"The linear first codegeneracy gives positive Čech exactness",
										By(
											guard3,
											siteCategory,
											codegeneracyData[1],
											At(
												cech_complex.SiteCechComplexTerms.Inst(
													TypeBinder.BindA[Set[A]](),
													TypeBinder.BindB[B](),
													TypeBinder.BindD[D](),
													TypeBinder.BindM[inclusion]()),
												R,
												step2.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
												F,
												res,
												S),
											At(
												cech_complex.CechCofaceCochain.Inst(
													TypeBinder.BindA[Set[A]](),
													TypeBinder.BindB[B](),
													TypeBinder.BindD[D](),
													TypeBinder.BindM[inclusion]()),
												step2.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
												F,
												res,
												S,
												k,
												i,
												u)))
								}))
							alternatingDifferential := d.Have(
								"The differential is the alternating sum of cofaces",
								Statement{
									Binders: "∀k:num. " +
										"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → D).",
									Hypotheses: []string{
										"u ∈ «cech»(S).terms(k)",
									},
									Conclusion: "«cech»(S).d(k, u) = " +
										"module_sum(«cech»(S).add, " +
										"    «cech»(S).zero, " +
										"    0 .. k + 1, " +
										"    λi:num. " +
										"        «cech»(S).smul(alternating_sign(R.one, R.neg, i), " +
										"            λt:prod(num, " +
										"                    num → " +
										"                    prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
										"                «face»(k, i, u, t)))",
								},
								Derive(func(step4 *Argument) {
									k := step4.FixAs[Nat]("k")
									u := step4.FixAs[Fun[openOverlapTuple, D]]("u")
									guard5 := step4.Assume()
									step4.Show(
										"The linear first codegeneracy gives positive Čech exactness",
										By(
											guard5,
											h2,
											codegeneracyData[1],
											At(
												cech_complex.CechDifferentialAlternating.Inst(
													TypeBinder.BindA[Set[A]](),
													TypeBinder.BindB[B](),
													TypeBinder.BindD[D](),
													TypeBinder.BindM[inclusion]()),
												R,
												step4.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
												F,
												res,
												S,
												k,
												u)))
								}))
							d.Show(
								"The linear first codegeneracy gives positive Čech exactness",
								By(
									At(cofaceCochain, d.TermAs[Nat]("p + 1")),
									alternatingDifferential,
									At(codegeneracyData[3], p),
									At(codegeneracyData[4], d.TermAs[Nat]("p + 1")),
									At(codegeneracyData[5], p),
									At(codegeneracyData[6], p),
									At(
										cochain_complex.FirstCodegeneracyAcyclic.Read(cechIsComplex),
										d.TermAs[Fun[Nat, Fun[Nat, Fun[Fun[openOverlapTuple, D], Fun[openOverlapTuple, D]]]]]("«face»"),
										d.TermAs[Fun2[Fun[openOverlapTuple, D], openOverlapTuple, D]](
											"H(p)"),
										d.TermAs[Fun2[Fun[openOverlapTuple, D], openOverlapTuple, D]](
											"H(p + 1)"),
										p)))
						}))
					}))
				successorDegree := a.Have(
					"The positive degree is the successor of its predecessor",
					"n - 1 + 1 = n",
					ByArith(codegeneracyData[2]))
				a.Show(
					"The linear first codegeneracy gives positive Čech exactness",
					By(
						successorDegree,
						At(exactInSuccessorDegrees, a.TermAs[Nat]("n - 1")),
						At(
							cochain_complex.CochainExactAtDef.Inst(
								TypeBinder.BindA[B](),
								TypeBinder.BindB[Fun[openOverlapTuple, D]]()),
							a.TermAs[ComplexOps[B, Fun[openOverlapTuple, D]]](
								"«cech»(S)"),
							n)))
			})

			canonicalSource := ctx.Lemma("∀T:set(set(A)). "+
				"∀p:num. "+
				"∀f:(num → morphism_triple(A → bool, bool)). "+
				"    «source»(open_overlap_tuple(p, f)) = ⋂{f(i).source:set(A) | i:num | i ≤ p}", func(
				a *Argument,
				T *Expr[Set[Set[A]]],
				p *Expr[Nat],
				f *Arrow[Nat, inclusion],
			) {
				a.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(cech_complex.OverlapSourceDef)))
				claim1 := a.Have(
					"The degree is nonnegative",
					"0 ≤ p",
					ByArith())
				a.Do(Simp(Fwd(pairs.Snd)))
				a.Show(
					"The representative source is the intersection of its member sources",
					By(claim1, pairs.Snd))
			})

			partitionSupports := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:((A → bool) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀W:set(A). " +
					"∀x:A.",
				Hypotheses: []string{
					"is_topology(T)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"W ∈ T",
					"W ⊆ U",
					"x ∈ W",
				},
				Conclusion: "∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). " +
					"    V ∈ T ∧ x ∈ V ∧ V ⊆ W ∧ «partition support»(V, K)",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				W *Expr[Set[A]],
				x *Expr[A],
				h2 Fact,
			) {
				supportAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The operators form a partition on the cover",
					"The smaller open belongs to the topology",
					"The smaller open lies in the covered open",
					"The point lies in the smaller open")
				pointInCoveredOpen := a.Have(
					"The point lies in the covered open",
					"x ∈ U",
					BySets(supportAssumptions[4], supportAssumptions[3]))
				partitionLaws := a.Unfolded(supportAssumptions[1], OpenPartitionOperatorsDef)
				V, K, localSupport := a.Obtain2As[Set[A], Set[inclusion]](
					"Choose a finite support around the point in the covered open",
					"∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). "+
						"    V ∈ T ∧ x ∈ V ∧ V ⊆ U ∧ «partition support»(V, K)",
					By(pointInCoveredOpen, partitionLaws))
				a.Take(a.TermAs[Set[A]]("V ∩ W"))
				a.Take(K)
				a.Show(
					"Choose an open neighborhood and a finite support for the local sum",
					BySets(
						Normalized,
						supportAssumptions[0],
						supportAssumptions[4],
						supportAssumptions[2],
						localSupport,
						At(topological_space.InterOpen.Inst[A](), T, V, W)))
			})

			prependedOverlap := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀p:num. " +
					"∀f:(num → morphism_triple(A → bool, bool)). " +
					"∀g:morphism_triple(A → bool, bool).",
				Hypotheses: []string{
					"is_topology(T)",
					"U ∈ T",
					"S ∈ open_site_coverage(T, U)",
					"∀j:num. j ≤ p ⇒ f(j) ∈ S",
					"g ∈ S",
				},
				Conclusion: "«prep tuple»(p, f, g) ∈ overlap_tuples(open_site(T), S, p + 1) ∧ " +
					"«source»(«prep tuple»(p, f, g)) = g.source ∩ «source»(open_overlap_tuple(p, f))",
			}, func(
				a *Argument,
				T *Expr[Set[Set[A]]],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				p *Expr[Nat],
				f *Arrow[Nat, inclusion],
				g *Expr[inclusion],
				h2 Fact,
			) {
				prependAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The covered open belongs to the topology",
					"The family covers the open",
					"The bounded list belongs to the cover",
					"The prepended arrow belongs to the cover")
				a.Show(
					"Prepending a covering member gives an overlap with the intersected source",
					SplitConj(Case(
						"The prepended representative belongs to the overlaps",
						Derive(func(step1 *Argument) {
							step1.Do(Derive(func(d *Argument) {
								coverArrows := d.Have(
									"The covering arrows lie in the site and have the common target",
									"∀f:morphism_triple(A → bool, bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U",
									Derive(func(step2 *Argument) {
										step2.Do(prependAssumptions[2].Simp(Fwd(OpenSiteCoverageDef)))
										step2.Show(
											"Prepending a covering member gives an overlap with the intersected source",
											BySets(prependAssumptions[2]))
									}))
								prependedDecomposition := d.Have(
									"Canonical representatives decompose overlaps in the next degree",
									"overlap_decomposition(open_site(T), S, p + 1, «reps»(S, p + 1))",
									By(prependAssumptions[0], coverArrows, OpenCoverOverlapComponents))
								prependedMembers := d.Have(
									"Each entry of the prepended list lies in the cover",
									"∀j:num. j ≤ p + 1 ⇒ «prepend»(g, f, j) ∈ S",
									Derive(func(step3 *Argument) {
										step3.FixAs[Nat]("j")
										guard4 := step3.Assume()
										claim5 := step3.Have(
											"Prepending a covering member gives an overlap with the intersected source",
											"j - 1 ≤ p",
											ByArith(guard4))
										step3.Cases(step3.TermAs[Bool]("j = 0"))
										step3.When(
											"The zeroth entry is the prepended arrow",
											func(branch6 *Argument, indexCase7 Fact) {
												branch6.Show(
													"Use membership of the prepended arrow",
													By(indexCase7, prependAssumptions[4]))
											})
										step3.Otherwise(
											"Each positive entry comes from the original list",
											func(branch8 *Argument, indexCase9 Fact) {
												branch8.Show(
													"Apply membership at the preceding index",
													By(indexCase9, claim5, At(prependAssumptions[3], branch8.TermAs[Nat]("j - 1"))))
											})
									}))
								isRepresentative := d.Have(
									"The prepended overlap belongs to the representative family",
									"«prep tuple»(p, f, g) ∈ «reps»(S, p + 1)",
									Derive(func(step10 *Argument) {
										claim11 := step10.Have(
											"Prepending a covering member gives an overlap with the intersected source",
											"∃members:(num → morphism_triple(A → bool, bool)). "+
												"    (∀j:num. j ≤ p + 1 ⇒ members(j) ∈ S) ∧ "+
												"    «prep tuple»(p, f, g) = open_overlap_tuple(p + 1, members)",
											Derive(func(step12 *Argument) {
												step12.Take(step12.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)"))
												step12.Show(
													"Prepending a covering member gives an overlap with the intersected source",
													By(prependedMembers))
											}))
										step10.Show(
											"Prepending a covering member gives an overlap with the intersected source",
											BySets(claim11))
									}))
								prependedOverlapReading := d.Unfolded(prependedDecomposition, cech_complex.OverlapDecompositionDef)
								d.Show(
									"Prepending a covering member gives an overlap with the intersected source",
									BySets(Normalized, isRepresentative, prependedOverlapReading))
							}))
						})),
						Case(
							"The new overlap source is the intersection with the prepended source",
							Derive(func(step13 *Argument) {
								claim14 := step13.Have(
									"Prepending a covering member gives an overlap with the intersected source",
									"(λj:num. «prepend»(g, f, j).source) = λj:num. COND(j = 0, g.source, f(j - 1).source)",
									Derive(func(step15 *Argument) {
										step15.Do(Funext())
										step15.FixAs[Nat]("j")
										step15.FixAs[A]("ẋ")
										step15.Cases(step15.TermAs[Bool]("j = 0"))
										step15.When(
											"The zeroth source is the source of the prepended arrow",
											func(branch16 *Argument, indexCase17 Fact) {
												branch16.Show(
													"Read the zeroth source",
													By(indexCase17))
											})
										step15.Otherwise(
											"A positive index selects an original member source",
											func(branch18 *Argument, indexCase19 Fact) {
												branch18.Show(
													"Read the source at the preceding index",
													By(indexCase19))
											})
									}))
								step13.Show(
									"Intersect with the prepended source",
									By(
										claim14,
										At(
											ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
											T,
											step13.TermAs[Nat]("p + 1"),
											step13.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
										At(ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()), T, p, f),
										At(
											ctx.AtTypeVars(prependIntersection, TypeBinder.BindA[A]()),
											p,
											step13.TermAs[Fun2[Nat, A, Bool]]("λj:num. f(j).source"),
											step13.TermAs[Set[A]]("g.source"))))
							}))))
			})

			skipAfterPrepend := ctx.Lemma("∀f:(num → morphism_triple(A → bool, bool)). "+
				"∀g:morphism_triple(A → bool, bool). "+
				"∀i:num. "+
				"    (λj:num. «prepend»(g, f, COND(j < 0, j, j + 1))) = f ∧ "+
				"    (λj:num. «prepend»(g, f, COND(j < i + 1, j, j + 1))) = "+
				"    λj:num. COND(j = 0, g, «skip»(f, i, j - 1))", func(
				a *Argument,
				f *Arrow[Nat, inclusion],
				g *Expr[inclusion],
				i *Expr[Nat],
			) {
				a.Show(
					"Deletion shifts the retained indices past the removed entry",
					SplitConj(Case(
						"Deleting the first entry returns the original list",
						Derive(func(step1 *Argument) {
							step1.Do(Funext())
							step1.FixAs[Nat]("j")
							claim2 := step1.Have(
								"Deletion shifts the retained indices past the removed entry",
								"¬(j < 0) ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j",
								ByArith())
							step1.Show(
								"The successor shift and its inverse cancel",
								By(claim2))
						})),
						Case(
							"Deleting later leaves the prepended member and omits the original coordinate",
							Derive(func(step3 *Argument) {
								step3.Do(Funext())
								step3.FixAs[Nat]("j")
								step3.Cases(step3.TermAs[Bool]("j = 0"))
								step3.When(
									"The zeroth entry remains the prepended member",
									func(branch4 *Argument, indexCase5 Fact) {
										claim6 := branch4.Have(
											"Deletion shifts the retained indices past the removed entry",
											"j < i + 1",
											ByArith(indexCase5))
										branch4.Show(
											"The deletion index lies after zero",
											By(claim6, indexCase5))
									})
								step3.Otherwise(
									"Compare the shifted original coordinate",
									func(branch7 *Argument, indexCase8 Fact) {
										branch7.Cases(branch7.TermAs[Bool]("j < i + 1"))
										branch7.When(
											"Before the omitted entry deletion keeps the index",
											func(branch9 *Argument, indexCase10 Fact) {
												claim11 := branch9.Have(
													"Deletion shifts the retained indices past the removed entry",
													"j - 1 < i",
													ByArith(indexCase8, indexCase10))
												branch9.Show(
													"The corresponding original index lies before the omitted entry",
													By(indexCase8, indexCase10, claim11))
											})
										branch7.Otherwise(
											"At and after the omitted entry deletion shifts the index",
											func(branch12 *Argument, indexCase13 Fact) {
												claim14 := branch12.Have(
													"Deletion shifts the retained indices past the removed entry",
													"¬(j - 1 < i) ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j ∧ j - 1 + 1 = j",
													ByArith(indexCase8, indexCase13))
												branch12.Show(
													"The two shifts select the same original entry",
													By(indexCase8, indexCase13, claim14))
											})
									})
							}))))
			})

			prependFaceGeometry := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀p i:num. " +
					"∀f:(num → morphism_triple(A → bool, bool)). " +
					"∀g:morphism_triple(A → bool, bool).",
				Hypotheses: []string{
					"is_topology(T)",
				},
				Conclusion: "overlap_delete(«prep tuple»(p, f, g), 0) = " +
					"overlap_pull(open_site(T), " +
					"    open_overlap_tuple(p, f), " +
					"    «incl»(«source»(«prep tuple»(p, f, g)), «source»(open_overlap_tuple(p, f)))) ∧ " +
					"overlap_delete(«prep tuple»(p + 1, f, g), i + 1) = " +
					"overlap_pull(open_site(T), " +
					"    open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «skip»(f, i, j - 1))), " +
					"    «incl»(«source»(«prep tuple»(p + 1, f, g)), " +
					"        «source»(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «skip»(f, i, j - 1))))))",
			}, func(
				a *Argument,
				T *Expr[Set[Set[A]]],
				p, i *Expr[Nat],
				f *Arrow[Nat, inclusion],
				g *Expr[inclusion],
				h2 topological_space.IsTopologyFact[on.T],
			) {
				a.Show(
					"Deletion after prepending is pullback from the appropriate representative",
					SplitConj(Case(
						"The first face pulls back the original representative",
						Derive(func(step1 *Argument) {
							step1.Do(Derive(func(d *Argument) {
								deleteRepresentative := d.Have(
									"Deletion of a coordinate is pullback of the retained list",
									"∀k j:num. ∀q:(num → morphism_triple(A → bool, bool)). "+
										"    overlap_delete(open_overlap_tuple(k + 1, q), j) = "+
										"    overlap_pull(open_site(T), "+
										"        open_overlap_tuple(k, λiʹ:num. «skip»(q, j, iʹ)), "+
										"        «incl»(⋂{q(i).source:set(A) | i:num | i ≤ k + 1}, "+
										"            ⋂{«skip»(q, j, i).source:set(A) | i:num | i ≤ k}))",
									By(h2, At(OpenCoverOverlapComponents, T)))
								deleteFirstMembers := d.Have(
									"Deleting the first entry returns the original list",
									"(λj:num. «prepend»(g, f, COND(j < 0, j, j + 1))) = f",
									By(At(ctx.AtTypeVars(skipAfterPrepend, TypeBinder.BindA[A]()), f, g, d.TermAs[Nat]("0"))))
								d.Show(
									"Deletion after prepending is pullback from the appropriate representative",
									By(
										deleteFirstMembers,
										At(
											deleteRepresentative,
											p,
											d.TermAs[Nat]("0"),
											d.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
										At(
											ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
											T,
											d.TermAs[Nat]("p + 1"),
											d.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
										At(ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()), T, p, f)))
							}))
						})),
						Case(
							"A later face pulls back the prepended representative of the retained list",
							Derive(func(step2 *Argument) {
								step2.Do(Derive(func(d *Argument) {
									deleteRepresentative := d.Have(
										"Deletion of a coordinate is pullback of the retained list",
										"∀k j:num. ∀q:(num → morphism_triple(A → bool, bool)). "+
											"    overlap_delete(open_overlap_tuple(k + 1, q), j) = "+
											"    overlap_pull(open_site(T), "+
											"        open_overlap_tuple(k, λiʹ:num. «skip»(q, j, iʹ)), "+
											"        «incl»(⋂{q(i).source:set(A) | i:num | i ≤ k + 1}, "+
											"            ⋂{«skip»(q, j, i).source:set(A) | i:num | i ≤ k}))",
										By(h2, At(OpenCoverOverlapComponents, T)))
									deleteLaterMembers := d.Have(
										"Deleting a later entry keeps the prepended member and skips one original entry",
										"(λj:num. «prepend»(g, f, COND(j < i + 1, j, j + 1))) = "+
											"λj:num. COND(j = 0, g, «skip»(f, i, j - 1))",
										By(At(ctx.AtTypeVars(skipAfterPrepend, TypeBinder.BindA[A]()), f, g, i)))
									d.Show(
										"Deletion after prepending is pullback from the appropriate representative",
										By(
											deleteLaterMembers,
											At(
												deleteRepresentative,
												d.TermAs[Nat]("p + 1"),
												d.TermAs[Nat]("i + 1"),
												d.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
											At(
												ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
												T,
												d.TermAs[Nat]("p + 1 + 1"),
												d.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
											At(
												ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
												T,
												d.TermAs[Nat]("p + 1"),
												d.TermAs[Fun[Nat, inclusion]]("λj:num. COND(j = 0, g, «skip»(f, i, j - 1))"))))
								}))
							}))))
			})

			weightedSection := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:(set(A) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀W:set(A). " +
					"∀v:(morphism_triple(A → bool, bool) → D).",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"W ∈ T",
					"W ⊆ U",
					"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ v(g) ∈ F(W ∩ g.source).carrier",
				},
				Conclusion: "∃s:D. «weighted formula»(W, v, s)",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				W *Expr[Set[A]],
				v *Arrow[inclusion, D],
				h2 Fact,
			) {
				weightedAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The family covers the open",
					"The operators form a partition on the cover",
					"The overlap source is open",
					"The overlap source lies in the covered open",
					"Each input is a section over the intersected source")
				carrierSheaf := a.Have(
					"The section carriers and restrictions form a sheaf of sets",
					"sheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(weightedAssumptions[0], weightedAssumptions[1], site.ModuleSheafSets, OpenSiteSheaf))
				carrierPresheaf := a.Have(
					"The section carriers and restrictions form a presheaf of sets",
					"presheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(carrierSheaf, presheaf.SheafPresheaf))
				a.Do(weightedAssumptions[2].Simp(Fwd(OpenSiteCoverageDef)))
				a.Do(Derive(func(d *Argument) {
					memberSourcesOpen := d.Have(
						"Every source of a covering member is open",
						"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ g.source ∈ T",
						BySets(Normalized, weightedAssumptions[2]))
					intersectionsOpen := d.Have(
						"Intersecting the given opens with a member source gives opens",
						Statement{
							Binders: "∀V:set(A). ∀g:morphism_triple(A → bool, bool).",
							Hypotheses: []string{
								"V ∈ T",
								"V ⊆ W",
								"g ∈ S",
							},
							Conclusion: "V ∩ g.source ∈ T ∧ " +
								"W ∩ g.source ∈ T ∧ " +
								"V ∩ g.source ⊆ W ∩ g.source ∧ " +
								"res(«incl»(V ∩ g.source, W ∩ g.source), v(g)) ∈ F(V ∩ g.source).carrier",
						},
						Derive(func(step1 *Argument) {
							V := step1.FixAs[Set[A]]("V")
							g := step1.FixAs[inclusion]("g")
							guard2 := step1.Assume()
							claim3 := step1.Have(
								"Compatible local weighted sums give a unique section",
								"V ∩ g.source ∈ T ∧ W ∩ g.source ∈ T ∧ V ∩ g.source ⊆ W ∩ g.source",
								BySets(
									Normalized,
									guard2,
									weightedAssumptions[0],
									weightedAssumptions[4],
									At(memberSourcesOpen, g),
									At(topological_space.InterOpen.Inst[A](), T, V, step1.TermAs[Set[A]]("g.source")),
									At(topological_space.InterOpen.Inst[A](), T, W, step1.TermAs[Set[A]]("g.source"))))
							step1.Show(
								"Compatible local weighted sums give a unique section",
								By(
									claim3,
									guard2,
									At(weightedAssumptions[6], g),
									At(
										presheaf.RestrictIn.Read(carrierPresheaf),
										step1.TermAs[Set[A]]("W ∩ g.source"),
										step1.TermAs[Set[A]]("V ∩ g.source"),
										step1.TermAs[D]("v(g)"))))
						}))
					summandRestrictionData := d.Unfolded(weightedAssumptions[3], OpenPartitionOperatorsDef)
					operatorLaws := d.Conjuncts(
						summandRestrictionData,
						"Each partition operator is linear",
						"Partition operators commute with restriction",
						"Each point has a finite partition support",
						"The weighted restrictions sum to the original section")
					summandInCarrier := d.Have(
						"Each weighted summand is a section on the smaller open",
						Statement{
							Binders: "∀V:set(A). ∀g:morphism_triple(A → bool, bool).",
							Hypotheses: []string{
								"V ∈ T",
								"V ⊆ W",
								"g ∈ S",
							},
							Conclusion: "«weighted summand»(W, V, v, g) ∈ F(V).carrier",
						},
						Derive(func(step4 *Argument) {
							V := step4.FixAs[Set[A]]("V")
							g := step4.FixAs[inclusion]("g")
							guard5 := step4.Assume()
							claim6 := step4.Have(
								"Compatible local weighted sums give a unique section",
								"V ⊆ U",
								BySets(weightedAssumptions[5], guard5))
							step4.Show(
								"Compatible local weighted sums give a unique section",
								By(
									guard5,
									claim6,
									At(intersectionsOpen, V, g),
									At(operatorLaws[0], g, V),
									module_homomorphism.HomIn))
						}))
					summandNatural := d.Have(
						"The weighted summands commute with restriction",
						Statement{
							Binders: "∀V Z:set(A). ∀g:morphism_triple(A → bool, bool).",
							Hypotheses: []string{
								"V ∈ T",
								"Z ∈ T",
								"Z ⊆ V",
								"V ⊆ W",
								"g ∈ S",
							},
							Conclusion: "res(«incl»(Z, V), «weighted summand»(W, V, v, g)) = «weighted summand»(W, Z, v, g)",
						},
						Derive(func(step7 *Argument) {
							V := step7.FixAs[Set[A]]("V")
							Z := step7.FixAs[Set[A]]("Z")
							g := step7.FixAs[inclusion]("g")
							guard8 := step7.Assume()
							step7.Do(Derive(func(l *Argument) {
								nestedIntersections := l.Have(
									"Both intersections are opens nested inside the proper member sources",
									"V ⊆ U ∧ Z ⊆ W ∧ Z ∩ g.source ⊆ V ∩ g.source",
									BySets(weightedAssumptions[5], guard8))
								composeRestrictions := l.Have(
									"The two successive restrictions equal restriction along the composite inclusion",
									"res(«incl»(Z ∩ g.source, V ∩ g.source), res(«incl»(V ∩ g.source, W ∩ g.source), v(g))) = "+
										"res(«incl»(Z ∩ g.source, W ∩ g.source), v(g))",
									By(
										guard8,
										nestedIntersections,
										At(intersectionsOpen, V, g),
										At(intersectionsOpen, Z, g),
										At(weightedAssumptions[6], g),
										At(
											presheaf.RestrictTwice.Read(carrierPresheaf),
											l.TermAs[Set[A]]("W ∩ g.source"),
											l.TermAs[Set[A]]("V ∩ g.source"),
											l.TermAs[Set[A]]("Z ∩ g.source"),
											l.TermAs[D]("v(g)"))))
								l.Show(
									"Compatible local weighted sums give a unique section",
									By(
										guard8,
										nestedIntersections,
										composeRestrictions,
										At(intersectionsOpen, V, g),
										At(operatorLaws[1], g, V, Z, l.TermAs[D]("res(«incl»(V ∩ g.source, W ∩ g.source), v(g))"))))
							}))
						}))
					supportControlsSummands := d.Have(
						"A support for the operators is a support for the weighted summands",
						Statement{
							Binders: "∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)).",
							Hypotheses: []string{
								"V ⊆ W",
								"«partition support»(V, K)",
							},
							Conclusion: "finite(K) ∧ " +
								"K ⊆ S ∧ " +
								"(∀Z:set(A). ∀g:morphism_triple(A → bool, bool). " +
								"    Z ∈ T ∧ Z ⊆ V ∧ g ∈ S ∧ g ∉ K ⇒ «weighted summand»(W, Z, v, g) = F(Z).zero)",
						},
						Derive(func(step9 *Argument) {
							step9.FixAs[Set[A]]("V")
							step9.FixAs[Set[inclusion]]("K")
							guard10 := step9.Assume()
							step9.Show(
								"Compatible local weighted sums give a unique section",
								SplitConj(Case(
									"The support is a finite subset of the cover",
									Derive(func(step11 *Argument) {
										step11.Show(
											"Read the size and membership conditions from the support",
											By(guard10))
									})),
									Case(
										"Outside the support the weighted summand vanishes",
										Derive(func(step12 *Argument) {
											Z := step12.FixAs[Set[A]]("Z")
											g := step12.FixAs[inclusion]("g")
											guard13 := step12.Assume()
											claim14 := step12.Have(
												"Compatible local weighted sums give a unique section",
												"Z ⊆ W",
												BySets(guard13, guard10))
											step12.Show(
												"Apply the vanishing law to the restricted input section",
												By(guard13, guard10, claim14, At(intersectionsOpen, Z, g)))
										}))))
						}))
					partitionSupportsNearPoints := d.Have(
						"Choose a finite partition support near each point of the overlap",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ W",
							},
							Conclusion: "∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). " +
								"    V ∈ T ∧ x ∈ V ∧ V ⊆ W ∧ «partition support»(V, K)",
						},
						Derive(func(step15 *Argument) {
							x := step15.FixAs[A]("x")
							guard16 := step15.Assume()
							step15.Show(
								"Compatible local weighted sums give a unique section",
								By(
									weightedAssumptions[0],
									weightedAssumptions[3],
									weightedAssumptions[4],
									weightedAssumptions[5],
									guard16,
									At(partitionSupports, R, T, F, res, U, S, e, W, x)))
						}))
					summandsLocallyFinite := d.Have(
						"Only the supported weighted summands can contribute near each point",
						Statement{
							Binders: "∀x:A.",
							Hypotheses: []string{
								"x ∈ W",
							},
							Conclusion: "∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). " +
								"    V ∈ T ∧ " +
								"    x ∈ V ∧ " +
								"    V ⊆ W ∧ " +
								"    (finite(K) ∧ " +
								"        K ⊆ S ∧ " +
								"        (∀Z:set(A). ∀g:morphism_triple(A → bool, bool). " +
								"            Z ∈ T ∧ Z ⊆ V ∧ g ∈ S ∧ g ∉ K ⇒ «weighted summand»(W, Z, v, g) = F(Z).zero))",
						},
						Derive(func(step17 *Argument) {
							x := step17.FixAs[A]("x")
							guard18 := step17.Assume()
							step17.Do(Derive(func(l *Argument) {
								V, K, localSupport := l.Obtain2As[Set[A], Set[inclusion]](
									"Choose a finite partition support near the point",
									"∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). "+
										"    V ∈ T ∧ x ∈ V ∧ V ⊆ W ∧ «partition support»(V, K)",
									By(guard18, At(partitionSupportsNearPoints, x)))
								l.Take(V)
								l.Take(K)
								l.Show(
									"Choose an open neighborhood and a finite support for the local sum",
									By(localSupport, At(supportControlsSummands, V, K)))
							}))
						}))
					s, sumSection := d.ObtainAs[D](
						"The weighted summands glue to a section",
						"∃s:D. "+
							"    s ∈ F(W).carrier ∧ "+
							"    (∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)). "+
							"        V ∈ T ∧ "+
							"        V ⊆ W ∧ "+
							"        (finite(K) ∧ "+
							"            K ⊆ S ∧ "+
							"            (∀Z:set(A). ∀g:morphism_triple(A → bool, bool). "+
							"                Z ∈ T ∧ Z ⊆ V ∧ g ∈ S ∧ g ∉ K ⇒ «weighted summand»(W, Z, v, g) = F(Z).zero)) ⇒ "+
							"        res(«incl»(V, W), s) = «partition sum»(V, K))",
						By(
							weightedAssumptions[0],
							weightedAssumptions[1],
							weightedAssumptions[4],
							summandInCarrier,
							summandNatural,
							summandsLocallyFinite,
							OpenLocallyFiniteSectionSum.At(
								R,
								T,
								F,
								res,
								W,
								S,
								d.TermAs[Fun2[Set[A], inclusion, D]]("«cut section»"))))
					sumData := d.Conjuncts(
						sumSection,
						"The glued sum is a section on the overlap",
						"The sum restricts to the specified local finite sums")
					partitionSumsOnSubopens := d.Have(
						"The glued section equals the finite partition sum on each supported open",
						Statement{
							Binders: "∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)).",
							Hypotheses: []string{
								"V ∈ T",
								"V ⊆ W",
								"«partition support»(V, K)",
							},
							Conclusion: "res(«incl»(V, W), s) = «partition sum»(V, K)",
						},
						Derive(func(step19 *Argument) {
							V := step19.FixAs[Set[A]]("V")
							K := step19.FixAs[Set[inclusion]]("K")
							guard20 := step19.Assume()
							step19.Show(
								"Compatible local weighted sums give a unique section",
								By(guard20, At(supportControlsSummands, V, K), At(sumData[1], V, K)))
						}))
					d.Take(s)
					d.Show(
						"The glued section has the stated partition sums",
						By(sumData[0], partitionSumsOnSubopens))
				}))
			})

			canonicalCoordinates := ctx.Lemma(Statement{
				Binders: "∀p j:num. ∀f:(num → morphism_triple(A → bool, bool)).",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "«members of tuple»(open_overlap_tuple(p, f), j) = f(j)",
			}, func(a *Argument, p, j *Expr[Nat], f *Arrow[Nat, inclusion], h2 Fact) {
				a.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.Snd)))
				a.Show(
					"Canonical representatives record their bounded member list",
					By(h2, pairs.Fst))
			})

			representativesAgree := ctx.Lemma("∀p:num. ∀f g:(num → morphism_triple(A → bool, bool)). "+
				"    open_overlap_tuple(p, f) = open_overlap_tuple(p, g) ⇔ ∀j:num. j ≤ p ⇒ f(j) = g(j)", func(
				a *Argument,
				p *Expr[Nat],
				f, g *Arrow[Nat, inclusion],
			) {
				a.Iff()
				a.Forward(
					"Equal tuples record equal bounded members",
					func(direction1 *Argument, implication2 Fact) {
						j := direction1.FixAs[Nat]("j")
						guard3 := direction1.Assume()
						direction1.Show(
							"Read the bounded member from both tuples",
							By(
								guard3,
								implication2,
								At(ctx.AtTypeVars(canonicalCoordinates, TypeBinder.BindA[A]()), p, j, f),
								At(ctx.AtTypeVars(canonicalCoordinates, TypeBinder.BindA[A]()), p, j, g)))
					})
				a.Backward(
					"Equal bounded member lists give the same tuple",
					func(direction4 *Argument, implication5 Fact) {
						bounded := direction4.TermAs[Set[Nat]]("{k:num | k ≤ p}")
						firstSources := direction4.TermAs[Fun[Nat, Set[A]]]("λk:num. f(k).source")
						secondSources := direction4.TermAs[Fun[Nat, Set[A]]]("λk:num. g(k).source")
						sourcesAgree := direction4.Have(
							"Equal covering members have equal sources",
							"∀k:num. k ∈ {i:num | i ≤ p} ⇒ f(k).source = g(k).source",
							Derive(func(b *Argument) {
								k := b.FixAs[Nat]("k")
								kBounded := b.Assume()
								b.Show(
									"Use the member equality at the retained index",
									BySets(kBounded, implication5.At(k)))
							}))
						sourceImagesAgree := direction4.Have(
							"The images of the bounded index set coincide",
							"image(λk:num. f(k).source, {k:num | k ≤ p}) = image(λk:num. g(k).source, {k:num | k ≤ p})",
							By(sourcesAgree, set_image.ImageCongruence.At(firstSources, secondSources, bounded)))
						sameSources := direction4.Have(
							"The two representatives have the same family of member sources",
							"{f(k).source:set(A) | k:num | k ≤ p} = {g(k).source:set(A) | k:num | k ≤ p}",
							BySets(sourceImagesAgree))
						direction4.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.PairEq)))
						direction4.Do(Funext())
						direction4.Show(
							"Compare the degrees and coordinate functions",
							SplitConj(Case(
								"The degrees are equal",
								Derive(func(step7 *Argument) {
									step7.Show(
										"Both representatives have degree p",
										Refl())
								})),
								Case(
									"The coordinate functions are equal",
									Derive(func(step8 *Argument) {
										j := step8.FixAs[Nat]("j")
										step8.Cases(step8.TermAs[Bool]("j ≤ p"))
										step8.When(
											"Within the degree the members and their legs agree",
											func(branch9 *Argument, indexCase10 Fact) {
												branch9.Show(
													"Use the common family of sources and the equal members",
													By(indexCase10, At(implication5, j), sameSources))
											})
										step8.Otherwise(
											"Above the degree both tuples use the junk coordinate",
											func(branch11 *Argument, indexCase12 Fact) {
												branch11.Show(
													"Use the out-of-range coordinate of each tuple",
													By(indexCase12))
											})
									}))))
					})
			})

			prependedRepresentativesAgree := ctx.Lemma(Statement{
				Binders: "∀p:num. " +
					"∀f h:(num → morphism_triple(A → bool, bool)). " +
					"∀g:morphism_triple(A → bool, bool).",
				Hypotheses: []string{
					"open_overlap_tuple(p, f) = open_overlap_tuple(p, h)",
				},
				Conclusion: "«prep tuple»(p, f, g) = «prep tuple»(p, h, g)",
			}, func(
				a *Argument,
				p *Expr[Nat],
				f, h *Arrow[Nat, inclusion],
				g *Expr[inclusion],
				h2 Fact,
			) {
				sameMembers := a.Have(
					"The original representatives agree on bounded members",
					"∀j:num. j ≤ p ⇒ f(j) = h(j)",
					By(h2, At(ctx.AtTypeVars(representativesAgree, TypeBinder.BindA[A]()), p, f, h)))
				samePrependedMembers := a.Have(
					"The prepended representatives agree on bounded members",
					"∀j:num. j ≤ p + 1 ⇒ «prepend»(g, f, j) = «prepend»(g, h, j)",
					Derive(func(step1 *Argument) {
						step1.FixAs[Nat]("j")
						guard2 := step1.Assume()
						step1.Cases(step1.TermAs[Bool]("j = 0"))
						step1.When(
							"The two prepended lists have the same first member",
							func(branch3 *Argument, indexCase4 Fact) {
								branch3.Show(
									"Both zeroth entries are the prepended member",
									By(indexCase4))
							})
						step1.Otherwise(
							"Positive entries agree by the original list equality",
							func(branch5 *Argument, indexCase6 Fact) {
								claim7 := branch5.Have(
									"Equal member lists remain equal after prepending",
									"j - 1 ≤ p",
									ByArith(guard2))
								branch5.Show(
									"Apply equality at the preceding index",
									By(indexCase6, claim7, At(sameMembers, branch5.TermAs[Nat]("j - 1"))))
							})
					}))
				a.Show(
					"Equal member lists remain equal after prepending",
					By(
						samePrependedMembers,
						At(
							ctx.AtTypeVars(representativesAgree, TypeBinder.BindA[A]()),
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)"),
							a.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, h, j)"))))
			})

			extendWeightedCoordinates := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:((A → bool) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀p:num. " +
					"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → D).",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"U ∈ T",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"u ∈ «cochains»(p + 1)",
				},
				Conclusion: "∃w:(prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"        D). " +
					"    w ∈ «cochains»(p) ∧ " +
					"    (∀c:prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
					"        c ∈ «reps»(S, p) ⇒ " +
					"        «weighted formula»(«source»(c), " +
					"            λg:morphism_triple(A → bool, bool). " +
					"                u(open_overlap_tuple(p + 1, " +
					"                        λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
					"            w(c)))",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				p *Expr[Nat],
				u *Arrow[openOverlapTuple, D],
				h2 Fact,
			) {
				cochainAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The covered open is open",
					"The family covers the open",
					"The operators form a partition on the cover",
					"The input lies in the higher cochain module")
				sitePresheaf := a.Have(
					"The section carriers form a presheaf on the site",
					"site_presheaf(open_site(T), λV:set(A). F(V).carrier, res)",
					By(cochainAssumptions[1], site.ModuleSheafPresheaf, site.ModulePresheafSets))
				a.Do(cochainAssumptions[3].Simp(Fwd(OpenSiteCoverageDef)))
				a.Do(Derive(func(d *Argument) {
					coverArrows := d.Have(
						"Each covering arrow belongs to the site and has the common target",
						"∀f:morphism_triple(A → bool, bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U",
						BySets(cochainAssumptions[3]))
					coverInSite := d.Have(
						"All covering arrows are site morphisms",
						"S ⊆ open_site(T).morphisms",
						BySets(coverArrows))
					overlapDecomposition := d.Have(
						"Canonical representatives decompose the overlaps in this degree",
						"overlap_decomposition(open_site(T), S, p, «reps»(S, p))",
						By(cochainAssumptions[0], coverArrows, OpenCoverOverlapComponents))
					coordinateExists := d.Have(
						"For each representative the weighted section exists",
						Statement{
							Binders: "∀c:prod(num, " +
								"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
							Hypotheses: []string{
								"c ∈ «reps»(S, p)",
							},
							Conclusion: "∃s:D. " +
								"    «weighted formula»(«source»(c), " +
								"        λg:morphism_triple(A → bool, bool). " +
								"            u(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
								"        s)",
						},
						Derive(func(step1 *Argument) {
							step1.FixAs[openOverlapTuple]("c")
							representative := step1.Assume()
							step1.Do(Derive(func(l *Argument) {
								f, representativeMembers := l.ObtainAs[Fun[Nat, inclusion]](
									"Read the member list of this representative",
									"∃f:(num → morphism_triple(A → bool, bool)). "+
										"    c = open_overlap_tuple(p, f) ∧ (∀j:num. j ≤ p ⇒ f(j) ∈ S)",
									BySets(representative))
								memberListData := l.Conjuncts(
									representativeMembers,
									"The chosen list gives the representative",
									"Its bounded members lie in the covering family")
								membersAgree := l.Have(
									"Its representative coordinates recover the entries of the chosen member list",
									"∀j:num. j ≤ p ⇒ «members of tuple»(c, j) = f(j) ∧ «members of tuple»(c, j) ∈ S",
									Derive(func(step3 *Argument) {
										j := step3.FixAs[Nat]("j")
										guard4 := step3.Assume()
										step3.Show(
											"Weighted representative values extend to a cochain",
											By(
												Normalized,
												guard4,
												memberListData[0],
												At(memberListData[1], j),
												At(ctx.AtTypeVars(canonicalCoordinates, TypeBinder.BindA[A]()), p, j, f)))
									}))
								recoverRepresentative := l.Have(
									"Rebuilding the tuple from its own members gives the same tuple",
									"open_overlap_tuple(p, λj:num. «members of tuple»(c, j)) = c",
									By(
										membersAgree,
										memberListData[0],
										At(
											ctx.AtTypeVars(representativesAgree, TypeBinder.BindA[A]()),
											p,
											l.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
											f)))
								overlapReading := l.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef)
								tupleInOverlap := l.Have(
									"This representative is an overlap tuple",
									"c ∈ overlap_tuples(open_site(T), S, p)",
									BySets(representative, overlapReading))
								sourceIsOpen := l.Have(
									"The overlap source is open",
									"«source»(c) ∈ T",
									By(
										tupleInOverlap,
										sitePresheaf,
										site.PresheafCategory,
										cech_complex.OverlapSourceObject,
										At(OpenSiteParts.Inst[A](), T)))
								zerothIndexInRange := l.Have(
									"The zeroth index lies within the degree",
									"0 ≤ p",
									ByArith())
								zerothSourceWithinCover := l.Have(
									"The zeroth member source lies within the covered open",
									"f(0).source ⊆ U",
									By(
										Normalized,
										zerothIndexInRange,
										At(memberListData[1], l.TermAs[Nat]("0")),
										At(coverArrows, l.TermAs[inclusion]("f(0)")),
										At(OpenSiteParts.Inst[A](), T)))
								zerothSourceInFamily := l.Have(
									"The zeroth source belongs to the source family of this tuple",
									"f(0).source ∈ {f(i).source:set(A) | i:num | i ≤ p}",
									BySets(zerothIndexInRange))
								intersectionOfSources := l.Have(
									"The overlap source is the intersection of the member sources",
									"«source»(c) = ⋂{f(i).source:set(A) | i:num | i ≤ p}",
									By(memberListData[0], At(ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()), T, p, f)))
								sourceInsideCover := l.Have(
									"The overlap source lies within the covered open",
									"«source»(c) ⊆ U",
									BySets(Normalized, intersectionOfSources, zerothSourceInFamily, zerothSourceWithinCover))
								cochainAssumptions := l.Conjuncts(
									h2,
									"The opens form a topology",
									"The sections form a module sheaf",
									"The covered open is open",
									"The family covers the open",
									"The operators form a partition on the cover",
									"The input lies in the higher cochain module")
								tupleMembersInCover := l.Have(
									"Each bounded coordinate of the tuple is a member of the cover",
									"∀j:num. j ≤ p ⇒ «members of tuple»(c, j) ∈ S",
									By(membersAgree))
								weightedInputs := l.Have(
									"The cochain values on prepended tuples are sections on the intersected sources",
									Statement{
										Binders: "∀g:morphism_triple(A → bool, bool).",
										Hypotheses: []string{
											"g ∈ S",
										},
										Conclusion: "u( " +
											"    open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) ∈ " +
											"F(«source»(c) ∩ g.source).carrier",
									},
									Derive(func(step5 *Argument) {
										g := step5.FixAs[inclusion]("g")
										guard6 := step5.Assume()
										claim7 := step5.Have(
											"Weighted representative values extend to a cochain",
											"open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))) ∈ "+
												"overlap_tuples(open_site(T), S, p + 1) ∧ "+
												"overlap_source(open_site(T), "+
												"    open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = "+
												"g.source ∩ overlap_source(open_site(T), c)",
											By(
												cochainAssumptions[0],
												cochainAssumptions[2],
												cochainAssumptions[3],
												tupleMembersInCover,
												guard6,
												recoverRepresentative,
												At(
													ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
													T,
													U,
													S,
													p,
													step5.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
													g)))
										step5.Show(
											"Weighted representative values extend to a cochain",
											By(
												cochainAssumptions[5],
												claim7,
												At(
													cech_complex.InSiteCechTerms.Inst(
														TypeBinder.BindA[Set[A]](),
														TypeBinder.BindB[B](),
														TypeBinder.BindD[D](),
														TypeBinder.BindM[inclusion]()),
													step5.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
													F,
													res,
													S,
													step5.TermAs[Nat]("p + 1"),
													u),
												At(
													set_algebra.InterComm.Inst[A](),
													step5.TermAs[Set[A]]("g.source"),
													step5.TermAs[Set[A]]("«source»(c)"))))
									}))
								l.Show(
									"Weighted representative values extend to a cochain",
									By(
										cochainAssumptions[0],
										cochainAssumptions[1],
										cochainAssumptions[3],
										cochainAssumptions[4],
										sourceIsOpen,
										sourceInsideCover,
										weightedInputs,
										At(
											ctx.AtTypeVars(
												weightedSection, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindD[D]()),
											R,
											T,
											F,
											res,
											U,
											S,
											e,
											l.TermAs[Set[A]]("«source»(c)"),
											l.TermAs[Fun[inclusion, D]](
												"λg:morphism_triple(A → bool, bool). "+
													"    u(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))"))))
							}))
						}))
					chosenCoordinate := d.Have(
						"Choose a weighted section at each representative",
						Statement{
							Binders: "∀c:prod(num, " +
								"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
							Hypotheses: []string{
								"c ∈ «reps»(S, p)",
							},
							Conclusion: "«weighted formula»(«source»(c), " +
								"    λg:morphism_triple(A → bool, bool). " +
								"        u(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
								"    «coordinate choice»(p, u, c))",
						},
						Derive(func(step8 *Argument) {
							c := step8.FixAs[openOverlapTuple]("c")
							representative := step8.Assume()
							claim10 := step8.Have(
								"Weighted representative values extend to a cochain",
								"∃s:D. "+
									"    s ∈ F(overlap_source(open_site(T), c)).carrier ∧ "+
									"    (∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)). "+
									"        V ∈ T ∧ "+
									"        V ⊆ overlap_source(open_site(T), c) ∧ "+
									"        (finite(K) ∧ "+
									"            K ⊆ S ∧ "+
									"            (∀g:morphism_triple(A → bool, bool). ∀Z:set(A). ∀v:D. "+
									"                g ∈ S ∧ g ∉ K ∧ Z ∈ T ∧ Z ⊆ V ∧ v ∈ F(Z ∩ g.source).carrier ⇒ "+
									"                e(g, Z, v) = F(Z).zero)) ⇒ "+
									"        res(«incl»(V, overlap_source(open_site(T), c)), s) = "+
									"        module_sum(F(V).add, "+
									"            F(V).zero, "+
									"            K, "+
									"            λg:morphism_triple(A → bool, bool). "+
									"                e(g, "+
									"                    V, "+
									"                    res(«incl»(V ∩ g.source, overlap_source(open_site(T), c) ∩ g.source), "+
									"                        u(open_overlap_tuple(p + 1, "+
									"                                λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))))))",
								By(representative, At(coordinateExists, c)))
							step8.Show(
								"Verify the coordinate formula on canonical representatives",
								By(claim10))
						}))
					coordinateInCarrier := d.Have(
						"Each chosen value is a section on the representative source",
						Statement{
							Binders: "∀c:prod(num, " +
								"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
							Hypotheses: []string{
								"c ∈ «reps»(S, p)",
							},
							Conclusion: "«coordinate choice»(p, u, c) ∈ F(«source»(c)).carrier",
						},
						Derive(func(step11 *Argument) {
							c := step11.FixAs[openOverlapTuple]("c")
							representative := step11.Assume()
							step11.Show(
								"Verify the coordinate formula on canonical representatives",
								By(representative, At(chosenCoordinate, c)))
						}))
					w, extendedCochain := d.ObtainAs[Fun[openOverlapTuple, D]](
						"Extend these representative values to a cochain",
						"∃w:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
							"        D). "+
							"    w ∈ «cochains»(p) ∧ "+
							"    (∀c:prod(num, "+
							"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
							"        c ∈ «reps»(S, p) ⇒ w(c) = «coordinate choice»(p, u, c))",
						By(
							sitePresheaf,
							coverInSite,
							overlapDecomposition,
							coordinateInCarrier,
							At(
								cech_complex.CechExtendComponentValues.Inst(
									TypeBinder.BindA[Set[A]](),
									TypeBinder.BindB[B](),
									TypeBinder.BindD[D](),
									TypeBinder.BindM[inclusion]()),
								d.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
								F,
								res,
								S,
								p,
								d.TermAs[Set[openOverlapTuple]](
									"«reps»(S, p)"),
								d.TermAs[Fun[openOverlapTuple, D]](
									"λc:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
										"    «coordinate choice»(p, u, c)"))))
					d.Take(w)
					d.Show(
						"Weighted representative values extend to a cochain",
						SplitConj(Case(
							"The extended function is a cochain",
							Derive(func(step13 *Argument) {
								step13.Show(
									"Read cochain membership from the extension",
									By(extendedCochain))
							})),
							Case(
								"Verify the coordinate formula on canonical representatives",
								Derive(func(step14 *Argument) {
									c := step14.FixAs[openOverlapTuple]("c")
									representative := step14.Assume()
									step14.Do(Derive(func(l *Argument) {
										extendedCochainData := l.Conjuncts(
											extendedCochain,
											"The extended function is a cochain",
											"Its representative values are the chosen sections")
										l.Show(
											"Weighted representative values extend to a cochain",
											By(Normalized, representative, At(extendedCochainData[1], c), At(chosenCoordinate, c)))
									}))
								}))))
				}))
			})

			sectionsAgreeOnSupportedOpens := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:(set(A) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀W:set(A). " +
					"∀s t:D.",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"W ∈ T",
					"W ⊆ U",
					"s ∈ F(W).carrier",
					"t ∈ F(W).carrier",
					"∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)). " +
						"    V ∈ T ∧ V ⊆ W ∧ «partition support»(V, K) ⇒ res(«incl»(V, W), s) = res(«incl»(V, W), t)",
				},
				Conclusion: "s = t",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				W *Expr[Set[A]],
				s, t *Expr[D],
				h2 Fact,
			) {
				localEqualityAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The operators form a partition on the cover",
					"The overlap source is open",
					"The overlap source lies in the covered open",
					"The first value is a section over the overlap",
					"The second value is a section over the overlap",
					"The values agree on the opens with finite support")
				carrierSheaf := a.Have(
					"The section carriers form a sheaf of sets",
					"sheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(localEqualityAssumptions[0], localEqualityAssumptions[1], site.ModuleSheafSets, OpenSiteSheaf))
				carrierPresheaf := a.Have(
					"The carriers with their restrictions form a presheaf of sets",
					"presheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(carrierSheaf, presheaf.SheafPresheaf))
				equalGerms := a.Have(
					"The two sections have equal germs at every point",
					Statement{
						Binders: "∀x:A.",
						Hypotheses: []string{
							"x ∈ W",
						},
						Conclusion: "sheaf_germ(T, " +
							"    λV:set(A). F(V).carrier, " +
							"    λV:set(A). λZ:set(A). res(«incl»(Z, V)), " +
							"    x, " +
							"    W, " +
							"    s) = " +
							"sheaf_germ(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)), x, W, t)",
					},
					Derive(func(step1 *Argument) {
						x := step1.FixAs[A]("x")
						guard2 := step1.Assume()
						step1.Do(Derive(func(d *Argument) {
							V, K, localSupport := d.Obtain2As[Set[A], Set[inclusion]](
								"Choose a finite partition support near this point",
								"∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). "+
									"    V ∈ T ∧ x ∈ V ∧ V ⊆ W ∧ «partition support»(V, K)",
								By(
									localEqualityAssumptions[0],
									localEqualityAssumptions[2],
									localEqualityAssumptions[3],
									localEqualityAssumptions[4],
									guard2,
									At(partitionSupports, R, T, F, res, U, S, e, W, x)))
							sameLocalSum := d.Have(
								"Both restrictions use the same finite partition sum",
								"res(«incl»(V, W), s) = res(«incl»(V, W), t)",
								By(localSupport, At(localEqualityAssumptions[7], V, K)))
							neighborhood := d.Have(
								"The supporting open is a neighborhood inside the overlap",
								"V ∈ T ∧ x ∈ V ∧ V ⊆ W",
								By(localSupport))
							d.Show(
								"The sections have the same germ at the point",
								By(
									neighborhood,
									localEqualityAssumptions[3],
									localEqualityAssumptions[5],
									localEqualityAssumptions[6],
									sameLocalSum,
									At(presheaf.GermRestrict.Read(carrierPresheaf), x, W, V, s),
									At(presheaf.GermRestrict.Read(carrierPresheaf), x, W, V, t)))
						}))
					}))
				a.Show(
					"Equal germs determine the same section",
					By(
						localEqualityAssumptions[3],
						localEqualityAssumptions[5],
						localEqualityAssumptions[6],
						equalGerms,
						At(presheaf.GermsDetermineSection.Read(carrierSheaf), W, s, t)))
			})

			chooseCodegeneracy := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:((A → bool) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D).",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"U ∈ T",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
				},
				Conclusion: "∃H:(num → " +
					"        (prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D) → " +
					"        prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"        D). " +
					"∀p:num. " +
					"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"        D). " +
					"    u ∈ «cochains»(p + 1) ⇒ " +
					"    H(p, u) ∈ «cochains»(p) ∧ " +
					"    (∀c:prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
					"        c ∈ «reps»(S, p) ⇒ " +
					"        «weighted formula»(«source»(c), " +
					"            λg:morphism_triple(A → bool, bool). " +
					"                u(open_overlap_tuple(p + 1, " +
					"                        λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
					"            H(p, u, c)))",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				h2 Fact,
			) {
				a.Conjuncts(
					h2,
					"The open family is a topology",
					"The given sections and restrictions form a module sheaf",
					"The covered set is open",
					"The family covers the open set",
					"The chosen operators form a partition on the cover")
				a.Take(a.TermAs[Fun3[Nat, Fun[openOverlapTuple, D], openOverlapTuple, D]](
					"λp:num. " +
						"λu:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
						"        D). " +
						"εw:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
						"        D). " +
						"    w ∈ «cochains»(p) ∧ " +
						"    (∀c:prod(num, " +
						"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
						"        c ∈ «reps»(S, p) ⇒ " +
						"        «weighted formula»(«source»(c), " +
						"            λg:morphism_triple(A → bool, bool). " +
						"                u(open_overlap_tuple(p + 1, " +
						"                        λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
						"            w(c)))"))
				a.Show(
					"Choose the operator across all cochain degrees",
					Cite(extendWeightedCoordinates))
			})

			sourceWithinCover := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀p:num. " +
					"∀c:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
				Hypotheses: []string{
					"is_topology(T)",
					"U ∈ T",
					"S ∈ open_site_coverage(T, U)",
					"c ∈ overlap_tuples(open_site(T), S, p)",
				},
				Conclusion: "«source»(c) ∈ T ∧ «source»(c) ⊆ U",
			}, func(
				a *Argument,
				T *Expr[Set[Set[A]]],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				p *Expr[Nat],
				c *Expr[openOverlapTuple],
				h2 Fact,
			) {
				sourceAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The covered open is open",
					"The family covers the open",
					"The tuple is an overlap")
				a.Do(sourceAssumptions[2].Simp(Fwd(OpenSiteCoverageDef)))
				a.Do(Derive(func(d *Argument) {
					coverArrows := d.Have(
						"Each covering arrow belongs to the site and targets the covered open",
						"∀f:morphism_triple(A → bool, bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U",
						BySets(sourceAssumptions[2]))
					zerothIndexInRange := d.Have(
						"The zeroth index lies within the degree",
						"0 ≤ p",
						ByArith())
					zerothLeg := d.Have(
						"The zeroth coordinate supplies a covering member and its leg",
						"«members of tuple»(c, 0) ∈ S ∧ "+
							"snd(snd(c, 0)) ∈ open_site(T).morphisms ∧ "+
							"open_site(T).target(snd(snd(c, 0))) = open_site(T).source(«members of tuple»(c, 0))",
						Derive(func(step1 *Argument) {
							step1.Do(sourceAssumptions[3].Simp(Fwd(cech_complex.InOverlapTuples)))
							step1.Do(Derive(func(l *Argument) {
								overlapLegs := l.Conjuncts(
									sourceAssumptions[3],
									"The first coordinate is the degree",
									"Each bounded member lies in the cover",
									"Each bounded leg is a site morphism",
									"Each leg targets the source of its member",
									"Each leg begins at the common overlap source",
									"Each composite leg is the inclusion into the covered open",
									"Coordinates above the degree are junk")
								l.Show(
									"The representative source is an open inside the covered open",
									By(
										zerothIndexInRange,
										At(overlapLegs[1], l.TermAs[Nat]("0")),
										At(overlapLegs[2], l.TermAs[Nat]("0")),
										At(overlapLegs[3], l.TermAs[Nat]("0")),
										At(OpenSiteParts.Inst[A](), T)))
							}))
						}))
					legSource := d.Have(
						"The zeroth leg has the overlap source",
						"snd(snd(c, 0)).source ∈ T ∧ "+
							"snd(snd(c, 0)).source ⊆ «members of tuple»(c, 0).source ∧ "+
							"«members of tuple»(c, 0).source ⊆ U ∧ "+
							"«source»(c) = snd(snd(c, 0)).source",
						By(
							Normalized,
							zerothLeg,
							At(coverArrows, d.TermAs[inclusion]("«members of tuple»(c, 0)")),
							At(OpenSiteParts.Inst[A](), T),
							At(
								cech_complex.OverlapSourceDef.Inst(
									TypeBinder.BindA[Set[A]](), TypeBinder.BindM[inclusion]()),
								d.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
								c)))
					d.Show(
						"The representative source is an open inside the covered open",
						BySets(legSource))
				}))
			})

			partitionSumIdentity := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:(set(A) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀W:set(A). " +
					"∀v:(morphism_triple(A → bool, bool) → D). " +
					"∀s t:D.",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"W ∈ T",
					"W ⊆ U",
					"s ∈ F(W).carrier",
					"t ∈ F(W).carrier",
					"∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)). " +
						"    V ∈ T ∧ V ⊆ W ∧ «partition support»(V, K) ⇒ res(«incl»(V, W), s) = «partition sum»(V, K)",
					"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ v(g) = res(«incl»(W ∩ g.source, W), t)",
				},
				Conclusion: "s = t",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				W *Expr[Set[A]],
				v *Arrow[inclusion, D],
				s, t *Expr[D],
				h2 Fact,
			) {
				partitionIdentityAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The family covers the open",
					"The operators form a partition on the cover",
					"The overlap source is open",
					"The overlap source lies in the covered open",
					"The weighted value is a section on the overlap",
					"The original value is a section on the overlap",
					"The weighted value restricts to the finite partition sums",
					"The inputs are restrictions of the original value")
				carrierPresheaf := a.Have(
					"The section carriers form a presheaf of sets",
					"presheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(
						partitionIdentityAssumptions[0],
						partitionIdentityAssumptions[1],
						site.ModuleSheafPresheaf,
						site.ModulePresheafSets,
						OpenSitePresheaf))
				a.Do(partitionIdentityAssumptions[2].Simp(Fwd(OpenSiteCoverageDef)))
				a.Do(Derive(func(d *Argument) {
					memberSourcesOpen := d.Have(
						"Every covering arrow has open source",
						"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ g.source ∈ T",
						BySets(Normalized, partitionIdentityAssumptions[2]))
					partitionLaws := d.Unfolded(partitionIdentityAssumptions[3], OpenPartitionOperatorsDef)
					operatorLaws := d.Conjuncts(
						partitionLaws,
						"Each partition operator is linear",
						"Partition operators commute with restriction",
						"Each point has a finite partition support",
						"The weighted restrictions sum to the original section")
					sameLocalSums := d.Have(
						"The two sections agree on every open with a finite support",
						Statement{
							Binders: "∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)).",
							Hypotheses: []string{
								"V ∈ T",
								"V ⊆ W",
								"«partition support»(V, K)",
							},
							Conclusion: "res(«incl»(V, W), s) = res(«incl»(V, W), t)",
						},
						Derive(func(step1 *Argument) {
							V := step1.FixAs[Set[A]]("V")
							K := step1.FixAs[Set[inclusion]]("K")
							guard2 := step1.Assume()
							step1.Do(Derive(func(l *Argument) {
								supportData := l.Have(
									"The supported open lies within the overlap and its indices belong to the cover",
									"V ∈ T ∧ V ⊆ W ∧ K ⊆ S",
									By(guard2))
								sameSummands := l.Have(
									"Naturality identifies the two summands at each supported member",
									Statement{
										Binders: "∀g:morphism_triple(A → bool, bool).",
										Hypotheses: []string{
											"g ∈ K",
										},
										Conclusion: "«weighted summand»(W, V, v, g) = " +
											"(λg:morphism_triple(A → bool, bool). " +
											"    e(g, V, res(«incl»(V ∩ g.source, V), res(«incl»(V, W), t))))(g)",
									},
									Derive(func(step3 *Argument) {
										g := step3.FixAs[inclusion]("g")
										guard4 := step3.Assume()
										step3.Do(Derive(func(m *Argument) {
											memberInCover := m.Have(
												"The summand index belongs to the cover",
												"g ∈ S",
												BySets(guard4, supportData))
											nestedIntersections := m.Have(
												"The intersections with this member are nested opens",
												"V ∩ g.source ∈ T ∧ "+
													"W ∩ g.source ∈ T ∧ "+
													"V ∩ g.source ⊆ V ∧ "+
													"V ∩ g.source ⊆ W ∩ g.source ∧ "+
													"W ∩ g.source ⊆ W",
												BySets(
													Normalized,
													partitionIdentityAssumptions[0],
													memberInCover,
													At(memberSourcesOpen, g),
													partitionIdentityAssumptions[4],
													supportData,
													At(topological_space.InterOpen.Inst[A](), T, V, m.TermAs[Set[A]]("g.source")),
													At(topological_space.InterOpen.Inst[A](), T, W, m.TermAs[Set[A]]("g.source"))))
											m.Show(
												"The partition sum reproduces a section",
												By(
													nestedIntersections,
													partitionIdentityAssumptions[4],
													memberInCover,
													partitionIdentityAssumptions[7],
													supportData,
													At(partitionIdentityAssumptions[9], g),
													At(
														presheaf.RestrictTwice.Read(carrierPresheaf),
														W,
														m.TermAs[Set[A]]("W ∩ g.source"),
														m.TermAs[Set[A]]("V ∩ g.source"),
														t),
													At(presheaf.RestrictTwice.Read(carrierPresheaf), W, V, m.TermAs[Set[A]]("V ∩ g.source"), t)))
										}))
									}))
								restrictionIsSection := l.Have(
									"The restricted section lies in the smaller carrier",
									"res(«incl»(V, W), t) ∈ F(V).carrier",
									By(
										supportData,
										partitionIdentityAssumptions[4],
										partitionIdentityAssumptions[7],
										At(presheaf.RestrictIn.Read(carrierPresheaf), W, V, t)))
								localOpenWithinCover := l.Have(
									"The supported open lies in the covered open",
									"V ⊆ U",
									BySets(supportData, partitionIdentityAssumptions[5]))
								l.Show(
									"The partition sum reproduces a section",
									By(
										guard2,
										localOpenWithinCover,
										restrictionIsSection,
										sameSummands,
										At(partitionIdentityAssumptions[8], V, K),
										At(operatorLaws[3], V, K, l.TermAs[D]("res(«incl»(V, W), t)")),
										At(
											finite_sum.ModuleSumCongruence.Inst(
												TypeBinder.BindB[D](), TypeBinder.BindD[inclusion]()),
											l.TermAs[Op[D]]("F(V).add"),
											l.TermAs[D]("F(V).zero"),
											K,
											l.TermAs[Fun[inclusion, D]](
												"λg:morphism_triple(A → bool, bool). «weighted summand»(W, V, v, g)"),
											l.TermAs[Fun[inclusion, D]](
												"λg:morphism_triple(A → bool, bool). "+
													"    e(g, V, res(«incl»(V ∩ g.source, V), res(«incl»(V, W), t)))"))))
							}))
						}))
					d.Show(
						"The partition sum reproduces a section",
						By(
							partitionIdentityAssumptions[0],
							partitionIdentityAssumptions[1],
							partitionIdentityAssumptions[3],
							partitionIdentityAssumptions[4],
							partitionIdentityAssumptions[5],
							partitionIdentityAssumptions[6],
							partitionIdentityAssumptions[7],
							sameLocalSums,
							At(sectionsAgreeOnSupportedOpens, R, T, F, res, U, S, e, W, s, t)))
				}))
			})

			recoverMembers := ctx.Lemma(Statement{
				Binders: "∀S:set(morphism_triple(A → bool, bool)). " +
					"∀p:num. " +
					"∀c:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
				Hypotheses: []string{
					"c ∈ «reps»(S, p)",
				},
				Conclusion: "open_overlap_tuple(p, λj:num. «members of tuple»(c, j)) = c ∧ " +
					"(∀j:num. j ≤ p ⇒ «members of tuple»(c, j) ∈ S)",
			}, func(
				a *Argument,
				S *Expr[Set[inclusion]],
				p *Expr[Nat],
				c *Expr[openOverlapTuple],
				h2 Fact,
			) {
				f, representativeMembers := a.ObtainAs[Fun[Nat, inclusion]](
					"Read the list of covering members that defines the representative",
					"∃f:(num → morphism_triple(A → bool, bool)). "+
						"    c = open_overlap_tuple(p, f) ∧ (∀j:num. j ≤ p ⇒ f(j) ∈ S)",
					BySets(h2))
				memberListData := a.Conjuncts(
					representativeMembers,
					"The chosen list gives the representative",
					"Its bounded members lie in the covering family")
				membersAgree := a.Have(
					"The representative coordinates recover the chosen member list",
					"∀j:num. j ≤ p ⇒ «members of tuple»(c, j) = f(j) ∧ «members of tuple»(c, j) ∈ S",
					Derive(func(step1 *Argument) {
						j := step1.FixAs[Nat]("j")
						guard2 := step1.Assume()
						step1.Show(
							"Recover a representative from its own member coordinates",
							By(
								Normalized,
								guard2,
								memberListData[0],
								At(memberListData[1], j),
								At(ctx.AtTypeVars(canonicalCoordinates, TypeBinder.BindA[A]()), p, j, f)))
					}))
				a.Show(
					"Recover a representative from its own member coordinates",
					By(
						membersAgree,
						memberListData[0],
						At(
							ctx.AtTypeVars(representativesAgree, TypeBinder.BindA[A]()),
							p,
							a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
							f)))
			})

			coverDecompositions := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). ∀U:set(A). ∀S:set(morphism_triple(A → bool, bool)).",
				Hypotheses: []string{
					"is_topology(T)",
					"S ∈ open_site_coverage(T, U)",
				},
				Conclusion: "S ⊆ open_site(T).morphisms ∧ " +
					"(∀p:num. overlap_decomposition(open_site(T), S, p, «reps»(S, p)))",
			}, func(
				a *Argument,
				T *Expr[Set[Set[A]]],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				h2 Fact,
			) {
				coverageReading := a.Simplified(h2, Fwd(OpenSiteCoverageDef))
				claim1 := a.Have(
					"The covering arrows provide the required overlap decompositions",
					"∀f:morphism_triple(A → bool, bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U",
					BySets(coverageReading))
				a.Show(
					"The covering arrows provide the required overlap decompositions",
					SplitConj(Case(
						"Every arrow of the cover is an arrow of the open site",
						Derive(func(step2 *Argument) {
							step2.Show(
								"Every arrow of the cover is an arrow of the open site",
								BySets(claim1))
						})),
						Case(
							"Canonical representatives decompose the overlaps in every degree",
							Derive(func(step3 *Argument) {
								step3.Show(
									"Apply the cover decomposition to the covering arrows",
									By(coverageReading, claim1, OpenCoverOverlapComponents))
							}))))
			})

			firstFaceIdentity := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:((A → bool) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀H:(num → " +
					"        (prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D) → " +
					"        prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"        D). " +
					"∀p:num. " +
					"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → D).",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"U ∈ T",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"∀p:num. " +
						"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
						"        D). " +
						"    u ∈ «cochains»(p + 1) ⇒ " +
						"    H(p, u) ∈ «cochains»(p) ∧ " +
						"    (∀c:prod(num, " +
						"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
						"        c ∈ «reps»(S, p) ⇒ " +
						"        «weighted formula»(«source»(c), " +
						"            λg:morphism_triple(A → bool, bool). " +
						"                u(open_overlap_tuple(p + 1, " +
						"                        λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
						"            H(p, u, c)))",
					"u ∈ «cochains»(p + 1)",
				},
				Conclusion: "H(p + 1, " +
					"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
					"        «face»(p + 1, 0, u, t)) = " +
					"u",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				H *Expr[Fun3[Nat, Fun[openOverlapTuple, D], openOverlapTuple, D]],
				p *Expr[Nat],
				u *Arrow[openOverlapTuple, D],
				h2 Fact,
			) {
				firstFaceAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The covered open is open",
					"The family covers the open",
					"The operators form a partition on the cover",
					"The codegeneracy has the weighted coordinate formula",
					"The input lies in the higher cochain module")
				coverDecomposition := a.Have(
					"The covering arrows decompose overlaps in all degrees",
					"S ⊆ open_site(T).morphisms ∧ (∀k:num. overlap_decomposition(open_site(T), S, k, «reps»(S, k)))",
					By(
						firstFaceAssumptions[0],
						firstFaceAssumptions[3],
						At(ctx.AtTypeVars(coverDecompositions, TypeBinder.BindA[A]()), T, U, S)))
				decompositionData := a.Conjuncts(
					coverDecomposition,
					"The covering arrows lie in the open site",
					"Each degree admits canonical overlap representatives")
				siteCategory := a.Have(
					"The open site is a category",
					"category(open_site(T))",
					By(firstFaceAssumptions[0], OpenSiteCoverage, site.CoverageCategory))
				firstCofaceCochain := a.Have(
					"The first coface is a cochain in the higher degree",
					"(λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    «face»(p + 1, 0, u, t)) ∈ "+
						"«cochains»(p + 1 + 1)",
					By(
						siteCategory,
						decompositionData[0],
						firstFaceAssumptions[6],
						At(
							cech_complex.CechCofaceCochain.Inst(
								TypeBinder.BindA[Set[A]](),
								TypeBinder.BindB[B](),
								TypeBinder.BindD[D](),
								TypeBinder.BindM[inclusion]()),
							a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							F,
							res,
							S,
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Nat]("0"),
							u)))
				contractionOfFirstCoface := a.Have(
					"Applying the weighted operator gives a cochain with the coordinate formula",
					"H(p + 1, "+
						"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"        «face»(p + 1, 0, u, t)) ∈ "+
						"«cochains»(p + 1) ∧ "+
						"(∀c:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    c ∈ «reps»(S, p + 1) ⇒ "+
						"    «weighted formula»(«source»(c), "+
						"        λg:morphism_triple(A → bool, bool). "+
						"            «face»(p + 1, "+
						"                0, "+
						"                u, "+
						"                open_overlap_tuple(p + 1 + 1, "+
						"                    λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), "+
						"        H(p + 1, "+
						"            λt:prod(num, "+
						"                    num → "+
						"                    prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"                «face»(p + 1, 0, u, t), "+
						"            c)))",
					By(
						Normalized,
						firstCofaceCochain,
						At(
							firstFaceAssumptions[5],
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Fun[openOverlapTuple, D]](
								"λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"    «face»(p + 1, 0, u, t)"))))
				firstCofaceContractionData := a.Conjuncts(
					contractionOfFirstCoface,
					"Contraction of the first coface gives a cochain",
					"Its representative values are given by the partition formula")
				overlapDecomposition := a.Have(
					"Canonical representatives decompose overlaps in this degree",
					"overlap_decomposition(open_site(T), S, p + 1, «reps»(S, p + 1))",
					By(At(decompositionData[1], a.TermAs[Nat]("p + 1"))))
				firstFaceCoordinates := a.Have(
					"Contraction of the first coface recovers each overlap coordinate",
					Statement{
						Binders: "∀c:prod(num, " +
							"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
						Hypotheses: []string{
							"c ∈ «reps»(S, p + 1)",
						},
						Conclusion: "H(p + 1, " +
							"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
							"        «face»(p + 1, 0, u, t), " +
							"    c) = " +
							"u(c)",
					},
					Derive(func(step1 *Argument) {
						c := step1.FixAs[openOverlapTuple]("c")
						representative := step1.Assume()
						step1.Do(Derive(func(d *Argument) {
							overlapReading := d.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef)
							tupleInOverlap := d.Have(
								"The representative is an overlap tuple in this degree",
								"c ∈ overlap_tuples(open_site(T), S, p + 1)",
								BySets(Normalized, representative, overlapReading))
							recoverRepresentative := d.Have(
								"The canonical tuple of the coordinates is the original representative",
								"open_overlap_tuple(p + 1, λj:num. «members of tuple»(c, j)) = c ∧ "+
									"(∀j:num. j ≤ p + 1 ⇒ «members of tuple»(c, j) ∈ S)",
								By(
									representative,
									At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, d.TermAs[Nat]("p + 1"), c)))
							tupleData := d.Conjuncts(
								recoverRepresentative,
								"Its member coordinates rebuild the original representative",
								"Every bounded member lies in the covering family")
							sourceData := d.Have(
								"The representative source is open and lies in the covered open",
								"«source»(c) ∈ T ∧ «source»(c) ⊆ U",
								By(
									firstFaceAssumptions[0],
									firstFaceAssumptions[2],
									firstFaceAssumptions[3],
									tupleInOverlap,
									At(ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()), T, U, S, d.TermAs[Nat]("p + 1"), c)))
							coordinateIsSection := d.Have(
								"The cochain value is a section on the representative source",
								"u(c) ∈ F(«source»(c)).carrier",
								By(
									firstFaceAssumptions[6],
									tupleInOverlap,
									At(
										cech_complex.InSiteCechTerms.Inst(
											TypeBinder.BindA[Set[A]](),
											TypeBinder.BindB[B](),
											TypeBinder.BindD[D](),
											TypeBinder.BindM[inclusion]()),
										d.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
										F,
										res,
										S,
										d.TermAs[Nat]("p + 1"),
										u)))
							contractionFormula := d.Have(
								"The contracted first coface has the weighted section formula",
								"«weighted formula»(«source»(c), "+
									"    λg:morphism_triple(A → bool, bool). "+
									"        «face»(p + 1, "+
									"            0, "+
									"            u, "+
									"            open_overlap_tuple(p + 1 + 1, "+
									"                λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), "+
									"    H(p + 1, "+
									"        λt:prod(num, "+
									"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"            «face»(p + 1, 0, u, t), "+
									"        c))",
								By(representative, At(firstCofaceContractionData[1], c)))
							firstFaceInputs := d.Have(
								"Each first coface value is the restriction of the original coordinate section",
								Statement{
									Binders: "∀g:morphism_triple(A → bool, bool).",
									Hypotheses: []string{
										"g ∈ S",
									},
									Conclusion: "«face»(p + 1, " +
										"    0, " +
										"    u, " +
										"    open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = " +
										"res(«incl»(«source»(c) ∩ g.source, «source»(c)), u(c))",
								},
								Derive(func(step3 *Argument) {
									g := step3.FixAs[inclusion]("g")
									guard4 := step3.Assume()
									step3.Do(Derive(func(l *Argument) {
										prependedTupleData := l.Have(
											"The prepended tuple is an overlap with the intersected source",
											"open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))) ∈ "+
												"overlap_tuples(open_site(T), S, p + 1 + 1) ∧ "+
												"«source»(open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = "+
												"g.source ∩ «source»(c)",
											By(
												firstFaceAssumptions[0],
												firstFaceAssumptions[2],
												firstFaceAssumptions[3],
												tupleData[1],
												guard4,
												tupleData[0],
												At(
													ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
													T,
													U,
													S,
													l.TermAs[Nat]("p + 1"),
													l.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
													g)))
										memberInSite := l.Have(
											"The prepended member is an arrow of the open site",
											"g ∈ open_site(T).morphisms",
											BySets(guard4, decompositionData[0]))
										prependedSourceOpen := l.Have(
											"The prepended member source is open",
											"g.source ∈ T",
											By(memberInSite, At(OpenSiteParts.Inst[A](), T)))
										intersectionData := l.Have(
											"The intersected source is an open inside the overlap",
											"«source»(c) ∩ g.source ∈ T ∧ «source»(c) ∩ g.source ⊆ «source»(c)",
											BySets(
												Normalized,
												sourceData,
												prependedSourceOpen,
												firstFaceAssumptions[0],
												At(
													topological_space.InterOpen.Inst[A](),
													T,
													l.TermAs[Set[A]]("«source»(c)"),
													l.TermAs[Set[A]]("g.source"))))
										restrictionArrow := l.Have(
											"The inclusion of the intersected source is a site arrow",
											"«incl»(«source»(c) ∩ g.source, «source»(c)) ∈ open_site(T).morphisms ∧ "+
												"open_site(T).target(«incl»(«source»(c) ∩ g.source, «source»(c))) = «source»(c)",
											By(sourceData, intersectionData, At(OpenSiteParts.Inst[A](), T)))
										deleteFirst := l.Have(
											"Deleting the first member pulls back the original tuple",
											"overlap_delete( "+
												"    open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))), 0) = "+
												"overlap_pull(open_site(T), c, «incl»(«source»(c) ∩ g.source, «source»(c)))",
											By(
												firstFaceAssumptions[0],
												tupleData[0],
												prependedTupleData,
												At(
													prependFaceGeometry,
													T,
													l.TermAs[Nat]("p + 1"),
													l.TermAs[Nat]("0"),
													l.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
													g),
												At(
													set_algebra.InterComm.Inst[A](), l.TermAs[Set[A]]("g.source"), l.TermAs[Set[A]]("«source»(c)"))))
										firstFaceRestriction := l.Have(
											"The cochain reads the pulled-back tuple by restriction",
											"u(overlap_pull(open_site(T), c, «incl»(«source»(c) ∩ g.source, «source»(c)))) = "+
												"res(«incl»(«source»(c) ∩ g.source, «source»(c)), u(c))",
											By(
												firstFaceAssumptions[6],
												tupleInOverlap,
												restrictionArrow,
												At(
													cech_complex.InSiteCechTerms.Inst(
														TypeBinder.BindA[Set[A]](),
														TypeBinder.BindB[B](),
														TypeBinder.BindD[D](),
														TypeBinder.BindM[inclusion]()),
													l.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
													F,
													res,
													S,
													l.TermAs[Nat]("p + 1"),
													u)))
										l.Show(
											"Deleting the prepended member gives the identity",
											By(prependedTupleData, deleteFirst, firstFaceRestriction))
									}))
								}))
							d.Show(
								"Deleting the prepended member gives the identity",
								By(
									firstFaceAssumptions[0],
									firstFaceAssumptions[1],
									firstFaceAssumptions[3],
									firstFaceAssumptions[4],
									sourceData,
									coordinateIsSection,
									contractionFormula,
									firstFaceInputs,
									At(
										ctx.AtTypeVars(
											partitionSumIdentity, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindD[D]()),
										R,
										T,
										F,
										res,
										U,
										S,
										e,
										d.TermAs[Set[A]]("«source»(c)"),
										d.TermAs[Fun[inclusion, D]](
											"λg:morphism_triple(A → bool, bool). "+
												"    «face»(p + 1, "+
												"        0, "+
												"        u, "+
												"        open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))"),
										d.TermAs[D](
											"H(p + 1, "+
												"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
												"        «face»(p + 1, 0, u, t), "+
												"    c)"),
										d.TermAs[D]("u(c)"))))
						}))
					}))
				a.Show(
					"Deleting the prepended member gives the identity",
					By(
						overlapDecomposition,
						firstFaceAssumptions[6],
						firstCofaceContractionData[0],
						firstFaceCoordinates,
						At(
							cech_complex.CechComponentsDetermine.Inst(
								TypeBinder.BindA[Set[A]](),
								TypeBinder.BindB[B](),
								TypeBinder.BindD[D](),
								TypeBinder.BindM[inclusion]()),
							a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							F,
							res,
							S,
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Set[openOverlapTuple]](
								"«reps»(S, p + 1)"),
							a.TermAs[Fun[openOverlapTuple, D]](
								"H(p + 1, "+
									"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"        «face»(p + 1, 0, u, t))"),
							u)))
			})

			weightedRestrictions := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:(set(A) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀W Z:set(A). " +
					"∀v a:(morphism_triple(A → bool, bool) → D). " +
					"∀s t:D.",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"W ∈ T",
					"Z ∈ T",
					"Z ⊆ W",
					"W ⊆ U",
					"∀g:morphism_triple(A → bool, bool). " +
						"    g ∈ S ⇒ v(g) ∈ F(W ∩ g.source).carrier ∧ a(g) = res(«incl»(Z ∩ g.source, W ∩ g.source), v(g))",
					"«weighted formula»(W, v, s)",
					"«weighted formula»(Z, a, t)",
				},
				Conclusion: "t = res(«incl»(Z, W), s)",
			}, func(
				arg *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				W, Z *Expr[Set[A]],
				v, a *Arrow[inclusion, D],
				s, t *Expr[D],
				h2 Fact,
			) {
				restrictionAssumptions := arg.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The family covers the open",
					"The operators form a partition on the cover",
					"The larger overlap source is open",
					"The smaller overlap source is open",
					"The smaller open lies in the larger open",
					"The larger open lies in the covered open",
					"The smaller inputs are restrictions of the larger inputs",
					"The larger weighted value is a section",
					"The larger weighted value is given by the local partition sums",
					"The smaller weighted value is a section",
					"The smaller weighted value is given by the local partition sums")
				carrierPresheaf := arg.Have(
					"The section carriers form a presheaf of sets",
					"presheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(
						restrictionAssumptions[0],
						restrictionAssumptions[1],
						site.ModuleSheafPresheaf,
						site.ModulePresheafSets,
						OpenSitePresheaf))
				arg.Do(restrictionAssumptions[2].Simp(Fwd(OpenSiteCoverageDef)))
				arg.Do(Derive(func(d *Argument) {
					memberSourcesOpen := d.Have(
						"The source of every member of the cover is open",
						"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ g.source ∈ T",
						BySets(Normalized, restrictionAssumptions[2]))
					smallerOpenWithinCover := d.Have(
						"The smaller open lies within the covered open",
						"Z ⊆ U",
						BySets(restrictionAssumptions[6], restrictionAssumptions[7]))
					restrictionIsSection := d.Have(
						"Restriction of the weighted section is a section on the smaller open",
						"res(«incl»(Z, W), s) ∈ F(Z).carrier",
						By(
							restrictionAssumptions[9],
							restrictionAssumptions[4],
							restrictionAssumptions[5],
							restrictionAssumptions[6],
							At(presheaf.RestrictIn.Read(carrierPresheaf), W, Z, s)))
					restrictionFormula := d.Have(
						"The restricted section has the same finite sums as the smaller weighted family",
						Statement{
							Binders: "∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)).",
							Hypotheses: []string{
								"V ∈ T",
								"V ⊆ Z",
								"«partition support»(V, K)",
							},
							Conclusion: "res(«incl»(V, Z), t) = res(«incl»(V, Z), res(«incl»(Z, W), s))",
						},
						Derive(func(step1 *Argument) {
							V := step1.FixAs[Set[A]]("V")
							K := step1.FixAs[Set[inclusion]]("K")
							guard2 := step1.Assume()
							step1.Do(Derive(func(l *Argument) {
								supportData := l.Have(
									"The supporting open lies within both opens and the finite indices lie in the cover",
									"V ∈ T ∧ V ⊆ Z ∧ V ⊆ W ∧ K ⊆ S",
									BySets(Normalized, guard2, restrictionAssumptions[6]))
								composeRestrictions := l.Have(
									"The two restrictions along nested opens compose",
									"res(«incl»(V, Z), res(«incl»(Z, W), s)) = res(«incl»(V, W), s)",
									By(
										supportData,
										restrictionAssumptions[4],
										restrictionAssumptions[5],
										restrictionAssumptions[6],
										restrictionAssumptions[9],
										At(presheaf.RestrictTwice.Read(carrierPresheaf), W, Z, V, s)))
								equalSummands := l.Have(
									"The summands agree for each index of the support",
									Statement{
										Binders: "∀g:morphism_triple(A → bool, bool).",
										Hypotheses: []string{
											"g ∈ K",
										},
										Conclusion: "«weighted summand»(Z, V, a, g) = «weighted summand»(W, V, v, g)",
									},
									Derive(func(step3 *Argument) {
										g := step3.FixAs[inclusion]("g")
										guard4 := step3.Assume()
										step3.Do(Derive(func(m *Argument) {
											memberInCover := m.Have(
												"A supported member belongs to the cover",
												"g ∈ S",
												BySets(guard4, supportData))
											nestedIntersections := m.Have(
												"Intersecting the three opens with the member source gives nested opens",
												"V ∩ g.source ∈ T ∧ "+
													"Z ∩ g.source ∈ T ∧ "+
													"W ∩ g.source ∈ T ∧ "+
													"V ∩ g.source ⊆ Z ∩ g.source ∧ "+
													"Z ∩ g.source ⊆ W ∩ g.source",
												BySets(
													Normalized,
													supportData,
													restrictionAssumptions[4],
													restrictionAssumptions[5],
													restrictionAssumptions[6],
													restrictionAssumptions[0],
													memberInCover,
													At(memberSourcesOpen, g),
													At(topological_space.InterOpen.Inst[A](), T, V, m.TermAs[Set[A]]("g.source")),
													At(topological_space.InterOpen.Inst[A](), T, Z, m.TermAs[Set[A]]("g.source")),
													At(topological_space.InterOpen.Inst[A](), T, W, m.TermAs[Set[A]]("g.source"))))
											m.Show(
												"Weighted sections commute with restriction",
												By(
													nestedIntersections,
													memberInCover,
													At(restrictionAssumptions[8], g),
													At(
														presheaf.RestrictTwice.Read(carrierPresheaf),
														m.TermAs[Set[A]]("W ∩ g.source"),
														m.TermAs[Set[A]]("Z ∩ g.source"),
														m.TermAs[Set[A]]("V ∩ g.source"),
														m.TermAs[D]("v(g)"))))
										}))
									}))
								l.Show(
									"Weighted sections commute with restriction",
									By(
										guard2,
										supportData,
										equalSummands,
										composeRestrictions,
										At(restrictionAssumptions[10], V, K),
										At(restrictionAssumptions[12], V, K),
										At(
											finite_sum.ModuleSumCongruence.Inst(
												TypeBinder.BindB[D](), TypeBinder.BindD[inclusion]()),
											l.TermAs[Op[D]]("F(V).add"),
											l.TermAs[D]("F(V).zero"),
											K,
											l.TermAs[Fun[inclusion, D]](
												"λg:morphism_triple(A → bool, bool). «weighted summand»(Z, V, a, g)"),
											l.TermAs[Fun[inclusion, D]](
												"λg:morphism_triple(A → bool, bool). «weighted summand»(W, V, v, g)"))))
							}))
						}))
					d.Show(
						"Weighted sections commute with restriction",
						By(
							restrictionAssumptions[0],
							restrictionAssumptions[1],
							restrictionAssumptions[3],
							restrictionAssumptions[5],
							smallerOpenWithinCover,
							restrictionAssumptions[11],
							restrictionIsSection,
							restrictionFormula,
							At(
								sectionsAgreeOnSupportedOpens, R, T, F, res, U, S, e, Z, t, d.TermAs[D]("res(«incl»(Z, W), s)"))))
				}))
			})

			representFace := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀p i:num. " +
					"∀c:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
				Hypotheses: []string{
					"is_topology(T)",
					"c ∈ «reps»(S, p + 1)",
				},
				Conclusion: "«face representative»(p, i, c) ∈ «reps»(S, p) ∧ " +
					"«source»(c) ⊆ «source»(«face representative»(p, i, c)) ∧ " +
					"overlap_delete(c, i) = " +
					"overlap_pull(open_site(T), " +
					"    «face representative»(p, i, c), " +
					"    «incl»(«source»(c), «source»(«face representative»(p, i, c))))",
			}, func(
				a *Argument,
				T *Expr[Set[Set[A]]],
				S *Expr[Set[inclusion]],
				p, i *Expr[Nat],
				c *Expr[openOverlapTuple],
				h2 Fact,
			) {
				recoverRepresentative := a.Have(
					"Reconstruct the original tuple from its member coordinates",
					"open_overlap_tuple(p + 1, λj:num. «members of tuple»(c, j)) = c ∧ "+
						"(∀j:num. j ≤ p + 1 ⇒ «members of tuple»(c, j) ∈ S)",
					By(h2, At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, a.TermAs[Nat]("p + 1"), c)))
				originalTupleData := a.Conjuncts(
					recoverRepresentative,
					"The member coordinates rebuild the original representative",
					"Its bounded members lie in the cover")
				retainedMembersInCover := a.Have(
					"The retained members belong to the cover",
					"∀j:num. j ≤ p ⇒ (λj:num. «members of tuple»(c, COND(j < i, j, j + 1)))(j) ∈ S",
					Derive(func(step7 *Argument) {
						j := step7.FixAs[Nat]("j")
						guard8 := step7.Assume()
						step7.Show(
							"The face has a canonical representative and restriction arrow",
							By(
								guard8,
								At(carrier.DeleteIndexBound, p, i, j),
								At(originalTupleData[1], step7.TermAs[Nat]("COND(j < i, j, j + 1)"))))
					}))
				faceMemberList := a.Have(
					"The retained member list witnesses the face representative",
					"∃f:(num → morphism_triple(A → bool, bool)). "+
						"    «face representative»(p, i, c) = open_overlap_tuple(p, f) ∧ (∀j:num. j ≤ p ⇒ f(j) ∈ S)",
					Derive(func(step9 *Argument) {
						step9.Take(step9.TermAs[Fun[Nat, inclusion]](
							"λj:num. «members of tuple»(c, COND(j < i, j, j + 1))"))
						step9.Show(
							"The face has a canonical representative and restriction arrow",
							By(retainedMembersInCover))
					}))
				faceIsRepresentative := a.Have(
					"The face tuple belongs to the representative family",
					"«face representative»(p, i, c) ∈ «reps»(S, p)",
					BySets(faceMemberList))
				retainedSources := a.Have(
					"The face source family is contained in the original source family",
					"{«members of tuple»(c, COND(j < i, j, j + 1)).source:set(A) | j:num | j ≤ p} ⊆ "+
						"{«members of tuple»(c, j).source:set(A) | j:num | j ≤ p + 1}",
					BySets(Normalized, At(carrier.DeleteIndexBound, p, i)))
				intersectionOfSources := a.Have(
					"The original source is the intersection of its member sources",
					"«source»(c) = ⋂{«members of tuple»(c, j).source:set(A) | j:num | j ≤ p + 1} ∧ "+
						"«source»(«face representative»(p, i, c)) = "+
						"⋂{«members of tuple»(c, COND(j < i, j, j + 1)).source:set(A) | j:num | j ≤ p}",
					By(
						originalTupleData[0],
						At(
							ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
							T,
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)")),
						At(
							ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
							T,
							p,
							a.TermAs[Fun[Nat, inclusion]](
								"λj:num. «members of tuple»(c, COND(j < i, j, j + 1))"))))
				sourceInFace := a.Have(
					"The original source lies in the face source",
					"«source»(c) ⊆ «source»(«face representative»(p, i, c))",
					Derive(func(step10 *Argument) {
						claim11 := step10.Have(
							"The face has a canonical representative and restriction arrow",
							"⋂{«members of tuple»(c, j).source:set(A) | j:num | j ≤ p + 1} ⊆ "+
								"⋂{«members of tuple»(c, COND(j < i, j, j + 1)).source:set(A) | j:num | j ≤ p}",
							BySets(retainedSources))
						step10.Show(
							"The face has a canonical representative and restriction arrow",
							By(intersectionOfSources, claim11))
					}))
				deleteRepresentative := a.Have(
					"Deleting the coordinate pulls back the face representative",
					"∀k j:num. ∀q:(num → morphism_triple(A → bool, bool)). "+
						"    overlap_delete(open_overlap_tuple(k + 1, q), j) = "+
						"    overlap_pull(open_site(T), "+
						"        open_overlap_tuple(k, λiʹ:num. «skip»(q, j, iʹ)), "+
						"        «incl»(⋂{q(i).source:set(A) | i:num | i ≤ k + 1}, "+
						"            ⋂{«skip»(q, j, i).source:set(A) | i:num | i ≤ k}))",
					By(h2, At(OpenCoverOverlapComponents, T)))
				a.Show(
					"The face has a canonical representative and restriction arrow",
					By(
						faceIsRepresentative,
						sourceInFace,
						intersectionOfSources,
						originalTupleData[0],
						At(
							deleteRepresentative,
							p,
							i,
							a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"))))
			})

			laterFaceIdentity := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:((A → bool) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀H:(num → " +
					"        (prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D) → " +
					"        prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"        D). " +
					"∀p i:num. " +
					"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → D).",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"U ∈ T",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"∀p:num. " +
						"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
						"        D). " +
						"    u ∈ «cochains»(p + 1) ⇒ " +
						"    H(p, u) ∈ «cochains»(p) ∧ " +
						"    (∀c:prod(num, " +
						"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
						"        c ∈ «reps»(S, p) ⇒ " +
						"        «weighted formula»(«source»(c), " +
						"            λg:morphism_triple(A → bool, bool). " +
						"                u(open_overlap_tuple(p + 1, " +
						"                        λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
						"            H(p, u, c)))",
					"i ≤ p + 1",
					"u ∈ «cochains»(p + 1)",
				},
				Conclusion: "H(p + 1, " +
					"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
					"        «face»(p + 1, i + 1, u, t)) = " +
					"λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
					"    «face»(p, i, H(p, u), t)",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				H *Expr[Fun3[Nat, Fun[openOverlapTuple, D], openOverlapTuple, D]],
				p, i *Expr[Nat],
				u *Arrow[openOverlapTuple, D],
				h2 Fact,
			) {
				laterFaceAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The covered open is open",
					"The family covers the open",
					"The operators form a partition on the cover",
					"The codegeneracy has the weighted coordinate formula",
					"The deleted index is in range",
					"The input lies in the higher cochain module")
				coverDecomposition := a.Have(
					"The covering arrows decompose overlaps in all degrees",
					"S ⊆ open_site(T).morphisms ∧ (∀k:num. overlap_decomposition(open_site(T), S, k, «reps»(S, k)))",
					By(
						laterFaceAssumptions[0],
						laterFaceAssumptions[3],
						At(ctx.AtTypeVars(coverDecompositions, TypeBinder.BindA[A]()), T, U, S)))
				decompositionData := a.Conjuncts(
					coverDecomposition,
					"The covering arrows lie in the open site",
					"Each degree admits canonical overlap representatives")
				siteCategory := a.Have(
					"The open site is a category",
					"category(open_site(T))",
					By(laterFaceAssumptions[0], OpenSiteCoverage, site.CoverageCategory))
				cofaceCochain := a.Have(
					"The later coface lies in the higher cochain module",
					"(λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    «face»(p + 1, i + 1, u, t)) ∈ "+
						"«cochains»(p + 1 + 1)",
					By(
						siteCategory,
						decompositionData[0],
						laterFaceAssumptions[7],
						At(
							cech_complex.CechCofaceCochain.Inst(
								TypeBinder.BindA[Set[A]](),
								TypeBinder.BindB[B](),
								TypeBinder.BindD[D](),
								TypeBinder.BindM[inclusion]()),
							a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							F,
							res,
							S,
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Nat]("i + 1"),
							u)))
				contractionOfCoface := a.Have(
					"The contraction of that coface is a cochain with the weighted coordinate formula",
					"H(p + 1, "+
						"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"        «face»(p + 1, i + 1, u, t)) ∈ "+
						"«cochains»(p + 1) ∧ "+
						"(∀c:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    c ∈ «reps»(S, p + 1) ⇒ "+
						"    «weighted formula»(«source»(c), "+
						"        λg:morphism_triple(A → bool, bool). "+
						"            «face»(p + 1, "+
						"                i + 1, "+
						"                u, "+
						"                open_overlap_tuple(p + 1 + 1, "+
						"                    λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), "+
						"        H(p + 1, "+
						"            λt:prod(num, "+
						"                    num → "+
						"                    prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"                «face»(p + 1, i + 1, u, t), "+
						"            c)))",
					By(
						Normalized,
						cofaceCochain,
						At(
							laterFaceAssumptions[5],
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Fun[openOverlapTuple, D]](
								"λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"    «face»(p + 1, i + 1, u, t)"))))
				contractedCofaceData := a.Conjuncts(
					contractionOfCoface,
					"The contracted coface is in the comparison cochain module",
					"Its representative values use the partition formula")
				contractionOfCochain := a.Have(
					"The weighted cochain has the prescribed coordinate formula",
					"H(p, u) ∈ «cochains»(p) ∧ "+
						"(∀c:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    c ∈ «reps»(S, p) ⇒ "+
						"    «weighted formula»(«source»(c), "+
						"        λg:morphism_triple(A → bool, bool). "+
						"            u(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), "+
						"        H(p, u, c)))",
					By(Normalized, laterFaceAssumptions[7], At(laterFaceAssumptions[5], p, u)))
				contractedCochainData := a.Conjuncts(
					contractionOfCochain,
					"The contracted cochain is in the lower-degree module",
					"Its representative values use the partition formula")
				cofaceOfContraction := a.Have(
					"The corresponding coface of the weighted cochain lies in the same module",
					"(λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    «face»(p, i, H(p, u), t)) ∈ "+
						"«cochains»(p + 1)",
					By(
						siteCategory,
						decompositionData[0],
						contractedCochainData[0],
						At(
							cech_complex.CechCofaceCochain.Inst(
								TypeBinder.BindA[Set[A]](),
								TypeBinder.BindB[B](),
								TypeBinder.BindD[D](),
								TypeBinder.BindM[inclusion]()),
							a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							F,
							res,
							S,
							p,
							i,
							a.TermAs[Fun[openOverlapTuple, D]](
								"H(p, u)"))))
				overlapDecomposition := a.Have(
					"Canonical representatives decompose overlaps at the comparison degree",
					"overlap_decomposition(open_site(T), S, p + 1, «reps»(S, p + 1))",
					By(At(decompositionData[1], a.TermAs[Nat]("p + 1"))))
				laterFaceCoordinates := a.Have(
					"The two operations give the same value on each representative",
					Statement{
						Binders: "∀c:prod(num, " +
							"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
						Hypotheses: []string{
							"c ∈ «reps»(S, p + 1)",
						},
						Conclusion: "H(p + 1, " +
							"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
							"        «face»(p + 1, i + 1, u, t), " +
							"    c) = " +
							"(λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
							"    «face»(p, i, H(p, u), t))(c)",
					},
					Derive(func(step1 *Argument) {
						c := step1.FixAs[openOverlapTuple]("c")
						representative := step1.Assume()
						step1.Do(Derive(func(d *Argument) {
							faceData := d.Have(
								"The face has a representative and the inclusion from the original source",
								"«face representative»(p, i, c) ∈ «reps»(S, p) ∧ "+
									"«source»(c) ⊆ «source»(«face representative»(p, i, c)) ∧ "+
									"overlap_delete(c, i) = "+
									"overlap_pull(open_site(T), "+
									"    «face representative»(p, i, c), "+
									"    «incl»(«source»(c), «source»(«face representative»(p, i, c))))",
								By(laterFaceAssumptions[0], representative, At(representFace, T, S, p, i, c)))
							faceDataParts := d.Conjuncts(
								faceData,
								"The face tuple belongs to the representative family",
								"The original source lies in the face source",
								"Deletion is pullback of the face representative")
							overlapReading := d.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef)
							tupleInOverlap := d.Have(
								"The original representative is an overlap tuple",
								"c ∈ overlap_tuples(open_site(T), S, p + 1)",
								BySets(Normalized, representative, overlapReading))
							faceDecomposition := d.Have(
								"Canonical representatives decompose overlaps in the smaller degree",
								"overlap_decomposition(open_site(T), S, p, «reps»(S, p))",
								By(At(decompositionData[1], p)))
							faceOverlapReading := d.Unfolded(faceDecomposition, cech_complex.OverlapDecompositionDef)
							faceInOverlap := d.Have(
								"The face representative is an overlap tuple",
								"«face representative»(p, i, c) ∈ overlap_tuples(open_site(T), S, p)",
								BySets(Normalized, faceDataParts[0], faceOverlapReading))
							originalSourceData := d.Have(
								"The original source is open and lies in the covered open",
								"«source»(c) ∈ T ∧ «source»(c) ⊆ U",
								By(
									laterFaceAssumptions[0],
									laterFaceAssumptions[2],
									laterFaceAssumptions[3],
									tupleInOverlap,
									At(ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()), T, U, S, d.TermAs[Nat]("p + 1"), c)))
							recoverOriginalTuple := d.Have(
								"The original tuple is determined by its own member coordinates",
								"open_overlap_tuple(p + 1, λj:num. «members of tuple»(c, j)) = c ∧ "+
									"(∀j:num. j ≤ p + 1 ⇒ «members of tuple»(c, j) ∈ S)",
								By(
									representative,
									At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, d.TermAs[Nat]("p + 1"), c)))
							faceSourceData := d.Have(
								"The face source is open and lies in the covered open",
								"«source»(«face representative»(p, i, c)) ∈ T ∧ «source»(«face representative»(p, i, c)) ⊆ U",
								By(
									laterFaceAssumptions[0],
									laterFaceAssumptions[2],
									laterFaceAssumptions[3],
									faceInOverlap,
									At(
										ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()),
										T,
										U,
										S,
										p,
										d.TermAs[openOverlapTuple](
											"«face representative»(p, i, c)"))))
							recoverFaceTuple := d.Have(
								"The face representative is determined by its own member coordinates",
								"open_overlap_tuple(p, λj:num. «members of tuple»(«face representative»(p, i, c), j)) = "+
									"«face representative»(p, i, c) ∧ "+
									"(∀j:num. j ≤ p ⇒ «members of tuple»(«face representative»(p, i, c), j) ∈ S)",
								By(
									faceDataParts[0],
									At(
										ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()),
										S,
										p,
										d.TermAs[openOverlapTuple](
											"«face representative»(p, i, c)"))))
							originalSourceFormula := d.Have(
								"The contraction of the coface has the weighted formula on the original source",
								"«weighted formula»(«source»(c), "+
									"    λg:morphism_triple(A → bool, bool). "+
									"        «face»(p + 1, "+
									"            i + 1, "+
									"            u, "+
									"            open_overlap_tuple(p + 1 + 1, "+
									"                λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), "+
									"    H(p + 1, "+
									"        λt:prod(num, "+
									"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"            «face»(p + 1, i + 1, u, t), "+
									"        c))",
								By(representative, At(contractedCofaceData[1], c)))
							faceSourceFormula := d.Have(
								"The contracted cochain has the weighted formula on the face source",
								"«weighted formula»(«source»(«face representative»(p, i, c)), "+
									"    λg:morphism_triple(A → bool, bool). "+
									"        u(open_overlap_tuple(p + 1, "+
									"                λj:num. "+
									"                    COND(j = 0, "+
									"                        g, "+
									"                        «members of tuple»(«face representative»(p, i, c), j - 1)))), "+
									"    H(p, u, «face representative»(p, i, c)))",
								By(
									faceDataParts[0],
									At(contractedCochainData[1], d.TermAs[openOverlapTuple]("«face representative»(p, i, c)"))))
							faceInputs := d.Have(
								"Each prepended face value is a section on its intersected source",
								Statement{
									Binders: "∀g:morphism_triple(A → bool, bool).",
									Hypotheses: []string{
										"g ∈ S",
									},
									Conclusion: "u(open_overlap_tuple(p + 1, " +
										"        λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1)))) ∈ " +
										"F(«source»(«face representative»(p, i, c)) ∩ g.source).carrier ∧ " +
										"«face»(p + 1, " +
										"    i + 1, " +
										"    u, " +
										"    open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = " +
										"res(«incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source), " +
										"    u(open_overlap_tuple(p + 1, " +
										"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1)))))",
								},
								Derive(func(step3 *Argument) {
									g := step3.FixAs[inclusion]("g")
									guard4 := step3.Assume()
									step3.Do(Derive(func(l *Argument) {
										prependedOriginalData := l.Have(
											"Prepending to the original tuple intersects its source with the new member",
											"open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))) ∈ "+
												"overlap_tuples(open_site(T), S, p + 1 + 1) ∧ "+
												"«source»(open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = "+
												"«source»(c) ∩ g.source",
											By(
												laterFaceAssumptions[0],
												laterFaceAssumptions[2],
												laterFaceAssumptions[3],
												guard4,
												recoverOriginalTuple,
												At(
													ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
													T,
													U,
													S,
													l.TermAs[Nat]("p + 1"),
													l.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
													g),
												At(
													set_algebra.InterComm.Inst[A](), l.TermAs[Set[A]]("g.source"), l.TermAs[Set[A]]("«source»(c)"))))
										prependedFaceData := l.Have(
											"Prepending to the face tuple intersects its source with the new member",
											"open_overlap_tuple(p + 1, "+
												"    λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))) ∈ "+
												"overlap_tuples(open_site(T), S, p + 1) ∧ "+
												"«source»(open_overlap_tuple(p + 1, "+
												"        λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1)))) = "+
												"«source»(«face representative»(p, i, c)) ∩ g.source",
											By(
												laterFaceAssumptions[0],
												laterFaceAssumptions[2],
												laterFaceAssumptions[3],
												guard4,
												recoverFaceTuple,
												At(
													ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
													T,
													U,
													S,
													p,
													l.TermAs[Fun[Nat, inclusion]](
														"λj:num. «members of tuple»(«face representative»(p, i, c), j)"),
													g),
												At(
													set_algebra.InterComm.Inst[A](),
													l.TermAs[Set[A]]("g.source"),
													l.TermAs[Set[A]]("«source»(«face representative»(p, i, c))"))))
										memberInSite := l.Have(
											"The prepended member is a site arrow",
											"g ∈ open_site(T).morphisms",
											BySets(guard4, decompositionData[0]))
										memberSourceOpen := l.Have(
											"The prepended member source is open",
											"g.source ∈ T",
											By(memberInSite, At(OpenSiteParts.Inst[A](), T)))
										intersectionData := l.Have(
											"The intersected original and face sources are nested opens",
											"«source»(c) ∩ g.source ∈ T ∧ "+
												"«source»(«face representative»(p, i, c)) ∩ g.source ∈ T ∧ "+
												"«source»(c) ∩ g.source ⊆ «source»(«face representative»(p, i, c)) ∩ g.source",
											BySets(
												Normalized,
												originalSourceData,
												faceSourceData,
												faceDataParts[1],
												memberSourceOpen,
												laterFaceAssumptions[0],
												At(
													topological_space.InterOpen.Inst[A](),
													T,
													l.TermAs[Set[A]]("«source»(c)"),
													l.TermAs[Set[A]]("g.source")),
												At(
													topological_space.InterOpen.Inst[A](),
													T,
													l.TermAs[Set[A]]("«source»(«face representative»(p, i, c))"),
													l.TermAs[Set[A]]("g.source"))))
										intersectedRestrictionArrow := l.Have(
											"The inclusion of these intersected sources is a site arrow",
											"«incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source) ∈ "+
												"open_site(T).morphisms ∧ "+
												"open_site(T).target( "+
												"    «incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source)) = "+
												"«source»(«face representative»(p, i, c)) ∩ g.source",
											By(intersectionData, At(OpenSiteParts.Inst[A](), T)))
										prependedFaceAgreement := l.Have(
											"The retained list and the prepended face determine the same tuple",
											"open_overlap_tuple(p + 1, "+
												"    λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))) = "+
												"open_overlap_tuple(p + 1, "+
												"    λj:num. COND(j = 0, g, «members of tuple»(c, COND(j - 1 < i, j - 1, j - 1 + 1))))",
											By(
												recoverFaceTuple,
												At(
													ctx.AtTypeVars(prependedRepresentativesAgree, TypeBinder.BindA[A]()),
													p,
													l.TermAs[Fun[Nat, inclusion]](
														"λj:num. «members of tuple»(«face representative»(p, i, c), j)"),
													l.TermAs[Fun[Nat, inclusion]](
														"λj:num. «members of tuple»(c, COND(j < i, j, j + 1))"),
													g)))
										deleteLater := l.Have(
											"Deletion after prepending pulls back the prepended face tuple",
											"overlap_delete( "+
												"    open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))), "+
												"    i + 1) = "+
												"overlap_pull(open_site(T), "+
												"    open_overlap_tuple(p + 1, "+
												"        λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))), "+
												"    «incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source))",
											By(
												laterFaceAssumptions[0],
												prependedFaceAgreement,
												prependedOriginalData,
												prependedFaceData,
												At(
													prependFaceGeometry,
													T,
													p,
													i,
													l.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
													g)))
										prependedFaceValue := l.Have(
											"The prepended face value lies in the carrier of its source",
											"u(open_overlap_tuple(p + 1, "+
												"        λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1)))) ∈ "+
												"F(«source»(«face representative»(p, i, c)) ∩ g.source).carrier ∧ "+
												"u(overlap_pull(open_site(T), "+
												"        open_overlap_tuple(p + 1, "+
												"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))), "+
												"        «incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source))) = "+
												"res(«incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source), "+
												"    u(open_overlap_tuple(p + 1, "+
												"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1)))))",
											Derive(func(m *Argument) {
												prependedTupleInOverlap := m.Have(
													"The prepended original tuple lies in the domain of the coface",
													"open_overlap_tuple(p + 1, "+
														"    λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))) ∈ "+
														"overlap_tuples(open_site(T), S, p + 1) ∧ "+
														"«incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source) ∈ "+
														"open_site(T).morphisms ∧ "+
														"open_site(T).target( "+
														"    «incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source)) = "+
														"«source»(open_overlap_tuple(p + 1, "+
														"        λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))))",
													By(intersectedRestrictionArrow, prependedFaceData))
												faceValueRestriction := m.Have(
													"The pulled-back face value is the restriction of the original face value",
													"u(overlap_pull(open_site(T), "+
														"        open_overlap_tuple(p + 1, "+
														"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))), "+
														"        «incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source))) = "+
														"res(«incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source), "+
														"    u(open_overlap_tuple(p + 1, "+
														"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1)))))",
													By(
														laterFaceAssumptions[7],
														prependedTupleInOverlap,
														At(
															cech_complex.InSiteCechTerms.Inst(
																TypeBinder.BindA[Set[A]](),
																TypeBinder.BindB[B](),
																TypeBinder.BindD[D](),
																TypeBinder.BindM[inclusion]()),
															m.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
															F,
															res,
															S,
															m.TermAs[Nat]("p + 1"),
															u)))
												m.Show(
													"Deleting a later member commutes with the weighted operator",
													By(
														prependedFaceData,
														laterFaceAssumptions[7],
														faceValueRestriction,
														At(
															cech_complex.InSiteCechTerms.Inst(
																TypeBinder.BindA[Set[A]](),
																TypeBinder.BindB[B](),
																TypeBinder.BindD[D](),
																TypeBinder.BindM[inclusion]()),
															m.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
															F,
															res,
															S,
															m.TermAs[Nat]("p + 1"),
															u)))
											}))
										l.Show(
											"Deleting a later member commutes with the weighted operator",
											By(prependedOriginalData, deleteLater, prependedFaceValue))
									}))
								}))
							equalWeightedSections := d.Have(
								"Restriction of the weighted face section gives the weighted later coface",
								"H(p + 1, "+
									"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"        «face»(p + 1, i + 1, u, t), "+
									"    c) = "+
									"res(«incl»(«source»(c), «source»(«face representative»(p, i, c))), "+
									"    H(p, u, «face representative»(p, i, c)))",
								By(
									laterFaceAssumptions[0],
									laterFaceAssumptions[1],
									laterFaceAssumptions[3],
									laterFaceAssumptions[4],
									originalSourceData,
									faceSourceData,
									faceDataParts[1],
									originalSourceFormula,
									faceSourceFormula,
									faceInputs,
									At(
										ctx.AtTypeVars(
											weightedRestrictions, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindD[D]()),
										R,
										T,
										F,
										res,
										U,
										S,
										e,
										d.TermAs[Set[A]]("«source»(«face representative»(p, i, c))"),
										d.TermAs[Set[A]]("«source»(c)"),
										d.TermAs[Fun[inclusion, D]](
											"λg:morphism_triple(A → bool, bool). "+
												"    u(open_overlap_tuple(p + 1, "+
												"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))))"),
										d.TermAs[Fun[inclusion, D]](
											"λg:morphism_triple(A → bool, bool). "+
												"    «face»(p + 1, "+
												"        i + 1, "+
												"        u, "+
												"        open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))"),
										d.TermAs[D]("H(p, u, «face representative»(p, i, c))"),
										d.TermAs[D](
											"H(p + 1, "+
												"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
												"        «face»(p + 1, i + 1, u, t), "+
												"    c)"))))
							faceTupleInOverlap := d.Have(
								"The face representative lies in the cochain's overlap family",
								"«face representative»(p, i, c) ∈ overlap_tuples(open_site(T), S, p) ∧ "+
									"«incl»(«source»(c), «source»(«face representative»(p, i, c))) ∈ open_site(T).morphisms ∧ "+
									"open_site(T).target(«incl»(«source»(c), «source»(«face representative»(p, i, c)))) = "+
									"«source»(«face representative»(p, i, c))",
								By(
									faceInOverlap,
									originalSourceData,
									faceSourceData,
									faceDataParts[1],
									At(OpenSiteParts.Inst[A](), T)))
							cochainRestriction := d.Have(
								"The cochain value on the pulled-back face is its restricted representative value",
								"H(p, "+
									"    u, "+
									"    overlap_pull(open_site(T), "+
									"        «face representative»(p, i, c), "+
									"        «incl»(«source»(c), «source»(«face representative»(p, i, c))))) = "+
									"res(«incl»(«source»(c), «source»(«face representative»(p, i, c))), "+
									"    H(p, u, «face representative»(p, i, c)))",
								By(
									contractedCochainData[0],
									faceTupleInOverlap,
									At(
										cech_complex.InSiteCechTerms.Inst(
											TypeBinder.BindA[Set[A]](),
											TypeBinder.BindB[B](),
											TypeBinder.BindD[D](),
											TypeBinder.BindM[inclusion]()),
										d.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
										F,
										res,
										S,
										p,
										d.TermAs[Fun[openOverlapTuple, D]](
											"H(p, u)"))))
							d.Show(
								"Deleting a later member commutes with the weighted operator",
								By(tupleInOverlap, faceDataParts[2], cochainRestriction, equalWeightedSections))
						}))
					}))
				a.Show(
					"Deleting a later member commutes with the weighted operator",
					By(
						overlapDecomposition,
						contractedCofaceData[0],
						cofaceOfContraction,
						laterFaceCoordinates,
						At(
							cech_complex.CechComponentsDetermine.Inst(
								TypeBinder.BindA[Set[A]](),
								TypeBinder.BindB[B](),
								TypeBinder.BindD[D](),
								TypeBinder.BindM[inclusion]()),
							a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							F,
							res,
							S,
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Set[openOverlapTuple]](
								"«reps»(S, p + 1)"),
							a.TermAs[Fun[openOverlapTuple, D]](
								"H(p + 1, "+
									"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"        «face»(p + 1, i + 1, u, t))"),
							a.TermAs[Fun[openOverlapTuple, D]](
								"λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"    «face»(p, i, H(p, u), t)"))))
			})

			preserveLinearCombinations := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). ∀M:module_ops(B, D). ∀N:module_ops(B, E). ∀f:(D → E). ∀r s:B. ∀x y:D.",
				Hypotheses: []string{
					"module_homomorphism(R, M, N, f)",
					"r ∈ R.carrier",
					"s ∈ R.carrier",
					"x ∈ M.carrier",
					"y ∈ M.carrier",
				},
				Conclusion: "f(r • x + s • y) = r • f(x) + s • f(y)",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				M *Expr[ModuleOps[B, D]],
				N *Expr[ModuleOps[B, E]],
				f *Arrow[D, E],
				r, s *Expr[B],
				x, y *Expr[D],
				h2 Fact,
			) {
				linearCombinationAssumptions := a.Conjuncts(
					h2,
					"The given map is a module homomorphism",
					"The first scalar is in the ring carrier",
					"The second scalar is in the ring carrier",
					"The first input is in the module carrier",
					"The second input is in the module carrier")
				scaledInputs := a.Have(
					"The two scaled inputs lie in the module carrier",
					"r • x ∈ M.carrier ∧ s • y ∈ M.carrier",
					By(
						h2,
						linearCombinationAssumptions[1],
						linearCombinationAssumptions[2],
						linearCombinationAssumptions[3],
						linearCombinationAssumptions[4],
						module_homomorphism.HomSource,
						At(module.SmulIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[D]()), R, M, r, x),
						At(module.SmulIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[D]()), R, M, s, y)))
				a.Show(
					"A linear map preserves two-term linear combinations",
					By(
						scaledInputs,
						linearCombinationAssumptions[1],
						linearCombinationAssumptions[2],
						linearCombinationAssumptions[3],
						linearCombinationAssumptions[4],
						At(
							module_homomorphism.HomAdd.Read(linearCombinationAssumptions[0]),
							a.TermAs[D]("r • x"),
							a.TermAs[D]("s • y")),
						At(module_homomorphism.HomSmul.Read(linearCombinationAssumptions[0]), r, x),
						At(module_homomorphism.HomSmul.Read(linearCombinationAssumptions[0]), s, y)))
			})

			linearCombinationInCarrier := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). ∀M:module_ops(B, D). ∀r s:B. ∀x y:D.",
				Hypotheses: []string{
					"module_on(R, M)",
					"r ∈ R.carrier",
					"s ∈ R.carrier",
					"x ∈ M.carrier",
					"y ∈ M.carrier",
				},
				Conclusion: "r • x + s • y ∈ M.carrier",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				M *Expr[ModuleOps[B, D]],
				r, s *Expr[B],
				x, y *Expr[D],
				h2 Fact,
			) {
				additiveMonoid := a.Have(
					"Addition on the carrier is a commutative monoid",
					"comm_monoid_on(M.carrier, M.add, M.zero)",
					By(h2, module.AddMonoidOn))
				scaledInputs := a.Have(
					"The two scaled inputs lie in the module carrier",
					"r • x ∈ M.carrier ∧ s • y ∈ M.carrier",
					By(
						h2,
						At(module.SmulIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[D]()), R, M, r, x),
						At(module.SmulIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[D]()), R, M, s, y)))
				a.Show(
					"The indicated value lies in its module carrier",
					By(
						scaledInputs,
						At(comm_monoid.OpIn.Read(additiveMonoid), a.TermAs[D]("r • x"), a.TermAs[D]("s • y"))))
			})

			weightedMapLinear := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:(set(A) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀W:set(A). " +
					"∀M:module_ops(B, E). " +
					"∀v:(morphism_triple(A → bool, bool) → E → D). " +
					"∀φ:(E → D).",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"W ∈ T",
					"W ⊆ U",
					"module_on(R, M)",
					"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ module_homomorphism(R, M, F(W ∩ g.source), v(g))",
					"∀x:E. x ∈ M.carrier ⇒ «weighted formula»(W, λg:morphism_triple(A → bool, bool). v(g, x), φ(x))",
				},
				Conclusion: "module_homomorphism(R, M, F(W), φ)",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				W *Expr[Set[A]],
				M *Expr[ModuleOps[B, E]],
				v *Arrow2[inclusion, E, D],
				φ *Arrow[E, D],
				h2 Fact,
			) {
				weightedLinearityAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The family covers the open",
					"The operators form a partition on the cover",
					"The overlap source is open",
					"The overlap source lies in the covered open",
					"The domain is a module",
					"The input to each partition operator depends linearly on the domain element",
					"The output satisfies the partition formula")
				modulePresheaf := a.Have(
					"The module sheaf supplies the underlying module presheaf",
					"module_site_presheaf(R, open_site(T), F, res)",
					By(weightedLinearityAssumptions[1], site.ModuleSheafPresheaf))
				a.Do(weightedLinearityAssumptions[2].Simp(Fwd(OpenSiteCoverageDef)))
				a.Do(Derive(func(d *Argument) {
					memberSourcesOpen := d.Have(
						"Every covering member has open source",
						"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ g.source ∈ T",
						BySets(Normalized, weightedLinearityAssumptions[2]))
					sectionModules := d.Have(
						"Sections over an open form a module",
						"∀V:set(A). V ∈ T ⇒ module_on(R, F(V))",
						Derive(func(step1 *Argument) {
							V := step1.FixAs[Set[A]]("V")
							guard2 := step1.Assume()
							step1.Show(
								"The weighted operator is locally a finite sum of linear maps",
								By(guard2, At(OpenSiteParts.Inst[A](), T), At(site.ModulePresheafModule.Read(modulePresheaf), V)))
						}))
					restrictionsLinear := d.Have(
						"Restriction along each inclusion of opens is linear",
						"∀V Z:set(A). V ∈ T ∧ Z ∈ T ∧ Z ⊆ V ⇒ module_homomorphism(R, F(V), F(Z), res(«incl»(Z, V)))",
						Derive(func(step3 *Argument) {
							step3.FixAs[Set[A]]("V")
							step3.FixAs[Set[A]]("Z")
							guard4 := step3.Assume()
							step3.Show(
								"The weighted operator is locally a finite sum of linear maps",
								By(guard4, modulePresheaf, At(OpenSiteParts.Inst[A](), T), site.ModulePresheafLinear))
						}))
					operatorInCarrier := d.Have(
						"Each domain element is sent to a section over the overlap",
						"∀x:E. x ∈ M.carrier ⇒ φ(x) ∈ F(W).carrier",
						Derive(func(step5 *Argument) {
							x := step5.FixAs[E]("x")
							guard6 := step5.Assume()
							step5.Show(
								"The weighted operator is locally a finite sum of linear maps",
								By(guard6, At(weightedLinearityAssumptions[8], x)))
						}))
					partitionLaws := d.Unfolded(weightedLinearityAssumptions[3], OpenPartitionOperatorsDef)
					operatorLaws := d.Conjuncts(
						partitionLaws,
						"Each partition operator is linear",
						"Partition operators commute with restriction",
						"Each point has a finite partition support",
						"The weighted restrictions sum to the original section")
					finiteLocalOperators := d.Have(
						"On each supported open the operator restricts to the finite sum of its summand maps",
						Statement{
							Binders: "∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)).",
							Hypotheses: []string{
								"V ∈ T",
								"V ⊆ W",
								"«partition support»(V, K)",
							},
							Conclusion: "module_homomorphism(R, M, F(V), λx:E. «weighted local operator»(V, K, x))",
						},
						Derive(func(step7 *Argument) {
							V := step7.FixAs[Set[A]]("V")
							K := step7.FixAs[Set[inclusion]]("K")
							guard8 := step7.Assume()
							step7.Do(Derive(func(l *Argument) {
								supportData := l.Have(
									"The supporting open lies within the covered open "+
										"and the support is finite and contained in the cover",
									"V ∈ T ∧ V ⊆ W ∧ V ⊆ U ∧ finite(K) ∧ K ⊆ S",
									BySets(Normalized, guard8, weightedLinearityAssumptions[5]))
								summandsLinear := l.Have(
									"Every supported summand is a composite of linear maps",
									Statement{
										Binders: "∀g:morphism_triple(A → bool, bool).",
										Hypotheses: []string{
											"g ∈ K",
										},
										Conclusion: "module_homomorphism(R, M, F(V), λx:E. «weighted local map»(V, g, x))",
									},
									Derive(func(step9 *Argument) {
										g := step9.FixAs[inclusion]("g")
										guard10 := step9.Assume()
										step9.Do(Derive(func(m *Argument) {
											memberInCover := m.Have(
												"Each supported index belongs to the cover",
												"g ∈ S",
												BySets(guard10, supportData))
											intersectionsData := m.Have(
												"Intersecting both opens with the member source gives nested opens",
												"V ∩ g.source ∈ T ∧ W ∩ g.source ∈ T ∧ V ∩ g.source ⊆ W ∩ g.source",
												BySets(
													Normalized,
													weightedLinearityAssumptions[0],
													weightedLinearityAssumptions[4],
													memberInCover,
													supportData,
													At(memberSourcesOpen, g),
													At(topological_space.InterOpen.Inst[A](), T, V, m.TermAs[Set[A]]("g.source")),
													At(topological_space.InterOpen.Inst[A](), T, W, m.TermAs[Set[A]]("g.source"))))
											linearRestrictionComposite := m.Have(
												"The weighted input followed by restriction is linear",
												"module_homomorphism(R, M, F(V ∩ g.source), res(«incl»(V ∩ g.source, W ∩ g.source)) ∘ v(g))",
												By(
													intersectionsData,
													memberInCover,
													At(restrictionsLinear, m.TermAs[Set[A]]("W ∩ g.source"), m.TermAs[Set[A]]("V ∩ g.source")),
													At(weightedLinearityAssumptions[7], g),
													At(
														module_homomorphism.HomCompose.Inst(
															TypeBinder.BindA[B](), TypeBinder.BindB[E](), TypeBinder.BindC[D](), TypeBinder.BindD[D]()),
														R,
														M,
														m.TermAs[ModuleOps[B, D]]("F(W ∩ g.source)"),
														m.TermAs[ModuleOps[B, D]]("F(V ∩ g.source)"),
														m.TermAs[Fun[E, D]]("v(g)"),
														m.TermAs[Fun[D, D]]("res(«incl»(V ∩ g.source, W ∩ g.source))"))))
											m.Show(
												"The weighted operator is locally a finite sum of linear maps",
												By(
													supportData,
													memberInCover,
													linearRestrictionComposite,
													At(operatorLaws[0], g, V),
													At(
														module_homomorphism.HomCompose.Inst(
															TypeBinder.BindA[B](), TypeBinder.BindB[E](), TypeBinder.BindC[D](), TypeBinder.BindD[D]()),
														R,
														M,
														m.TermAs[ModuleOps[B, D]]("F(V ∩ g.source)"),
														m.TermAs[ModuleOps[B, D]]("F(V)"),
														m.TermAs[Fun[E, D]]("res(«incl»(V ∩ g.source, W ∩ g.source)) ∘ v(g)"),
														m.TermAs[Fun[D, D]]("e(g, V)")),
													At(
														functions.ComposeApply.Inst(TypeBinder.BindA[E](), TypeBinder.BindB[D](), TypeBinder.BindC[D]()),
														m.TermAs[Fun[D, D]]("e(g, V)"),
														m.TermAs[Fun[E, D]]("res(«incl»(V ∩ g.source, W ∩ g.source)) ∘ v(g)")),
													At(
														functions.ComposeApply.Inst(TypeBinder.BindA[E](), TypeBinder.BindB[D](), TypeBinder.BindC[D]()),
														m.TermAs[Fun[D, D]]("res(«incl»(V ∩ g.source, W ∩ g.source))"),
														m.TermAs[Fun[E, D]]("v(g)"))))
										}))
									}))
								l.Show(
									"The weighted operator is locally a finite sum of linear maps",
									By(
										supportData,
										weightedLinearityAssumptions[6],
										At(sectionModules, V),
										summandsLinear,
										At(
											module_homomorphism.HomFiniteSum.Inst(
												TypeBinder.BindA[B](),
												TypeBinder.BindB[E](),
												TypeBinder.BindC[D](),
												TypeBinder.BindD[inclusion]()),
											R,
											M,
											l.TermAs[ModuleOps[B, D]]("F(V)"),
											K,
											l.TermAs[Fun2[inclusion, E, D]](
												"λg:morphism_triple(A → bool, bool). λx:E. «weighted local map»(V, g, x)"))))
							}))
						}))
					operatorPreservesCombinations := d.Have(
						"The weighted operator preserves every two-term linear combination",
						Statement{
							Binders: "∀r s:B. ∀x y:E.",
							Hypotheses: []string{
								"r ∈ R.carrier",
								"s ∈ R.carrier",
								"x ∈ M.carrier",
								"y ∈ M.carrier",
							},
							Conclusion: "φ(M.add(r • x, s • y)) = F(W).add(F(W).smul(r, φ(x)), F(W).smul(s, φ(y)))",
						},
						Derive(func(step11 *Argument) {
							r := step11.FixAs[B]("r")
							s := step11.FixAs[B]("s")
							x := step11.FixAs[E]("x")
							y := step11.FixAs[E]("y")
							guard12 := step11.Assume()
							step11.Do(Derive(func(l *Argument) {
								combinedInputInCarrier := l.Have(
									"The input combination belongs to the domain module",
									"r • x + s • y ∈ M.carrier",
									By(
										weightedLinearityAssumptions[6],
										guard12,
										At(
											ctx.AtTypeVars(linearCombinationInCarrier, TypeBinder.BindB[B](), TypeBinder.BindD[E]()),
											R,
											M,
											r,
											s,
											x,
											y)))
								imagesInCarrier := l.Have(
									"The two inputs and their combination all have images in the target carrier",
									"φ(x) ∈ F(W).carrier ∧ φ(y) ∈ F(W).carrier ∧ φ(r • x + s • y) ∈ F(W).carrier",
									By(
										guard12,
										combinedInputInCarrier,
										At(operatorInCarrier, x),
										At(operatorInCarrier, y),
										At(operatorInCarrier, l.TermAs[E]("r • x + s • y"))))
								combinedImageInCarrier := l.Have(
									"The combination of the two images lies in the target carrier",
									"F(W).add(F(W).smul(r, φ(x)), F(W).smul(s, φ(y))) ∈ F(W).carrier",
									By(
										weightedLinearityAssumptions[4],
										At(sectionModules, W),
										guard12,
										imagesInCarrier,
										At(
											ctx.AtTypeVars(linearCombinationInCarrier, TypeBinder.BindB[B](), TypeBinder.BindD[D]()),
											R,
											l.TermAs[ModuleOps[B, D]]("F(W)"),
											r,
											s,
											l.TermAs[D]("φ(x)"),
											l.TermAs[D]("φ(y)"))))
								combinationsAgreeLocally := l.Have(
									"The two expressions agree on every supporting open",
									Statement{
										Binders: "∀V:set(A). ∀K:set(morphism_triple(A → bool, bool)).",
										Hypotheses: []string{
											"V ∈ T",
											"V ⊆ W",
											"«partition support»(V, K)",
										},
										Conclusion: "res(«incl»(V, W), φ(r • x + s • y)) = " +
											"res(«incl»(V, W), F(W).add(F(W).smul(r, φ(x)), F(W).smul(s, φ(y))))",
									},
									Derive(func(step13 *Argument) {
										V := step13.FixAs[Set[A]]("V")
										K := step13.FixAs[Set[inclusion]]("K")
										guard14 := step13.Assume()
										restrictionLinear := step13.Have(
											"The restriction to this supporting open is linear",
											"module_homomorphism(R, F(W), F(V), res(«incl»(V, W)))",
											By(guard14, weightedLinearityAssumptions[4], At(restrictionsLinear, W, V)))
										finiteSumLinear := step13.Have(
											"The finite sum of the supported summand maps is linear",
											"module_homomorphism(R, M, F(V), λx:E. «weighted local operator»(V, K, x))",
											By(guard14, At(finiteLocalOperators, V, K)))
										localOperatorValue := step13.Have(
											"The local finite sum gives the restriction of the weighted value",
											"∀z:E. z ∈ M.carrier ⇒ res(«incl»(V, W), φ(z)) = (λx:E. «weighted local operator»(V, K, x))(z)",
											Derive(func(step15 *Argument) {
												z := step15.FixAs[E]("z")
												guard16 := step15.Assume()
												step15.Show(
													"The weighted operator is locally a finite sum of linear maps",
													By(guard14, guard16, At(weightedLinearityAssumptions[8], z)))
											}))
										step13.Show(
											"The weighted operator is locally a finite sum of linear maps",
											By(
												guard12,
												combinedInputInCarrier,
												imagesInCarrier,
												restrictionLinear,
												finiteSumLinear,
												At(localOperatorValue, x),
												At(localOperatorValue, y),
												At(localOperatorValue, step13.TermAs[E]("r • x + s • y")),
												At(
													ctx.AtTypeVars(
														preserveLinearCombinations, TypeBinder.BindB[B](), TypeBinder.BindD[E](), TypeBinder.BindE[D]()),
													R,
													M,
													step13.TermAs[ModuleOps[B, D]]("F(V)"),
													step13.TermAs[Fun[E, D]]("λx:E. «weighted local operator»(V, K, x)"),
													r,
													s,
													x,
													y),
												At(
													ctx.AtTypeVars(
														preserveLinearCombinations, TypeBinder.BindB[B](), TypeBinder.BindD[D](), TypeBinder.BindE[D]()),
													R,
													step13.TermAs[ModuleOps[B, D]]("F(W)"),
													step13.TermAs[ModuleOps[B, D]]("F(V)"),
													step13.TermAs[Fun[D, D]]("res(«incl»(V, W))"),
													r,
													s,
													step13.TermAs[D]("φ(x)"),
													step13.TermAs[D]("φ(y)"))))
									}))
								l.Show(
									"The weighted operator is locally a finite sum of linear maps",
									By(
										weightedLinearityAssumptions[0],
										weightedLinearityAssumptions[1],
										weightedLinearityAssumptions[3],
										weightedLinearityAssumptions[4],
										weightedLinearityAssumptions[5],
										imagesInCarrier,
										combinedImageInCarrier,
										combinationsAgreeLocally,
										At(
											sectionsAgreeOnSupportedOpens,
											R,
											T,
											F,
											res,
											U,
											S,
											e,
											W,
											l.TermAs[D]("φ(r • x + s • y)"),
											l.TermAs[D]("F(W).add(F(W).smul(r, φ(x)), F(W).smul(s, φ(y)))"))))
							}))
						}))
					d.Show(
						"The weighted operator is locally a finite sum of linear maps",
						By(
							weightedLinearityAssumptions[6],
							weightedLinearityAssumptions[4],
							At(sectionModules, W),
							operatorInCarrier,
							operatorPreservesCombinations,
							At(
								module_homomorphism.HomFromCombinations.Inst(
									TypeBinder.BindB[B](), TypeBinder.BindD[E](), TypeBinder.BindE[D]()),
								R,
								M,
								d.TermAs[ModuleOps[B, D]]("F(W)"),
								φ)))
				}))
			})

			codegeneracyLinear := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:((A → bool) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
					"∀H:(num → " +
					"        (prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D) → " +
					"        prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"        D). " +
					"∀p:num.",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"U ∈ T",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
					"∀p:num. " +
						"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
						"        D). " +
						"    u ∈ «cochains»(p + 1) ⇒ " +
						"    H(p, u) ∈ «cochains»(p) ∧ " +
						"    (∀c:prod(num, " +
						"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
						"        c ∈ «reps»(S, p) ⇒ " +
						"        «weighted formula»(«source»(c), " +
						"            λg:morphism_triple(A → bool, bool). " +
						"                u(open_overlap_tuple(p + 1, " +
						"                        λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
						"            H(p, u, c)))",
				},
				Conclusion: "module_homomorphism(R, «degree module»(p + 1), «degree module»(p), H(p))",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				H *Expr[Fun3[Nat, Fun[openOverlapTuple, D], openOverlapTuple, D]],
				p *Expr[Nat],
				h2 Fact,
			) {
				codegeneracyAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf",
					"The covered open is open",
					"The family covers the open",
					"The operators form a partition on the cover",
					"The codegeneracy has the weighted coordinate formula")
				coverDecomposition := a.Have(
					"The cover supplies overlap decompositions in all degrees",
					"S ⊆ open_site(T).morphisms ∧ (∀k:num. overlap_decomposition(open_site(T), S, k, «reps»(S, k)))",
					By(
						codegeneracyAssumptions[0],
						codegeneracyAssumptions[3],
						At(ctx.AtTypeVars(coverDecompositions, TypeBinder.BindA[A]()), T, U, S)))
				decompositionData := a.Conjuncts(
					coverDecomposition,
					"The covering arrows lie in the open site",
					"Each degree admits canonical overlap representatives")
				modulePresheaf := a.Have(
					"The underlying restrictions are a presheaf of modules",
					"module_site_presheaf(R, open_site(T), F, res)",
					By(codegeneracyAssumptions[1], site.ModuleSheafPresheaf))
				cochainModuleCarriers := a.Have(
					"Each cochain module has the sections specified by the Čech degree",
					"∀k:num. module_on(R, «degree module»(k)) ∧ «degree module»(k).carrier = «cochains»(k)",
					Derive(func(step1 *Argument) {
						k := step1.FixAs[Nat]("k")
						step1.Show(
							"Coordinatewise linearity makes the codegeneracy linear",
							By(
								modulePresheaf,
								decompositionData[0],
								At(
									cech_complex.CechDegreeModuleOn.Inst(
										TypeBinder.BindA[Set[A]](),
										TypeBinder.BindB[B](),
										TypeBinder.BindD[D](),
										TypeBinder.BindM[inclusion]()),
									R,
									step1.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
									F,
									res,
									S,
									k),
								At(
									cech_complex.CechDegreeOperations.Inst(
										TypeBinder.BindA[Set[A]](),
										TypeBinder.BindB[B](),
										TypeBinder.BindD[D](),
										TypeBinder.BindM[inclusion]()),
									R,
									step1.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
									F,
									res,
									S,
									k)))
					}))
				cochainModules := a.Have(
					"The two degrees are modules with the corresponding Čech carriers",
					"module_on(R, «degree module»(p + 1)) ∧ "+
						"module_on(R, «degree module»(p)) ∧ "+
						"«degree module»(p + 1).carrier = «cochains»(p + 1) ∧ "+
						"«degree module»(p).carrier = «cochains»(p)",
					By(At(cochainModuleCarriers, a.TermAs[Nat]("p + 1")), At(cochainModuleCarriers, p)))
				cochainModuleData := a.Conjuncts(
					cochainModules,
					"The higher degree is a module",
					"The lower degree is a module",
					"The higher carrier consists of the higher cochains",
					"The lower carrier consists of the lower cochains")
				overlapDecomposition := a.Have(
					"Canonical representatives decompose the lower-degree overlaps",
					"overlap_decomposition(open_site(T), S, p, «reps»(S, p))",
					By(At(decompositionData[1], p)))
				operatorInCarrier := a.Have(
					"The codegeneracy sends cochains into the lower-degree carrier",
					Statement{
						Binders: "∀u:(prod(num, " +
							"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
							"        D).",
						Hypotheses: []string{
							"u ∈ «degree module»(p + 1).carrier",
						},
						Conclusion: "H(p, u) ∈ «degree module»(p).carrier",
					},
					Derive(func(step2 *Argument) {
						u := step2.FixAs[Fun[openOverlapTuple, D]]("u")
						guard3 := step2.Assume()
						step2.Show(
							"Coordinatewise linearity makes the codegeneracy linear",
							By(guard3, cochainModuleData[2], cochainModuleData[3], At(codegeneracyAssumptions[5], p, u)))
					}))
				operatorCoordinatesLinear := a.Have(
					"Evaluating the weighted cochain at any representative is linear",
					Statement{
						Binders: "∀c:prod(num, " +
							"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
						Hypotheses: []string{
							"c ∈ «reps»(S, p)",
						},
						Conclusion: "module_homomorphism(R, " +
							"    «degree module»(p + 1), " +
							"    F(«source»(c)), " +
							"    λα:(prod(num, " +
							"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
							"            D). " +
							"        H(p, α, c)) ∧ " +
							"module_homomorphism(R, " +
							"    «degree module»(p), " +
							"    F(«source»(c)), " +
							"    λα:(prod(num, " +
							"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
							"            D). " +
							"        α(c))",
					},
					Derive(func(step4 *Argument) {
						c := step4.FixAs[openOverlapTuple]("c")
						representative := step4.Assume()
						step4.Do(Derive(func(d *Argument) {
							overlapReading := d.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef)
							tupleInOverlap := d.Have(
								"The representative is a lower-degree overlap",
								"c ∈ overlap_tuples(open_site(T), S, p)",
								BySets(Normalized, representative, overlapReading))
							d.Show(
								"Coordinatewise linearity makes the codegeneracy linear",
								SplitConj(Case(
									"The weighted output is linear when evaluated at the representative",
									Derive(func(step6 *Argument) {
										step6.Do(Derive(func(l *Argument) {
											sourceData := l.Have(
												"Its source is open and lies within the covered open",
												"«source»(c) ∈ T ∧ «source»(c) ⊆ U",
												By(
													codegeneracyAssumptions[0],
													codegeneracyAssumptions[2],
													codegeneracyAssumptions[3],
													tupleInOverlap,
													At(ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()), T, U, S, p, c)))
											recoverRepresentative := l.Have(
												"The representative is determined by its member coordinates",
												"open_overlap_tuple(p, λj:num. «members of tuple»(c, j)) = c ∧ "+
													"(∀j:num. j ≤ p ⇒ «members of tuple»(c, j) ∈ S)",
												By(representative, At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, p, c)))
											prependedEvaluationsLinear := l.Have(
												"Evaluation at each prepended tuple is linear into the intersected source module",
												Statement{
													Binders: "∀g:morphism_triple(A → bool, bool).",
													Hypotheses: []string{
														"g ∈ S",
													},
													Conclusion: "module_homomorphism(R, " +
														"    «degree module»(p + 1), " +
														"    F(«source»(c) ∩ g.source), " +
														"    λα:(prod(num, " +
														"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
														"            D). " +
														"        α(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))))",
												},
												Derive(func(step7 *Argument) {
													g := step7.FixAs[inclusion]("g")
													guard8 := step7.Assume()
													claim9 := step7.Have(
														"Coordinatewise linearity makes the codegeneracy linear",
														"open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))) ∈ "+
															"overlap_tuples(open_site(T), S, p + 1) ∧ "+
															"overlap_source(open_site(T), "+
															"    open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = "+
															"overlap_source(open_site(T), c) ∩ g.source",
														By(
															codegeneracyAssumptions[0],
															codegeneracyAssumptions[2],
															codegeneracyAssumptions[3],
															guard8,
															recoverRepresentative,
															At(
																ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
																T,
																U,
																S,
																p,
																step7.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
																g),
															At(
																set_algebra.InterComm.Inst[A](),
																step7.TermAs[Set[A]]("g.source"),
																step7.TermAs[Set[A]]("«source»(c)"))))
													step7.Show(
														"Coordinatewise linearity makes the codegeneracy linear",
														By(
															claim9,
															modulePresheaf,
															decompositionData[0],
															At(
																cech_complex.CechEvaluationLinear.Inst(
																	TypeBinder.BindA[Set[A]](),
																	TypeBinder.BindB[B](),
																	TypeBinder.BindD[D](),
																	TypeBinder.BindM[inclusion]()),
																R,
																step7.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
																F,
																res,
																S,
																step7.TermAs[Nat]("p + 1"),
																step7.TermAs[openOverlapTuple](
																	"open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))"))))
												}))
											weightedCoordinateFormula := l.Have(
												"Each input cochain gives the required weighted coordinate section",
												Statement{
													Binders: "∀u:(prod(num, " +
														"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
														"        D).",
													Hypotheses: []string{
														"u ∈ «degree module»(p + 1).carrier",
													},
													Conclusion: "«weighted formula»(«source»(c), " +
														"    λg:morphism_triple(A → bool, bool). " +
														"        u(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
														"    H(p, u, c))",
												},
												Derive(func(step10 *Argument) {
													u := step10.FixAs[Fun[openOverlapTuple, D]]("u")
													guard11 := step10.Assume()
													inputIsCochain := step10.Have(
														"The domain module carrier consists of the higher-degree cochains",
														"u ∈ «cochains»(p + 1)",
														By(guard11, cochainModuleData[2]))
													inputCoordinateFormula := step10.Have(
														"The weighted coordinate formula holds at every representative for this input",
														Statement{
															Binders: "∀c:prod(num, " +
																"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
															Hypotheses: []string{
																"c ∈ «reps»(S, p)",
															},
															Conclusion: "«weighted formula»(«source»(c), " +
																"    λg:morphism_triple(A → bool, bool). " +
																"        u(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), " +
																"    H(p, u, c))",
														},
														By(Normalized, inputIsCochain, At(codegeneracyAssumptions[5], p, u)))
													step10.Show(
														"Coordinatewise linearity makes the codegeneracy linear",
														By(representative, At(inputCoordinateFormula, c)))
												}))
											l.Show(
												"Coordinatewise linearity makes the codegeneracy linear",
												By(
													codegeneracyAssumptions[0],
													codegeneracyAssumptions[1],
													codegeneracyAssumptions[3],
													codegeneracyAssumptions[4],
													sourceData,
													cochainModuleData[0],
													prependedEvaluationsLinear,
													weightedCoordinateFormula,
													At(
														ctx.AtTypeVars(
															weightedMapLinear,
															TypeBinder.BindA[A](),
															TypeBinder.BindB[B](),
															TypeBinder.BindD[D](),
															TypeBinder.BindE[Fun[openOverlapTuple, D]]()),
														R,
														T,
														F,
														res,
														U,
														S,
														e,
														l.TermAs[Set[A]]("«source»(c)"),
														l.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
															"«degree module»(p + 1)"),
														l.TermAs[Fun2[inclusion, Fun[openOverlapTuple, D], D]](
															"λg:morphism_triple(A → bool, bool). "+
																"λα:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
																"        D). "+
																"    α(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))"),
														l.TermAs[Fun[Fun[openOverlapTuple, D], D]](
															"λα:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
																"        D). "+
																"    H(p, α, c)"))))
										}))
									})),
									Case(
										"Ordinary evaluation at the representative is linear",
										Derive(func(step12 *Argument) {
											step12.Show(
												"Use component evaluation in the lower cochain module",
												By(
													tupleInOverlap,
													modulePresheaf,
													decompositionData[0],
													At(
														cech_complex.CechEvaluationLinear.Inst(
															TypeBinder.BindA[Set[A]](),
															TypeBinder.BindB[B](),
															TypeBinder.BindD[D](),
															TypeBinder.BindM[inclusion]()),
														R,
														step12.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
														F,
														res,
														S,
														p,
														c)))
										}))))
						}))
					}))
				preservesCombinations := a.Have(
					"The codegeneracy preserves two-term linear combinations",
					Statement{
						Binders: "∀r s:B. " +
							"∀x y:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
							"        D).",
						Hypotheses: []string{
							"r ∈ R.carrier",
							"s ∈ R.carrier",
							"x ∈ «degree module»(p + 1).carrier",
							"y ∈ «degree module»(p + 1).carrier",
						},
						Conclusion: "H(p, " +
							"    «degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), " +
							"        «degree module»(p + 1).smul(s, y))) = " +
							"«degree module»(p).add(«degree module»(p).smul(r, H(p, x)), «degree module»(p).smul(s, H(p, y)))",
					},
					Derive(func(step13 *Argument) {
						r := step13.FixAs[B]("r")
						s := step13.FixAs[B]("s")
						x := step13.FixAs[Fun[openOverlapTuple, D]]("x")
						y := step13.FixAs[Fun[openOverlapTuple, D]]("y")
						guard14 := step13.Assume()
						step13.Do(Derive(func(d *Argument) {
							combinedInputInCarrier := d.Have(
								"The combination of the two inputs belongs to the domain carrier",
								"«degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), "+
									"    «degree module»(p + 1).smul(s, y)) ∈ "+
									"«degree module»(p + 1).carrier",
								By(
									cochainModuleData[0],
									guard14,
									At(
										ctx.AtTypeVars(
											linearCombinationInCarrier,
											TypeBinder.BindB[B](),
											TypeBinder.BindD[Fun[openOverlapTuple, D]]()),
										R,
										d.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
											"«degree module»(p + 1)"),
										r,
										s,
										x,
										y)))
							imagesInCarrier := d.Have(
								"Both images are cochains in the lower-degree carrier",
								"H(p, x) ∈ «degree module»(p).carrier ∧ "+
									"H(p, y) ∈ «degree module»(p).carrier ∧ "+
									"H(p, "+
									"    «degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), "+
									"        «degree module»(p + 1).smul(s, y))) ∈ "+
									"«degree module»(p).carrier",
								By(
									guard14,
									combinedInputInCarrier,
									At(operatorInCarrier, x),
									At(operatorInCarrier, y),
									At(
										operatorInCarrier,
										d.TermAs[Fun[openOverlapTuple, D]](
											"«degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), "+
												"    «degree module»(p + 1).smul(s, y))"))))
							combinedImageInCarrier := d.Have(
								"Their combination is a cochain in the lower-degree carrier",
								"«degree module»(p).add(«degree module»(p).smul(r, H(p, x)), "+
									"    «degree module»(p).smul(s, H(p, y))) ∈ "+
									"«degree module»(p).carrier",
								By(
									cochainModuleData[1],
									guard14,
									imagesInCarrier,
									At(
										ctx.AtTypeVars(
											linearCombinationInCarrier,
											TypeBinder.BindB[B](),
											TypeBinder.BindD[Fun[openOverlapTuple, D]]()),
										R,
										d.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
											"«degree module»(p)"),
										r,
										s,
										d.TermAs[Fun[openOverlapTuple, D]](
											"H(p, x)"),
										d.TermAs[Fun[openOverlapTuple, D]](
											"H(p, y)"))))
							coordinatesPreserveCombinations := d.Have(
								"The two expressions have the same values on all representatives",
								Statement{
									Binders: "∀c:prod(num, " +
										"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
									Hypotheses: []string{
										"c ∈ «reps»(S, p)",
									},
									Conclusion: "H(p, " +
										"    «degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), " +
										"        «degree module»(p + 1).smul(s, y)), " +
										"    c) = " +
										"«degree module»(p).add(«degree module»(p).smul(r, H(p, x)), " +
										"    «degree module»(p).smul(s, H(p, y)), " +
										"    c)",
								},
								Derive(func(step15 *Argument) {
									c := step15.FixAs[openOverlapTuple]("c")
									representative := step15.Assume()
									claim17 := step15.Have(
										"Coordinatewise linearity makes the codegeneracy linear",
										"module_homomorphism(R, "+
											"    complex_module(site_cech_complex(R, open_site(T), F, res, S), p + 1), "+
											"    F(overlap_source(open_site(T), c)), "+
											"    λα:(prod(num, "+
											"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
											"            D). "+
											"        H(p, α, c)) ∧ "+
											"module_homomorphism(R, "+
											"    complex_module(site_cech_complex(R, open_site(T), F, res, S), p), "+
											"    F(overlap_source(open_site(T), c)), "+
											"    λα:(prod(num, "+
											"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
											"            D). "+
											"        α(c))",
										By(representative, At(operatorCoordinatesLinear, c)))
									step15.Show(
										"Verify the coordinate formula on canonical representatives",
										By(
											guard14,
											imagesInCarrier,
											claim17,
											At(
												ctx.AtTypeVars(
													preserveLinearCombinations,
													TypeBinder.BindB[B](),
													TypeBinder.BindD[Fun[openOverlapTuple, D]](),
													TypeBinder.BindE[D]()),
												R,
												step15.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
													"«degree module»(p + 1)"),
												step15.TermAs[ModuleOps[B, D]]("F(«source»(c))"),
												step15.TermAs[Fun[Fun[openOverlapTuple, D], D]](
													"λα:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
														"        D). "+
														"    H(p, α, c)"),
												r,
												s,
												x,
												y),
											At(
												ctx.AtTypeVars(
													preserveLinearCombinations,
													TypeBinder.BindB[B](),
													TypeBinder.BindD[Fun[openOverlapTuple, D]](),
													TypeBinder.BindE[D]()),
												R,
												step15.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
													"«degree module»(p)"),
												step15.TermAs[ModuleOps[B, D]]("F(«source»(c))"),
												step15.TermAs[Fun[Fun[openOverlapTuple, D], D]](
													"λα:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
														"        D). "+
														"    α(c)"),
												r,
												s,
												step15.TermAs[Fun[openOverlapTuple, D]](
													"H(p, x)"),
												step15.TermAs[Fun[openOverlapTuple, D]](
													"H(p, y)"))))
								}))
							d.Show(
								"Coordinatewise linearity makes the codegeneracy linear",
								By(
									overlapDecomposition,
									cochainModuleData[3],
									imagesInCarrier,
									combinedImageInCarrier,
									coordinatesPreserveCombinations,
									At(
										cech_complex.CechComponentsDetermine.Inst(
											TypeBinder.BindA[Set[A]](),
											TypeBinder.BindB[B](),
											TypeBinder.BindD[D](),
											TypeBinder.BindM[inclusion]()),
										d.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
										F,
										res,
										S,
										p,
										d.TermAs[Set[openOverlapTuple]](
											"«reps»(S, p)"),
										d.TermAs[Fun[openOverlapTuple, D]](
											"H(p, "+
												"    «degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), "+
												"        «degree module»(p + 1).smul(s, y)))"),
										d.TermAs[Fun[openOverlapTuple, D]](
											"«degree module»(p).add(«degree module»(p).smul(r, H(p, x)), "+
												"    «degree module»(p).smul(s, H(p, y)))"))))
						}))
					}))
				a.Show(
					"Coordinatewise linearity makes the codegeneracy linear",
					By(
						cochainModuleData[0],
						cochainModuleData[1],
						operatorInCarrier,
						preservesCombinations,
						At(
							module_homomorphism.HomFromCombinations.Inst(
								TypeBinder.BindB[B](),
								TypeBinder.BindD[Fun[openOverlapTuple, D]](),
								TypeBinder.BindE[Fun[openOverlapTuple, D]]()),
							R,
							a.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
								"«degree module»(p + 1)"),
							a.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
								"«degree module»(p)"),
							a.TermAs[Fun2[Fun[openOverlapTuple, D], openOverlapTuple, D]](
								"H(p)"))))
			})

			linearCodegeneracy := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(B). " +
					"∀T:set(set(A)). " +
					"∀F:((A → bool) → module_ops(B, D)). " +
					"∀res:(morphism_triple(A → bool, bool) → D → D). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D).",
				Hypotheses: []string{
					"is_topology(T)",
					"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
					"U ∈ T",
					"S ∈ open_site_coverage(T, U)",
					"open_partition_operators(R, T, F, res, U, S, e)",
				},
				Conclusion: "∃H:(num → " +
					"        (prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D) → " +
					"        prod(num, " +
					"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"        D). " +
					"    (∀p:num. " +
					"    ∀u:(prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D). " +
					"        u ∈ «cech»(S).terms(p + 1) ⇒ H(p, u) ∈ «cech»(S).terms(p)) ∧ " +
					"    (∀p:num. module_homomorphism(R, «degree module»(p + 1), «degree module»(p), H(p))) ∧ " +
					"    (∀p:num. " +
					"    ∀u:(prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D). " +
					"        u ∈ «cech»(S).terms(p + 1) ⇒ " +
					"        H(p + 1, " +
					"            λt:prod(num, " +
					"                    num → " +
					"                    prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
					"                «face»(p + 1, 0, u, t)) = " +
					"        u) ∧ " +
					"    (∀p i:num. " +
					"    ∀u:(prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → " +
					"            D). " +
					"        i ≤ p + 1 ∧ u ∈ «cech»(S).terms(p + 1) ⇒ " +
					"        H(p + 1, " +
					"            λt:prod(num, " +
					"                    num → " +
					"                    prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
					"                «face»(p + 1, i + 1, u, t)) = " +
					"        λt:prod(num, " +
					"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). " +
					"            «face»(p, i, H(p, u), t))",
			}, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				U *Expr[Set[A]],
				S *Expr[Set[inclusion]],
				e *Expr[Fun3[inclusion, Set[A], D, D]],
				h2 Fact,
			) {
				a.Conjuncts(
					h2,
					"The open family is a topology",
					"The given sections and restrictions form a module sheaf",
					"The covered set is open",
					"The family covers the open set",
					"The chosen operators form a partition on the cover")
				H, weightedCochainOperator := a.ObtainAs[Fun[Nat, Fun[Fun[openOverlapTuple, D], Fun[openOverlapTuple, D]]]](
					"Choose the weighted cochain operator in every degree",
					"∃H:(num → "+
						"        (prod(num, "+
						"                num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
						"            D) → "+
						"        prod(num, "+
						"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
						"        D). "+
						"∀p:num. "+
						"∀u:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
						"        D). "+
						"    u ∈ «cochains»(p + 1) ⇒ "+
						"    H(p, u) ∈ «cochains»(p) ∧ "+
						"    (∀c:prod(num, "+
						"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"        c ∈ «reps»(S, p) ⇒ "+
						"        «weighted formula»(«source»(c), "+
						"            λg:morphism_triple(A → bool, bool). "+
						"                u(open_overlap_tuple(p + 1, "+
						"                        λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))), "+
						"            H(p, u, c)))",
					Cite(chooseCodegeneracy))
				a.Take(H)
				a.Show(
					"Choose the operator across all cochain degrees",
					SplitConj(Case(
						"The weighted operator preserves cochain membership and satisfies the first face identity",
						Derive(func(step2 *Argument) {
							step2.Show(
								"Verify membership, linearity, and the first face identity",
								SplitConj(Case(
									"The weighted operator maps the cochain modules linearly",
									Derive(func(step3 *Argument) {
										step3.Show(
											"Read membership and linearity in each degree",
											SplitConj(Case(
												"The weighted operator lowers the degree of a cochain by one",
												Derive(func(step4 *Argument) {
													step4.Do(Simp(Fwd(cech_complex.SiteCechComplexTerms)))
													p := step4.FixAs[Nat]("p")
													u := step4.FixAs[Fun[openOverlapTuple, D]]("u")
													guard5 := step4.Assume()
													step4.Show(
														"Read the target carrier from the chosen operator",
														By(guard5, At(weightedCochainOperator, p, u)))
												})),
												Case(
													"The weighted map between degree modules is linear",
													Derive(func(step6 *Argument) {
														step6.Show(
															"Use linearity of the weighted cochain operator",
															Cite(codegeneracyLinear))
													}))))
									})),
									Case(
										"The first coface followed by contraction is the identity",
										Derive(func(step7 *Argument) {
											step7.Do(Simp(Fwd(cech_complex.SiteCechComplexTerms)))
											step7.Show(
												"Evaluate the first face through the partition identity",
												Cite(firstFaceIdentity))
										}))))
						})),
						Case(
							"The other cofaces commute with contraction after shifting the index",
							Derive(func(step8 *Argument) {
								step8.Do(Simp(Fwd(cech_complex.SiteCechComplexTerms)))
								step8.Show(
									"Use restriction naturality for the later faces",
									Cite(laterFaceIdentity))
							}))))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[B]],
				T *Expr[Set[Set[A]]],
				F *Arrow[Set[A], ModuleOps[B, D]],
				res *Arrow2[inclusion, D, D],
				h2 Fact,
			) {
				siteAssumptions := a.Conjuncts(
					h2,
					"The opens form a topology",
					"The sections form a module sheaf")
				positiveCechExactness := a.Have(
					"Every partitioned cover has exact Čech cochains in positive degrees",
					Statement{
						Binders: "∀U:set(A). " +
							"∀S:set(morphism_triple(A → bool, bool)). " +
							"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
							"∀n:num.",
						Hypotheses: []string{
							"U ∈ T",
							"S ∈ open_site_coverage(T, U)",
							"open_partition_operators(R, T, F, res, U, S, e)",
							"0 < n",
						},
						Conclusion: "cocycles(«cech»(S), n) = coboundaries(«cech»(S), n)",
					},
					Derive(func(step3 *Argument) {
						U := step3.FixAs[Set[A]]("U")
						S := step3.FixAs[Set[inclusion]]("S")
						e := step3.FixAs[Fun[inclusion, Fun[Set[A], Fun[D, D]]]]("e")
						n := step3.FixAs[Nat]("n")
						guard4 := step3.Assume()
						step3.Do(Derive(func(d *Argument) {
							modulePresheaf := d.Have(
								"The module sheaf supplies the underlying module presheaf",
								"module_site_presheaf(R, open_site(T), F, res)",
								By(siteAssumptions[1], site.ModuleSheafPresheaf))
							coverInSite := d.Have(
								"Every covering arrow is a site morphism",
								"S ⊆ open_site(T).morphisms",
								Derive(func(step5 *Argument) {
									inCoverage := step5.Have(
										"The family covers the given open",
										"S ∈ open_site_coverage(T, U)",
										By(guard4))
									coverageReading := step5.Simplified(inCoverage, Fwd(OpenSiteCoverageDef))
									step5.Show(
										"Every arrow of the cover is an arrow of the open site",
										BySets(coverageReading))
								}))
							H, contraction := d.UnpackAs[Fun[Nat, Fun[Fun[openOverlapTuple, D], Fun[openOverlapTuple, D]]]](
								GroupPremises(
									guard4,
									siteAssumptions[1],
									siteAssumptions[0],
									At(linearCodegeneracy, R, T, F, res, U, S, e)), "H")
							d.Show(
								"The cochain contraction gives Čech and sheaf acyclicity",
								By(
									modulePresheaf,
									coverInSite,
									guard4,
									contraction,
									At(codegeneracyExactness, R, T, F, res, S, H, n)))
						}))
					}))
				a.Show(
					"The cochain contraction gives Čech and sheaf acyclicity",
					SplitConj(Case(
						"The Čech complex is exact in every positive degree",
						Derive(func(step7 *Argument) {
							step7.Show(
								"The linear first codegeneracy contracts each partitioned cover",
								By(positiveCechExactness))
						})),
						Case(
							"Partitions on every cover give vanishing Godement cohomology",
							Derive(func(step8 *Argument) {
								partitionsOnAllCovers := step8.Assume()
								step8.Do(Derive(func(d *Argument) {
									cechAcyclic := d.Have(
										"All covering families have exact positive Čech cochains",
										"cech_acyclic(R, open_site(T), open_site_coverage(T), F, res)",
										Derive(func(step10 *Argument) {
											step10.Do(Unfold(godement_germ_families.CechAcyclicDef))
											U := step10.FixAs[Set[A]]("U")
											S := step10.FixAs[Set[inclusion]]("S")
											n := step10.FixAs[Nat]("n")
											guard11 := step10.Assume()
											step10.Do(Derive(func(l *Argument) {
												e, partition := l.ObtainAs[Fun[inclusion, Fun[Set[A], Fun[D, D]]]](
													"Choose the partition operators for this cover",
													"∃e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). "+
														"    open_partition_operators(R, T, F, res, U, S, e)",
													By(guard11, At(partitionsOnAllCovers, U, S)))
												l.Show(
													"The cochain contraction gives Čech and sheaf acyclicity",
													By(guard11, partition, At(positiveCechExactness, U, S, e, n)))
											}))
										}))
									decomposableCoverage := d.Have(
										"Open covers admit canonical overlap decompositions",
										"decomposable_coverage(open_site(T), open_site_coverage(T))",
										By(siteAssumptions[0], At(OpenCoverOverlapComponents, T)))
									conservativePoints := d.Have(
										"Open-site points detect isomorphisms",
										"conservative_points(open_site(T), open_site_coverage(T), ⋃T, open_site_lifts, «push»)",
										By(
											siteAssumptions[0],
											At(OpenSiteConservativePoints.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[C]()), T)))
									d.Show(
										"The sheaf has vanishing positive Godement cohomology",
										By(
											decomposableCoverage,
											conservativePoints,
											siteAssumptions[1],
											cechAcyclic,
											sheaf_cech_comparison.CechAcyclicIsAcyclic))
								}))
							}))))
			})
		}),
})}
