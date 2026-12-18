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

// FineSheafAcyclic — on a topological space, the Čech complex of a sheaf of
// modules is exact in positive degrees on every open cover that carries
// partition operators, and the sheaf is acyclic when every open cover carries
// them: summing the partition operators over a prepended cover member gives a
// codegeneracy of the Čech cochains, which contracts them in positive degrees.
var FineSheafAcyclic = fineSheafAcyclicThm{family.Add(registry.ProofEntry{
	Name:    "FineSheafAcyclic",
	Reading: "The partition sums are formed locally and glued by the sheaf condition.",
	Key:     "prop_9759e18e03c928b3",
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
			"    S ∈ open_site_coverage(T, U) ∧ open_partition_operators(R, T, F, res, U, S, e) ∧ 0 < n ⇒ " +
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
			indexedIntersection := ctx.Lemma("∀n:num. ∀U:(num → set(A)). ∀x:A. "+
				"    x ∈ ⋂{U(j):set(A) | j:num | j ≤ n} ⇔ ∀j:num. j ≤ n ⇒ x ∈ U(j)", func(
				a *Argument,
				n *Expr[Nat],
				U *Arrow2[Nat, A, Bool],
				x *Expr[A],
			) {
				a.Do(Simp(Fwd(set_basic.InInters)))
				a.Iff()
				a.Forward(
					"A point of the intersection lies in each indexed set",
					func(a *Argument, inIntersection Fact) {
						a.FixAs[Nat]("j")
						jInRange := a.Assume()
						inFamily := a.Have(
							"The j-th set belongs to the family",
							"U(j) ∈ {U(j):set(A) | j:num | j ≤ n}",
							BySets(jInRange))
						a.Show(
							"The point lies in the j-th set",
							By(inFamily, At(inIntersection, a.TermAs[Set[A]]("U(j)"))))
					})
				a.Backward(
					"A point of each indexed set lies in the intersection",
					func(a *Argument, inEvery Fact) {
						a.FixAs[Set[A]]("u")
						uInFamily := a.Assume()
						j, index := a.ObtainAs[Nat](
							"Choose the index of this set in the family",
							"∃j:num. j ≤ n ∧ u = U(j)",
							BySets(uInFamily))
						a.Show(
							"The point lies in the chosen set",
							By(Normalized, index, At(inEvery, j)))
					})
			})

			prependIntersection := ctx.Lemma("∀p:num. ∀U:(num → set(A)). ∀V:set(A). "+
				"    ⋂{COND(j = 0, V, U(j - 1)):set(A) | j:num | j ≤ p + 1} = "+
				"    V ∩ ⋂{U(j):set(A) | j:num | j ≤ p}", func(
				a *Argument,
				p *Expr[Nat],
				U *Arrow2[Nat, A, Bool],
				V *Expr[Set[A]],
			) {
				pointwise := a.Have(
					"A point lies in every prepended set exactly when it lies in V and in every U(j)",
					"∀x:A. (∀j:num. j ≤ p + 1 ⇒ x ∈ COND(j = 0, V, U(j - 1))) ⇔ x ∈ V ∧ (∀j:num. j ≤ p ⇒ x ∈ U(j))",
					Derive(func(a *Argument) {
						a.FixAs[A]("x")
						a.Iff()
						a.Forward(
							"A point in all prepended opens lies in both parts",
							func(a *Argument, inPrepended Fact) {
								a.Show(
									"Read the zeroth entry and the shifted original entries",
									SplitConj(Case(
										"The point lies in the prepended open",
										Derive(func(a *Argument) {
											a.Show(
												"Use the zeroth entry of the prepended family",
												ByArith(At(inPrepended, a.TermAs[Nat]("0"))))
										})),
										Case(
											"The point lies in all original opens",
											Derive(func(a *Argument) {
												a.FixAs[Nat]("j")
												jInRange := a.Assume()
												nextIndex := a.Have(
													"The successor of j is a positive index within the prepended range",
													"j + 1 ≤ p + 1 ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j",
													ByArith(jInRange))
												a.Show(
													"Use the next prepended index for each original open",
													By(nextIndex, At(inPrepended, a.TermAs[Nat]("j + 1"))))
											}))))
							})
						a.Backward(
							"A point in both parts lies in all prepended opens",
							func(a *Argument, inParts Fact) {
								a.FixAs[Nat]("j")
								jInRange := a.Assume()
								membership := a.Conjuncts(
									inParts,
									"The point is in the prepended open",
									"The point lies in all the original indexed opens")
								previousIndex := a.Have(
									"The preceding index is within the original degree",
									"j - 1 ≤ p",
									ByArith(jInRange))
								a.Cases(a.TermAs[Bool]("j = 0"))
								a.When(
									"The zeroth entry is the prepended open",
									func(a *Argument, jZero Fact) {
										a.Show(
											"Use membership in the prepended open",
											By(jZero, membership[0]))
									})
								a.Otherwise(
									"A positive index comes from the original list",
									func(a *Argument, jPositive Fact) {
										a.Show(
											"Use membership at the preceding index",
											By(jPositive, previousIndex, At(membership[1], a.TermAs[Nat]("j - 1"))))
									})
							})
					}))
				a.Do(Simp(Fwd(set_basic.Extension)))
				x := a.FixAs[A]("x")
				a.Show(
					"Both memberships reduce to the pointwise equivalence",
					By(
						At(pointwise, x),
						At(
							indexedIntersection,
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Fun2[Nat, A, Bool]]("λj:num. COND(j = 0, V, U(j - 1))"),
							x),
						At(indexedIntersection, p, U, x),
						set_basic.InInter))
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
				modulePresheaf, coverInSite, nPositive, lowersDegree, linearInEachDegree, firstFace, laterFaces Fact,
			) {
				cechIsComplex := a.Have(
					"The Čech construction is a cochain complex",
					"cochain_complex(R, «cech»(S))",
					By(
						modulePresheaf,
						coverInSite,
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
				siteCategory := a.Have(
					"The open site is a category",
					"category(open_site(T))",
					By(Normalized, modulePresheaf, site.ModulePresheafSets, site.PresheafCategory))
				cofaceCochain := a.Have(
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
					Derive(func(a *Argument) {
						k := a.FixAs[Nat]("k")
						i := a.FixAs[Nat]("i")
						u := a.FixAs[Fun[openOverlapTuple, D]]("u")
						uCochain := a.Assume()
						a.Show(
							"The coface of a cochain is a cochain of the next degree",
							By(
								uCochain,
								siteCategory,
								coverInSite,
								At(
									cech_complex.SiteCechComplexTerms.Inst(
										TypeBinder.BindA[Set[A]](),
										TypeBinder.BindB[B](),
										TypeBinder.BindD[D](),
										TypeBinder.BindM[inclusion]()),
									R,
									a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
									F,
									res,
									S),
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
									k,
									i,
									u)))
					}))
				alternatingDifferential := a.Have(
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
					Derive(func(a *Argument) {
						k := a.FixAs[Nat]("k")
						u := a.FixAs[Fun[openOverlapTuple, D]]("u")
						uCochain := a.Assume()
						a.Show(
							"The differential of a cochain is the alternating sum of its cofaces",
							By(
								uCochain,
								modulePresheaf,
								coverInSite,
								At(
									cech_complex.CechDifferentialAlternating.Inst(
										TypeBinder.BindA[Set[A]](),
										TypeBinder.BindB[B](),
										TypeBinder.BindD[D](),
										TypeBinder.BindM[inclusion]()),
									R,
									a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
									F,
									res,
									S,
									k,
									u)))
					}))
				exactInSuccessorDegrees := a.Have(
					"The first codegeneracy contracts each successor degree",
					"∀p:num. cochain_exact_at(«cech»(S), p + 1)",
					Derive(func(a *Argument) {
						p := a.FixAs[Nat]("p")
						a.Show(
							"The first codegeneracy contracts the complex, so it is exact in degree p + 1",
							By(
								At(cofaceCochain, a.TermAs[Nat]("p + 1")),
								alternatingDifferential,
								At(lowersDegree, p),
								At(linearInEachDegree, a.TermAs[Nat]("p + 1")),
								At(firstFace, p),
								At(laterFaces, p),
								At(
									cochain_complex.FirstCodegeneracyAcyclic.Read(cechIsComplex),
									a.TermAs[Fun[Nat, Fun[Nat, Fun[Fun[openOverlapTuple, D], Fun[openOverlapTuple, D]]]]]("«face»"),
									a.TermAs[Fun2[Fun[openOverlapTuple, D], openOverlapTuple, D]](
										"H(p)"),
									a.TermAs[Fun2[Fun[openOverlapTuple, D], openOverlapTuple, D]](
										"H(p + 1)"),
									p)))
					}))
				successorDegree := a.Have(
					"The positive degree is the successor of its predecessor",
					"n - 1 + 1 = n",
					ByArith(nPositive))
				a.Show(
					"Degree n is the successor of n - 1, where the complex is exact",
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
				degreeNonnegative := a.Have(
					"The degree is nonnegative",
					"0 ≤ p",
					ByArith())
				a.Do(Simp(Fwd(pairs.Snd)))
				a.Show(
					"The representative source is the intersection of its member sources",
					By(degreeNonnegative, pairs.Snd))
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
				topology, partition, WOpen, WInU, xInW Fact,
			) {
				pointInCoveredOpen := a.Have(
					"The point lies in the covered open",
					"x ∈ U",
					BySets(xInW, WInU))
				partitionLaws := a.Unfolded(partition, OpenPartitionOperatorsDef)
				V, K, localSupport := a.Obtain2As[Set[A], Set[inclusion]](
					"Choose a finite support around the point in the covered open",
					"∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). "+
						"    V ∈ T ∧ x ∈ V ∧ V ⊆ U ∧ «partition support»(V, K)",
					By(pointInCoveredOpen, partitionLaws))
				a.Take(a.TermAs[Set[A]]("V ∩ W"))
				a.Take(K)
				a.Show(
					"V ∩ W is an open neighbourhood of the point inside W, supported by K",
					BySets(
						Normalized,
						topology,
						xInW,
						WOpen,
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
				topology, covers, fInCover, gInCover Fact,
			) {
				a.Show(
					"Prepending a covering member gives an overlap with the intersected source",
					SplitConj(Case(
						"The prepended representative belongs to the overlaps",
						Derive(func(a *Argument) {
							coverArrows := a.Have(
								"The covering arrows lie in the site and have the common target",
								"∀f:morphism_triple(A → bool, bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U",
								Derive(func(a *Argument) {
									a.Do(covers.Simp(Fwd(OpenSiteCoverageDef)))
									a.Show(
										"The coverage condition gives each arrow's membership in the site and its target",
										BySets(covers))
								}))
							prependedDecomposition := a.Have(
								"Canonical representatives decompose overlaps in the next degree",
								"overlap_decomposition(open_site(T), S, p + 1, «reps»(S, p + 1))",
								By(topology, coverArrows, OpenCoverOverlapComponents))
							prependedMembers := a.Have(
								"Each entry of the prepended list lies in the cover",
								"∀j:num. j ≤ p + 1 ⇒ «prepend»(g, f, j) ∈ S",
								Derive(func(a *Argument) {
									a.FixAs[Nat]("j")
									jInRange := a.Assume()
									previousIndex := a.Have(
										"The preceding index is within the original degree",
										"j - 1 ≤ p",
										ByArith(jInRange))
									a.Cases(a.TermAs[Bool]("j = 0"))
									a.When(
										"The zeroth entry is the prepended arrow",
										func(a *Argument, jZero Fact) {
											a.Show(
												"Use membership of the prepended arrow",
												By(jZero, gInCover))
										})
									a.Otherwise(
										"Each positive entry comes from the original list",
										func(a *Argument, jPositive Fact) {
											a.Show(
												"Apply membership at the preceding index",
												By(jPositive, previousIndex, At(fInCover, a.TermAs[Nat]("j - 1"))))
										})
								}))
							isRepresentative := a.Have(
								"The prepended overlap belongs to the representative family",
								"«prep tuple»(p, f, g) ∈ «reps»(S, p + 1)",
								Derive(func(a *Argument) {
									prependedWitness := a.Have(
										"The prepended list witnesses the prepended tuple",
										"∃members:(num → morphism_triple(A → bool, bool)). "+
											"    (∀j:num. j ≤ p + 1 ⇒ members(j) ∈ S) ∧ "+
											"    «prep tuple»(p, f, g) = open_overlap_tuple(p + 1, members)",
										Derive(func(a *Argument) {
											a.Take(a.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)"))
											a.Show(
												"Its entries lie in the cover",
												By(prependedMembers))
										}))
									a.Show(
										"A tuple of covering members is a canonical representative",
										BySets(prependedWitness))
								}))
							prependedOverlapReading := a.Unfolded(prependedDecomposition, cech_complex.OverlapDecompositionDef)
							a.Show(
								"Canonical representatives in the next degree are overlap tuples",
								BySets(Normalized, isRepresentative, prependedOverlapReading))
						})),
						Case(
							"The new overlap source is the intersection with the prepended source",
							Derive(func(a *Argument) {
								prependedSources := a.Have(
									"The member sources of the prepended list prepend the source of g",
									"(λj:num. «prepend»(g, f, j).source) = λj:num. COND(j = 0, g.source, f(j - 1).source)",
									Derive(func(a *Argument) {
										a.Do(Funext())
										a.FixAs[Nat]("j")
										a.FixAs[A]("x")
										a.Cases(a.TermAs[Bool]("j = 0"))
										a.When(
											"The zeroth source is the source of the prepended arrow",
											func(a *Argument, jZero Fact) {
												a.Show(
													"Read the zeroth source",
													By(jZero))
											})
										a.Otherwise(
											"A positive index selects an original member source",
											func(a *Argument, jPositive Fact) {
												a.Show(
													"Read the source at the preceding index",
													By(jPositive))
											})
									}))
								a.Show(
									"The source of the prepended tuple is g.source meeting the original source",
									By(
										prependedSources,
										At(
											ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
											T,
											a.TermAs[Nat]("p + 1"),
											a.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
										At(ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()), T, p, f),
										At(
											ctx.AtTypeVars(prependIntersection, TypeBinder.BindA[A]()),
											p,
											a.TermAs[Fun2[Nat, A, Bool]]("λj:num. f(j).source"),
											a.TermAs[Set[A]]("g.source"))))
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
						Derive(func(a *Argument) {
							a.Do(Funext())
							a.FixAs[Nat]("j")
							shiftArithmetic := a.Have(
								"No index lies below zero, and j + 1 is a positive index with predecessor j",
								"¬(j < 0) ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j",
								ByArith())
							a.Show(
								"The successor shift and its inverse cancel",
								By(shiftArithmetic))
						})),
						Case(
							"Deleting later leaves the prepended member and omits the original coordinate",
							Derive(func(a *Argument) {
								a.Do(Funext())
								a.FixAs[Nat]("j")
								a.Cases(a.TermAs[Bool]("j = 0"))
								a.When(
									"The zeroth entry remains the prepended member",
									func(a *Argument, jZero Fact) {
										zeroBefore := a.Have(
											"Zero lies before the deleted index",
											"j < i + 1",
											ByArith(jZero))
										a.Show(
											"The deletion index lies after zero",
											By(zeroBefore, jZero))
									})
								a.Otherwise(
									"A positive entry is the original entry at the shifted index",
									func(a *Argument, jPositive Fact) {
										a.Cases(a.TermAs[Bool]("j < i + 1"))
										a.When(
											"Before the omitted entry deletion keeps the index",
											func(a *Argument, jBefore Fact) {
												precedingBefore := a.Have(
													"The preceding index lies before the deleted one",
													"j - 1 < i",
													ByArith(jPositive, jBefore))
												a.Show(
													"The corresponding original index lies before the omitted entry",
													By(jPositive, jBefore, precedingBefore))
											})
										a.Otherwise(
											"At and after the omitted entry deletion shifts the index",
											func(a *Argument, jNotBefore Fact) {
												shiftsCancel := a.Have(
													"The preceding index does not lie before the deleted one, and the shifts cancel",
													"¬(j - 1 < i) ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j ∧ j - 1 + 1 = j",
													ByArith(jPositive, jNotBefore))
												a.Show(
													"The two shifts select the same original entry",
													By(jPositive, jNotBefore, shiftsCancel))
											})
									})
							}))))
			})

			deletionIsPullback := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). ∀k j:num. ∀q:(num → morphism_triple(A → bool, bool)).",
				Hypotheses: []string{
					"is_topology(T)",
				},
				Conclusion: "overlap_delete(open_overlap_tuple(k + 1, q), j) = " +
					"overlap_pull(open_site(T), " +
					"    open_overlap_tuple(k, λi:num. «skip»(q, j, i)), " +
					"    «incl»(⋂{q(i).source:set(A) | i:num | i ≤ k + 1}, " +
					"        ⋂{«skip»(q, j, i).source:set(A) | i:num | i ≤ k}))",
			}, func(
				a *Argument,
				T *Expr[Set[Set[A]]],
				k, j *Expr[Nat],
				q *Arrow[Nat, inclusion],
				topology Fact,
			) {
				a.Show(
					"Open covers delete a member by pulling back along the inclusion of sources",
					By(topology, At(OpenCoverOverlapComponents, T)))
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
				topology topological_space.IsTopologyFact[on.T],
			) {
				a.Show(
					"Deletion after prepending is pullback from the appropriate representative",
					SplitConj(Case(
						"The first face pulls back the original representative",
						Derive(func(a *Argument) {
							deleteFirstMembers := a.Have(
								"Deleting the first entry returns the original list",
								"(λj:num. «prepend»(g, f, COND(j < 0, j, j + 1))) = f",
								By(At(ctx.AtTypeVars(skipAfterPrepend, TypeBinder.BindA[A]()), f, g, a.TermAs[Nat]("0"))))
							a.Show(
								"Deleting index 0 of the prepended list pulls back to the original representative",
								By(
									deleteFirstMembers,
									topology,
									At(
										deletionIsPullback,
										T,
										p,
										a.TermAs[Nat]("0"),
										a.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
									At(
										ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
										T,
										a.TermAs[Nat]("p + 1"),
										a.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
									At(ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()), T, p, f)))
						})),
						Case(
							"A later face pulls back the prepended representative of the retained list",
							Derive(func(a *Argument) {
								deleteLaterMembers := a.Have(
									"Deleting a later entry keeps the prepended member and skips one original entry",
									"(λj:num. «prepend»(g, f, COND(j < i + 1, j, j + 1))) = "+
										"λj:num. COND(j = 0, g, «skip»(f, i, j - 1))",
									By(At(ctx.AtTypeVars(skipAfterPrepend, TypeBinder.BindA[A]()), f, g, i)))
								a.Show(
									"Deleting index i + 1 of the prepended list pulls back to the prepended retained list",
									By(
										deleteLaterMembers,
										topology,
										At(
											deletionIsPullback,
											T,
											a.TermAs[Nat]("p + 1"),
											a.TermAs[Nat]("i + 1"),
											a.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
										At(
											ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
											T,
											a.TermAs[Nat]("p + 1 + 1"),
											a.TermAs[Fun[Nat, inclusion]]("λj:num. «prepend»(g, f, j)")),
										At(
											ctx.AtTypeVars(canonicalSource, TypeBinder.BindA[A]()),
											T,
											a.TermAs[Nat]("p + 1"),
											a.TermAs[Fun[Nat, inclusion]]("λj:num. COND(j = 0, g, «skip»(f, i, j - 1))"))))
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
				topology, sheaf, covers, partition, WOpen, WInU, vSections Fact,
			) {
				carrierSheaf := a.Have(
					"The section carriers and restrictions form a sheaf of sets",
					"sheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(topology, sheaf, site.ModuleSheafSets, OpenSiteSheaf))
				carrierPresheaf := a.Have(
					"The section carriers and restrictions form a presheaf of sets",
					"presheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(carrierSheaf, presheaf.SheafPresheaf))
				coverage := a.Simplified(covers, Fwd(OpenSiteCoverageDef))
				memberSourcesOpen := a.Have(
					"Every source of a covering member is open",
					"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ g.source ∈ T",
					BySets(Normalized, coverage))
				intersectionsOpen := a.Have(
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
					Derive(func(a *Argument) {
						V := a.FixAs[Set[A]]("V")
						g := a.FixAs[inclusion]("g")
						subopenAndMember := a.Assume()
						nestedIntersections := a.Have(
							"Both intersections with the member source are open, and nested",
							"V ∩ g.source ∈ T ∧ W ∩ g.source ∈ T ∧ V ∩ g.source ⊆ W ∩ g.source",
							BySets(
								Normalized,
								subopenAndMember,
								topology,
								WOpen,
								At(memberSourcesOpen, g),
								At(topological_space.InterOpen.Inst[A](), T, V, a.TermAs[Set[A]]("g.source")),
								At(topological_space.InterOpen.Inst[A](), T, W, a.TermAs[Set[A]]("g.source"))))
						a.Show(
							"The restricted input is a section over V ∩ g.source",
							By(
								nestedIntersections,
								subopenAndMember,
								At(vSections, g),
								At(
									presheaf.RestrictIn.Read(carrierPresheaf),
									a.TermAs[Set[A]]("W ∩ g.source"),
									a.TermAs[Set[A]]("V ∩ g.source"),
									a.TermAs[D]("v(g)"))))
					}))
				partitionLaws := a.Unfolded(partition, OpenPartitionOperatorsDef)
				operatorLaws := a.Conjuncts(
					partitionLaws,
					"Each partition operator is linear",
					"Partition operators commute with restriction",
					"Each point has a finite partition support",
					"The weighted restrictions sum to the original section")
				summandInCarrier := a.Have(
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
					Derive(func(a *Argument) {
						V := a.FixAs[Set[A]]("V")
						g := a.FixAs[inclusion]("g")
						subopenAndMember := a.Assume()
						VInU := a.Have(
							"V lies in the covered open",
							"V ⊆ U",
							BySets(WInU, subopenAndMember))
						a.Show(
							"The weighted summand is a section over V",
							By(
								subopenAndMember,
								VInU,
								At(intersectionsOpen, V, g),
								At(operatorLaws[0], g, V),
								module_homomorphism.HomIn))
					}))
				summandNatural := a.Have(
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
					Derive(func(a *Argument) {
						V := a.FixAs[Set[A]]("V")
						Z := a.FixAs[Set[A]]("Z")
						g := a.FixAs[inclusion]("g")
						nestedAndMember := a.Assume()
						containments := a.Have(
							"V lies in U, Z lies in W, and Z ∩ g.source lies in V ∩ g.source",
							"V ⊆ U ∧ Z ⊆ W ∧ Z ∩ g.source ⊆ V ∩ g.source",
							BySets(WInU, nestedAndMember))
						composeRestrictions := a.Have(
							"The two successive restrictions equal restriction along the composite inclusion",
							"res(«incl»(Z ∩ g.source, V ∩ g.source), res(«incl»(V ∩ g.source, W ∩ g.source), v(g))) = "+
								"res(«incl»(Z ∩ g.source, W ∩ g.source), v(g))",
							By(
								nestedAndMember,
								containments,
								At(intersectionsOpen, V, g),
								At(intersectionsOpen, Z, g),
								At(vSections, g),
								At(
									presheaf.RestrictTwice.Read(carrierPresheaf),
									a.TermAs[Set[A]]("W ∩ g.source"),
									a.TermAs[Set[A]]("V ∩ g.source"),
									a.TermAs[Set[A]]("Z ∩ g.source"),
									a.TermAs[D]("v(g)"))))
						a.Show(
							"Partition operators commute with restriction",
							By(
								nestedAndMember,
								containments,
								composeRestrictions,
								At(intersectionsOpen, V, g),
								At(operatorLaws[1], g, V, Z, a.TermAs[D]("res(«incl»(V ∩ g.source, W ∩ g.source), v(g))"))))
					}))
				supportControlsSummands := a.Have(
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
					Derive(func(a *Argument) {
						a.FixAs[Set[A]]("V")
						a.FixAs[Set[inclusion]]("K")
						supported := a.Assume()
						a.Show(
							"The finiteness and vanishing of the support carry over to the weighted summands",
							SplitConj(Case(
								"The support is a finite subset of the cover",
								By(supported)),
								Case(
									"Outside the support the weighted summand vanishes",
									Derive(func(a *Argument) {
										Z := a.FixAs[Set[A]]("Z")
										g := a.FixAs[inclusion]("g")
										outsideSupport := a.Assume()
										ZInW := a.Have(
											"Z lies in W",
											"Z ⊆ W",
											BySets(outsideSupport, supported))
										a.Show(
											"Apply the vanishing law to the restricted input section",
											By(outsideSupport, supported, ZInW, At(intersectionsOpen, Z, g)))
									}))))
					}))
				partitionSupportsNearPoints := a.Have(
					"Choose a finite partition support near each point of the overlap",
					Statement{
						Binders: "∀x:A.",
						Hypotheses: []string{
							"x ∈ W",
						},
						Conclusion: "∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). " +
							"    V ∈ T ∧ x ∈ V ∧ V ⊆ W ∧ «partition support»(V, K)",
					},
					Derive(func(a *Argument) {
						x := a.FixAs[A]("x")
						xInW := a.Assume()
						a.Show(
							"The partition operators have a finite support near the point",
							By(topology, partition, WOpen, WInU, xInW, At(partitionSupports, R, T, F, res, U, S, e, W, x)))
					}))
				summandsLocallyFinite := a.Have(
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
					Derive(func(a *Argument) {
						x := a.FixAs[A]("x")
						xInW := a.Assume()
						V, K, localSupport := a.Obtain2As[Set[A], Set[inclusion]](
							"Choose a finite partition support near the point",
							"∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). "+
								"    V ∈ T ∧ x ∈ V ∧ V ⊆ W ∧ «partition support»(V, K)",
							By(xInW, At(partitionSupportsNearPoints, x)))
						a.Take(V)
						a.Take(K)
						a.Show(
							"Choose an open neighborhood and a finite support for the local sum",
							By(localSupport, At(supportControlsSummands, V, K)))
					}))
				s, sumSection := a.ObtainAs[D](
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
						topology,
						sheaf,
						WOpen,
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
							a.TermAs[Fun2[Set[A], inclusion, D]]("«cut section»"))))
				sumData := a.Conjuncts(
					sumSection,
					"The glued sum is a section on the overlap",
					"The sum restricts to the specified local finite sums")
				partitionSumsOnSubopens := a.Have(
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
					Derive(func(a *Argument) {
						V := a.FixAs[Set[A]]("V")
						K := a.FixAs[Set[inclusion]]("K")
						supported := a.Assume()
						a.Show(
							"The glued section restricts to the partition sum over a supported open",
							By(supported, At(supportControlsSummands, V, K), At(sumData[1], V, K)))
					}))
				a.Take(s)
				a.Show(
					"The glued section has the stated partition sums",
					By(sumData[0], partitionSumsOnSubopens))
			})

			canonicalCoordinates := ctx.Lemma(Statement{
				Binders: "∀p j:num. ∀f:(num → morphism_triple(A → bool, bool)).",
				Hypotheses: []string{
					"j ≤ p",
				},
				Conclusion: "«members of tuple»(open_overlap_tuple(p, f), j) = f(j)",
			}, func(a *Argument, p, j *Expr[Nat], f *Arrow[Nat, inclusion], jInRange Fact) {
				a.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.Snd)))
				a.Show(
					"Canonical representatives record their bounded member list",
					By(jInRange, pairs.Fst))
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
					func(a *Argument, sameTuple Fact) {
						j := a.FixAs[Nat]("j")
						jInRange := a.Assume()
						a.Show(
							"Read the bounded member from both tuples",
							By(
								jInRange,
								sameTuple,
								At(ctx.AtTypeVars(canonicalCoordinates, TypeBinder.BindA[A]()), p, j, f),
								At(ctx.AtTypeVars(canonicalCoordinates, TypeBinder.BindA[A]()), p, j, g)))
					})
				a.Backward(
					"Equal bounded member lists give the same tuple",
					func(a *Argument, sameMembers Fact) {
						bounded := a.TermAs[Set[Nat]]("{k:num | k ≤ p}")
						firstSources := a.TermAs[Fun[Nat, Set[A]]]("λk:num. f(k).source")
						secondSources := a.TermAs[Fun[Nat, Set[A]]]("λk:num. g(k).source")
						sourcesAgree := a.Have(
							"Equal covering members have equal sources",
							"∀k:num. k ∈ {i:num | i ≤ p} ⇒ f(k).source = g(k).source",
							Derive(func(a *Argument) {
								k := a.FixAs[Nat]("k")
								kBounded := a.Assume()
								a.Show(
									"Use the member equality at the retained index",
									BySets(kBounded, sameMembers.At(k)))
							}))
						sourceImagesAgree := a.Have(
							"The images of the bounded index set coincide",
							"image(λk:num. f(k).source, {k:num | k ≤ p}) = image(λk:num. g(k).source, {k:num | k ≤ p})",
							By(sourcesAgree, set_image.ImageCongruence.At(firstSources, secondSources, bounded)))
						sameSources := a.Have(
							"The two representatives have the same family of member sources",
							"{f(k).source:set(A) | k:num | k ≤ p} = {g(k).source:set(A) | k:num | k ≤ p}",
							BySets(sourceImagesAgree))
						a.Do(Simp(Fwd(OpenOverlapTupleDef), Fwd(pairs.PairEq)))
						a.Do(Funext())
						a.Show(
							"The two tuples have the same degree and the same coordinates",
							SplitConj(Case(
								"The degrees are equal",
								Refl()),
								Case(
									"The coordinate functions are equal",
									Derive(func(a *Argument) {
										j := a.FixAs[Nat]("j")
										a.Cases(a.TermAs[Bool]("j ≤ p"))
										a.When(
											"Within the degree the members and their legs agree",
											func(a *Argument, jInRange Fact) {
												a.Show(
													"Use the common family of sources and the equal members",
													By(jInRange, At(sameMembers, j), sameSources))
											})
										a.Otherwise(
											"Above the degree both tuples use the junk coordinate",
											func(a *Argument, jOutOfRange Fact) {
												a.Show(
													"Use the out-of-range coordinate of each tuple",
													By(jOutOfRange))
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
				sameTuple Fact,
			) {
				sameMembers := a.Have(
					"The original representatives agree on bounded members",
					"∀j:num. j ≤ p ⇒ f(j) = h(j)",
					By(sameTuple, At(ctx.AtTypeVars(representativesAgree, TypeBinder.BindA[A]()), p, f, h)))
				samePrependedMembers := a.Have(
					"The prepended representatives agree on bounded members",
					"∀j:num. j ≤ p + 1 ⇒ «prepend»(g, f, j) = «prepend»(g, h, j)",
					Derive(func(a *Argument) {
						a.FixAs[Nat]("j")
						jInRange := a.Assume()
						a.Cases(a.TermAs[Bool]("j = 0"))
						a.When(
							"The two prepended lists have the same first member",
							func(a *Argument, jZero Fact) {
								a.Show(
									"Both zeroth entries are the prepended member",
									By(jZero))
							})
						a.Otherwise(
							"Positive entries agree by the original list equality",
							func(a *Argument, jPositive Fact) {
								previousIndex := a.Have(
									"The preceding index is within the original degree",
									"j - 1 ≤ p",
									ByArith(jInRange))
								a.Show(
									"Apply equality at the preceding index",
									By(jPositive, previousIndex, At(sameMembers, a.TermAs[Nat]("j - 1"))))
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

			sourceWithinCover := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). " +
					"∀U:set(A). " +
					"∀S:set(morphism_triple(A → bool, bool)). " +
					"∀p:num. " +
					"∀c:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
				Hypotheses: []string{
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
				covers, cOverlap Fact,
			) {
				coverage := a.Simplified(covers, Fwd(OpenSiteCoverageDef))
				coverArrows := a.Have(
					"Each covering arrow belongs to the site and targets the covered open",
					"∀f:morphism_triple(A → bool, bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U",
					BySets(coverage))
				zerothIndexInRange := a.Have(
					"The zeroth index lies within the degree",
					"0 ≤ p",
					ByArith())
				zerothLeg := a.Have(
					"The zeroth coordinate supplies a covering member and its leg",
					"«members of tuple»(c, 0) ∈ S ∧ "+
						"snd(snd(c, 0)) ∈ open_site(T).morphisms ∧ "+
						"open_site(T).target(snd(snd(c, 0))) = open_site(T).source(«members of tuple»(c, 0))",
					Derive(func(a *Argument) {
						legs := a.Simplified(cOverlap, Fwd(cech_complex.InOverlapTuples))
						overlapLegs := a.Conjuncts(
							legs,
							"The first coordinate is the degree",
							"Each bounded member lies in the cover",
							"Each bounded leg is a site morphism",
							"Each leg targets the source of its member",
							"Each leg begins at the common overlap source",
							"Each composite leg is the inclusion into the covered open",
							"Coordinates above the degree are junk")
						a.Show(
							"The zeroth member lies in the cover, with a site leg into its source",
							By(
								zerothIndexInRange,
								At(overlapLegs[1], a.TermAs[Nat]("0")),
								At(overlapLegs[2], a.TermAs[Nat]("0")),
								At(overlapLegs[3], a.TermAs[Nat]("0")),
								At(OpenSiteParts.Inst[A](), T)))
					}))
				legSource := a.Have(
					"The zeroth leg has the overlap source",
					"snd(snd(c, 0)).source ∈ T ∧ "+
						"snd(snd(c, 0)).source ⊆ «members of tuple»(c, 0).source ∧ "+
						"«members of tuple»(c, 0).source ⊆ U ∧ "+
						"«source»(c) = snd(snd(c, 0)).source",
					By(
						Normalized,
						zerothLeg,
						At(coverArrows, a.TermAs[inclusion]("«members of tuple»(c, 0)")),
						At(OpenSiteParts.Inst[A](), T),
						At(
							cech_complex.OverlapSourceDef.Inst(
								TypeBinder.BindA[Set[A]](), TypeBinder.BindM[inclusion]()),
							a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							c)))
				a.Show(
					"The representative source is an open inside the covered open",
					BySets(legSource))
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
				topology, covers Fact,
			) {
				coverage := a.Simplified(covers, Fwd(OpenSiteCoverageDef))
				coverArrows := a.Have(
					"Each covering arrow is an arrow of the open site into U",
					"∀f:morphism_triple(A → bool, bool). f ∈ S ⇒ f ∈ open_site(T).morphisms ∧ f.target = U",
					BySets(coverage))
				a.Show(
					"The covering arrows provide the required overlap decompositions",
					SplitConj(Case(
						"Every arrow of the cover is an arrow of the open site",
						BySets(coverArrows)),
						Case(
							"Canonical representatives decompose the overlaps in every degree",
							By(topology, coverArrows, OpenCoverOverlapComponents))))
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
				cRep Fact,
			) {
				f, representativeMembers := a.ObtainAs[Fun[Nat, inclusion]](
					"Read the list of covering members that defines the representative",
					"∃f:(num → morphism_triple(A → bool, bool)). "+
						"    c = open_overlap_tuple(p, f) ∧ (∀j:num. j ≤ p ⇒ f(j) ∈ S)",
					BySets(cRep))
				definingList := a.Conjuncts(
					representativeMembers,
					"The chosen list gives the representative",
					"Its bounded members lie in the covering family")
				membersAgree := a.Have(
					"The representative coordinates recover the chosen member list",
					"∀j:num. j ≤ p ⇒ «members of tuple»(c, j) = f(j) ∧ «members of tuple»(c, j) ∈ S",
					Derive(func(a *Argument) {
						j := a.FixAs[Nat]("j")
						jInRange := a.Assume()
						a.Show(
							"The j-th member is read off the defining list",
							By(
								Normalized,
								jInRange,
								definingList[0],
								At(definingList[1], j),
								At(ctx.AtTypeVars(canonicalCoordinates, TypeBinder.BindA[A]()), p, j, f)))
					}))
				a.Show(
					"Recover a representative from its own member coordinates",
					By(
						membersAgree,
						definingList[0],
						At(
							ctx.AtTypeVars(representativesAgree, TypeBinder.BindA[A]()),
							p,
							a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
							f)))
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
				topology, sheaf, covers, partition, uCochain Fact,
			) {
				sitePresheaf := a.Have(
					"The section carriers form a presheaf on the site",
					"site_presheaf(open_site(T), λV:set(A). F(V).carrier, res)",
					By(sheaf, site.ModuleSheafPresheaf, site.ModulePresheafSets))
				decomposition := a.Conjuncts(
					GroupPremises(
						topology, covers, At(ctx.AtTypeVars(coverDecompositions, TypeBinder.BindA[A]()), T, U, S)),
					"The covering arrows lie in the open site",
					"Each degree admits canonical overlap representatives")
				overlapDecomposition := a.Have(
					"Canonical representatives decompose the overlaps in this degree",
					"overlap_decomposition(open_site(T), S, p, «reps»(S, p))",
					By(At(decomposition[1], p)))
				coordinateExists := a.Have(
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
					Derive(func(a *Argument) {
						c := a.FixAs[openOverlapTuple]("c")
						representative := a.Assume()
						overlapReading := a.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef)
						tupleInOverlap := a.Have(
							"This representative is an overlap tuple",
							"c ∈ overlap_tuples(open_site(T), S, p)",
							BySets(representative, overlapReading))
						sourceData := a.Have(
							"Its source is open and lies in the covered open",
							"«source»(c) ∈ T ∧ «source»(c) ⊆ U",
							By(
								covers,
								tupleInOverlap,
								At(ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()), T, U, S, p, c)))
						recoverRepresentative := a.Have(
							"The representative is rebuilt from its own members, which lie in the cover",
							"open_overlap_tuple(p, λj:num. «members of tuple»(c, j)) = c ∧ "+
								"(∀j:num. j ≤ p ⇒ «members of tuple»(c, j) ∈ S)",
							By(representative, At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, p, c)))
						weightedInputs := a.Have(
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
							Derive(func(a *Argument) {
								g := a.FixAs[inclusion]("g")
								gInCover := a.Assume()
								prependedTuple := a.Have(
									"Prepending g gives an overlap tuple over the intersected source",
									"open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))) ∈ "+
										"overlap_tuples(open_site(T), S, p + 1) ∧ "+
										"overlap_source(open_site(T), "+
										"    open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = "+
										"g.source ∩ overlap_source(open_site(T), c)",
									By(
										topology,
										covers,
										gInCover,
										recoverRepresentative,
										At(
											ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
											T,
											U,
											S,
											p,
											a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
											g)))
								a.Show(
									"A cochain takes a section over the source of each overlap tuple",
									By(
										uCochain,
										prependedTuple,
										At(
											cech_complex.InSiteCechTerms.Inst(
												TypeBinder.BindA[Set[A]](),
												TypeBinder.BindB[B](),
												TypeBinder.BindD[D](),
												TypeBinder.BindM[inclusion]()),
											a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
											F,
											res,
											S,
											a.TermAs[Nat]("p + 1"),
											u),
										At(
											set_algebra.InterComm.Inst[A](),
											a.TermAs[Set[A]]("g.source"),
											a.TermAs[Set[A]]("«source»(c)"))))
							}))
						a.Show(
							"The partition operators glue the weighted inputs to a section",
							By(
								topology,
								sheaf,
								covers,
								partition,
								sourceData,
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
									a.TermAs[Set[A]]("«source»(c)"),
									a.TermAs[Fun[inclusion, D]](
										"λg:morphism_triple(A → bool, bool). "+
											"    u(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))"))))
					}))
				chosenCoordinate := a.Have(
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
					Derive(func(a *Argument) {
						c := a.FixAs[openOverlapTuple]("c")
						representative := a.Assume()
						chosenInstance := a.Have(
							"A weighted section exists over the source of the representative",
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
						a.Show(
							"The choice picks a section with the weighted formula",
							By(chosenInstance))
					}))
				coordinateInCarrier := a.Have(
					"Each chosen value is a section on the representative source",
					Statement{
						Binders: "∀c:prod(num, " +
							"        num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))).",
						Hypotheses: []string{
							"c ∈ «reps»(S, p)",
						},
						Conclusion: "«coordinate choice»(p, u, c) ∈ F(«source»(c)).carrier",
					},
					Derive(func(a *Argument) {
						c := a.FixAs[openOverlapTuple]("c")
						representative := a.Assume()
						a.Show(
							"The chosen value is a section over the representative source",
							By(representative, At(chosenCoordinate, c)))
					}))
				w, extendedCochain := a.ObtainAs[Fun[openOverlapTuple, D]](
					"Extend these representative values to a cochain",
					"∃w:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
						"        D). "+
						"    w ∈ «cochains»(p) ∧ "+
						"    (∀c:prod(num, "+
						"            num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"        c ∈ «reps»(S, p) ⇒ w(c) = «coordinate choice»(p, u, c))",
					By(
						sitePresheaf,
						decomposition[0],
						overlapDecomposition,
						coordinateInCarrier,
						At(
							cech_complex.CechExtendComponentValues.Inst(
								TypeBinder.BindA[Set[A]](),
								TypeBinder.BindB[B](),
								TypeBinder.BindD[D](),
								TypeBinder.BindM[inclusion]()),
							a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
							F,
							res,
							S,
							p,
							a.TermAs[Set[openOverlapTuple]](
								"«reps»(S, p)"),
							a.TermAs[Fun[openOverlapTuple, D]](
								"λc:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"    «coordinate choice»(p, u, c)"))))
				extension := a.Conjuncts(
					extendedCochain,
					"The extended function is a cochain",
					"Its representative values are the chosen sections")
				a.Take(w)
				a.Show(
					"The extension is a cochain with the weighted values at the representatives",
					SplitConj(Case(
						"The extended function is a cochain",
						By(extension[0])),
						Case(
							"At each representative the extension has the weighted formula",
							Derive(func(a *Argument) {
								c := a.FixAs[openOverlapTuple]("c")
								representative := a.Assume()
								a.Show(
									"The extension takes the chosen value, which has the weighted formula",
									By(Normalized, representative, At(extension[1], c), At(chosenCoordinate, c)))
							}))))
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
				topology, sheaf, partition, WOpen, WInU, sSection, tSection, agreeLocally Fact,
			) {
				carrierSheaf := a.Have(
					"The section carriers form a sheaf of sets",
					"sheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(topology, sheaf, site.ModuleSheafSets, OpenSiteSheaf))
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
					Derive(func(a *Argument) {
						x := a.FixAs[A]("x")
						xInW := a.Assume()
						V, K, localSupport := a.Obtain2As[Set[A], Set[inclusion]](
							"Choose a finite partition support near this point",
							"∃V:set(A). ∃K:set(morphism_triple(A → bool, bool)). "+
								"    V ∈ T ∧ x ∈ V ∧ V ⊆ W ∧ «partition support»(V, K)",
							By(topology, partition, WOpen, WInU, xInW, At(partitionSupports, R, T, F, res, U, S, e, W, x)))
						sameLocalSum := a.Have(
							"Both restrictions use the same finite partition sum",
							"res(«incl»(V, W), s) = res(«incl»(V, W), t)",
							By(localSupport, At(agreeLocally, V, K)))
						neighborhood := a.Have(
							"The supporting open is a neighborhood inside the overlap",
							"V ∈ T ∧ x ∈ V ∧ V ⊆ W",
							By(localSupport))
						a.Show(
							"The sections have the same germ at the point",
							By(
								neighborhood,
								WOpen,
								sSection,
								tSection,
								sameLocalSum,
								At(presheaf.GermRestrict.Read(carrierPresheaf), x, W, V, s),
								At(presheaf.GermRestrict.Read(carrierPresheaf), x, W, V, t)))
					}))
				a.Show(
					"Equal germs determine the same section",
					By(
						WOpen,
						sSection,
						tSection,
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
				topology, sheaf, covers, partition Fact,
			) {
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
				topology, sheaf, covers, partition, WOpen, WInU, sSection, tSection, sPartitionSums, vRestricts Fact,
			) {
				carrierPresheaf := a.Have(
					"The section carriers form a presheaf of sets",
					"presheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(topology, sheaf, site.ModuleSheafPresheaf, site.ModulePresheafSets, OpenSitePresheaf))
				coverage := a.Simplified(covers, Fwd(OpenSiteCoverageDef))
				memberSourcesOpen := a.Have(
					"Every covering arrow has open source",
					"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ g.source ∈ T",
					BySets(Normalized, coverage))
				partitionLaws := a.Unfolded(partition, OpenPartitionOperatorsDef)
				operatorLaws := a.Conjuncts(
					partitionLaws,
					"Each partition operator is linear",
					"Partition operators commute with restriction",
					"Each point has a finite partition support",
					"The weighted restrictions sum to the original section")
				sameLocalSums := a.Have(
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
					Derive(func(a *Argument) {
						V := a.FixAs[Set[A]]("V")
						K := a.FixAs[Set[inclusion]]("K")
						supported := a.Assume()
						supportData := a.Have(
							"The supported open lies within the overlap and its indices belong to the cover",
							"V ∈ T ∧ V ⊆ W ∧ K ⊆ S",
							By(supported))
						sameSummands := a.Have(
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
							Derive(func(a *Argument) {
								g := a.FixAs[inclusion]("g")
								gInK := a.Assume()
								memberInCover := a.Have(
									"The summand index belongs to the cover",
									"g ∈ S",
									BySets(gInK, supportData))
								nestedIntersections := a.Have(
									"The intersections with this member are nested opens",
									"V ∩ g.source ∈ T ∧ "+
										"W ∩ g.source ∈ T ∧ "+
										"V ∩ g.source ⊆ V ∧ "+
										"V ∩ g.source ⊆ W ∩ g.source ∧ "+
										"W ∩ g.source ⊆ W",
									BySets(
										Normalized,
										topology,
										memberInCover,
										At(memberSourcesOpen, g),
										WOpen,
										supportData,
										At(topological_space.InterOpen.Inst[A](), T, V, a.TermAs[Set[A]]("g.source")),
										At(topological_space.InterOpen.Inst[A](), T, W, a.TermAs[Set[A]]("g.source"))))
								a.Show(
									"The summand is the partition operator applied to the restriction of t",
									By(
										nestedIntersections,
										WOpen,
										memberInCover,
										tSection,
										supportData,
										At(vRestricts, g),
										At(
											presheaf.RestrictTwice.Read(carrierPresheaf),
											W,
											a.TermAs[Set[A]]("W ∩ g.source"),
											a.TermAs[Set[A]]("V ∩ g.source"),
											t),
										At(presheaf.RestrictTwice.Read(carrierPresheaf), W, V, a.TermAs[Set[A]]("V ∩ g.source"), t)))
							}))
						restrictionIsSection := a.Have(
							"The restricted section lies in the smaller carrier",
							"res(«incl»(V, W), t) ∈ F(V).carrier",
							By(supportData, WOpen, tSection, At(presheaf.RestrictIn.Read(carrierPresheaf), W, V, t)))
						localOpenWithinCover := a.Have(
							"The supported open lies in the covered open",
							"V ⊆ U",
							BySets(supportData, WInU))
						a.Show(
							"Both restrictions equal the partition sum over K",
							By(
								supported,
								localOpenWithinCover,
								restrictionIsSection,
								sameSummands,
								At(sPartitionSums, V, K),
								At(operatorLaws[3], V, K, a.TermAs[D]("res(«incl»(V, W), t)")),
								At(
									finite_sum.ModuleSumCongruence.Inst(
										TypeBinder.BindB[D](), TypeBinder.BindD[inclusion]()),
									a.TermAs[Op[D]]("F(V).add"),
									a.TermAs[D]("F(V).zero"),
									K,
									a.TermAs[Fun[inclusion, D]](
										"λg:morphism_triple(A → bool, bool). «weighted summand»(W, V, v, g)"),
									a.TermAs[Fun[inclusion, D]](
										"λg:morphism_triple(A → bool, bool). "+
											"    e(g, V, res(«incl»(V ∩ g.source, V), res(«incl»(V, W), t)))"))))
					}))
				a.Show(
					"The partition sum reproduces a section",
					By(
						topology,
						sheaf,
						partition,
						WOpen,
						WInU,
						sSection,
						tSection,
						sameLocalSums,
						At(sectionsAgreeOnSupportedOpens, R, T, F, res, U, S, e, W, s, t)))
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
				topology, sheaf, covers, partition, HFormula, uCochain Fact,
			) {
				decomposition := a.Conjuncts(
					GroupPremises(
						topology, covers, At(ctx.AtTypeVars(coverDecompositions, TypeBinder.BindA[A]()), T, U, S)),
					"The covering arrows lie in the open site",
					"Each degree admits canonical overlap representatives")
				siteCategory := a.Have(
					"The open site is a category",
					"category(open_site(T))",
					By(topology, OpenSiteCoverage, site.CoverageCategory))
				firstCofaceCochain := a.Have(
					"The first coface is a cochain in the higher degree",
					"(λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    «face»(p + 1, 0, u, t)) ∈ "+
						"«cochains»(p + 1 + 1)",
					By(
						siteCategory,
						decomposition[0],
						uCochain,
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
				contraction := a.Conjuncts(
					GroupPremises(
						firstCofaceCochain,
						At(
							HFormula,
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Fun[openOverlapTuple, D]](
								"λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"    «face»(p + 1, 0, u, t)"))),
					"Contraction of the first coface gives a cochain",
					"Its representative values are given by the partition formula")
				overlapDecomposition := a.Have(
					"Canonical representatives decompose overlaps in this degree",
					"overlap_decomposition(open_site(T), S, p + 1, «reps»(S, p + 1))",
					By(At(decomposition[1], a.TermAs[Nat]("p + 1"))))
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
					Derive(func(a *Argument) {
						c := a.FixAs[openOverlapTuple]("c")
						representative := a.Assume()
						overlapReading := a.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef)
						tupleInOverlap := a.Have(
							"The representative is an overlap tuple in this degree",
							"c ∈ overlap_tuples(open_site(T), S, p + 1)",
							BySets(Normalized, representative, overlapReading))
						recovered := a.Conjuncts(
							GroupPremises(
								representative,
								At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, a.TermAs[Nat]("p + 1"), c)),
							"Its member coordinates rebuild the original representative",
							"Every bounded member lies in the covering family")
						sourceData := a.Have(
							"The representative source is open and lies in the covered open",
							"«source»(c) ∈ T ∧ «source»(c) ⊆ U",
							By(
								covers,
								tupleInOverlap,
								At(ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()), T, U, S, a.TermAs[Nat]("p + 1"), c)))
						coordinateIsSection := a.Have(
							"The cochain value is a section on the representative source",
							"u(c) ∈ F(«source»(c)).carrier",
							By(
								uCochain,
								tupleInOverlap,
								At(
									cech_complex.InSiteCechTerms.Inst(
										TypeBinder.BindA[Set[A]](),
										TypeBinder.BindB[B](),
										TypeBinder.BindD[D](),
										TypeBinder.BindM[inclusion]()),
									a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
									F,
									res,
									S,
									a.TermAs[Nat]("p + 1"),
									u)))
						contractionFormula := a.Have(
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
							By(representative, At(contraction[1], c)))
						firstFaceInputs := a.Have(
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
							Derive(func(a *Argument) {
								g := a.FixAs[inclusion]("g")
								gInCover := a.Assume()
								prependedTupleData := a.Have(
									"The prepended tuple is an overlap with the intersected source",
									"open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))) ∈ "+
										"overlap_tuples(open_site(T), S, p + 1 + 1) ∧ "+
										"«source»(open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = "+
										"g.source ∩ «source»(c)",
									By(
										topology,
										covers,
										recovered[1],
										gInCover,
										recovered[0],
										At(
											ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
											T,
											U,
											S,
											a.TermAs[Nat]("p + 1"),
											a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
											g)))
								memberInSite := a.Have(
									"The prepended member is an arrow of the open site",
									"g ∈ open_site(T).morphisms",
									BySets(gInCover, decomposition[0]))
								prependedSourceOpen := a.Have(
									"The prepended member source is open",
									"g.source ∈ T",
									By(memberInSite, At(OpenSiteParts.Inst[A](), T)))
								intersectionData := a.Have(
									"The intersected source is an open inside the overlap",
									"«source»(c) ∩ g.source ∈ T ∧ «source»(c) ∩ g.source ⊆ «source»(c)",
									BySets(
										Normalized,
										sourceData,
										prependedSourceOpen,
										topology,
										At(
											topological_space.InterOpen.Inst[A](),
											T,
											a.TermAs[Set[A]]("«source»(c)"),
											a.TermAs[Set[A]]("g.source"))))
								restrictionArrow := a.Have(
									"The inclusion of the intersected source is a site arrow",
									"«incl»(«source»(c) ∩ g.source, «source»(c)) ∈ open_site(T).morphisms ∧ "+
										"open_site(T).target(«incl»(«source»(c) ∩ g.source, «source»(c))) = «source»(c)",
									By(sourceData, intersectionData, At(OpenSiteParts.Inst[A](), T)))
								deleteFirst := a.Have(
									"Deleting the first member pulls back the original tuple",
									"overlap_delete( "+
										"    open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))), 0) = "+
										"overlap_pull(open_site(T), c, «incl»(«source»(c) ∩ g.source, «source»(c)))",
									By(
										topology,
										recovered[0],
										prependedTupleData,
										At(
											prependFaceGeometry,
											T,
											a.TermAs[Nat]("p + 1"),
											a.TermAs[Nat]("0"),
											a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
											g),
										At(
											set_algebra.InterComm.Inst[A](), a.TermAs[Set[A]]("g.source"), a.TermAs[Set[A]]("«source»(c)"))))
								firstFaceRestriction := a.Have(
									"The cochain reads the pulled-back tuple by restriction",
									"u(overlap_pull(open_site(T), c, «incl»(«source»(c) ∩ g.source, «source»(c)))) = "+
										"res(«incl»(«source»(c) ∩ g.source, «source»(c)), u(c))",
									By(
										uCochain,
										tupleInOverlap,
										restrictionArrow,
										At(
											cech_complex.InSiteCechTerms.Inst(
												TypeBinder.BindA[Set[A]](),
												TypeBinder.BindB[B](),
												TypeBinder.BindD[D](),
												TypeBinder.BindM[inclusion]()),
											a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
											F,
											res,
											S,
											a.TermAs[Nat]("p + 1"),
											u)))
								a.Show(
									"The first coface value is the restriction of u(c)",
									By(prependedTupleData, deleteFirst, firstFaceRestriction))
							}))
						a.Show(
							"The partition identity recovers u(c)",
							By(
								topology,
								sheaf,
								covers,
								partition,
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
									a.TermAs[Set[A]]("«source»(c)"),
									a.TermAs[Fun[inclusion, D]](
										"λg:morphism_triple(A → bool, bool). "+
											"    «face»(p + 1, "+
											"        0, "+
											"        u, "+
											"        open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))"),
									a.TermAs[D](
										"H(p + 1, "+
											"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
											"        «face»(p + 1, 0, u, t), "+
											"    c)"),
									a.TermAs[D]("u(c)"))))
					}))
				a.Show(
					"Deleting the prepended member gives the identity",
					By(
						overlapDecomposition,
						uCochain,
						contraction[0],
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
				b *Argument,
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
				topology, sheaf, covers, partition, WOpen, ZOpen, ZInW, WInU, inputsRestrict, sFormula, tFormula Fact,
			) {
				sParts := b.Conjuncts(
					sFormula,
					"s is a section over W",
					"s restricts to the partition sums over the supported opens in W")
				tParts := b.Conjuncts(
					tFormula,
					"t is a section over Z",
					"t restricts to the partition sums over the supported opens in Z")
				carrierPresheaf := b.Have(
					"The section carriers form a presheaf of sets",
					"presheaf(T, λV:set(A). F(V).carrier, λV:set(A). λZ:set(A). res(«incl»(Z, V)))",
					By(topology, sheaf, site.ModuleSheafPresheaf, site.ModulePresheafSets, OpenSitePresheaf))
				coverage := b.Simplified(covers, Fwd(OpenSiteCoverageDef))
				memberSourcesOpen := b.Have(
					"The source of every member of the cover is open",
					"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ g.source ∈ T",
					BySets(Normalized, coverage))
				smallerOpenWithinCover := b.Have(
					"The smaller open lies within the covered open",
					"Z ⊆ U",
					BySets(ZInW, WInU))
				restrictionIsSection := b.Have(
					"Restriction of the weighted section is a section on the smaller open",
					"res(«incl»(Z, W), s) ∈ F(Z).carrier",
					By(sParts[0], WOpen, ZOpen, ZInW, At(presheaf.RestrictIn.Read(carrierPresheaf), W, Z, s)))
				restrictionFormula := b.Have(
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
					Derive(func(b *Argument) {
						V := b.FixAs[Set[A]]("V")
						K := b.FixAs[Set[inclusion]]("K")
						supported := b.Assume()
						supportData := b.Have(
							"The supporting open lies within both opens and the finite indices lie in the cover",
							"V ∈ T ∧ V ⊆ Z ∧ V ⊆ W ∧ K ⊆ S",
							BySets(Normalized, supported, ZInW))
						composeRestrictions := b.Have(
							"The two restrictions along nested opens compose",
							"res(«incl»(V, Z), res(«incl»(Z, W), s)) = res(«incl»(V, W), s)",
							By(
								supportData,
								WOpen,
								ZOpen,
								ZInW,
								sParts[0],
								At(presheaf.RestrictTwice.Read(carrierPresheaf), W, Z, V, s)))
						equalSummands := b.Have(
							"The summands agree for each index of the support",
							Statement{
								Binders: "∀g:morphism_triple(A → bool, bool).",
								Hypotheses: []string{
									"g ∈ K",
								},
								Conclusion: "«weighted summand»(Z, V, a, g) = «weighted summand»(W, V, v, g)",
							},
							Derive(func(b *Argument) {
								g := b.FixAs[inclusion]("g")
								gInK := b.Assume()
								memberInCover := b.Have(
									"A supported member belongs to the cover",
									"g ∈ S",
									BySets(gInK, supportData))
								nestedIntersections := b.Have(
									"Intersecting the three opens with the member source gives nested opens",
									"V ∩ g.source ∈ T ∧ "+
										"Z ∩ g.source ∈ T ∧ "+
										"W ∩ g.source ∈ T ∧ "+
										"V ∩ g.source ⊆ Z ∩ g.source ∧ "+
										"Z ∩ g.source ⊆ W ∩ g.source",
									BySets(
										Normalized,
										supportData,
										WOpen,
										ZOpen,
										ZInW,
										topology,
										memberInCover,
										At(memberSourcesOpen, g),
										At(topological_space.InterOpen.Inst[A](), T, V, b.TermAs[Set[A]]("g.source")),
										At(topological_space.InterOpen.Inst[A](), T, Z, b.TermAs[Set[A]]("g.source")),
										At(topological_space.InterOpen.Inst[A](), T, W, b.TermAs[Set[A]]("g.source"))))
								b.Show(
									"Restricting a(g) is restricting v(g), so the two summands agree",
									By(
										nestedIntersections,
										memberInCover,
										At(inputsRestrict, g),
										At(
											presheaf.RestrictTwice.Read(carrierPresheaf),
											b.TermAs[Set[A]]("W ∩ g.source"),
											b.TermAs[Set[A]]("Z ∩ g.source"),
											b.TermAs[Set[A]]("V ∩ g.source"),
											b.TermAs[D]("v(g)"))))
							}))
						b.Show(
							"t and the restriction of s have the same partition sums",
							By(
								supported,
								supportData,
								equalSummands,
								composeRestrictions,
								At(sParts[1], V, K),
								At(tParts[1], V, K),
								At(
									finite_sum.ModuleSumCongruence.Inst(
										TypeBinder.BindB[D](), TypeBinder.BindD[inclusion]()),
									b.TermAs[Op[D]]("F(V).add"),
									b.TermAs[D]("F(V).zero"),
									K,
									b.TermAs[Fun[inclusion, D]](
										"λg:morphism_triple(A → bool, bool). «weighted summand»(Z, V, a, g)"),
									b.TermAs[Fun[inclusion, D]](
										"λg:morphism_triple(A → bool, bool). «weighted summand»(W, V, v, g)"))))
					}))
				b.Show(
					"Weighted sections commute with restriction",
					By(
						topology,
						sheaf,
						partition,
						ZOpen,
						smallerOpenWithinCover,
						tParts[0],
						restrictionIsSection,
						restrictionFormula,
						At(
							sectionsAgreeOnSupportedOpens, R, T, F, res, U, S, e, Z, t, b.TermAs[D]("res(«incl»(Z, W), s)"))))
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
				topology, cRep Fact,
			) {
				recovered := a.Conjuncts(
					GroupPremises(
						cRep, At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, a.TermAs[Nat]("p + 1"), c)),
					"The member coordinates rebuild the original representative",
					"Its bounded members lie in the cover")
				retainedMembersInCover := a.Have(
					"The retained members belong to the cover",
					"∀j:num. j ≤ p ⇒ (λj:num. «members of tuple»(c, COND(j < i, j, j + 1)))(j) ∈ S",
					Derive(func(a *Argument) {
						j := a.FixAs[Nat]("j")
						jInRange := a.Assume()
						a.Show(
							"The retained index lies in the original range, so its member lies in the cover",
							By(
								jInRange,
								At(carrier.DeleteIndexBound, p, i, j),
								At(recovered[1], a.TermAs[Nat]("COND(j < i, j, j + 1)"))))
					}))
				faceMemberList := a.Have(
					"The retained member list witnesses the face representative",
					"∃f:(num → morphism_triple(A → bool, bool)). "+
						"    «face representative»(p, i, c) = open_overlap_tuple(p, f) ∧ (∀j:num. j ≤ p ⇒ f(j) ∈ S)",
					Derive(func(a *Argument) {
						a.Take(a.TermAs[Fun[Nat, inclusion]](
							"λj:num. «members of tuple»(c, COND(j < i, j, j + 1))"))
						a.Show(
							"The retained members lie in the cover",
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
						recovered[0],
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
					Derive(func(a *Argument) {
						intersectionsNested := a.Have(
							"Dropping a member enlarges the intersection of the member sources",
							"⋂{«members of tuple»(c, j).source:set(A) | j:num | j ≤ p + 1} ⊆ "+
								"⋂{«members of tuple»(c, COND(j < i, j, j + 1)).source:set(A) | j:num | j ≤ p}",
							BySets(retainedSources))
						a.Show(
							"Both sources are intersections of member sources",
							By(intersectionOfSources, intersectionsNested))
					}))
				a.Show(
					"The face has a canonical representative and restriction arrow",
					By(
						faceIsRepresentative,
						sourceInFace,
						intersectionOfSources,
						recovered[0],
						topology,
						At(
							deletionIsPullback,
							T,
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
				topology, sheaf, covers, partition, HFormula, iInRange, uCochain Fact,
			) {
				decomposition := a.Conjuncts(
					GroupPremises(
						topology, covers, At(ctx.AtTypeVars(coverDecompositions, TypeBinder.BindA[A]()), T, U, S)),
					"The covering arrows lie in the open site",
					"Each degree admits canonical overlap representatives")
				siteCategory := a.Have(
					"The open site is a category",
					"category(open_site(T))",
					By(topology, OpenSiteCoverage, site.CoverageCategory))
				cofaceCochain := a.Have(
					"The later coface lies in the higher cochain module",
					"(λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    «face»(p + 1, i + 1, u, t)) ∈ "+
						"«cochains»(p + 1 + 1)",
					By(
						siteCategory,
						decomposition[0],
						uCochain,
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
				contractedCoface := a.Conjuncts(
					GroupPremises(
						cofaceCochain,
						At(
							HFormula,
							a.TermAs[Nat]("p + 1"),
							a.TermAs[Fun[openOverlapTuple, D]](
								"λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
									"    «face»(p + 1, i + 1, u, t)"))),
					"The contracted coface is in the comparison cochain module",
					"Its representative values use the partition formula")
				contractedCochain := a.Conjuncts(
					GroupPremises(uCochain, At(HFormula, p, u)),
					"The contracted cochain is in the lower-degree module",
					"Its representative values use the partition formula")
				cofaceOfContraction := a.Have(
					"The corresponding coface of the weighted cochain lies in the same module",
					"(λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
						"    «face»(p, i, H(p, u), t)) ∈ "+
						"«cochains»(p + 1)",
					By(
						siteCategory,
						decomposition[0],
						contractedCochain[0],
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
					By(At(decomposition[1], a.TermAs[Nat]("p + 1"))))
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
					Derive(func(a *Argument) {
						c := a.FixAs[openOverlapTuple]("c")
						representative := a.Assume()
						faceParts := a.Conjuncts(
							GroupPremises(topology, representative, At(representFace, T, S, p, i, c)),
							"The face tuple belongs to the representative family",
							"The original source lies in the face source",
							"Deletion is pullback of the face representative")
						overlapReading := a.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef)
						tupleInOverlap := a.Have(
							"The original representative is an overlap tuple",
							"c ∈ overlap_tuples(open_site(T), S, p + 1)",
							BySets(Normalized, representative, overlapReading))
						faceDecomposition := a.Have(
							"Canonical representatives decompose overlaps in the smaller degree",
							"overlap_decomposition(open_site(T), S, p, «reps»(S, p))",
							By(At(decomposition[1], p)))
						faceOverlapReading := a.Unfolded(faceDecomposition, cech_complex.OverlapDecompositionDef)
						faceInOverlap := a.Have(
							"The face representative is an overlap tuple",
							"«face representative»(p, i, c) ∈ overlap_tuples(open_site(T), S, p)",
							BySets(Normalized, faceParts[0], faceOverlapReading))
						originalSourceData := a.Have(
							"The original source is open and lies in the covered open",
							"«source»(c) ∈ T ∧ «source»(c) ⊆ U",
							By(
								covers,
								tupleInOverlap,
								At(ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()), T, U, S, a.TermAs[Nat]("p + 1"), c)))
						recoverOriginalTuple := a.Have(
							"The original tuple is determined by its own member coordinates",
							"open_overlap_tuple(p + 1, λj:num. «members of tuple»(c, j)) = c ∧ "+
								"(∀j:num. j ≤ p + 1 ⇒ «members of tuple»(c, j) ∈ S)",
							By(
								representative,
								At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, a.TermAs[Nat]("p + 1"), c)))
						faceSourceData := a.Have(
							"The face source is open and lies in the covered open",
							"«source»(«face representative»(p, i, c)) ∈ T ∧ «source»(«face representative»(p, i, c)) ⊆ U",
							By(
								covers,
								faceInOverlap,
								At(
									ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()),
									T,
									U,
									S,
									p,
									a.TermAs[openOverlapTuple](
										"«face representative»(p, i, c)"))))
						recoverFaceTuple := a.Have(
							"The face representative is determined by its own member coordinates",
							"open_overlap_tuple(p, λj:num. «members of tuple»(«face representative»(p, i, c), j)) = "+
								"«face representative»(p, i, c) ∧ "+
								"(∀j:num. j ≤ p ⇒ «members of tuple»(«face representative»(p, i, c), j) ∈ S)",
							By(
								faceParts[0],
								At(
									ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()),
									S,
									p,
									a.TermAs[openOverlapTuple](
										"«face representative»(p, i, c)"))))
						originalSourceFormula := a.Have(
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
							By(representative, At(contractedCoface[1], c)))
						faceSourceFormula := a.Have(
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
								faceParts[0],
								At(contractedCochain[1], a.TermAs[openOverlapTuple]("«face representative»(p, i, c)"))))
						faceInputs := a.Have(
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
							Derive(func(a *Argument) {
								g := a.FixAs[inclusion]("g")
								gInCover := a.Assume()
								prependedOriginalData := a.Have(
									"Prepending to the original tuple intersects its source with the new member",
									"open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))) ∈ "+
										"overlap_tuples(open_site(T), S, p + 1 + 1) ∧ "+
										"«source»(open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = "+
										"«source»(c) ∩ g.source",
									By(
										topology,
										covers,
										gInCover,
										recoverOriginalTuple,
										At(
											ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
											T,
											U,
											S,
											a.TermAs[Nat]("p + 1"),
											a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
											g),
										At(
											set_algebra.InterComm.Inst[A](), a.TermAs[Set[A]]("g.source"), a.TermAs[Set[A]]("«source»(c)"))))
								prependedFaceData := a.Have(
									"Prepending to the face tuple intersects its source with the new member",
									"open_overlap_tuple(p + 1, "+
										"    λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))) ∈ "+
										"overlap_tuples(open_site(T), S, p + 1) ∧ "+
										"«source»(open_overlap_tuple(p + 1, "+
										"        λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1)))) = "+
										"«source»(«face representative»(p, i, c)) ∩ g.source",
									By(
										topology,
										covers,
										gInCover,
										recoverFaceTuple,
										At(
											ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
											T,
											U,
											S,
											p,
											a.TermAs[Fun[Nat, inclusion]](
												"λj:num. «members of tuple»(«face representative»(p, i, c), j)"),
											g),
										At(
											set_algebra.InterComm.Inst[A](),
											a.TermAs[Set[A]]("g.source"),
											a.TermAs[Set[A]]("«source»(«face representative»(p, i, c))"))))
								memberInSite := a.Have(
									"The prepended member is a site arrow",
									"g ∈ open_site(T).morphisms",
									BySets(gInCover, decomposition[0]))
								memberSourceOpen := a.Have(
									"The prepended member source is open",
									"g.source ∈ T",
									By(memberInSite, At(OpenSiteParts.Inst[A](), T)))
								intersectionData := a.Have(
									"The intersected original and face sources are nested opens",
									"«source»(c) ∩ g.source ∈ T ∧ "+
										"«source»(«face representative»(p, i, c)) ∩ g.source ∈ T ∧ "+
										"«source»(c) ∩ g.source ⊆ «source»(«face representative»(p, i, c)) ∩ g.source",
									BySets(
										Normalized,
										originalSourceData,
										faceSourceData,
										faceParts[1],
										memberSourceOpen,
										topology,
										At(
											topological_space.InterOpen.Inst[A](),
											T,
											a.TermAs[Set[A]]("«source»(c)"),
											a.TermAs[Set[A]]("g.source")),
										At(
											topological_space.InterOpen.Inst[A](),
											T,
											a.TermAs[Set[A]]("«source»(«face representative»(p, i, c))"),
											a.TermAs[Set[A]]("g.source"))))
								intersectedRestrictionArrow := a.Have(
									"The inclusion of these intersected sources is a site arrow",
									"«incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source) ∈ "+
										"open_site(T).morphisms ∧ "+
										"open_site(T).target( "+
										"    «incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source)) = "+
										"«source»(«face representative»(p, i, c)) ∩ g.source",
									By(intersectionData, At(OpenSiteParts.Inst[A](), T)))
								prependedFaceAgreement := a.Have(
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
											a.TermAs[Fun[Nat, inclusion]](
												"λj:num. «members of tuple»(«face representative»(p, i, c), j)"),
											a.TermAs[Fun[Nat, inclusion]](
												"λj:num. «members of tuple»(c, COND(j < i, j, j + 1))"),
											g)))
								deleteLater := a.Have(
									"Deletion after prepending pulls back the prepended face tuple",
									"overlap_delete( "+
										"    open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))), "+
										"    i + 1) = "+
										"overlap_pull(open_site(T), "+
										"    open_overlap_tuple(p + 1, "+
										"        λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))), "+
										"    «incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source))",
									By(
										topology,
										prependedFaceAgreement,
										prependedOriginalData,
										prependedFaceData,
										At(
											prependFaceGeometry,
											T,
											p,
											i,
											a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
											g)))
								prependedFaceValue := a.Have(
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
									Derive(func(a *Argument) {
										prependedTupleInOverlap := a.Have(
											"The prepended face tuple is an overlap, and the intersected sources include by a site arrow",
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
										faceValueRestriction := a.Have(
											"The pulled-back face value is the restriction of the original face value",
											"u(overlap_pull(open_site(T), "+
												"        open_overlap_tuple(p + 1, "+
												"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))), "+
												"        «incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source))) = "+
												"res(«incl»(«source»(c) ∩ g.source, «source»(«face representative»(p, i, c)) ∩ g.source), "+
												"    u(open_overlap_tuple(p + 1, "+
												"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1)))))",
											By(
												uCochain,
												prependedTupleInOverlap,
												At(
													cech_complex.InSiteCechTerms.Inst(
														TypeBinder.BindA[Set[A]](),
														TypeBinder.BindB[B](),
														TypeBinder.BindD[D](),
														TypeBinder.BindM[inclusion]()),
													a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
													F,
													res,
													S,
													a.TermAs[Nat]("p + 1"),
													u)))
										a.Show(
											"The prepended face value is a section, and its pullback is its restriction",
											By(
												prependedFaceData,
												uCochain,
												faceValueRestriction,
												At(
													cech_complex.InSiteCechTerms.Inst(
														TypeBinder.BindA[Set[A]](),
														TypeBinder.BindB[B](),
														TypeBinder.BindD[D](),
														TypeBinder.BindM[inclusion]()),
													a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
													F,
													res,
													S,
													a.TermAs[Nat]("p + 1"),
													u)))
									}))
								a.Show(
									"The later coface value is the restriction of the prepended face value",
									By(prependedOriginalData, deleteLater, prependedFaceValue))
							}))
						equalWeightedSections := a.Have(
							"Restriction of the weighted face section gives the weighted later coface",
							"H(p + 1, "+
								"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
								"        «face»(p + 1, i + 1, u, t), "+
								"    c) = "+
								"res(«incl»(«source»(c), «source»(«face representative»(p, i, c))), "+
								"    H(p, u, «face representative»(p, i, c)))",
							By(
								topology,
								sheaf,
								covers,
								partition,
								originalSourceData,
								faceSourceData,
								faceParts[1],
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
									a.TermAs[Set[A]]("«source»(«face representative»(p, i, c))"),
									a.TermAs[Set[A]]("«source»(c)"),
									a.TermAs[Fun[inclusion, D]](
										"λg:morphism_triple(A → bool, bool). "+
											"    u(open_overlap_tuple(p + 1, "+
											"            λj:num. COND(j = 0, g, «members of tuple»(«face representative»(p, i, c), j - 1))))"),
									a.TermAs[Fun[inclusion, D]](
										"λg:morphism_triple(A → bool, bool). "+
											"    «face»(p + 1, "+
											"        i + 1, "+
											"        u, "+
											"        open_overlap_tuple(p + 1 + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))"),
									a.TermAs[D]("H(p, u, «face representative»(p, i, c))"),
									a.TermAs[D](
										"H(p + 1, "+
											"    λt:prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))). "+
											"        «face»(p + 1, i + 1, u, t), "+
											"    c)"))))
						faceTupleInOverlap := a.Have(
							"The face representative lies in the cochain's overlap family",
							"«face representative»(p, i, c) ∈ overlap_tuples(open_site(T), S, p) ∧ "+
								"«incl»(«source»(c), «source»(«face representative»(p, i, c))) ∈ open_site(T).morphisms ∧ "+
								"open_site(T).target(«incl»(«source»(c), «source»(«face representative»(p, i, c)))) = "+
								"«source»(«face representative»(p, i, c))",
							By(faceInOverlap, originalSourceData, faceSourceData, faceParts[1], At(OpenSiteParts.Inst[A](), T)))
						cochainRestriction := a.Have(
							"The cochain value on the pulled-back face is its restricted representative value",
							"H(p, "+
								"    u, "+
								"    overlap_pull(open_site(T), "+
								"        «face representative»(p, i, c), "+
								"        «incl»(«source»(c), «source»(«face representative»(p, i, c))))) = "+
								"res(«incl»(«source»(c), «source»(«face representative»(p, i, c))), "+
								"    H(p, u, «face representative»(p, i, c)))",
							By(
								contractedCochain[0],
								faceTupleInOverlap,
								At(
									cech_complex.InSiteCechTerms.Inst(
										TypeBinder.BindA[Set[A]](),
										TypeBinder.BindB[B](),
										TypeBinder.BindD[D](),
										TypeBinder.BindM[inclusion]()),
									a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
									F,
									res,
									S,
									p,
									a.TermAs[Fun[openOverlapTuple, D]](
										"H(p, u)"))))
						a.Show(
							"Both sides are the face value restricted to the source of c",
							By(tupleInOverlap, faceParts[2], cochainRestriction, equalWeightedSections))
					}))
				a.Show(
					"Deleting a later member commutes with the weighted operator",
					By(
						overlapDecomposition,
						contractedCoface[0],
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
				linear, rIn, sIn, xIn, yIn Fact,
			) {
				scaledInputs := a.Have(
					"The two scaled inputs lie in the module carrier",
					"r • x ∈ M.carrier ∧ s • y ∈ M.carrier",
					By(
						linear,
						rIn,
						sIn,
						xIn,
						yIn,
						module_homomorphism.HomSource,
						At(module.SmulIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[D]()), R, M, r, x),
						At(module.SmulIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[D]()), R, M, s, y)))
				a.Show(
					"A linear map preserves two-term linear combinations",
					By(
						scaledInputs,
						rIn,
						sIn,
						xIn,
						yIn,
						At(
							module_homomorphism.HomAdd.Read(linear),
							a.TermAs[D]("r • x"),
							a.TermAs[D]("s • y")),
						At(module_homomorphism.HomSmul.Read(linear), r, x),
						At(module_homomorphism.HomSmul.Read(linear), s, y)))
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
				moduleOn, rIn, sIn, xIn, yIn Fact,
			) {
				additiveMonoid := a.Have(
					"Addition on the carrier is a commutative monoid",
					"comm_monoid_on(M.carrier, M.add, M.zero)",
					By(moduleOn, module.AddMonoidOn))
				scaledInputs := a.Have(
					"The two scaled inputs lie in the module carrier",
					"r • x ∈ M.carrier ∧ s • y ∈ M.carrier",
					By(
						moduleOn,
						rIn,
						sIn,
						xIn,
						yIn,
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
				topology, sheaf, covers, partition, WOpen, WInU, MModule, vLinear, φFormula Fact,
			) {
				modulePresheaf := a.Have(
					"The module sheaf supplies the underlying module presheaf",
					"module_site_presheaf(R, open_site(T), F, res)",
					By(sheaf, site.ModuleSheafPresheaf))
				coverage := a.Simplified(covers, Fwd(OpenSiteCoverageDef))
				memberSourcesOpen := a.Have(
					"Every covering member has open source",
					"∀g:morphism_triple(A → bool, bool). g ∈ S ⇒ g.source ∈ T",
					BySets(Normalized, coverage))
				sectionModules := a.Have(
					"Sections over an open form a module",
					"∀V:set(A). V ∈ T ⇒ module_on(R, F(V))",
					Derive(func(a *Argument) {
						V := a.FixAs[Set[A]]("V")
						VOpen := a.Assume()
						a.Show(
							"The module presheaf gives a module over each open",
							By(VOpen, At(OpenSiteParts.Inst[A](), T), At(site.ModulePresheafModule.Read(modulePresheaf), V)))
					}))
				restrictionsLinear := a.Have(
					"Restriction along each inclusion of opens is linear",
					"∀V Z:set(A). V ∈ T ∧ Z ∈ T ∧ Z ⊆ V ⇒ module_homomorphism(R, F(V), F(Z), res(«incl»(Z, V)))",
					Derive(func(a *Argument) {
						a.FixAs[Set[A]]("V")
						a.FixAs[Set[A]]("Z")
						nestedOpens := a.Assume()
						a.Show(
							"The module presheaf has linear restrictions",
							By(nestedOpens, modulePresheaf, At(OpenSiteParts.Inst[A](), T), site.ModulePresheafLinear))
					}))
				operatorInCarrier := a.Have(
					"Each domain element is sent to a section over the overlap",
					"∀x:E. x ∈ M.carrier ⇒ φ(x) ∈ F(W).carrier",
					Derive(func(a *Argument) {
						x := a.FixAs[E]("x")
						xInM := a.Assume()
						a.Show(
							"The weighted formula makes φ(x) a section over W",
							By(xInM, At(φFormula, x)))
					}))
				partitionLaws := a.Unfolded(partition, OpenPartitionOperatorsDef)
				operatorLaws := a.Conjuncts(
					partitionLaws,
					"Each partition operator is linear",
					"Partition operators commute with restriction",
					"Each point has a finite partition support",
					"The weighted restrictions sum to the original section")
				finiteLocalOperators := a.Have(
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
					Derive(func(a *Argument) {
						V := a.FixAs[Set[A]]("V")
						K := a.FixAs[Set[inclusion]]("K")
						supported := a.Assume()
						supportData := a.Have(
							"The supporting open lies within the covered open "+
								"and the support is finite and contained in the cover",
							"V ∈ T ∧ V ⊆ W ∧ V ⊆ U ∧ finite(K) ∧ K ⊆ S",
							BySets(Normalized, supported, WInU))
						summandsLinear := a.Have(
							"Every supported summand is a composite of linear maps",
							Statement{
								Binders: "∀g:morphism_triple(A → bool, bool).",
								Hypotheses: []string{
									"g ∈ K",
								},
								Conclusion: "module_homomorphism(R, M, F(V), λx:E. «weighted local map»(V, g, x))",
							},
							Derive(func(a *Argument) {
								g := a.FixAs[inclusion]("g")
								gInK := a.Assume()
								memberInCover := a.Have(
									"Each supported index belongs to the cover",
									"g ∈ S",
									BySets(gInK, supportData))
								intersectionsData := a.Have(
									"Intersecting both opens with the member source gives nested opens",
									"V ∩ g.source ∈ T ∧ W ∩ g.source ∈ T ∧ V ∩ g.source ⊆ W ∩ g.source",
									BySets(
										Normalized,
										topology,
										WOpen,
										memberInCover,
										supportData,
										At(memberSourcesOpen, g),
										At(topological_space.InterOpen.Inst[A](), T, V, a.TermAs[Set[A]]("g.source")),
										At(topological_space.InterOpen.Inst[A](), T, W, a.TermAs[Set[A]]("g.source"))))
								linearRestrictionComposite := a.Have(
									"The weighted input followed by restriction is linear",
									"module_homomorphism(R, M, F(V ∩ g.source), res(«incl»(V ∩ g.source, W ∩ g.source)) ∘ v(g))",
									By(
										intersectionsData,
										memberInCover,
										At(restrictionsLinear, a.TermAs[Set[A]]("W ∩ g.source"), a.TermAs[Set[A]]("V ∩ g.source")),
										At(vLinear, g),
										At(
											module_homomorphism.HomCompose.Inst(
												TypeBinder.BindA[B](), TypeBinder.BindB[E](), TypeBinder.BindC[D](), TypeBinder.BindD[D]()),
											R,
											M,
											a.TermAs[ModuleOps[B, D]]("F(W ∩ g.source)"),
											a.TermAs[ModuleOps[B, D]]("F(V ∩ g.source)"),
											a.TermAs[Fun[E, D]]("v(g)"),
											a.TermAs[Fun[D, D]]("res(«incl»(V ∩ g.source, W ∩ g.source))"))))
								a.Show(
									"The summand is the partition operator after the restricted input map",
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
											a.TermAs[ModuleOps[B, D]]("F(V ∩ g.source)"),
											a.TermAs[ModuleOps[B, D]]("F(V)"),
											a.TermAs[Fun[E, D]]("res(«incl»(V ∩ g.source, W ∩ g.source)) ∘ v(g)"),
											a.TermAs[Fun[D, D]]("e(g, V)")),
										At(
											functions.ComposeApply.Inst(TypeBinder.BindA[E](), TypeBinder.BindB[D](), TypeBinder.BindC[D]()),
											a.TermAs[Fun[D, D]]("e(g, V)"),
											a.TermAs[Fun[E, D]]("res(«incl»(V ∩ g.source, W ∩ g.source)) ∘ v(g)")),
										At(
											functions.ComposeApply.Inst(TypeBinder.BindA[E](), TypeBinder.BindB[D](), TypeBinder.BindC[D]()),
											a.TermAs[Fun[D, D]]("res(«incl»(V ∩ g.source, W ∩ g.source))"),
											a.TermAs[Fun[E, D]]("v(g)"))))
							}))
						a.Show(
							"A finite sum of linear maps is linear",
							By(
								supportData,
								MModule,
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
									a.TermAs[ModuleOps[B, D]]("F(V)"),
									K,
									a.TermAs[Fun2[inclusion, E, D]](
										"λg:morphism_triple(A → bool, bool). λx:E. «weighted local map»(V, g, x)"))))
					}))
				operatorPreservesCombinations := a.Have(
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
					Derive(func(a *Argument) {
						r := a.FixAs[B]("r")
						s := a.FixAs[B]("s")
						x := a.FixAs[E]("x")
						y := a.FixAs[E]("y")
						inCarriers := a.Assume()
						combinedInputInCarrier := a.Have(
							"The input combination belongs to the domain module",
							"r • x + s • y ∈ M.carrier",
							By(
								MModule,
								inCarriers,
								At(
									ctx.AtTypeVars(linearCombinationInCarrier, TypeBinder.BindB[B](), TypeBinder.BindD[E]()),
									R,
									M,
									r,
									s,
									x,
									y)))
						imagesInCarrier := a.Have(
							"The two inputs and their combination all have images in the target carrier",
							"φ(x) ∈ F(W).carrier ∧ φ(y) ∈ F(W).carrier ∧ φ(r • x + s • y) ∈ F(W).carrier",
							By(
								inCarriers,
								combinedInputInCarrier,
								At(operatorInCarrier, x),
								At(operatorInCarrier, y),
								At(operatorInCarrier, a.TermAs[E]("r • x + s • y"))))
						combinedImageInCarrier := a.Have(
							"The combination of the two images lies in the target carrier",
							"F(W).add(F(W).smul(r, φ(x)), F(W).smul(s, φ(y))) ∈ F(W).carrier",
							By(
								WOpen,
								At(sectionModules, W),
								inCarriers,
								imagesInCarrier,
								At(
									ctx.AtTypeVars(linearCombinationInCarrier, TypeBinder.BindB[B](), TypeBinder.BindD[D]()),
									R,
									a.TermAs[ModuleOps[B, D]]("F(W)"),
									r,
									s,
									a.TermAs[D]("φ(x)"),
									a.TermAs[D]("φ(y)"))))
						combinationsAgreeLocally := a.Have(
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
							Derive(func(a *Argument) {
								V := a.FixAs[Set[A]]("V")
								K := a.FixAs[Set[inclusion]]("K")
								supported := a.Assume()
								restrictionLinear := a.Have(
									"The restriction to this supporting open is linear",
									"module_homomorphism(R, F(W), F(V), res(«incl»(V, W)))",
									By(supported, WOpen, At(restrictionsLinear, W, V)))
								finiteSumLinear := a.Have(
									"The finite sum of the supported summand maps is linear",
									"module_homomorphism(R, M, F(V), λx:E. «weighted local operator»(V, K, x))",
									By(supported, At(finiteLocalOperators, V, K)))
								localOperatorValue := a.Have(
									"The local finite sum gives the restriction of the weighted value",
									"∀z:E. z ∈ M.carrier ⇒ res(«incl»(V, W), φ(z)) = (λx:E. «weighted local operator»(V, K, x))(z)",
									Derive(func(a *Argument) {
										z := a.FixAs[E]("z")
										zInM := a.Assume()
										a.Show(
											"On a supported open, φ(z) restricts to the local finite sum",
											By(supported, zInM, At(φFormula, z)))
									}))
								a.Show(
									"Both restrictions are images of the combination under linear maps",
									By(
										inCarriers,
										combinedInputInCarrier,
										imagesInCarrier,
										restrictionLinear,
										finiteSumLinear,
										At(localOperatorValue, x),
										At(localOperatorValue, y),
										At(localOperatorValue, a.TermAs[E]("r • x + s • y")),
										At(
											ctx.AtTypeVars(
												preserveLinearCombinations, TypeBinder.BindB[B](), TypeBinder.BindD[E](), TypeBinder.BindE[D]()),
											R,
											M,
											a.TermAs[ModuleOps[B, D]]("F(V)"),
											a.TermAs[Fun[E, D]]("λx:E. «weighted local operator»(V, K, x)"),
											r,
											s,
											x,
											y),
										At(
											ctx.AtTypeVars(
												preserveLinearCombinations, TypeBinder.BindB[B](), TypeBinder.BindD[D](), TypeBinder.BindE[D]()),
											R,
											a.TermAs[ModuleOps[B, D]]("F(W)"),
											a.TermAs[ModuleOps[B, D]]("F(V)"),
											a.TermAs[Fun[D, D]]("res(«incl»(V, W))"),
											r,
											s,
											a.TermAs[D]("φ(x)"),
											a.TermAs[D]("φ(y)"))))
							}))
						a.Show(
							"The two sections agree on every supported open, hence agree",
							By(
								topology,
								sheaf,
								partition,
								WOpen,
								WInU,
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
									a.TermAs[D]("φ(r • x + s • y)"),
									a.TermAs[D]("F(W).add(F(W).smul(r, φ(x)), F(W).smul(s, φ(y)))"))))
					}))
				a.Show(
					"The weighted operator is locally a finite sum of linear maps",
					By(
						MModule,
						WOpen,
						At(sectionModules, W),
						operatorInCarrier,
						operatorPreservesCombinations,
						At(
							module_homomorphism.HomFromCombinations.Inst(
								TypeBinder.BindB[B](), TypeBinder.BindD[E](), TypeBinder.BindE[D]()),
							R,
							M,
							a.TermAs[ModuleOps[B, D]]("F(W)"),
							φ)))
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
				topology, sheaf, covers, partition, HFormula Fact,
			) {
				decomposition := a.Conjuncts(
					GroupPremises(
						topology, covers, At(ctx.AtTypeVars(coverDecompositions, TypeBinder.BindA[A]()), T, U, S)),
					"The covering arrows lie in the open site",
					"Each degree admits canonical overlap representatives")
				modulePresheaf := a.Have(
					"The underlying restrictions are a presheaf of modules",
					"module_site_presheaf(R, open_site(T), F, res)",
					By(sheaf, site.ModuleSheafPresheaf))
				cochainModuleCarriers := a.Have(
					"Each cochain module has the sections specified by the Čech degree",
					"∀k:num. module_on(R, «degree module»(k)) ∧ «degree module»(k).carrier = «cochains»(k)",
					Derive(func(a *Argument) {
						k := a.FixAs[Nat]("k")
						a.Show(
							"The Čech degree module is a module on the cochains of that degree",
							By(
								modulePresheaf,
								decomposition[0],
								At(
									cech_complex.CechDegreeModuleOn.Inst(
										TypeBinder.BindA[Set[A]](),
										TypeBinder.BindB[B](),
										TypeBinder.BindD[D](),
										TypeBinder.BindM[inclusion]()),
									R,
									a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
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
									a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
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
				cochainModuleParts := a.Conjuncts(
					cochainModules,
					"The higher degree is a module",
					"The lower degree is a module",
					"The higher carrier consists of the higher cochains",
					"The lower carrier consists of the lower cochains")
				overlapDecomposition := a.Have(
					"Canonical representatives decompose the lower-degree overlaps",
					"overlap_decomposition(open_site(T), S, p, «reps»(S, p))",
					By(At(decomposition[1], p)))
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
					Derive(func(a *Argument) {
						u := a.FixAs[Fun[openOverlapTuple, D]]("u")
						uInDomain := a.Assume()
						a.Show(
							"The weighted formula makes H(p, u) a cochain",
							By(uInDomain, cochainModuleParts[2], cochainModuleParts[3], At(HFormula, p, u)))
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
					Derive(func(a *Argument) {
						c := a.FixAs[openOverlapTuple]("c")
						representative := a.Assume()
						overlapReading := a.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef)
						tupleInOverlap := a.Have(
							"The representative is a lower-degree overlap",
							"c ∈ overlap_tuples(open_site(T), S, p)",
							BySets(Normalized, representative, overlapReading))
						a.Show(
							"Both evaluations at the representative are linear",
							SplitConj(Case(
								"The weighted output is linear when evaluated at the representative",
								Derive(func(a *Argument) {
									sourceData := a.Have(
										"Its source is open and lies within the covered open",
										"«source»(c) ∈ T ∧ «source»(c) ⊆ U",
										By(
											covers,
											tupleInOverlap,
											At(ctx.AtTypeVars(sourceWithinCover, TypeBinder.BindA[A]()), T, U, S, p, c)))
									recoverRepresentative := a.Have(
										"The representative is determined by its member coordinates",
										"open_overlap_tuple(p, λj:num. «members of tuple»(c, j)) = c ∧ "+
											"(∀j:num. j ≤ p ⇒ «members of tuple»(c, j) ∈ S)",
										By(representative, At(ctx.AtTypeVars(recoverMembers, TypeBinder.BindA[A]()), S, p, c)))
									prependedEvaluationsLinear := a.Have(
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
										Derive(func(a *Argument) {
											g := a.FixAs[inclusion]("g")
											gInCover := a.Assume()
											prependedTuple := a.Have(
												"Prepending g gives an overlap tuple over the intersected source",
												"open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))) ∈ "+
													"overlap_tuples(open_site(T), S, p + 1) ∧ "+
													"overlap_source(open_site(T), "+
													"    open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))) = "+
													"overlap_source(open_site(T), c) ∩ g.source",
												By(
													topology,
													covers,
													gInCover,
													recoverRepresentative,
													At(
														ctx.AtTypeVars(prependedOverlap, TypeBinder.BindA[A]()),
														T,
														U,
														S,
														p,
														a.TermAs[Fun[Nat, inclusion]]("λj:num. «members of tuple»(c, j)"),
														g),
													At(
														set_algebra.InterComm.Inst[A](),
														a.TermAs[Set[A]]("g.source"),
														a.TermAs[Set[A]]("«source»(c)"))))
											a.Show(
												"Evaluation at an overlap tuple is linear",
												By(
													prependedTuple,
													modulePresheaf,
													decomposition[0],
													At(
														cech_complex.CechEvaluationLinear.Inst(
															TypeBinder.BindA[Set[A]](),
															TypeBinder.BindB[B](),
															TypeBinder.BindD[D](),
															TypeBinder.BindM[inclusion]()),
														R,
														a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
														F,
														res,
														S,
														a.TermAs[Nat]("p + 1"),
														a.TermAs[openOverlapTuple](
															"open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1)))"))))
										}))
									weightedCoordinateFormula := a.Have(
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
										Derive(func(a *Argument) {
											u := a.FixAs[Fun[openOverlapTuple, D]]("u")
											uInDomain := a.Assume()
											inputIsCochain := a.Have(
												"An element of the domain module is a cochain of degree p + 1",
												"u ∈ «cochains»(p + 1)",
												By(uInDomain, cochainModuleParts[2]))
											inputCoordinateFormula := a.Have(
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
												By(Normalized, inputIsCochain, At(HFormula, p, u)))
											a.Show(
												"The weighted coordinate formula holds at this representative",
												By(representative, At(inputCoordinateFormula, c)))
										}))
									a.Show(
										"The weighted section of linear inputs depends linearly on the cochain",
										By(
											topology,
											sheaf,
											covers,
											partition,
											sourceData,
											cochainModuleParts[0],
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
												a.TermAs[Set[A]]("«source»(c)"),
												a.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
													"«degree module»(p + 1)"),
												a.TermAs[Fun2[inclusion, Fun[openOverlapTuple, D], D]](
													"λg:morphism_triple(A → bool, bool). "+
														"λα:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
														"        D). "+
														"    α(open_overlap_tuple(p + 1, λj:num. COND(j = 0, g, «members of tuple»(c, j - 1))))"),
												a.TermAs[Fun[Fun[openOverlapTuple, D], D]](
													"λα:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
														"        D). "+
														"    H(p, α, c)"))))
								})),
								Case(
									"Ordinary evaluation at the representative is linear",
									By(
										tupleInOverlap,
										modulePresheaf,
										decomposition[0],
										At(
											cech_complex.CechEvaluationLinear.Inst(
												TypeBinder.BindA[Set[A]](),
												TypeBinder.BindB[B](),
												TypeBinder.BindD[D](),
												TypeBinder.BindM[inclusion]()),
											R,
											a.TermAs[category.CategoryOps[Set[A], inclusion]]("open_site(T)"),
											F,
											res,
											S,
											p,
											c)))))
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
					Derive(func(a *Argument) {
						r := a.FixAs[B]("r")
						s := a.FixAs[B]("s")
						x := a.FixAs[Fun[openOverlapTuple, D]]("x")
						y := a.FixAs[Fun[openOverlapTuple, D]]("y")
						inCarriers := a.Assume()
						combinedInputInCarrier := a.Have(
							"The combination of the two inputs belongs to the domain carrier",
							"«degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), "+
								"    «degree module»(p + 1).smul(s, y)) ∈ "+
								"«degree module»(p + 1).carrier",
							By(
								cochainModuleParts[0],
								inCarriers,
								At(
									ctx.AtTypeVars(
										linearCombinationInCarrier,
										TypeBinder.BindB[B](),
										TypeBinder.BindD[Fun[openOverlapTuple, D]]()),
									R,
									a.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
										"«degree module»(p + 1)"),
									r,
									s,
									x,
									y)))
						imagesInCarrier := a.Have(
							"Both images are cochains in the lower-degree carrier",
							"H(p, x) ∈ «degree module»(p).carrier ∧ "+
								"H(p, y) ∈ «degree module»(p).carrier ∧ "+
								"H(p, "+
								"    «degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), "+
								"        «degree module»(p + 1).smul(s, y))) ∈ "+
								"«degree module»(p).carrier",
							By(
								inCarriers,
								combinedInputInCarrier,
								At(operatorInCarrier, x),
								At(operatorInCarrier, y),
								At(
									operatorInCarrier,
									a.TermAs[Fun[openOverlapTuple, D]](
										"«degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), "+
											"    «degree module»(p + 1).smul(s, y))"))))
						combinedImageInCarrier := a.Have(
							"Their combination is a cochain in the lower-degree carrier",
							"«degree module»(p).add(«degree module»(p).smul(r, H(p, x)), "+
								"    «degree module»(p).smul(s, H(p, y))) ∈ "+
								"«degree module»(p).carrier",
							By(
								cochainModuleParts[1],
								inCarriers,
								imagesInCarrier,
								At(
									ctx.AtTypeVars(
										linearCombinationInCarrier,
										TypeBinder.BindB[B](),
										TypeBinder.BindD[Fun[openOverlapTuple, D]]()),
									R,
									a.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
										"«degree module»(p)"),
									r,
									s,
									a.TermAs[Fun[openOverlapTuple, D]](
										"H(p, x)"),
									a.TermAs[Fun[openOverlapTuple, D]](
										"H(p, y)"))))
						coordinatesPreserveCombinations := a.Have(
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
							Derive(func(a *Argument) {
								c := a.FixAs[openOverlapTuple]("c")
								representative := a.Assume()
								evaluationsLinear := a.Have(
									"Evaluations at c of H(p, ·) and of a cochain are linear",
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
								a.Show(
									"Linear maps preserve the combination at c",
									By(
										inCarriers,
										imagesInCarrier,
										evaluationsLinear,
										At(
											ctx.AtTypeVars(
												preserveLinearCombinations,
												TypeBinder.BindB[B](),
												TypeBinder.BindD[Fun[openOverlapTuple, D]](),
												TypeBinder.BindE[D]()),
											R,
											a.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
												"«degree module»(p + 1)"),
											a.TermAs[ModuleOps[B, D]]("F(«source»(c))"),
											a.TermAs[Fun[Fun[openOverlapTuple, D], D]](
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
											a.TermAs[ModuleOps[B, Fun[openOverlapTuple, D]]](
												"«degree module»(p)"),
											a.TermAs[ModuleOps[B, D]]("F(«source»(c))"),
											a.TermAs[Fun[Fun[openOverlapTuple, D], D]](
												"λα:(prod(num, num → prod(morphism_triple(A → bool, bool), morphism_triple(A → bool, bool))) → "+
													"        D). "+
													"    α(c)"),
											r,
											s,
											a.TermAs[Fun[openOverlapTuple, D]](
												"H(p, x)"),
											a.TermAs[Fun[openOverlapTuple, D]](
												"H(p, y)"))))
							}))
						a.Show(
							"The two cochains agree at every representative, hence agree",
							By(
								overlapDecomposition,
								cochainModuleParts[3],
								imagesInCarrier,
								combinedImageInCarrier,
								coordinatesPreserveCombinations,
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
									p,
									a.TermAs[Set[openOverlapTuple]](
										"«reps»(S, p)"),
									a.TermAs[Fun[openOverlapTuple, D]](
										"H(p, "+
											"    «degree module»(p + 1).add(«degree module»(p + 1).smul(r, x), "+
											"        «degree module»(p + 1).smul(s, y)))"),
									a.TermAs[Fun[openOverlapTuple, D]](
										"«degree module»(p).add(«degree module»(p).smul(r, H(p, x)), "+
											"    «degree module»(p).smul(s, H(p, y)))"))))
					}))
				a.Show(
					"Coordinatewise linearity makes the codegeneracy linear",
					By(
						cochainModuleParts[0],
						cochainModuleParts[1],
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
				topology, sheaf, covers, partition Fact,
			) {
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
					"The chosen operator is a linear codegeneracy satisfying both face identities",
					SplitConj(Case(
						"The weighted operator preserves cochain membership and satisfies the first face identity",
						SplitConj(Case(
							"The weighted operator maps the cochain modules linearly",
							SplitConj(Case(
								"The weighted operator lowers the degree of a cochain by one",
								Derive(func(a *Argument) {
									a.Do(Simp(Fwd(cech_complex.SiteCechComplexTerms)))
									p := a.FixAs[Nat]("p")
									u := a.FixAs[Fun[openOverlapTuple, D]]("u")
									uCochain := a.Assume()
									a.Show(
										"Read the target carrier from the chosen operator",
										By(uCochain, At(weightedCochainOperator, p, u)))
								})),
								Case(
									"The weighted map between degree modules is linear",
									Cite(codegeneracyLinear)))),
							Case(
								"The first coface followed by contraction is the identity",
								Derive(func(a *Argument) {
									a.Do(Simp(Fwd(cech_complex.SiteCechComplexTerms)))
									a.Show(
										"Evaluate the first face through the partition identity",
										Cite(firstFaceIdentity))
								})))),
						Case(
							"The other cofaces commute with contraction after shifting the index",
							Derive(func(a *Argument) {
								a.Do(Simp(Fwd(cech_complex.SiteCechComplexTerms)))
								a.Show(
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
				topology, sheaf Fact,
			) {
				positiveCechExactness := a.Have(
					"Every partitioned cover has exact Čech cochains in positive degrees",
					Statement{
						Binders: "∀U:set(A). " +
							"∀S:set(morphism_triple(A → bool, bool)). " +
							"∀e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). " +
							"∀n:num.",
						Hypotheses: []string{
							"S ∈ open_site_coverage(T, U)",
							"open_partition_operators(R, T, F, res, U, S, e)",
							"0 < n",
						},
						Conclusion: "cocycles(«cech»(S), n) = coboundaries(«cech»(S), n)",
					},
					Derive(func(a *Argument) {
						U := a.FixAs[Set[A]]("U")
						S := a.FixAs[Set[inclusion]]("S")
						e := a.FixAs[Fun[inclusion, Fun[Set[A], Fun[D, D]]]]("e")
						n := a.FixAs[Nat]("n")
						partitionedCover := a.Assume()
						modulePresheaf := a.Have(
							"The module sheaf supplies the underlying module presheaf",
							"module_site_presheaf(R, open_site(T), F, res)",
							By(sheaf, site.ModuleSheafPresheaf))
						coverInSite := a.Have(
							"Every covering arrow is a site morphism",
							"S ⊆ open_site(T).morphisms",
							Derive(func(a *Argument) {
								inCoverage := a.Have(
									"The family covers the given open",
									"S ∈ open_site_coverage(T, U)",
									By(partitionedCover))
								coverageReading := a.Simplified(inCoverage, Fwd(OpenSiteCoverageDef))
								a.Show(
									"Every arrow of the cover is an arrow of the open site",
									BySets(coverageReading))
							}))
						H, contraction := a.UnpackAs[Fun[Nat, Fun[Fun[openOverlapTuple, D], Fun[openOverlapTuple, D]]]](
							GroupPremises(
								partitionedCover,
								sheaf,
								topology,
								At(linearCodegeneracy, R, T, F, res, U, S, e)), "H")
						a.Show(
							"The contraction makes the Čech complex exact in degree n",
							By(
								modulePresheaf,
								coverInSite,
								partitionedCover,
								contraction,
								At(codegeneracyExactness, R, T, F, res, S, H, n)))
					}))
				a.Show(
					"The cochain contraction gives Čech and sheaf acyclicity",
					SplitConj(Case(
						"The Čech complex is exact in every positive degree",
						By(positiveCechExactness)),
						Case(
							"Partitions on every cover give vanishing Godement cohomology",
							Derive(func(a *Argument) {
								partitionsOnAllCovers := a.Assume()
								cechAcyclic := a.Have(
									"All covering families have exact positive Čech cochains",
									"cech_acyclic(R, open_site(T), open_site_coverage(T), F, res)",
									Derive(func(a *Argument) {
										a.Do(Unfold(godement_germ_families.CechAcyclicDef))
										U := a.FixAs[Set[A]]("U")
										S := a.FixAs[Set[inclusion]]("S")
										n := a.FixAs[Nat]("n")
										coveredDegree := a.Assume()
										e, partition := a.ObtainAs[Fun[inclusion, Fun[Set[A], Fun[D, D]]]](
											"Choose the partition operators for this cover",
											"∃e:(morphism_triple(A → bool, bool) → (A → bool) → D → D). "+
												"    open_partition_operators(R, T, F, res, U, S, e)",
											By(coveredDegree, At(partitionsOnAllCovers, U, S)))
										a.Show(
											"Partition operators on this cover make its Čech complex exact in degree n",
											By(coveredDegree, partition, At(positiveCechExactness, U, S, e, n)))
									}))
								decomposableCoverage := a.Have(
									"Open covers admit canonical overlap decompositions",
									"decomposable_coverage(open_site(T), open_site_coverage(T))",
									By(topology, At(OpenCoverOverlapComponents, T)))
								conservativePoints := a.Have(
									"Open-site points detect isomorphisms",
									"conservative_points(open_site(T), open_site_coverage(T), ⋃T, open_site_lifts, «push»)",
									By(topology, At(OpenSiteConservativePoints.Inst(TypeBinder.BindA[A](), TypeBinder.BindD[C]()), T)))
								a.Show(
									"The sheaf has vanishing positive Godement cohomology",
									By(
										decomposableCoverage,
										conservativePoints,
										sheaf,
										cechAcyclic,
										sheaf_cech_comparison.CechAcyclicIsAcyclic))
							}))))
			})
		}),
})}
