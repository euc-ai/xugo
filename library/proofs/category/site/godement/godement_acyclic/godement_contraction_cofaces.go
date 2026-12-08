package godement_acyclic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// godementContractionCofaces — lifting a contraction one degree by taking
// germs keeps the coface identities: the lifted map commutes with the initial
// cofaces and splits the last one.
var godementContractionCofaces = godementContractionCofacesThm{family.Add(registry.ProofEntry{
	Name: "godementContractionCofaces",
	Key:  "prop_96723720496ba12b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀S:(A → module_ops(B, E)). " +
			"∀s:(M → E → E). " +
			"∀T:(A → module_ops(B, H)). " +
			"∀t:(M → H → H). " +
			"∀L:(A → module_ops(B, G)). " +
			"∀l:(M → G → G). " +
			"∀α:(A → E → prod(I, Z) → set(prod(A, prod(Z, D)))). " +
			"∀β:(A → H → prod(I, Z) → set(prod(A, prod(Z, E)))). " +
			"∀γ:(A → G → prod(I, Z) → set(prod(A, prod(Z, H)))). " +
			"∀p:(A → E → D). " +
			"∀q:(A → H → E). " +
			"∀h:(A → G → H). " +
			"∀d:(num → A → D → E). " +
			"∀e:(num → A → E → H). " +
			"∀f:(num → A → H → G). " +
			"∀n:num.",
		Hypotheses: []string{
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"module_site_presheaf(R, C, S, s)",
			"module_site_presheaf(R, C, T, t)",
			"site_sheaf_map(R, C, S, s, F, res, p)",
			"site_sheaf_map(R, C, T, t, S, s, q)",
			"site_sheaf_map(R, C, L, l, T, t, h)",
			"∀j:num. j ≤ n ⇒ site_sheaf_map(R, C, F, res, S, s, d(j))",
			"∀j:num. j ≤ n + 1 ⇒ site_sheaf_map(R, C, S, s, T, t, e(j))",
			"∀j:num. j ≤ n + 1 + 1 ⇒ site_sheaf_map(R, C, T, t, L, l, f(j))",
			"site_sheaf_map(R, C, T, t, «familiesS», «restrictionS», β)",
			"∀U:A. U ∈ C.objects ⇒ injective_on(T(U).carrier, β(U))",
			"∀U:A. ∀y:H. U ∈ C.objects ∧ y ∈ T(U).carrier ⇒ α(U, q(U, y)) = «Tq»(U, β(U, y))",
			"∀U:A. ∀z:G. U ∈ C.objects ∧ z ∈ L(U).carrier ⇒ β(U, h(U, z)) = «Th»(U, γ(U, z))",
			"∀U:A. ∀x:E. U ∈ C.objects ∧ x ∈ S(U).carrier ⇒ β(U, e(0, U, x)) = «unitS»(U, x)",
			"∀U:A. ∀y:H. U ∈ C.objects ∧ y ∈ T(U).carrier ⇒ γ(U, f(0, U, y)) = «unitT»(U, y)",
			"∀j:num. ∀U:A. ∀x:E. " +
				"    j ≤ n ∧ U ∈ C.objects ∧ x ∈ S(U).carrier ⇒ β(U, e(j + 1, U, x)) = «Td»(j, U, α(U, x))",
			"∀j:num. ∀U:A. ∀y:H. " +
				"    j ≤ n + 1 ∧ U ∈ C.objects ∧ y ∈ T(U).carrier ⇒ γ(U, f(j + 1, U, y)) = «Te»(j, U, β(U, y))",
			"∀j:num. ∀U:A. ∀x:E. " +
				"    j ≤ n ∧ U ∈ C.objects ∧ x ∈ S(U).carrier ⇒ q(U, e(j, U, x)) = d(j, U, p(U, x))",
			"∀U:A. ∀x:E. U ∈ C.objects ∧ x ∈ S(U).carrier ⇒ q(U, e(n + 1, U, x)) = x",
		},
		Conclusion: "(∀j:num. ∀U:A. ∀y:H. " +
			"    j ≤ n + 1 ∧ U ∈ C.objects ∧ y ∈ T(U).carrier ⇒ h(U, f(j, U, y)) = e(j, U, q(U, y))) ∧ " +
			"(∀U:A. ∀y:H. U ∈ C.objects ∧ y ∈ T(U).carrier ⇒ h(U, f(n + 1 + 1, U, y)) = y)",
		Abbrev: Abbrev{
			{Name: "familiesS", Text: "godement_sheaf(C, X, P, a, S, s)"},
			{Name: "restrictionS", Text: "godement_sheaf_restriction(C, X, P, a, S, s)"},
			{Name: "Tq", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), F, res), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. F(W).carrier, res, p))"},
			{Name: "Th", Text: "λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), S, s), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. S(W).carrier, s, q))"},
			{Name: "Td", Text: "λj:num. λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), S, s), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. S(W).carrier, s, d(j)))"},
			{Name: "Te", Text: "λj:num. λW:A. " +
				"    indexed_module_map(godement_lifts(X, P, W), " +
				"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), T, t), " +
				"        λξ:prod(I, Z). site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. T(W).carrier, t, e(j)))"},
			{Name: "unitS", Text: "λV:A. λlocalSection:E. λξ:prod(I, Z). " +
				"    COND(ξ ∈ godement_lifts(X, P, V), " +
				"        site_germ(C, P(fst(ξ)), a(fst(ξ)), λW:A. S(W).carrier, s)(V, snd(ξ), localSection), " +
				"        site_stalk(C, P(fst(ξ)), a(fst(ξ)), S, s).zero)"},
			{Name: "unitT", Text: "λV:A. λlocalSection:H. λξ:prod(I, Z). " +
				"    COND(ξ ∈ godement_lifts(X, P, V), " +
				"        site_germ(C, P(fst(ξ)), a(fst(ξ)), λW:A. T(W).carrier, t)(V, snd(ξ), localSection), " +
				"        site_stalk(C, P(fst(ξ)), a(fst(ξ)), T, t).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		S *Arrow[A, ModuleOps[B, E]],
		s *Arrow2[M, E, E],
		T *Arrow[A, ModuleOps[B, H]],
		t *Arrow2[M, H, H],
		L *Arrow[A, ModuleOps[B, G]],
		l *Arrow2[M, G, G],
		_ *Arrow2[A, E, germFamily],
		β *Arrow2[A, H, Fun[pointLift, targetPointGerm]],
		_ *Arrow2[A, G, Fun[pointLift, Set[Prod[A, Prod[Z, H]]]]],
		p *Arrow2[A, E, D],
		q *Arrow2[A, H, E],
		h *Arrow2[A, G, H],
		_ *Expr[Fun3[Nat, A, D, E]],
		_ *Expr[Fun3[Nat, A, E, H]],
		_ *Expr[Fun3[Nat, A, H, G]],
		_ *Expr[Nat],
		points, presheafF, presheafS, presheafT, pMap, qMap, hMap, lowerCofaces, middleCofaces, upperCofaces Fact,
		betaMap, betaInjective, qInduced, hInduced, middleZero, upperZero, middleShifted, upperShifted Fact,
		qCommutes, qSplits Fact,
	) {
		type famS = Fun[pointLift, targetPointGerm]
		famSModule := b.TermAs[Fun[A, ModuleOps[B, famS]]]("«familiesS»")
		famSRes := b.TermAs[Fun2[M, famS, famS]]("«restrictionS»")
		one := b.TermAs[Nat]("n + 1")
		two := b.TermAs[Nat]("n + 1 + 1")
		reflects := b.Have(
			"the comparison β reflects equality on sections",
			"∀U:A. ∀x y:H. U ∈ C.objects ∧ x ∈ T(U).carrier ∧ y ∈ T(U).carrier ∧ β(U, x) = β(U, y) ⇒ x = y",
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				c.FixAs[H]("x")
				c.FixAs[H]("y")
				in := c.Assume()
				c.Show(
					"β is injective on the sections over each object",
					By(
						in,
						betaInjective.At(U),
						functions.InjectiveOnDef.At(c.TermAs[Set[H]]("T(U).carrier"), c.TermAs[Fun[H, famS]]("β(U)"))))
			}))
		upperFaces := b.Have(
			"h of an upper coface of a section is a section of T, read through the families of S",
			Statement{
				Binders: "∀j:num. ∀U:A. ∀y:H.",
				Hypotheses: []string{
					"j ≤ n + 1 + 1",
					"U ∈ C.objects",
					"y ∈ T(U).carrier",
				},
				Conclusion: "h(U, f(j, U, y)) ∈ T(U).carrier ∧ β(U, h(U, f(j, U, y))) = «Th»(U, γ(U, f(j, U, y)))",
			},
			Derive(func(c *Argument) {
				j, U, y := c.FixAs[Nat]("j"), c.FixAs[A]("U"), c.FixAs[H]("y")
				in := c.Assume()
				face := c.TermAs[G]("f(j, U, y)")
				image := c.Have(
					"the upper coface of y is a section of L",
					"f(j, U, y) ∈ L(U).carrier",
					By(
						in,
						upperCofaces.At(j),
						site.SiteSheafMapSections.At(
							R, C, T, t, L, l, c.TermAs[Fun2[A, H, G]]("f(j)"), U, y)))
				c.Show(
					"h carries it to a section of T, which β reads through the families of S",
					SplitConj(
						Case(
							"a section of T",
							By(in, image, hMap, site.SiteSheafMapSections.At(R, C, L, l, T, t, h, U, face))),
						Case(
							"read through the families of S",
							By(in, image, hInduced.At(U, face))),
					))
			}))
		b.Show(
			"the next contraction commutes with the initial cofaces and splits the final one",
			SplitConj(
				Case(
					"the initial cofaces commute",
					Derive(func(c *Argument) {
						j, U, y := c.FixAs[Nat]("j"), c.FixAs[A]("U"), c.FixAs[H]("y")
						in := c.Assume()
						bound := c.Have(
							"the coface is in the upper range",
							"j ≤ n + 1 + 1",
							ByArith(in))
						left := c.Conjuncts(
							GroupPremises(bound, in, upperFaces.At(j, U, y)),
							"h of the j-th upper coface of y is a section of T",
							"which β reads through the families of S")
						lowerIn := c.Have(
							"the contraction of the input is a section of S",
							"q(U, y) ∈ S(U).carrier",
							By(in, qMap, site.SiteSheafMapSections.At(R, C, T, t, S, s, q, U, y)))
						rightIn := c.Have(
							"the middle coface of the contracted input is a section of T",
							"e(j, U, q(U, y)) ∈ T(U).carrier",
							By(
								in,
								lowerIn,
								middleCofaces.At(j),
								site.SiteSheafMapSections.At(
									R, C, S, s, T, t, c.TermAs[Fun2[A, E, H]]("e(j)"), U, c.TermAs[E]("q(U, y)"))))
						equal := c.Have(
							"the two paths have the same family under the comparison",
							"β(U, h(U, f(j, U, y))) = β(U, e(j, U, q(U, y)))",
							Derive(func(c *Argument) {
								c.Cases(c.Term("j = 0"))
								c.When(
									"the initial coface is the natural unit",
									func(c *Argument, zero Fact) {
										u := c.Have(
											"the first upper coface reads the section germs",
											"γ(U, f(0, U, y)) = «unitT»(U, y)",
											By(in, upperZero.At(U, y)))
										v := c.Have(
											"the first middle coface reads the section germs of the contracted section",
											"β(U, e(0, U, q(U, y))) = «unitS»(U, q(U, y))",
											By(in, lowerIn, middleZero.At(U, c.TermAs[E]("q(U, y)"))))
										w := c.Have(
											"taking section germs commutes with the contraction",
											"«Th»(U, «unitT»(U, y)) = «unitS»(U, q(U, y))",
											By(
												in,
												points,
												presheafT,
												presheafS,
												qMap,
												godement_germ_families.GodementFamiliesUnitSquare.At(
													R, C, J, X, P, a, T, t, S, s, q, U, y)))
										c.Show(
											"both paths read the germs of the contracted section",
											Simp(Fwd(left[1]), Fwd(zero), Fwd(u), Fwd(v), Fwd(w)),
											Basic())
									})
								c.Otherwise(
									"the positive coface is induced from the preceding one",
									func(c *Argument, nz Fact) {
										k := c.TermAs[Nat]("j - 1")
										kIn := c.Have(
											"the preceding index is admissible",
											"j - 1 ≤ n ∧ j - 1 ≤ n + 1",
											ByArith(in, nz))
										index := c.Have(
											"the preceding index advances to j",
											"j - 1 + 1 = j",
											ByArith(nz))
										up := c.Have(
											"the upper coface reads the middle map on germs",
											"γ(U, f(j, U, y)) = «Te»(j - 1, U, β(U, y))",
											By(in, kIn, index, upperShifted.At(k, U, y)))
										mid := c.Have(
											"the middle coface reads the lower map on germs",
											"β(U, e(j, U, q(U, y))) = «Td»(j - 1, U, α(U, q(U, y)))",
											By(in, lowerIn, kIn, index, middleShifted.At(k, U, c.TermAs[E]("q(U, y)"))))
										qRead := c.Have(
											"the lower contraction reads the map on germs",
											"α(U, q(U, y)) = «Tq»(U, β(U, y))",
											By(in, qInduced.At(U, y)))
										family := c.Have(
											"the input reads a germ family of S",
											"β(U, y) ∈ «familiesS»(U).carrier",
											By(in, betaMap, site.SiteSheafMapSections.At(R, C, T, t, famSModule, famSRes, β, U, y)))
										lowerSquare := c.Have(
											"the preceding cofaces commute with the contraction",
											"∀W:A. ∀x:E. W ∈ C.objects ∧ x ∈ S(W).carrier ⇒ q(W, e(j - 1, W, x)) = d(j - 1, W, p(W, x))",
											Derive(func(c *Argument) {
												W, x := c.FixAs[A]("W"), c.FixAs[E]("x")
												c.Show(
													"specialize the preceding square",
													By(c.Assume(), kIn, qCommutes.At(k, W, x)))
											}))
										maps := c.Have(
											"both preceding cofaces are natural maps",
											"site_sheaf_map(R, C, F, res, S, s, d(j - 1)) ∧ site_sheaf_map(R, C, S, s, T, t, e(j - 1))",
											By(kIn, lowerCofaces.At(k), middleCofaces.At(k)))
										induced := c.Have(
											"the maps of germ families preserve the preceding square",
											"«Th»(U, «Te»(j - 1, U, β(U, y))) = «Td»(j - 1, U, «Tq»(U, β(U, y)))",
											By(
												points,
												presheafF,
												presheafS,
												presheafT,
												pMap,
												qMap,
												maps,
												lowerSquare,
												family,
												godement_germ_families.GodementFamiliesSquare.At(
													R,
													C,
													J,
													X,
													P,
													a,
													S,
													s,
													T,
													t,
													F,
													res,
													S,
													s,
													c.TermAs[Fun2[A, E, H]]("e(j - 1)"),
													q,
													p,
													c.TermAs[Fun2[A, D, E]]("d(j - 1)"),
													U,
													c.TermAs[famS]("β(U, y)"))))
										c.Show(
											"both comparison values agree by the induced square",
											Simp(Fwd(left[1]), Fwd(up), Fwd(mid), Fwd(qRead), Fwd(induced)),
											Basic())
									})
							}))
						c.Show(
							"the comparison reflects the coface identity",
							By(
								in,
								left[0],
								rightIn,
								equal,
								reflects.At(U, c.TermAs[H]("h(U, f(j, U, y))"), c.TermAs[H]("e(j, U, q(U, y))"))))
					})),
				Case(
					"the final coface splits",
					Derive(func(c *Argument) {
						U, y := c.FixAs[A]("U"), c.FixAs[H]("y")
						in := c.Assume()
						lastBound := c.Have(
							"the last indices are admissible",
							"n + 1 + 1 ≤ n + 1 + 1 ∧ n + 1 ≤ n + 1",
							ByArith())
						left := c.Conjuncts(
							GroupPremises(lastBound, in, upperFaces.At(two, U, y)),
							"h of the last upper coface of y is a section of T",
							"which β reads through the families of S")
						up := c.Have(
							"the last upper coface is induced by the last middle coface",
							"γ(U, f(n + 1 + 1, U, y)) = «Te»(n + 1, U, β(U, y))",
							By(in, lastBound, upperShifted.At(one, U, y)))
						family := c.Have(
							"the input reads a germ family of S",
							"β(U, y) ∈ «familiesS»(U).carrier",
							By(in, betaMap, site.SiteSheafMapSections.At(R, C, T, t, famSModule, famSRes, β, U, y)))
						identity := c.Have(
							"the identity on S is a map of presheaves",
							"site_sheaf_map(R, C, S, s, S, s, λU:A. λx:E. x)",
							By(presheafS, site.SiteSheafMapIdentity.At(R, C, S, s)))
						id := c.TermAs[Fun2[A, E, E]]("λU:A. λx:E. x")
						fam := c.TermAs[famS]("β(U, y)")
						fixed := c.Have(
							"the pointwise identity on S induces the identity on its germ families",
							"(λW:A. "+
								"    indexed_module_map(godement_lifts(X, P, W), "+
								"        λξ:prod(I, Z). site_stalk(C, P(fst(ξ)), a(fst(ξ)), S, s), "+
								"        λξ:prod(I, Z). "+
								"            site_stalk_map(C, P(fst(ξ)), a(fst(ξ)), λW:A. S(W).carrier, s, λU:A. λx:E. x)))(U, "+
								"    β(U, y)) = "+
								"β(U, y)",
							By(
								points,
								presheafS,
								family,
								godement_germ_families.GodementFamiliesIdentity.At(R, C, J, X, P, a, S, s, U, fam)))
						induced := c.Have(
							"the two middle maps compose to the identity on germ families",
							"«Th»(U, «Te»(n + 1, U, β(U, y))) = β(U, y)",
							By(
								points,
								presheafS,
								presheafT,
								qMap,
								lastBound,
								middleCofaces.At(one),
								identity,
								qSplits,
								family,
								fixed,
								godement_germ_families.GodementFamiliesSquare.At(
									R, C, J, X, P, a, S, s, T, t, S, s, S, s, c.TermAs[Fun2[A, E, H]]("e(n + 1)"), q, id, id, U, fam)))
						equal := c.Have(
							"the comparison sends the contracted last coface back to the input family",
							"β(U, h(U, f(n + 1 + 1, U, y))) = β(U, y)",
							Simp(Fwd(left[1]), Fwd(up), Fwd(induced)),
							Basic())
						c.Show(
							"injectivity of the comparison gives the desired class",
							By(in, left[0], equal, reflects.At(U, c.TermAs[H]("h(U, f(n + 1 + 1, U, y))"), y)))
					})),
			))
	}),
})}
