package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogConfigurations — the configurations of the new knit over an old configuration T are
// exactly the expansions of the choices of one alternative for every part of T, one configuration
// for each choice, when the parts P are the one way to cut T into disjoint descriptors. A new
// configuration over T is whole windows of distinct tags with disjoint descriptors covering T
// (CatalogBack); those descriptors decompose T, so they are P, and the configuration expands the
// choice of its window over each part. The expansion of a choice is a new configuration over T
// (CatalogExpand), and it has a record over every part, at the chosen alternative.
var CatalogConfigurations = catalogConfigurationsThm{family.Add(registry.ProofEntry{
	Name: "CatalogConfigurations",
	Key:  "prop_e1ddcdf8e23c9fef",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀y:(num → num). " +
			"∀T:set(A). " +
			"∀P:set(C).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"finite(X₀)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    port_window(U(x), τ(x), s(x), b(x)) ∧ injective_on(U(x), ρ(x)) ∧ image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
			"T ∈ disk_configurations(R, n, t, β, κ, y)",
			"∀D:set(C). " +
				"    D ⊆ X₀ ∧ " +
				"    (∀x z:C. x ∈ D ∧ z ∈ D ∧ x ≠ z ⇒ disjoint(«rows»(x), «rows»(z))) ∧ " +
				"    ⋃image(«rows», D) = T ⇔ " +
				"    D = P",
		},
		Conclusion: "{S:set(prod(prod(C, num), num)) | " +
			"    S ∈ " +
			"    disk_configurations(disk_catalog_records(X₀, Γ), " +
			"        n, " +
			"        «new terminal», " +
			"        «new bit», " +
			"        «new socket», " +
			"        y) ∧ " +
			"    «back»(S) = T} = " +
			"image(«expand», «choices») ∧ " +
			"injective_on(«choices», «expand»)",
		Abbrev: Abbrev{
			{Name: "rows", Text: "λx:C. image(ρ(x), U(x))"},
			{Name: "back", Text: "λQ:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). «rows»(fst(fst(r))), Q)"},
			{Name: "choices", Text: "indexed_functions(P, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "expand", Text: "λj:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ P ∧ snd(fst(r)) = j(fst(fst(r)))}"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t, β *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, CatalogDart, CatalogDart],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, CatalogDart],
			ρ *Arrow2[C, Nat, A],
			Γ *Arrow[C, DiskAlternatives[B]],
			y *Arrow[Nat, Nat],
			T *Expr[Set[A]],
			P *Expr[Set[C]],
			knit, finiteR, finiteX, descriptors, oldInside, catalog, configured, unique Fact,
		) {
			choices := a.TermAs[Set[Fun[C, Nat]]]("«choices»")
			expand := a.TermAs[Fun[Fun[C, Nat], Set[Prod[Prod[C, Nat], Nat]]]]("«expand»")
			noIndex := a.TermAs[Fun[C, Nat]]("λx:C. 0")
			indices := a.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}")
			partition := a.Have(
				"P decomposes T into descriptors",
				"P ⊆ X₀ ∧ (∀x z:C. x ∈ P ∧ z ∈ P ∧ x ≠ z ⇒ disjoint(«rows»(x), «rows»(z))) ∧ ⋃image(«rows», P) = T",
				By(unique.At(P)))
			parts := a.Conjuncts(
				partition,
				"the parts are descriptors",
				"distinct parts are disjoint",
				"and they cover T")
			partsIn, partsApart, partsCover := parts[0], parts[1], parts[2]
			over := a.Have(
				"a new configuration over T is the expansion of a choice",
				Statement{
					Binders: "∀S:set(prod(prod(C, num), num)).",
					Hypotheses: []string{
						"S ∈ " +
							"disk_configurations(disk_catalog_records(X₀, Γ), n, «new terminal», «new bit», «new socket», y)",
						"«back»(S) = T",
					},
					Conclusion: "∃j:(C → num). j ∈ «choices» ∧ S = «expand»(j)",
				},
				Derive(func(p *Argument) {
					S := p.FixAs[Set[Prod[Prod[C, Nat], Nat]]]("S")
					given := p.Conjuncts(
						p.Assume(),
						"S is a new configuration",
						"over T")
					configured, overT := given[0], given[1]
					back := p.Conjuncts(
						GroupPremises(
							knit,
							finiteR,
							finiteX,
							descriptors,
							oldInside,
							catalog,
							configured,
							At(CatalogBack, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, y, S)),
						"the old records of S form an old configuration",
						"distinct windows of S hold disjoint records",
						"and S takes whole windows")
					backDisjoint, backWhole := back[1], back[2]
					descriptorsOfS := p.TermAs[Set[C]]("image(fst, image(fst, S))")
					inX := p.Have(
						"the descriptors of the windows of S are descriptors",
						"image(fst, image(fst, S)) ⊆ X₀",
						BySets(configured))
					apartOfS := p.Have(
						"distinct descriptors of windows of S are disjoint",
						Statement{
							Binders: "∀x z:C.",
							Hypotheses: []string{
								"x ∈ image(fst, image(fst, S))",
								"z ∈ image(fst, image(fst, S))",
								"x ≠ z",
							},
							Conclusion: "disjoint(«rows»(x), «rows»(z))",
						},
						Derive(func(q *Argument) {
							q.FixAs[C]("x")
							q.FixAs[C]("z")
							distinct := q.Assume()
							_, _, held := q.Obtain2As[Prod[C, Nat], Prod[C, Nat]](
								"they are the descriptors of windows w₁ and w₂ of S",
								"∃w₁ w₂:prod(C, num). w₁ ∈ image(fst, S) ∧ w₂ ∈ image(fst, S) ∧ fst(w₁) = x ∧ fst(w₂) = z",
								BySets(distinct))
							q.Show(
								"distinct windows of S hold disjoint records",
								By(backDisjoint, distinct, held))
						}))
					coverOfS := p.Have(
						"they cover T",
						"⋃image(«rows», image(fst, image(fst, S))) = T",
						BySets(overT))
					isP := p.Have(
						"so they are the parts P",
						"image(fst, image(fst, S)) = P",
						By(unique.At(descriptorsOfS), inX, apartOfS, coverOfS))
					pick := p.Have(
						"every part is the descriptor of a window of S",
						"∀x:C. x ∈ P ⇒ (∃i:num. i ∈ {i:num | i < Γ(x).count} ∧ (x, i) ∈ image(fst, S))",
						BySets(isP, configured, pairs.PairEta))
					j, chosen := p.ObtainAs[Fun[C, Nat]](
						"choose that window's alternative for every part",
						"∃j:(C → num). j ∈ «choices» ∧ (∀x:C. x ∈ P ⇒ (x, j(x)) ∈ image(fst, S))",
						By(
							pick,
							indexed_functions.IndexedChoice.At(
								P,
								noIndex,
								indices,
								p.TermAs[Fun2[C, Nat, Bool]]("λx:C. λi:num. (x, i) ∈ image(fst, S)"))))
					p.Take(j)
					sameWindow := p.Have(
						"the one window of S over each part is the chosen one",
						"∀w:prod(C, num). w ∈ image(fst, S) ⇒ snd(w) = j(fst(w))",
						Derive(func(q *Argument) {
							w := q.FixAs[Prod[C, Nat]]("w")
							inS := q.Assume()
							descriptor := q.TermAs[C]("fst(w)")
							chosenWindow := q.TermAs[Prod[C, Nat]]("(fst(w), j(fst(w)))")
							facts := q.Have(
								"its descriptor is a part, and the chosen window over it is a window of S",
								"fst(w) ∈ P ∧ fst(w) ∈ X₀ ∧ (fst(w), j(fst(w))) ∈ image(fst, S)",
								BySets(isP, inS, chosen, partition))
							q.Cases(q.TermAs[Bool]("w = (fst(w), j(fst(w)))"))
							q.When(
								"w is the chosen window",
								func(e *Argument, same Fact) {
									e.Show(
										"so its index is the chosen one",
										By(Normalized, same, pairs.Snd.At(descriptor, e.TermAs[Nat]("j(fst(w))"))))
								})
							q.Otherwise(
								"w is another window over the same part",
								func(e *Argument, other Fact) {
									selfApart := e.Have(
										"then the two hold disjoint records, though they hold the same ones",
										"disjoint(«rows»(fst(w)), «rows»(fst(w)))",
										By(
											backDisjoint.At(w, chosenWindow),
											other,
											inS,
											facts,
											pairs.Fst.At(descriptor, e.TermAs[Nat]("j(fst(w))"))))
									emptyRows := e.Have(
										"so the descriptor holds no old record",
										"«rows»(fst(w)) = ∅",
										BySets(selfApart))
									others := e.TermAs[Set[C]]("{z:C | z ∈ P ∧ z ≠ fst(w)}")
									smaller := e.Have(
										"then the other parts still cut T into disjoint descriptors",
										"{z:C | z ∈ P ∧ z ≠ fst(w)} ⊆ X₀ ∧ "+
											"(∀x z:C. "+
											"    x ∈ {z:C | z ∈ P ∧ z ≠ fst(w)} ∧ z ∈ {z:C | z ∈ P ∧ z ≠ fst(w)} ∧ x ≠ z ⇒ "+
											"    disjoint(«rows»(x), «rows»(z))) ∧ "+
											"⋃image(«rows», {z:C | z ∈ P ∧ z ≠ fst(w)}) = T",
										BySets(emptyRows, partsIn, partsApart, partsCover))
									same := e.Have(
										"so they are all the parts, the decomposition being unique",
										"{z:C | z ∈ P ∧ z ≠ fst(w)} = P",
										By(smaller, unique.At(others)))
									e.Show(
										"which is impossible, fst(w) being a part",
										BySets(same, facts))
								})
						}))
					p.Show(
						"S is the expansion of j",
						BySets(sameWindow, backWhole, isP, configured, chosen, pairs.PairEta))
				}))
			under := a.Have(
				"the expansion of a choice is a new configuration over T",
				Statement{
					Binders: "∀j:(C → num).",
					Hypotheses: []string{
						"j ∈ «choices»",
					},
					Conclusion: "«expand»(j) ∈ " +
						"disk_configurations(disk_catalog_records(X₀, Γ), " +
						"    n, " +
						"    «new terminal», " +
						"    «new bit», " +
						"    «new socket», " +
						"    y) ∧ " +
						"«back»(«expand»(j)) = T",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Fun[C, Nat]]("j")
					inChoices := p.Assume()
					p.Show(
						"one alternative per part",
						By(
							finiteR,
							finiteX,
							descriptors,
							oldInside,
							catalog,
							configured,
							partsIn,
							partsApart,
							partsCover,
							inChoices,
							At(CatalogExpand, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, y, T, P, j)))
				}))
			everyPart := a.Have(
				"every part is the descriptor of a record of each expansion",
				Statement{
					Binders: "∀j:(C → num). ∀x:C.",
					Hypotheses: []string{
						"j ∈ «choices»",
						"x ∈ P",
					},
					Conclusion: "∃r:prod(prod(C, num), num). r ∈ «expand»(j) ∧ fst(fst(r)) = x",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Fun[C, Nat]]("j")
					x := p.FixAs[C]("x")
					given := p.Assume()
					tag := p.TermAs[Prod[C, Nat]]("(x, j(x))")
					index := p.TermAs[Nat]("j(x)")
					isTag := p.Have(
						"the chosen alternative of x is a tag",
						"(x, j(x)) ∈ disk_catalog_tags(X₀, Γ)",
						BySets(
							given,
							partsIn,
							indexed_functions.IndexedFunctionsCoordinate.At(P, noIndex, indices, x, j),
							pairs.Fst,
							pairs.Snd))
					u, inWindow := p.ObtainAs[Nat](
						"whose window has a vertex u",
						"∃u:num. u ∈ Γ(x).window(j(x))",
						BySets(
							At(Read(DiskCatalogWindows, catalog), x, index),
							isTag,
							pairs.Fst.At(x, index),
							pairs.Snd.At(x, index)))
					p.Take(p.TermAs[Prod[Prod[C, Nat], Nat]]("((x, j(x)), u)"))
					p.Show(
						"((x, j(x)), u) is a record of «expand»(j) over x",
						BySets(
							inWindow,
							isTag,
							given,
							pairs.Fst.At(x, index),
							pairs.Snd.At(x, index),
							pairs.Fst.At(tag, u),
							pairs.Snd.At(tag, u)))
				}))
			a.Show(
				"the expansions of the choices are the new configurations over T, one for each choice",
				SplitConj(
					Case(
						"the new configurations over T are the expansions of the choices",
						Derive(func(p *Argument) {
							lhs := p.TermAs[Set[Set[Prod[Prod[C, Nat], Nat]]]](
								"{S:set(prod(prod(C, num), num)) | " +
									"    S ∈ " +
									"    disk_configurations(disk_catalog_records(X₀, Γ), " +
									"        n, " +
									"        «new terminal», " +
									"        «new bit», " +
									"        «new socket», " +
									"        y) ∧ " +
									"    «back»(S) = T}")
							rhs := p.TermAs[Set[Set[Prod[Prod[C, Nat], Nat]]]]("image(«expand», «choices»)")
							members := p.Have(
								"a set of new records is one exactly when it is the other",
								"∀S:set(prod(prod(C, num), num)). "+
									"    S ∈ "+
									"    {S:set(prod(prod(C, num), num)) | "+
									"        S ∈ "+
									"        disk_configurations(disk_catalog_records(X₀, Γ), "+
									"            n, "+
									"            «new terminal», "+
									"            «new bit», "+
									"            «new socket», "+
									"            y) ∧ "+
									"        «back»(S) = T} ⇔ "+
									"    S ∈ image(«expand», «choices»)",
								Derive(func(q *Argument) {
									S := q.FixAs[Set[Prod[Prod[C, Nat], Nat]]]("S")
									q.Iff()
									q.Forward(
										"a new configuration over T expands a choice",
										func(e *Argument, member Fact) {
											e.Show(
												"S is in the image",
												By(over.At(S), member, set_basic.InImage.At(expand, choices, S)))
										})
									q.Backward(
										"an expansion of a choice is a new configuration over T",
										func(e *Argument, member Fact) {
											j, expanded := e.ObtainAs[Fun[C, Nat]](
												"S expands a choice j",
												"∃j:(C → num). j ∈ «choices» ∧ S = «expand»(j)",
												By(member, set_basic.InImage.At(expand, choices, S)))
											facts := e.Conjuncts(
												expanded,
												"j is a choice",
												"and S is its expansion")
											isChoice, isExpansion := facts[0], facts[1]
											e.Do(isExpansion.Rw())
											e.Show(
												"which is a new configuration over T",
												By(under.At(j), isChoice))
										})
								}))
							p.Show(
								"the two sets have the same members",
								By(members, set_basic.Extension.At(lhs, rhs)))
						})),
					Case(
						"and distinct choices have distinct expansions",
						Derive(func(p *Argument) {
							p.Do(Simp(Fwd(functions.InjectiveOnDef)))
							j1 := p.FixAs[Fun[C, Nat]]("j₁")
							j2 := p.FixAs[Fun[C, Nat]]("j₂")
							given := p.Assume()
							pointwise := p.Have(
								"two choices with one expansion pick one alternative for every part",
								"∀x:C. x ∈ P ⇒ j₁(x) = j₂(x)",
								Derive(func(q *Argument) {
									x := q.FixAs[C]("x")
									inP := q.Assume()
									_, onRecord := q.ObtainAs[Prod[Prod[C, Nat], Nat]](
										"the expansion of j₁ has a record r over x",
										"∃r:prod(prod(C, num), num). r ∈ «expand»(j₁) ∧ fst(fst(r)) = x",
										By(everyPart.At(j1, x), inP, given))
									q.Show(
										"its index is j₁(x), and as a record of the expansion of j₂ it is j₂(x)",
										BySets(onRecord, given))
								}))
							p.Show(
								"so they agree as choices",
								By(pointwise, given, indexed_functions.IndexedFunctionsExtensional.At(P, noIndex, indices, j1, j2)))
						}))))
		}),
})}
