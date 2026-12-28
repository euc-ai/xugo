package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogExpand — one alternative chosen for every part of an old configuration T gives a new
// configuration over T: when T is cut into disjoint parts P whose union is T, the records of the
// chosen windows balance, have one root and show the input bits, and the old records they cover
// are T. The chosen windows place each record of T once and no other (the parts being disjoint), so
// the new records of the chosen windows balance exactly when T does, with as many roots
// (CatalogPlacementBalance), and the new windows observe the terminals the old ones observe.
var CatalogExpand = catalogExpandThm{family.Add(registry.ProofEntry{
	Name: "CatalogExpand",
	Key:  "prop_f0ad6c4089dd397",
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
			"∀P:set(C). " +
			"∀j:(C → num).",
		Hypotheses: []string{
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
			"P ⊆ X₀",
			"∀x z:C. x ∈ P ∧ z ∈ P ∧ x ≠ z ⇒ disjoint(«rows»(x), «rows»(z))",
			"⋃image(«rows», P) = T",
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
		Abbrev: Abbrev{
			{Name: "rows", Text: "λx:C. image(ρ(x), U(x))"},
			{Name: "back", Text: "λQ:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). «rows»(fst(fst(r))), Q)"},
			{Name: "chosen", Text: "{w:prod(C, num) | fst(w) ∈ P ∧ snd(w) = j(fst(w))}"},
			{Name: "placed", Text: "λa:A. " +
				"    Σ_{w∈disk_catalog_tags(X₀, Γ)} COND(w ∈ «chosen», 1, 0) * " +
				"    card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a})"},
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
			j *Arrow[C, Nat],
			finiteR, finiteX, descriptors, oldInside, catalog, configured, partsIn, apart, covers, chosen Fact,
		) {
			observed := readObserved(a, Read(DiskCatalogTerminals, catalog))
			old := a.Conjuncts(
				a.Unfolded(configured, disk_knit.DiskConfigurationsDef),
				"T is a set of old records",
				"its sockets balance",
				"it has one root",
				"and it shows the input bits")
			inR, balancedT, oneRootT, showsT := old[0], old[1], old[2], old[3]
			tags := a.TermAs[Set[Prod[C, Nat]]]("disk_catalog_tags(X₀, Γ)")
			chosenTags := a.Have(
				"the chosen alternative of a part is a tag",
				"∀x:C. x ∈ P ⇒ (x, j(x)) ∈ disk_catalog_tags(X₀, Γ)",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					inP := p.Assume()
					p.Show(
						"j picks an index below Γ(x).count on P",
						BySets(
							inP,
							chosen,
							partsIn,
							indexed_functions.IndexedFunctionsCoordinate.At(
								P,
								p.TermAs[Fun[C, Nat]]("λx:C. 0"),
								p.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}"),
								x,
								j),
							pairs.Fst,
							pairs.Snd))
				}))
			alternatives := a.Have(
				"the alternatives are windows",
				Statement{
					Binders: "∀x:C. ∀i:num.",
					Hypotheses: []string{
						"x ∈ X₀",
						"i < Γ(x).count",
					},
					Conclusion: "port_window(Γ(x).window(i), Γ(x).map(i), s(x), Γ(x).stub(i))",
				},
				By(Read(DiskCatalogWindows, catalog)))
			finiteAlternatives := a.Have(
				"so the window of each alternative is finite",
				"∀x:C. ∀i:num. x ∈ X₀ ∧ i < Γ(x).count ⇒ finite(Γ(x).window(i))",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					i := p.FixAs[Nat]("i")
					given := p.Assume()
					p.Show(
						"a port map lives on a finite set",
						By(given, alternatives.At(x, i), port_map.PortWindowDef, port_map.PortMapFinite))
				}))
			finiteTags := a.Conjuncts(
				GroupPremises(finiteX, finiteAlternatives, At(CatalogRecordsFinite, X0, Γ)),
				"there are finitely many tags",
				"and finitely many records")[0]
			// The chosen windows place each record of T once and no other.
			placedOnce := a.Have(
				"a descriptor's layout places each of its records at one vertex",
				"∀x:C. ∀a:A. x ∈ X₀ ⇒ card({u:num | u ∈ U(x) ∧ ρ(x, u) = a}) = COND(a ∈ «rows»(x), 1, 0)",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					p.FixAs[A]("a")
					inX := p.Assume()
					p.Cases(p.TermAs[Bool]("a ∈ «rows»(x)"))
					p.When(
						"a is a record of x",
						func(e *Argument, hit Fact) {
							v, at := e.ObtainAs[Nat](
								"a sits at a vertex v of x",
								"∃v:num. v ∈ U(x) ∧ ρ(x, v) = a",
								BySets(hit))
							oneToOne := e.Have(
								"the layout of x is one-to-one",
								"injective_on(U(x), ρ(x))",
								By(descriptors.At(x), inX))
							single := e.Have(
								"so v is the one vertex placing a",
								"{u:num | u ∈ U(x) ∧ ρ(x, u) = a} = {v}",
								BySets(oneToOne, at, functions.InjectiveOnDef))
							e.Show(
								"a is placed once",
								ByArith(single, hit, cardinality.CardSing.At(v)))
						})
					p.Otherwise(
						"a is not a record of x",
						func(e *Argument, miss Fact) {
							none := e.Have(
								"no vertex places a",
								"{u:num | u ∈ U(x) ∧ ρ(x, u) = a} = ∅",
								BySets(miss))
							e.Show(
								"a is not placed",
								ByArith(miss, none, cardinality.CardClauses))
						})
				}))
			copiesOfT := a.Have(
				"the chosen windows place an old record once if it is in T, and never otherwise",
				"∀a:A. a ∈ R ⇒ «placed»(a) = COND(a ∈ T, 1, 0)",
				Derive(func(p *Argument) {
					record := p.FixAs[A]("a")
					p.Assume()
					termwise := p.Have(
						"tag by tag",
						Statement{
							Binders: "∀w:prod(C, num).",
							Hypotheses: []string{
								"w ∈ disk_catalog_tags(X₀, Γ)",
							},
							Conclusion: "COND(w ∈ «chosen», 1, 0) * card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a}) = " +
								"COND(w ∈ «chosen» ∧ a ∈ «rows»(fst(w)), 1, 0)",
						},
						Derive(func(q *Argument) {
							q.FixAs[Prod[C, Nat]]("w")
							inTags := q.Assume()
							descriptor := q.Have(
								"the descriptor of a tag is in X₀",
								"fst(w) ∈ X₀",
								BySets(inTags))
							q.Show(
								"its layout places a once if it holds it",
								ByArith(placedOnce.At(q.TermAs[C]("fst(w)"), record), descriptor))
						}))
					counted := p.Have(
						"so «placed»(a) counts the chosen tags whose descriptor holds a",
						"«placed»(a) = "+
							"card({w:prod(C, num) | w ∈ disk_catalog_tags(X₀, Γ) ∧ (w ∈ «chosen» ∧ a ∈ «rows»(fst(w)))})",
						By(
							finiteTags,
							termwise,
							nat_sum.Congruence.At(
								tags,
								p.TermAs[Fun[Prod[C, Nat], Nat]](
									"λw:prod(C, num). COND(w ∈ «chosen», 1, 0) * card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a})"),
								p.TermAs[Fun[Prod[C, Nat], Nat]](
									"λw:prod(C, num). COND(w ∈ «chosen» ∧ a ∈ «rows»(fst(w)), 1, 0)")),
							nat_sum.CountByIndicator.At(
								tags,
								p.TermAs[Fun[Prod[C, Nat], Bool]]("λw:prod(C, num). w ∈ «chosen» ∧ a ∈ «rows»(fst(w))"))))
					p.Cases(p.TermAs[Bool]("a ∈ T"))
					p.When(
						"a is in T",
						func(e *Argument, inT Fact) {
							x, part := e.ObtainAs[C](
								"a lies in a part x of T",
								"∃x:C. x ∈ P ∧ a ∈ «rows»(x)",
								BySets(covers, inT))
							only := e.Have(
								"the parts being disjoint, the chosen tag of x is the one tag counted",
								"{w:prod(C, num) | w ∈ disk_catalog_tags(X₀, Γ) ∧ (w ∈ «chosen» ∧ a ∈ «rows»(fst(w)))} = "+
									"{(x, j(x))}",
								BySets(apart, chosenTags.At(x), part, set_algebra.InDisjoint, pairs.PairEta, pairs.Fst, pairs.Snd))
							e.Show(
								"so a is placed once",
								ByArith(only, counted, inT, cardinality.CardSing))
						})
					p.Otherwise(
						"a is not in T",
						func(e *Argument, notT Fact) {
							none := e.Have(
								"no chosen tag holds a, the parts lying in T",
								"{w:prod(C, num) | w ∈ disk_catalog_tags(X₀, Γ) ∧ (w ∈ «chosen» ∧ a ∈ «rows»(fst(w)))} = ∅",
								BySets(notT, covers))
							e.Show(
								"so a is not placed",
								ByArith(notT, none, counted, cardinality.CardClauses))
						})
				}))
			// T balances with one root, so the records of the chosen windows do.
			layouts := a.Have(
				"a descriptor's window is a window laid out on old records",
				"∀x:C. x ∈ X₀ ⇒ port_window(U(x), τ(x), s(x), b(x)) ∧ image(ρ(x), U(x)) ⊆ R",
				By(descriptors))
			placed := a.Conjuncts(
				GroupPremises(
					finiteR,
					finiteX,
					layouts,
					oldInside,
					alternatives,
					Read(DiskCatalogJoined, catalog),
					Read(DiskCatalogStubs, catalog),
					Read(DiskCatalogRoots, catalog),
					inR,
					copiesOfT,
					At(
						CatalogPlacementBalance, R, κ, t, X0, U, τ, s, b, ρ, Γ, a.TermAs[Set[CatalogTag]]("«chosen»"), T)),
				"the records of the chosen windows balance exactly when T does",
				"and have as many roots as T")
			placedBalance, placedRoots := placed[0], placed[1]
			expandChosen := a.Have(
				"«expand»(j) holds the records of the chosen windows",
				"«expand»(j) = {r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ «chosen»}",
				BySets())
			expandBalanced := a.Have(
				"so «expand»(j) balances, as T does",
				"disk_balanced(«expand»(j), «new socket», λr:prod(prod(C, num), num). 1)",
				expandChosen.Rw(),
				By(placedBalance, balancedT))
			expandRoots := a.Have(
				"and has one root, as T does",
				"card({r:prod(prod(C, num), num) | r ∈ «expand»(j) ∧ «new terminal»(r) = 1}) = 1",
				expandChosen.Rw(),
				By(placedRoots, oneRootT))
			// The input bits.
			expandShows := a.Have(
				"and «expand»(j) shows the input bits, the new windows observing what the old ones do",
				Statement{
					Binders: "∀r:prod(prod(C, num), num). ∀z:num.",
					Hypotheses: []string{
						"r ∈ «expand»(j)",
						"z < n",
						"«new terminal»(r) = z + 1",
					},
					Conclusion: "«new bit»(r) = y(z)",
				},
				Derive(func(p *Argument) {
					p.FixAs[Prod[Prod[C, Nat], Nat]]("r")
					z := p.FixAs[Nat]("z")
					given := p.Assume()
					labelled := p.Have(
						"r carries a terminal label",
						"«new terminal»(r) ≠ 0",
						ByArith(given))
					placed := p.Have(
						"the window of r is a tag holding r, and its descriptor is a part",
						"fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r))) ∧ fst(fst(r)) ∈ P",
						BySets(given))
					newSeen := p.Have(
						"so the new window of r shows («new terminal»(r), «new bit»(r))",
						"(«new terminal»(r), «new bit»(r)) ∈ "+
							"{(«new terminal»((fst(r), u)), «new bit»((fst(r), u))) | "+
							"    u:num | "+
							"    u ∈ Γ(fst(fst(r))).window(snd(fst(r))) ∧ «new terminal»((fst(r), u)) ≠ 0}",
						BySets(placed, labelled, pairs.PairEta))
					oldSeen := p.Have(
						"and so does the old window of its descriptor",
						"(«new terminal»(r), «new bit»(r)) ∈ "+
							"{(t(ρ(fst(fst(r)), u)), β(ρ(fst(fst(r)), u))) | "+
							"    u:num | "+
							"    u ∈ U(fst(fst(r))) ∧ t(ρ(fst(fst(r)), u)) ≠ 0}",
						By(observed.At(p.TermAs[Prod[C, Nat]]("fst(r)")), placed, newSeen))
					_, shown := p.ObtainAs[Nat](
						"at a vertex u",
						"∃u:num. "+
							"    u ∈ U(fst(fst(r))) ∧ "+
							"    t(ρ(fst(fst(r)), u)) ≠ 0 ∧ "+
							"    («new terminal»(r), «new bit»(r)) = (t(ρ(fst(fst(r)), u)), β(ρ(fst(fst(r)), u)))",
						BySets(oldSeen))
					inT := p.Have(
						"whose old record lies in T, the descriptor being a part of T",
						"ρ(fst(fst(r)), u) ∈ T",
						BySets(covers, shown, placed))
					p.Show(
						"T shows the input bit there",
						By(
							showsT.At(p.TermAs[A]("ρ(fst(fst(r)), u)"), z),
							inT,
							shown,
							given,
							pairs.PairEq.At(
								p.TermAs[Nat]("«new terminal»(r)"),
								p.TermAs[Nat]("«new bit»(r)"),
								p.TermAs[Nat]("t(ρ(fst(fst(r)), u))"),
								p.TermAs[Nat]("β(ρ(fst(fst(r)), u))"))))
				}))
			// The old records of «expand»(j) are T.
			everyPart := a.Have(
				"every part of T is the descriptor of a record of «expand»(j)",
				"∀x:C. x ∈ P ⇒ (∃r:prod(prod(C, num), num). r ∈ «expand»(j) ∧ fst(fst(r)) = x)",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					inP := p.Assume()
					tag := p.TermAs[Prod[C, Nat]]("(x, j(x))")
					isTag := p.Have(
						"the chosen alternative of x is a tag",
						"(x, j(x)) ∈ disk_catalog_tags(X₀, Γ)",
						By(chosenTags.At(x), inP))
					u, inWindow := p.ObtainAs[Nat](
						"whose window has a vertex u",
						"∃u:num. u ∈ Γ(x).window(j(x))",
						BySets(
							At(Read(DiskCatalogWindows, catalog), x, p.TermAs[Nat]("j(x)")),
							isTag,
							pairs.Fst.At(x, p.TermAs[Nat]("j(x)")),
							pairs.Snd.At(x, p.TermAs[Nat]("j(x)"))))
					record := p.TermAs[Prod[Prod[C, Nat], Nat]]("((x, j(x)), u)")
					p.Take(record)
					expanded := p.Have(
						"((x, j(x)), u) is a record of «expand»(j)",
						"((x, j(x)), u) ∈ «expand»(j)",
						BySets(
							inP,
							inWindow,
							isTag,
							pairs.Fst.At(x, p.TermAs[Nat]("j(x)")),
							pairs.Snd.At(x, p.TermAs[Nat]("j(x)")),
							pairs.Fst.At(tag, u),
							pairs.Snd.At(tag, u)))
					p.Show(
						"with descriptor x",
						By(expanded, pairs.Fst.At(x, p.TermAs[Nat]("j(x)")), pairs.Fst.At(tag, u)))
				}))
			backIsT := a.Have(
				"so the old records of «expand»(j) are T",
				"«back»(«expand»(j)) = T",
				BySets(everyPart, covers))
			a.Show(
				"«expand»(j) is a new configuration over T",
				BySets(expandBalanced, expandShows, backIsT, expandRoots))
		}),
})}
