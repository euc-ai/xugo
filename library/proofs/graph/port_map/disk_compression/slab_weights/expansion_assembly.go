package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ExpansionAssembly — the expansion of a choice of alternatives for the parts of an old
// configuration is assembled from the chosen windows: when T is a configuration of the old knit
// cut into the disjoint parts P and ξ chooses an alternative for every part, some port map σ on a
// vertex set V listing the expansion of ξ by f joins the new records along reversed sockets that
// are one-to-one on the darts, wired inside each chosen window as the window is and leaving it
// exactly over its stubs. The parts are listed one-to-one below their number N (PartsListing),
// and ℓ(j) is the tag of the alternative chosen for the part listed at j. The expansion is a
// configuration of the new knit (CatalogExpand) and holds exactly the records of the listed tags,
// so the copies u·N + j of the chosen windows are a disk of the new knit under a port map joining
// reversed sockets (ListedCatalogDisk). No port of a new window carries the reverse of one of its
// stub sockets (CatalogUnreversed), so the copies are wired inside as the windows are and leave
// each exactly over its stubs (CopyPartsLayout), read at the record (ℓ(rem(v, N)), div(v, N)) of
// the vertex v.
var ExpansionAssembly = expansionAssemblyThm{family.Add(registry.ProofEntry{
	Name: "ExpansionAssembly",
	Key:  "prop_a98359f1b920127d",
	Reading: "R, t, β and κ are the records of the old knit with their terminals, bits and " +
		"sockets, n the number of terminals, and X₀ the descriptors: U(x), τ(x), b(x, i) for i < " +
		"s(x) and ρ(x, u) are the window, the port map, the stubs and the rows of x, and Γ(x) its " +
		"alternatives. The alternative j < Γ(x).count of x has the window Γ(x).window(j), and its " +
		"vertex u is the new record ((x, j), u), with terminal «new terminal», bit «new bit» and " +
		"sockets «new socket». T is a configuration at the input ι, cut into the parts P, and ξ a " +
		"choice of an alternative for every part, whose expansion «expand»(ξ) holds the new " +
		"records of the chosen alternatives. Of the assembly, f(v) is the new record at the vertex " +
		"v: its tag fst(f(v)) names the chosen window and snd(f(v)) the vertex of that window.",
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
			"∀ι:(num → num). " +
			"∀T:set(A). " +
			"∀P:set(C). " +
			"∀ξ:(C → num).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"finite(X₀)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    U(x) ≠ ∅ ∧ " +
				"    disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
				"    injective_on(U(x), ρ(x)) ∧ " +
				"    image(ρ(x), U(x)) ⊆ R",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    «kept»(x, j) ∨ " +
				"    ((∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ∧ " +
				"        (∀u:num. u ∈ Γ(x).window(j) ⇒ Γ(x).terminal(j, u) = 0) ∧ " +
				"        port_patch(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)) ∧ " +
				"        port_disk(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)))",
			"T ∈ disk_configurations(R, n, t, β, κ, ι)",
			"P ⊆ X₀",
			"∀x z:C. x ∈ P ∧ z ∈ P ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))",
			"⋃image(λx:C. image(ρ(x), U(x)), P) = T",
			"ξ ∈ «choices»",
		},
		Conclusion: "∃V:set(num). " +
			"∃f:(num → prod(prod(C, num), num)). " +
			"∃σ:(prod(num, num) → prod(num, num)). " +
			"    port_map_on(V, σ) ∧ " +
			"    image(f, V) = «expand»(ξ) ∧ " +
			"    sockets_joined(V, σ, f, «new socket») ∧ " +
			"    injective_on(port_darts(V), λd:prod(num, num). «new socket»(f(fst(d)), snd(d))) ∧ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(V) ∧ fst(fst(f(fst(σ(d))))) = fst(fst(f(fst(d)))) ⇒ " +
			"        port_dart_map(λv:num. snd(f(v)), σ(d)) = " +
			"        Γ(fst(fst(f(fst(d))))).map(snd(fst(f(fst(d)))), port_dart_map(λv:num. snd(f(v)), d))) ∧ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(V) ⇒ " +
			"        (d ∈ " +
			"            {e:prod(num, num) | " +
			"                e ∈ port_darts(V) ∧ fst(fst(f(fst(σ(e))))) ≠ fst(fst(f(fst(e))))} ⇔ " +
			"            port_dart_map(λv:num. snd(f(v)), d) ∈ " +
			"            port_boundary(s(fst(fst(f(fst(d))))), " +
			"                Γ(fst(fst(f(fst(d))))).stub(snd(fst(f(fst(d))))))))",
		Abbrev: Abbrev{
			{Name: "kept", Text: "λx:C. λj:num. " +
				"    Γ(x).window(j) = U(x) ∧ " +
				"    Γ(x).map(j) = τ(x) ∧ " +
				"    Γ(x).stub(j) = b(x) ∧ " +
				"    (∀u:num. u ∈ U(x) ⇒ Γ(x).terminal(j, u) = t(ρ(x, u)))"},
			{Name: "choices", Text: "indexed_functions(P, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "expand", Text: "λj:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ P ∧ snd(fst(r)) = j(fst(fst(r)))}"},
			{Name: "new copy", Text: "λN:num. λℓ:(num → prod(C, num)). " +
				"    «copy»(N, λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j))))"},
			{Name: "new record", Text: "λN:num. λℓ:(num → prod(C, num)). λv:num. (ℓ(rem(v, N)), div(v, N))"},
			{Name: "old rows", Text: "λN:num. λℓ:(num → prod(C, num)). " +
				"    ⋃image(λj:num. image(ρ(fst(ℓ(j))), U(fst(ℓ(j)))), {j:num | j < N})"},
			{Name: "new rows", Text: "λN:num. λℓ:(num → prod(C, num)). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(ℓ, {j:num | j < N})}"},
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
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			Γ Term,
			ι *Arrow[Nat, Nat],
			T *Expr[Set[A]],
			P *Expr[Set[C]],
			ξ *Arrow[C, Nat],
			knit, finiteR, finiteX, descriptors, catalog, replaced, config, sub, apart, union, choice Fact,
		) {
			count := a.TermAs[Nat]("card(P)")
			// The windows of the descriptors and of their alternatives, clause by clause.
			windowParts := a.Have(
				"a window is a port map with open stubs listing its records one-to-one",
				Statement{
					Binders:    "∀x:C.",
					Hypotheses: []string{"x ∈ X₀"},
					Conclusion: "port_window(U(x), τ(x), s(x), b(x)) ∧ " +
						"injective_on(U(x), ρ(x)) ∧ " +
						"image(ρ(x), U(x)) ⊆ R",
				},
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					in := p.Assume()
					p.Show(
						"its window says so",
						By(
							in,
							descriptors.At(x),
							knit_window.DiskWindowDef.At(
								p.TermAs[Set[Nat]]("U(x)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
								p.TermAs[Nat]("s(x)"),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
								p.TermAs[Fun[Nat, A]]("ρ(x)"),
								κ)))
				}))
			inside := a.Have(
				"off its stubs a window joins its records along reversed sockets",
				Statement{
					Binders:    "∀x:C. ∀d:prod(num, num).",
					Hypotheses: []string{"x ∈ X₀", "d ∈ port_darts(U(x))", "d ∉ port_boundary(s(x), b(x))"},
					Conclusion: "κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
				},
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					p.FixAs[Prod[Nat, Nat]]("d")
					given := p.Assume()
					p.Show(
						"its window says so",
						By(
							given,
							descriptors.At(x),
							knit_window.DiskWindowDef.At(
								p.TermAs[Set[Nat]]("U(x)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
								p.TermAs[Nat]("s(x)"),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
								p.TermAs[Fun[Nat, A]]("ρ(x)"),
								κ)))
				}))
			unreversed := a.Have(
				"no port of a window carries the reverse of the socket of one of its stubs",
				Statement{
					Binders:    "∀x:C. ∀l u p:num.",
					Hypotheses: []string{"x ∈ X₀", "l < s(x)", "u ∈ U(x)", "p < 4"},
					Conclusion: "κ(ρ(x, u), p) ≠ pair_swap(κ(ρ(x, fst(b(x, l))), snd(b(x, l))))",
				},
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					p.FixAs[Nat]("l")
					p.FixAs[Nat]("u")
					p.FixAs[Nat]("p")
					given := p.Assume()
					p.Show(
						"its window says so",
						By(
							given,
							descriptors.At(x),
							knit_window.DiskWindowDef.At(
								p.TermAs[Set[Nat]]("U(x)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
								p.TermAs[Nat]("s(x)"),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
								p.TermAs[Fun[Nat, A]]("ρ(x)"),
								κ)))
				}))
			stubsIn := a.Have(
				"the stubs of a window are darts of it",
				"∀x:C. x ∈ X₀ ⇒ port_boundary(s(x), b(x)) ⊆ port_darts(U(x))",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					in := p.Assume()
					p.Show(
						"an open dart is a dart",
						BySets(
							in,
							windowParts.At(x),
							port_map.PortWindowDef.At(
								p.TermAs[Set[Nat]]("U(x)"),
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
								p.TermAs[Nat]("s(x)"),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)")),
							port_map.PortOpenDef))
				}))
			newWindows := a.Have(
				"the window of an alternative is a nonempty connected port map with open stubs",
				Statement{
					Binders:    "∀x:C. ∀j:num.",
					Hypotheses: []string{"x ∈ X₀", "j < Γ(x).count"},
					Conclusion: "Γ(x).window(j) ≠ ∅ ∧ " +
						"port_window(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)) ∧ " +
						"graph_connected(Γ(x).window(j), port_simple(Γ(x).map(j)))",
				},
				By(catalog, At(knit_catalog.DiskCatalogWindows, t, β, κ, X0, U, s, b, ρ, Γ)))
			newInside := a.Have(
				"off its stubs the window of an alternative joins its new records along reversed sockets",
				Statement{
					Binders: "∀x:C. ∀j:num. ∀e:prod(num, num).",
					Hypotheses: []string{
						"x ∈ X₀",
						"j < Γ(x).count",
						"e ∈ port_darts(Γ(x).window(j))",
						"e ∉ port_boundary(s(x), Γ(x).stub(j))",
					},
					Conclusion: "Γ(x).socket(j, fst(Γ(x).map(j, e)), snd(Γ(x).map(j, e))) = " +
						"pair_swap(Γ(x).socket(j, fst(e), snd(e)))",
				},
				By(catalog, At(knit_catalog.DiskCatalogJoined, t, β, κ, X0, U, s, b, ρ, Γ)))
			unreversedNew := a.Have(
				"no port of the window of an alternative carries the reverse of one of its stub sockets",
				Statement{
					Binders: "∀x:C. ∀j i:num. ∀d:prod(num, num).",
					Hypotheses: []string{
						"x ∈ X₀",
						"j < Γ(x).count",
						"i < s(x)",
						"d ∈ port_darts(Γ(x).window(j))",
					},
					Conclusion: "Γ(x).socket(j, fst(d), snd(d)) ≠ " +
						"pair_swap(Γ(x).socket(j, fst(Γ(x).stub(j, i)), snd(Γ(x).stub(j, i))))",
				},
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					j := p.FixAs[Nat]("j")
					i := p.FixAs[Nat]("i")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					given := p.Assume()
					p.Show(
						"as the catalog's alternatives have it",
						By(
							given,
							stubsIn,
							unreversed,
							catalog,
							newInside,
							At(knit_catalog.DiskCatalogWindows, t, β, κ, X0, U, s, b, ρ, Γ),
							At(knit_catalog.DiskCatalogUnique, t, β, κ, X0, U, s, b, ρ, Γ),
							At(knit_catalog.DiskCatalogStubs, t, β, κ, X0, U, s, b, ρ, Γ),
							At(knit_catalog.CatalogUnreversed, κ, X0, U, s, b, ρ, Γ, x, j, i, d)))
				}))
			// The parts, listed with the tags of the chosen alternatives.
			finiteP := a.Have(
				"the parts are finitely many",
				"finite(P)",
				By(finiteX, sub, finite_set.FiniteSubset.At(P, X0)))
			rooted := a.Have(
				"the records of T balance, with exactly one root",
				"disk_balanced(T, κ, λj:A. 1) ∧ card({j:A | j ∈ T ∧ t(j) = 1}) = 1",
				BySets(config))
			y, listing := a.ObtainAs[Fun[Nat, C]](
				"the parts are listed one-to-one below their positive number, the listed windows holding T",
				"∃y:(num → C). "+
					"    0 < card(P) ∧ "+
					"    (∀i:num. i < card(P) ⇒ y(i) ∈ P) ∧ "+
					"    (∀x:C. x ∈ P ⇒ ∃i:num. i < card(P) ∧ y(i) = x) ∧ "+
					"    (∀g h:num. g < card(P) ∧ h < card(P) ∧ y(g) = y(h) ⇒ g = h) ∧ "+
					"    ⋃image(λj:num. image(ρ(y(j)), U(y(j))), {j:num | j < card(P)}) = T",
				By(finiteP, union, rooted, At(PartsListing, t, U, ρ, T, P)))
			list := a.Conjuncts(
				listing,
				"the number of parts is positive",
				"y lists parts",
				"every part is listed",
				"once",
				"the listed windows hold exactly the records of T")
			positive, listsParts, everyListed := list[0], list[1], list[2]
			yInjective, listedRows := list[3], list[4]
			ℓ, tagDef := a.LetAs[Fun[Nat, Prod[C, Nat]]]("ℓ", "λj:num. (y(j), ξ(y(j)))")
			tagAt := a.Have(
				"ℓ(j) is the tag of the alternative chosen for the part listed at j",
				"∀j:num. fst(ℓ(j)) = y(j) ∧ snd(ℓ(j)) = ξ(y(j)) ∧ ℓ(j) = (y(j), ξ(y(j)))",
				By(tagDef, pairs.Fst, pairs.Snd))
			copy := a.TermAs[Set[Nat]]("«new copy»(card(P), ℓ)")
			record := a.TermAs[Fun[Nat, Prod[Prod[C, Nat], Nat]]]("«new record»(card(P), ℓ)")
			chosen := a.Have(
				"ξ chooses an alternative of every part",
				"∀x:C. x ∈ P ⇒ ξ(x) < Γ(x).count",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					in := p.Assume()
					p.Show(
						"a choice takes a part to an index below its count",
						BySets(
							in,
							choice,
							indexed_functions.IndexedFunctionsCoordinate.At(
								P,
								p.TermAs[Fun[C, Nat]]("λx:C. 0"),
								p.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}"),
								x,
								ξ)))
				}))
			listedTags := a.Have(
				"the listed tags are tags of the catalog",
				"∀j:num. j < card(P) ⇒ ℓ(j) ∈ disk_catalog_tags(X₀, Γ)",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					p.Show(
						"a part is a descriptor and its chosen index lies below its count",
						BySets(smaller, tagAt.At(j), listsParts.At(j), sub, chosen.At(p.TermAs[C]("y(j)"))))
				}))
			tagsOnce := a.Have(
				"numbers below the size listing one tag are one",
				"∀g h:num. g < card(P) ∧ h < card(P) ∧ ℓ(g) = ℓ(h) ⇒ g = h",
				Derive(func(p *Argument) {
					g := p.FixAs[Nat]("g")
					h := p.FixAs[Nat]("h")
					same := p.Assume()
					p.Show(
						"they list one part",
						By(same, tagAt.At(g), tagAt.At(h), yInjective.At(g, h)))
				}))
			tagsInjective := a.Have(
				"so ℓ lists its tags once",
				"injective_on({j:num | j < card(P)}, ℓ)",
				By(tagsOnce, functions.InjectiveOnDef.At(a.TermAs[Set[Nat]]("{j:num | j < card(P)}"), ℓ)))
			apartListed := a.Have(
				"distinct listed tags hold disjoint sets of old records",
				Statement{
					Binders:    "∀j l:num.",
					Hypotheses: []string{"j < card(P)", "l < card(P)", "j ≠ l"},
					Conclusion: "disjoint(image(ρ(fst(ℓ(j))), U(fst(ℓ(j)))), image(ρ(fst(ℓ(l))), U(fst(ℓ(l)))))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					l := p.FixAs[Nat]("l")
					given := p.Assume()
					distinct := p.Have(
						"their parts are distinct",
						"y(j) ∈ P ∧ y(l) ∈ P ∧ y(j) ≠ y(l)",
						By(given, listsParts.At(j), listsParts.At(l), yInjective.At(j, l)))
					p.Show(
						"and distinct parts hold disjoint records",
						By(
							Normalized,
							distinct,
							apart.At(p.TermAs[C]("y(j)"), p.TermAs[C]("y(l)")),
							tagAt.At(j),
							tagAt.At(l)))
				}))
			rowsAreT := a.Have(
				"so the listed tags hold exactly the records of T",
				"«old rows»(card(P), ℓ) = T",
				BySets(listedRows, tagAt))
			balancedRows := a.Have(
				"their old records balance",
				"disk_balanced(«old rows»(card(P), ℓ), κ, λa:A. 1)",
				By(rowsAreT, rooted))
			fewRoots := a.Have(
				"with at most one root",
				"card({a:A | a ∈ «old rows»(card(P), ℓ) ∧ t(a) = 1}) ≤ 1",
				ByArith(rowsAreT, rooted))
			// The new records of the listed tags are the expansion, a configuration of the new knit.
			expansionMembers := a.Have(
				"the records of the listed tags are the records of the expansion",
				"∀r:prod(prod(C, num), num). r ∈ «new rows»(card(P), ℓ) ⇔ r ∈ «expand»(ξ)",
				Derive(func(p *Argument) {
					p.FixAs[Prod[Prod[C, Nat], Nat]]("r")
					tag := p.TermAs[Prod[C, Nat]]("fst(r)")
					p.Iff()
					p.Forward(
						"a record of a listed tag is a record of the alternative chosen for a part",
						func(e *Argument, in Fact) {
							listed := e.Have(
								"it is a new record whose tag is listed",
								"r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ image(ℓ, {j:num | j < card(P)})",
								BySets(in))
							j, atJ := e.ObtainAs[Nat](
								"its tag is listed at j",
								"∃j:num. fst(r) = ℓ(j) ∧ j ∈ {j:num | j < card(P)}",
								By(listed, set_basic.InImage.At(ℓ, e.TermAs[Set[Nat]]("{j:num | j < card(P)}"), tag)))
							smaller := e.Have(
								"below the size",
								"j < card(P)",
								BySets(atJ))
							parts := e.Have(
								"so its descriptor is a part and its index the chosen one",
								"fst(fst(r)) ∈ P ∧ snd(fst(r)) = ξ(fst(fst(r)))",
								By(atJ, smaller, tagAt.At(j), listsParts.At(j)))
							e.Show(
								"which makes it a record of the expansion",
								BySets(listed, parts))
						})
					p.Backward(
						"a record of the expansion is a record of a listed tag",
						func(e *Argument, in Fact) {
							expanded := e.Have(
								"it is a new record of the alternative chosen for a part",
								"r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ P ∧ snd(fst(r)) = ξ(fst(fst(r)))",
								BySets(in))
							j, atJ := e.ObtainAs[Nat](
								"its part is listed at j",
								"∃j:num. j < card(P) ∧ y(j) = fst(fst(r))",
								By(expanded, everyListed.At(e.TermAs[C]("fst(fst(r))"))))
							isTag := e.Have(
								"so its tag is the tag listed at j",
								"fst(r) = ℓ(j)",
								By(expanded, atJ, tagAt.At(j), pairs.PairEta.At(tag)))
							listed := e.Have(
								"a listed tag",
								"fst(r) ∈ image(ℓ, {j:num | j < card(P)})",
								BySets(isTag, atJ, set_image.FunInImage.At(ℓ, e.TermAs[Set[Nat]]("{j:num | j < card(P)}"), j)))
							e.Show(
								"which makes it a record of the listed tags",
								BySets(expanded, listed))
						})
				}))
			rowsAreExpansion := a.Have(
				"so the records of the listed tags are the expansion of ξ",
				"«new rows»(card(P), ℓ) = «expand»(ξ)",
				By(expansionMembers, set_basic.Extension))
			expanded := a.Have(
				"the expansion of ξ is a configuration of the new knit over T",
				"«expand»(ξ) ∈ "+
					"disk_configurations(disk_catalog_records(X₀, Γ), "+
					"    n, "+
					"    «new terminal», "+
					"    «new bit», "+
					"    «new socket», "+
					"    ι) ∧ "+
					"⋃image(λr:prod(prod(C, num), num). image(ρ(fst(fst(r))), U(fst(fst(r)))), «expand»(ξ)) = T",
				By(
					finiteR,
					finiteX,
					windowParts,
					inside,
					catalog,
					config,
					sub,
					apart,
					union,
					choice,
					At(knit_catalog.CatalogExpand, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, ι, T, P, ξ)))
			balancedExpansion := a.Have(
				"so its new records balance",
				"disk_balanced(«expand»(ξ), «new socket», λr:prod(prod(C, num), num). 1)",
				BySets(expanded))
			balancedNewRows := a.Have(
				"and so do the records of the listed tags",
				"disk_balanced(«new rows»(card(P), ℓ), «new socket», λr:prod(prod(C, num), num). 1)",
				By(rowsAreExpansion, balancedExpansion))
			μ, disk := a.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"the chosen windows copied apart are a disk of the new knit under a port map μ",
				"∃μ:(prod(num, num) → prod(num, num)). "+
					"    port_map_on(«new copy»(card(P), ℓ), μ) ∧ "+
					"    sockets_joined(«new copy»(card(P), ℓ), μ, «new record»(card(P), ℓ), «new socket») ∧ "+
					"    knit_disk(n, "+
					"        «new terminal», "+
					"        «new socket», "+
					"        «new copy»(card(P), ℓ), "+
					"        «new record»(card(P), ℓ), "+
					"        μ)",
				By(
					knit,
					descriptors,
					catalog,
					replaced,
					positive,
					listedTags,
					tagsInjective,
					apartListed,
					balancedRows,
					fewRoots,
					balancedNewRows,
					At(knit_catalog.ListedCatalogDisk, R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, count, ℓ)))
			joined := a.Conjuncts(
				disk,
				"μ is a port map on the new copy",
				"joining reversed sockets",
				"under which the copy is a disk of the new knit")
			portMap, joinedSockets, knitDisk := joined[0], joined[1], joined[2]
			reversed := a.Unfolded(joinedSockets, disk_knit.SocketsJoinedDef)
			diskClauses := a.Conjuncts(
				a.Unfolded(knitDisk, disk_knit.KnitDiskDef),
				"the sockets of the copy are one-to-one on its darts",
				"and it is a panel")
			oneToOne := diskClauses[0]
			// The chosen windows, read in the listing.
			windowsListed := a.Have(
				"the chosen windows are nonempty port maps with their stubs among their darts",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < card(P)"},
					Conclusion: "Γ(fst(ℓ(j))).window(snd(ℓ(j))) ≠ ∅ ∧ " +
						"port_map_on(Γ(fst(ℓ(j))).window(snd(ℓ(j))), Γ(fst(ℓ(j))).map(snd(ℓ(j)))) ∧ " +
						"port_boundary(s(fst(ℓ(j))), Γ(fst(ℓ(j))).stub(snd(ℓ(j)))) ⊆ " +
						"port_darts(Γ(fst(ℓ(j))).window(snd(ℓ(j))))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					smaller := p.Assume()
					p.Show(
						"as the catalog's windows are",
						BySets(
							smaller,
							listedTags.At(j),
							newWindows.At(p.TermAs[C]("fst(ℓ(j))"), p.TermAs[Nat]("snd(ℓ(j))")),
							port_map.PortWindowDef,
							port_map.PortOpenDef))
				}))
			insideListed := a.Have(
				"inside a chosen window the new records carry reversed sockets along its pairs",
				Statement{
					Binders: "∀j:num. ∀d:prod(num, num).",
					Hypotheses: []string{
						"j < card(P)",
						"d ∈ port_darts(Γ(fst(ℓ(j))).window(snd(ℓ(j))))",
						"d ∉ port_boundary(s(fst(ℓ(j))), Γ(fst(ℓ(j))).stub(snd(ℓ(j))))",
					},
					Conclusion: "«new socket»((ℓ(j), fst(Γ(fst(ℓ(j))).map(snd(ℓ(j)), d))), " +
						"    snd(Γ(fst(ℓ(j))).map(snd(ℓ(j)), d))) = " +
						"pair_swap(«new socket»((ℓ(j), fst(d)), snd(d)))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					inner := p.Assume()
					p.Show(
						"as in the window of the alternative",
						By(
							inner,
							listedTags.At(j),
							newInside.At(p.TermAs[C]("fst(ℓ(j))"), p.TermAs[Nat]("snd(ℓ(j))"), d),
							pairs.Fst,
							pairs.Snd))
				}))
			unreversedListed := a.Have(
				"no port of a chosen window carries the reverse of one of its stub sockets",
				Statement{
					Binders: "∀j i:num. ∀d:prod(num, num).",
					Hypotheses: []string{
						"j < card(P)",
						"i < s(fst(ℓ(j)))",
						"d ∈ port_darts(Γ(fst(ℓ(j))).window(snd(ℓ(j))))",
					},
					Conclusion: "«new socket»((ℓ(j), fst(d)), snd(d)) ≠ " +
						"pair_swap(«new socket»((ℓ(j), fst(Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))), " +
						"        snd(Γ(fst(ℓ(j))).stub(snd(ℓ(j)), i))))",
				},
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					i := p.FixAs[Nat]("i")
					d := p.FixAs[Prod[Nat, Nat]]("d")
					given := p.Assume()
					p.Show(
						"as for every alternative",
						By(
							given,
							listedTags.At(j),
							unreversedNew.At(p.TermAs[C]("fst(ℓ(j))"), p.TermAs[Nat]("snd(ℓ(j))"), i, d),
							pairs.Fst,
							pairs.Snd))
				}))
			layout := a.Conjuncts(
				GroupPremises(
					windowsListed,
					portMap,
					reversed,
					oneToOne,
					insideListed,
					unreversedListed,
					yInjective,
					At(
						CopyPartsLayout,
						count,
						a.TermAs[Fun[Nat, Set[Nat]]]("λj:num. Γ(fst(ℓ(j))).window(snd(ℓ(j)))"),
						a.TermAs[Fun2[Nat, Prod[Nat, Nat], Prod[Nat, Nat]]]("λj:num. Γ(fst(ℓ(j))).map(snd(ℓ(j)))"),
						a.TermAs[Fun[Nat, Nat]]("λj:num. s(fst(ℓ(j)))"),
						a.TermAs[Fun2[Nat, Nat, Prod[Nat, Nat]]]("λj:num. Γ(fst(ℓ(j))).stub(snd(ℓ(j)))"),
						μ,
						a.TermAs[Fun2[Nat, Nat, Prod[Prod[C, Nat], Nat]]]("λj:num. λu:num. (ℓ(j), u)"),
						a.TermAs[Fun2[Prod[Prod[C, Nat], Nat], Nat, Prod[B, B]]]("«new socket»"),
						y)),
				"the copies list exactly the records of the chosen windows",
				"the parts of the copies are the listed parts",
				"the part listed at j is laid out by the quotient one-to-one onto its window",
				"a dart whose mate lies over the same part reads, under μ, as its window's mate",
				"the mate of a dart lies over another part exactly when the dart reads as a stub of its window")
			recordsListed, wiredListed, leavesListed := layout[0], layout[3], layout[4]
			// Read at the record (ℓ(rem(v, N)), div(v, N)) of a vertex v.
			recordParts := a.Have(
				"the record of a vertex names its tag, its window vertex and its descriptor",
				"∀v:num. "+
					"    fst(«new record»(card(P), ℓ, v)) = ℓ(rem(v, card(P))) ∧ "+
					"    snd(«new record»(card(P), ℓ, v)) = div(v, card(P)) ∧ "+
					"    fst(fst(«new record»(card(P), ℓ, v))) = y(rem(v, card(P))) ∧ "+
					"    snd(fst(«new record»(card(P), ℓ, v))) = ξ(y(rem(v, card(P))))",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("v")
					tag := p.TermAs[Prod[C, Nat]]("ℓ(rem(v, card(P)))")
					vertex := p.TermAs[Nat]("div(v, card(P))")
					p.Show(
						"a pair names its components",
						By(
							tagAt.At(p.TermAs[Nat]("rem(v, card(P))")),
							pairs.Fst.At(tag, vertex),
							pairs.Snd.At(tag, vertex)))
				}))
			vertexMap := a.TermAs[Fun[Nat, Nat]]("λv:num. snd(«new record»(card(P), ℓ, v))")
			quotient := a.TermAs[Fun[Nat, Nat]]("λv:num. div(v, card(P))")
			readAt := a.Have(
				"a dart is read in its window at the vertex of its record, which is its quotient",
				"∀e:prod(num, num). "+
					"    port_dart_map(λv:num. snd(«new record»(card(P), ℓ, v)), e) = "+
					"    port_dart_map(λv:num. div(v, card(P)), e)",
				Derive(func(p *Argument) {
					e := p.FixAs[Prod[Nat, Nat]]("e")
					p.Show(
						"both read the vertex of e by its quotient",
						By(
							recordParts.At(p.TermAs[Nat]("fst(e)")),
							port_map.PortDartMapDef.At(vertexMap, e),
							port_map.PortDartMapDef.At(quotient, e)))
				}))
			wiredInside := a.Have(
				"inside a chosen window μ is the window's map",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(«new copy»(card(P), ℓ))",
						"fst(fst(«new record»(card(P), ℓ, fst(μ(d))))) = fst(fst(«new record»(card(P), ℓ, fst(d))))",
					},
					Conclusion: "port_dart_map(λv:num. snd(«new record»(card(P), ℓ, v)), μ(d)) = " +
						"Γ(fst(fst(«new record»(card(P), ℓ, fst(d))))).map(snd(fst(«new record»(card(P), ℓ, fst(d)))), " +
						"    port_dart_map(λv:num. snd(«new record»(card(P), ℓ, v)), d))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					same := p.Assume()
					p.Show(
						"the mate has the remainder of the dart",
						By(
							same,
							wiredListed.At(d),
							readAt.At(d),
							readAt.At(p.TermAs[Prod[Nat, Nat]]("μ(d)")),
							tagAt.At(p.TermAs[Nat]("rem(fst(d), card(P))")),
							recordParts.At(p.TermAs[Nat]("fst(μ(d))")),
							recordParts.At(p.TermAs[Nat]("fst(d)"))))
				}))
			leaves := a.Have(
				"a dart leaves its window exactly when it lies over a stub",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(«new copy»(card(P), ℓ))"},
					Conclusion: "d ∈ " +
						"{e:prod(num, num) | " +
						"    e ∈ port_darts(«new copy»(card(P), ℓ)) ∧ " +
						"    fst(fst(«new record»(card(P), ℓ, fst(μ(e))))) ≠ " +
						"    fst(fst(«new record»(card(P), ℓ, fst(e))))} ⇔ " +
						"port_dart_map(λv:num. snd(«new record»(card(P), ℓ, v)), d) ∈ " +
						"port_boundary(s(fst(fst(«new record»(card(P), ℓ, fst(d))))), " +
						"    Γ(fst(fst(«new record»(card(P), ℓ, fst(d))))).stub( " +
						"        snd(fst(«new record»(card(P), ℓ, fst(d))))))",
				},
				Derive(func(p *Argument) {
					d := p.FixAs[Prod[Nat, Nat]]("d")
					dart := p.Assume()
					p.Show(
						"its record naming the part, the window and the vertex of the dart",
						BySets(
							dart,
							leavesListed.At(d),
							readAt.At(d),
							tagAt.At(p.TermAs[Nat]("rem(fst(d), card(P))")),
							recordParts.At(p.TermAs[Nat]("fst(μ(d))")),
							recordParts.At(p.TermAs[Nat]("fst(d)"))))
				}))
			newRowsListed := a.Have(
				"the records of the chosen windows are the records of the listed tags",
				"⋃image(λj:num. image(λu:num. (ℓ(j), u), Γ(fst(ℓ(j))).window(snd(ℓ(j)))), "+
					"    {j:num | j < card(P)}) = "+
					"«new rows»(card(P), ℓ)",
				BySets(
					listedTags,
					pairs.PairEta.Inst(TypeBinder.BindA[Prod[C, Nat]](), TypeBinder.BindB[Nat]()),
					pairs.Fst.Inst(TypeBinder.BindA[Prod[C, Nat]](), TypeBinder.BindB[Nat]()),
					pairs.Snd.Inst(TypeBinder.BindA[Prod[C, Nat]](), TypeBinder.BindB[Nat]())))
			recordsOnto := a.Have(
				"so the copy lists the expansion of ξ",
				"image(«new record»(card(P), ℓ), «new copy»(card(P), ℓ)) = «expand»(ξ)",
				By(recordsListed, newRowsListed, rowsAreExpansion))
			a.Take(copy)
			a.Take(record)
			a.Take(μ)
			a.Show(
				"the copies of the chosen windows, joined by μ, assemble the expansion",
				By(portMap, recordsOnto, joinedSockets, oneToOne, wiredInside, leaves))
		}),
})}
