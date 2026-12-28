package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_recode"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CutDeckDescriptors — a deck cut by a separator has one system of descriptors, on its sockets
// recoded: the parts of its configurations, each a set of records laid out once and for all on a
// window. A window is a nonempty connected port map on at most K vertices whose stubs are
// distinct openings, lists the records of its descriptor one-to-one, joins inside itself every
// dart that is no stub to one carrying the reversed socket, carries the reverse of no stub's
// socket, lifts every pair of zero-sum lists along its stubs to flows whose total is their area,
// and has a stub unless it holds a terminal. Distinct descriptors hold distinct records, and the
// descriptors are finitely many. A configuration is cut in exactly one way into disjoint
// descriptors, its parts, finitely many; every sum over its records is the sum over its parts of
// the sums over their windows, the parts hold at most n terminals between them, and a times the
// number of their stubs is at most the mass of the configuration, whatever positive masses its
// records have. DeckLayouts gives the descriptors, the sets of records of the deck that have a
// layout, with a layout chosen for each, and LayoutWindows reads the clauses on the windows off the
// layouts, the two on the sockets through the coding. A configuration balances on the sockets
// themselves (ConfigurationsRecode), so it is named apart, holds at most n terminals and crosses
// little (ConfigurationLayouts), and its parts are descriptors: ConfigurationParts makes them its
// one decomposition, with the sums and the counts. The terminals in the windows of the parts are
// those of the configuration; the stubs of a part are as many as the outer ports of its records,
// so those of all parts are the outer ports of the configuration, a times which is at most its
// size, and the size is at most the mass.
var CutDeckDescriptors = cutDeckDescriptorsThm{family.Add(registry.ProofEntry{
	Name: "CutDeckDescriptors",
	Key:  "prop_2a3d60b86825ba85",
	Reading: "R is the set of records of the deck, with terminals t (0 for none), bits β and " +
		"sockets κ(j, p) at the ports p < 4; n is its number of terminals, and name and part are the " +
		"name and the part the separator gives a record, peer reading the part of a record off the " +
		"first half of each of its sockets. disk_cut is the cut guarantee of ResetRound for every " +
		"assembly of records, at the rate a and the cluster bound K. ν codes the sockets of R and their " +
		"reverses one-to-one (SocketPairCodes), and «coded» is the socket of KnitRecode, the code of a " +
		"socket beside the code of its reverse; «old»(y) are the configurations of the recoded deck at " +
		"an input y. X₀ are the descriptors: U(x), τ(x), b(x, i) for i < s(x) and ρ(x, u) are the " +
		"window, the port map, the stubs and the rows of x, and P(T) are the parts of a configuration T.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀name part:(A → num). " +
			"∀peer:(B → num). " +
			"∀ν:(prod(B, B) → C). " +
			"∀N a K:num.",
		Hypotheses: []string{
			"finite(R)",
			"disk_knit(R, n, t, κ)",
			"∀j:A. ∀p:num. j ∈ R ∧ p < 4 ⇒ peer(fst(κ(j, p))) = part(j)",
			"disk_cut(R, t, κ, N, a, K, name, part)",
			"injective_on(«sockets»(R), ν)",
		},
		Conclusion: "∃X₀:set(set(A)). " +
			"∃U:(set(A) → set(num)). " +
			"∃τ:(set(A) → prod(num, num) → prod(num, num)). " +
			"∃s:(set(A) → num). " +
			"∃b:(set(A) → num → prod(num, num)). " +
			"∃ρ:(set(A) → num → A). " +
			"∃P:(set(A) → set(set(A))). " +
			"    finite(X₀) ∧ " +
			"    (∀x:set(A). " +
			"        x ∈ X₀ ⇒ " +
			"        U(x) ≠ ∅ ∧ " +
			"        card(U(x)) ≤ K ∧ " +
			"        disk_window(U(x), τ(x), s(x), b(x), ρ(x), «coded») ∧ " +
			"        injective_on(U(x), ρ(x)) ∧ " +
			"        image(ρ(x), U(x)) ⊆ R ∧ " +
			"        ((∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ⇒ 0 < s(x))) ∧ " +
			"    injective_on(X₀, λx:set(A). image(ρ(x), U(x))) ∧ " +
			"    (∀y:(num → num). ∀T:set(A). " +
			"        T ∈ «old»(y) ⇒ " +
			"        (∀G:set(set(A)). " +
			"            G ⊆ X₀ ∧ " +
			"            (∀x z:set(A). " +
			"                x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
			"            ⋃image(λx:set(A). image(ρ(x), U(x)), G) = T ⇔ " +
			"            G = P(T)) ∧ " +
			"        finite(P(T)) ∧ " +
			"        P(T) ⊆ X₀ ∧ " +
			"        (∀g:(A → num). Σ_{j∈T} g(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} g(ρ(x, u))) ∧ " +
			"        (∀g:(A → int). Σ_{j∈T} g(j) = Σ_{x∈P(T)} Σ_{u∈U(x)} g(ρ(x, u))) ∧ " +
			"        Σ_{x∈P(T)} card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) ≤ n ∧ " +
			"        (∀μ:(A → num). (∀j:A. j ∈ T ⇒ 0 < μ(j)) ⇒ a * Σ_{x∈P(T)} s(x) ≤ Σ_{j∈T} μ(j)))",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λX:set(A). " +
				"    {κ(j, p) | j:A, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(κ(j, p)) | j:A, p:num | j ∈ X ∧ p < 4}"},
			{Name: "coded", Text: "λj:A. λp:num. (ν(κ(j, p)), ν(pair_swap(κ(j, p))))"},
			{Name: "old", Text: "λy:(num → num). disk_configurations(R, n, t, β, «coded», y)"},
			// The entry below is read by the proof's claims only: the parts it takes for P.
			{Name: "parts", Text: "λT:set(A). " +
				"    {D:set(A) | ∃r:A. r ∈ T ∧ D = {j:A | j ∈ T ∧ part(j) = part(r)}}"},
		},
	}, func(
		arg *Argument,
		R *Expr[Set[A]],
		n *Expr[Nat],
		t, β *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		name, part *Arrow[A, Nat],
		peer *Arrow[B, Nat],
		ν *Arrow[Prod[B, B], C],
		N, a, K *Expr[Nat],
		finiteR, knit, own, guarantee, coding Fact,
	) {
		X0, deck := arg.UnpackAs[Set[Set[A]]](
			GroupPremises(
				finiteR,
				knit,
				own,
				guarantee,
				At(DeckLayouts, R, n, t, κ, name, part, peer, N, a, K)),
			"X₀")
		system := arg.Conjuncts(
			deck,
			"the descriptors X₀, the sets of records with a layout, are finitely many (DeckLayouts)",
			"the part of a record in a configuration is a descriptor",
			"and every descriptor has its layout")
		finiteDescriptors, partIsDescriptor, everyLaid := system[0], system[1], system[2]
		U, τ, s, b, ρ, laid := arg.Unpack5As[
			Fun[Set[A], Set[Nat]],
			Fun2[Set[A], Prod[Nat, Nat], Prod[Nat, Nat]],
			Fun[Set[A], Nat],
			Fun2[Set[A], Nat, Prod[Nat, Nat]],
			Fun2[Set[A], Nat, A],
		](everyLaid, "U", "τ", "s", "b", "ρ")
		codedWindows := arg.Have(
			"the window of a descriptor is a window of its records on the coded sockets (LayoutWindows)",
			"∀x:set(A). x ∈ X₀ ⇒ disk_window(U(x), τ(x), s(x), b(x), ρ(x), «coded»)",
			Derive(func(c *Argument) {
				x := c.FixAs[Set[A]]("x")
				given := c.Conjuncts(
					GroupPremises(c.Assume(), laid.At(x)),
					"x holds records of R",
					"and is laid out on its window")
				c.Show(
					"its layout is a window on the coded sockets",
					By(
						given[0],
						given[1],
						coding,
						At(
							LayoutWindows,
							R,
							t,
							κ,
							name,
							part,
							peer,
							ν,
							K,
							x,
							c.TermAs[Set[Nat]]("U(x)"),
							c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)"),
							c.TermAs[Nat]("s(x)"),
							c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
							c.TermAs[Fun[Nat, A]]("ρ(x)"))))
			}))
		windows := arg.Have(
			"the layout of a descriptor gives its window, its listing, its leader and its stubs",
			Statement{
				Binders:    "∀x:set(A).",
				Hypotheses: []string{"x ∈ X₀"},
				Conclusion: "U(x) ≠ ∅ ∧ " +
					"card(U(x)) ≤ K ∧ " +
					"finite(U(x)) ∧ " +
					"injective_on(U(x), ρ(x)) ∧ " +
					"image(ρ(x), U(x)) = x ∧ " +
					"x ⊆ R ∧ " +
					"(∃u:num. u ∈ U(x) ∧ (∀v:num. v ∈ U(x) ⇒ part(ρ(x, v)) = name(ρ(x, u)))) ∧ " +
					"((∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ⇒ 0 < s(x)) ∧ " +
					"s(x) = Σ_{u∈U(x)} «outer»(ρ(x, u))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Set[A]]("x")
				given := c.Conjuncts(
					GroupPremises(c.Assume(), laid.At(x)),
					"x holds records of R",
					"and is laid out on its window")
				inR, layout := given[0], given[1]
				clauses := c.Conjuncts(
					c.Unfolded(layout, knit_window.DiskLayoutDef),
					"the window is not empty",
					"it is a window of the records of x",
					"it lists them one-to-one",
					"it has at most K vertices",
					"a leader names the part of every record of it",
					"it has a stub unless it holds a terminal",
					"and its stubs are as many as the outer ports of its records")
				window, listing := clauses[1], clauses[2]
				finiteWindow := c.Have(
					"a port map lives on finitely many vertices",
					"finite(U(x))",
					By(window, knit_window.DiskWindowDef, port_map.PortWindowDef, port_map.PortMapFinite))
				c.Show(
					"the rest are clauses of the layout of x",
					By(
						inR,
						finiteWindow,
						functions.BijectiveOnDef,
						listing,
						clauses[0],
						clauses[3],
						clauses[4],
						clauses[5],
						clauses[6]))
			}))
		listsDescriptor := arg.Have(
			"a descriptor is listed one-to-one by its finite window, with a leader",
			Statement{
				Binders:    "∀x:set(A).",
				Hypotheses: []string{"x ∈ X₀"},
				Conclusion: "finite(U(x)) ∧ " +
					"injective_on(U(x), ρ(x)) ∧ " +
					"image(ρ(x), U(x)) = x ∧ " +
					"(∃u:num. u ∈ U(x) ∧ (∀v:num. v ∈ U(x) ⇒ part(ρ(x, v)) = name(ρ(x, u))))",
			},
			By(windows))
		ownRows := arg.Have(
			"a descriptor is the set of the records its window lists",
			"∀x:set(A). x ∈ X₀ ⇒ image(ρ(x), U(x)) = x",
			By(listsDescriptor))
		stubCount := arg.Have(
			"the stubs of a window are as many as the outer ports of its records",
			"∀x:set(A). x ∈ X₀ ⇒ s(x) = Σ_{u∈U(x)} «outer»(ρ(x, u))",
			By(windows))
		outer := arg.TermAs[Fun[A, Nat]]("«outer»")
		perConfiguration := arg.Have(
			"the parts of a configuration cut it in the one "+
				"way and carry its sums, its terminals and few stubs",
			Statement{
				Binders:    "∀y:(num → num). ∀T:set(A).",
				Hypotheses: []string{"T ∈ «old»(y)"},
				Conclusion: "(∀G:set(set(A)). " +
					"    G ⊆ X₀ ∧ " +
					"    (∀x z:set(A). x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(image(ρ(x), U(x)), image(ρ(z), U(z)))) ∧ " +
					"    ⋃image(λx:set(A). image(ρ(x), U(x)), G) = T ⇔ " +
					"    G = «parts»(T)) ∧ " +
					"finite(«parts»(T)) ∧ " +
					"«parts»(T) ⊆ X₀ ∧ " +
					"(∀g:(A → num). Σ_{j∈T} g(j) = Σ_{x∈«parts»(T)} Σ_{u∈U(x)} g(ρ(x, u))) ∧ " +
					"(∀g:(A → int). Σ_{j∈T} g(j) = Σ_{x∈«parts»(T)} Σ_{u∈U(x)} g(ρ(x, u))) ∧ " +
					"Σ_{x∈«parts»(T)} card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) ≤ n ∧ " +
					"(∀μ:(A → num). (∀j:A. j ∈ T ⇒ 0 < μ(j)) ⇒ a * Σ_{x∈«parts»(T)} s(x) ≤ Σ_{j∈T} μ(j))",
			},
			Derive(func(p *Argument) {
				p.FixAs[Fun[Nat, Nat]]("y")
				T := p.FixAs[Set[A]]("T")
				isOld := p.Assume()
				partsT := p.TermAs[Set[Set[A]]]("«parts»(T)")
				configuration := p.Conjuncts(
					p.Have(
						"T holds records of R whose coded sockets balance, with one root",
						"T ⊆ R ∧ disk_balanced(T, «coded», λj:A. 1) ∧ card({j:A | j ∈ T ∧ t(j) = 1}) = 1",
						By(isOld)),
					"T holds records of R",
					"its coded sockets balance",
					"and it has one root")
				inR, codedBalance, oneRoot := configuration[0], configuration[1], configuration[2]
				balanced := p.Have(
					"so its sockets balance (ConfigurationsRecode)",
					"disk_balanced(T, κ, λj:A. 1)",
					By(inR, coding, codedBalance, knit_recode.ConfigurationsRecode.At(R, T, κ, ν)))
				cut := p.Conjuncts(
					GroupPremises(
						finiteR,
						knit,
						own,
						guarantee,
						inR,
						balanced,
						oneRoot,
						At(ConfigurationLayouts, R, n, t, κ, name, part, peer, N, a, K, T)),
					"T is named apart",
					"it holds at most n terminals",
					"a times its outer ports is at most its size",
					"and each of its parts has a layout")
				namedApart, fewTerminals, crossesLittle := cut[0], cut[1], cut[2]
				finiteT := p.Have(
					"T is finite",
					"finite(T)",
					By(finiteR, inR, finite_set.FiniteSubset.At(T, R)))
				descriptors := p.Have(
					"the part of each record of T is a descriptor",
					"∀r:A. r ∈ T ⇒ {j:A | j ∈ T ∧ part(j) = part(r)} ∈ X₀",
					By(partIsDescriptor.At(T), inR, balanced, oneRoot))
				parts := p.Conjuncts(
					GroupPremises(
						finiteT,
						namedApart,
						listsDescriptor,
						descriptors,
						At(ConfigurationParts, X0, U, ρ, name, part, T)),
					"the parts of T are the one way to cut it into disjoint descriptors",
					"they are finitely many",
					"they are descriptors",
					"a sum of numbers over T is the sum over the parts of the sums over their windows",
					"and so is a sum of integers",
					"and the vertices of the windows whose record has "+
						"a property are as many as the records of T with it")
				oneCut, finiteParts, partsAreDescriptors := parts[0], parts[1], parts[2]
				natSums, intSums, counts := parts[3], parts[4], parts[5]
				terminals := p.Have(
					"the terminals in the windows of the parts are as many as those of T, at most n",
					"Σ_{x∈«parts»(T)} card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}) ≤ n",
					By(counts.At(p.TermAs[Fun[A, Bool]]("λj:A. t(j) ≠ 0")), fewTerminals))
				stubsOfPart := p.Have(
					"the stubs of a part, a descriptor, are as many as the outer ports of its records",
					"∀x:set(A). x ∈ «parts»(T) ⇒ s(x) = Σ_{u∈U(x)} «outer»(ρ(x, u))",
					BySets(partsAreDescriptors, stubCount))
				stubSum := p.Have(
					"summed over the parts",
					"Σ_{x∈«parts»(T)} s(x) = Σ_{x∈«parts»(T)} Σ_{u∈U(x)} «outer»(ρ(x, u))",
					By(
						stubsOfPart,
						nat_sum.Congruence.At(
							partsT,
							s,
							p.TermAs[Fun[Set[A], Nat]]("λx:set(A). Σ_{u∈U(x)} «outer»(ρ(x, u))"))))
				crossing := p.Have(
					"they are the outer ports of T, and a times them is at most the size of T",
					"a * Σ_{x∈«parts»(T)} s(x) ≤ card(T)",
					By(stubSum, natSums.At(outer), crossesLittle))
				stubs := p.Have(
					"so a times the stubs of the parts is at most the "+
						"mass of T, whatever positive masses its records have",
					"∀μ:(A → num). (∀j:A. j ∈ T ⇒ 0 < μ(j)) ⇒ a * Σ_{x∈«parts»(T)} s(x) ≤ Σ_{j∈T} μ(j)",
					Derive(func(c *Argument) {
						μ := c.FixAs[Fun[A, Nat]]("μ")
						positive := c.Assume()
						atLeastOne := c.Have(
							"every record of T has mass at least 1",
							"∀j:A. j ∈ T ⇒ 1 ≤ μ(j)",
							ByArith(positive))
						mass := c.Have(
							"so the size of T, the sum of 1 over its records, is at most its mass",
							"card(T) ≤ Σ_{j∈T} μ(j)",
							By(
								Normalized,
								finiteT,
								atLeastOne,
								nat_sum.SumOfOnes.At(T),
								nat_sum.Monotone.At(T, c.TermAs[Fun[A, Nat]]("λj:A. 1"), μ)))
						c.Show(
							"and a times the stubs is at most the size",
							ByArith(crossing, mass))
					}))
				p.Show(
					"these are the facts of the parts of T",
					SplitConjAll(
						Case(
							"the parts of T are the one way to cut it into disjoint descriptors",
							By(oneCut)),
						Case(
							"the parts are finitely many",
							By(finiteParts)),
						Case(
							"and are descriptors",
							By(partsAreDescriptors)),
						Case(
							"a sum of numbers over T is the sum over the parts of the sums over their windows",
							By(natSums)),
						Case(
							"and so is a sum of integers",
							By(intSums)),
						Case(
							"the parts hold at most n terminals",
							By(terminals)),
						Case(
							"and a times their stubs is at most the mass",
							By(stubs))))
			}))
		arg.Take(X0)
		arg.Take(U)
		arg.Take(τ)
		arg.Take(s)
		arg.Take(b)
		arg.Take(ρ)
		arg.Take(arg.TermAs[Fun[Set[A], Set[Set[A]]]]("«parts»"))
		arg.Show(
			"the descriptors with their windows, port maps, stubs and rows are as described",
			SplitConjAll(
				Case(
					"the descriptors are finitely many",
					By(finiteDescriptors)),
				Case(
					"a window is a nonempty, small window of records of R on the coded sockets, listing them once",
					Derive(func(c *Argument) {
						x := c.FixAs[Set[A]]("x")
						isDescriptor := c.Assume()
						c.Show(
							"as its layout and LayoutWindows give it",
							By(Normalized, windows.At(x), codedWindows.At(x), isDescriptor))
					})),
				Case(
					"distinct descriptors hold distinct records, each being the set its window lists",
					Simp(Fwd(functions.InjectiveOnDef)),
					By(Normalized, ownRows)),
				Case(
					"a configuration is cut by its parts in the one way, with its sums, its terminals and few stubs",
					By(perConfiguration))))
	}),
})}
