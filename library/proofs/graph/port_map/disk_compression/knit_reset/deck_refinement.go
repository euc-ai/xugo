package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// DeckRefinement — the full records of the reset deck refine the old kit: they are finitely many,
// S ↦ image(snd, S) maps their configurations one-to-one onto the configurations of the old kit,
// and snd is one-to-one on each configuration of full records. A full record is a tile and a record
// of R with the tile's profile, whose sockets at a self-loop of the tile's reports are their own
// reverses; its socket at a port is the tile's socket labelled by the code of the socket of R there,
// read as it stands from the end with the smaller name and port and reversed from the other. Full
// sockets that a port map may join lie over sockets of R it may join, the codes being one-to-one. A
// listing of a configuration of the kit is a panel, which lifts to exactly one assignment of tiles
// (TileLift); the panel check names its vertices apart (EnvironmentNames), so a tile reporting its
// own name and port sits on a self-loop, and the two ends of a dart read one code.
// ProjectBijection and ProjectConfiguration then give the refinement.
var DeckRefinement = deckRefinementThm{family.Add(registry.ProofEntry{
	Name: "DeckRefinement",
	Key:  "prop_b2f7e61a2851128a",
	Build: family.Sections(Statement{
		Binders: "∀n N A B a K:num. " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν r:(num → num). " +
			"∀θ γ:(C → num). " +
			"∀Ω:set(C). " +
			"∀R:set(D). " +
			"∀τ β:(D → num). " +
			"∀κ:(D → num → prod(E, E)). " +
			"∀φ:(D → C). " +
			"∀c:(prod(E, E) → num). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ:(num → num). " +
				"    port_map_on(U, σ) ∧ card(U) ≤ N ∧ port_panel(U, σ, n, ρ) ⇒ " +
				"    ∃!z:(num → num). port_checks(U, σ, ρ, A, t, z)",
			"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ z:(num → num). " +
				"    port_map_on(U, σ) ∧ card({u:num | u ∈ U ∧ ρ(u) = 1}) = 1 ∧ port_checks(U, σ, ρ, A, t, z) ⇒ " +
				"    port_names(U, N, λu:num. ν(z(u)))",
			"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ z:(num → num). " +
				"    port_map_on(U, σ) ∧ U ≠ ∅ ∧ port_checks(U, σ, ρ, A, t, z) ⇒ ∃u:num. u ∈ U ∧ ρ(u) = 1",
			"port_scheme(a, K, N, B, s, r)",
			"disk_knit(R, n, τ, κ)",
			"finite(R)",
			"finite(Ω)",
			"image(φ, R) ⊆ Ω",
			"∀j:D. j ∈ R ⇒ θ(φ(j)) = τ(j) ∧ γ(φ(j)) = β(j)",
			"∀T:set(D). T ∈ disk_configurations(R, n, τ, β, κ, y) ⇒ card(T) ≤ N",
			"injective_on(«sockets», c)",
		},
		Conclusion: "finite(«records») ∧ " +
			"(∀S:set(prod(port_environment(tile_label(C)), D)). S ∈ «upper» ⇒ injective_on(S, snd)) ∧ " +
			"bijective_on(«upper», " +
			"    disk_configurations(R, n, τ, β, κ, y), " +
			"    λS:set(prod(port_environment(tile_label(C)), D)). image(snd, S))",
		Abbrev: Abbrev{
			{Name: "records", Text: "{q:prod(port_environment(tile_label(C)), D) | " +
				"    fst(q) ∈ «tiles» ∧ " +
				"    snd(q) ∈ R ∧ " +
				"    fst(q).own.profile = φ(snd(q)) ∧ " +
				"    (∀p:num. " +
				"        p < 4 ∧ ν(fst(q).report(p).panel) = ν(fst(q).own.panel) ∧ fst(q).back(p) = p ⇒ " +
				"        κ(snd(q), p) = pair_swap(κ(snd(q), p)))}"},
			{Name: "code", Text: "λq:prod(port_environment(tile_label(C)), D). λp:num. " +
				"    COND(ν(fst(q).own.panel) < ν(fst(q).report(p).panel) ∨ " +
				"        ν(fst(q).own.panel) = ν(fst(q).report(p).panel) ∧ p ≤ fst(q).back(p), " +
				"        c(κ(snd(q), p)), " +
				"        c(pair_swap(κ(snd(q), p))))"},
			{Name: "socket", Text: "λx:port_environment(tile_label(C)). λp:num. " +
				"    ((x.own, p), (x.report(p), x.back(p)))"},
			{Name: "full", Text: "λq:prod(port_environment(tile_label(C)), D). λp:num. " +
				"    socket_label(«socket»(fst(q), p), «code»(q, p))"},
			{Name: "sockets", Text: "{κ(j, p) | j:D, p:num | j ∈ R ∧ p < 4} ∪ " +
				"{pair_swap(κ(j, p)) | j:D, p:num | j ∈ R ∧ p < 4}"},
			{Name: "upper", Text: "disk_configurations(«records», " +
				"    n, " +
				"    λq:prod(port_environment(tile_label(C)), D). θ(fst(q).own.profile), " +
				"    λq:prod(port_environment(tile_label(C)), D). γ(fst(q).own.profile), " +
				"    «full», " +
				"    y)"},
			{Name: "lift", Text: "λV:set(num). " +
				"λσ:(prod(num, num) → prod(num, num)). " +
				"λe:(num → D). " +
				"λg:(num → prod(port_environment(tile_label(C)), D)). " +
				"    image(g, V) ⊆ «records» ∧ " +
				"    (∀v:num. v ∈ V ⇒ snd(g(v)) = e(v)) ∧ " +
				"    sockets_joined(V, σ, g, «full»)"},
			{Name: "tiled", Text: "λV:set(num). " +
				"λσ:(prod(num, num) → prod(num, num)). " +
				"λπ:(num → C). " +
				"λg:(num → port_environment(tile_label(C))). " +
				"    (∀v:num. v ∈ V ⇒ g(v) ∈ «tiles» ∧ g(v).own.profile = π(v)) ∧ " +
				"    sockets_joined(V, σ, g, «socket»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The code of a socket read at a dart and at its partner: the end with the smaller name
		// and port reads the socket as it stands, the other its reverse, so both read one code —
		// unless the two ends have one name and one port, where they read one socket.
		agree := ctx.Lemma(Statement{
			Binders: "∀c:(prod(E, E) → num). ∀x y p q:num. ∀k k':prod(E, E).",
			Hypotheses: []string{
				"k' = pair_swap(k)",
				"x = y ∧ p = q ⇒ k' = k",
			},
			Conclusion: "COND(x < y ∨ x = y ∧ p ≤ q, c(k), c(pair_swap(k))) = " +
				"COND(y < x ∨ y = x ∧ q ≤ p, c(k'), c(pair_swap(k')))",
		}, func(
			a *Argument,
			c *Arrow[Prod[E, E], Nat],
			x, y, p, q *Expr[Nat],
			k, kʹ *Expr[Prod[E, E]],
			reversed, tie Fact,
		) {
			back := a.Have(
				"reversing k' gives k back",
				"pair_swap(k') = k",
				By(Normalized, reversed, pairs.PairSwapSwap.At(k)))
			a.Cases(a.TermAs[Bool]("x = y ∧ p = q"))
			a.When(
				"at one name and one port both ends read the socket as it stands",
				func(b *Argument, same Fact) {
					b.Show(
						"and it is one socket",
						ByArith(same, tie))
				})
			a.Otherwise(
				"otherwise exactly one end reads it as it stands and the other reads it reversed",
				func(b *Argument, apart Fact) {
					b.Show(
						"so both read the code of k",
						ByArith(apart, reversed, back))
				})
		})
		// Conversely, equal codes at two ends whose sockets lie in a set on which the code is
		// one-to-one make the sockets reverses of one another, given that at one name and one
		// port both sockets are their own reverses.
		reverse := ctx.Lemma(Statement{
			Binders: "∀X:set(prod(E, E)). ∀c:(prod(E, E) → num). ∀x y p q:num. ∀k k':prod(E, E).",
			Hypotheses: []string{
				"injective_on(X, c)",
				"k ∈ X",
				"pair_swap(k) ∈ X",
				"k' ∈ X",
				"pair_swap(k') ∈ X",
				"x = y ∧ p = q ⇒ k = pair_swap(k) ∧ k' = pair_swap(k')",
				"COND(x < y ∨ x = y ∧ p ≤ q, c(k), c(pair_swap(k))) = " +
					"COND(y < x ∨ y = x ∧ q ≤ p, c(k'), c(pair_swap(k')))",
			},
			Conclusion: "k = pair_swap(k')",
		}, func(
			a *Argument,
			X *Expr[Set[Prod[E, E]]],
			c *Arrow[Prod[E, E], Nat],
			x, y, p, q *Expr[Nat],
			k, kʹ *Expr[Prod[E, E]],
			oneToOne, inX, reversedInX, otherInX, otherReversedInX, tie, codes Fact,
		) {
			a.Cases(a.TermAs[Bool]("x < y ∨ x = y ∧ p ≤ q"))
			a.When(
				"the first end reads k as it stands, so the second reads k' reversed",
				func(b *Argument, first Fact) {
					b.Show(
						"and the code of k is the code of the reverse of k'",
						ByArith(
							first,
							oneToOne,
							inX,
							reversedInX,
							otherInX,
							otherReversedInX,
							tie,
							codes,
							functions.InjectiveOnDef))
				})
			a.Otherwise(
				"the first end reads k reversed, so the second reads k' as it stands",
				func(b *Argument, second Fact) {
					reversedK := b.Have(
						"the reverse of k is k'",
						"pair_swap(k) = k'",
						ByArith(
							second,
							oneToOne,
							inX,
							reversedInX,
							otherInX,
							otherReversedInX,
							tie,
							codes,
							functions.InjectiveOnDef))
					b.Show(
						"so k is the reverse of k'",
						By(Normalized, reversedK, pairs.PairSwapSwap.At(k)))
				})
		})
		// A panel reads its marks on its vertices only.
		marksOnly := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ ρ':(num → num).",
			Hypotheses: []string{
				"∀v:num. v ∈ V ⇒ ρ'(v) = ρ(v)",
				"port_panel(V, σ, n, ρ)",
			},
			Conclusion: "port_panel(V, σ, n, ρ')",
		}, func(
			a *Argument,
			n *Expr[Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			ρ, ρʹ *Arrow[Nat, Nat],
			same, panel Fact,
		) {
			b, terminals := a.UnpackAs[Fun[Nat, Prod[Nat, Nat]]](
				a.Unfolded(panel, panel_certificate.PortPanelDef), "b")
			placed := a.Conjuncts(
				terminals,
				"the marks ρ list the terminals b",
				"the terminals bound a patch",
				"and a disk")
			marked, patch, disk := placed[0], placed[1], placed[2]
			listed := a.Conjuncts(
				a.Unfolded(marked, panel_certificate.PortMarkedDef),
				"each terminal i sits at port 0 of a vertex marked i + 1",
				"every marked vertex carries a terminal")
			seated, covered := listed[0], listed[1]
			a.Do(Unfold(panel_certificate.PortPanelDef))
			a.Take(b)
			a.Show(
				"the same terminals serve the marks ρ'",
				Simp(Fwd(panel_certificate.PortMarkedDef)),
				By(seated, covered, same, patch, disk))
		})
		// A listing of a configuration of the kit, its sockets joined by a port map, lifts to exactly
		// one listing of full records. The listing is a disk of the knit, so a panel once it is marked
		// by the profiles, and lifts to exactly one assignment G of tiles (TileLift). The panel check
		// names the vertices of G apart (EnvironmentNames): a tile that reports its own name and port
		// sits on a self-loop, where the socket of R is its own reverse, so (G(v), e(v)) is a full
		// record; and the two ends of a dart read one code, so σ joins the full sockets. Any other
		// lift has a tiled assignment for its tiles, which is G.
		lifting := ctx.Lemma(Statement{
			Binders: "∀n N A B a K:num. " +
				"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
				"∀ν r:(num → num). " +
				"∀θ:(C → num). " +
				"∀Ω:set(C). " +
				"∀R:set(D). " +
				"∀τ β:(D → num). " +
				"∀κ:(D → num → prod(E, E)). " +
				"∀φ:(D → C). " +
				"∀c:(prod(E, E) → num). " +
				"∀y:(num → num). " +
				"∀V:set(num). " +
				"∀e:(num → D). " +
				"∀σ:(prod(num, num) → prod(num, num)).",
			Hypotheses: []string{
				"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ:(num → num). " +
					"    port_map_on(U, σ) ∧ card(U) ≤ N ∧ port_panel(U, σ, n, ρ) ⇒ " +
					"    ∃!z:(num → num). port_checks(U, σ, ρ, A, t, z)",
				"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ z:(num → num). " +
					"    port_map_on(U, σ) ∧ card({u:num | u ∈ U ∧ ρ(u) = 1}) = 1 ∧ port_checks(U, σ, ρ, A, t, z) ⇒ " +
					"    port_names(U, N, λu:num. ν(z(u)))",
				"∀U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀ρ z:(num → num). " +
					"    port_map_on(U, σ) ∧ U ≠ ∅ ∧ port_checks(U, σ, ρ, A, t, z) ⇒ ∃u:num. u ∈ U ∧ ρ(u) = 1",
				"port_scheme(a, K, N, B, s, r)",
				"disk_knit(R, n, τ, κ)",
				"image(φ, R) ⊆ Ω",
				"∀j:D. j ∈ R ⇒ θ(φ(j)) = τ(j)",
				"∀T:set(D). T ∈ disk_configurations(R, n, τ, β, κ, y) ⇒ card(T) ≤ N",
				"finite(V)",
				"injective_on(V, e)",
				"image(e, V) ∈ disk_configurations(R, n, τ, β, κ, y)",
				"port_map_on(V, σ)",
				"sockets_joined(V, σ, e, κ)",
			},
			Conclusion: "∃g:(num → prod(port_environment(tile_label(C)), D)). " +
				"    «lift»(V, σ, e, g) ∧ " +
				"    (∀h:(num → prod(port_environment(tile_label(C)), D)). " +
				"        «lift»(V, σ, e, h) ⇒ ∀v:num. v ∈ V ⇒ h(v) = g(v))",
		}, func(
			arg *Argument,
			n, N, A, B, a, K *Expr[Nat],
			t, s *Expr[resetCheck],
			ν, r *Arrow[Nat, Nat],
			θ *Arrow[C, Nat],
			Ω *Expr[Set[C]],
			R *Expr[Set[D]],
			τ, β *Arrow[D, Nat],
			κ *Arrow2[D, Nat, Prod[E, E]],
			φ *Arrow[D, C],
			c *Arrow[Prod[E, E], Nat],
			y *Arrow[Nat, Nat],
			V *Expr[Set[Nat]],
			e *Arrow[Nat, D],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			valid, naming, rooted, scheme, knit, profiles, terminals, small, finiteV, apart, lowerT, portMap, joined Fact,
		) {
			records := arg.TermAs[Set[resetRecord]]("«records»")
			listedLower := arg.Conjuncts(
				arg.Have(
					"the listed records lie in R and one of them is a root",
					"image(e, V) ⊆ R ∧ card({j:D | j ∈ image(e, V) ∧ τ(j) = 1}) = 1",
					BySets(lowerT)),
				"the listed records lie in R",
				"and one of them is a root")
			listedInR, listedRoot := listedLower[0], listedLower[1]
			oneRootBelow := arg.Have(
				"so exactly one vertex of V lists a root",
				"card({v:num | v ∈ V ∧ τ(e(v)) = 1}) = 1",
				By(
					finiteV,
					apart,
					listedRoot,
					functions.BijectiveOnDef.At(V, arg.TermAs[Set[D]]("image(e, V)"), e),
					At(
						disk_knit.ListedCount,
						V,
						e,
						arg.TermAs[Set[D]]("image(e, V)"),
						arg.TermAs[Fun[D, Bool]]("λj:D. τ(j) = 1"))))
			listed := arg.Have(
				"each vertex lists a record of R whose profile lies in Ω and has its terminal",
				"∀v:num. v ∈ V ⇒ e(v) ∈ R ∧ φ(e(v)) ∈ Ω ∧ θ(φ(e(v))) = τ(e(v))",
				BySets(listedInR, profiles, terminals))
			sameRoots := arg.Have(
				"the root profiles mark the root records",
				"{v:num | v ∈ V ∧ θ(φ(e(v))) = 1} = {v:num | v ∈ V ∧ τ(e(v)) = 1}",
				BySets(listed))
			oneRoot := arg.Have(
				"so exactly one vertex of V has a root profile",
				"card({v:num | v ∈ V ∧ θ(φ(e(v))) = 1}) = 1",
				By(sameRoots, oneRootBelow))
			fewVertices := arg.Have(
				"V has as many vertices as the configuration has records, at most N",
				"card(V) ≤ N",
				By(
					finiteV,
					apart,
					lowerT,
					small.At(arg.TermAs[Set[D]]("image(e, V)")),
					cardinality.CardImageInj.At(e, V)))
			assemblies := arg.Unfolded(knit, disk_knit.DiskKnitDef)
			assembly := arg.Have(
				"with its one root the listing is an assembly of the knit",
				"knit_assembly(R, τ, κ, V, e, σ)",
				By(listedInR, portMap, joined, oneRootBelow, At(disk_knit.KnitAssemblyRooted, R, τ, κ, V, e, σ)))
			disk := arg.Have(
				"so the listing is a disk with its terminals",
				"port_panel(V, σ, n, λv:num. τ(e(v)))",
				By(assemblies.At(V, e, σ), assembly, disk_knit.KnitDiskDef))
			panel := arg.Have(
				"marked by the profiles, as they carry the terminals",
				"port_panel(V, σ, n, λv:num. θ(φ(e(v))))",
				By(
					disk,
					listed,
					At(
						marksOnly,
						n,
						V,
						σ,
						arg.TermAs[Fun[Nat, Nat]]("λv:num. τ(e(v))"),
						arg.TermAs[Fun[Nat, Nat]]("λv:num. θ(φ(e(v)))"))))
			G, tiling := arg.ObtainAs[Fun[Nat, resetTile]](
				"so the panel lifts to exactly one assignment G of tiles with those profiles whose sockets σ joins",
				"∃G:(num → port_environment(tile_label(C))). "+
					"    «tiled»(V, σ, λv:num. φ(e(v)), G) ∧ "+
					"    (∀h:(num → port_environment(tile_label(C))). "+
					"        «tiled»(V, σ, λv:num. φ(e(v)), h) ⇒ ∀v:num. v ∈ V ⇒ h(v) = G(v))",
				By(
					valid,
					naming,
					scheme,
					portMap,
					fewVertices,
					panel,
					oneRoot,
					listed,
					At(TileLift, n, N, A, B, a, K, t, s, ν, r, θ, Ω, V, σ, arg.TermAs[Fun[Nat, C]]("λv:num. φ(e(v))"))))
			tiled := arg.Conjuncts(
				tiling,
				"each G(v) is a tile with profile φ(e(v))",
				"σ joins the sockets of the tiles",
				"and every such assignment is G on V")
			tilesOfG, socketsOfG, onlyG := tiled[0], tiled[1], tiled[2]
			rootTiles := arg.Have(
				"its root tiles sit at the root vertices",
				"{v:num | v ∈ V ∧ θ(G(v).own.profile) = 1} = {v:num | v ∈ V ∧ θ(φ(e(v))) = 1}",
				BySets(tilesOfG))
			oneRootTile := arg.Have(
				"so G has at most one root",
				"card({v:num | v ∈ V ∧ θ(G(v).own.profile) = 1}) ≤ 1",
				ByArith(rootTiles, oneRoot))
			passing := arg.Have(
				"each tile of G passes the panel check, its panel label below A",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "G(v).own.panel < A ∧ " +
						"port_passes(t, " +
						"    θ(G(v).own.profile), " +
						"    G(v).own.panel, " +
						"    G(v).back, " +
						"    λi:num. θ(G(v).report(i).profile), " +
						"    λi:num. G(v).report(i).panel)",
				},
				By(tilesOfG))
			nonempty := arg.Conjuncts(
				arg.Simplified(assembly, Fwd(disk_knit.KnitAssemblyDef)),
				"V is finite",
				"V is not empty",
				"its records lie in R",
				"σ is a port map on V",
				"σ joins the sockets",
				"and there is at most one root")[1]
			nameOfTile := arg.Conjuncts(
				arg.Have(
					"the panel check names the vertices of G apart",
					"port_checks(V, "+
						"    σ, "+
						"    λv:num. θ(G(v).own.profile), "+
						"    A, "+
						"    t, "+
						"    normalize_on(V, 0, λv:num. G(v).own.panel)) ∧ "+
						"card({v:num | v ∈ V ∧ θ(G(v).own.profile) = 1}) = 1 ∧ "+
						"port_names(V, N, λv:num. ν(G(v).own.panel))",
					By(
						naming,
						rooted,
						nonempty,
						portMap,
						socketsOfG,
						passing,
						oneRootTile,
						At(
							EnvironmentNames,
							N,
							A,
							t,
							ν,
							arg.TermAs[Fun[resetLabel, Nat]]("λℓ:tile_label(C). θ(ℓ.profile)"),
							arg.TermAs[Fun[resetLabel, Nat]]("λℓ:tile_label(C). ℓ.panel"),
							V,
							σ,
							G))),
				"the panel labels pass the check",
				"G has one root",
				"and the names of its tiles are apart below N")
			names := arg.TermAs[Fun[Nat, Nat]]("λv:num. ν(G(v).own.panel)")
			named := arg.Have(
				"so distinct vertices carry tiles of distinct names",
				"injective_on(V, λv:num. ν(G(v).own.panel))",
				By(nameOfTile[2], port_tree_label.PortNamesDef.At(V, N, names)))
			joinedTiles := arg.Simplified(socketsOfG, Fwd(disk_knit.SocketsJoinedDef))
			reports := arg.Have(
				"each tile of G reports at a port the label of the tile behind it and the port it arrives at",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V)",
					},
					Conclusion: "G(fst(d)).report(snd(d)) = G(fst(σ(d))).own ∧ G(fst(d)).back(snd(d)) = snd(σ(d))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					dart := b.Assume()
					b.Show(
						"the report at d is the label and the port at σ(d)",
						By(
							b.Simplified(
								GroupPremises(dart, joinedTiles.At(d)),
								Fwd(pairs.PairSwapDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(pairs.PairEq)),
							dart))
				}))
			listingJoined := arg.Simplified(joined, Fwd(disk_knit.SocketsJoinedDef))
			selfLoops := arg.Have(
				"a tile of G reporting its own name and port at a port sits "+
					"on a self-loop, where the socket of R is its own reverse",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "∀p:num. " +
						"    p < 4 ∧ ν(G(v).report(p).panel) = ν(G(v).own.panel) ∧ G(v).back(p) = p ⇒ " +
						"    κ(e(v), p) = pair_swap(κ(e(v), p))",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					p := b.FixAs[Nat]("p")
					self := b.Conjuncts(
						b.Assume(),
						"p is a port",
						"the tile at v reports its own name at p",
						"and the port p")
					atPort, ownName, ownPort := self[0], self[1], self[2]
					d := b.TermAs[Prod[Nat, Nat]]("(v, p)")
					partner := b.TermAs[Prod[Nat, Nat]]("σ((v, p))")
					dart := b.Have(
						"(v, p) is a dart",
						"(v, p) ∈ port_darts(V)",
						By(
							Normalized,
							inV,
							atPort,
							port_map.PortDartMember.At(V, d),
							pairs.Fst.At(v, p),
							pairs.Snd.At(v, p)))
					partnerDart := b.Have(
						"so is its partner, at a vertex of V",
						"σ((v, p)) ∈ port_darts(V) ∧ fst(σ((v, p))) ∈ V",
						By(dart, portMap, port_map.PortMapOnDef.At(V, σ), port_map.PortDartMember.At(V, partner)))
					report := b.Have(
						"the report at p is the label and the port of the partner",
						"G(v).report(p) = G(fst(σ((v, p)))).own ∧ G(v).back(p) = snd(σ((v, p)))",
						By(Normalized, reports.At(d), dart, pairs.Fst.At(v, p), pairs.Snd.At(v, p)))
					back := b.Have(
						"so the partner has the name of v, is v, and arrives at p",
						"fst(σ((v, p))) = v ∧ snd(σ((v, p))) = p",
						By(report, inV, ownName, ownPort, partnerDart, named, functions.InjectiveOnDef.At(V, names)))
					loop := b.Have(
						"σ fixes (v, p)",
						"σ((v, p)) = (v, p)",
						By(Normalized, back, pairs.PairEta.At(partner)))
					b.Show(
						"and the socket of R joined to itself there is its own reverse",
						By(Normalized, listingJoined.At(d), loop, dart, pairs.Fst.At(v, p), pairs.Snd.At(v, p)))
				}))
			full := arg.Have(
				"each vertex of V carries the full record of its tile and its record of R",
				"∀v:num. v ∈ V ⇒ (G(v), e(v)) ∈ «records»",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					b.Show(
						"G(v) is a tile with the profile of e(v), a record of R, whose sockets "+
							"at the self-loops of the reports of G(v) are their own reverses",
						By(
							selfLoops.At(v),
							tilesOfG.At(v),
							listed.At(v),
							inV,
							pairs.Fst.At(b.TermAs[resetTile]("G(v)"), b.TermAs[D]("e(v)")),
							pairs.Snd.At(b.TermAs[resetTile]("G(v)"), b.TermAs[D]("e(v)"))))
				}))
			codes := arg.Have(
				"the codes at the two ends of a dart agree",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V)",
					},
					Conclusion: "«code»((G(fst(σ(d))), e(fst(σ(d)))), snd(σ(d))) = " +
						"«code»((G(fst(d)), e(fst(d))), snd(d))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					dart := b.Assume()
					partner := b.TermAs[Prod[Nat, Nat]]("σ(d)")
					paired := b.Have(
						"σ(d) is a dart, and σ(σ(d)) = d",
						"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
						By(dart, portMap, port_map.PortMapOnDef.At(V, σ)))
					ends := b.Have(
						"both ends sit at vertices of V",
						"fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
						By(dart, paired, port_map.PortDartMember.At(V, d), port_map.PortDartMember.At(V, partner)))
					same := b.Have(
						"ends with one name and one port are one dart, carrying one socket",
						Statement{
							Hypotheses: []string{
								"ν(G(fst(d)).own.panel) = ν(G(fst(σ(d))).own.panel)",
								"snd(d) = snd(σ(d))",
							},
							Conclusion: "κ(e(fst(σ(d))), snd(σ(d))) = κ(e(fst(d)), snd(d))",
						},
						By(
							ends,
							named,
							functions.InjectiveOnDef.At(V, names),
							pairs.PairEta.At(d),
							pairs.PairEta.At(partner)))
					b.Show(
						"the two ends read the socket of R in opposite orders",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(
							At(
								agree,
								c,
								b.TermAs[Nat]("ν(G(fst(σ(d))).own.panel)"),
								b.TermAs[Nat]("ν(G(fst(d)).own.panel)"),
								b.TermAs[Nat]("snd(σ(d))"),
								b.TermAs[Nat]("snd(d)"),
								b.TermAs[Prod[E, E]]("κ(e(fst(σ(d))), snd(σ(d)))"),
								b.TermAs[Prod[E, E]]("κ(e(fst(d)), snd(d))")),
							listingJoined.At(partner),
							paired,
							reports.At(d),
							reports.At(partner),
							dart,
							same))
				}))
			lifted := arg.TermAs[Fun[Nat, resetRecord]]("λv:num. (G(v), e(v))")
			arg.Take(lifted)
			arg.Show(
				"the full records (G(v), e(v)) lift the listing, and every lift is this one on V",
				SplitConj(
					Case(
						"they lift the listing",
						SplitConjAll(
							Case(
								"they are full records",
								By(full, set_image.ImageSubsetIff.At(lifted, V, records))),
							Case(
								"over the listed records",
								By(pairs.Snd)),
							Case(
								"and σ joins their full sockets: the tiles' sockets are joined and the codes agree",
								Simp(Fwd(disk_knit.SocketsJoinedDef)),
								Derive(func(b *Argument) {
									d := b.FixAs[Prod[Nat, Nat]]("d")
									dart := b.Assume()
									hereTile := b.TermAs[resetTile]("G(fst(d))")
									thereTile := b.TermAs[resetTile]("G(fst(σ(d)))")
									b.Show(
										"the socket at σ(d) is the reverse of the socket at d",
										By(
											joinedTiles.At(d),
											codes.At(d),
											dart,
											At(
												disk_knit.SocketLabelSwap,
												b.TermAs[resetSocket]("«socket»(G(fst(d)), snd(d))"),
												b.TermAs[Nat]("«code»((G(fst(d)), e(fst(d))), snd(d))")),
											pairs.Fst.At(thereTile, b.TermAs[D]("e(fst(σ(d)))")),
											pairs.Snd.At(thereTile, b.TermAs[D]("e(fst(σ(d)))")),
											pairs.Fst.At(hereTile, b.TermAs[D]("e(fst(d))")),
											pairs.Snd.At(hereTile, b.TermAs[D]("e(fst(d))"))))
								})))),
					Case(
						"every lift is this one on V: its tiles are a tiled assignment, so they are G",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, resetRecord]]("h")
							other := b.Conjuncts(
								b.Assume(),
								"h takes full records",
								"over the listed records",
								"and σ joins its full sockets")
							fullOfH, overListed, joinedOfH := other[0], other[1], other[2]
							joinedFull := b.Simplified(joinedOfH, Fwd(disk_knit.SocketsJoinedDef))
							tilesOfH := b.Have(
								"the tiles of h have the listed profiles and σ joins their sockets",
								"«tiled»(V, σ, λv:num. φ(e(v)), λv:num. fst(h(v)))",
								SplitConj(
									Case(
										"each is a tile with the profile of its record",
										Derive(func(m *Argument) {
											v := m.FixAs[Nat]("v")
											inV := m.Assume()
											m.Show(
												"h(v) is a full record over e(v)",
												BySets(fullOfH, overListed.At(v), inV))
										})),
									Case(
										"their sockets are the sockets the full sockets label",
										Simp(Fwd(disk_knit.SocketsJoinedDef)),
										Derive(func(m *Argument) {
											d := m.FixAs[Prod[Nat, Nat]]("d")
											dart := m.Assume()
											here := m.TermAs[resetSocket]("«socket»(fst(h(fst(d))), snd(d))")
											there := m.TermAs[resetSocket]("«socket»(fst(h(fst(σ(d)))), snd(σ(d)))")
											codeHere := m.TermAs[Nat]("«code»(h(fst(d)), snd(d))")
											codeThere := m.TermAs[Nat]("«code»(h(fst(σ(d))), snd(σ(d)))")
											m.Show(
												"the full sockets of h are joined at d",
												By(
													joinedFull.At(d),
													dart,
													At(disk_knit.SocketLabelSwap, here, codeHere),
													At(
														disk_knit.SocketLabelEq,
														there,
														m.TermAs[resetSocket]("pair_swap(«socket»(fst(h(fst(d))), snd(d)))"),
														codeThere,
														codeHere)))
										}))))
							v := b.FixAs[Nat]("v")
							inV := b.Assume()
							b.Show(
								"so h(v) is the tile G(v) over e(v)",
								By(
									onlyG.At(b.TermAs[Fun[Nat, resetTile]]("λv:num. fst(h(v))")),
									tilesOfH,
									overListed.At(v),
									inV,
									pairs.PairEta.At(b.TermAs[resetRecord]("h(v)"))))
						}))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			n, N, A, B, a, K *Expr[Nat],
			t, s *Expr[resetCheck],
			ν, r *Arrow[Nat, Nat],
			θ, γ *Arrow[C, Nat],
			Ω *Expr[Set[C]],
			R *Expr[Set[D]],
			τ, β *Arrow[D, Nat],
			κ *Arrow2[D, Nat, Prod[E, E]],
			φ *Arrow[D, C],
			c *Arrow[Prod[E, E], Nat],
			y *Arrow[Nat, Nat],
			valid, naming, rooted, scheme, knit, finiteR, finiteΩ, profiles, marks, small, coded Fact,
		) {
			tiles := arg.TermAs[Set[resetTile]]("«tiles»")
			records := arg.TermAs[Set[resetRecord]]("«records»")
			sockets := arg.TermAs[Set[Prod[E, E]]]("«sockets»")
			finiteTiles := arg.Have(
				"over finitely many profiles the tiles are finitely many",
				"finite(«tiles»)",
				By(finiteΩ, At(TileFootprint, A, B, t, s, ν, θ, Ω)))
			paired := arg.Have(
				"a full record pairs a tile with a record of R",
				"«records» ⊆ set_cross(«tiles», R)",
				BySets(set_product.InCrossProjections))
			finite := arg.Have(
				"so the full records are finitely many",
				"finite(«records»)",
				By(
					finiteTiles,
					finiteR,
					paired,
					finite_set.FiniteProduct.At(tiles, R),
					finite_set.FiniteSubset.At(records, arg.TermAs[Set[resetRecord]]("set_cross(«tiles», R)"))))
			projected := arg.Have(
				"a full record lies over a record of R",
				"image(snd, «records») ⊆ R",
				BySets())
			kept := arg.Have(
				"whose terminal and bit are those of its profile",
				Statement{
					Binders: "∀q:prod(port_environment(tile_label(C)), D).",
					Hypotheses: []string{
						"q ∈ «records»",
					},
					Conclusion: "τ(snd(q)) = θ(fst(q).own.profile) ∧ β(snd(q)) = γ(fst(q).own.profile)",
				},
				By(Normalized, marks))
			compatible := arg.Have(
				"full sockets the port map may join lie over sockets of R it may join",
				Statement{
					Binders: "∀q q':prod(port_environment(tile_label(C)), D). ∀p p':num.",
					Hypotheses: []string{
						"q ∈ «records»",
						"q' ∈ «records»",
						"p < 4",
						"p' < 4",
						"«full»(q, p) = pair_swap(«full»(q', p'))",
					},
					Conclusion: "κ(snd(q), p) = pair_swap(κ(snd(q'), p'))",
				},
				Derive(func(b *Argument) {
					b.FixAs[resetRecord]("q")
					b.FixAs[resetRecord]("q'")
					p := b.FixAs[Nat]("p")
					pʹ := b.FixAs[Nat]("p'")
					given := b.Conjuncts(
						b.Assume(),
						"q is a full record",
						"so is q'",
						"p is a port",
						"so is p'",
						"and the full sockets of q at p and of q' at p' are reverses of one another")
					fullQ, fullQʹ, portP, portPʹ, reversed := given[0], given[1], given[2], given[3], given[4]
					socketQ := b.TermAs[resetSocket]("«socket»(fst(q), p)")
					socketQʹ := b.TermAs[resetSocket]("«socket»(fst(q'), p')")
					codeQ := b.TermAs[Nat]("«code»(q, p)")
					codeQʹ := b.TermAs[Nat]("«code»(q', p')")
					halves := b.Conjuncts(
						b.Have(
							"so the tile sockets are reverses of one another and the codes agree",
							"«socket»(fst(q), p) = pair_swap(«socket»(fst(q'), p')) ∧ «code»(q, p) = «code»(q', p')",
							By(
								reversed,
								At(disk_knit.SocketLabelSwap, socketQʹ, codeQʹ),
								At(
									disk_knit.SocketLabelEq,
									socketQ,
									b.TermAs[resetSocket]("pair_swap(«socket»(fst(q'), p'))"),
									codeQ,
									codeQʹ))),
						"the tile sockets are reverses of one another",
						"and the codes agree")
					tileSockets, codesAgree := halves[0], halves[1]
					reported := b.Have(
						"so the tile of q reports at p the label of the "+
							"tile of q' and the port p', and the other way round",
						"fst(q).report(p) = fst(q').own ∧ "+
							"fst(q).back(p) = p' ∧ "+
							"fst(q').report(p') = fst(q).own ∧ "+
							"fst(q').back(p') = p",
						By(b.Simplified(
							tileSockets,
							Fwd(pairs.PairSwapDef),
							Fwd(pairs.Fst),
							Fwd(pairs.Snd),
							Fwd(pairs.PairEq))))
					inSockets := b.Have(
						"the two sockets of R there and their reverses are sockets of R",
						"κ(snd(q), p) ∈ «sockets» ∧ "+
							"pair_swap(κ(snd(q), p)) ∈ «sockets» ∧ "+
							"κ(snd(q'), p') ∈ «sockets» ∧ "+
							"pair_swap(κ(snd(q'), p')) ∈ «sockets»",
						BySets(fullQ, fullQʹ, portP, portPʹ))
					tie := b.Have(
						"at one name and one port both full records sit at "+
							"self-loops, where the sockets are their own reverses",
						Statement{
							Hypotheses: []string{
								"ν(fst(q).own.panel) = ν(fst(q').own.panel)",
								"p = p'",
							},
							Conclusion: "κ(snd(q), p) = pair_swap(κ(snd(q), p)) ∧ κ(snd(q'), p') = pair_swap(κ(snd(q'), p'))",
						},
						By(fullQ, fullQʹ, portP, portPʹ, reported))
					behind := b.Conjuncts(
						reported,
						"the tile of q reports the label of the tile of q' at p",
						"and the port p'",
						"the tile of q' reports the label of the tile of q at p'",
						"and the port p")
					readCodes := b.Simplified(
						codesAgree,
						Fwd(behind[0]),
						Fwd(behind[1]),
						Fwd(behind[2]),
						Fwd(behind[3]))
					b.Show(
						"the two ends read one code, so the sockets are reverses of one another",
						By(
							At(
								reverse,
								sockets,
								c,
								b.TermAs[Nat]("ν(fst(q).own.panel)"),
								b.TermAs[Nat]("ν(fst(q').own.panel)"),
								p,
								pʹ,
								b.TermAs[Prod[E, E]]("κ(snd(q), p)"),
								b.TermAs[Prod[E, E]]("κ(snd(q'), p')")),
							coded,
							inSockets,
							tie,
							readCodes))
				}))
			profileTerminals := arg.Have(
				"the profile of a record of R carries its terminal",
				"∀j:D. j ∈ R ⇒ θ(φ(j)) = τ(j)",
				By(marks))
			lifts := arg.Have(
				"every listing of a configuration of the kit whose sockets a port "+
					"map joins lifts along it to exactly one listing of full records",
				Statement{
					Binders: "∀V:set(num). ∀e:(num → D). ∀σ:(prod(num, num) → prod(num, num)).",
					Hypotheses: []string{
						"finite(V)",
						"injective_on(V, e)",
						"image(e, V) ∈ disk_configurations(R, n, τ, β, κ, y)",
						"port_map_on(V, σ)",
						"sockets_joined(V, σ, e, κ)",
					},
					Conclusion: "∃g:(num → prod(port_environment(tile_label(C)), D)). " +
						"    «lift»(V, σ, e, g) ∧ " +
						"    (∀h:(num → prod(port_environment(tile_label(C)), D)). " +
						"        «lift»(V, σ, e, h) ⇒ ∀v:num. v ∈ V ⇒ h(v) = g(v))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Nat]]("V")
					e := b.FixAs[Fun[Nat, D]]("e")
					σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
					listing := b.Assume()
					b.Show(
						"the lifting of a listing, under the certificates and the knit",
						By(
							valid,
							naming,
							rooted,
							scheme,
							knit,
							profiles,
							profileTerminals,
							small,
							listing,
							At(lifting, n, N, A, B, a, K, t, s, ν, r, θ, Ω, R, τ, β, κ, φ, c, y, V, e, σ)))
				}))
			terminal := arg.TermAs[Fun[resetRecord, Nat]](
				"λq:prod(port_environment(tile_label(C)), D). θ(fst(q).own.profile)")
			bit := arg.TermAs[Fun[resetRecord, Nat]](
				"λq:prod(port_environment(tile_label(C)), D). γ(fst(q).own.profile)")
			fullSockets := arg.TermAs[Fun2[resetRecord, Nat, Prod[resetKey, resetKey]]]("«full»")
			forget := arg.TermAs[Fun[resetRecord, D]]("snd")
			projection := arg.Have(
				"so snd projects the full records onto the kit, keeping "+
					"terminals and bits and carrying joinable sockets",
				"knit_projection(«records», "+
					"    λq:prod(port_environment(tile_label(C)), D). θ(fst(q).own.profile), "+
					"    λq:prod(port_environment(tile_label(C)), D). γ(fst(q).own.profile), "+
					"    «full», "+
					"    R, "+
					"    τ, "+
					"    β, "+
					"    κ, "+
					"    snd)",
				Simp(Fwd(disk_knit.KnitProjectionDef)),
				By(projected, kept, compatible))
			oneToOne := arg.Have(
				"snd is one-to-one on every configuration of full records",
				"∀S:set(prod(port_environment(tile_label(C)), D)). S ∈ «upper» ⇒ injective_on(S, snd)",
				Derive(func(b *Argument) {
					S := b.FixAs[Set[resetRecord]]("S")
					upper := b.Assume()
					b.Show(
						"distinct full records of a configuration hold distinct records of R",
						By(
							knit,
							finite,
							projection,
							upper,
							At(
								disk_knit.ProjectConfiguration, records, n, terminal, bit, fullSockets, R, τ, β, κ, forget, y, S)))
				}))
			bijection := arg.Have(
				"S ↦ image(snd, S) maps the configurations of full records one-to-one onto those of the kit",
				"bijective_on(«upper», "+
					"    disk_configurations(R, n, τ, β, κ, y), "+
					"    λS:set(prod(port_environment(tile_label(C)), D)). image(snd, S))",
				By(
					knit,
					finite,
					finiteR,
					projection,
					lifts,
					At(disk_knit.ProjectBijection, records, n, terminal, bit, fullSockets, R, τ, β, κ, forget, y)))
			arg.Show(
				"the full records are finitely many and refine the old kit",
				By(finite, oneToOne, bijection))
		})
	}),
})}
