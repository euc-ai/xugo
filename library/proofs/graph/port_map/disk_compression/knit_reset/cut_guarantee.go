package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/certified_separator"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CutGuarantee — the cutting half of the separator's guarantee: an assembly of tiles whose sockets
// a port map joins, named apart below N by the names ν of its panel labels, is cut as the separator
// promises by the parts r of its separator labels. The separator labels pass the separator check on
// the map, read with those names (EnvironmentChecks), so the scheme cuts the map by the parts of the
// separator labels extended by 0 off V; the cut reads its parts on V alone (PortCutOnVertices).
var CutGuarantee = cutGuaranteeThm{family.Add(registry.ProofEntry{
	Name: "CutGuarantee",
	Key:  "prop_17247c7dbf7945dc",
	Build: family.Theorem(Statement{
		Binders: "∀N A B a K:num. " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν r:(num → num). " +
			"∀θ:(C → num). " +
			"∀Ω:set(C). " +
			"∀V:set(num). " +
			"∀f:(num → port_environment(tile_label(C))). " +
			"∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_scheme(a, K, N, B, s, r)",
			"image(f, V) ⊆ «tiles»",
			"port_map_on(V, σ)",
			"sockets_joined(V, σ, f, «socket»)",
			"port_names(V, N, λv:num. ν(f(v).own.panel))",
		},
		Conclusion: "port_cut(V, σ, a, K, λv:num. ν(f(v).own.panel), λv:num. r(f(v).own.separator))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λx:port_environment(tile_label(C)). λp:num. " +
				"    ((x.own, p), (x.report(p), x.back(p)))"},
		},
	},
		func(
			arg *Argument,
			N, A, B, a, K *Expr[Nat],
			t, s *Expr[resetCheck],
			ν, r *Arrow[Nat, Nat],
			θ *Arrow[C, Nat],
			Ω *Expr[Set[C]],
			V *Expr[Set[Nat]],
			f *Arrow[Nat, resetTile],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			scheme, tiles, portMap, joined, named Fact,
		) {
			separator := arg.TermAs[Fun[resetLabel, Nat]]("λℓ:tile_label(C). ℓ.separator")
			name := arg.TermAs[Fun[resetLabel, Nat]]("λℓ:tile_label(C). ν(ℓ.panel)")
			names := arg.TermAs[Fun[Nat, Nat]]("λv:num. ν(f(v).own.panel)")
			labels := arg.TermAs[Fun[Nat, Nat]]("normalize_on(V, 0, λv:num. f(v).own.separator)")
			keys := arg.TermAs[Fun[Nat, Nat]]("λu:num. r(normalize_on(V, 0, λv:num. f(v).own.separator, u))")
			parts := arg.TermAs[Fun[Nat, Nat]]("λv:num. r(f(v).own.separator)")
			separatorPass := arg.Have(
				"each tile passes the separator check, its separator label below B",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "f(v).own.separator < B ∧ " +
						"port_passes(s, " +
						"    ν(f(v).own.panel), " +
						"    f(v).own.separator, " +
						"    f(v).back, " +
						"    λi:num. ν(f(v).report(i).panel), " +
						"    λi:num. f(v).report(i).separator)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					b.Show(
						"its tile is one of the assembly's",
						BySets(inV, tiles, set_image.FunInImage.At(f, V, v)))
				}))
			separatorChecks := arg.Have(
				"so the separator labels, 0 off V, pass the separator check read with the names",
				"port_checks(V, "+
					"    σ, "+
					"    λv:num. ν(f(v).own.panel), "+
					"    B, "+
					"    s, "+
					"    normalize_on(V, 0, λv:num. f(v).own.separator))",
				By(portMap, joined, separatorPass, At(EnvironmentChecks, B, s, name, separator, V, σ, f)))
			promised := arg.Unfolded(scheme, certified_separator.PortSchemeDef)
			promise := arg.Have(
				"the scheme's promise at the names of the tiles: a "+
					"labelling the separator check passes cuts the map",
				Statement{
					Binders: "∀z:(num → num).",
					Hypotheses: []string{
						"port_checks(V, σ, λv:num. ν(f(v).own.panel), B, s, z)",
					},
					Conclusion: "port_cut(V, σ, a, K, λv:num. ν(f(v).own.panel), λu:num. r(z(u)))",
				},
				By(promised.At(V, σ, names), portMap, named))
			cut := arg.Have(
				"so the parts of the separator labels cut it",
				"port_cut(V, "+
					"    σ, "+
					"    a, "+
					"    K, "+
					"    λv:num. ν(f(v).own.panel), "+
					"    λu:num. r(normalize_on(V, 0, λv:num. f(v).own.separator, u)))",
				By(promise.At(labels), separatorChecks))
			agree := arg.Have(
				"on V the parts are those of the tiles",
				"∀u:num. u ∈ V ⇒ r(normalize_on(V, 0, λv:num. f(v).own.separator, u)) = r(f(u).own.separator)",
				Derive(func(b *Argument) {
					u := b.FixAs[Nat]("u")
					inV := b.Assume()
					b.Show(
						"normalized on V the separator label is the tile's",
						By(
							inV,
							functions.NormalizeOnIn.At(
								V,
								b.TermAs[Nat]("0"),
								b.TermAs[Fun[Nat, Nat]]("λv:num. f(v).own.separator"),
								u)))
				}))
			arg.Show(
				"the cut reads its parts on V alone",
				By(
					cut,
					portMap,
					agree,
					certified_separator.PortCutOnVertices.At(V, σ, a, K, names, names, keys, parts)))
		}),
})}

// TileConfigurationNames — a configuration of tiles, a set of tiles whose sockets balance and which
// has one root, is named apart below N: the names of its tiles are one-to-one and below N, so it has
// at most N tiles. Over finitely many profiles the tiles are finitely many (TileFootprint), so the
// configuration is listed as an assembly of tiles (ListedAssembly), which the panel check names
// apart below N (EnvironmentNames). The listing is one-to-one onto the configuration, so its names
// are the configuration's, and they embed the configuration in the numbers below N.
var TileConfigurationNames = tileConfigurationNamesThm{family.Add(registry.ProofEntry{
	Name: "TileConfigurationNames",
	Key:  "prop_63a8f4b2cf8d970d",
	Build: family.Theorem(Statement{
		Binders: "∀N A B:num. " +
			"∀t s:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν:(num → num). " +
			"∀θ:(C → num). " +
			"∀Ω:set(C). " +
			"∀S:set(port_environment(tile_label(C))).",
		Hypotheses: []string{
			"∀U:set(num). ∀τ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
				"    port_map_on(U, τ) ∧ card({u:num | u ∈ U ∧ ρ(u) = 1}) = 1 ∧ port_checks(U, τ, ρ, A, t, y) ⇒ " +
				"    port_names(U, N, λu:num. ν(y(u)))",
			"∀U:set(num). ∀τ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
				"    port_map_on(U, τ) ∧ U ≠ ∅ ∧ port_checks(U, τ, ρ, A, t, y) ⇒ ∃u:num. u ∈ U ∧ ρ(u) = 1",
			"finite(Ω)",
			"S ⊆ «tiles»",
			"disk_balanced(S, «socket», λx:port_environment(tile_label(C)). 1)",
			"card({x:port_environment(tile_label(C)) | x ∈ S ∧ θ(x.own.profile) = 1}) = 1",
		},
		Conclusion: "injective_on(S, λx:port_environment(tile_label(C)). ν(x.own.panel)) ∧ " +
			"(∀x:port_environment(tile_label(C)). x ∈ S ⇒ ν(x.own.panel) < N) ∧ " +
			"card(S) ≤ N",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λx:port_environment(tile_label(C)). λp:num. " +
				"    ((x.own, p), (x.report(p), x.back(p)))"},
		},
	},
		func(
			arg *Argument,
			N, A, B *Expr[Nat],
			t, s *Expr[resetCheck],
			ν *Arrow[Nat, Nat],
			θ *Arrow[C, Nat],
			Ω *Expr[Set[C]],
			S *Expr[Set[resetTile]],
			naming, rooted, finiteΩ, tiles, balanced, oneRoot Fact,
		) {
			allTiles := arg.TermAs[Set[resetTile]]("«tiles»")
			name := arg.TermAs[Fun[resetTile, Nat]]("λx:port_environment(tile_label(C)). ν(x.own.panel)")
			terminal := arg.TermAs[Fun[resetTile, Nat]]("λx:port_environment(tile_label(C)). θ(x.own.profile)")
			socket := arg.TermAs[Fun2[resetTile, Nat, resetSocket]]("«socket»")
			finiteS := arg.Have(
				"over finitely many profiles the tiles are finitely many, and so is S",
				"finite(S)",
				By(finiteΩ, tiles, At(TileFootprint, A, B, t, s, ν, θ, Ω), finite_set.FiniteSubset.At(S, allTiles)))
			V, e, σ, listing := arg.Obtain3As[Set[Nat], Fun[Nat, resetTile], Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"S is listed one-to-one by an assembly of tiles",
				"∃V:set(num). ∃e:(num → port_environment(tile_label(C))). ∃σ:(prod(num, num) → prod(num, num)). "+
					"    bijective_on(V, S, e) ∧ "+
					"    knit_assembly(«tiles», "+
					"        λx:port_environment(tile_label(C)). θ(x.own.profile), "+
					"        «socket», "+
					"        V, "+
					"        e, "+
					"        σ)",
				By(finiteS, tiles, balanced, oneRoot, At(disk_knit.ListedAssembly, allTiles, S, terminal, socket)))
			parts := arg.Conjuncts(
				listing,
				"e lists S one-to-one",
				"on an assembly of tiles")
			listed := arg.Conjuncts(
				arg.Unfolded(parts[0], functions.BijectiveOnDef),
				"e is one-to-one on V",
				"and lists S")
			ontoS := listed[1]
			assembled := arg.Conjuncts(
				arg.Simplified(parts[1], Fwd(disk_knit.KnitAssemblyDef)),
				"V is finite",
				"V is not empty",
				"its tiles are tiles",
				"σ is a port map on V",
				"σ joins the sockets",
				"and there is at most one root")
			nonempty, tilesOfV, portMap, joined, atMostOneRoot :=
				assembled[1], assembled[2], assembled[3], assembled[4], assembled[5]
			passing := arg.Have(
				"every tile of the assembly passes the panel check",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "e(v).own.panel < A ∧ " +
						"port_passes(t, " +
						"    θ(e(v).own.profile), " +
						"    e(v).own.panel, " +
						"    e(v).back, " +
						"    λi:num. θ(e(v).report(i).profile), " +
						"    λi:num. e(v).report(i).panel)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					b.Show(
						"its tile is a tile",
						BySets(inV, tilesOfV, set_image.FunInImage.At(e, V, v)))
				}))
			named := arg.Conjuncts(
				arg.Have(
					"the panel check names the assembly apart below N",
					"port_checks(V, "+
						"    σ, "+
						"    λv:num. θ(e(v).own.profile), "+
						"    A, "+
						"    t, "+
						"    normalize_on(V, 0, λv:num. e(v).own.panel)) ∧ "+
						"card({v:num | v ∈ V ∧ θ(e(v).own.profile) = 1}) = 1 ∧ "+
						"port_names(V, N, λv:num. ν(e(v).own.panel))",
					By(
						naming,
						rooted,
						nonempty,
						portMap,
						joined,
						passing,
						atMostOneRoot,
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
							e))),
				"the panel labels pass the check",
				"the assembly has one root",
				"and its vertices are named apart below N")
			listingNames := arg.TermAs[Fun[Nat, Nat]]("λv:num. ν(e(v).own.panel)")
			namesV := arg.Conjuncts(
				arg.Unfolded(named[2], port_tree_label.PortNamesDef),
				"the names of the listing are one-to-one",
				"and below N")
			namedApart, namedBelow := namesV[0], namesV[1]
			below := arg.Have(
				"every tile of S is listed, so its name is below N",
				"∀x:port_environment(tile_label(C)). x ∈ S ⇒ ν(x.own.panel) < N",
				BySets(ontoS, namedBelow))
			apart := arg.Have(
				"so two tiles of S with one name are one tile",
				"∀x y:port_environment(tile_label(C)). x ∈ S ∧ y ∈ S ∧ ν(x.own.panel) = ν(y.own.panel) ⇒ x = y",
				Derive(func(b *Argument) {
					b.FixAs[resetTile]("x")
					b.FixAs[resetTile]("y")
					given := b.Assume()
					_, atI := b.ObtainAs[Nat](
						"x is listed at a vertex i",
						"∃i:num. i ∈ V ∧ e(i) = x",
						BySets(ontoS, given))
					_, atJ := b.ObtainAs[Nat](
						"and y at a vertex j",
						"∃j:num. j ∈ V ∧ e(j) = y",
						BySets(ontoS, given))
					b.Show(
						"their names agree, so i = j and x = y",
						By(namedApart, functions.InjectiveOnDef.At(V, listingNames), atI, atJ, given))
				}))
			oneToOne := arg.Have(
				"the names are one-to-one on S",
				"injective_on(S, λx:port_environment(tile_label(C)). ν(x.own.panel))",
				By(apart, functions.InjectiveOnDef.At(S, name)))
			inRange := arg.Have(
				"the names of S are numbers below N",
				"image(λx:port_environment(tile_label(C)). ν(x.own.panel), S) ⊆ {i:num | i < N}",
				BySets(below))
			size := arg.Have(
				"so S has as many tiles as names, at most N",
				"card(S) ≤ N",
				ByArith(
					oneToOne,
					finiteS,
					inRange,
					cardinality.CardImageInj.At(name, S),
					num_segment.FiniteBelowStrict.At(N),
					cardinality.CardSubset.At(
						arg.TermAs[Set[Nat]]("image(λx:port_environment(tile_label(C)). ν(x.own.panel), S)"),
						arg.TermAs[Set[Nat]]("{i:num | i < N}")),
					num_segment.CardBelowStrict.At(N)))
			arg.Show(
				"the names are one-to-one below N, and S has at most N tiles",
				By(oneToOne, below, size))
		}),
})}
