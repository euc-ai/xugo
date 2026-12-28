package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// KnitAssemblyRooted — records placed on vertices, joined along reversed sockets by a port map,
// with exactly one root form an assembly: the root is a vertex, so the vertices are not empty, and
// one root is at most one.
var KnitAssemblyRooted = knitAssemblyRootedThm{family.Add(registry.ProofEntry{
	Name: "KnitAssemblyRooted",
	Key:  "prop_6335a4a80e64ed3e",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"image(f, V) ⊆ R",
			"port_map_on(V, σ)",
			"sockets_joined(V, σ, f, κ)",
			"card({v:num | v ∈ V ∧ t(f(v)) = 1}) = 1",
		},
		Conclusion: "knit_assembly(R, t, κ, V, f, σ)",
	}, func(
		a *Argument,
		R *Expr[Set[A]],
		t *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		V *Expr[Set[Nat]],
		f *Arrow[Nat, A],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		records, portMap, joined, oneRoot Fact,
	) {
		finite := a.Have(
			"a port map lives on finitely many vertices",
			"finite(V)",
			By(portMap, port_map.PortMapFinite.At(V, σ)))
		roots := a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ t(f(v)) = 1}")
		someRoot := a.Have(
			"the root is a vertex",
			"{v:num | v ∈ V ∧ t(f(v)) = 1} ≠ ∅",
			ByArith(
				oneRoot,
				finite,
				finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. t(f(v)) = 1")),
				cardinality.CardEqZero.At(roots)))
		nonempty := a.Have(
			"so V is not empty",
			"V ≠ ∅",
			BySets(someRoot))
		a.Show(
			"and one root is at most one",
			Simp(Fwd(KnitAssemblyDef)),
			ByArith(finite, nonempty, records, portMap, joined, oneRoot))
	}),
})}

// KnitAssemblyHasRoot — every assembly of a knit has exactly one root: the knit makes it a panel,
// a panel has a first terminal, and it sits on a root.
var KnitAssemblyHasRoot = knitAssemblyHasRootThm{family.Add(registry.ProofEntry{
	Name: "KnitAssemblyHasRoot",
	Key:  "prop_5c9e1cbd7b2c4d85",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"knit_assembly(R, t, κ, V, f, σ)",
		},
		Conclusion: "card({v:num | v ∈ V ∧ t(f(v)) = 1}) = 1",
	}, func(
		a *Argument,
		R *Expr[Set[A]],
		n *Expr[Nat],
		t *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		V *Expr[Set[Nat]],
		f *Arrow[Nat, A],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		knit, assembly Fact,
	) {
		disk := a.Have(
			"the knit makes the assembly its disk",
			"knit_disk(n, t, κ, V, f, σ)",
			By(knit, assembly, DiskKnitDef.At(R, n, t, κ)))
		panel := a.Have(
			"so the port map is a panel marked by the terminal labels",
			"port_panel(V, σ, n, λv:num. t(f(v)))",
			By(disk, At(KnitDiskDef, n, t, κ, V, f, σ)))
		few := a.Have(
			"an assembly has at most one root",
			"card({v:num | v ∈ V ∧ t(f(v)) = 1}) ≤ 1",
			By(assembly, At(KnitAssemblyDef, R, t, κ, V, f, σ)))
		_, parts := a.UnpackAs[Fun[Nat, Prod[Nat, Nat]]](
			a.Unfolded(panel, panel_certificate.PortPanelDef),
			"b")
		parted := a.Conjuncts(
			parts,
			"b lists the marked terminals",
			"σ is a patch along b",
			"and a disk along b")
		marked, patch := parted[0], parted[1]
		terminal := a.Have(
			"a patch has a terminal",
			"0 < n",
			By(patch, port_map.PortPatchWindow))
		listed := a.Conjuncts(
			a.Unfolded(marked, panel_certificate.PortMarkedDef),
			"the terminals sit at port 0 of vertices marked with their indices plus one",
			"and every marked vertex carries a terminal")
		first := a.Have(
			"terminal 0 sits at a vertex marked 1",
			"fst(b(0)) ∈ V ∧ t(f(fst(b(0)))) = 1",
			By(terminal, listed[0].At(a.TermAs[Nat]("0"))))
		root := a.Have(
			"so some vertex is a root",
			"{v:num | v ∈ V ∧ t(f(v)) = 1} ≠ ∅",
			BySets(first))
		finite := a.Have(
			"the assembly is finite",
			"finite(V)",
			By(assembly, At(KnitAssemblyDef, R, t, κ, V, f, σ)))
		a.Show(
			"so it has one root",
			ByArith(
				few,
				root,
				finite,
				finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. t(f(v)) = 1")),
				cardinality.CardEqZero.At(a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ t(f(v)) = 1}"))))
	}),
})}

// ListedAssembly — a finite set S of records of R whose sockets balance, with exactly one root, is
// listed one-to-one by an assembly: S is listed by the numbers below its size, and a listing of a
// balanced set is joined by a port map (ListedPortMap).
var ListedAssembly = listedAssemblyThm{family.Add(registry.ProofEntry{
	Name: "ListedAssembly",
	Key:  "prop_1daa88df1d104e51",
	Build: family.Theorem(Statement{
		Binders: "∀R S:set(A). ∀t:(A → num). ∀κ:(A → num → prod(B, B)).",
		Hypotheses: []string{
			"finite(S)",
			"S ⊆ R",
			"disk_balanced(S, κ, λj:A. 1)",
			"card({j:A | j ∈ S ∧ t(j) = 1}) = 1",
		},
		Conclusion: "∃V:set(num). ∃f:(num → A). ∃σ:(prod(num, num) → prod(num, num)). " +
			"    bijective_on(V, S, f) ∧ knit_assembly(R, t, κ, V, f, σ)",
	}, func(
		a *Argument,
		R, S *Expr[Set[A]],
		t *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		finite, inside, balanced, oneRoot Fact,
	) {
		enumeration := a.Have(
			"S is enumerated by the numbers below its size",
			"∃e:(num → A). "+
				"    (∀i:num. i < card(S) ⇒ e(i) ∈ S) ∧ "+
				"    (∀x:A. x ∈ S ⇒ ∃i:num. i < card(S) ∧ e(i) = x) ∧ "+
				"    injective_on({i:num | i < card(S)}, e)",
			By(finite, num_segment.FiniteEnumeration.At(S)))
		e, enumerated := a.UnpackAs[Fun[Nat, A]](enumeration, "e")
		clauses := a.Conjuncts(
			enumerated,
			"e lands in S",
			"reaches every record of S",
			"and is one-to-one below the size")
		lands, reaches, oneToOne := clauses[0], clauses[1], clauses[2]
		below := a.TermAs[Set[Nat]]("{i:num | i < card(S)}")
		onto := a.Have(
			"e carries the numbers below the size onto S",
			"image(e, {i:num | i < card(S)}) = S",
			BySets(lands, reaches))
		listing := a.Have(
			"so e lists S one-to-one",
			"bijective_on({i:num | i < card(S)}, S, e)",
			By(onto, oneToOne, functions.BijectiveOnDef.At(below, S, e)))
		finiteBelow := a.Have(
			"there are finitely many numbers below the size",
			"finite({i:num | i < card(S)})",
			By(num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("card(S)"))))
		σ, joining := a.UnpackAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
			a.Have(
				"the sockets of the listing balance, so a port map joins them",
				"∃σ:(prod(num, num) → prod(num, num)). "+
					"    port_map_on({i:num | i < card(S)}, σ) ∧ sockets_joined({i:num | i < card(S)}, σ, e, κ)",
				By(balanced, finiteBelow, listing, ListedPortMap.At(below, e, κ, S))),
			"σ")
		joined := a.Conjuncts(
			joining,
			"σ is a port map on the numbers below the size",
			"joining the sockets of the listing")
		roots := a.Have(
			"the listing has as many roots as S, one",
			"card({v:num | v ∈ {i:num | i < card(S)} ∧ t(e(v)) = 1}) = 1",
			By(
				oneRoot,
				finiteBelow,
				listing,
				ListedCount.At(below, e, S, a.TermAs[Fun[A, Bool]]("λj:A. t(j) = 1"))))
		records := a.Have(
			"its records are records of R",
			"image(e, {i:num | i < card(S)}) ⊆ R",
			BySets(onto, inside))
		assembled := a.Have(
			"so the listing is an assembly",
			"knit_assembly(R, t, κ, {i:num | i < card(S)}, e, σ)",
			By(records, joined[0], joined[1], roots, KnitAssemblyRooted.At(R, t, κ, below, e, σ)))
		a.Take(below)
		a.Take(e)
		a.Take(σ)
		a.Show(
			"the listing of S below its size",
			By(listing, assembled))
	}),
})}
