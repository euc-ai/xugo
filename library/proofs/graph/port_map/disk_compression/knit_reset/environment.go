package knit_reset

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// EnvironmentChecks — let the environments F(v) at the vertices of a port map have their sockets
// joined along it, the socket of a dart pairing the own label of its environment and its port with
// the label and the port reported there; and read off a label an input, by ρ, and a check label, by
// z. Then every environment passes a radius-one test t on its own input and check label and the
// ports, inputs and check labels it reports, its check label below A, exactly when the check labels,
// 0 off V, pass the checks of t on the map itself, read with the inputs of the environments. A
// joined socket at a dart reports the label behind it and the port it arrives at, so at a vertex
// the reports of its four ports are the ports, inputs and check labels behind them; off the ports
// the test reads 0 on both sides.
var EnvironmentChecks = environmentChecksThm{family.Add(registry.ProofEntry{
	Name: "EnvironmentChecks",
	Key:  "prop_b3fa1da3a71fd1c0",
	Build: family.Theorem(Statement{
		Binders: "∀A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ρ z:(C → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀F:(num → port_environment(C)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"sockets_joined(V, σ, F, «socket»)",
		},
		Conclusion: "(∀v:num. " +
			"    v ∈ V ⇒ " +
			"    z(F(v).own) < A ∧ " +
			"    port_passes(t, " +
			"        ρ(F(v).own), " +
			"        z(F(v).own), " +
			"        F(v).back, " +
			"        λi:num. ρ(F(v).report(i)), " +
			"        λi:num. z(F(v).report(i)))) ⇔ " +
			"port_checks(V, σ, λv:num. ρ(F(v).own), A, t, normalize_on(V, 0, λv:num. z(F(v).own)))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λx:port_environment(C). λp:num. ((x.own, p), (x.report(p), x.back(p)))"},
		},
	},
		func(
			a *Argument,
			A *Expr[Nat],
			t Term,
			ρ, z *Arrow[C, Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			F *Arrow[Nat, PortEnvironment[C]],
			portMap, joined Fact,
		) {
			labels := a.TermAs[Fun[Nat, Nat]]("λv:num. COND(v ∈ V, z(F(v).own), 0)")
			sockets := a.Simplified(
				joined,
				Fwd(disk_knit.SocketsJoinedDef),
				Fwd(pairs.PairSwapDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(pairs.PairEq))
			reports := a.Have(
				"a joined socket reports at each dart the label behind it and the port it arrives at",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V)",
					},
					Conclusion: "F(fst(d)).report(snd(d)) = F(fst(σ(d))).own ∧ F(fst(d)).back(snd(d)) = snd(σ(d))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					dart := b.Assume()
					b.Show(
						"the first half of the socket at σ(d) is the second half of the socket at d",
						By(sockets.At(d), dart))
				}))
			read := a.Have(
				"at a vertex the reported ports, inputs and check labels are those behind its ports",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "(λi:num. COND(i < 4, F(v).back(i), 0)) = (λi:num. COND(i < 4, snd(σ((v, i))), 0)) ∧ " +
						"(λi:num. COND(i < 4, ρ(F(v).report(i)), 0)) = " +
						"(λi:num. COND(i < 4, ρ(F(fst(σ((v, i)))).own), 0)) ∧ " +
						"(λi:num. COND(i < 4, z(F(v).report(i)), 0)) = " +
						"(λi:num. COND(i < 4, COND(fst(σ((v, i))) ∈ V, z(F(fst(σ((v, i)))).own), 0), 0))",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					behind := b.Have(
						"the report at each port of v names the environment behind it, at a vertex of V",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < 4",
							},
							Conclusion: "F(v).report(i) = F(fst(σ((v, i)))).own ∧ " +
								"F(v).back(i) = snd(σ((v, i))) ∧ " +
								"fst(σ((v, i))) ∈ V",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							atPort := c.Assume()
							dart := c.TermAs[Prod[Nat, Nat]]("(v, i)")
							c.Show(
								"the report at (v, i) is true, and the vertex behind it lies in V",
								SplitConj(
									Case(
										"(v, i) is a dart, where the report is true",
										By(
											reports.At(dart),
											port_map.PortDartAt.At(V, v, i),
											inV,
											atPort,
											pairs.Fst.At(v, i),
											pairs.Snd.At(v, i))),
									Case(
										"a port map keeps the vertex behind it in V",
										By(port_map.PortMapDart.At(V, σ, v, i), portMap, inV, atPort))))
						}))
					pointwise := Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < 4"))
						c.When(
							"at a port, read the environment behind it",
							func(d *Argument, atPort Fact) {
								d.Show(
									"the report there is the environment behind",
									By(behind.At(i), atPort))
							})
						c.Otherwise(
							"off the ports both readings are 0",
							func(d *Argument, off Fact) {
								d.Show(
									"both sides are 0",
									By(off))
							})
					})
					b.Show(
						"each of the three readings agrees with what lies behind",
						SplitConjAll(
							Case(
								"the ports",
								Funext(),
								pointwise),
							Case(
								"the inputs",
								Funext(),
								pointwise),
							Case(
								"and the check labels",
								Funext(),
								pointwise)))
				}))
			a.Do(Simp(
				Fwd(port_tree_label.PortChecksDef),
				Fwd(port_tree_label.PortPassesDef),
				Fwd(functions.NormalizeOnDef)))
			a.Iff()
			a.Forward(
				"environments that pass make their check labels pass the checks",
				func(b *Argument, pass Fact) {
					b.Show(
						"the check labels lie below A on V and vanish off it, and each vertex passes",
						SplitConj(
							Case(
								"the check labels lie below A on V and vanish off it",
								Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
								BySets(pass)),
							Case(
								"each vertex passes as its environment does",
								Derive(func(c *Argument) {
									u := c.FixAs[Nat]("u")
									inV := c.Assume()
									c.Show(
										"its environment passes, reading what lies behind its ports",
										By(pass.At(u), read.At(u), inV))
								}))))
				})
			a.Backward(
				"check labels that pass the checks make every environment pass",
				func(b *Argument, checks Fact) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					b.Show(
						"the check label of v lies below A, and its environment passes as v does",
						SplitConj(
							Case(
								"the check label of v lies below A",
								BySets(
									inV,
									checks,
									indexed_functions.IndexedFunctionsCoordinate.At(
										V,
										b.TermAs[Fun[Nat, Nat]]("λu:num. 0"),
										b.TermAs[Fun[Nat, Set[Nat]]]("λu:num. {j:num | j < A}"),
										v,
										labels))),
							Case(
								"its environment passes as v does",
								By(read.At(v), inV, checks))))
				})
		}),
})}

// EnvironmentNames — the naming half of a certificate on environments. Let t be a radius-one check
// whose passing labelings name any port map with one root apart below N, read through ν, and which
// no labeling passes on a nonempty map without a root. Let the environments at the vertices of a
// nonempty port map have their sockets joined along it, carry check labels below A, pass t and have
// at most one root. Then their check labels, 0 off V, pass the checks of t on the map
// (EnvironmentChecks); a passing labeling on a nonempty map has a root, so there is exactly one;
// and the check names the vertices apart below N, by the names of their own labels.
var EnvironmentNames = environmentNamesThm{family.Add(registry.ProofEntry{
	Name: "EnvironmentNames",
	Key:  "prop_cd85d3616bd2980b",
	Build: family.Theorem(Statement{
		Binders: "∀N A:num. " +
			"∀t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∀ν:(num → num). " +
			"∀θ z:(C → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀F:(num → port_environment(C)).",
		Hypotheses: []string{
			"∀U:set(num). ∀τ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
				"    port_map_on(U, τ) ∧ card({u:num | u ∈ U ∧ ρ(u) = 1}) = 1 ∧ port_checks(U, τ, ρ, A, t, y) ⇒ " +
				"    port_names(U, N, λu:num. ν(y(u)))",
			"∀U:set(num). ∀τ:(prod(num, num) → prod(num, num)). ∀ρ y:(num → num). " +
				"    port_map_on(U, τ) ∧ U ≠ ∅ ∧ port_checks(U, τ, ρ, A, t, y) ⇒ ∃u:num. u ∈ U ∧ ρ(u) = 1",
			"V ≠ ∅",
			"port_map_on(V, σ)",
			"sockets_joined(V, σ, F, «socket»)",
			"∀v:num. " +
				"    v ∈ V ⇒ " +
				"    z(F(v).own) < A ∧ " +
				"    port_passes(t, " +
				"        θ(F(v).own), " +
				"        z(F(v).own), " +
				"        F(v).back, " +
				"        λi:num. θ(F(v).report(i)), " +
				"        λi:num. z(F(v).report(i)))",
			"card({v:num | v ∈ V ∧ θ(F(v).own) = 1}) ≤ 1",
		},
		Conclusion: "port_checks(V, " +
			"    σ, " +
			"    λv:num. θ(F(v).own), " +
			"    A, " +
			"    t, " +
			"    normalize_on(V, 0, λv:num. z(F(v).own))) ∧ " +
			"card({v:num | v ∈ V ∧ θ(F(v).own) = 1}) = 1 ∧ " +
			"port_names(V, N, λv:num. ν(z(F(v).own)))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λx:port_environment(C). λp:num. ((x.own, p), (x.report(p), x.back(p)))"},
		},
	},
		func(
			a *Argument,
			N, A *Expr[Nat],
			t Term,
			ν *Arrow[Nat, Nat],
			θ, z *Arrow[C, Nat],
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			F *Arrow[Nat, PortEnvironment[C]],
			sound, rooted, nonempty, portMap, joined, passing, atMostOneRoot Fact,
		) {
			marks := a.TermAs[Fun[Nat, Nat]]("λv:num. θ(F(v).own)")
			labels := a.TermAs[Fun[Nat, Nat]]("normalize_on(V, 0, λv:num. z(F(v).own))")
			checks := a.Have(
				"the check labels pass the checks on the map",
				"port_checks(V, σ, λv:num. θ(F(v).own), A, t, normalize_on(V, 0, λv:num. z(F(v).own)))",
				By(passing, portMap, joined, At(EnvironmentChecks, A, t, θ, z, V, σ, F)))
			root := a.Have(
				"a labeling passes on the nonempty map, so it has a root",
				"∃v:num. v ∈ V ∧ θ(F(v).own) = 1",
				By(nonempty, portMap, checks, rooted.At(V, σ, marks, labels)))
			roots := a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ θ(F(v).own) = 1}")
			someRoot := a.Have(
				"the roots form a nonempty set",
				"{v:num | v ∈ V ∧ θ(F(v).own) = 1} ≠ ∅",
				BySets(root))
			oneRoot := a.Have(
				"so there is exactly one root",
				"card({v:num | v ∈ V ∧ θ(F(v).own) = 1}) = 1",
				ByArith(
					port_map.PortMapFinite.At(V, σ),
					portMap,
					someRoot,
					atMostOneRoot,
					finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. θ(F(v).own) = 1")),
					cardinality.CardEqZero.At(roots)))
			checkNames := a.Have(
				"the check names the vertices apart below N",
				"port_names(V, N, λv:num. ν(normalize_on(V, 0, λu:num. z(F(u).own), v)))",
				By(oneRoot, portMap, checks, sound.At(V, σ, marks, labels)))
			agree := a.Have(
				"on V the check names are the names of the own labels",
				"∀v:num. v ∈ V ⇒ ν(normalize_on(V, 0, λu:num. z(F(u).own), v)) = ν(z(F(v).own))",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					b.Show(
						"normalized on V the labeling is the check labels",
						By(
							inV,
							functions.NormalizeOnIn.At(
								V, b.TermAs[Nat]("0"), b.TermAs[Fun[Nat, Nat]]("λu:num. z(F(u).own)"), v)))
				}))
			named := a.Have(
				"so the names of the own labels tell the vertices apart below N",
				"port_names(V, N, λv:num. ν(z(F(v).own)))",
				By(
					checkNames,
					agree,
					port_tree_label.PortNamesOnVertices.At(
						V,
						N,
						a.TermAs[Fun[Nat, Nat]]("λv:num. ν(normalize_on(V, 0, λu:num. z(F(u).own), v))"),
						a.TermAs[Fun[Nat, Nat]]("λv:num. ν(z(F(v).own))"))))
			a.Show(
				"the checks pass, there is one root, and the vertices are named apart",
				By(checks, oneRoot, named))
		}),
})}
