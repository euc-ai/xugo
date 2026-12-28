package slab_weights

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// AssemblyStubPairing — an assembly of T from the windows of the parts P pairs their stubs with
// reversed sockets: when the records f(v) at the vertices of V are joined by a port map σ along
// reversed sockets and V is cut by q into the parts, each laid out by π onto its window U(i) with
// stubs b(i, k), k < s(i), among its open darts, a dart leaving its part exactly when it lies over
// a stub, some map φ sends every stub to a stub whose socket is the reverse of its own. The dart
// over a stub leaves its part, so its mate under σ lies in another part and, σ being an
// involution, leaves that part too: it lies over a stub, whose socket is the socket of the mate,
// the reverse of the socket of the first stub. One such stub is chosen for every stub.
var AssemblyStubPairing = assemblyStubPairingThm{family.Add(registry.ProofEntry{
	Name: "AssemblyStubPairing",
	Key:  "prop_5816f60ded7d2a5f",
	Reading: "The assembly is disk_window_assembly's: f(v) is the record at the vertex v of V, " +
		"q(v) its part and π(v) the vertex of the window U(q(v)) that v is laid on, ρ(i, u) being the " +
		"record at the vertex u of the window of the part i. «stubs» are the pairs (i, k) of a part i " +
		"and the index k < s(i) of one of its stubs, and «stub socket»(v) is the socket of the stub v.",
	Build: family.Theorem(Statement{
		Binders: "∀κ:(A → num → prod(B, B)). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀P:set(C). " +
			"∀T:set(A). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → C). " +
			"∀π:(num → num).",
		Hypotheses: []string{
			"disk_window_assembly(κ, U, τ, s, b, ρ, P, T, V, f, σ, q, π)",
			"∀i:C. i ∈ P ⇒ port_boundary(s(i), b(i)) ⊆ port_open(U(i), τ(i))",
		},
		Conclusion: "∃φ:(prod(C, num) → prod(C, num)). ∀v:prod(C, num). " +
			"    v ∈ «stubs» ⇒ φ(v) ∈ «stubs» ∧ «stub socket»(φ(v)) = pair_swap(«stub socket»(v))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(f(fst(d)), snd(d))"},
			{Name: "part", Text: "λi:C. {v:num | v ∈ V ∧ q(v) = i}"},
			{Name: "stubs", Text: "{v:prod(C, num) | fst(v) ∈ P ∧ snd(v) < s(fst(v))}"},
			{Name: "stub socket", Text: "λv:prod(C, num). " +
				"    κ(ρ(fst(v), fst(b(fst(v), snd(v)))), snd(b(fst(v), snd(v))))"},
		},
	},
		func(
			a *Argument,
			κ *Arrow2[A, Nat, Prod[B, B]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			P *Expr[Set[C]],
			T *Expr[Set[A]],
			V *Expr[Set[Nat]],
			f *Arrow[Nat, A],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			q *Arrow[Nat, C],
			π *Arrow[Nat, Nat],
			assembly, windows Fact,
		) {
			clauses := a.Conjuncts(
				a.Unfolded(assembly, disk_knit.DiskWindowAssemblyDef),
				"σ is a port map on V",
				"f lists T",
				"σ joins reversed sockets",
				"which are one-to-one",
				"q cuts V into the parts P",
				"each part is laid out by π one-to-one onto its window",
				"the record at a vertex is the record of its part at the vertex it is laid on",
				"inside a part σ is the map of the part's window",
				"a dart leaves its part exactly when it lies over a stub")
			portMap, joined, parts, layout := clauses[0], clauses[2], clauses[4], clauses[5]
			records, leaving := clauses[6], clauses[8]
			reversed := a.Unfolded(joined, disk_knit.SocketsJoinedDef)
			each := a.Have(
				"every stub has a stub carrying the reverse of its socket",
				Statement{
					Binders:    "∀v:prod(C, num).",
					Hypotheses: []string{"v ∈ «stubs»"},
					Conclusion: "∃w:prod(C, num). w ∈ «stubs» ∧ «stub socket»(w) = pair_swap(«stub socket»(v))",
				},
				Derive(func(p *Argument) {
					p.FixAs[Prod[C, Nat]]("v")
					stub := p.Assume()
					x := p.TermAs[C]("fst(v)")
					window := p.TermAs[Set[Nat]]("U(fst(v))")
					stubDart := p.TermAs[Prod[Nat, Nat]]("b(fst(v), snd(v))")
					open := p.Have(
						"the stub is a dart of its window, in its boundary",
						"fst(v) ∈ P ∧ "+
							"snd(v) < s(fst(v)) ∧ "+
							"b(fst(v), snd(v)) ∈ port_boundary(s(fst(v)), b(fst(v))) ∧ "+
							"b(fst(v), snd(v)) ∈ port_darts(U(fst(v)))",
						BySets(stub, windows.At(x), port_map.PortBoundaryDef, port_map.PortOpenDef))
					u, over := p.ObtainAs[Nat](
						"a vertex of the part of the stub lies over the vertex of the stub",
						"∃u:num. u ∈ V ∧ q(u) = fst(v) ∧ π(u) = fst(b(fst(v), snd(v)))",
						By(
							open,
							layout.At(x),
							functions.BijectiveOnDef.At(p.TermAs[Set[Nat]]("«part»(fst(v))"), window, π),
							port_map.PortDartMember.At(window, stubDart),
							set_basic.InImage.At(
								π, p.TermAs[Set[Nat]]("«part»(fst(v))"), p.TermAs[Nat]("fst(b(fst(v), snd(v)))"))))
					d := p.TermAs[Prod[Nat, Nat]]("(u, snd(b(fst(v), snd(v))))")
					dart := p.Have(
						"the dart over the stub is a dart of V in the part of the stub, moved to the stub",
						"(u, snd(b(fst(v), snd(v)))) ∈ port_darts(V) ∧ "+
							"port_dart_map(π, (u, snd(b(fst(v), snd(v))))) = b(fst(v), snd(v)) ∧ "+
							"q(fst((u, snd(b(fst(v), snd(v)))))) = fst(v)",
						By(
							over,
							port_map.PortDartMapDef.At(π, p.TermAs[Prod[Nat, Nat]]("(u, snd(b(fst(v), snd(v))))")),
							open,
							port_map.PortDartAt.At(V, u, p.TermAs[Nat]("snd(b(fst(v), snd(v)))")),
							port_map.PortDartMember.At(window, stubDart),
							pairs.Fst,
							pairs.Snd,
							pairs.PairEta.At(stubDart)))
					cut := p.Have(
						"it leaves its part",
						"q(fst(σ((u, snd(b(fst(v), snd(v))))))) ≠ q(fst((u, snd(b(fst(v), snd(v))))))",
						By(dart, open, leaving.At(d)))
					mate := p.TermAs[Prod[Nat, Nat]]("σ((u, snd(b(fst(v), snd(v)))))")
					back := p.Have(
						"its mate is a dart of V whose mate it is",
						"σ((u, snd(b(fst(v), snd(v))))) ∈ port_darts(V) ∧ "+
							"σ(σ((u, snd(b(fst(v), snd(v)))))) = (u, snd(b(fst(v), snd(v))))",
						By(dart, portMap, port_map.PortMapOnDef.At(V, σ)))
					mateCut := p.Have(
						"so the mate leaves its part too",
						"q(fst(σ(σ((u, snd(b(fst(v), snd(v)))))))) ≠ q(fst(σ((u, snd(b(fst(v), snd(v)))))))",
						By(cut, back))
					onStub := p.Have(
						"and lies over a stub of its part",
						"port_dart_map(π, σ((u, snd(b(fst(v), snd(v)))))) ∈ "+
							"port_boundary(s(q(fst(σ((u, snd(b(fst(v), snd(v)))))))), "+
							"    b(q(fst(σ((u, snd(b(fst(v), snd(v)))))))))",
						By(back, mateCut, leaving.At(mate)))
					i, partner := p.ObtainAs[Nat](
						"the stub the mate lies over",
						"∃i:num. "+
							"    i < s(q(fst(σ((u, snd(b(fst(v), snd(v)))))))) ∧ "+
							"    port_dart_map(π, σ((u, snd(b(fst(v), snd(v)))))) = "+
							"    b(q(fst(σ((u, snd(b(fst(v), snd(v))))))), i)",
						By(
							onStub,
							port_map.PortBoundaryDef.At(
								p.TermAs[Nat]("s(q(fst(σ((u, snd(b(fst(v), snd(v))))))))"),
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(q(fst(σ((u, snd(b(fst(v), snd(v))))))))")),
							set_basic.InImage.At(
								p.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(q(fst(σ((u, snd(b(fst(v), snd(v))))))))"),
								p.TermAs[Set[Nat]]("{i:num | i < s(q(fst(σ((u, snd(b(fst(v), snd(v))))))))}"),
								p.TermAs[Prod[Nat, Nat]]("port_dart_map(π, σ((u, snd(b(fst(v), snd(v))))))"))))
					mateVertex := p.TermAs[Nat]("fst(σ((u, snd(b(fst(v), snd(v))))))")
					part := p.Have(
						"the part of the mate is a part of P",
						"q(fst(σ((u, snd(b(fst(v), snd(v))))))) ∈ P",
						By(back, parts, port_map.PortDartMember.At(V, mate), set_image.FunInImage.At(q, V, mateVertex)))
					own := p.Have(
						"the dart over the stub carries the socket of the stub",
						"«socket»((u, snd(b(fst(v), snd(v))))) = «stub socket»(v)",
						By(over, records.At(u), pairs.Fst, pairs.Snd))
					other := p.TermAs[C]("q(fst(σ((u, snd(b(fst(v), snd(v)))))))")
					partnerStub := p.Have(
						"the partner stub names the part of the mate and the index i",
						"fst((q(fst(σ((u, snd(b(fst(v), snd(v))))))), i)) = q(fst(σ((u, snd(b(fst(v), snd(v))))))) ∧ "+
							"snd((q(fst(σ((u, snd(b(fst(v), snd(v))))))), i)) = i",
						By(pairs.Fst.At(other, i), pairs.Snd.At(other, i)))
					moved := p.TermAs[Nat]("π(fst(σ((u, snd(b(fst(v), snd(v)))))))")
					port := p.TermAs[Nat]("snd(σ((u, snd(b(fst(v), snd(v))))))")
					partnerDart := p.Have(
						"the partner stub is the mate read in its window",
						"fst(b(q(fst(σ((u, snd(b(fst(v), snd(v))))))), i)) = π(fst(σ((u, snd(b(fst(v), snd(v))))))) ∧ "+
							"snd(b(q(fst(σ((u, snd(b(fst(v), snd(v))))))), i)) = snd(σ((u, snd(b(fst(v), snd(v))))))",
						By(
							partner,
							port_map.PortDartMapDef.At(π, mate),
							pairs.Fst.At(moved, port),
							pairs.Snd.At(moved, port)))
					mateIn := p.Have(
						"the vertex of the mate is a vertex of V",
						"fst(σ((u, snd(b(fst(v), snd(v)))))) ∈ V",
						By(back, port_map.PortDartMember.At(V, mate)))
					mateSocket := p.Have(
						"the mate carries the socket of the partner stub",
						"«socket»(σ((u, snd(b(fst(v), snd(v)))))) = "+
							"«stub socket»((q(fst(σ((u, snd(b(fst(v), snd(v))))))), i))",
						By(partnerStub, partnerDart, mateIn, records.At(mateVertex)))
					turned := p.Have(
						"which is the reverse of the socket of the stub, σ reversing sockets",
						"«stub socket»((q(fst(σ((u, snd(b(fst(v), snd(v))))))), i)) = pair_swap(«stub socket»(v))",
						By(own, mateSocket, dart, reversed.At(d)))
					p.Take(p.TermAs[Prod[C, Nat]]("(q(fst(σ((u, snd(b(fst(v), snd(v))))))), i)"))
					p.Show(
						"the partner is a stub with the reversed socket",
						By(part, partner, turned, partnerStub))
				}))
			a.Show(
				"choose a partner for every stub",
				By(
					each,
					functions.ChooseOn.At(
						a.TermAs[Fun2[Prod[C, Nat], Prod[C, Nat], Bool]](
							"λv:prod(C, num). λw:prod(C, num). w ∈ «stubs» ∧ «stub socket»(w) = pair_swap(«stub socket»(v))"),
						a.TermAs[Set[Prod[C, Nat]]]("«stubs»"))))
		}),
})}
