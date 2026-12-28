package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// StubLabelWeight — the weight of a structural configuration cut into windows is a sum over the
// labellings of the stubs of the product of the windows' boundary values: let the records of S,
// listed by f on V, be joined by a port map σ along reversed sockets that are one-to-one on the
// darts, and let V be cut by q into the parts P, each laid out by π one-to-one onto a window U(i) with
// port map τ(i) and stubs b(i, k), k < s(i), so that σ inside a part is the window's map, a dart
// leaves its part exactly when it lies over a stub, and φ pairs the stubs with reversed sockets.
// Then the sum, over the sets of full records lying one above each record of S whose sockets
// balance, of the product of their weights is the sum, over the labellings below 2^h of the stubs
// that agree across φ, of the product over the parts of the boundary values of their windows at the
// labels of their stubs, the tables being the records' own.
// The weight is the contraction of the records' tables with 0 at the open darts (DeckTableWeight);
// the contraction factors over the windows, summed over the labellings of the cut darts, a cut dart
// landing on a stub, which is open (CatalogWeight); those labellings are the labellings of the
// stubs, σ joining the dart over a stub to the dart over its partner because their sockets are
// reversed and one-to-one (StubLabels); and a window's contraction at the labels read through the
// layout is its boundary value at the labels of its stubs, an open dart that is no stub reading 0
// (PortContractOpenLabels, PortBoundaryLabels).
var StubLabelWeight = stubLabelWeightThm{family.Add(registry.ProofEntry{
	Name: "StubLabelWeight",
	Key:  "prop_be8fbe6e8ddc2b5f",
	Reading: "S is a structural configuration with sockets κ, and Q holds the full records: j " +
		"lies above the record ν(j), carries the label ℓ(j, p) below 2^h at port p beside both " +
		"keys of the socket below (its labelled socket) and weighs ω(j). A port of a record is " +
		"self-reversed when its socket is its own reverse; it is an open dart of every assembly. " +
		"The table g(r) of a record, read at labels that vanish at its self-reversed ports, is the " +
		"total weight of the full records above r with those labels at its other ports, whatever " +
		"labels they carry at the self-reversed ones. ρ(i, u) is the record at the vertex u of the " +
		"window of part i, and the socket of a stub is the socket of its record at its port.",
	Build: family.Theorem(Statement{
		Binders: "∀κ:(A → num → prod(B, B)). " +
			"∀S:set(A). " +
			"∀V:set(num). " +
			"∀f:(num → A). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀Q:set(D). " +
			"∀ν:(D → A). " +
			"∀ℓ:(D → num → num). " +
			"∀ω:(D → int). " +
			"∀h:num. " +
			"∀g:(A → (num → num) → int). " +
			"∀P:set(C). " +
			"∀q:(num → C). " +
			"∀π:(num → num). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀φ:(prod(C, num) → prod(C, num)).",
		Hypotheses: []string{
			"disk_window_assembly(κ, U, τ, s, b, ρ, P, S, V, f, σ, q, π)",
			"finite(Q)",
			"∀j:D. ∀p:num. j ∈ Q ∧ p < 4 ⇒ ℓ(j, p) < 2 ^ h",
			"∀r:A. ∀y:(num → num). " +
				"    r ∈ S ∧ (∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0) ⇒ " +
				"    g(r, y) = " +
				"    Σ_{j∈{j:D | j ∈ Q ∧ ν(j) = r ∧ (∀p:num. p < 4 ∧ ¬«loop»(r, p) ⇒ ℓ(j, p) = y(p))}} ω(j)",
			"∀i:C. " +
				"    i ∈ P ⇒ " +
				"    injective_on({k:num | k < s(i)}, b(i)) ∧ port_boundary(s(i), b(i)) ⊆ port_open(U(i), τ(i))",
			"∀t:prod(C, num). t ∈ «stubs» ⇒ φ(t) ∈ «stubs» ∧ «stub socket»(φ(t)) = pair_swap(«stub socket»(t))",
		},
		Conclusion: "Σ_{T∈«full»} (Π_{j∈T} ω(j)) = " +
			"Σ_{ζ∈«stub labels»} Π_{i∈P} disk_boundary_value(U(i), τ(i), s(i), b(i), h, λu:num. g(ρ(i, u)), λk:num. ζ((i, k)))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(f(fst(d)), snd(d))"},
			{Name: "loop", Text: "λr:A. λp:num. κ(r, p) = pair_swap(κ(r, p))"},
			{Name: "labelled", Text: "λj:D. λp:num. socket_label(κ(ν(j), p), ℓ(j, p))"},
			{Name: "full", Text: "disk_lifts(Q, ν, «labelled», S)"},
			{Name: "part", Text: "λi:C. {v:num | v ∈ V ∧ q(v) = i}"},
			{Name: "cut", Text: "{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(σ(d))) ≠ q(fst(d))}"},
			{Name: "stubs", Text: "{t:prod(C, num) | fst(t) ∈ P ∧ snd(t) < s(fst(t))}"},
			{Name: "stub socket", Text: "λt:prod(C, num). " +
				"    κ(ρ(fst(t), fst(b(fst(t), snd(t)))), snd(b(fst(t), snd(t))))"},
			{Name: "stub labels", Text: "{ζ:prod(C, num) → num | " +
				"    ζ ∈ indexed_functions(«stubs», λt:prod(C, num). 0, λt:prod(C, num). {j:num | j < 2 ^ h}) ∧ " +
				"    (∀t:prod(C, num). t ∈ «stubs» ⇒ ζ(t) = ζ(φ(t)))}"},
			// The entries below are read by the proof's claims only.
			{Name: "over", Text: "λi:C. λe:prod(num, num). port_dart_map(inverse_on(«part»(i), π), e)"},
			{Name: "stub dart", Text: "λt:prod(C, num). «over»(fst(t), b(fst(t), snd(t)))"},
			{Name: "labels", Text: "{z:prod(num, num) → num | " +
				"    z ∈ port_states(«cut», 2 ^ h) ∧ (∀d:prod(num, num). d ∈ «cut» ⇒ z(d) = z(σ(d)))}"},
			{Name: "read", Text: "λz:prod(num, num) → num. λd:prod(num, num). COND(d ∈ «cut», z(d), 0)"},
			{Name: "at stubs", Text: "λz:prod(num, num) → num. λt:prod(C, num). " +
				"    COND(t ∈ «stubs», z(«stub dart»(t)), 0)"},
			{Name: "read value", Text: "λz:prod(num, num) → num. λi:C. " +
				"    port_contract(U(i), " +
				"        τ(i), " +
				"        2 ^ h, " +
				"        λu:num. g(ρ(i, u)), " +
				"        λe:prod(num, num). «read»(z, «over»(i, e)))"},
			{Name: "stub value", Text: "λζ:prod(C, num) → num. λi:C. " +
				"    disk_boundary_value(U(i), τ(i), s(i), b(i), h, λu:num. g(ρ(i, u)), λk:num. ζ((i, k)))"},
		},
	},
		func(
			a *Argument,
			κ *Arrow2[A, Nat, Prod[B, B]],
			S *Expr[Set[A]],
			V *Expr[Set[Nat]],
			f *Arrow[Nat, A],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			Q *Expr[Set[D]],
			ν *Arrow[D, A],
			ℓ *Arrow2[D, Nat, Nat],
			ω *Arrow[D, Int],
			h *Expr[Nat],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			P *Expr[Set[C]],
			q *Arrow[Nat, C],
			π *Arrow[Nat, Nat],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			φ *Arrow[Prod[C, Nat], Prod[C, Nat]],
			assembly, finiteQ, below, tables, windows, pairing Fact,
		) {
			assembled := a.Conjuncts(
				a.Unfolded(assembly, disk_knit.DiskWindowAssemblyDef),
				"σ is a port map on V",
				"f lists S on V",
				"σ joins every dart to one carrying the reversed socket",
				"the sockets are one-to-one on the darts",
				"q cuts V into the parts P",
				"π lays each part out one-to-one onto its window",
				"the record at a vertex is the record of its window vertex",
				"σ inside a part is the window's map",
				"and a dart leaves its part exactly when it lies over a stub")
			portMap, onto, joinedSockets, oneToOne, parts :=
				assembled[0], assembled[1], assembled[2], assembled[3], assembled[4]
			joined := a.Unfolded(joinedSockets, disk_knit.SocketsJoinedDef)
			layout, records, inside, leaving := assembled[5], assembled[6], assembled[7], assembled[8]
			width := a.TermAs[Nat]("2 ^ h")
			zero := a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). 0")
			darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
			socket := a.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("«socket»")
			weight := a.Have(
				"the weight of S is the contraction of its records' tables, 0 at the open darts",
				"Σ_{T∈«full»} (Π_{j∈T} ω(j)) = port_contract(V, σ, 2 ^ h, λv:num. g(f(v)), λd:prod(num, num). 0)",
				By(
					portMap,
					onto,
					joinedSockets,
					oneToOne,
					finiteQ,
					below,
					tables,
					At(DeckTableWeight, κ, S, V, f, σ, Q, ν, ℓ, ω, width, g)))
			over := a.Have(
				"the dart over a dart of a window is a dart of V in the window's part, lying over it",
				Statement{
					Binders:    "∀i:C. ∀e:prod(num, num).",
					Hypotheses: []string{"i ∈ P", "e ∈ port_darts(U(i))"},
					Conclusion: "«over»(i, e) ∈ port_darts(V) ∧ " +
						"q(fst(«over»(i, e))) = i ∧ " +
						"port_dart_map(π, «over»(i, e)) = e",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[C]("i")
					e := c.FixAs[Prod[Nat, Nat]]("e")
					given := c.Assume()
					part := c.TermAs[Set[Nat]]("«part»(i)")
					vertex := c.TermAs[Nat]("fst(e)")
					window := c.TermAs[Set[Nat]]("U(i)")
					laidOut := c.Have(
						"π lays a vertex of the part over the vertex of e",
						"inverse_on(«part»(i), π, fst(e)) ∈ «part»(i) ∧ π(inverse_on(«part»(i), π, fst(e))) = fst(e)",
						By(
							layout.At(i),
							functions.BijectiveOnDef,
							given,
							port_map.PortDartMember.At(window, e),
							functions.InverseOnIn.At(part, π, vertex),
							functions.InverseOnRight.At(part, π, vertex)))
					c.Show(
						"so the dart over e is a dart of V in the part, and π moves it to e",
						By(
							laidOut,
							given,
							port_map.PortDartMember.At(window, e),
							port_map.PortDartAt.At(
								V, c.TermAs[Nat]("inverse_on(«part»(i), π, fst(e))"), c.TermAs[Nat]("snd(e)")),
							port_map.PortDartMapDef,
							pairs.PairEta.At(e),
							pairs.Fst,
							pairs.Snd))
				}))
			stubDart := a.Have(
				"the dart over a stub is a dart of V in the stub's "+
					"part, lying over the stub and carrying its socket",
				Statement{
					Binders:    "∀t:prod(C, num).",
					Hypotheses: []string{"t ∈ «stubs»"},
					Conclusion: "b(fst(t), snd(t)) ∈ port_boundary(s(fst(t)), b(fst(t))) ∧ " +
						"«stub dart»(t) ∈ port_darts(V) ∧ " +
						"q(fst(«stub dart»(t))) = fst(t) ∧ " +
						"port_dart_map(π, «stub dart»(t)) = b(fst(t), snd(t)) ∧ " +
						"«socket»(«stub dart»(t)) = «stub socket»(t)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Prod[C, Nat]]("t")
					inStubs := c.Assume()
					i := c.TermAs[C]("fst(t)")
					listing := c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(fst(t))")
					dart := c.TermAs[Prod[Nat, Nat]]("«stub dart»(t)")
					inWindow := c.Have(
						"the stub lies on the boundary of its window, among its darts",
						"fst(t) ∈ P ∧ "+
							"snd(t) < s(fst(t)) ∧ "+
							"b(fst(t), snd(t)) ∈ port_boundary(s(fst(t)), b(fst(t))) ∧ "+
							"b(fst(t), snd(t)) ∈ port_darts(U(fst(t)))",
						BySets(
							windows.At(i),
							inStubs,
							set_image.FunInImage.At(
								listing, c.TermAs[Set[Nat]]("{k:num | k < s(fst(t))}"), c.TermAs[Nat]("snd(t)")),
							port_map.PortBoundaryDef.At(c.TermAs[Nat]("s(fst(t))"), listing),
							port_map.PortOpenDef.At(
								c.TermAs[Set[Nat]]("U(fst(t))"),
								c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(fst(t))"))))
					c.Show(
						"and the record at its vertex is the record of the stub's vertex in the window",
						By(
							over.At(i, c.TermAs[Prod[Nat, Nat]]("b(fst(t), snd(t))")),
							inWindow,
							records.At(c.TermAs[Nat]("fst(«stub dart»(t))")),
							port_map.PortDartMember.At(V, dart),
							port_map.PortDartMapDef,
							pairs.Fst.At(c.TermAs[Nat]("π(fst(«stub dart»(t)))"), c.TermAs[Nat]("snd(«stub dart»(t))")),
							pairs.Snd.At(c.TermAs[Nat]("π(fst(«stub dart»(t)))"), c.TermAs[Nat]("snd(«stub dart»(t))"))))
				}))
			wired := a.Have(
				"σ joins the dart over a stub to the dart over its partner",
				"∀t:prod(C, num). t ∈ «stubs» ⇒ φ(t) ∈ «stubs» ∧ σ(«stub dart»(t)) = «stub dart»(φ(t))",
				Derive(func(c *Argument) {
					t := c.FixAs[Prod[C, Nat]]("t")
					inStubs := c.Assume()
					c.Show(
						"the mate of the dart over t carries the reversed socket, "+
							"as the dart over φ(t) does, and the sockets are one-to-one",
						By(
							pairing.At(t),
							stubDart.At(t),
							stubDart.At(c.TermAs[Prod[C, Nat]]("φ(t)")),
							joined.At(c.TermAs[Prod[Nat, Nat]]("«stub dart»(t)")),
							oneToOne,
							portMap,
							inStubs,
							port_map.PortMapOnDef.At(V, σ),
							functions.InjectiveOnDef.At(darts, socket)))
				}))
			inParts := a.Have(
				"the part of a vertex of V is a part of P",
				"∀v:num. v ∈ V ⇒ q(v) ∈ P",
				Derive(func(c *Argument) {
					v := c.FixAs[Nat]("v")
					vertex := c.Assume()
					c.Show(
						"it is a value of q on V",
						By(Normalized, parts, vertex, set_image.FunInImage.At(q, V, v)))
				}))
			landing := a.Have(
				"a cut dart lands on an open dart of its window",
				"∀d:prod(num, num). d ∈ «cut» ⇒ τ(q(fst(d)), port_dart_map(π, d)) = port_dart_map(π, d)",
				Derive(func(c *Argument) {
					d := c.FixAs[Prod[Nat, Nat]]("d")
					cut := c.Assume()
					c.Show(
						"it lies over a stub, and the stubs are open",
						BySets(
							windows.At(c.TermAs[C]("q(fst(d))")),
							inParts.At(c.TermAs[Nat]("fst(d)")),
							leaving.At(d),
							cut,
							port_map.PortDartMember.At(V, d),
							port_map.PortOpenDef.At(
								c.TermAs[Set[Nat]]("U(q(fst(d)))"),
								c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(q(fst(d)))"))))
				}))
			recordTable := a.Have(
				"the table of the record at a vertex of V is the table of its window's vertex",
				"∀v:num. ∀z:(num → num). v ∈ V ⇒ g(f(v), z) = g(ρ(q(v), π(v)), z)",
				Derive(func(c *Argument) {
					v := c.FixAs[Nat]("v")
					c.FixAs[Fun[Nat, Nat]]("z")
					vertex := c.Assume()
					c.Show(
						"the record at v is that of its window's vertex",
						By(Normalized, records.At(v), vertex))
				}))
			factored := a.Have(
				"the contraction factors over the windows, summed over the labellings of the cut darts",
				"port_contract(V, σ, 2 ^ h, λv:num. g(f(v)), λd:prod(num, num). 0) = "+
					"Σ_{z∈«labels»} Π_{i∈P} «read value»(z, i)",
				By(
					layout,
					recordTable,
					landing,
					inside,
					parts,
					portMap,
					At(
						disk_value.PortContractOpenCongruence,
						V,
						σ,
						width,
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. g(f(v))"),
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. λy:(num → num). g(ρ(q(v), π(v)), y)"),
						zero),
					At(
						CatalogWeight,
						V,
						σ,
						P,
						q,
						π,
						U,
						τ,
						width,
						a.TermAs[Fun2[C, Nat, Fun[Fun[Nat, Nat], Int]]]("λi:C. λu:num. g(ρ(i, u))"),
						zero)))
			reads := a.Have(
				"through the layout an open dart of a window reads the label of its stub, or 0 when it is no stub",
				Statement{
					Binders:    "∀z:(prod(num, num) → num). ∀i:C. ∀e:prod(num, num).",
					Hypotheses: []string{"i ∈ P", "e ∈ port_open(U(i), τ(i))"},
					Conclusion: "«read»(z, «over»(i, e)) = " +
						"sum({k:num | k < s(i) ∧ b(i, k) = e}, λk:num. «at stubs»(z, (i, k)))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					i := c.FixAs[C]("i")
					e := c.FixAs[Prod[Nat, Nat]]("e")
					given := c.Assume()
					count := c.TermAs[Nat]("s(i)")
					listing := c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(i)")
					letters := disk_value.PortBoundaryLabels.At(
						count, listing, c.TermAs[Fun[Nat, Nat]]("λk:num. «at stubs»(z, (i, k))"))
					cut := c.Have(
						"e is a dart of the window, and the dart over it is cut exactly when e is a stub",
						"e ∈ port_darts(U(i)) ∧ («over»(i, e) ∈ «cut» ⇔ e ∈ port_boundary(s(i), b(i)))",
						BySets(
							over.At(i, e),
							leaving.At(c.TermAs[Prod[Nat, Nat]]("«over»(i, e)")),
							given,
							port_map.PortOpenDef.At(
								c.TermAs[Set[Nat]]("U(i)"), c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(i)"))))
					c.Cases(c.TermAs[Bool]("e ∈ port_boundary(s(i), b(i))"))
					c.When(
						"at a stub the boundary reads the label of the dart over it",
						func(d *Argument, onBoundary Fact) {
							k, index := d.ObtainAs[Nat](
								"e is the stub k of the window",
								"∃k:num. k < s(i) ∧ b(i, k) = e",
								By(onBoundary, port_map.PortBoundaryMember.At(count, listing, e)))
							label := d.Have(
								"the stub k carries the label of the dart over e",
								"«at stubs»(z, (i, k)) = z(«over»(i, e))",
								Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
								BySets(index, given, pairs.Fst.At(i, k), pairs.Snd.At(i, k)))
							d.Show(
								"and the stubs are listed once, so the boundary reads the letter k at e",
								By(windows.At(i), label, onBoundary, index, given, cut, letters))
						})
					c.Otherwise(
						"off the stubs the boundary reads 0, and the dart over e is not cut",
						func(d *Argument, offBoundary Fact) {
							d.Show(
								"both sides are 0",
								By(offBoundary, windows.At(i), given, cut, letters))
						})
				}))
			windowValue := a.Have(
				"so a window's contraction at the labels read through the "+
					"layout is its boundary value at the labels of its stubs",
				"∀z:(prod(num, num) → num). ∀i:C. i ∈ P ⇒ «read value»(z, i) = «stub value»(«at stubs»(z), i)",
				Derive(func(c *Argument) {
					z := c.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					i := c.FixAs[C]("i")
					part := c.Assume()
					window := c.TermAs[Set[Nat]]("U(i)")
					wires := c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(i)")
					table := c.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λu:num. g(ρ(i, u))")
					c.Show(
						"a contraction reads its boundary labels only at the open darts",
						By(
							reads.At(z, i),
							part,
							disk_value.PortContractOpenLabels.At(
								window,
								wires,
								width,
								table,
								c.TermAs[Fun[Prod[Nat, Nat], Nat]]("λe:prod(num, num). «read»(z, «over»(i, e))"),
								c.TermAs[Fun[Prod[Nat, Nat], Nat]](
									"λd:prod(num, num). sum({k:num | k < s(i) ∧ b(i, k) = d}, λk:num. «at stubs»(z, (i, k)))")),
							disk_value.DiskBoundaryValueDef.At(
								window,
								wires,
								c.TermAs[Nat]("s(i)"),
								c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(i)"),
								h,
								table,
								c.TermAs[Fun[Nat, Nat]]("λk:num. «at stubs»(z, (i, k))"))))
				}))
			products := a.Have(
				"and the products over the parts agree",
				"∀z:(prod(num, num) → num). Π_{i∈P} «read value»(z, i) = Π_{i∈P} «stub value»(«at stubs»(z), i)",
				Derive(func(c *Argument) {
					z := c.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					c.Show(
						"part by part",
						By(
							windowValue.At(z),
							monoidal.Congruence.Read(int_ring.MonoidalMul).At(
								P,
								c.TermAs[Fun[C, Int]]("λi:C. «read value»(z, i)"),
								c.TermAs[Fun[C, Int]]("λi:C. «stub value»(«at stubs»(z), i)")),
							int_product.IntProductDef))
				}))
			stubsInWindows := a.Have(
				"the stubs of each part are listed once, among the darts of its window",
				Statement{
					Binders:    "∀i:C.",
					Hypotheses: []string{"i ∈ P"},
					Conclusion: "injective_on({k:num | k < s(i)}, b(i)) ∧ port_boundary(s(i), b(i)) ⊆ port_darts(U(i))",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[C]("i")
					inP := c.Assume()
					c.Show(
						"an open dart of a window is one of its darts",
						BySets(
							windows.At(i),
							inP,
							port_map.PortOpenDef.At(
								c.TermAs[Set[Nat]]("U(i)"), c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(i)"))))
				}))
			cutOverStubs := a.Have(
				"a dart of V is cut exactly when it lies over a stub",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(V)"},
					Conclusion: "d ∈ «cut» ⇔ port_dart_map(π, d) ∈ port_boundary(s(q(fst(d))), b(q(fst(d))))",
				},
				BySets(leaving))
			values := a.Have(
				"at a labelling of the cut darts the product of the windows' "+
					"contractions is the product of their boundary values at the stubs",
				Statement{
					Binders:    "∀z:(prod(num, num) → num).",
					Hypotheses: []string{"z ∈ «labels»"},
					Conclusion: "Π_{i∈P} «read value»(z, i) = Π_{i∈P} «stub value»(«at stubs»(z), i)",
				},
				By(products))
			stubSum := a.Have(
				"the labellings of the cut darts are the labellings of the stubs",
				"Σ_{z∈«labels»} Π_{i∈P} «read value»(z, i) = Σ_{ζ∈«stub labels»} Π_{i∈P} «stub value»(ζ, i)",
				By(
					parts,
					layout,
					stubsInWindows,
					cutOverStubs,
					wired,
					values,
					At(
						StubLabels,
						V,
						σ,
						P,
						q,
						π,
						U,
						s,
						b,
						φ,
						width,
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]]("λz:prod(num, num) → num. Π_{i∈P} «read value»(z, i)"),
						a.TermAs[Fun[Fun[Prod[C, Nat], Nat], Int]]("λζ:prod(C, num) → num. Π_{i∈P} «stub value»(ζ, i)"))))
			a.Show(
				"the weight, factored over the windows and summed over the labellings of the stubs",
				CalcEq(
					Leg(
						a.TermAs[Int]("port_contract(V, σ, 2 ^ h, λv:num. g(f(v)), λd:prod(num, num). 0)"),
						"the weight is the contraction of the records' tables",
						By(weight)),
					Leg(
						a.TermAs[Int]("Σ_{z∈«labels»} Π_{i∈P} «read value»(z, i)"),
						"which factors over the windows",
						By(factored)),
					FinalLeg(
						"whose cut darts are labelled as the stubs are",
						By(stubSum))))
		}),
})}

// ExpansionStubWeight — the weight of the expansion of a choice of alternatives is a sum over the
// same labellings of the stubs as the weight of the old configuration: let the records of the
// expansion of z, listed by f on V, be joined by a port map σ along reversed sockets κ₁ that are
// one-to-one on the darts, wired inside each chosen window as the window is and leaving it exactly
// over its stubs, and let φ pair the stubs of the parts with reversed sockets. Then the sum, over
// the sets of full records lying one above each record of the expansion whose sockets balance, of
// the product of their weights is the sum, over the labellings below 2^h of the stubs of the parts
// that agree across φ, of the product over the parts x of the boundary value of the window chosen
// for x at the labels of the stubs of x. The table of a record need be the weight of its full
// records only at the words cut at its four ports.
// It is StubLabelWeight at the records of the new knit and their tables cut at four ports, which
// are the weights of the full records at every word: the part of a vertex is the descriptor of its
// record, laid out by the record's window vertex onto the window chosen for it, since f lists the
// expansion one-to-one and the expansion holds exactly the vertices of the chosen windows, none of
// them empty; and a boundary value reads the tables only at words cut at four ports
// (DiskBoundaryValueFourPorts).
var ExpansionStubWeight = expansionStubWeightThm{family.Add(registry.ProofEntry{
	Name: "ExpansionStubWeight",
	Key:  "prop_baeebd82164f531b",
	Reading: "The tags, records, choices and expansion are CatalogConfigurations': the record ((x, " +
		"j), u) is the vertex u of the window Γ(x).window(j) of the alternative j of the descriptor x, " +
		"and the expansion of z holds the records of the windows (x, z(x)) for x in P. The vertex v of " +
		"the assembly carries the record f(v), so it lies in the part of the descriptor fst(fst(f(v))) " +
		"at the window vertex snd(f(v)). The full records, their labels, sockets and weights and the " +
		"tables g₁ are as in StubLabelWeight, and the stubs of a part are counted by s as for the old " +
		"windows, so the labellings are those of the old configuration when φ is its pairing.",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀s:(C → num). " +
			"∀P:set(C). " +
			"∀z:(C → num). " +
			"∀V:set(num). " +
			"∀f:(num → prod(prod(C, num), num)). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀Q:set(D). " +
			"∀ν:(D → prod(prod(C, num), num)). " +
			"∀ℓ:(D → num → num). " +
			"∀ω:(D → int). " +
			"∀h:num. " +
			"∀φ:(prod(C, num) → prod(C, num)).",
		Hypotheses: []string{
			"P ⊆ X₀",
			"z ∈ «choices»",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    Γ(x).window(j) ≠ ∅ ∧ " +
				"    injective_on({i:num | i < s(x)}, Γ(x).stub(j)) ∧ " +
				"    port_boundary(s(x), Γ(x).stub(j)) ⊆ port_open(Γ(x).window(j), Γ(x).map(j))",
			"port_map_on(V, σ)",
			"image(f, V) = «expand»(z)",
			"sockets_joined(V, σ, f, «new socket»)",
			"injective_on(port_darts(V), «socket»)",
			"finite(Q)",
			"∀j:D. ∀p:num. j ∈ Q ∧ p < 4 ⇒ ℓ(j, p) < 2 ^ h",
			"∀r:prod(prod(C, num), num). ∀y:(num → num). " +
				"    r ∈ «expand»(z) ∧ " +
				"    (∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0) ∧ " +
				"    (∀i:num. ¬(i < 4) ⇒ y(i) = 0) ⇒ " +
				"    «new table»(r, y) = " +
				"    Σ_{j∈{j:D | j ∈ Q ∧ ν(j) = r ∧ (∀p:num. p < 4 ∧ ¬«loop»(r, p) ⇒ ℓ(j, p) = y(p))}} ω(j)",
			"∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ fst(fst(f(fst(σ(d))))) = fst(fst(f(fst(d)))) ⇒ " +
				"    «moved»(σ(d)) = «new map»(fst(f(fst(d))), «moved»(d))",
			"∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ⇒ " +
				"    (d ∈ «cut» ⇔ «moved»(d) ∈ port_boundary(s(fst(fst(f(fst(d))))), «new stub»(fst(f(fst(d))))))",
			"∀t:prod(C, num). t ∈ «stubs» ⇒ φ(t) ∈ «stubs» ∧ «stub socket»(φ(t)) = pair_swap(«stub socket»(t))",
		},
		Conclusion: "Σ_{T∈«full»} (Π_{j∈T} ω(j)) = " +
			"Σ_{ζ∈«stub labels»} Π_{x∈P} disk_boundary_value(Γ(x).window(z(x)), Γ(x).map(z(x)), s(x), Γ(x).stub(z(x)), h, λu:num. Γ(x).table(z(x), u), λk:num. ζ((x, k)))",
		Abbrev: Abbrev{
			{Name: "new map", Text: "λw:prod(C, num). Γ(fst(w)).map(snd(w))"},
			{Name: "new stub", Text: "λw:prod(C, num). Γ(fst(w)).stub(snd(w))"},
			{Name: "new socket", Text: "λr:prod(prod(C, num), num). λp:num. " +
				"    Γ(fst(fst(r))).socket(snd(fst(r)), snd(r), p)"},
			{Name: "new table", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).table(snd(fst(r)), snd(r))"},
			{Name: "choices", Text: "indexed_functions(P, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "expand", Text: "λj:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ P ∧ snd(fst(r)) = j(fst(fst(r)))}"},
			{Name: "socket", Text: "λd:prod(num, num). «new socket»(f(fst(d)), snd(d))"},
			{Name: "loop", Text: "λr:prod(prod(C, num), num). λp:num. " +
				"    «new socket»(r, p) = pair_swap(«new socket»(r, p))"},
			{Name: "labelled", Text: "λj:D. λp:num. socket_label(«new socket»(ν(j), p), ℓ(j, p))"},
			{Name: "full", Text: "disk_lifts(Q, ν, «labelled», «expand»(z))"},
			{Name: "moved", Text: "λe:prod(num, num). port_dart_map(λv:num. snd(f(v)), e)"},
			{Name: "cut", Text: "{d:prod(num, num) | " +
				"    d ∈ port_darts(V) ∧ fst(fst(f(fst(σ(d))))) ≠ fst(fst(f(fst(d))))}"},
			{Name: "stubs", Text: "{t:prod(C, num) | fst(t) ∈ P ∧ snd(t) < s(fst(t))}"},
			{Name: "stub socket", Text: "λt:prod(C, num). " +
				"    «new socket»(((fst(t), z(fst(t))), fst(Γ(fst(t)).stub(z(fst(t)), snd(t)))), " +
				"        snd(Γ(fst(t)).stub(z(fst(t)), snd(t))))"},
			// The entry below is read by the proof's claims only.
			{Name: "cut table", Text: "λr:prod(prod(C, num), num). λy:(num → num). " +
				"    «new table»(r, λi:num. COND(i < 4, y(i), 0))"},
			{Name: "stub labels", Text: "{ζ:prod(C, num) → num | " +
				"    ζ ∈ indexed_functions(«stubs», λt:prod(C, num). 0, λt:prod(C, num). {j:num | j < 2 ^ h}) ∧ " +
				"    (∀t:prod(C, num). t ∈ «stubs» ⇒ ζ(t) = ζ(φ(t)))}"},
		},
	},
		func(
			a *Argument,
			X0 *Expr[Set[C]],
			Γ *Arrow[C, catalog_round.DiskAlternatives[B]],
			s *Arrow[C, Nat],
			P *Expr[Set[C]],
			z *Arrow[C, Nat],
			V *Expr[Set[Nat]],
			f *Arrow[Nat, Prod[Prod[C, Nat], Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			Q *Expr[Set[D]],
			ν *Arrow[D, Prod[Prod[C, Nat], Nat]],
			ℓ *Arrow2[D, Nat, Nat],
			ω *Arrow[D, Int],
			h *Expr[Nat],
			φ *Arrow[Prod[C, Nat], Prod[C, Nat]],
			sub, choice, newWindows, portMap, onto, joined, oneToOne Fact,
			finiteQ, below, tables, inside, leaving, pairing Fact,
		) {
			κ1 := a.TermAs[Fun2[Prod[Prod[C, Nat], Nat], Nat, Prod[B, B]]]("«new socket»")
			cutTable := a.TermAs[Fun2[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat], Int]]("«cut table»")
			cutTables := a.Have(
				"cut at four ports, the tables of the records are the sums of the weights at every word",
				Statement{
					Binders:    "∀r:prod(prod(C, num), num). ∀y:(num → num).",
					Hypotheses: []string{"r ∈ «expand»(z) ∧ (∀p:num. p < 4 ∧ «loop»(r, p) ⇒ y(p) = 0)"},
					Conclusion: "«cut table»(r, y) = " +
						"Σ_{j∈{j:D | j ∈ Q ∧ ν(j) = r ∧ (∀p:num. p < 4 ∧ ¬«loop»(r, p) ⇒ ℓ(j, p) = y(p))}} ω(j)",
				},
				Derive(func(c *Argument) {
					r := c.FixAs[Prod[Prod[C, Nat], Nat]]("r")
					c.FixAs[Fun[Nat, Nat]]("y")
					given := c.Conjuncts(
						c.Assume(),
						"r is a record of the expansion",
						"and y vanishes at its self-reversed ports")
					cut := c.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, y(i), 0)")
					vanishing := c.Have(
						"the cut word vanishes at the self-reversed ports and from port 4 on",
						"(∀p:num. p < 4 ∧ «loop»(r, p) ⇒ COND(p < 4, y(p), 0) = 0) ∧ "+
							"(∀i:num. ¬(i < 4) ⇒ COND(i < 4, y(i), 0) = 0)",
						By(given[1]))
					atCut := c.Have(
						"the table of r at the word cut at four ports",
						"«new table»(r, λi:num. COND(i < 4, y(i), 0)) = "+
							"Σ_{j∈{j:D | j ∈ Q ∧ ν(j) = r ∧ (∀p:num. p < 4 ∧ ¬«loop»(r, p) ⇒ ℓ(j, p) = COND(p < 4, y(p), 0))}} ω(j)",
						By(given[0], vanishing, tables.At(r, cut)))
					sameLabels := c.Have(
						"which agrees with the word at the four ports",
						"{j:D | j ∈ Q ∧ ν(j) = r ∧ (∀p:num. p < 4 ∧ ¬«loop»(r, p) ⇒ ℓ(j, p) = COND(p < 4, y(p), 0))} = "+
							"{j:D | j ∈ Q ∧ ν(j) = r ∧ (∀p:num. p < 4 ∧ ¬«loop»(r, p) ⇒ ℓ(j, p) = y(p))}",
						BySets())
					c.Show(
						"so the cut table is the sum of the weights at the word",
						By(atCut, sameLabels))
				}))
			shape := a.Have(
				"the record at a vertex is a vertex of the window chosen for its descriptor, a part of P",
				Statement{
					Binders:    "∀v:num.",
					Hypotheses: []string{"v ∈ V"},
					Conclusion: "fst(fst(f(v))) ∈ P ∧ " +
						"snd(f(v)) ∈ Γ(fst(fst(f(v)))).window(snd(fst(f(v)))) ∧ " +
						"fst(f(v)) = (fst(fst(f(v))), z(fst(fst(f(v))))) ∧ " +
						"f(v) = ((fst(fst(f(v))), z(fst(fst(f(v))))), snd(f(v)))",
				},
				Derive(func(c *Argument) {
					v := c.FixAs[Nat]("v")
					vertex := c.Assume()
					c.Show(
						"it is a record of the expansion of z",
						BySets(
							onto,
							vertex,
							set_image.FunInImage.At(f, V, v),
							pairs.PairEta.At(c.TermAs[Prod[C, Nat]]("fst(f(v))")),
							pairs.PairEta.At(c.TermAs[Prod[Prod[C, Nat], Nat]]("f(v)"))))
				}))
			chosen := a.Have(
				"the window chosen for a part is not empty, and its stubs are listed once among its open darts",
				Statement{
					Binders:    "∀x:C.",
					Hypotheses: []string{"x ∈ P"},
					Conclusion: "Γ(x).window(z(x)) ≠ ∅ ∧ " +
						"injective_on({k:num | k < s(x)}, Γ(x).stub(z(x))) ∧ " +
						"port_boundary(s(x), Γ(x).stub(z(x))) ⊆ port_open(Γ(x).window(z(x)), Γ(x).map(z(x)))",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[C]("x")
					part := c.Assume()
					c.Show(
						"z chooses an alternative of x, a descriptor of X₀, whose window is a window of the catalog",
						BySets(
							newWindows.At(x, c.TermAs[Nat]("z(x)")),
							part,
							choice,
							sub,
							indexed_functions.IndexedFunctionsCoordinate.At(
								P,
								c.TermAs[Fun[C, Nat]]("λx:C. 0"),
								c.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}"),
								x,
								z)))
				}))
			preimage := a.Have(
				"every vertex of the window chosen for a part is the record of a vertex of V",
				"∀x:C. ∀u:num. x ∈ P ∧ u ∈ Γ(x).window(z(x)) ⇒ ∃v:num. v ∈ V ∧ f(v) = ((x, z(x)), u)",
				Derive(func(c *Argument) {
					x := c.FixAs[C]("x")
					u := c.FixAs[Nat]("u")
					given := c.Assume()
					alternative := c.TermAs[Nat]("z(x)")
					tag := c.TermAs[Prod[C, Nat]]("(x, z(x))")
					bound := c.Have(
						"z chooses an alternative of x, a descriptor of X₀",
						"z(x) < Γ(x).count ∧ x ∈ X₀",
						BySets(
							choice,
							sub,
							given,
							indexed_functions.IndexedFunctionsCoordinate.At(
								P,
								c.TermAs[Fun[C, Nat]]("λx:C. 0"),
								c.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}"),
								x,
								z)))
					member := c.Have(
						"so the vertex u of the chosen window is a record of the expansion",
						"((x, z(x)), u) ∈ «expand»(z)",
						BySets(
							bound,
							given,
							pairs.Fst.At(tag, u),
							pairs.Snd.At(tag, u),
							pairs.Fst.At(x, alternative),
							pairs.Snd.At(x, alternative)))
					c.Show(
						"which f lists",
						BySets(onto, member))
				}))
			hasVertex := a.Have(
				"every part of P has a vertex of V",
				"∀x:C. x ∈ P ⇒ ∃v:num. v ∈ V ∧ fst(fst(f(v))) = x",
				Derive(func(c *Argument) {
					x := c.FixAs[C]("x")
					part := c.Assume()
					u, inWindow := c.ObtainAs[Nat](
						"the chosen window has a vertex u",
						"∃u:num. u ∈ Γ(x).window(z(x))",
						BySets(chosen.At(x), part))
					_, lifted := c.ObtainAs[Nat](
						"which is the record of a vertex v of V",
						"∃v:num. v ∈ V ∧ f(v) = ((x, z(x)), u)",
						By(preimage.At(x, u), part, inWindow))
					c.Show(
						"and v lies in the part of x",
						By(
							lifted,
							pairs.Fst.At(c.TermAs[Prod[C, Nat]]("(x, z(x))"), u),
							pairs.Fst.At(x, c.TermAs[Nat]("z(x)"))))
				}))
			partsOfExpansion := a.Have(
				"the descriptors of the records at the vertices of V are the parts of P",
				"image(λv:num. fst(fst(f(v))), V) = P",
				BySets(shape, hasVertex))
			apart := a.Have(
				"distinct vertices carry distinct records",
				"injective_on(V, f)",
				By(oneToOne, At(disk_knit.SocketsApart, κ1, V, f)))
			layoutOntoChosen := a.Have(
				"each part is laid out one-to-one onto the window chosen for it",
				Statement{
					Binders:    "∀x:C.",
					Hypotheses: []string{"x ∈ P"},
					Conclusion: "injective_on({v:num | v ∈ V ∧ fst(fst(f(v))) = x}, λv:num. snd(f(v))) ∧ " +
						"image(λv:num. snd(f(v)), {v:num | v ∈ V ∧ fst(fst(f(v))) = x}) = Γ(x).window(z(x))",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[C]("x")
					part := c.Assume()
					oneRecord := c.Have(
						"two vertices of the part at one window vertex carry one record, so they are one",
						"∀v w:num. v ∈ V ∧ w ∈ V ∧ fst(fst(f(v))) = x ∧ fst(fst(f(w))) = x ∧ snd(f(v)) = snd(f(w)) ⇒ v = w",
						Derive(func(d *Argument) {
							v := d.FixAs[Nat]("v")
							w := d.FixAs[Nat]("w")
							same := d.Assume()
							d.Show(
								"both records are the vertex of the window chosen for x",
								By(shape.At(v), shape.At(w), same, apart, functions.InjectiveOnDef.At(V, f)))
						}))
					into := c.Have(
						"a vertex of the part carries a vertex of the chosen window",
						"∀v:num. v ∈ V ∧ fst(fst(f(v))) = x ⇒ snd(f(v)) ∈ Γ(x).window(z(x))",
						Derive(func(d *Argument) {
							v := d.FixAs[Nat]("v")
							inPart := d.Assume()
							d.Show(
								"its tag is (x, z(x))",
								By(shape.At(v), inPart, pairs.Fst, pairs.Snd))
						}))
					covering := c.Have(
						"and every vertex of the chosen window is carried by a vertex of the part",
						"∀u:num. u ∈ Γ(x).window(z(x)) ⇒ ∃v:num. v ∈ V ∧ fst(fst(f(v))) = x ∧ snd(f(v)) = u",
						Derive(func(d *Argument) {
							u := d.FixAs[Nat]("u")
							inWindow := d.Assume()
							tag := d.TermAs[Prod[C, Nat]]("(x, z(x))")
							_, lifted := d.ObtainAs[Nat](
								"u is the record of a vertex v of V",
								"∃v:num. v ∈ V ∧ f(v) = ((x, z(x)), u)",
								By(preimage.At(x, u), part, inWindow))
							d.Show(
								"which lies in the part of x at u",
								By(lifted, pairs.Fst.At(tag, u), pairs.Snd.At(tag, u), pairs.Fst.At(x, d.TermAs[Nat]("z(x)"))))
						}))
					c.Show(
						"so snd∘f is one-to-one on the part, onto the chosen window",
						SplitConj(
							Case(
								"one-to-one",
								Simp(Fwd(functions.InjectiveOnDef)),
								BySets(oneRecord)),
							Case(
								"onto the chosen window",
								BySets(into, covering))))
				}))
			recordsOfChosen := a.Have(
				"the record at a vertex is its window vertex in the window chosen for its descriptor",
				"∀v:num. v ∈ V ⇒ f(v) = ((fst(fst(f(v))), z(fst(fst(f(v))))), snd(f(v)))",
				Derive(func(c *Argument) {
					v := c.FixAs[Nat]("v")
					vertex := c.Assume()
					c.Show(
						"as every record of the expansion is",
						By(shape.At(v), vertex))
				}))
			stubsOfChosen := a.Have(
				"the stubs of the window chosen for a part are listed once among its open darts",
				Statement{
					Binders:    "∀x:C.",
					Hypotheses: []string{"x ∈ P"},
					Conclusion: "injective_on({k:num | k < s(x)}, Γ(x).stub(z(x))) ∧ " +
						"port_boundary(s(x), Γ(x).stub(z(x))) ⊆ port_open(Γ(x).window(z(x)), Γ(x).map(z(x)))",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[C]("x")
					part := c.Assume()
					c.Show(
						"as for every tag",
						By(chosen.At(x), part))
				}))
			insideChosen := a.Have(
				"σ inside a part is the map of the window chosen for it",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(V)", "fst(fst(f(fst(σ(d))))) = fst(fst(f(fst(d))))"},
					Conclusion: "«moved»(σ(d)) = Γ(fst(fst(f(fst(d))))).map(z(fst(fst(f(fst(d))))), «moved»(d))",
				},
				Derive(func(c *Argument) {
					d := c.FixAs[Prod[Nat, Nat]]("d")
					given := c.Assume()
					c.Show(
						"the tag of the record at the vertex of d is the chosen one",
						By(
							inside.At(d),
							given,
							shape.At(c.TermAs[Nat]("fst(d)")),
							port_map.PortDartMember.At(V, d),
							pairs.Fst,
							pairs.Snd))
				}))
			leavingChosen := a.Have(
				"a dart leaves its part exactly when it lies over a stub of the window chosen for it",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(V)"},
					Conclusion: "d ∈ «cut» ⇔ " +
						"«moved»(d) ∈ " +
						"port_boundary(s(fst(fst(f(fst(d))))), Γ(fst(fst(f(fst(d))))).stub(z(fst(fst(f(fst(d)))))))",
				},
				Derive(func(c *Argument) {
					d := c.FixAs[Prod[Nat, Nat]]("d")
					dart := c.Assume()
					c.Show(
						"the tag of the record at the vertex of d is the chosen one",
						By(
							leaving.At(d),
							dart,
							shape.At(c.TermAs[Nat]("fst(d)")),
							port_map.PortDartMember.At(V, d),
							pairs.Fst,
							pairs.Snd))
				}))
			leavingAt := a.Have(
				"so a dart leaves the part of its vertex exactly when it lies over a stub of the chosen window",
				Statement{
					Binders:    "∀d:prod(num, num).",
					Hypotheses: []string{"d ∈ port_darts(V)"},
					Conclusion: "fst(fst(f(fst(σ(d))))) ≠ fst(fst(f(fst(d)))) ⇔ " +
						"«moved»(d) ∈ " +
						"port_boundary(s(fst(fst(f(fst(d))))), Γ(fst(fst(f(fst(d))))).stub(z(fst(fst(f(fst(d)))))))",
				},
				BySets(leavingChosen))
			assembled := a.Have(
				"so the expansion is assembled on V from the chosen windows of the parts",
				"disk_window_assembly(«new socket», "+
					"    λx:C. Γ(x).window(z(x)), "+
					"    λx:C. Γ(x).map(z(x)), "+
					"    s, "+
					"    λx:C. Γ(x).stub(z(x)), "+
					"    λx:C. λu:num. ((x, z(x)), u), "+
					"    P, "+
					"    «expand»(z), "+
					"    V, "+
					"    f, "+
					"    σ, "+
					"    λv:num. fst(fst(f(v))), "+
					"    λv:num. snd(f(v)))",
				Unfold(disk_knit.DiskWindowAssemblyDef),
				SplitConjAll(
					Case(
						"σ is a port map on V",
						By(portMap)),
					Case(
						"f lists the expansion on V",
						By(onto)),
					Case(
						"σ joins every dart to one carrying the reversed socket",
						By(joined)),
					Case(
						"the sockets are one-to-one on the darts",
						By(oneToOne)),
					Case(
						"the descriptors of the records are the parts of P",
						By(partsOfExpansion)),
					Case(
						"each part is laid out one-to-one onto its chosen window",
						By(layoutOntoChosen, functions.BijectiveOnDef)),
					Case(
						"the record at a vertex is its window vertex",
						By(recordsOfChosen)),
					Case(
						"σ inside a part is the chosen window's map",
						By(insideChosen)),
					Case(
						"a dart leaves its part exactly over a stub",
						By(leavingAt))))
			weighed := a.Have(
				"so StubLabelWeight weighs the expansion over the chosen windows at the cut tables",
				"Σ_{T∈«full»} (Π_{j∈T} ω(j)) = "+
					"Σ_{ζ∈«stub labels»} Π_{x∈P} disk_boundary_value(Γ(x).window(z(x)), Γ(x).map(z(x)), s(x), Γ(x).stub(z(x)), h, λu:num. «cut table»(((x, z(x)), u)), λk:num. ζ((x, k)))",
				By(
					assembled,
					finiteQ,
					below,
					cutTables,
					stubsOfChosen,
					pairing,
					At(
						StubLabelWeight,
						κ1,
						a.TermAs[Set[Prod[Prod[C, Nat], Nat]]]("«expand»(z)"),
						V,
						f,
						σ,
						Q,
						ν,
						ℓ,
						ω,
						h,
						cutTable,
						P,
						a.TermAs[Fun[Nat, C]]("λv:num. fst(fst(f(v)))"),
						a.TermAs[Fun[Nat, Nat]]("λv:num. snd(f(v))"),
						a.TermAs[Fun[C, Set[Nat]]]("λx:C. Γ(x).window(z(x))"),
						a.TermAs[Fun2[C, Prod[Nat, Nat], Prod[Nat, Nat]]]("λx:C. Γ(x).map(z(x))"),
						s,
						a.TermAs[Fun2[C, Nat, Prod[Nat, Nat]]]("λx:C. Γ(x).stub(z(x))"),
						a.TermAs[Fun2[C, Nat, Prod[Prod[C, Nat], Nat]]]("λx:C. λu:num. ((x, z(x)), u)"),
						φ)))
			fourPorts := a.Have(
				"a boundary value reads the tables only at words cut at four ports (DiskBoundaryValueFourPorts)",
				"∀x:C. ∀ζ:(prod(C, num) → num). "+
					"    disk_boundary_value(Γ(x).window(z(x)), "+
					"        Γ(x).map(z(x)), "+
					"        s(x), "+
					"        Γ(x).stub(z(x)), "+
					"        h, "+
					"        λu:num. «cut table»(((x, z(x)), u)), "+
					"        λk:num. ζ((x, k))) = "+
					"    disk_boundary_value(Γ(x).window(z(x)), "+
					"        Γ(x).map(z(x)), "+
					"        s(x), "+
					"        Γ(x).stub(z(x)), "+
					"        h, "+
					"        λu:num. «new table»(((x, z(x)), u)), "+
					"        λk:num. ζ((x, k)))",
				Derive(func(c *Argument) {
					c.FixAs[C]("x")
					c.FixAs[Fun[Prod[C, Nat], Nat]]("ζ")
					c.Show(
						"the boundary value of the chosen window at the cut tables",
						By(At(
							disk_value.DiskBoundaryValueFourPorts,
							c.TermAs[Set[Nat]]("Γ(x).window(z(x))"),
							c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("Γ(x).map(z(x))"),
							c.TermAs[Nat]("s(x)"),
							h,
							c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("Γ(x).stub(z(x))"),
							c.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λu:num. «new table»(((x, z(x)), u))"),
							c.TermAs[Fun[Nat, Nat]]("λk:num. ζ((x, k))"))))
				}))
			a.Show(
				"the weight of the configuration cut into the chosen windows",
				By(a.Simplified(a.Simplified(weighed, Fwd(fourPorts)), Fwd(pairs.Fst), Fwd(pairs.Snd))))
		}),
})}

// StubValueBounds — the values a round reads at a labelling of the stubs are the inputs of the
// clipped fibre: when each part of P has at most 2^(2·2w) alternatives, its window has at most K
// vertices and each alternative's at most 36 for each of them, the tables are bounded by 2^h with
// h ≤ «wide»·2w, and the boundary value of a part is at every word of stub labels the sum of its
// alternatives' boundary values scaled by 2 to their exponents, then at every labelling ζ of the
// stubs the value of a part and the values of its alternatives are at most 2^(«factor»·2w) in
// size, the alternatives number at most 2^(«factor»·2w), the value of a part is the scaled sum of
// its alternatives' values, and the labellings below 2^h of the stubs that agree across φ are
// finitely many, at most 2^(h·Σ s).
// A boundary value is a contraction over the labels below 2^h of at most 36K tables bounded by
// 2^h, which ExpandFactorBounds bounds, with the number of alternatives; the expansion is the
// hypothesis at the word of the labels of the stubs of the part; and StubLabelCount at 2^h counts
// the labellings, (2^h)^n being 2^(h·n).
var StubValueBounds = stubValueBoundsThm{family.Add(registry.ProofEntry{
	Name: "StubValueBounds",
	Key:  "prop_2ed56d5d00a62f4c",
	Reading: "«wide»(K) and «factor»(K) are the chapter's schedule terms at K, and 2w is the " +
		"patch width. The value of a part x at ζ is the boundary value of its window at the labels " +
		"ζ((x, k)) of its stubs k < s(x), and the value of its alternative j is that of the window " +
		"U₁((x, j)) at the same labels; the tables are the records' own, as in CatalogRound.",
	Build: family.Theorem(Statement{
		Binders: "∀K w h:num. " +
			"∀P:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀g:(A → (num → num) → int). " +
			"∀m:(C → num). " +
			"∀U₁:(prod(C, num) → set(num)). " +
			"∀τ₁:(prod(C, num) → prod(num, num) → prod(num, num)). " +
			"∀b₁:(prod(C, num) → num → prod(num, num)). " +
			"∀g₁:(prod(prod(C, num), num) → (num → num) → int). " +
			"∀ε:(C → num → int). " +
			"∀φ:(prod(C, num) → prod(C, num)).",
		Hypotheses: []string{
			"finite(P)",
			"h ≤ «wide»(K) * (2 * w)",
			"∀x:C. x ∈ P ⇒ finite(U(x)) ∧ card(U(x)) ≤ K ∧ m(x) ≤ 2 ^ (2 * (2 * w))",
			"∀x:C. ∀u:num. ∀y:(num → num). x ∈ P ∧ u ∈ U(x) ⇒ |g(ρ(x, u), y)| ≤ 2 ^ h",
			"∀x:C. ∀j:num. x ∈ P ∧ j < m(x) ⇒ finite(U₁((x, j))) ∧ card(U₁((x, j))) ≤ 36 * card(U(x))",
			"∀x:C. ∀j u:num. ∀y:(num → num). x ∈ P ∧ j < m(x) ∧ u ∈ U₁((x, j)) ⇒ |g₁(((x, j), u), y)| ≤ 2 ^ h",
			"∀x:C. ∀y:(num → num). " +
				"    x ∈ P ⇒ " +
				"    real_of_int(disk_boundary_value(U(x), τ(x), s(x), b(x), h, λu:num. g(ρ(x, u)), y)) = " +
				"    Σ_{j<m(x)} real_zpow(&2, ε(x, j)) * " +
				"    real_of_int(disk_boundary_value(U₁((x, j)), " +
				"            τ₁((x, j)), " +
				"            s(x), " +
				"            b₁((x, j)), " +
				"            h, " +
				"            λu:num. g₁(((x, j), u)), " +
				"            y))",
		},
		Conclusion: "(∀x:C. x ∈ P ⇒ m(x) ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
			"(∀ζ:(prod(C, num) → num). ∀x:C. " +
			"    x ∈ P ⇒ " +
			"    |«value»(ζ, x)| ≤ 2 ^ («factor»(K) * (2 * w)) ∧ " +
			"    real_of_int(«value»(ζ, x)) = " +
			"    Σ_{j<m(x)} real_zpow(&2, ε(x, j)) * real_of_int(«alternative value»(ζ, x, j))) ∧ " +
			"(∀ζ:(prod(C, num) → num). ∀x:C. ∀j:num. " +
			"    x ∈ P ∧ j < m(x) ⇒ |«alternative value»(ζ, x, j)| ≤ 2 ^ («factor»(K) * (2 * w))) ∧ " +
			"finite(«stub labels») ∧ " +
			"card(«stub labels») ≤ 2 ^ (h * Σ_{x∈P} s(x))",
		Abbrev: Abbrev{
			{Name: "value", Text: "λζ:(prod(C, num) → num). λx:C. " +
				"    disk_boundary_value(U(x), τ(x), s(x), b(x), h, λu:num. g(ρ(x, u)), λk:num. ζ((x, k)))"},
			{Name: "alternative value", Text: "λζ:(prod(C, num) → num). λx:C. λj:num. " +
				"    disk_boundary_value(U₁((x, j)), " +
				"        τ₁((x, j)), " +
				"        s(x), " +
				"        b₁((x, j)), " +
				"        h, " +
				"        λu:num. g₁(((x, j), u)), " +
				"        λk:num. ζ((x, k)))"},
			{Name: "stubs", Text: "{t:prod(C, num) | fst(t) ∈ P ∧ snd(t) < s(fst(t))}"},
			{Name: "stub labels", Text: "{ζ:prod(C, num) → num | " +
				"    ζ ∈ indexed_functions(«stubs», λt:prod(C, num). 0, λt:prod(C, num). {j:num | j < 2 ^ h}) ∧ " +
				"    (∀t:prod(C, num). t ∈ «stubs» ⇒ ζ(t) = ζ(φ(t)))}"},
		},
	},
		func(
			a *Argument,
			K, w, h *Expr[Nat],
			P *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, Prod[Nat, Nat], Prod[Nat, Nat]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			g *Arrow2[A, Fun[Nat, Nat], Int],
			m *Arrow[C, Nat],
			U1 *Arrow[Prod[C, Nat], Set[Nat]],
			τ1 *Arrow2[Prod[C, Nat], Prod[Nat, Nat], Prod[Nat, Nat]],
			b1 *Arrow2[Prod[C, Nat], Nat, Prod[Nat, Nat]],
			g1 *Arrow2[Prod[Prod[C, Nat], Nat], Fun[Nat, Nat], Int],
			ε *Arrow2[C, Nat, Int],
			φ *Arrow[Prod[C, Nat], Prod[C, Nat]],
			finiteP, width, windows, tables, newWindows, newTables, expansion Fact,
		) {
			alternatives := a.Have(
				"2^(2·2w) is at most 2^(«factor»(K)·2w)",
				"2 ^ (2 * (2 * w)) ≤ 2 ^ («factor»(K) * (2 * w))",
				By(At(catalog_round.ExpandFactorBounds, K, w)))
			contraction := a.Have(
				"a contraction of at most 36K tables bounded by "+
					"2^e, e ≤ «wide»(K)·2w, is at most 2^(«factor»(K)·2w)",
				Statement{
					Binders: "∀V:set(num). " +
						"∀σ:(prod(num, num) → prod(num, num)). " +
						"∀e:num. " +
						"∀f:(num → (num → num) → int). " +
						"∀z:(prod(num, num) → num).",
					Hypotheses: []string{
						"finite(V)",
						"card(V) ≤ 36 * K",
						"e ≤ «wide»(K) * (2 * w)",
						"∀v:num. ∀y:(num → num). v ∈ V ⇒ |f(v, y)| ≤ 2 ^ e",
					},
					Conclusion: "|port_contract(V, σ, 2 ^ e, f, z)| ≤ 2 ^ («factor»(K) * (2 * w))",
				},
				By(At(catalog_round.ExpandFactorBounds, K, w)))
			count := a.TermAs[Nat]("Σ_{x∈P} s(x)")
			labels := At(StubLabelCount, P, s, φ, a.TermAs[Nat]("2 ^ h"))
			a.Show(
				"the counts, the values and the labellings are within the clip's bounds",
				SplitConjAll(
					Case(
						"a part has at most 2^(2·2w) alternatives",
						Derive(func(c *Argument) {
							x := c.FixAs[C]("x")
							part := c.Assume()
							c.Show(
								"which is at most 2^(«factor»(K)·2w)",
								ByArith(windows.At(x), part, alternatives))
						})),
					Case(
						"the value of a part is bounded and expands in its alternatives' values",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Prod[C, Nat], Nat]]("ζ")
							x := c.FixAs[C]("x")
							part := c.Assume()
							window := c.TermAs[Set[Nat]]("U(x)")
							wires := c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(x)")
							table := c.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λu:num. g(ρ(x, u))")
							word := c.TermAs[Fun[Nat, Nat]]("λk:num. ζ((x, k))")
							c.Show(
								"it is a contraction of the part's tables, and the expansion holds at every word",
								SplitConj(
									Case(
										"the value is a contraction of at most K tables bounded by 2^h",
										ByArith(
											tables.At(x),
											windows.At(x),
											width,
											part,
											contraction.At(
												window,
												wires,
												h,
												table,
												c.TermAs[Fun[Prod[Nat, Nat], Nat]](
													"λd:prod(num, num). sum({i:num | i < s(x) ∧ b(x, i) = d}, λk:num. ζ((x, k)))")),
											disk_value.DiskBoundaryValueDef.At(
												window,
												wires,
												c.TermAs[Nat]("s(x)"),
												c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(x)"),
												h,
												table,
												word))),
									Case(
										"the expansion at the word of the labels of the stubs of x",
										By(expansion.At(x, word), part))))
						})),
					Case(
						"the value of an alternative is a contraction of at most 36K tables bounded by 2^h",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Prod[C, Nat], Nat]]("ζ")
							x := c.FixAs[C]("x")
							j := c.FixAs[Nat]("j")
							alternative := c.Assume()
							window := c.TermAs[Set[Nat]]("U₁((x, j))")
							wires := c.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ₁((x, j))")
							table := c.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λu:num. g₁(((x, j), u))")
							c.Show(
								"its window has at most 36 vertices for each of the at most K of the part",
								ByArith(
									newTables.At(x, j),
									newWindows.At(x, j),
									windows.At(x),
									width,
									alternative,
									contraction.At(
										window,
										wires,
										h,
										table,
										c.TermAs[Fun[Prod[Nat, Nat], Nat]](
											"λd:prod(num, num). sum({i:num | i < s(x) ∧ b₁((x, j), i) = d}, λk:num. ζ((x, k)))")),
									disk_value.DiskBoundaryValueDef.At(
										window,
										wires,
										c.TermAs[Nat]("s(x)"),
										c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b₁((x, j))"),
										h,
										table,
										c.TermAs[Fun[Nat, Nat]]("λk:num. ζ((x, k))"))))
						})),
					Case(
						"the labellings are finitely many",
						By(finiteP, labels)),
					Case(
						"at most (2^h)^(Σ s) of them, which is 2^(h·Σ s)",
						By(finiteP, labels, nat_arith.PowPow.At(a.TermAs[Nat]("2"), h, count)))))
		}),
})}
