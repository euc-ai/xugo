package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
)

// The readers below take one clause of a catalog Γ, read by its projection law, at the tags: a tag
// w is the descriptor fst(w) with the number snd(w) of one of its alternatives, and the new record
// (w, u) is the vertex u of that alternative's window. Each clause of disk_catalog speaks of a
// descriptor x ∈ X₀ and an alternative j < Γ(x).count; read at x = fst(w) and j = snd(w), it speaks
// of the tag w and its records. The claims spell the binders t, β, κ, X₀, U, s, b, ρ and Γ of the
// members that call them.

// readWindows: the window of a tag is a nonempty connected port map with distinct open stubs.
func readWindows(a *Argument, clause Fact) Fact {
	return a.Have(
		"the window of a tag is a nonempty connected port map with distinct open stubs",
		Statement{
			Binders: "∀w:prod(C, num).",
			Hypotheses: []string{
				"w ∈ disk_catalog_tags(X₀, Γ)",
			},
			Conclusion: "Γ(fst(w)).window(snd(w)) ≠ ∅ ∧ " +
				"port_map_on(Γ(fst(w)).window(snd(w)), Γ(fst(w)).map(snd(w))) ∧ " +
				"graph_connected(Γ(fst(w)).window(snd(w)), port_simple(Γ(fst(w)).map(snd(w)))) ∧ " +
				"injective_on({i:num | i < s(fst(w))}, Γ(fst(w)).stub(snd(w))) ∧ " +
				"port_boundary(s(fst(w)), Γ(fst(w)).stub(snd(w))) ⊆ " +
				"port_open(Γ(fst(w)).window(snd(w)), Γ(fst(w)).map(snd(w)))",
		},
		Derive(func(p *Argument) {
			p.FixAs[CatalogTag]("w")
			tag := p.Assume()
			p.Show(
				"so is the window of alternative snd(w) of fst(w)",
				By(tag, At(clause, p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)")), port_map.PortWindowDef))
		}))
}

// readJoined: the records of a tag's window are joined along its port map off its stubs.
func readJoined(a *Argument, clause Fact) Fact {
	return a.Have(
		"the records of a tag's window are joined along its port map off its stubs",
		Statement{
			Binders: "∀w:prod(C, num). ∀d:prod(num, num).",
			Hypotheses: []string{
				"w ∈ disk_catalog_tags(X₀, Γ)",
				"d ∈ port_darts(Γ(fst(w)).window(snd(w)))",
				"d ∉ port_boundary(s(fst(w)), Γ(fst(w)).stub(snd(w)))",
			},
			Conclusion: "«new socket»((w, fst(Γ(fst(w)).map(snd(w), d))), snd(Γ(fst(w)).map(snd(w), d))) = " +
				"pair_swap(«new socket»((w, fst(d)), snd(d)))",
		},
		Derive(func(p *Argument) {
			p.FixAs[CatalogTag]("w")
			d := p.FixAs[CatalogDart]("d")
			given := p.Assume()
			p.Show(
				"as alternative snd(w) of fst(w) is joined",
				By(given, At(clause, p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)"), d), pairs.Fst, pairs.Snd))
		}))
}

// readAlone: a socket off the stubs of a tag's window is carried by one port of one new record.
func readAlone(a *Argument, clause Fact) Fact {
	return a.Have(
		"a socket off the stubs of a tag's window is carried by one port of one new record",
		Statement{
			Binders: "∀w:prod(C, num). ∀d:prod(num, num). ∀r:prod(prod(C, num), num). ∀p:num.",
			Hypotheses: []string{
				"w ∈ disk_catalog_tags(X₀, Γ)",
				"d ∈ port_darts(Γ(fst(w)).window(snd(w)))",
				"d ∉ port_boundary(s(fst(w)), Γ(fst(w)).stub(snd(w)))",
				"r ∈ disk_catalog_records(X₀, Γ)",
				"p < 4",
				"«new socket»(r, p) = «new socket»((w, fst(d)), snd(d))",
			},
			Conclusion: "r = (w, fst(d)) ∧ p = snd(d)",
		},
		Derive(func(q *Argument) {
			w := q.FixAs[CatalogTag]("w")
			d := q.FixAs[CatalogDart]("d")
			r := q.FixAs[CatalogRecord]("r")
			p := q.FixAs[Nat]("p")
			given := q.Assume()
			same := q.Have(
				"the record r is the vertex snd(r) of alternative snd(fst(r)) "+
					"of fst(fst(r)), carrying the socket at d, so it sits at d",
				"fst(fst(r)) = fst(w) ∧ snd(fst(r)) = snd(w) ∧ snd(r) = fst(d) ∧ p = snd(d)",
				By(
					given,
					At(
						clause,
						q.TermAs[C]("fst(w)"),
						q.TermAs[C]("fst(fst(r))"),
						q.TermAs[Nat]("snd(w)"),
						q.TermAs[Nat]("snd(fst(r))"),
						q.TermAs[Nat]("snd(r)"),
						p,
						d),
					pairs.Fst,
					pairs.Snd))
			q.Show(
				"so r is (w, fst(d))",
				By(
					same,
					pairs.PairEq,
					pairs.PairEta.At(r),
					pairs.PairEta.At(q.TermAs[CatalogTag]("fst(r)")),
					pairs.PairEta.At(w)))
		}))
}

// readStubs: the stubs of a tag carry the sockets of its descriptor's stubs.
func readStubs(a *Argument, clause Fact) Fact {
	return a.Have(
		"the stubs of a tag carry the sockets of its descriptor's stubs",
		Statement{
			Binders:    "∀w:prod(C, num). ∀i:num.",
			Hypotheses: []string{"w ∈ disk_catalog_tags(X₀, Γ)", "i < s(fst(w))"},
			Conclusion: "«new socket»((w, fst(Γ(fst(w)).stub(snd(w), i))), snd(Γ(fst(w)).stub(snd(w), i))) = " +
				"κ(ρ(fst(w), fst(b(fst(w), i))), snd(b(fst(w), i)))",
		},
		Derive(func(p *Argument) {
			p.FixAs[CatalogTag]("w")
			i := p.FixAs[Nat]("i")
			given := p.Assume()
			p.Show(
				"as alternative snd(w) of fst(w) does",
				By(given, At(clause, p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)"), i), pairs.Fst, pairs.Snd))
		}))
}

// readObserved: a tag shows the terminal labels and bits of its descriptor.
func readObserved(a *Argument, clause Fact) Fact {
	return a.Have(
		"a tag shows the terminal labels and bits of its descriptor",
		Statement{
			Binders:    "∀w:prod(C, num).",
			Hypotheses: []string{"w ∈ disk_catalog_tags(X₀, Γ)"},
			Conclusion: "{(«new terminal»((w, u)), «new bit»((w, u))):prod(num, num) | " +
				"    u:num | " +
				"    u ∈ Γ(fst(w)).window(snd(w)) ∧ «new terminal»((w, u)) ≠ 0} = " +
				"{(t(ρ(fst(w), u)), β(ρ(fst(w), u))):prod(num, num) | u:num | u ∈ U(fst(w)) ∧ t(ρ(fst(w), u)) ≠ 0}",
		},
		Derive(func(p *Argument) {
			p.FixAs[CatalogTag]("w")
			given := p.Assume()
			p.Show(
				"as alternative snd(w) of fst(w) does",
				By(given, At(clause, p.TermAs[C]("fst(w)"), p.TermAs[Nat]("snd(w)")), pairs.Fst, pairs.Snd))
		}))
}

// oldWindows — the windows of the descriptors, each a nonempty window of records laid out one-to-one
// on old records (disk_window), read clause by clause.
type oldWindows struct {
	// laid: a descriptor's window is a nonempty port map with distinct open stubs, laid out
	// one-to-one on old records.
	laid Fact
	// inside: its darts off the stubs are joined along reversed sockets.
	inside Fact
	// unreversed: no port of it carries the reverse of one of its stub sockets.
	unreversed Fact
	// lifts: it lifts zero-sum lists along its stubs.
	lifts Fact
}

// readOldWindows reads the descriptors' windows, the fact ∀x ∈ X₀. U(x) ≠ ∅ ∧ disk_window(U(x), τ(x),
// s(x), b(x), ρ(x), κ) ∧ injective_on(U(x), ρ(x)) ∧ image(ρ(x), U(x)) ⊆ R, by the definition of a window
// of records. The claims spell the binders R, κ, X₀, U, τ, s, b and ρ of the members that call it.
func readOldWindows(a *Argument, descriptors Fact) oldWindows {
	unfold := func(p *Argument) Fact {
		return knit_window.DiskWindowDef.At(
			p.TermAs[Set[Nat]]("U(x)"),
			p.TermAs[Fun[CatalogDart, CatalogDart]]("τ(x)"),
			p.TermAs[Nat]("s(x)"),
			p.TermAs[Fun[Nat, CatalogDart]]("b(x)"),
			p.TermAs[Fun[Nat, A]]("ρ(x)"),
			p.TermAs[Fun2[A, Nat, Prod[B, B]]]("κ"))
	}
	laid := a.Have(
		"a descriptor's window is a nonempty port map with "+
			"distinct open stubs, laid out one-to-one on old records",
		Statement{
			Binders: "∀x:C.",
			Hypotheses: []string{
				"x ∈ X₀",
			},
			Conclusion: "U(x) ≠ ∅ ∧ " +
				"port_map_on(U(x), τ(x)) ∧ " +
				"injective_on({i:num | i < s(x)}, b(x)) ∧ " +
				"port_boundary(s(x), b(x)) ⊆ port_open(U(x), τ(x)) ∧ " +
				"injective_on(U(x), ρ(x)) ∧ " +
				"image(ρ(x), U(x)) ⊆ R",
		},
		Derive(func(p *Argument) {
			x := p.FixAs[C]("x")
			inX := p.Assume()
			p.Show(
				"a window of records is a window",
				By(inX, descriptors.At(x), unfold(p), port_map.PortWindowDef))
		}))
	inside := a.Have(
		"its darts off the stubs are joined along reversed sockets",
		Statement{
			Binders:    "∀x:C. ∀d:prod(num, num).",
			Hypotheses: []string{"x ∈ X₀", "d ∈ port_darts(U(x))", "d ∉ port_boundary(s(x), b(x))"},
			Conclusion: "κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
		},
		Derive(func(p *Argument) {
			x := p.FixAs[C]("x")
			p.FixAs[CatalogDart]("d")
			given := p.Assume()
			p.Show(
				"as a window of records is",
				By(given, descriptors.At(x), unfold(p)))
		}))
	unreversed := a.Have(
		"no port of it carries the reverse of one of its stub sockets",
		Statement{
			Binders:    "∀x:C. ∀i u p:num.",
			Hypotheses: []string{"x ∈ X₀", "i < s(x)", "u ∈ U(x)", "p < 4"},
			Conclusion: "κ(ρ(x, u), p) ≠ pair_swap(κ(ρ(x, fst(b(x, i))), snd(b(x, i))))",
		},
		Derive(func(p *Argument) {
			x := p.FixAs[C]("x")
			p.FixAs[Nat]("i")
			p.FixAs[Nat]("u")
			p.FixAs[Nat]("p")
			given := p.Assume()
			p.Show(
				"as for a window of records",
				By(given, descriptors.At(x), unfold(p)))
		}))
	lifts := a.Have(
		"and it lifts zero-sum lists along its stubs",
		"∀x:C. x ∈ X₀ ⇒ port_lifts(U(x), τ(x), port_boundary(s(x), b(x)), s(x), b(x))",
		Derive(func(p *Argument) {
			x := p.FixAs[C]("x")
			inX := p.Assume()
			p.Show(
				"as a window of records does",
				By(inX, descriptors.At(x), unfold(p)))
		}))
	return oldWindows{laid: laid, inside: inside, unreversed: unreversed, lifts: lifts}
}
