package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

// deckClauses holds the clauses of «deck», a deck ready for a round at a width, a cap and an
// area, in the order the package states them: the deck and its tables, then its descriptors with
// their windows, then the parts of a configuration.
type deckClauses struct {
	hasTerminal Fact // the slab has a terminal
	withinArea  Fact // its terminals are at most the area
	knit        Fact // the records of the deck are a knit on numeric sockets
	finiteR     Fact // they are finitely many
	few         Fact // and few enough for the width
	sized       Fact // a configuration of the deck has at most as many records as the area
	ranged      Fact // a record is within the bounds of the kit
	tables      Fact // a table is bounded by the heat of its record
	tableEnds   Fact // a table vanishes at a label past the width of the hottest record
	coldEnds    Fact // the table of a cold record vanishes at a label past the patch width
	states      Fact // a table has few states

	finiteX Fact // the descriptors are finitely many
	// the window of a descriptor is a small window of records with a stub unless it holds a terminal
	windows  Fact
	distinct Fact // distinct descriptors have distinct rows

	unique Fact // a configuration is cut into descriptors in exactly one way, its parts
	parts  Fact // the parts of a configuration are finitely many descriptors
	// a sum over a configuration is the sum over its parts of the sums over their windows
	sums      Fact
	terminals Fact // the parts hold at most n terminals
	// 36α times the stubs of the parts is at most the total of any positive weights on the configuration
	cut Fact
}

// deckClausesOf reads the clauses of «deck» apart. The fact is the package, or a conjunction that
// begins with it: `rest` labels the conjuncts after the package, which come back in their order.
func deckClausesOf(a *Argument, ready Fact, rest ...string) (deckClauses, []Fact) {
	labels := []string{
		"the slab has a terminal",
		"its terminals are at most the area",
		"the records of the deck are a knit on numeric sockets",
		"they are finitely many",
		"and few enough for the width",
		"a configuration of the deck has at most as many records as the area",
		"a record is within the bounds of the kit",
		"a table is bounded by the heat of its record",
		"a table vanishes at a label past the width of the hottest record",
		"the table of a cold record vanishes at a label past the patch width",
		"a table has few states",
		"the descriptors are finitely many",
		"the window of a descriptor is a small window of records with a stub unless it holds a terminal",
		"distinct descriptors have distinct rows",
		"a configuration is cut into descriptors in exactly one way, its parts",
		"the parts of a configuration are finitely many descriptors",
		"a sum over a configuration is the sum over its parts of the sums over their windows",
		"the parts hold at most n terminals",
		"36α times the stubs of the parts is at most the " +
			"total of any positive weights on the configuration",
	}
	c := a.Conjuncts(
		ready,
		append(labels, rest...)...)
	return deckClauses{
		hasTerminal: c[0],
		withinArea:  c[1],
		knit:        c[2],
		finiteR:     c[3],
		few:         c[4],
		sized:       c[5],
		ranged:      c[6],
		tables:      c[7],
		tableEnds:   c[8],
		coldEnds:    c[9],
		states:      c[10],
		finiteX:     c[11],
		windows:     c[12],
		distinct:    c[13],
		unique:      c[14],
		parts:       c[15],
		sums:        c[16],
		terminals:   c[17],
		cut:         c[18],
	}, c[19:]
}

// deckWindows holds the clauses of the windows of the descriptors of a deck, as
// DescriptorWindowClauses reads them off the windows of records.
type deckWindows struct {
	// a window is a nonempty connected window of its port map listing records of the deck one-to-one
	descriptors Fact
	inside      Fact // a dart of a window that is no stub is joined inside it to the reversed socket
	unreversed  Fact // no socket of a window is the reverse of the socket of one of its stubs
}

// deckWindowsOf reads the windows of the descriptors of a deck clause by clause: `clauses` is
// DescriptorWindowClauses at the deck's records and descriptors.
func deckWindowsOf(a *Argument, deck deckClauses, clauses any) deckWindows {
	listing := a.Have(
		"a window of a descriptor is a nonempty window of records listing records of the deck one-to-one",
		Statement{
			Binders: "∀x:C.",
			Hypotheses: []string{
				"x ∈ X₀",
			},
			Conclusion: "U(x) ≠ ∅ ∧ " +
				"disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
				"injective_on(U(x), ρ(x)) ∧ " +
				"image(ρ(x), U(x)) ⊆ R",
		},
		By(deck.windows))
	c := a.Conjuncts(
		GroupPremises(listing, clauses),
		"a window is a nonempty connected window of its port map listing records of the deck one-to-one",
		"a dart of a window that is no stub is joined inside it to the reversed socket",
		"no socket of a window is the reverse of the socket of one of its stubs")
	return deckWindows{descriptors: c[0], inside: c[1], unreversed: c[2]}
}

// alternativeClauses holds the clauses of the alternatives of the descriptors, in the order
// AlternativeClauses states them.
type alternativeClauses struct {
	count  Fact // a descriptor has at most 2^(2·2w) alternatives
	shifts Fact // the shift of an alternative is within the low and the high window
	// the window of an alternative is finite, with at most 36 vertices for each of its descriptor's
	grown    Fact
	replaced Fact // an alternative is the descriptor itself or a terminal-free disk patch
	// the boundary value of a descriptor is the sum of the shifted values of its alternatives
	values    Fact
	allowance Fact // an alternative pays its volume within the allowance of its descriptor
	heats     Fact // a vertex of the window of an alternative has heat at most K
	within    Fact // the tables of the window of an alternative are within the wide width
	tables    Fact // the table of a new record is bounded at the width of its heat
	states    Fact // the table of a new record has few states
}

// alternativeClausesOf reads the clauses of AlternativeClauses apart: `alternatives` is that
// member's instance with its hypothesis.
func alternativeClausesOf(a *Argument, alternatives any) alternativeClauses {
	c := a.Conjuncts(
		alternatives,
		"a descriptor has at most 2^(2·2w) alternatives",
		"the shift of an alternative is within the low and the high window",
		"the window of an alternative is finite, with at most 36 vertices for each of its descriptor's",
		"an alternative is the descriptor itself or a terminal-free disk patch",
		"the boundary value of a descriptor is the sum of the shifted values of its alternatives",
		"an alternative pays its volume within the allowance of its descriptor",
		"a vertex of the window of an alternative has heat at most K",
		"the tables of the window of an alternative are within the wide width",
		"the table of a new record is bounded at the width of its heat",
		"the table of a new record has few states")
	return alternativeClauses{
		count:     c[0],
		shifts:    c[1],
		grown:     c[2],
		replaced:  c[3],
		values:    c[4],
		allowance: c[5],
		heats:     c[6],
		within:    c[7],
		tables:    c[8],
		states:    c[9],
	}
}
