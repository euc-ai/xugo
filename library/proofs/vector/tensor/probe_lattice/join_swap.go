// join_swap.go — the two joins of two probes, in either order, have one cone value.
//
// For a probe below another, the difference of the lengths is the directed defect.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeJoinSwapValue — the contexts of the joins of F and G, in the two orders, have one cone
// value. The join of G and F is that of F and G with its seed blocks exchanged and its two blocks
// of legs exchanged. Read the join of F and G along the renumbering that keeps the port and
// exchanges the seed blocks: this is a triangular change (ConeRenumberTriangular), so the reread
// context has the value of the join of F and G (ConeValueReindex). It has the variables of the join
// of G and F, and its body is F's body beside G's where that join's is G's beside F's, each leg at
// its site, so the two have one value (ConeSwapValue).
var ProbeJoinSwapValue = probeJoinSwapValueThm{family.Add(registry.ProofEntry{
	Name: "ProbeJoinSwapValue",
	Key:  "prop_637948b219c45294",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
		},
		Conclusion: "cone_value(K, p, probe_join(K, G, F).context) = " +
			"cone_value(K, p, probe_join(K, F, G).context)",
		Abbrev: Abbrev{
			// Where the variable i of the join of F and G stands in the join of G and F: the port stays,
			// F's seeds move behind G's, G's seeds to the front; and back.
			{Name: "forward", Text: "λi:num. " +
				"    COND(i = 0, 0, COND(i < F.context.arity, G.context.arity + i - 1, i - F.context.arity + 1))"},
			{Name: "backward", Text: "λk:num. " +
				"    COND(k = 0, 0, COND(k < G.context.arity, F.context.arity + k - 1, k - G.context.arity + 1))"},
			// An assignment of the join of G and F read on the variables of the join of F and G.
			{Name: "renumber", Text: "λx:(num → num). λi:num. " +
				"    COND(i < probe_join(K, F, G).context.arity, x(«forward»(i)), 0)"},
			// The parts of an assignment of the join of G and F that F and G read.
			{Name: "partF", Text: "λx:(num → num). λi:num. COND(i = 0, x(0), x(G.context.arity + i - 1))"},
			{Name: "partG", Text: "λx:(num → num). λi:num. COND(i < G.context.arity, x(i), 0)"},
			// The join of F and G read along the renumbering: the variables of the join of G and F,
			// the legs of the join of F and G.
			{Name: "reread", Text: "cone_context_of(probe_join(K, G, F).context.arity, " +
				"    probe_join(K, G, F).context.alphabet, " +
				"    probe_join(K, G, F).context.sector, " +
				"    probe_join(K, F, G).context.legs, " +
				"    probe_join(K, F, G).context.site, " +
				"    λy:(num → num). probe_join(K, F, G).context.body(«renumber»(y)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F, G *Expr[ConeProbe[A]],
		functional, probeF, probeG Fact,
	) {
		zero := a.TermAs[Nat]("0")
		samePort := a.Have(
			"the two ports are one, with one group, alphabet and sector",
			"F.group(0) = G.group(0) ∧ "+
				"F.context.alphabet(0) = G.context.alphabet(0) ∧ "+
				"F.context.sector(0) = G.context.sector(0)",
			By(
				Normalized,
				cone_probe.ProbeHasPort.Read(probeF),
				cone_probe.ProbeHasPort.Read(probeG),
				cone_probe.ProbePortGroup.Read(probeF),
				cone_probe.ProbePortGroup.Read(probeG),
				cone_probe.ProbePortSector.Read(probeF),
				cone_probe.ProbePortSector.Read(probeG),
				cone_probe.ProbeGroupsAbelian.Read(probeF).At(zero),
				cone_probe.ProbeGroupsAbelian.Read(probeG).At(zero)))
		joinsOn := a.Have(
			"both joins are probes, so their contexts are contexts",
			"cone_context_on(K, ν, probe_join(K, F, G).context) ∧ "+
				"cone_context_on(K, ν, probe_join(K, G, F).context)",
			By(
				functional,
				probeF,
				probeG,
				ProbeJoinOn.At(K, ν, p, X, I, F, G),
				ProbeJoinOn.At(K, ν, p, X, I, G, F),
				cone_probe.ProbeContextOn))
		fg := joinClauses(
			a,
			GroupPremises(
				cone_probe.ProbeHasPort.Read(probeF),
				cone_probe.ProbeHasPort.Read(probeG),
				samePort,
				At(ProbeJoinData, K, F, G)))
		gf := joinClauses(
			a,
			GroupPremises(
				cone_probe.ProbeHasPort.Read(probeG),
				cone_probe.ProbeHasPort.Read(probeF),
				samePort,
				At(ProbeJoinData, K, G, F)))
		sectors := a.Have(
			"the sectors of each join are those of its two "+
				"probes, the second's seeds after the first's variables",
			"∀i:num. "+
				"    probe_join(K, F, G).context.sector(i) = "+
				"    COND(i < F.context.arity, F.context.sector(i), G.context.sector(i - F.context.arity + 1)) ∧ "+
				"    probe_join(K, G, F).context.sector(i) = "+
				"    COND(i < G.context.arity, G.context.sector(i), F.context.sector(i - G.context.arity + 1))",
			Simp(
				Fwd(ProbeJoinDef),
				Fwd(cone_probe.ProbeAttachDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_context.ConeSectorDef)),
			Basic())
		inverse := a.Have(
			"forward and backward are inverse renumberings of the variables",
			"∀i:num. "+
				"    (i < F.context.arity + (G.context.arity - 1) ⇒ "+
				"        «forward»(i) < F.context.arity + (G.context.arity - 1) ∧ "+
				"        «backward»(«forward»(i)) = i) ∧ "+
				"    (i < F.context.arity + (G.context.arity - 1) ⇒ "+
				"        «backward»(i) < F.context.arity + (G.context.arity - 1) ∧ «forward»(«backward»(i)) = i)",
			ByArith(cone_probe.ProbeHasPort.Read(probeF), cone_probe.ProbeHasPort.Read(probeG)))
		carried := a.Have(
			"forward carries each variable's alphabet and sector along",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < F.context.arity + (G.context.arity - 1)"},
				Conclusion: "probe_join(K, G, F).context.alphabet(«forward»(i)) = " +
					"probe_join(K, F, G).context.alphabet(i) ∧ " +
					"probe_join(K, G, F).context.sector(«forward»(i)) = probe_join(K, F, G).context.sector(i)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				within := b.Assume()
				b.Cases(b.TermAs[Bool]("i = 0"))
				b.When(
					"the port stays the port, of one alphabet and sector",
					func(c *Argument, port Fact) {
						c.Show(
							"both read the port",
							By(
								port,
								fg.alphabet.At(zero),
								sectors.At(zero),
								cone_probe.ProbeHasPort.Read(probeF),
								cone_probe.ProbeHasPort.Read(probeG),
								samePort))
					})
				b.Otherwise(
					"a seed moves to the other block",
					func(c *Argument, seed Fact) {
						c.Cases(c.TermAs[Bool]("i < F.context.arity"))
						c.When(
							"F's seed i moves behind G's variables",
							func(d *Argument, ofF Fact) {
								moved := d.TermAs[Nat]("G.context.arity + i - 1")
								place := d.Have(
									"forward sends it to G.context.arity + i - 1, past G's variables, read back as i",
									"«forward»(i) = G.context.arity + i - 1 ∧ "+
										"¬(G.context.arity + i - 1 < G.context.arity) ∧ "+
										"G.context.arity + i - 1 - G.context.arity + 1 = i",
									ByArith(seed, ofF))
								d.Show(
									"where the join of G and F reads F's seed i",
									By(place, ofF, fg.alphabet.At(i), fg.alphabet.At(moved), sectors.At(i), sectors.At(moved)))
							})
						c.Otherwise(
							"G's seed i - F.context.arity + 1 moves to the front",
							func(d *Argument, ofG Fact) {
								moved := d.TermAs[Nat]("i - F.context.arity + 1")
								place := d.Have(
									"forward sends it to i - F.context.arity + 1, among G's variables",
									"«forward»(i) = i - F.context.arity + 1 ∧ i - F.context.arity + 1 < G.context.arity",
									ByArith(seed, ofG, within))
								d.Show(
									"where the join of G and F reads G's seed",
									By(place, ofG, fg.alphabet.At(i), fg.alphabet.At(moved), sectors.At(i), sectors.At(moved)))
							})
					})
			}))
		reread := a.TermAs[ConeContext[A]]("«reread»")
		joinFG := a.TermAs[ConeContext[A]]("probe_join(K, F, G).context")
		joinGF := a.TermAs[ConeContext[A]]("probe_join(K, G, F).context")
		fields := a.Have(
			"the reread context has the variables of the join of G and F and the legs of the join of F and G",
			"«reread».arity = probe_join(K, G, F).context.arity ∧ "+
				"«reread».alphabet = probe_join(K, G, F).context.alphabet ∧ "+
				"«reread».sector = probe_join(K, G, F).context.sector ∧ "+
				"«reread».legs = probe_join(K, F, G).context.legs ∧ "+
				"«reread».site = probe_join(K, F, G).context.site ∧ "+
				"(∀y:(num → num). «reread».body(y) = probe_join(K, F, G).context.body(«renumber»(y)))",
			Simp(
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef)),
			Basic())
		parts := a.Conjuncts(
			fields,
			"its arity",
			"its alphabets",
			"its sectors",
			"its legs",
			"its sites",
			"its body")
		arities := a.Have(
			"the two joins, and the reread context, have one number of variables",
			"«reread».arity = probe_join(K, F, G).context.arity ∧ "+
				"probe_join(K, G, F).context.arity = probe_join(K, F, G).context.arity",
			ByArith(
				fg.arity,
				gf.arity,
				parts[0],
				cone_probe.ProbeHasPort.Read(probeF),
				cone_probe.ProbeHasPort.Read(probeG)))
		renumbering := a.Have(
			"so forward renumbers the variables of the join of F and G onto those of the reread context",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < probe_join(K, F, G).context.arity"},
				Conclusion: "«forward»(i) < probe_join(K, F, G).context.arity ∧ " +
					"«backward»(«forward»(i)) = i ∧ " +
					"«reread».alphabet(«forward»(i)) = probe_join(K, F, G).context.alphabet(i) ∧ " +
					"«reread».sector(«forward»(i)) = probe_join(K, F, G).context.sector(i)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				within := b.Have(
					"i is a variable of F and G's seeds",
					"i < F.context.arity + (G.context.arity - 1)",
					ByArith(b.Assume(), fg.arity))
				b.Show(
					"forward carries the alphabet and sector, and backward undoes it",
					By(within, inverse.At(i), carried.At(i), parts[1], parts[2]))
			}))
		undone := a.Have(
			"and backward undoes forward the other way",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < probe_join(K, F, G).context.arity"},
				Conclusion: "«backward»(k) < probe_join(K, F, G).context.arity ∧ «forward»(«backward»(k)) = k",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"by the inverse renumberings",
					ByArith(b.Assume(), fg.arity, inverse.At(k)))
			}))
		triangular := a.Have(
			"reading the join of F and G along forward is a triangular change of variables",
			"cone_triangular(probe_join(K, F, G).context, «reread», «renumber»)",
			By(
				arities,
				renumbering,
				undone,
				At(
					cone_reindex.ConeRenumberTriangular,
					joinFG,
					reread,
					a.TermAs[Fun[Nat, Nat]]("«forward»"),
					a.TermAs[Fun[Nat, Nat]]("«backward»"))))
		joins := a.Conjuncts(
			joinsOn,
			"the join of F and G is a context",
			"and so is the join of G and F")
		letters := a.Have(
			"the reread context's variables have finite nonempty "+
				"alphabets and proper sectors, those of the join of G and F",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < «reread».arity"},
				Conclusion: "finite(«reread».alphabet(i)) ∧ " +
					"«reread».alphabet(i) ≠ ∅ ∧ " +
					"fst(«reread».sector(i)) < snd(«reread».sector(i))",
			},
			By(fields, cone_context.ConeAlphabets.Read(joins[1])))
		along := a.Have(
			"the reread context reads the join of F and G along the renumbering",
			"cone_reads_along(probe_join(K, F, G).context, «reread», «renumber»)",
			Unfold(cone_context.ConeReadsAlongDef))
		reindexed := a.Have(
			"so the reread context is a context with the value of the join of F and G",
			"cone_context_on(K, ν, «reread») ∧ "+
				"cone_value(K, p, «reread») = cone_value(K, p, probe_join(K, F, G).context)",
			By(
				functional,
				joins[0],
				letters,
				triangular,
				along,
				cone_reindex.ConeValueReindex.At(
					K, ν, p, joinFG, reread, a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«renumber»"))))
		sameAssignments := a.Have(
			"the reread context has the assignments of the join of G and F",
			"cone_assignments(«reread») = cone_assignments(probe_join(K, G, F).context)",
			Simp(Fwd(cone_context.ConeAssignmentsDef)),
			By(fields))
		readings := a.Have(
			"an assignment of the join of G and F, renumbered, reads F's "+
				"part on F's variables and G's part at the port and G's seeds",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(probe_join(K, G, F).context)"},
				Conclusion: "(λi:num. COND(i < F.context.arity, «renumber»(x, i), 0)) = «partF»(x) ∧ " +
					"(λi:num. COND(i = 0, «renumber»(x, 0), «renumber»(x, F.context.arity + i - 1))) = «partG»(x)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				entries := b.Conjuncts(
					b.Simplified(
						b.Assume(),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(indexed_functions.IndexedFunctionsDef)),
					"on a variable x reads a letter of its alphabet",
					"past the variables x reads 0")
				first := b.Have(
					"on F's variables the renumbered assignment is F's part",
					"(λi:num. COND(i < F.context.arity, «renumber»(x, i), 0)) = «partF»(x)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < F.context.arity"))
						c.When(
							"F's variable i is read at the port or behind G's variables",
							func(d *Argument, ofF Fact) {
								d.Cases(d.TermAs[Bool]("i = 0"))
								d.When(
									"the port",
									func(e *Argument, port Fact) {
										e.Show(
											"read at the port",
											ByArith(
												port,
												ofF,
												fg.arity,
												cone_probe.ProbeHasPort.Read(probeF),
												cone_probe.ProbeHasPort.Read(probeG)))
									})
								d.Otherwise(
									"a seed of F",
									func(e *Argument, seed Fact) {
										e.Show(
											"read behind G's variables",
											ByArith(
												seed,
												ofF,
												fg.arity,
												cone_probe.ProbeHasPort.Read(probeF),
												cone_probe.ProbeHasPort.Read(probeG)))
									})
							})
						c.Otherwise(
							"past F's variables x reads 0 behind the variables of the join",
							func(d *Argument, past Fact) {
								beyond := d.Have(
									"G.context.arity + i - 1 is past the variables of the join of G and F",
									"¬(G.context.arity + i - 1 < probe_join(K, G, F).context.arity)",
									ByArith(past, gf.arity, cone_probe.ProbeHasPort.Read(probeF), cone_probe.ProbeHasPort.Read(probeG)))
								d.Show(
									"so both read 0",
									By(
										past,
										beyond,
										cone_probe.ProbeHasPort.Read(probeF),
										entries[1].At(d.TermAs[Nat]("G.context.arity + i - 1"))))
							})
					}))
				second := b.Have(
					"and at the port and G's seeds it is G's part",
					"(λi:num. COND(i = 0, «renumber»(x, 0), «renumber»(x, F.context.arity + i - 1))) = «partG»(x)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < G.context.arity"))
						c.When(
							"G's variable i is read where the join of F and G keeps it",
							func(d *Argument, ofG Fact) {
								d.Cases(d.TermAs[Bool]("i = 0"))
								d.When(
									"the port",
									func(e *Argument, port Fact) {
										e.Show(
											"read at the port",
											ByArith(
												port,
												ofG,
												fg.arity,
												cone_probe.ProbeHasPort.Read(probeF),
												cone_probe.ProbeHasPort.Read(probeG)))
									})
								d.Otherwise(
									"a seed of G",
									func(e *Argument, seed Fact) {
										e.Show(
											"read among G's seeds",
											ByArith(
												seed,
												ofG,
												fg.arity,
												cone_probe.ProbeHasPort.Read(probeF),
												cone_probe.ProbeHasPort.Read(probeG)))
									})
							})
						c.Otherwise(
							"past G's variables both read 0",
							func(d *Argument, past Fact) {
								d.Show(
									"past the variables of the join of F and G",
									ByArith(past, fg.arity, cone_probe.ProbeHasPort.Read(probeF), cone_probe.ProbeHasPort.Read(probeG)))
							})
					}))
				b.Show(
					"both parts",
					By(first, second))
			}))
		blocks := a.Have(
			"at an assignment the reread body is F's body beside "+
				"G's, and the join of G and F's is G's beside F's",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«reread»)"},
				Conclusion: "«partF»(x) ∈ cone_assignments(F.context) ∧ " +
					"«partG»(x) ∈ cone_assignments(G.context) ∧ " +
					"«reread».body(x) = " +
					"site_juxtapose(field_ring(K), " +
					"    F.context.legs, " +
					"    F.context.body(«partF»(x)), " +
					"    G.context.body(«partG»(x))) ∧ " +
					"probe_join(K, G, F).context.body(x) = " +
					"site_juxtapose(field_ring(K), " +
					"    G.context.legs, " +
					"    G.context.body(«partG»(x)), " +
					"    F.context.body(«partF»(x)))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				inGF := b.Have(
					"x is an assignment of the join of G and F",
					"x ∈ cone_assignments(probe_join(K, G, F).context)",
					By(b.Assume(), sameAssignments))
				b.Show(
					"the two parts, and the bodies read off the two joins",
					By(
						inGF,
						At(ProbeJoinParts, K, ν, X, I, G, F, x),
						probeG,
						probeF,
						readings.At(x),
						parts[5].At(x),
						fg.body.At(b.TermAs[Fun[Nat, Nat]]("«renumber»(x)")),
						gf.body.At(x)))
			}))
		a.Show(
			"exchanging the two blocks of legs, the join of G and F has the value of the reread context",
			By(
				functional,
				reindexed,
				joins[1],
				cone_probe.ProbeContextOn.Read(probeF),
				cone_probe.ProbeContextOn.Read(probeG),
				arities,
				parts[0],
				parts[1],
				parts[2],
				parts[3],
				parts[4],
				fg.legs,
				fg.site,
				gf.legs,
				gf.site,
				blocks,
				At(
					cone_restriction.ConeSwapValue,
					K,
					ν,
					p,
					reread,
					joinGF,
					a.TermAs[ConeContext[A]]("F.context"),
					a.TermAs[ConeContext[A]]("G.context"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«partF»"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«partG»"))))
	}),
})}

// ProbeLengthIncreasing — for G below F, the length of F exceeds the length of G by the directed
// defect of F given G: the two joins of F and G have one cone value (ProbeJoinSwapValue) and one
// seed value, the sum of F's and G's (ProbeJoinOn), so they have one length; the join of F and G
// has the length of F, the defect of G given F being zero, and the defect of F given G is the
// length of the join of G and F less that of G.
var ProbeLengthIncreasing = probeLengthIncreasingThm{family.Add(registry.ProofEntry{
	Name: "ProbeLengthIncreasing",
	Key:  "prop_868a7abffdc04a3b",
	Reading: "For G below F, the length of F exceeds " +
		"the length of G by the directed defect of F given G.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"probe_below(K, p, G, F)",
		},
		Conclusion: "probe_length(K, p, F) - probe_length(K, p, G) = probe_defect(K, p, F, G)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F, G *Expr[ConeProbe[A]],
		functional, probeF, probeG, below Fact,
	) {
		values := a.Have(
			"the two joins have one cone value",
			"cone_value(K, p, probe_join(K, G, F).context) = cone_value(K, p, probe_join(K, F, G).context)",
			By(functional, probeF, probeG, At(ProbeJoinSwapValue, K, ν, p, X, I, F, G)))
		seeds := a.Have(
			"and one seed value, the sum of F's and G's",
			"probe_seed_value(K, p, probe_join(K, F, G)) = "+
				"probe_seed_value(K, p, F) + probe_seed_value(K, p, G) ∧ "+
				"probe_seed_value(K, p, probe_join(K, G, F)) = "+
				"probe_seed_value(K, p, G) + probe_seed_value(K, p, F)",
			By(
				functional,
				probeF,
				probeG,
				ProbeJoinOn.At(K, ν, p, X, I, F, G),
				ProbeJoinOn.At(K, ν, p, X, I, G, F)))
		balanced := a.Unfolded(below, ProbeBelowDef)
		joinFG := a.TermAs[ConeProbe[A]]("probe_join(K, F, G)")
		joinGF := a.TermAs[ConeProbe[A]]("probe_join(K, G, F)")
		a.Show(
			"so the join of G and F has the length of the join of F and G, which is F's",
			ByArith(
				balanced,
				values,
				seeds,
				ProbeDefectDef.At(K, p, G, F),
				ProbeDefectDef.At(K, p, F, G),
				cone_probe.ProbeLengthDef.At(K, p, F),
				cone_probe.ProbeLengthDef.At(K, p, G),
				cone_probe.ProbeLengthDef.At(K, p, joinFG),
				cone_probe.ProbeLengthDef.At(K, p, joinGF)))
	}),
})}

// ProbeEqualLengthEquivalent — two probes on one group and sector, one below the other and of one
// length, are equivalent: the length of the larger exceeds that of the smaller by the directed
// defect of the larger given the smaller (ProbeLengthIncreasing), which is then zero, so the larger
// is below the smaller too.
var ProbeEqualLengthEquivalent = probeEqualLengthEquivalentThm{family.Add(registry.ProofEntry{
	Name: "ProbeEqualLengthEquivalent",
	Key:  "prop_b725aeb3096b971e",
	Reading: "Two probes on one group and sector, one below " +
		"the other and of one length, are below each other.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"probe_below(K, p, G, F)",
			"probe_length(K, p, G) = probe_length(K, p, F)",
		},
		Conclusion: "probe_equivalent(K, p, F, G)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F, G *Expr[ConeProbe[A]],
		functional, probeF, probeG, below, sameLength Fact,
	) {
		noDefect := a.Have(
			"the directed defect of F given G is the difference of the two lengths, zero",
			"probe_defect(K, p, F, G) = &0",
			ByArith(
				sameLength,
				At(ProbeLengthIncreasing, K, ν, p, X, I, F, G),
				functional,
				probeF,
				probeG,
				below))
		a.Show(
			"so F is below G, as G is below F",
			By(below, noDefect, ProbeBelowDef, ProbeEquivalentDef))
	}),
})}
