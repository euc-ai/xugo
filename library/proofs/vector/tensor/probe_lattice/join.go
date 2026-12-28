// join.go — the join of two probes on one port, read off its definition.
//
// An assignment of the join of two probes splits into an assignment of each.
//
// The seeds of the join of two probes are the product of the seeds of the two.
//
// The join of two probes on one group and port sector is a probe on them.
//
// The capacity at a floor is a valuation on the probes of one group and port sector.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeJoinData — the join of two probes on one port, read off its definition: its variables are
// F's followed by G's seeds, with their alphabets and groups; its sector at the port is F's; its legs
// are F's followed by G's at their sites; its body at an assignment is F's body at the assignment's
// first part beside G's body at the port and G's seeds; and its sum and opposite act on the two
// parts as F's and G's do, the two groups at the port being one.
var ProbeJoinData = probeJoinDataThm{family.Add(registry.ProofEntry{
	Name: "ProbeJoinData",
	Key:  "prop_d9f274f95b4d6ee6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀F G:cone_probe(A).",
		Hypotheses: []string{
			"0 < F.context.arity",
			"0 < G.context.arity",
			"F.group(0) = G.group(0)",
		},
		Conclusion: "probe_join(K, F, G).context.arity = F.context.arity + (G.context.arity - 1) ∧ " +
			"(∀i:num. " +
			"    probe_join(K, F, G).context.alphabet(i) = " +
			"    COND(i < F.context.arity, " +
			"        F.context.alphabet(i), " +
			"        G.context.alphabet(i - F.context.arity + 1))) ∧ " +
			"probe_join(K, F, G).context.sector(0) = F.context.sector(0) ∧ " +
			"(∀i:num. " +
			"    probe_join(K, F, G).group(i) = " +
			"    COND(i < F.context.arity, F.group(i), G.group(i - F.context.arity + 1))) ∧ " +
			"probe_join(K, F, G).context.legs = F.context.legs + G.context.legs ∧ " +
			"(∀j:num. " +
			"    probe_join(K, F, G).context.site(j) = " +
			"    COND(j < F.context.legs, F.context.site(j), G.context.site(j - F.context.legs))) ∧ " +
			"(∀x:(num → num). " +
			"    probe_join(K, F, G).context.body(x) = " +
			"    site_juxtapose(field_ring(K), " +
			"        F.context.legs, " +
			"        F.context.body(«joinFirst»(x)), " +
			"        G.context.body(«joinSecond»(x)))) ∧ " +
			"(∀z d:(num → num). " +
			"    «joinFirst»(probe_add(probe_join(K, F, G), z, d)) = " +
			"    probe_add(F, «joinFirst»(z), «joinFirst»(d)) ∧ " +
			"    «joinSecond»(probe_add(probe_join(K, F, G), z, d)) = " +
			"    probe_add(G, «joinSecond»(z), «joinSecond»(d))) ∧ " +
			"(∀z:(num → num). " +
			"    «joinFirst»(probe_neg(probe_join(K, F, G), z)) = probe_neg(F, «joinFirst»(z)) ∧ " +
			"    «joinSecond»(probe_neg(probe_join(K, F, G), z)) = probe_neg(G, «joinSecond»(z)))",
	}, func(a *Argument, K *Expr[FieldOps[A]], F, G *Expr[ConeProbe[A]], ports Fact) {
		a.Show(
			"the join read off its definition",
			Simp(
				Fwd(ProbeJoinDef),
				Fwd(cone_probe.ProbeAttachDef),
				Fwd(cone_context.ConeAssignmentPullDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_probe.ProbeGroupDef),
				Fwd(cone_probe.ProbeAddDef),
				Fwd(cone_probe.ProbeNegDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef)),
			Derive(func(b *Argument) {
				// One index reads a variable, a leg or a letter, another an assignment and its shift.
				b.Fix("k")
				b.Fix("i")
				b.Fix("x")
				b.Fix("y")
				b.Do(SplitConj(
					Case(
						"the variables, groups, legs and sites, and the sum and the "+
							"opposite, agree at the port, on F's variables and on G's seeds",
						Derive(func(c *Argument) {
							c.Cases(c.TermAs[Bool]("i = 0"))
							c.When(
								"at the port, where both groups are the port's",
								func(d *Argument, port Fact) {
									d.Cases(d.TermAs[Bool]("i < F.context.arity"))
									d.When(
										"the port is a variable of F",
										func(e *Argument, below Fact) {
											e.Show(
												"F's group and G's at the port",
												ByArith(port, below, ports))
										})
									d.Otherwise(
										"no other case, F having a port",
										func(e *Argument, past Fact) {
											e.Show(
												"F has a port",
												ByArith(port, past, ports))
										})
								})
							c.Otherwise(
								"past the port",
								func(d *Argument, notPort Fact) {
									d.Cases(d.TermAs[Bool]("i < F.context.arity"))
									d.When(
										"a variable of F, read in F's group",
										func(e *Argument, below Fact) {
											e.Show(
												"F's group",
												ByArith(notPort, below, ports))
										})
									d.Otherwise(
										"a seed of G, read in G's group",
										func(e *Argument, past Fact) {
											e.Show(
												"G's group",
												ByArith(notPort, past, ports))
										})
								})
						})),
					Case(
						"the bodies agree, the join reading F's port value at G's port",
						Derive(func(c *Argument) {
							portValue := c.Have(
								"F has a port, so the first part of x at 0 is x(0)",
								"COND(0 < F.context.arity, x(0), 0) = x(0)",
								ByArith(ports))
							c.Show(
								"so the two bodies are read at the same assignments",
								By(portValue))
						}))))
			}))
	}),
})}

// joinData holds the nine clauses of the join of two probes on one port, as ProbeJoinData states them.
type joinData struct {
	arity      Fact // the first probe's variables and then the second's seeds
	alphabet   Fact // with their alphabets
	portSector Fact // the port has the first probe's sector
	groups     Fact // the groups are the first probe's and then the second's
	legs       Fact // the first probe's legs and then the second's
	site       Fact // at their sites
	body       Fact // the body is the first probe's beside the second's, each at its part
	sum        Fact // the sum acts on the two parts
	opposite   Fact // and so does the opposite
}

// joinClauses reads apart the clauses of the join's data, ProbeJoinData at two probes with its
// premises.
func joinClauses(a *Argument, data Fact) joinData {
	c := a.Conjuncts(
		data,
		"the join has the first probe's variables and then the second's seeds",
		"with their alphabets",
		"its port has the first probe's sector",
		"its groups are the first probe's and then the second's",
		"its legs are the first probe's and then the second's",
		"at their sites",
		"its body is the first probe's beside the second's, each at its part of the assignment",
		"its sum acts on the two parts",
		"and so does its opposite")
	return joinData{
		arity:      c[0],
		alphabet:   c[1],
		portSector: c[2],
		groups:     c[3],
		legs:       c[4],
		site:       c[5],
		body:       c[6],
		sum:        c[7],
		opposite:   c[8],
	}
}

// ProbeJoinParts — an assignment of the join of two probes on one group splits into an assignment of
// each: its letters on F's variables, and its letter at the port followed by its letters on the
// copies of G's seeds. The join's context is F's with G's reading at F's port attached, and the port
// is an argument of G there (cone_probe.ProbePortArgument), so the old part of the assignment is one of F and
// its probe part one of G (cone_probe.ProbeAttachParts); F having a port, the probe part reads the assignment
// itself at the port.
var ProbeJoinParts = probeJoinPartsThm{family.Add(registry.ProofEntry{
	Name: "ProbeJoinParts",
	Key:  "prop_de1b79c29c134fe4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"x ∈ cone_assignments(probe_join(K, F, G).context)",
		},
		Conclusion: "«joinFirst»(x) ∈ cone_assignments(F.context) ∧ " +
			"«joinSecond»(x) ∈ cone_assignments(G.context)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F, G *Expr[ConeProbe[A]],
		x *Arrow[Nat, Nat],
		probeF, probeG, xIn Fact,
	) {
		portArgument := a.Have(
			"the port of F is an argument of G in F's context",
			"probe_argument(F.context, X, I, λx:(num → num). x(0))",
			By(probeF, cone_probe.ProbePortArgument))
		attached := a.Have(
			"x is an assignment of F's context with G's reading at the port attached",
			"x ∈ cone_assignments(probe_attach(K, F.context, G, λx:(num → num). x(0)))",
			By(xIn, ProbeJoinDef, cone_probe.ProbeContextDef))
		oldPart := a.Have(
			"the old part of x is its first part",
			"cone_assignment_pull(F.context.arity, λi:num. i, x) = «joinFirst»(x)",
			By(cone_context.ConeAssignmentPullDef))
		parts := a.Have(
			"so its old part is an assignment of F and its probe part one of G",
			"cone_assignment_pull(F.context.arity, λi:num. i, x) ∈ cone_assignments(F.context) ∧ "+
				"(λi:num. "+
				"    COND(i = 0, "+
				"        cone_assignment_pull(F.context.arity, λi:num. i, x, 0), "+
				"        x(F.context.arity + i - 1))) ∈ "+
				"cone_assignments(G.context)",
			By(
				probeG,
				portArgument,
				attached,
				At(
					cone_probe.ProbeAttachParts,
					K,
					ν,
					X,
					I,
					a.TermAs[ConeContext[A]]("F.context"),
					G,
					a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). x(0)"),
					x)))
		atPort := a.Have(
			"F having a port, the probe part reads x itself at the port",
			"(λi:num. "+
				"    COND(i = 0, "+
				"        cone_assignment_pull(F.context.arity, λi:num. i, x, 0), "+
				"        x(F.context.arity + i - 1))) = "+
				"«joinSecond»(x)",
			Simp(Fwd(cone_context.ConeAssignmentPullDef)),
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Nat]("i")
				b.Show(
					"the port is a variable of F",
					ByArith(cone_probe.ProbeHasPort.Read(probeF)))
			}))
		a.Show(
			"so the two parts are assignments",
			oldPart.RwRev(),
			By(parts, atPort))
	}),
})}

// ProbeJoinSeeds — the seeds of the join of two probes with one identity at the port are the product
// of their two contexts of seeds. With the port fixed at the identity, the join's variables past the
// port are F's seeds followed by G's, its legs are F's followed by G's at their sites, and its body
// is F's body at the identity and F's seeds beside G's body at the identity, read off F's port, and
// G's seeds: field by field the product of the seeds, the shifts of the indices agreeing once F has
// a port.
var ProbeJoinSeeds = probeJoinSeedsThm{family.Add(registry.ProofEntry{
	Name: "ProbeJoinSeeds",
	Key:  "prop_7f7504297829acd9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀F G:cone_probe(A).",
		Hypotheses: []string{
			"0 < F.context.arity",
			"F.group(0).one = G.group(0).one",
		},
		Conclusion: "probe_seeds(probe_join(K, F, G)) = cone_product(K, probe_seeds(F), probe_seeds(G))",
	}, func(a *Argument, K *Expr[FieldOps[A]], F, G *Expr[ConeProbe[A]], port, identity Fact) {
		a.Show(
			"the two contexts agree field by field",
			Simp(
				Fwd(cone_context.ConeContextData.Ext),
				Fwd(ProbeJoinDef),
				Fwd(cone_probe.ProbeAttachDef),
				Fwd(cone_context.ConeAssignmentPullDef),
				Fwd(cone_probe.ProbeSeedsDef),
				Fwd(cone_product.ConeProductDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_probe.ProbeGroupDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef)),
			StripQuant(),
			SplitConj(
				Case(
					"the variables past the port with their alphabets and sectors, "+
						"the legs and their sites agree, F's seeds coming first",
					ByArith(port, identity)),
				Case(
					"the bodies agree, F's and G's each read at the same letters",
					Expect(Congr(),
						Case(
							"F's body reads the identity at the port and the first seeds of the join",
							Congr(),
							Funext(),
							StripQuant(),
							ByArith(port, identity)),
						Case(
							"G's body reads at the port the identity of F's port and the last seeds of the join",
							Congr(),
							Derive(func(b *Argument) {
								b.Do(Funext())
								b.FixAs[Nat]("i")
								b.Cases(b.TermAs[Bool]("i = 0"))
								b.When(
									"at the port both read the common identity",
									func(c *Argument, isPort Fact) {
										c.Show(
											"F's identity is G's",
											By(isPort, port, identity))
									})
								b.Otherwise(
									"past the port both read the seed i of G",
									func(c *Argument, pastPort Fact) {
										c.Show(
											"the same seed of the join",
											ByArith(pastPort, port, identity))
									})
							}))))))
	}),
})}

// ProbeJoinOn — the join of two probes on one group and port sector is a probe on them, and its
// seed value is the sum of theirs. The join's context attaches G to F's context, G's port fed by
// F's port, an argument of the port's type; so it extends F's context and is a context
// (cone_probe.ProbeAttachExtension). Its variables are F's followed by G's seeds, with their groups, the port
// F's, and the parts of an assignment are assignments of F and of G (ProbeJoinData,
// ProbeJoinParts). Each symmetry acts on the two bodies side by side by F's and G's symmetry at
// those parts, so F's and G's restrictions juxtapose (cone_restriction.ContextBesideRestriction) and, for
// the shear, interleave (cone_restriction.ContextShearRestriction). At the port fixed the seeds of the
// join are the product of the two contexts of seeds (ProbeJoinSeeds), whose cone value adds
// (ConeValueProduct).
var ProbeJoinOn = probeJoinOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeJoinOn",
	Key:  "prop_afb6ea75aee56aac",
	Reading: "The join of two probes on one group and sector is a probe " +
		"on them, and its seed value is the sum of the two seed values.",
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
		Conclusion: "probe_on(K, ν, X, I, probe_join(K, F, G)) ∧ " +
			"probe_seed_value(K, p, probe_join(K, F, G)) = " +
			"probe_seed_value(K, p, F) + probe_seed_value(K, p, G)",
		Abbrev: Abbrev{
			// The legs of F and G side by side, and twice over.
			{Name: "sites", Text: "λj:num. " +
				"    COND(j < F.context.legs, F.context.site(j), G.context.site(j - F.context.legs))"},
			{Name: "pairs", Text: "{w:prod(num → num, num → num) | " +
				"    fst(w) ∈ cone_assignments(probe_join(K, F, G).context) ∧ " +
				"    snd(w) ∈ cone_assignments(probe_join(K, F, G).context)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F, G *Expr[ConeProbe[A]],
		functional, onF, onG Fact,
	) {
		valuation := a.Have(
			"ν is the logarithm of a non-archimedean absolute value",
			"ultrametric_log_abs(K, ν)",
			By(tensor_functional.TensorFunctionalValuation.Read(functional)))
		isField := a.Have(
			"so K is a field",
			"field_on(K)",
			By(ultrametric_log_abs.LogAbsField.Read(valuation)))
		oneIntegral := a.Have(
			"and one is integral",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		samePort := a.Have(
			"the two ports have one group",
			"F.group(0) = G.group(0)",
			By(Normalized, cone_probe.ProbePortGroup.Read(onF), cone_probe.ProbePortGroup.Read(onG)))
		data := joinClauses(
			a,
			GroupPremises(
				cone_probe.ProbeHasPort.Read(onF),
				cone_probe.ProbeHasPort.Read(onG),
				samePort,
				At(ProbeJoinData, K, F, G)))
		into := a.Have(
			"the parts of an assignment of the join are assignments of F and of G",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(probe_join(K, F, G).context)"},
				Conclusion: "«joinFirst»(x) ∈ cone_assignments(F.context) ∧ " +
					"«joinSecond»(x) ∈ cone_assignments(G.context)",
			},
			By(onF, onG, ProbeJoinParts))
		context := a.Have(
			"the join's context extends F's, so it is a context",
			"cone_context_on(K, ν, probe_join(K, F, G).context)",
			By(
				GroupPremises(
					valuation,
					cone_probe.ProbeContextOn.Read(onF),
					onG,
					GroupPremises(onF, At(cone_probe.ProbePortArgument, K, ν, X, I, F)),
					At(
						cone_probe.ProbeAttachExtension,
						K,
						ν,
						X,
						I,
						a.TermAs[ConeContext[A]]("F.context"),
						G,
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). x(0)"))),
				cone_context.ConeExtensionContext,
				ProbeJoinDef))
		groups := a.Have(
			"each variable's group is abelian on its alphabet",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < probe_join(K, F, G).context.arity"},
				Conclusion: "abelian_group_on(probe_join(K, F, G).group(i)) ∧ " +
					"probe_join(K, F, G).group(i).carrier = probe_join(K, F, G).context.alphabet(i)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				seed := b.Unless(
					b.TermAs[Bool]("i < F.context.arity"),
					"a variable of F",
					Given(func(c *Argument, ofF Fact) {
						c.Do(By(data.alphabet, data.groups, cone_probe.ProbeGroupsAbelian.Read(onF).At(i), ofF))
					}))
				within := b.Have(
					"otherwise it is the seed i - F.context.arity + 1 of G",
					"i - F.context.arity + 1 < G.context.arity",
					ByArith(seed, below, data.arity))
				b.Show(
					"a seed of G",
					By(
						data.alphabet,
						data.groups,
						cone_probe.ProbeGroupsAbelian.Read(onG).At(b.TermAs[Nat]("i - F.context.arity + 1")),
						seed,
						within))
			}))
		addF := a.Have(
			"F's sums of assignments are assignments",
			Statement{
				Binders: "∀z d:(num → num).",
				Hypotheses: []string{
					"z ∈ cone_assignments(F.context)",
					"d ∈ cone_assignments(F.context)",
				},
				Conclusion: "probe_add(F, z, d) ∈ cone_assignments(F.context)",
			},
			By(onF, cone_probe.ProbeAssignmentGroup))
		addG := a.Have(
			"and so are G's",
			Statement{
				Binders: "∀z d:(num → num).",
				Hypotheses: []string{
					"z ∈ cone_assignments(G.context)",
					"d ∈ cone_assignments(G.context)",
				},
				Conclusion: "probe_add(G, z, d) ∈ cone_assignments(G.context)",
			},
			By(onG, cone_probe.ProbeAssignmentGroup))
		negF := a.Have(
			"F's opposites of assignments are assignments",
			"∀z:(num → num). z ∈ cone_assignments(F.context) ⇒ probe_neg(F, z) ∈ cone_assignments(F.context)",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				zIn := b.Assume()
				b.Show(
					"the opposite in each variable's group",
					By(onF, zIn, At(cone_probe.ProbeAssignmentGroup, K, ν, X, I, F, z, z)))
			}))
		negG := a.Have(
			"and so are G's",
			"∀z:(num → num). z ∈ cone_assignments(G.context) ⇒ probe_neg(G, z) ∈ cone_assignments(G.context)",
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				zIn := b.Assume()
				b.Show(
					"the opposite in each variable's group",
					By(onG, zIn, At(cone_probe.ProbeAssignmentGroup, K, ν, X, I, G, z, z)))
			}))
		body := a.Have(
			"the join's body is F's and G's side by side at the parts",
			"(λz:(num → num). probe_join(K, F, G).context.body(z)) = "+
				"(λz:(num → num). "+
				"    site_juxtapose(field_ring(K), "+
				"        F.context.legs, "+
				"        F.context.body(«joinFirst»(z)), "+
				"        G.context.body(«joinSecond»(z))))",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Fun[Nat, Nat]]("z")
				b.Show(
					"the join's body",
					By(data.body))
			}))
		sites := a.Have(
			"its legs are F's and G's at their sites",
			"probe_join(K, F, G).context.site = «sites»",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Nat]("j")
				b.Show(
					"the join's sites",
					By(data.site))
			}))
		shift := a.Have(
			"a shift of the join is F's and G's shifts side by side",
			Statement{
				Binders:    "∀d:(num → num).",
				Hypotheses: []string{"d ∈ cone_assignments(probe_join(K, F, G).context)"},
				Conclusion: "∃S:set(num → real). " +
					"    S ⊆ vec_plane ∧ " +
					"    cone_symmetry(K, " +
					"        ν, " +
					"        S, " +
					"        probe_join(K, F, G).context, " +
					"        λz:(num → num). probe_add(probe_join(K, F, G), z, d))",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Nat]]("d")
				dIn := b.Assume()
				parts := b.Conjuncts(
					GroupPremises(dIn, into.At(d)),
					"d's first part is an assignment of F",
					"its second of G")
				S1, shiftF := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(
						parts[0], cone_probe.ProbeShift.Read(onF).At(b.TermAs[Fun[Nat, Nat]]("«joinFirst»(d)"))),
					"S₁")
				S2, shiftG := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(
						parts[1], cone_probe.ProbeShift.Read(onG).At(b.TermAs[Fun[Nat, Nat]]("«joinSecond»(d)"))),
					"S₂")
				fParts := b.Conjuncts(
					shiftF,
					"F's sites lie in the plane",
					"F's shift by the first part")
				byFirst := b.Have(
					"shifting by d's first part keeps F's assignments",
					Statement{
						Binders: "∀z:(num → num).",
						Hypotheses: []string{
							"z ∈ cone_assignments(F.context)",
						},
						Conclusion: "probe_add(F, z, «joinFirst»(d)) ∈ cone_assignments(F.context)",
					},
					By(addF, parts[0]))
				bySecond := b.Have(
					"and shifting by its second part G's",
					Statement{
						Binders: "∀z:(num → num).",
						Hypotheses: []string{
							"z ∈ cone_assignments(G.context)",
						},
						Conclusion: "probe_add(G, z, «joinSecond»(d)) ∈ cone_assignments(G.context)",
					},
					By(addG, parts[1]))
				gParts := b.Conjuncts(
					shiftG,
					"G's sites lie in the plane",
					"G's shift by the second part")
				shifted := b.Have(
					"the join's body shifted by d is F's and G's shifted bodies side by side",
					"(λz:(num → num). probe_join(K, F, G).context.body(probe_add(probe_join(K, F, G), z, d))) = "+
						"(λz:(num → num). "+
						"    site_juxtapose(field_ring(K), "+
						"        F.context.legs, "+
						"        F.context.body(probe_add(F, «joinFirst»(z), «joinFirst»(d))), "+
						"        G.context.body(probe_add(G, «joinSecond»(z), «joinSecond»(d)))))",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Fun[Nat, Nat]]("z")
						c.Show(
							"the body at the sum, read at the parts",
							By(data.body, data.sum))
					}))
				T, lifted := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(
						isField,
						oneIntegral,
						cone_probe.ProbeContextOn.Read(onF),
						cone_probe.ProbeContextOn.Read(onG),
						byFirst,
						bySecond,
						fParts[0],
						fParts[1],
						gParts[0],
						gParts[1],
						into,
						At(
							cone_restriction.ContextBesideRestriction,
							K, ν,
							S1,
							S2,
							b.TermAs[ConeContext[A]]("F.context"),
							b.TermAs[ConeContext[A]]("G.context"),
							b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(probe_join(K, F, G).context)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_add(F, z, «joinFirst»(d))"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_add(G, z, «joinSecond»(d))"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«joinFirst»"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«joinSecond»"))),
					"T")
				b.Take(T)
				b.Show(
					"F's and G's shifts side by side are the join's shift",
					By(
						lifted,
						shifted,
						body,
						sites,
						cone_restriction.ConeSymmetryDef.At(
							K,
							ν,
							T,
							b.TermAs[ConeContext[A]]("probe_join(K, F, G).context"),
							b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λz:(num → num). probe_add(probe_join(K, F, G), z, d)"))))
			}))
		sign := a.Have(
			"the join's sign is F's and G's signs side by side",
			"∃S:set(num → real). "+
				"    S ⊆ vec_plane ∧ "+
				"    cone_symmetry(K, "+
				"        ν, "+
				"        S, "+
				"        probe_join(K, F, G).context, "+
				"        λz:(num → num). probe_neg(probe_join(K, F, G), z))",
			Derive(func(b *Argument) {
				S1, signF := b.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeSign.Read(onF), "S₁")
				S2, signG := b.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeSign.Read(onG), "S₂")
				fParts := b.Conjuncts(
					signF,
					"F's sites lie in the plane",
					"F's sign")
				gParts := b.Conjuncts(
					signG,
					"G's sites lie in the plane",
					"G's sign")
				negated := b.Have(
					"the join's body at the opposite is F's and G's bodies at the opposites side by side",
					"(λz:(num → num). probe_join(K, F, G).context.body(probe_neg(probe_join(K, F, G), z))) = "+
						"(λz:(num → num). "+
						"    site_juxtapose(field_ring(K), "+
						"        F.context.legs, "+
						"        F.context.body(probe_neg(F, «joinFirst»(z))), "+
						"        G.context.body(probe_neg(G, «joinSecond»(z)))))",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Fun[Nat, Nat]]("z")
						c.Show(
							"the body at the opposite, read at the parts",
							By(data.body, data.opposite))
					}))
				T, lifted := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(
						isField,
						oneIntegral,
						cone_probe.ProbeContextOn.Read(onF),
						cone_probe.ProbeContextOn.Read(onG),
						negF,
						negG,
						fParts[0],
						fParts[1],
						gParts[0],
						gParts[1],
						into,
						At(
							cone_restriction.ContextBesideRestriction,
							K, ν,
							S1,
							S2,
							b.TermAs[ConeContext[A]]("F.context"),
							b.TermAs[ConeContext[A]]("G.context"),
							b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(probe_join(K, F, G).context)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_neg(F, z)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_neg(G, z)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«joinFirst»"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«joinSecond»"))),
					"T")
				b.Take(T)
				b.Show(
					"F's and G's signs side by side are the join's sign",
					By(
						lifted,
						negated,
						body,
						sites,
						cone_restriction.ConeSymmetryDef.At(
							K,
							ν,
							T,
							b.TermAs[ConeContext[A]]("probe_join(K, F, G).context"),
							b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λz:(num → num). probe_neg(probe_join(K, F, G), z)"))))
			}))
		shear := a.Have(
			"the join's shear is F's and G's shears interleaved",
			"∃S:set(num → real). "+
				"    S ⊆ vec_plane ∧ "+
				"    truncation_restriction(K, "+
				"        ν, "+
				"        S, "+
				"        «pairs», "+
				"        λw:prod(num → num, num → num). "+
				"            site_juxtapose(field_ring(K), "+
				"                probe_join(K, F, G).context.legs, "+
				"                probe_join(K, F, G).context.body(fst(w)), "+
				"                probe_join(K, F, G).context.body( "+
				"                    probe_add(probe_join(K, F, G), snd(w), fst(w)))), "+
				"        λj:num. "+
				"            COND(j < probe_join(K, F, G).context.legs, "+
				"                probe_join(K, F, G).context.site(j), "+
				"                probe_join(K, F, G).context.site(j - probe_join(K, F, G).context.legs)), "+
				"        λw:prod(num → num, num → num). "+
				"            site_juxtapose(field_ring(K), "+
				"                probe_join(K, F, G).context.legs, "+
				"                probe_join(K, F, G).context.body(fst(w)), "+
				"                probe_join(K, F, G).context.body(snd(w))), "+
				"        λj:num. "+
				"            COND(j < probe_join(K, F, G).context.legs, "+
				"                probe_join(K, F, G).context.site(j), "+
				"                probe_join(K, F, G).context.site(j - probe_join(K, F, G).context.legs)))",
			Derive(func(b *Argument) {
				S1, shearF := b.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeShear.Read(onF), "S₁")
				S2, shearG := b.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeShear.Read(onG), "S₂")
				fParts := b.Conjuncts(
					shearF,
					"F's sites lie in the plane",
					"F's shear")
				gParts := b.Conjuncts(
					shearG,
					"G's sites lie in the plane",
					"G's shear")
				pairParts := b.Have(
					"the parts of a pair of the join's assignments are pairs of F's and of G's",
					Statement{
						Binders: "∀w:prod(num → num, num → num).",
						Hypotheses: []string{
							"w ∈ «pairs»",
						},
						Conclusion: "«joinFirst»(fst(w)) ∈ cone_assignments(F.context) ∧ " +
							"«joinFirst»(snd(w)) ∈ cone_assignments(F.context) ∧ " +
							"«joinSecond»(fst(w)) ∈ cone_assignments(G.context) ∧ " +
							"«joinSecond»(snd(w)) ∈ cone_assignments(G.context)",
					},
					By(into))
				sheared := b.Have(
					"the join's shear body is F's and G's shear bodies interleaved",
					"(λw:prod(num → num, num → num). "+
						"    site_juxtapose(field_ring(K), "+
						"        probe_join(K, F, G).context.legs, "+
						"        probe_join(K, F, G).context.body(fst(w)), "+
						"        probe_join(K, F, G).context.body(probe_add(probe_join(K, F, G), snd(w), fst(w))))) = "+
						"(λw:prod(num → num, num → num). "+
						"    site_juxtapose(field_ring(K), "+
						"        F.context.legs + G.context.legs, "+
						"        site_juxtapose(field_ring(K), "+
						"            F.context.legs, "+
						"            F.context.body(«joinFirst»(fst(w))), "+
						"            G.context.body(«joinSecond»(fst(w)))), "+
						"        site_juxtapose(field_ring(K), "+
						"            F.context.legs, "+
						"            F.context.body(probe_add(F, «joinFirst»(snd(w)), «joinFirst»(fst(w)))), "+
						"            G.context.body(probe_add(G, «joinSecond»(snd(w)), «joinSecond»(fst(w)))))))",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("w")
						c.Show(
							"the body at the sum, read at the parts",
							By(data.legs, data.body, data.sum))
					}))
				paired := b.Have(
					"and the pair's body is F's and G's pair bodies interleaved",
					"(λw:prod(num → num, num → num). "+
						"    site_juxtapose(field_ring(K), "+
						"        probe_join(K, F, G).context.legs, "+
						"        probe_join(K, F, G).context.body(fst(w)), "+
						"        probe_join(K, F, G).context.body(snd(w)))) = "+
						"(λw:prod(num → num, num → num). "+
						"    site_juxtapose(field_ring(K), "+
						"        F.context.legs + G.context.legs, "+
						"        site_juxtapose(field_ring(K), "+
						"            F.context.legs, "+
						"            F.context.body(«joinFirst»(fst(w))), "+
						"            G.context.body(«joinSecond»(fst(w)))), "+
						"        site_juxtapose(field_ring(K), "+
						"            F.context.legs, "+
						"            F.context.body(«joinFirst»(snd(w))), "+
						"            G.context.body(«joinSecond»(snd(w))))))",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("w")
						c.Show(
							"the bodies at the parts",
							By(data.legs, data.body))
					}))
				twice := b.Have(
					"the legs of the join twice over are F's and G's twice over",
					"(λj:num. "+
						"    COND(j < probe_join(K, F, G).context.legs, "+
						"        probe_join(K, F, G).context.site(j), "+
						"        probe_join(K, F, G).context.site(j - probe_join(K, F, G).context.legs))) = "+
						"(λj:num. "+
						"    COND(j < F.context.legs + G.context.legs, "+
						"        «sites»(j), "+
						"        «sites»(j - (F.context.legs + G.context.legs))))",
					Derive(func(c *Argument) {
						c.Do(Funext())
						c.FixAs[Nat]("j")
						c.Show(
							"the join's legs and sites",
							By(data.legs, data.site))
					}))
				T, lifted := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(
						isField,
						oneIntegral,
						cone_probe.ProbeContextOn.Read(onF),
						cone_probe.ProbeContextOn.Read(onG),
						addF,
						addG,
						fParts[0],
						fParts[1],
						gParts[0],
						gParts[1],
						pairParts,
						At(
							cone_restriction.ContextShearRestriction,
							K, ν,
							S1,
							S2,
							b.TermAs[ConeContext[A]]("F.context"),
							b.TermAs[ConeContext[A]]("G.context"),
							b.TermAs[Set[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]("«pairs»"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]](
								"λz d:(num → num). probe_add(F, z, d)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]](
								"λz d:(num → num). probe_add(G, z, d)"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λw:prod(num → num, num → num). «joinFirst»(fst(w))"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λw:prod(num → num, num → num). «joinFirst»(snd(w))"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λw:prod(num → num, num → num). «joinSecond»(fst(w))"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λw:prod(num → num, num → num). «joinSecond»(snd(w))"))),
					"T")
				b.Take(T)
				b.Show(
					"F's and G's shears interleaved are the join's shear",
					By(lifted, sheared, paired, twice))
			}))
		arity := a.Have(
			"the join has a port",
			"0 < probe_join(K, F, G).context.arity",
			ByArith(data.arity, cone_probe.ProbeHasPort.Read(onF)))
		port := a.Have(
			"its port has the group X",
			"probe_join(K, F, G).group(0) = X",
			By(data.groups, cone_probe.ProbeHasPort.Read(onF), cone_probe.ProbePortGroup.Read(onF)))
		sector := a.Have(
			"and the sector I",
			"probe_join(K, F, G).context.sector(0) = I",
			By(data.portSector, cone_probe.ProbePortSector.Read(onF)))
		onJoin := a.Have(
			"so the join is a probe on X with the port sector I",
			"probe_on(K, ν, X, I, probe_join(K, F, G))",
			By(cone_probe.ProbeOn, context, arity, port, sector, groups, shift, sign, shear))
		seedsF := a.Have(
			"F's seeds are a context",
			"cone_context_on(K, ν, probe_seeds(F))",
			By(onF, cone_probe.ProbeSeedsContext))
		seedsG := a.Have(
			"and so are G's",
			"cone_context_on(K, ν, probe_seeds(G))",
			By(onG, cone_probe.ProbeSeedsContext))
		joinSeeds := a.Have(
			"the join's seeds are the product of F's and G's",
			"probe_seeds(probe_join(K, F, G)) = cone_product(K, probe_seeds(F), probe_seeds(G))",
			By(cone_probe.ProbeHasPort.Read(onF), samePort, ProbeJoinSeeds))
		a.Show(
			"and its seed value is the sum of theirs",
			By(
				Normalized,
				onJoin,
				joinSeeds,
				cone_probe.ProbeSeedValueDef,
				GroupPremises(
					functional,
					seedsF,
					seedsG,
					At(
						cone_product.ConeValueProduct,
						K,
						ν,
						p,
						a.TermAs[ConeContext[A]]("probe_seeds(F)"),
						a.TermAs[ConeContext[A]]("probe_seeds(G)")))))
	}),
})}

// ProbeCapacityValuation — capacity at a floor is a valuation, as length is: the capacities of the
// join and the meet of two probes on one group and port sector sum to their two capacities. Join and
// meet are probes on that group and sector (ProbeJoinOn, ProbeMeetLattice), so each of the four
// capacities is a length less the length of one tap, and the lengths of join and meet sum to the
// two lengths (ProbeMeetLattice).
var ProbeCapacityValuation = probeCapacityValuationThm{family.Add(registry.ProofEntry{
	Name: "ProbeCapacityValuation",
	Key:  "prop_ff5fe6d61f3c9a0a",
	Reading: "Capacity at a floor is a valuation on the probes on one group and port sector: " +
		"what the join of two probes reads beyond the first is what the second reads beyond the meet.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
		},
		Conclusion: "probe_capacity(K, p, probe_join(K, F, G), a) + " +
			"probe_capacity(K, p, probe_meet(K, F, G), a) = " +
			"probe_capacity(K, p, F, a) + probe_capacity(K, p, G, a)",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F, G *Expr[ConeProbe[A]],
		a *Arrow[Nat, Real],
		functional, probeF, probeG Fact,
	) {
		aboveTap := arg.Have(
			"on X and I the capacity at a is the length above the tap at a",
			Statement{
				Binders:    "∀H:cone_probe(A).",
				Hypotheses: []string{"probe_on(K, ν, X, I, H)"},
				Conclusion: "probe_capacity(K, p, H, a) = " +
					"probe_length(K, p, H) - probe_length(K, p, probe_tap(K, X, I, a))",
			},
			Derive(func(b *Argument) {
				b.FixAs[ConeProbe[A]]("H")
				probeH := b.Assume()
				b.Show(
					"the tap of the capacity is on the group and port sector of the probe",
					By(probeH, ProbeCapacityDef, cone_probe.ProbeOn))
			}))
		join := arg.Have(
			"the join is a probe on X and I",
			"probe_on(K, ν, X, I, probe_join(K, F, G))",
			By(functional, probeF, probeG, ProbeJoinOn))
		meet := arg.Have(
			"so is the meet, and the lengths of join and meet sum to the two lengths",
			"probe_on(K, ν, X, I, probe_meet(K, F, G)) ∧ "+
				"probe_length(K, p, probe_join(K, F, G)) + probe_length(K, p, probe_meet(K, F, G)) = "+
				"probe_length(K, p, F) + probe_length(K, p, G)",
			By(functional, probeF, probeG, ProbeMeetLattice))
		joinFG := arg.TermAs[ConeProbe[A]]("probe_join(K, F, G)")
		meetFG := arg.TermAs[ConeProbe[A]]("probe_meet(K, F, G)")
		arg.Show(
			"the four capacities are the four lengths less the length of one tap",
			ByArith(
				aboveTap.At(joinFG),
				aboveTap.At(meetFG),
				aboveTap.At(F),
				aboveTap.At(G),
				probeF,
				probeG,
				join,
				meet))
	}),
})}
