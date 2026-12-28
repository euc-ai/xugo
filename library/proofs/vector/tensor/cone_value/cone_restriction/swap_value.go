// swap_value.go — a context's terms truncated at a lower level, grouped at their sites, restrict
// simultaneously to those truncated at any higher level.
//
// Exchanging two blocks of legs of a context, each leg keeping its site, keeps its cone value.
//
// Exchanging two blocks of legs of a context that stand after a third, each leg keeping its site,
// keeps its cone value.

package cone_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTruncationCut — the terms of a context truncated at a level, each grouped at its sites, are a
// simultaneous integral restriction of the terms truncated at any higher level: at every level a
// grouped truncated term is a tensor on the sites of the legs, so on S, and all of them carry one
// format, the context having one; and the lower truncation is the higher one cut down to its own
// labels, which the grouping keeps, so the restriction only drops labels.
var ConeTruncationCut = coneTruncationCutThm{family.Add(registry.ProofEntry{
	Name: "ConeTruncationCut",
	Key:  "prop_671d59b0e5834ab7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀S:set(num → real). ∀n m:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, C)",
			"finite(S)",
			"image(C.site, {j:num | j < C.legs}) ⊆ S",
			"n ≤ m",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    cone_assignments(C), " +
			"    λx:(num → num). site_group(field_ring(K), «truncated»(n, x), C.site), " +
			"    λx:(num → num). site_group(field_ring(K), «truncated»(m, x), C.site))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		C *Expr[ConeContext[A]],
		context Fact,
		S *Expr[Set[Fun[Nat, Real]]],
		finiteS, sites Fact,
		n, m *Expr[Nat],
		lower Fact,
	) {
		onS := a.Have(
			"at every level the grouped truncated terms are tensors on the sites of the legs, so on S",
			Statement{
				Binders:    "∀k:num. ∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)"},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    S, " +
					"    site_group(field_ring(K), «truncated»(k, x), C.site))",
			},
			By(
				finiteS,
				sites,
				context,
				cone_context.ConeTruncateOnLegs,
				index_placement.GroupOn.Read(field.RingOn.Read(isField)),
				site_tensor.OnMono))
		format := a.Have(
			"at every level the grouped truncated terms carry one format",
			Statement{
				Binders:    "∀k:num. ∀x y:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)", "y ∈ cone_assignments(C)"},
				Conclusion: "site_group(field_ring(K), «truncated»(k, x), C.site).labels = " +
					"site_group(field_ring(K), «truncated»(k, y), C.site).labels",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				both := b.Assume()
				b.Show(
					"truncating and grouping read the labels of the body, one for all assignments",
					Simp(
						Fwd(tensor_family.SiteTruncateDef),
						Fwd(index_placement.SiteGroupDef),
						Fwd(site_tensor.SiteLabelsDef)),
					By(both, cone_context.ConeOneFormat.Read(context).At(x, y)))
			}))
		cut := a.Have(
			"at each assignment the lower truncation, grouped, is the higher one cut down to its labels",
			"∀x:(num → num). "+
				"    site_cut(site_group(field_ring(K), «truncated»(n, x), C.site), "+
				"        site_group(field_ring(K), «truncated»(m, x), C.site))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				ring := b.TermAs[RingOps[A]]("field_ring(K)")
				b.Show(
					"the lower truncation is the higher one cut to its labels, and grouping at the sites keeps a cut",
					By(
						lower,
						At(
							index_placement.GroupCut,
							ring,
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(n, x)"),
							b.TermAs[SiteTensor[A, Nat]]("«truncated»(m, x)"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site")),
						tensor_family.SiteTruncateCut.At(ring, n, m, b.TermAs[SiteTensor[A, Nat]]("C.body(x)"))))
			}))
		a.Show(
			"so the lower truncations restrict to the higher ones, dropping labels only",
			By(
				isField,
				oneIntegral,
				cut,
				format,
				onS,
				simultaneous_restriction.SimultaneousRestrictionSublabelsFamily))
	}),
})}

// ConeSwapValue — two contexts C and D on the same variables whose bodies are, at each assignment x,
// the bodies of contexts P and Q at f(x) and g(x) side by side, P's legs first in C and Q's first in
// D, each leg at its own site: they have one cone value. At every level the truncated bodies are
// the truncated blocks side by side, a context's body having its infinite legs among its legs
// (SiteTruncateJuxtapose), so grouped at their sites they restrict to each other
// (GroupJuxtaposeSwap), on the sites of C's legs, which hold those of D's; contexts whose terms
// restrict to each other at every positive level have one cone value (ConeMutualRestrictionValue).
var ConeSwapValue = coneSwapValueThm{family.Add(registry.ProofEntry{
	Name: "ConeSwapValue",
	Key:  "prop_17738d05e5687db6",
	Reading: "It exchanges two whole blocks of legs, P's and Q's, each leg keeping its " +
		"site, and no other reordering: a block left in place beside the two is outside the " +
		"statement (ConeSwapAfterValue is the statement with a block left in place before " +
		"the two). The bodies are compared at the assignments of C only, which D shares.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D P Q:cone_context(A). " +
			"∀f g:((num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_context_on(K, ν, P)",
			"cone_context_on(K, ν, Q)",
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
			"C.legs = P.legs + Q.legs",
			"D.legs = Q.legs + P.legs",
			"∀j:num. C.site(j) = COND(j < P.legs, P.site(j), Q.site(j - P.legs))",
			"∀j:num. D.site(j) = COND(j < Q.legs, Q.site(j), P.site(j - Q.legs))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    f(x) ∈ cone_assignments(P) ∧ " +
				"    g(x) ∈ cone_assignments(Q) ∧ " +
				"    C.body(x) = site_juxtapose(field_ring(K), P.legs, P.body(f(x)), Q.body(g(x))) ∧ " +
				"    D.body(x) = site_juxtapose(field_ring(K), Q.legs, Q.body(g(x)), P.body(f(x)))",
		},
		Conclusion: "cone_value(K, p, D) = cone_value(K, p, C)",
		Abbrev: Abbrev{
			// The sites of C's legs, the finite set of the plane the restrictions are read on.
			{Name: "legSites", Text: "image(C.site, {j:num | j < C.legs})"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// At every level the truncated bodies of D and of C, grouped at their sites, restrict to each
		// other.
		levelSwap := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D P Q:cone_context(A). " +
				"∀f g:((num → num) → num → num). " +
				"∀E:set(num → num). " +
				"∀S:set(num → real). " +
				"∀N:num.",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"cone_context_on(K, ν, P)",
				"cone_context_on(K, ν, Q)",
				"finite(S)",
				"image(P.site, {j:num | j < P.legs}) ⊆ S",
				"image(Q.site, {j:num | j < Q.legs}) ⊆ S",
				"∀j:num. C.site(j) = COND(j < P.legs, P.site(j), Q.site(j - P.legs))",
				"∀j:num. D.site(j) = COND(j < Q.legs, Q.site(j), P.site(j - Q.legs))",
				"∀x:(num → num). " +
					"    x ∈ E ⇒ " +
					"    f(x) ∈ cone_assignments(P) ∧ " +
					"    g(x) ∈ cone_assignments(Q) ∧ " +
					"    C.body(x) = site_juxtapose(field_ring(K), P.legs, P.body(f(x)), Q.body(g(x))) ∧ " +
					"    D.body(x) = site_juxtapose(field_ring(K), Q.legs, Q.body(g(x)), P.body(f(x)))",
			},
			Conclusion: "mutual_simultaneous_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    E, " +
				"    λx:(num → num). " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), N, D.body(x)), D.site), " +
				"    λx:(num → num). site_group(field_ring(K), «truncated»(N, x), C.site))",
			Abbrev: Abbrev{
				// The two blocks truncated at N, as families over the assignments.
				{Name: "blockP", Text: "λx:(num → num). site_truncate(field_ring(K), N, P.body(f(x)))"},
				{Name: "blockQ", Text: "λx:(num → num). site_truncate(field_ring(K), N, Q.body(g(x)))"},
				// The sites of the legs with P's block first, and with Q's block first.
				{Name: "sitesPQ", Text: "λj:num. COND(j < P.legs, P.site(j), Q.site(j - P.legs))"},
				{Name: "sitesQP", Text: "λj:num. COND(j < Q.legs, Q.site(j), P.site(j - Q.legs))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			C, D, P, Q *Expr[ConeContext[A]],
			f, g *Arrow2[Fun[Nat, Nat], Nat, Nat],
			E *Expr[Set[Fun[Nat, Nat]]],
			S *Expr[Set[Fun[Nat, Real]]],
			N *Expr[Nat],
			contextP, contextQ, finiteS, sitesP, sitesQ, sitesC, sitesD, bodies Fact,
		) {
			truncatedBodies := a.Have(
				"at the level N the truncated bodies are the truncated blocks side by side",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ E"},
					Conclusion: "«truncated»(N, x) = " +
						"site_juxtapose(field_ring(K), P.legs, «blockP»(x), «blockQ»(x)) ∧ " +
						"site_truncate(field_ring(K), N, D.body(x)) = " +
						"site_juxtapose(field_ring(K), Q.legs, «blockQ»(x), «blockP»(x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inE := b.Assume()
					inField := b.Have(
						"the blocks' coefficients lie in K",
						"∀y:(num → num → num). P.body(f(x)).coeff(y) ∈ K.carrier ∧ Q.body(g(x)).coeff(y) ∈ K.carrier",
						By(isField, inE, bodies.At(x), contextP, contextQ, cone_context.ConeCoeffInField))
					infinite := b.Have(
						"each block has its infinite legs among its own legs, a context's body having them there",
						"(∀j:num. ¬finite(P.body(f(x)).labels(j)) ⇒ j < P.legs) ∧ "+
							"(∀j:num. ¬finite(Q.body(g(x)).labels(j)) ⇒ j < Q.legs)",
						By(
							inE,
							bodies.At(x),
							cone_context.ConeInfiniteLegs.Read(contextP),
							cone_context.ConeInfiniteLegs.Read(contextQ)))
					bodyP := b.TermAs[SiteTensor[A, Nat]]("P.body(f(x))")
					bodyQ := b.TermAs[SiteTensor[A, Nat]]("Q.body(g(x))")
					b.Show(
						"so truncating commutes with setting the blocks side by side",
						By(
							isField,
							infinite,
							inField,
							inE,
							bodies.At(x),
							tensor_family.SiteTruncateJuxtapose.At(K, b.TermAs[Nat]("P.legs"), N, bodyP, bodyQ),
							tensor_family.SiteTruncateJuxtapose.At(K, b.TermAs[Nat]("Q.legs"), N, bodyQ, bodyP)))
				}))
			onLegs := a.Have(
				"each truncated block is a tensor on its legs",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ E"},
					Conclusion: "site_tensor_on(field_ring(K), {j:num | j < P.legs}, «blockP»(x)) ∧ " +
						"site_tensor_on(field_ring(K), {j:num | j < Q.legs}, «blockQ»(x))",
				},
				By(bodies, contextP, contextQ, cone_context.ConeTruncateOnLegs))
			formats := a.Have(
				"and carries one format, its block having one",
				Statement{
					Binders:    "∀x y:(num → num).",
					Hypotheses: []string{"x ∈ E", "y ∈ E"},
					Conclusion: "«blockP»(x).labels = «blockP»(y).labels ∧ «blockQ»(x).labels = «blockQ»(y).labels",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					both := b.Assume()
					b.Show(
						"a truncation reads the labels of the block it truncates",
						By(
							both,
							bodies.At(x),
							bodies.At(y),
							cone_context.ConeOneFormat.Read(contextP).At(
								b.TermAs[Fun[Nat, Nat]]("f(x)"), b.TermAs[Fun[Nat, Nat]]("f(y)")),
							cone_context.ConeOneFormat.Read(contextQ).At(
								b.TermAs[Fun[Nat, Nat]]("g(x)"), b.TermAs[Fun[Nat, Nat]]("g(y)")),
							tensor_family.SiteTruncateLegLabels))
				}))
			swapped := a.Have(
				"so the truncated blocks set in the two orders, grouped at their sites, restrict to each other",
				"mutual_simultaneous_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    E, "+
					"    λx:(num → num). "+
					"        site_group(field_ring(K), "+
					"            site_juxtapose(field_ring(K), Q.legs, «blockQ»(x), «blockP»(x)), "+
					"            «sitesQP»), "+
					"    λx:(num → num). "+
					"        site_group(field_ring(K), "+
					"            site_juxtapose(field_ring(K), P.legs, «blockP»(x), «blockQ»(x)), "+
					"            «sitesPQ»))",
				By(
					isField,
					oneIntegral,
					finiteS,
					sitesP,
					sitesQ,
					onLegs,
					formats,
					At(
						simultaneous_restriction.GroupJuxtaposeSwap,
						K,
						ν,
						S,
						E,
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«blockP»"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«blockQ»"),
						a.TermAs[Fun2[Nat, Nat, Real]]("P.site"),
						a.TermAs[Fun2[Nat, Nat, Real]]("Q.site"),
						a.TermAs[Nat]("P.legs"),
						a.TermAs[Nat]("Q.legs"))))
			siteMaps := a.Have(
				"C places its legs by P's sites then Q's, and D by Q's then P's",
				"C.site = «sitesPQ» ∧ D.site = «sitesQP»",
				By(sitesC, sitesD))
			agree := a.Have(
				"on E the grouped truncations of D and C are those grouped juxtapositions",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ E"},
					Conclusion: "site_group(field_ring(K), site_truncate(field_ring(K), N, D.body(x)), D.site) = " +
						"site_group(field_ring(K), " +
						"    site_juxtapose(field_ring(K), Q.legs, «blockQ»(x), «blockP»(x)), " +
						"    «sitesQP») ∧ " +
						"site_group(field_ring(K), «truncated»(N, x), C.site) = " +
						"site_group(field_ring(K), " +
						"    site_juxtapose(field_ring(K), P.legs, «blockP»(x), «blockQ»(x)), " +
						"    «sitesPQ»)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inE := b.Assume()
					b.Show(
						"by the truncated bodies at x and the sites",
						By(inE, truncatedBodies.At(x), siteMaps))
				}))
			bothWays := a.Conjuncts(
				a.Unfolded(swapped, simultaneous_restriction.MutualSimultaneousRestrictionDef),
				"Q's block first restricts to P's block first",
				"and P's block first to Q's block first")
			dToC, cToD := bothWays[0], bothWays[1]
			a.Show(
				"so the grouped truncations of D and of C restrict to each other",
				Unfold(simultaneous_restriction.MutualSimultaneousRestrictionDef),
				SplitConj(
					Case(
						"D's to C's",
						By(agree, dToC, simultaneous_restriction.SimultaneousRestrictionOnIndexSet)),
					Case(
						"and C's to D's",
						By(agree, cToD, simultaneous_restriction.SimultaneousRestrictionOnIndexSet))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, D, P, Q *Expr[ConeContext[A]],
			f, g *Arrow2[Fun[Nat, Nat], Nat, Nat],
			functional, contextC, contextD, contextP, contextQ, arity, variables, legsC, legsD, sitesC, sitesD, bodies Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			oneIntegral := a.Have(
				"one is integral, ν being the logarithm of an absolute value",
				"ν(K.one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
			legSites := a.TermAs[Set[Fun[Nat, Real]]]("«legSites»")
			finiteS := a.Have(
				"C has finitely many legs, so finitely many sites",
				"finite(«legSites»)",
				By(finite_set.FiniteImage, num_segment.FiniteBelowStrict))
			planeS := a.Have(
				"and they stand in the plane",
				"«legSites» ⊆ vec_plane",
				BySets(cone_context.ConeLegsInPlane.Read(contextC)))
			blocks := a.Have(
				"C's legs below P.legs are P's, and its leg P.legs + j is Q's leg j",
				"∀j:num. "+
					"    (j < P.legs ⇒ j < C.legs ∧ C.site(j) = P.site(j)) ∧ "+
					"    (j < Q.legs ⇒ P.legs + j < C.legs ∧ C.site(P.legs + j) = Q.site(j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"read C's sites at j and at P.legs + j",
						ByArith(sitesC.At(j), sitesC.At(b.TermAs[Nat]("P.legs + j")), legsC))
				}))
			blockSites := a.Have(
				"so P's and Q's legs stand at sites of C's legs",
				"image(P.site, {j:num | j < P.legs}) ⊆ «legSites» ∧ "+
					"image(Q.site, {j:num | j < Q.legs}) ⊆ «legSites»",
				BySets(blocks))
			swappedLegs := a.Have(
				"each leg of D is a leg of C, by the block it lies in",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < D.legs"},
					Conclusion: "(j < Q.legs ∧ P.legs + j < C.legs ∧ D.site(j) = C.site(P.legs + j)) ∨ " +
						"(¬(j < Q.legs) ∧ j - Q.legs < C.legs ∧ D.site(j) = C.site(j - Q.legs))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					within := b.Assume()
					b.Cases(b.TermAs[Bool]("j < Q.legs"))
					b.When(
						"a leg of Q's block is the leg P.legs + j of C",
						func(c *Argument, inQ Fact) {
							c.Show(
								"D reads Q's site there",
								By(Normalized, inQ, sitesD.At(j), blocks.At(j)))
						})
					b.Otherwise(
						"a leg of P's block is the leg j - Q.legs of C",
						func(c *Argument, inP Fact) {
							below := c.Have(
								"it is the leg j - Q.legs of P",
								"j - Q.legs < P.legs",
								ByArith(inP, within, legsD))
							c.Show(
								"D reads P's site there",
								By(Normalized, inP, below, sitesD.At(j), blocks.At(c.TermAs[Nat]("j - Q.legs"))))
						})
				}))
			swappedSites := a.Have(
				"so D's legs stand at sites of C's legs",
				"image(D.site, {j:num | j < D.legs}) ⊆ «legSites»",
				BySets(swappedLegs))
			assignmentsC := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
			mutual := a.Have(
				"at every positive level the grouped truncations of D and of C restrict to each other",
				Statement{
					Binders:    "∀N:num.",
					Hypotheses: []string{"0 < N"},
					Conclusion: "mutual_simultaneous_restriction(K, " +
						"    ν, " +
						"    «legSites», " +
						"    cone_assignments(C), " +
						"    «termD»(N), " +
						"    «termC»(N))",
				},
				Derive(func(b *Argument) {
					level := b.FixAs[Nat]("N")
					b.Assume()
					b.Show(
						"D's blocks are C's exchanged",
						By(
							isField,
							oneIntegral,
							contextP,
							contextQ,
							finiteS,
							blockSites,
							sitesC,
							sitesD,
							bodies,
							At(levelSwap, K, ν, C, D, P, Q, f, g, assignmentsC, legSites, level)))
				}))
			a.Show(
				"so the two contexts have one cone value",
				By(
					functional,
					contextC,
					contextD,
					arity,
					variables,
					finiteS,
					planeS,
					set_order.SubsetRefl,
					swappedSites,
					mutual,
					At(ConeMutualRestrictionValue, K, ν, p, C, D, legSites)))
		})
	}),
})}

// ConeSwapAfterValue — two contexts C and D on the same variables whose bodies are, at each
// assignment x of C, the blocks O(x), P(x) and Q(x) side by side, O's legs first and then P's before
// Q's in C and Q's before P's in D, each leg at its own site: they have one cone value. Each block
// has its infinite legs among its own legs, its truncation at the level zero lying on them; so at
// every level the truncated bodies are O's truncation beside the two other blocks truncated
// (SiteTruncateJuxtapose), regrouped as O and then the pair (SiteJuxtaposeAssoc), and grouped at
// their sites they restrict to each other (GroupJuxtaposeSwapAfter), on the sites of C's legs, which
// hold those of D's; contexts whose terms restrict to each other at every positive level have one
// cone value (ConeMutualRestrictionValue).
var ConeSwapAfterValue = coneSwapAfterValueThm{family.Add(registry.ProofEntry{
	Name: "ConeSwapAfterValue",
	Key:  "prop_223668bba9a8cae3",
	Reading: "Two contexts on the same variables whose bodies are, at each assignment, three blocks " +
		"of legs side by side, the first block in front and the two others in the one order and in the " +
		"other, each leg at its own site, have one cone value. The blocks are families of tensors with " +
		"their coefficients in K, their truncations on their legs and one format for all assignments.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀O P Q:((num → num) → site_tensor(A, num)). " +
			"∀s v w:(num → num → real). " +
			"∀l m n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
			"C.legs = l + m + n",
			"D.legs = l + n + m",
			"∀j:num. C.site(j) = COND(j < l + m, COND(j < l, s(j), v(j - l)), w(j - (l + m)))",
			"∀j:num. D.site(j) = COND(j < l + n, COND(j < l, s(j), w(j - l)), v(j - (l + n)))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    C.body(x) = " +
				"    site_juxtapose(field_ring(K), l + m, site_juxtapose(field_ring(K), l, O(x), P(x)), Q(x)) ∧ " +
				"    D.body(x) = " +
				"    site_juxtapose(field_ring(K), l + n, site_juxtapose(field_ring(K), l, O(x), Q(x)), P(x))",
			"∀x:(num → num). ∀y:(num → num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    O(x).coeff(y) ∈ K.carrier ∧ P(x).coeff(y) ∈ K.carrier ∧ Q(x).coeff(y) ∈ K.carrier",
			"∀x:(num → num). ∀N:num. " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    site_tensor_on(field_ring(K), {j:num | j < l}, site_truncate(field_ring(K), N, O(x))) ∧ " +
				"    site_tensor_on(field_ring(K), {j:num | j < m}, site_truncate(field_ring(K), N, P(x))) ∧ " +
				"    site_tensor_on(field_ring(K), {j:num | j < n}, site_truncate(field_ring(K), N, Q(x)))",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ " +
				"    O(x).labels = O(y).labels ∧ P(x).labels = P(y).labels ∧ Q(x).labels = Q(y).labels",
		},
		Conclusion: "cone_value(K, p, D) = cone_value(K, p, C)",
		Abbrev: Abbrev{
			// The sites of C's legs, the finite set of the plane the restrictions are read on.
			{Name: "legSites", Text: "image(C.site, {j:num | j < C.legs})"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A tensor whose truncation at the level zero lies on its legs below m has its infinite legs
		// below m: at the level zero an infinite leg keeps no label, and past m the truncation carries
		// the empty label.
		infiniteBelow := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀m j:num.",
			Hypotheses: []string{
				"site_tensor_on(R, {i:num | i < m}, site_truncate(R, 0, T))",
				"¬finite(T.labels(j))",
			},
			Conclusion: "j < m",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[SiteTensor[A, Nat]],
			m, j *Expr[Nat],
			onLegs, infinite Fact,
		) {
			emptied := a.Have(
				"at the level zero the infinite leg j keeps no label, no number lying below zero",
				"site_truncate(R, 0, T).labels(j) = ∅",
				Simp(Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
				BySets(infinite, nat_order.LessThanZeroClause))
			a.Show(
				"while past m the truncation carries the empty label, so j is below m",
				BySets(emptied, a.Unfolded(onLegs, site_tensor.SiteTensorOnDef)))
		})
		// At every level the truncated bodies of D and of C, grouped at their sites, restrict to each
		// other.
		levelSwap := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C D:cone_context(A). " +
				"∀O P Q:((num → num) → site_tensor(A, num)). " +
				"∀s v w:(num → num → real). " +
				"∀l m n:num. " +
				"∀E:set(num → num). " +
				"∀S:set(num → real). " +
				"∀N:num.",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"finite(S)",
				"image(s, {j:num | j < l}) ⊆ S",
				"image(v, {j:num | j < m}) ⊆ S",
				"image(w, {j:num | j < n}) ⊆ S",
				"∀j:num. C.site(j) = COND(j < l + m, COND(j < l, s(j), v(j - l)), w(j - (l + m)))",
				"∀j:num. D.site(j) = COND(j < l + n, COND(j < l, s(j), w(j - l)), v(j - (l + n)))",
				"∀x:(num → num). " +
					"    x ∈ E ⇒ " +
					"    C.body(x) = " +
					"    site_juxtapose(field_ring(K), l + m, site_juxtapose(field_ring(K), l, O(x), P(x)), Q(x)) ∧ " +
					"    D.body(x) = " +
					"    site_juxtapose(field_ring(K), l + n, site_juxtapose(field_ring(K), l, O(x), Q(x)), P(x))",
				"∀x:(num → num). ∀y:(num → num → num). " +
					"    x ∈ E ⇒ O(x).coeff(y) ∈ K.carrier ∧ P(x).coeff(y) ∈ K.carrier ∧ Q(x).coeff(y) ∈ K.carrier",
				"∀x:(num → num). " +
					"    x ∈ E ⇒ " +
					"    site_tensor_on(field_ring(K), {j:num | j < l}, «cutO»(x)) ∧ " +
					"    site_tensor_on(field_ring(K), {j:num | j < m}, «cutP»(x)) ∧ " +
					"    site_tensor_on(field_ring(K), {j:num | j < n}, «cutQ»(x))",
				"∀x y:(num → num). " +
					"    x ∈ E ∧ y ∈ E ⇒ " +
					"    O(x).labels = O(y).labels ∧ P(x).labels = P(y).labels ∧ Q(x).labels = Q(y).labels",
				"∀x:(num → num). " +
					"    x ∈ E ⇒ " +
					"    (∀j:num. ¬finite(O(x).labels(j)) ⇒ j < l) ∧ " +
					"    (∀j:num. ¬finite(P(x).labels(j)) ⇒ j < m) ∧ " +
					"    (∀j:num. ¬finite(Q(x).labels(j)) ⇒ j < n)",
			},
			Conclusion: "mutual_simultaneous_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    E, " +
				"    λx:(num → num). " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), N, D.body(x)), D.site), " +
				"    λx:(num → num). " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), N, C.body(x)), C.site))",
			Abbrev: Abbrev{
				// The three blocks truncated at N, as families over the assignments.
				{Name: "cutO", Text: "λx:(num → num). site_truncate(field_ring(K), N, O(x))"},
				{Name: "cutP", Text: "λx:(num → num). site_truncate(field_ring(K), N, P(x))"},
				{Name: "cutQ", Text: "λx:(num → num). site_truncate(field_ring(K), N, Q(x))"},
				// The sites of the legs with O's first and then P's before Q's, or Q's before P's.
				{Name: "sitesPQ", Text: "λj:num. COND(j < l, s(j), COND(j - l < m, v(j - l), w(j - l - m)))"},
				{Name: "sitesQP", Text: "λj:num. COND(j < l, s(j), COND(j - l < n, w(j - l), v(j - l - n)))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			C, D *Expr[ConeContext[A]],
			O, P, Q *Arrow[Fun[Nat, Nat], SiteTensor[A, Nat]],
			s, v, w *Arrow2[Nat, Nat, Real],
			l, m, n *Expr[Nat],
			E *Expr[Set[Fun[Nat, Nat]]],
			S *Expr[Set[Fun[Nat, Real]]],
			N *Expr[Nat],
			finiteS, sitesS, sitesV, sitesW, sitesC, sitesD, bodies, inField, onLegs, formats, infinite Fact,
		) {
			ring := field.RingOn.Read(isField)
			pairsInField := a.Have(
				"the last two blocks side by side, in either order, have their coefficients in K",
				Statement{
					Binders:    "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{"x ∈ E"},
					Conclusion: "site_juxtapose(field_ring(K), m, P(x), Q(x)).coeff(y) ∈ K.carrier ∧ " +
						"site_juxtapose(field_ring(K), n, Q(x), P(x)).coeff(y) ∈ K.carrier",
				},
				Derive(func(b *Argument) {
					b.Fix("x")
					b.Fix("y")
					inE := b.Assume()
					b.Show(
						"each is a product of two members of K",
						Simp(Fwd(tensor_family.SiteJuxtaposeDef), Fwd(site_tensor.SiteCoeffDef)),
						By(inE, inField, comm_ring.MulIn.Read(ring)))
				}))
			truncatedBodies := a.Have(
				"at the level N each truncated body is O's truncation and then the pair after it, truncated",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ E"},
					Conclusion: "site_truncate(field_ring(K), N, C.body(x)) = " +
						"site_juxtapose(field_ring(K), " +
						"    l, " +
						"    «cutO»(x), " +
						"    site_juxtapose(field_ring(K), m, «cutP»(x), «cutQ»(x))) ∧ " +
						"site_truncate(field_ring(K), N, D.body(x)) = " +
						"site_juxtapose(field_ring(K), " +
						"    l, " +
						"    «cutO»(x), " +
						"    site_juxtapose(field_ring(K), n, «cutQ»(x), «cutP»(x)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inE := b.Assume()
					blockO := b.TermAs[SiteTensor[A, Nat]]("O(x)")
					blockP := b.TermAs[SiteTensor[A, Nat]]("P(x)")
					blockQ := b.TermAs[SiteTensor[A, Nat]]("Q(x)")
					b.Show(
						"regroup O beside the pair, then truncate block by block, each block's infinite legs among its own",
						By(
							isField,
							inE,
							infinite.At(x),
							bodies.At(x),
							inField,
							pairsInField,
							tensor_family.SiteJuxtaposeAssoc.Read(ring).At(l, m, blockO, blockP, blockQ),
							tensor_family.SiteJuxtaposeAssoc.Read(ring).At(l, n, blockO, blockQ, blockP),
							tensor_family.SiteTruncateJuxtapose.At(
								K,
								l,
								N,
								blockO,
								b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), m, P(x), Q(x))")),
							tensor_family.SiteTruncateJuxtapose.At(K, m, N, blockP, blockQ),
							tensor_family.SiteTruncateJuxtapose.At(
								K,
								l,
								N,
								blockO,
								b.TermAs[SiteTensor[A, Nat]]("site_juxtapose(field_ring(K), n, Q(x), P(x))")),
							tensor_family.SiteTruncateJuxtapose.At(K, n, N, blockQ, blockP)))
				}))
			sitesRegrouped := a.Have(
				"C places its legs by s, then v, then w, and D by s, then w, then v",
				"∀j:num. "+
					"    C.site(j) = COND(j < l, s(j), COND(j - l < m, v(j - l), w(j - l - m))) ∧ "+
					"    D.site(j) = COND(j < l, s(j), COND(j - l < n, w(j - l), v(j - l - n)))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j < l"))
					b.When(
						"a leg below l is one of O's legs on both sides",
						func(c *Argument, below Fact) {
							c.Show(
								"both read s there",
								ByArith(below, sitesC.At(j), sitesD.At(j)))
						})
					b.Otherwise(
						"a leg from l on is a leg of the pair, j - l in it",
						func(c *Argument, notBelow Fact) {
							c.Show(
								"read below l + m or l + n as j - l below m or n",
								ByArith(notBelow, sitesC.At(j), sitesD.At(j)))
						})
				}))
			siteMaps := a.Have(
				"so C's sites are «sitesPQ» and D's are «sitesQP»",
				"C.site = «sitesPQ» ∧ D.site = «sitesQP»",
				By(sitesRegrouped))
			cutFormats := a.Have(
				"each truncated block carries one format, its block having one",
				Statement{
					Binders:    "∀x y:(num → num).",
					Hypotheses: []string{"x ∈ E", "y ∈ E"},
					Conclusion: "«cutO»(x).labels = «cutO»(y).labels ∧ " +
						"«cutP»(x).labels = «cutP»(y).labels ∧ " +
						"«cutQ»(x).labels = «cutQ»(y).labels",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					both := b.Assume()
					b.Show(
						"a truncation reads the labels of the block it truncates",
						By(both, formats.At(x, y), tensor_family.SiteTruncateLegLabels))
				}))
			swapped := a.Have(
				"so the truncated blocks, O's first and the pair in the "+
					"two orders, grouped at their sites, restrict to each other",
				"mutual_simultaneous_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    E, "+
					"    λx:(num → num). "+
					"        site_group(field_ring(K), "+
					"            site_juxtapose(field_ring(K), "+
					"                l, "+
					"                «cutO»(x), "+
					"                site_juxtapose(field_ring(K), n, «cutQ»(x), «cutP»(x))), "+
					"            «sitesQP»), "+
					"    λx:(num → num). "+
					"        site_group(field_ring(K), "+
					"            site_juxtapose(field_ring(K), "+
					"                l, "+
					"                «cutO»(x), "+
					"                site_juxtapose(field_ring(K), m, «cutP»(x), «cutQ»(x))), "+
					"            «sitesPQ»))",
				By(
					isField,
					oneIntegral,
					finiteS,
					sitesS,
					sitesV,
					sitesW,
					onLegs,
					cutFormats,
					At(
						simultaneous_restriction.GroupJuxtaposeSwapAfter,
						K,
						ν,
						S,
						E,
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«cutO»"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«cutP»"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«cutQ»"),
						s,
						v,
						w,
						l,
						m,
						n)))
			agree := a.Have(
				"on E the grouped truncations of D and C are those grouped juxtapositions",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ E"},
					Conclusion: "site_group(field_ring(K), site_truncate(field_ring(K), N, D.body(x)), D.site) = " +
						"site_group(field_ring(K), " +
						"    site_juxtapose(field_ring(K), " +
						"        l, " +
						"        «cutO»(x), " +
						"        site_juxtapose(field_ring(K), n, «cutQ»(x), «cutP»(x))), " +
						"    «sitesQP») ∧ " +
						"site_group(field_ring(K), site_truncate(field_ring(K), N, C.body(x)), C.site) = " +
						"site_group(field_ring(K), " +
						"    site_juxtapose(field_ring(K), " +
						"        l, " +
						"        «cutO»(x), " +
						"        site_juxtapose(field_ring(K), m, «cutP»(x), «cutQ»(x))), " +
						"    «sitesPQ»)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inE := b.Assume()
					b.Show(
						"by the truncated bodies at x and the sites",
						By(inE, truncatedBodies.At(x), siteMaps))
				}))
			bothWays := a.Conjuncts(
				a.Unfolded(swapped, simultaneous_restriction.MutualSimultaneousRestrictionDef),
				"the pair in D's order restricts to the pair in C's",
				"and the pair in C's order to the pair in D's")
			dToC, cToD := bothWays[0], bothWays[1]
			a.Show(
				"so the grouped truncations of D and of C restrict to each other",
				Unfold(simultaneous_restriction.MutualSimultaneousRestrictionDef),
				SplitConj(
					Case(
						"D's to C's",
						By(agree, dToC, simultaneous_restriction.SimultaneousRestrictionOnIndexSet)),
					Case(
						"and C's to D's",
						By(agree, cToD, simultaneous_restriction.SimultaneousRestrictionOnIndexSet))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, D *Expr[ConeContext[A]],
			O, P, Q *Arrow[Fun[Nat, Nat], SiteTensor[A, Nat]],
			s, v, w *Arrow2[Nat, Nat, Real],
			l, m, n *Expr[Nat],
			functional, contextC, contextD, arity, variables, legsC, legsD, sitesC, sitesD, bodies, inField,
			onLegs, formats Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			oneIntegral := a.Have(
				"one is integral, ν being the logarithm of an absolute value",
				"ν(K.one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
			legSites := a.TermAs[Set[Fun[Nat, Real]]]("«legSites»")
			finiteS := a.Have(
				"C has finitely many legs, so finitely many sites",
				"finite(«legSites»)",
				By(finite_set.FiniteImage, num_segment.FiniteBelowStrict))
			planeS := a.Have(
				"and they stand in the plane",
				"«legSites» ⊆ vec_plane",
				BySets(cone_context.ConeLegsInPlane.Read(contextC)))
			blocks := a.Have(
				"C's leg j below l stands at s(j), its leg l + j at v(j) and its leg l + m + j at w(j)",
				"∀j:num. "+
					"    (j < l ⇒ j < C.legs ∧ C.site(j) = s(j)) ∧ "+
					"    (j < m ⇒ l + j < C.legs ∧ C.site(l + j) = v(j)) ∧ "+
					"    (j < n ⇒ l + m + j < C.legs ∧ C.site(l + m + j) = w(j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"read C's sites at j, at l + j and at l + m + j",
						ByArith(
							sitesC.At(j),
							sitesC.At(b.TermAs[Nat]("l + j")),
							sitesC.At(b.TermAs[Nat]("l + m + j")),
							legsC))
				}))
			blockSites := a.Have(
				"so the three blocks' legs stand at sites of C's legs",
				"image(s, {j:num | j < l}) ⊆ «legSites» ∧ "+
					"image(v, {j:num | j < m}) ⊆ «legSites» ∧ "+
					"image(w, {j:num | j < n}) ⊆ «legSites»",
				BySets(blocks))
			swappedLegs := a.Have(
				"each leg of D stands at a site of C's legs, by the block it lies in",
				"∀j:num. j < D.legs ⇒ D.site(j) ∈ «legSites»",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					within := b.Assume()
					b.Cases(b.TermAs[Bool]("j < l"))
					b.When(
						"a leg below l is one of O's",
						func(c *Argument, inO Fact) {
							atS := c.Have(
								"D reads s there",
								"D.site(j) = s(j)",
								ByArith(inO, sitesD.At(j)))
							c.Show(
								"a site of O's legs",
								BySets(atS, inO, blockSites))
						})
					b.Otherwise(
						"a leg from l on is one of Q's or one of P's",
						func(c *Argument, pastO Fact) {
							c.Cases(c.TermAs[Bool]("j < l + n"))
							c.When(
								"below l + n it is Q's leg j - l",
								func(d *Argument, inQ Fact) {
									atW := d.Have(
										"D reads w at j - l, below n",
										"D.site(j) = w(j - l) ∧ j - l < n",
										ByArith(pastO, inQ, sitesD.At(j)))
									d.Show(
										"a site of Q's legs",
										BySets(atW, blockSites))
								})
							c.Otherwise(
								"from l + n on it is P's leg j - (l + n)",
								func(d *Argument, inP Fact) {
									atV := d.Have(
										"D reads v at j - (l + n), below m",
										"D.site(j) = v(j - (l + n)) ∧ j - (l + n) < m",
										ByArith(inP, within, sitesD.At(j), legsD))
									d.Show(
										"a site of P's legs",
										BySets(atV, blockSites))
								})
						})
				}))
			swappedSites := a.Have(
				"so D's legs stand at sites of C's legs",
				"image(D.site, {j:num | j < D.legs}) ⊆ «legSites»",
				BySets(swappedLegs))
			blocksWithin := a.Have(
				"each block has its infinite legs among its own "+
					"legs, its truncation at the level zero lying on them",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(C)"},
					Conclusion: "(∀j:num. ¬finite(O(x).labels(j)) ⇒ j < l) ∧ " +
						"(∀j:num. ¬finite(P(x).labels(j)) ⇒ j < m) ∧ " +
						"(∀j:num. ¬finite(Q(x).labels(j)) ⇒ j < n)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inC := b.Assume()
					ring := b.TermAs[RingOps[A]]("field_ring(K)")
					zero := b.TermAs[Nat]("0")
					b.Show(
						"by the truncations at the level zero",
						By(
							inC,
							onLegs.At(x, zero),
							At(infiniteBelow, ring, b.TermAs[SiteTensor[A, Nat]]("O(x)"), l),
							At(infiniteBelow, ring, b.TermAs[SiteTensor[A, Nat]]("P(x)"), m),
							At(infiniteBelow, ring, b.TermAs[SiteTensor[A, Nat]]("Q(x)"), n)))
				}))
			assignmentsC := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
			mutual := a.Have(
				"at every positive level the grouped truncations of D and of C restrict to each other",
				Statement{
					Binders:    "∀N:num.",
					Hypotheses: []string{"0 < N"},
					Conclusion: "mutual_simultaneous_restriction(K, " +
						"    ν, " +
						"    «legSites», " +
						"    cone_assignments(C), " +
						"    «termD»(N), " +
						"    «termC»(N))",
				},
				Derive(func(b *Argument) {
					level := b.FixAs[Nat]("N")
					b.Assume()
					b.Show(
						"D's last two blocks are C's exchanged",
						By(
							isField,
							oneIntegral,
							finiteS,
							blockSites,
							sitesC,
							sitesD,
							bodies,
							inField,
							onLegs,
							formats,
							blocksWithin,
							At(levelSwap, K, ν, C, D, O, P, Q, s, v, w, l, m, n, assignmentsC, legSites, level)))
				}))
			a.Show(
				"so the two contexts have one cone value",
				By(
					functional,
					contextC,
					contextD,
					arity,
					variables,
					finiteS,
					planeS,
					set_order.SubsetRefl,
					swappedSites,
					mutual,
					At(ConeMutualRestrictionValue, K, ν, p, C, D, legSites)))
		})
	}),
})}

// ConeSwapReadings exchanges two blocks of legs following a common
// prefix. All three blocks may read the same variables. Each context
// supplies the coefficients, truncations and fixed labels of its block.
var ConeSwapReadings = coneSwapReadingsThm{family.Add(registry.ProofEntry{
	Name: "ConeSwapReadings",
	Key:  "prop_acc2b53bed15b04e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D Q B R:cone_context(A). " +
			"∀u v r:((num → num) → num → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_context_on(K, ν, Q)",
			"cone_context_on(K, ν, B)",
			"cone_context_on(K, ν, R)",
			"R.arity = B.arity",
			"∀i:num. i < B.arity ⇒ R.alphabet(i) = B.alphabet(i) ∧ R.sector(i) = B.sector(i)",
			"B.legs = C.legs + D.legs + Q.legs ∧ " +
				"(∀j:num. " +
				"    B.site(j) = " +
				"    COND(j < C.legs + D.legs, " +
				"        COND(j < C.legs, C.site(j), D.site(j - C.legs)), " +
				"        Q.site(j - (C.legs + D.legs)))) ∧ " +
				"R.legs = C.legs + Q.legs + D.legs ∧ " +
				"(∀j:num. " +
				"    R.site(j) = " +
				"    COND(j < C.legs + Q.legs, " +
				"        COND(j < C.legs, C.site(j), Q.site(j - C.legs)), " +
				"        D.site(j - (C.legs + Q.legs))))",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(B) ⇒ " +
				"    u(x) ∈ cone_assignments(C) ∧ " +
				"    v(x) ∈ cone_assignments(D) ∧ " +
				"    r(x) ∈ cone_assignments(Q) ∧ " +
				"    (B.body(x) = " +
				"        site_juxtapose(field_ring(K), " +
				"            C.legs + D.legs, " +
				"            site_juxtapose(field_ring(K), C.legs, C.body(u(x)), D.body(v(x))), " +
				"            Q.body(r(x))) ∧ " +
				"        R.body(x) = " +
				"        site_juxtapose(field_ring(K), " +
				"            C.legs + Q.legs, " +
				"            site_juxtapose(field_ring(K), C.legs, C.body(u(x)), Q.body(r(x))), " +
				"            D.body(v(x))))",
		},
		Conclusion: "cone_value(K, p, R) = cone_value(K, p, B)",
	}, func(a *Argument,
		K *Expr[FieldOps[A]], ν *Arrow[A, Real], p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D, Q, B, R *Expr[ConeContext[A]], u, v, r *Arrow2[Fun[Nat, Nat], Nat, Nat],
		functional, validC, validD, validQ, validB, validR, arity, variables, sites, inputs Fact,
	) {
		field := a.Have(
			"the functional uses a valuation on K",
			"field_on(K)",
			By(tensor_functional.TensorFunctionalValuation.Read(functional), ultrametric_log_abs.LogAbsField))
		tensors := a.Have(
			"the three tensor families meet the hypotheses for the exchange",
			"(∀x:(num → num). ∀y:(num → num → num). "+
				"    x ∈ cone_assignments(B) ⇒ "+
				"    C.body(u(x)).coeff(y) ∈ K.carrier ∧ "+
				"    D.body(v(x)).coeff(y) ∈ K.carrier ∧ "+
				"    Q.body(r(x)).coeff(y) ∈ K.carrier) ∧ "+
				"(∀x:(num → num). ∀N:num. "+
				"    x ∈ cone_assignments(B) ⇒ "+
				"    site_tensor_on(field_ring(K), "+
				"        {j:num | j < C.legs}, "+
				"        site_truncate(field_ring(K), N, C.body(u(x)))) ∧ "+
				"    site_tensor_on(field_ring(K), "+
				"        {j:num | j < D.legs}, "+
				"        site_truncate(field_ring(K), N, D.body(v(x)))) ∧ "+
				"    site_tensor_on(field_ring(K), "+
				"        {j:num | j < Q.legs}, "+
				"        site_truncate(field_ring(K), N, Q.body(r(x))))) ∧ "+
				"(∀x y:(num → num). "+
				"    x ∈ cone_assignments(B) ∧ y ∈ cone_assignments(B) ⇒ "+
				"    C.body(u(x)).labels = C.body(u(y)).labels ∧ "+
				"    D.body(v(x)).labels = D.body(v(y)).labels ∧ "+
				"    Q.body(r(x)).labels = Q.body(r(y)).labels)",
			SplitConjAll(
				Case(
					"coefficients of the three bodies belong to K",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
						admissible := b.Assume()
						b.Show(
							"each context supplies field coefficients",
							By(
								field,
								inputs.At(x),
								admissible,
								validC,
								validD,
								validQ,
								cone_context.ConeCoeffInField.At(K, ν, C, b.TermAs[Fun[Nat, Nat]]("u(x)"), y),
								cone_context.ConeCoeffInField.At(K, ν, D, b.TermAs[Fun[Nat, Nat]]("v(x)"), y),
								cone_context.ConeCoeffInField.At(K, ν, Q, b.TermAs[Fun[Nat, Nat]]("r(x)"), y)))
					})),
				Case(
					"truncations of the three bodies are tensors on their own legs",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						N := b.FixAs[Nat]("N")
						admissible := b.Assume()
						b.Show(
							"truncate on the legs of each context",
							By(
								inputs.At(x),
								admissible,
								validC,
								validD,
								validQ,
								cone_context.ConeTruncateOnLegs.At(K, ν, C, N, b.TermAs[Fun[Nat, Nat]]("u(x)")),
								cone_context.ConeTruncateOnLegs.At(K, ν, D, N, b.TermAs[Fun[Nat, Nat]]("v(x)")),
								cone_context.ConeTruncateOnLegs.At(K, ν, Q, N, b.TermAs[Fun[Nat, Nat]]("r(x)"))))
					})),
				Case(
					"each of the three label families is independent of the assignment",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						admissible := b.Assume()
						b.Show(
							"compare the two inputs separately in each context",
							By(
								inputs.At(y),
								inputs.At(x),
								admissible,
								cone_context.ConeOneFormat.Read(validC).At(
									b.TermAs[Fun[Nat, Nat]]("u(x)"), b.TermAs[Fun[Nat, Nat]]("u(y)")),
								cone_context.ConeOneFormat.Read(validD).At(
									b.TermAs[Fun[Nat, Nat]]("v(x)"), b.TermAs[Fun[Nat, Nat]]("v(y)")),
								cone_context.ConeOneFormat.Read(validQ).At(
									b.TermAs[Fun[Nat, Nat]]("r(x)"), b.TermAs[Fun[Nat, Nat]]("r(y)"))))
					}))))
		a.Show(
			"exchange the blocks read from D and Q after the block read from C",
			By(
				inputs,
				variables,
				tensors,
				sites,
				functional,
				validB,
				validR,
				arity,
				ConeSwapAfterValue.At(
					K,
					ν,
					p,
					B,
					R,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). C.body(u(x))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). D.body(v(x))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). Q.body(r(x))"),
					a.TermAs[Fun2[Nat, Nat, Real]]("C.site"),
					a.TermAs[Fun2[Nat, Nat, Real]]("D.site"),
					a.TermAs[Fun2[Nat, Nat, Real]]("Q.site"),
					a.TermAs[Nat]("C.legs"),
					a.TermAs[Nat]("D.legs"),
					a.TermAs[Nat]("Q.legs"))))
	}),
})}
