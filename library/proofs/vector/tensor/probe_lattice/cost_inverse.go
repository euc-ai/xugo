// cost_inverse.go — a probe costs the same at an argument and at its inverse.

package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeCostInverse — the cost of a probe at the inverse of an argument is its cost at the argument:
// the context with the inverse of g attached and its fresh seeds inverted keeps that context's cone
// value, a change of variables inside each seed's block (ProbeSeedInverse), and its body is the body
// attached at g with the probe read at the opposite of the probe part; the probe's sign carries its
// body to its body at the opposite assignment through truncations, and back, the sign being its own
// inverse, and the attached bodies follow (cone_probe.ProbeAttachRestriction); so the two contexts restrict to
// each other and have one cone value (ConeValueRestriction), and the cone value of the context and the
// seed value cancel in the costs.
var ProbeCostInverse = probeCostInverseThm{family.Add(registry.ProofEntry{
	Name:    "ProbeCostInverse",
	Key:     "prop_c8a136090c0b84a9",
	Reading: "A probe costs the same at an argument and at its inverse.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, g)",
		},
		Conclusion: "probe_cost(K, p, C, F, λx:(num → num). X.inv(g(x))) = probe_cost(K, p, C, F, g)",
		Abbrev: Abbrev{
			{Name: "attach", Text: "probe_attach(K, C, F, g)"},
			{Name: "probe assignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, g(«old»(x)), x(C.arity + i - 1))"},
			// The attached body with the probe read along γ at the probe part.
			{Name: "read", Text: "λγ:((num → num) → num → num). λx:(num → num). " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs, " +
				"        C.body(«old»(x)), " +
				"        F.context.body(γ(«probe assignment»(x))))"},
			// The probe read at the inverse of g on the port and at the inverse of the copy of each seed.
			{Name: "seeds", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, " +
				"        X.inv(g(«old»(x))), " +
				"        COND(i < F.context.arity, F.group(i).inv(x(C.arity + i - 1)), 0))"},
			// The context with the inverse of g attached, its seeds inverted.
			{Name: "inverted", Text: "cone_context_of(C.arity + (F.context.arity - 1), " +
				"    λi:num. COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1)), " +
				"    λi:num. COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1)), " +
				"    C.legs + F.context.legs, " +
				"    λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs)), " +
				"    λx:(num → num). " +
				"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), F.context.body(«seeds»(x))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The sign is an involution of the probe's assignments, so the probe's body and its body at the
		// opposite assignment restrict to each other, and so do the attached bodies read along them.
		signLifts := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀g:((num → num) → num).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, g)",
			},
			Conclusion: "(∃T₁:set(num → real). " +
				"    T₁ ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        T₁, " +
				"        cone_assignments(«attach»), " +
				"        λx:(num → num). «read»(λz:(num → num). probe_neg(F, z), x), " +
				"        «attach».site, " +
				"        λx:(num → num). «read»(λz:(num → num). z, x), " +
				"        «attach».site)) ∧ " +
				"(∃T₂:set(num → real). " +
				"    T₂ ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        T₂, " +
				"        cone_assignments(«attach»), " +
				"        λx:(num → num). «read»(λz:(num → num). z, x), " +
				"        «attach».site, " +
				"        λx:(num → num). «read»(λz:(num → num). probe_neg(F, z), x), " +
				"        «attach».site))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			context, probe, argument Fact,
		) {
			S, sign := a.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeSign.Read(probe), "S")
			signed := a.Conjuncts(
				sign,
				"S lies in the plane",
				"the sign is a symmetry of the probe's context on S")
			restricts := a.Unfolded(signed[1], cone_restriction.ConeSymmetryDef)
			opposite := a.Have(
				"the opposite of an assignment is an assignment",
				Statement{
					Binders: "∀z:(num → num).",
					Hypotheses: []string{
						"z ∈ cone_assignments(F.context)",
					},
					Conclusion: "probe_neg(F, z) ∈ cone_assignments(F.context) ∧ z ∈ cone_assignments(F.context)",
				},
				Derive(func(b *Argument) {
					z := b.FixAs[Fun[Nat, Nat]]("z")
					zIn := b.Assume()
					b.Show(
						"the opposite in each variable's group",
						By(probe, zIn, At(cone_probe.ProbeAssignmentGroup, K, ν, X, I, F, z, z)))
				}))
			twice := a.Have(
				"the opposite of the opposite of an assignment is the assignment",
				"∀z:(num → num). z ∈ cone_assignments(F.context) ⇒ probe_neg(F, probe_neg(F, z)) = z",
				Derive(func(b *Argument) {
					z := b.FixAs[Fun[Nat, Nat]]("z")
					zIn := b.Assume()
					b.Show(
						"inverting twice in each variable's group",
						By(probe, zIn, At(cone_probe.ProbeAssignmentGroup, K, ν, X, I, F, z, z)))
				}))
			assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(F.context)")
			sites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("F.context.site")
			reread := a.Have(
				"read along the sign, the probe's body at the opposite "+
					"of the opposite restricts to its body at the opposite",
				"truncation_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    cone_assignments(F.context), "+
					"    λz:(num → num). F.context.body(probe_neg(F, probe_neg(F, z))), "+
					"    F.context.site, "+
					"    λz:(num → num). F.context.body(probe_neg(F, z)), "+
					"    F.context.site)",
				By(
					restricts,
					opposite,
					At(
						truncation_restriction.TruncationRestrictionReindex,
						K,
						ν,
						S,
						assignments,
						assignments,
						a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_neg(F, z)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(probe_neg(F, z))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(z)"),
						sites,
						sites)))
			back := a.Have(
				"so the probe's body also restricts from its body at the opposite assignment",
				"truncation_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    cone_assignments(F.context), "+
					"    λz:(num → num). F.context.body(z), "+
					"    F.context.site, "+
					"    λz:(num → num). F.context.body(probe_neg(F, z)), "+
					"    F.context.site)",
				By(
					reread,
					twice,
					At(
						truncation_restriction.TruncationRestrictionOnIndexSet,
						K,
						ν,
						S,
						assignments,
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
							"λz:(num → num). F.context.body(probe_neg(F, probe_neg(F, z)))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(probe_neg(F, z))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(z)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(probe_neg(F, z))"),
						sites,
						sites)))
			reversed := a.Have(
				"the identity and the sign map the probe's assignments into themselves",
				Statement{
					Binders: "∀z:(num → num).",
					Hypotheses: []string{
						"z ∈ cone_assignments(F.context)",
					},
					Conclusion: "z ∈ cone_assignments(F.context) ∧ probe_neg(F, z) ∈ cone_assignments(F.context)",
				},
				By(opposite))
			negation := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_neg(F, z)")
			identity := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). z")
			toward := a.Have(
				"the sign lifts to the attached context on sites T₁ in the plane",
				"∃T₁:set(num → real). "+
					"    T₁ ⊆ vec_plane ∧ "+
					"    truncation_restriction(K, "+
					"        ν, "+
					"        T₁, "+
					"        cone_assignments(«attach»), "+
					"        λx:(num → num). «read»(λz:(num → num). probe_neg(F, z), x), "+
					"        «attach».site, "+
					"        λx:(num → num). «read»(λz:(num → num). z, x), "+
					"        «attach».site)",
				By(
					context,
					probe,
					argument,
					opposite,
					signed[0],
					restricts,
					valuation,
					At(cone_probe.ProbeAttachRestriction, K, ν, X, I, C, F, g, negation, identity, S)))
			backward := a.Have(
				"and back, on sites T₂ in the plane",
				"∃T₂:set(num → real). "+
					"    T₂ ⊆ vec_plane ∧ "+
					"    truncation_restriction(K, "+
					"        ν, "+
					"        T₂, "+
					"        cone_assignments(«attach»), "+
					"        λx:(num → num). «read»(λz:(num → num). z, x), "+
					"        «attach».site, "+
					"        λx:(num → num). «read»(λz:(num → num). probe_neg(F, z), x), "+
					"        «attach».site)",
				By(
					context,
					probe,
					argument,
					reversed,
					signed[0],
					back,
					valuation,
					At(cone_probe.ProbeAttachRestriction, K, ν, X, I, C, F, g, identity, negation, S)))
			a.Show(
				"the sign lifts to the attached context both ways",
				By(toward, backward))
		})
		// The inverted context has the sites and the assignments of the attached one, and its body is the
		// attached body with the probe read at the opposite assignment.
		invertedBody := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀g:((num → num) → num).",
			Hypotheses: []string{
				"probe_on(K, ν, X, I, F)",
			},
			Conclusion: "(∀x:(num → num). «inverted».body(x) = «read»(λz:(num → num). probe_neg(F, z), x)) ∧ " +
				"«inverted».site = «attach».site ∧ " +
				"cone_assignments(«inverted») = cone_assignments(«attach») ∧ " +
				"(∀x:(num → num). «attach».body(x) = «read»(λz:(num → num). z, x))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			probe Fact,
		) {
			signedBody := a.Have(
				"the inverted body is the attached body with the probe read at the opposite assignment",
				"∀x:(num → num). «inverted».body(x) = «read»(λz:(num → num). probe_neg(F, z), x)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					reading := b.Have(
						"the opposite of the probe part reads the inverse of g on the port and of each copy on its seed",
						"probe_neg(F, «probe assignment»(x)) = «seeds»(x)",
						Simp(Fwd(cone_probe.ProbeNegDef)),
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Cases(c.TermAs[Bool]("i = 0"))
							c.When(
								"at the port, the inverse in X of g at the old part",
								func(d *Argument, port Fact) {
									d.Show(
										"the port is a variable and its group is X",
										By(port, cone_probe.ProbeHasPort.Read(probe), cone_probe.ProbePortGroup.Read(probe)))
								})
							c.Otherwise(
								"at a seed, the inverse of its copy",
								func(d *Argument, seed Fact) {
									d.Show(
										"the same reading",
										By(seed))
								})
						}))
					b.Show(
						"so the two bodies are one juxtaposition",
						By(reading))
				}))
			sameData := a.Have(
				"the inverted context has the sites and the assignments of the attached one",
				"«inverted».site = «attach».site ∧ cone_assignments(«inverted») = cone_assignments(«attach»)",
				Simp(
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(cone_context.ConeSiteDef)),
				Basic())
			attachedBody := a.Have(
				"whose body is the attached body read along the identity",
				"∀x:(num → num). «attach».body(x) = «read»(λz:(num → num). z, x)",
				By(cone_probe.AttachClauses(a, cone_probe.ProbeAttachData.At(K, C, F, g)).Body))
			a.Show(
				"the inverted context read beside the attached one",
				By(signedBody, sameData, attachedBody))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			g *Arrow[Fun[Nat, Nat], Nat],
			functional, context, probe, argument Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			sign := a.Conjuncts(
				GroupPremises(valuation, context, probe, argument, At(signLifts, K, ν, X, I, C, F, g)),
				"the sign lifts to the attached context on sites in the plane",
				"and back")
			T1, toward := a.UnpackAs[Set[Fun[Nat, Real]]](sign[0], "T₁")
			T2, backward := a.UnpackAs[Set[Fun[Nat, Real]]](sign[1], "T₂")
			towardParts := a.Conjuncts(
				toward,
				"T₁ lies in the plane",
				"the attached body with the probe at the opposite assignment restricts from the attached body")
			backwardParts := a.Conjuncts(
				backward,
				"T₂ lies in the plane",
				"and the attached body from it")
			groupX := a.Have(
				"X is a group, the port's",
				"group_on(X)",
				By(
					Normalized,
					cone_probe.ProbeHasPort.Read(probe),
					cone_probe.ProbePortGroup.Read(probe),
					cone_probe.ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0")),
					abelian_group.GroupOn.At(X)))
			inverse := a.Have(
				"the inverse of g is an argument of the probe too",
				"probe_argument(C, X, I, λx:(num → num). X.inv(g(x)))",
				Derive(func(b *Argument) {
					values := b.Conjuncts(
						b.Unfolded(argument, cone_probe.ProbeArgumentDef),
						"g has the type I",
						"g takes its values in X")
					typed := b.Have(
						"the inverse of g has the type of g",
						"cone_type(C, I, λx:(num → num). X.inv(g(x)))",
						By(values[0], cone_context.ConeTypeDef))
					valued := b.Have(
						"and takes its values in X",
						"∀x:(num → num). x ∈ cone_assignments(C) ⇒ X.inv(g(x)) ∈ X.carrier",
						By(values[1], group.InvIn.Read(groupX)))
					b.Show(
						"so it is an argument",
						Simp(Fwd(cone_probe.ProbeArgumentDef)),
						By(typed, valued))
				}))
			inverted := a.Conjuncts(
				GroupPremises(
					functional,
					context,
					probe,
					inverse,
					At(
						ProbeSeedInverse,
						K,
						ν,
						p,
						X,
						I,
						C,
						F,
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). X.inv(g(x))"))),
				"the inverted context is a context",
				"of the cone value of the context with the inverse of g attached")
			attached := a.Have(
				"the attached context is a context, an extension of C",
				"cone_context_on(K, ν, «attach»)",
				By(
					valuation,
					context,
					argument,
					probe,
					cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, F, g),
					cone_context.ConeExtensionContext.At(
						K,
						ν,
						C,
						a.TermAs[ConeContext[A]]("«attach»"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
			beside := GroupPremises(probe, At(invertedBody, K, ν, X, I, C, F, g))
			d := cone_probe.AttachClauses(a, cone_probe.ProbeAttachData.At(K, C, F, g))
			variables := a.Have(
				"and the variables, alphabets and sectors",
				"«inverted».arity = «attach».arity ∧ "+
					"(∀i:num. "+
					"    i < «attach».arity ⇒ "+
					"    «inverted».alphabet(i) = «attach».alphabet(i) ∧ "+
					"    «inverted».sector(i) = «attach».sector(i)) ∧ "+
					"«attach».arity = «inverted».arity ∧ "+
					"(∀i:num. "+
					"    i < «inverted».arity ⇒ "+
					"    «attach».alphabet(i) = «inverted».alphabet(i) ∧ «attach».sector(i) = «inverted».sector(i))",
				By(d.Arity, d.Alphabet, d.Sector))
			towardInverted := a.Have(
				"so the inverted body restricts from the attached body",
				"truncation_restriction(K, "+
					"    ν, "+
					"    T₁, "+
					"    cone_assignments(«attach»), "+
					"    λx:(num → num). «inverted».body(x), "+
					"    «inverted».site, "+
					"    λx:(num → num). «attach».body(x), "+
					"    «attach».site)",
				By(towardParts[1], beside))
			fromInverted := a.Have(
				"and the attached body from the inverted body",
				"truncation_restriction(K, "+
					"    ν, "+
					"    T₂, "+
					"    cone_assignments(«inverted»), "+
					"    λx:(num → num). «attach».body(x), "+
					"    «attach».site, "+
					"    λx:(num → num). «inverted».body(x), "+
					"    «inverted».site)",
				By(backwardParts[1], beside))
			attach := a.TermAs[ConeContext[A]]("«attach»")
			invertedContext := a.TermAs[ConeContext[A]]("«inverted»")
			below := a.Have(
				"the inverted context has at most the cone value of the attached one",
				"cone_value(K, p, «inverted») ≤ cone_value(K, p, «attach»)",
				By(
					functional,
					attached,
					inverted[0],
					variables,
					towardParts[0],
					towardInverted,
					cone_restriction.ConeValueRestriction.At(K, ν, p, attach, invertedContext, T1)))
			above := a.Have(
				"and at least",
				"cone_value(K, p, «attach») ≤ cone_value(K, p, «inverted»)",
				By(
					functional,
					inverted[0],
					attached,
					variables,
					backwardParts[0],
					fromInverted,
					cone_restriction.ConeValueRestriction.At(K, ν, p, invertedContext, attach, T2)))
			a.Show(
				"so the attached contexts at g and its inverse have one cone value, and the costs agree",
				ByArith(
					above,
					below,
					inverted[1],
					cone_probe.ProbeCostDef.At(
						K, p, C, F, a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). X.inv(g(x))")),
					cone_probe.ProbeCostDef.At(K, p, C, F, g)))
		})
	}),
})}
