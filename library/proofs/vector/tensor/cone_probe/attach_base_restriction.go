// attach_base_restriction.go — a restriction between two bases on the same
// variables carries to the contexts with one reading attached: the
// attachments have the same variables, so the same assignments, and the
// attached body at an assignment is the base body at the old part beside the
// probe's body, a common block the restriction passes.

package cone_probe

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeAttachSameVariables — a reading attached to two contexts on the same
// variables gives two contexts on the same variables: each attachment adds
// the seeds of the probe, with their alphabets and sectors, after the
// variables of its base (ProbeAttachData).
var ProbeAttachSameVariables = probeAttachSameVariablesThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachSameVariables",
	Key:  "prop_4fc1576826634d09",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C D:cone_context(A). ∀F:cone_probe(A). ∀f:((num → num) → num).",
		Hypotheses: []string{"cone_same_variables(C, D)"},
		Conclusion: "cone_same_variables(«attachC», «attachD»)",
		Abbrev: Abbrev{
			{Name: "attachC", Text: "probe_attach(K, C, F, f)"},
			{Name: "attachD", Text: "probe_attach(K, D, F, f)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C, D *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		same Fact,
	) {
		shared := a.Conjuncts(
			a.Unfolded(same, cone_context.ConeSameVariablesDef),
			"D has the arity of C",
			"and, at each variable of C, the alphabet and the sector of C")
		arity, variables := shared[0], shared[1]
		dataC := AttachClauses(a, ProbeAttachData.At(K, C, F, f))
		dataD := AttachClauses(a, a.Simplified(ProbeAttachData.At(K, D, F, f), Fwd(arity)))
		sameArity := a.Have(
			"so the two attachments have one arity",
			"«attachD».arity = «attachC».arity",
			By(arity, dataC.Arity, dataD.Arity))
		sameVariables := a.Have(
			"and the same alphabets and sectors below it: D's and C's "+
				"below the arity of C, the probe's seeds' from there on",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < «attachC».arity"},
				Conclusion: "«attachD».alphabet(i) = «attachC».alphabet(i) ∧ " +
					"«attachD».sector(i) = «attachC».sector(i)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Assume()
				b.Cases(b.TermAs[Bool]("i < C.arity"))
				b.When(
					"a variable of the bases, where D's alphabet and sector are C's",
					func(c *Argument, below Fact) {
						c.Show(
							"both attachments read the bases there",
							By(
								arity,
								below,
								variables.At(i),
								dataC.Alphabet.At(i),
								dataC.Sector.At(i),
								dataD.Alphabet.At(i),
								dataD.Sector.At(i)))
					})
				b.Otherwise(
					"a seed of the probe, read alike by both attachments",
					func(c *Argument, beyond Fact) {
						c.Show(
							"both attachments read the probe's seed there",
							By(
								arity,
								beyond,
								dataC.Alphabet.At(i),
								dataC.Sector.At(i),
								dataD.Alphabet.At(i),
								dataD.Sector.At(i)))
					})
			}))
		a.Show(
			"so the attachment to D has the variables of the attachment to C",
			Simp(Fwd(cone_context.ConeSameVariablesDef)),
			By(sameArity, sameVariables))
	}),
})}

// ProbeAttachBaseRestriction — the bodies of a context C restrict through
// truncations to those of a context D on the same variables; then, with one
// reading attached to each, the bodies of the attachment to C restrict to
// those of the attachment to D. The attachments have the same variables
// (ProbeAttachSameVariables), so the same assignments
// (ConeAssignmentsSameVariables). At every level the truncated body of an
// attachment is the truncated base body at the old part beside the truncated
// probe body, the infinite legs of the base body lying among the legs of the
// base (ProbeAttachDef, ConeInfiniteLegs, SiteTruncateJuxtapose), and grouped
// at its sites it restricts to and from the product of the two blocks grouped
// at theirs (GroupJuxtaposeProduct); the base restriction, read along the old
// part, and the probe's own cut from a higher level to a lower one
// (ConeTruncationCut), read along the probe assignment, multiply
// (SimultaneousRestrictionProduct). Each level of the attachment to D is cut
// from the next (ConeTruncationCut), which the base serves at some level; the
// base's level is raised to one above the attachment's by the base's own cut,
// and the sites are the given ones with those of the legs of the two
// attachments (ContextLegSites).
var ProbeAttachBaseRestriction = probeAttachBaseRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachBaseRestriction",
	Key:  "prop_54b8f4823f1521d2",
	Reading: "The restriction is between the bases as families over the assignments of " +
		"C, each with its own legs and sites; the attachments compare over the assignments " +
		"of the attachment to C, which the attachment to D shares. The sites of the " +
		"conclusion are the given ones with the sites of the legs of the two attachments.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C D:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_same_variables(C, D)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"S ⊆ vec_plane",
			"truncation_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    cone_assignments(C), " +
				"    λx:(num → num). D.body(x), " +
				"    D.site, " +
				"    λx:(num → num). C.body(x), " +
				"    C.site)",
		},
		Conclusion: "∃T:set(num → real). " +
			"    T ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        T, " +
			"        cone_assignments(«attachC»), " +
			"        λx:(num → num). «attachD».body(x), " +
			"        «attachD».site, " +
			"        λx:(num → num). «attachC».body(x), " +
			"        «attachC».site)",
		Abbrev: Abbrev{
			// The two attachments, and the sites of the conclusion: the given ones
			// with the sites of the legs of both.
			{Name: "attachC", Text: "probe_attach(K, C, F, f)"},
			{Name: "attachD", Text: "probe_attach(K, D, F, f)"},
			{Name: "legSites", Text: "S ∪ " +
				"image(«attachC».site, {j:num | j < «attachC».legs}) ∪ " +
				"image(«attachD».site, {j:num | j < «attachD».legs})"},
			// The assignment of the probe that an assignment of an attachment reads:
			// the value f of the old part at the port, the fresh letters at the seeds.
			{Name: "probe assignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), x(C.arity + i - 1))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Where the grouped truncated bodies of C at a level M restrict to those of D
		// at a level N at most M, the grouped truncated bodies of the attachment to C
		// at M restrict to those of the attachment to D at N.
		attachedLevel := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C D:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f:((num → num) → num). " +
				"∀T:set(num → real). " +
				"∀N M:num.",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"D.arity = C.arity",
				"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
				"finite(T)",
				"image(C.site, {j:num | j < C.legs}) ⊆ T",
				"image(D.site, {j:num | j < D.legs}) ⊆ T",
				"image(F.context.site, {j:num | j < F.context.legs}) ⊆ T",
				"N ≤ M",
				"simultaneous_restriction(K, " +
					"    ν, " +
					"    T, " +
					"    cone_assignments(C), " +
					"    λy:(num → num). " +
					"        site_group(field_ring(K), site_truncate(field_ring(K), N, D.body(y)), D.site), " +
					"    λy:(num → num). " +
					"        site_group(field_ring(K), site_truncate(field_ring(K), M, C.body(y)), C.site))",
			},
			Conclusion: "simultaneous_restriction(K, " +
				"    ν, " +
				"    T, " +
				"    cone_assignments(«attachC»), " +
				"    «groupedD», " +
				"    «groupedC»)",
			Abbrev: Abbrev{
				// The truncated blocks at an assignment x of the attachment to C: the
				// bodies of D at the level N and of C at the level M, at the old part of
				// x, and the probe's body at its assignment, at both levels.
				{Name: "blockD", Text: "λx:(num → num). site_truncate(field_ring(K), N, D.body(«old»(x)))"},
				{Name: "blockC", Text: "λx:(num → num). site_truncate(field_ring(K), M, C.body(«old»(x)))"},
				{Name: "probeN", Text: "λx:(num → num). " +
					"    site_truncate(field_ring(K), N, F.context.body(«probe assignment»(x)))"},
				{Name: "probeM", Text: "λx:(num → num). " +
					"    site_truncate(field_ring(K), M, F.context.body(«probe assignment»(x)))"},
				// Each block grouped at its own sites, and the products of the base's
				// grouped block with the probe's.
				{Name: "baseD", Text: "λx:(num → num). site_group(field_ring(K), «blockD»(x), D.site)"},
				{Name: "baseC", Text: "λx:(num → num). site_group(field_ring(K), «blockC»(x), C.site)"},
				{Name: "readN", Text: "λx:(num → num). site_group(field_ring(K), «probeN»(x), F.context.site)"},
				{Name: "readM", Text: "λx:(num → num). site_group(field_ring(K), «probeM»(x), F.context.site)"},
				{Name: "pairedD", Text: "λx:(num → num). site_product(field_ring(K), «baseD»(x), «readN»(x))"},
				{Name: "pairedC", Text: "λx:(num → num). site_product(field_ring(K), «baseC»(x), «readM»(x))"},
				// The base's block beside the probe's, grouped at the base's sites and
				// then the probe's.
				{Name: "juxtaposedD", Text: "λx:(num → num). " +
					"    site_group(field_ring(K), " +
					"        site_juxtapose(field_ring(K), D.legs, «blockD»(x), «probeN»(x)), " +
					"        λj:num. COND(j < D.legs, D.site(j), F.context.site(j - D.legs)))"},
				{Name: "juxtaposedC", Text: "λx:(num → num). " +
					"    site_group(field_ring(K), " +
					"        site_juxtapose(field_ring(K), C.legs, «blockC»(x), «probeM»(x)), " +
					"        λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs)))"},
				// The truncated bodies of the attachments, grouped at their sites.
				{Name: "groupedD", Text: "λx:(num → num). " +
					"    site_group(field_ring(K), " +
					"        site_truncate(field_ring(K), N, «attachD».body(x)), " +
					"        «attachD».site)"},
				{Name: "groupedC", Text: "λx:(num → num). " +
					"    site_group(field_ring(K), " +
					"        site_truncate(field_ring(K), M, «attachC».body(x)), " +
					"        «attachC».site)"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C, D *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			T *Expr[Set[Fun[Nat, Real]]],
			N, M *Expr[Nat],
			contextC, contextD, arity, variables, probe, argument, finiteT, sitesC, sitesD, sitesF, levels,
			base Fact,
		) {
			probeContext := ProbeContextOn.Read(probe)
			dataC := AttachClauses(a, ProbeAttachData.At(K, C, F, f))
			dataD := AttachClauses(a, ProbeAttachData.At(K, D, F, f))
			baseAssignments := a.Have(
				"D has the assignments of C, its variables having C's alphabets",
				"cone_assignments(D) = cone_assignments(C)",
				By(arity, variables, At(cone_context.ConeAssignmentsSameVariables, C, D)))
			parts := a.Have(
				"an assignment of the attachment to C reads an assignment of C, one of D, and one of the probe",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attachC»)"},
					Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ " +
						"«old»(x) ∈ cone_assignments(D) ∧ " +
						"«probe assignment»(x) ∈ cone_assignments(F.context)",
				},
				By(probe, argument, baseAssignments, At(ProbeAttachParts, K, ν, X, I, C, F, f)))
			truncatedD := a.Have(
				"at the level N the truncated body of the attachment to D is D's "+
					"truncated body at the old part beside the probe's truncated body",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attachC»)"},
					Conclusion: "site_truncate(field_ring(K), N, «attachD».body(x)) = " +
						"site_juxtapose(field_ring(K), D.legs, «blockD»(x), «probeN»(x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inside := b.Assume()
					reads := b.Conjuncts(
						GroupPremises(inside, parts.At(x)),
						"the old part is an assignment of C",
						"and of D",
						"and the probe assignment one of the probe")
					infiniteLegs := b.Have(
						"the infinite legs of D's body at the old part are among D's legs",
						"∀j:num. ¬finite(D.body(«old»(x)).labels(j)) ⇒ j < D.legs",
						By(reads[1], cone_context.ConeInfiniteLegs.Read(contextD)))
					inK := b.Have(
						"the coefficients of D's block and of the probe's lie in K",
						"∀y:(num → num → num). "+
							"    D.body(«old»(x)).coeff(y) ∈ K.carrier ∧ "+
							"    F.context.body(«probe assignment»(x)).coeff(y) ∈ K.carrier",
						By(isField, contextD, probeContext, reads[1], reads[2], cone_context.ConeCoeffInField))
					b.Show(
						"the attachment's body is D's body at the old part, cut at the "+
							"arity of C, beside the probe's; truncate the two blocks apart",
						Simp(Fwd(ProbeAttachDef)),
						arity.Rw(),
						By(
							isField,
							infiniteLegs,
							inK,
							tensor_family.SiteTruncateJuxtapose.At(
								K,
								b.TermAs[Nat]("D.legs"),
								N,
								b.TermAs[SiteTensor[A, Nat]]("D.body(«old»(x))"),
								b.TermAs[SiteTensor[A, Nat]]("F.context.body(«probe assignment»(x))"))))
				}))
			truncatedC := a.Have(
				"and at the level M the truncated body of the attachment to "+
					"C is C's truncated body at the old part beside the probe's",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attachC»)"},
					Conclusion: "site_truncate(field_ring(K), M, «attachC».body(x)) = " +
						"site_juxtapose(field_ring(K), C.legs, «blockC»(x), «probeM»(x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inside := b.Assume()
					reads := b.Conjuncts(
						GroupPremises(inside, parts.At(x)),
						"the old part is an assignment of C",
						"and of D",
						"and the probe assignment one of the probe")
					infiniteLegs := b.Have(
						"the infinite legs of C's body at the old part are among C's legs",
						"∀j:num. ¬finite(C.body(«old»(x)).labels(j)) ⇒ j < C.legs",
						By(reads[0], cone_context.ConeInfiniteLegs.Read(contextC)))
					inK := b.Have(
						"the coefficients of C's block and of the probe's lie in K",
						"∀y:(num → num → num). "+
							"    C.body(«old»(x)).coeff(y) ∈ K.carrier ∧ "+
							"    F.context.body(«probe assignment»(x)).coeff(y) ∈ K.carrier",
						By(isField, contextC, probeContext, reads[0], reads[2], cone_context.ConeCoeffInField))
					b.Show(
						"the attachment's body is C's body at the old part "+
							"beside the probe's; truncate the two blocks apart",
						Simp(Fwd(ProbeAttachDef)),
						By(
							isField,
							infiniteLegs,
							inK,
							tensor_family.SiteTruncateJuxtapose.At(
								K,
								b.TermAs[Nat]("C.legs"),
								M,
								b.TermAs[SiteTensor[A, Nat]]("C.body(«old»(x))"),
								b.TermAs[SiteTensor[A, Nat]]("F.context.body(«probe assignment»(x))"))))
				}))
			onLegs := a.Have(
				"each truncated block is a tensor on its legs",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attachC»)"},
					Conclusion: "site_tensor_on(field_ring(K), {j:num | j < D.legs}, «blockD»(x)) ∧ " +
						"site_tensor_on(field_ring(K), {j:num | j < F.context.legs}, «probeN»(x)) ∧ " +
						"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «blockC»(x)) ∧ " +
						"site_tensor_on(field_ring(K), {j:num | j < F.context.legs}, «probeM»(x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inside := b.Assume()
					old := b.TermAs[Fun[Nat, Nat]]("«old»(x)")
					read := b.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)")
					probeBody := b.TermAs[ConeContext[A]]("F.context")
					b.Show(
						"by the contexts at the assignments they read",
						By(
							contextC,
							contextD,
							probeContext,
							inside,
							parts.At(x),
							cone_context.ConeTruncateOnLegs.At(K, ν, D, N, old),
							cone_context.ConeTruncateOnLegs.At(K, ν, probeBody, N, read),
							cone_context.ConeTruncateOnLegs.At(K, ν, C, M, old),
							cone_context.ConeTruncateOnLegs.At(K, ν, probeBody, M, read)))
				}))
			formats := a.Have(
				"and each truncated block carries one format for all assignments",
				Statement{
					Binders:    "∀x y:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attachC»)", "y ∈ cone_assignments(«attachC»)"},
					Conclusion: "«blockD»(x).labels = «blockD»(y).labels ∧ " +
						"«probeN»(x).labels = «probeN»(y).labels ∧ " +
						"«blockC»(x).labels = «blockC»(y).labels ∧ " +
						"«probeM»(x).labels = «probeM»(y).labels",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					both := b.Assume()
					oldX := b.TermAs[Fun[Nat, Nat]]("«old»(x)")
					oldY := b.TermAs[Fun[Nat, Nat]]("«old»(y)")
					readX := b.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)")
					readY := b.TermAs[Fun[Nat, Nat]]("«probe assignment»(y)")
					b.Show(
						"the contexts have one format each, which their truncations keep",
						By(
							both,
							parts.At(x),
							parts.At(y),
							cone_context.ConeOneFormat.Read(contextD).At(oldX, oldY),
							cone_context.ConeOneFormat.Read(contextC).At(oldX, oldY),
							cone_context.ConeOneFormat.Read(probeContext).At(readX, readY),
							tensor_family.SiteTruncateLegLabels))
				}))
			siteMaps := a.Have(
				"each attachment places its legs by the base's sites and then the probe's",
				"«attachD».site = (λj:num. COND(j < D.legs, D.site(j), F.context.site(j - D.legs))) ∧ "+
					"«attachC».site = (λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs)))",
				By(dataD.Site, dataC.Site))
			assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«attachC»)")
			blockD := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«blockD»")
			blockC := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«blockC»")
			probeN := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«probeN»")
			probeM := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«probeM»")
			probeSites := a.TermAs[Fun2[Nat, Nat, Real]]("F.context.site")
			groupedD := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«groupedD»")
			groupedC := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«groupedC»")
			juxtaposedD := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«juxtaposedD»")
			juxtaposedC := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«juxtaposedC»")
			pairedD := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«pairedD»")
			pairedC := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«pairedC»")
			baseD := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«baseD»")
			baseC := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«baseC»")
			readN := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«readN»")
			readM := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«readM»")
			mergeD := a.Have(
				"the product of D's truncated block and the probe's, each grouped "+
					"at its sites, restricts to their juxtaposition grouped at its sites",
				"simultaneous_restriction(K, ν, T, cone_assignments(«attachC»), «juxtaposedD», «pairedD»)",
				By(
					isField,
					oneIntegral,
					finiteT,
					sitesD,
					sitesF,
					onLegs,
					formats,
					simultaneous_restriction.GroupJuxtaposeProduct.At(
						K,
						ν,
						T,
						assignments,
						blockD,
						probeN,
						a.TermAs[Fun2[Nat, Nat, Real]]("D.site"),
						probeSites,
						a.TermAs[Nat]("D.legs"),
						a.TermAs[Nat]("F.context.legs")),
					simultaneous_restriction.MutualSimultaneousRestrictionDef.At(
						K, ν, T, assignments, juxtaposedD, pairedD)))
			agreeD := a.Have(
				"and that juxtaposition, grouped, is the grouped truncated body of the attachment to D",
				"∀x:(num → num). x ∈ cone_assignments(«attachC») ⇒ «groupedD»(x) = «juxtaposedD»(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inside := b.Assume()
					b.Show(
						"by the truncated body at x and the sites",
						By(inside, truncatedD.At(x), siteMaps))
				}))
			toD := a.Have(
				"so the paired blocks of D restrict to the grouped truncated bodies of the attachment to D",
				"simultaneous_restriction(K, ν, T, cone_assignments(«attachC»), «groupedD», «pairedD»)",
				By(
					mergeD,
					agreeD,
					simultaneous_restriction.SimultaneousRestrictionOnIndexSet.At(
						K, ν, T, assignments, juxtaposedD, pairedD, groupedD, pairedD)))
			splitC := a.Have(
				"grouped at its sites, the juxtaposition of C's truncated block and "+
					"the probe's restricts to the product of the blocks grouped at theirs",
				"simultaneous_restriction(K, ν, T, cone_assignments(«attachC»), «pairedC», «juxtaposedC»)",
				By(
					isField,
					oneIntegral,
					finiteT,
					sitesC,
					sitesF,
					onLegs,
					formats,
					simultaneous_restriction.GroupJuxtaposeProduct.At(
						K,
						ν,
						T,
						assignments,
						blockC,
						probeM,
						a.TermAs[Fun2[Nat, Nat, Real]]("C.site"),
						probeSites,
						a.TermAs[Nat]("C.legs"),
						a.TermAs[Nat]("F.context.legs")),
					simultaneous_restriction.MutualSimultaneousRestrictionDef.At(
						K, ν, T, assignments, juxtaposedC, pairedC)))
			agreeC := a.Have(
				"and that juxtaposition, grouped, is the grouped truncated body of the attachment to C",
				"∀x:(num → num). x ∈ cone_assignments(«attachC») ⇒ «groupedC»(x) = «juxtaposedC»(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					inside := b.Assume()
					b.Show(
						"by the truncated body at x and the sites",
						By(inside, truncatedC.At(x), siteMaps))
				}))
			fromC := a.Have(
				"so the grouped truncated bodies of the attachment to C restrict to the paired blocks of C",
				"simultaneous_restriction(K, ν, T, cone_assignments(«attachC»), «pairedC», «groupedC»)",
				By(
					splitC,
					agreeC,
					simultaneous_restriction.SimultaneousRestrictionOnIndexSet.At(
						K, ν, T, assignments, pairedC, juxtaposedC, pairedC, groupedC)))
			baseRead := a.Have(
				"the base restriction, read at the old parts of the assignments of the attachment",
				"simultaneous_restriction(K, ν, T, cone_assignments(«attachC»), «baseD», «baseC»)",
				By(
					base,
					parts,
					simultaneous_restriction.SimultaneousRestrictionReindex.At(
						K,
						ν,
						T,
						assignments,
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«old»"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λy:(num → num). site_group(field_ring(K), site_truncate(field_ring(K), N, D.body(y)), D.site)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λy:(num → num). site_group(field_ring(K), site_truncate(field_ring(K), M, C.body(y)), C.site)"))))
			probeCut := a.Have(
				"the probe's grouped truncations at M restrict to those at N",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    cone_assignments(F.context), "+
					"    λz:(num → num). "+
					"        site_group(field_ring(K), "+
					"            site_truncate(field_ring(K), N, F.context.body(z)), "+
					"            F.context.site), "+
					"    λz:(num → num). "+
					"        site_group(field_ring(K), "+
					"            site_truncate(field_ring(K), M, F.context.body(z)), "+
					"            F.context.site))",
				By(
					isField,
					oneIntegral,
					probeContext,
					finiteT,
					sitesF,
					levels,
					cone_restriction.ConeTruncationCut.At(K, ν, a.TermAs[ConeContext[A]]("F.context"), T, N, M)))
			probeRead := a.Have(
				"read at the probe assignments of the assignments of the attachment",
				"simultaneous_restriction(K, ν, T, cone_assignments(«attachC»), «readN», «readM»)",
				By(
					probeCut,
					parts,
					simultaneous_restriction.SimultaneousRestrictionReindex.At(
						K,
						ν,
						T,
						assignments,
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(F.context)"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«probe assignment»"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λz:(num → num). "+
								"    site_group(field_ring(K), "+
								"        site_truncate(field_ring(K), N, F.context.body(z)), "+
								"        F.context.site)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
							"λz:(num → num). "+
								"    site_group(field_ring(K), "+
								"        site_truncate(field_ring(K), M, F.context.body(z)), "+
								"        F.context.site)"))))
			groupedFormats := a.Have(
				"the grouped blocks of C's side carry one format for all assignments",
				Statement{
					Binders:    "∀x y:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attachC»)", "y ∈ cone_assignments(«attachC»)"},
					Conclusion: "«baseC»(x).labels = «baseC»(y).labels ∧ «readM»(x).labels = «readM»(y).labels",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					both := b.Assume()
					b.Show(
						"grouping keeps a format",
						By(both, formats.At(x, y), index_placement.GroupSameLabels))
				}))
			product := a.Have(
				"so the paired blocks of C's side restrict to those of D's side",
				"simultaneous_restriction(K, ν, T, cone_assignments(«attachC»), «pairedD», «pairedC»)",
				By(
					isField,
					oneIntegral,
					baseRead,
					probeRead,
					groupedFormats,
					simultaneous_restriction.SimultaneousRestrictionProduct.At(
						K, ν, T, assignments, baseD, baseC, readN, readM)))
			a.Show(
				"so the grouped truncated bodies of the attachment to C restrict, "+
					"through the paired blocks, to those of the attachment to D",
				By(toD, product, fromC, simultaneous_restriction.SimultaneousRestrictionCompose))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C, D *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			S *Expr[Set[Fun[Nat, Real]]],
			contextC, contextD, same, probe, argument, planeS, base Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			oneIntegral := a.Have(
				"one is integral, ν being the logarithm of an absolute value",
				"ν(K.one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
			shared := a.Conjuncts(
				a.Unfolded(same, cone_context.ConeSameVariablesDef),
				"D has the arity of C",
				"and, at each variable of C, the alphabet and the sector of C")
			arity, variables := shared[0], shared[1]
			argumentD := a.Have(
				"f is an argument of D as of C, the two having the same variables",
				"probe_argument(D, X, I, f)",
				By(same, argument, ProbeArgumentSameVariables.At(C, D, X, I, f)))
			attachC := a.TermAs[ConeContext[A]]("«attachC»")
			attachD := a.TermAs[ConeContext[A]]("«attachD»")
			contextAttachC := a.Have(
				"the attachment to C is a context, extending C",
				"cone_context_on(K, ν, «attachC»)",
				By(
					valuation,
					contextC,
					probe,
					argument,
					ProbeAttachExtension.At(K, ν, X, I, C, F, f),
					cone_context.ConeExtensionDef))
			contextAttachD := a.Have(
				"and so is the attachment to D",
				"cone_context_on(K, ν, «attachD»)",
				By(
					valuation,
					contextD,
					probe,
					argumentD,
					ProbeAttachExtension.At(K, ν, X, I, D, F, f),
					cone_context.ConeExtensionDef))
			finiteS := a.Have(
				"the sites of the base restriction, over the "+
					"assignments of C, which are not empty, are finitely many",
				"finite(S)",
				By(
					base,
					cone_context.ConeAssignmentsFinite.Read(contextC),
					truncation_restriction.TruncationRestrictionFiniteSites.At(
						K,
						ν,
						S,
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). D.body(x)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). C.body(x)"),
						a.TermAs[Fun2[Nat, Nat, Real]]("D.site"),
						a.TermAs[Fun2[Nat, Nat, Real]]("C.site"))))
			sites := a.Conjuncts(
				GroupPremises(
					contextAttachC,
					contextAttachD,
					finiteS,
					planeS,
					cone_context.ContextLegSites.At(K, ν, attachC, attachD, S)),
				"with the sites of the legs of the two attachments the sites are finitely many",
				"they lie in the plane",
				"they hold the given sites",
				"and the site of every leg of the attachment to C",
				"and of every leg of the attachment to D")
			finiteSites, planeSites, holdsS, legsOfC, legsOfD :=
				sites[0], sites[1], sites[2], sites[3], sites[4]
			legSites := a.TermAs[Set[Fun[Nat, Real]]]("«legSites»")
			dataC := AttachClauses(a, ProbeAttachData.At(K, C, F, f))
			dataD := AttachClauses(a, ProbeAttachData.At(K, D, F, f))
			sitesC := a.Have(
				"a leg of C is a leg of the attachment to C at the same site",
				"∀j:num. j < C.legs ⇒ C.site(j) ∈ «legSites»",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"below C.legs the attachment reads C's site",
						ByArith(below, dataC.Legs, dataC.Site.At(j), legsOfC.At(j)))
				}))
			sitesD := a.Have(
				"a leg of D is a leg of the attachment to D at the same site",
				"∀j:num. j < D.legs ⇒ D.site(j) ∈ «legSites»",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"below D.legs the attachment reads D's site",
						ByArith(below, dataD.Legs, dataD.Site.At(j), legsOfD.At(j)))
				}))
			sitesF := a.Have(
				"and a leg of the probe is a leg of the attachment to C, after the legs of C, at the same site",
				"∀j:num. j < F.context.legs ⇒ F.context.site(j) ∈ «legSites»",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					below := b.Assume()
					shifted := b.TermAs[Nat]("C.legs + j")
					b.Show(
						"at the leg C.legs + j the attachment reads the probe's site j",
						ByArith(below, dataC.Legs, dataC.Site.At(shifted), legsOfC.At(shifted)))
				}))
			imageC := a.Have(
				"so the sites of the legs of C lie among the sites",
				"image(C.site, {j:num | j < C.legs}) ⊆ «legSites»",
				By(
					sitesC,
					set_image.ImageSubsetIff.At(
						a.TermAs[Fun2[Nat, Nat, Real]]("C.site"),
						a.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
						legSites)))
			imageD := a.Have(
				"and those of the legs of D",
				"image(D.site, {j:num | j < D.legs}) ⊆ «legSites»",
				By(
					sitesD,
					set_image.ImageSubsetIff.At(
						a.TermAs[Fun2[Nat, Nat, Real]]("D.site"),
						a.TermAs[Set[Nat]]("{j:num | j < D.legs}"),
						legSites)))
			imageF := a.Have(
				"and those of the legs of the probe",
				"image(F.context.site, {j:num | j < F.context.legs}) ⊆ «legSites»",
				By(
					sitesF,
					set_image.ImageSubsetIff.At(
						a.TermAs[Fun2[Nat, Nat, Real]]("F.context.site"),
						a.TermAs[Set[Nat]]("{j:num | j < F.context.legs}"),
						legSites)))
			imageAttachD := a.Have(
				"and those of the legs of the attachment to D",
				"image(«attachD».site, {j:num | j < «attachD».legs}) ⊆ «legSites»",
				By(
					legsOfD,
					set_image.ImageSubsetIff.At(
						a.TermAs[Fun2[Nat, Nat, Real]]("«attachD».site"),
						a.TermAs[Set[Nat]]("{j:num | j < «attachD».legs}"),
						legSites)))
			attachedVariables := a.Unfolded(
				GroupPremises(same, ProbeAttachSameVariables.At(K, C, D, F, f)),
				cone_context.ConeSameVariablesDef)
			sameAssignments := a.Have(
				"the two attachments have the same variables, so the same assignments",
				"cone_assignments(«attachD») = cone_assignments(«attachC»)",
				By(attachedVariables, cone_context.ConeAssignmentsSameVariables.At(attachC, attachD)))
			levels := a.Have(
				"each level of the attachment to D is served by a level of the attachment to C",
				"∀n:num. ∃m:num. "+
					"    simultaneous_restriction(K, "+
					"        ν, "+
					"        «legSites», "+
					"        cone_assignments(«attachC»), "+
					"        λx:(num → num). "+
					"            site_group(field_ring(K), "+
					"                site_truncate(field_ring(K), n, «attachD».body(x)), "+
					"                «attachD».site), "+
					"        λx:(num → num). "+
					"            site_group(field_ring(K), "+
					"                site_truncate(field_ring(K), m, «attachC».body(x)), "+
					"                «attachC».site))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					m, served := b.ObtainAs[Nat](
						"the base serves the level n + 1 of D at some level m of C",
						"∃m:num. "+
							"    simultaneous_restriction(K, "+
							"        ν, "+
							"        S, "+
							"        cone_assignments(C), "+
							"        λy:(num → num). "+
							"            site_group(field_ring(K), site_truncate(field_ring(K), n + 1, D.body(y)), D.site), "+
							"        λy:(num → num). "+
							"            site_group(field_ring(K), site_truncate(field_ring(K), m, C.body(y)), C.site))",
						By(base, truncation_restriction.TruncationRestrictionDef))
					next := b.TermAs[Nat]("n + 1")
					raised := b.TermAs[Nat]("m + (n + 1)")
					bounds := b.Have(
						"n + 1 is below m + (n + 1), and each level is below the next",
						"n + 1 ≤ m + (n + 1) ∧ n ≤ n + 1 ∧ m ≤ m + (n + 1)",
						ByArith())
					assignmentsC := b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")
					atNext := b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λy:(num → num). site_group(field_ring(K), site_truncate(field_ring(K), n + 1, D.body(y)), D.site)")
					atM := b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]](
						"λy:(num → num). site_group(field_ring(K), site_truncate(field_ring(K), m, C.body(y)), C.site)")
					widened := b.Have(
						"on the sites with those of the legs",
						"simultaneous_restriction(K, "+
							"    ν, "+
							"    «legSites», "+
							"    cone_assignments(C), "+
							"    λy:(num → num). "+
							"        site_group(field_ring(K), site_truncate(field_ring(K), n + 1, D.body(y)), D.site), "+
							"    λy:(num → num). "+
							"        site_group(field_ring(K), site_truncate(field_ring(K), m, C.body(y)), C.site))",
						By(
							served,
							holdsS,
							finiteSites,
							simultaneous_restriction.SimultaneousRestrictionSites.At(
								K, ν, S, legSites, assignmentsC, atNext, atM)))
					cutC := b.Have(
						"C's grouped truncations at m + (n + 1) restrict to those at m",
						"simultaneous_restriction(K, "+
							"    ν, "+
							"    «legSites», "+
							"    cone_assignments(C), "+
							"    λy:(num → num). "+
							"        site_group(field_ring(K), site_truncate(field_ring(K), m, C.body(y)), C.site), "+
							"    λy:(num → num). "+
							"        site_group(field_ring(K), site_truncate(field_ring(K), m + (n + 1), C.body(y)), C.site))",
						By(
							isField,
							oneIntegral,
							contextC,
							finiteSites,
							imageC,
							bounds,
							cone_restriction.ConeTruncationCut.At(K, ν, C, legSites, m, raised)))
					lifted := b.Have(
						"so the base serves the level n + 1 at the level m + (n + 1), above both",
						"simultaneous_restriction(K, "+
							"    ν, "+
							"    «legSites», "+
							"    cone_assignments(C), "+
							"    λy:(num → num). "+
							"        site_group(field_ring(K), site_truncate(field_ring(K), n + 1, D.body(y)), D.site), "+
							"    λy:(num → num). "+
							"        site_group(field_ring(K), site_truncate(field_ring(K), m + (n + 1), C.body(y)), C.site))",
						By(widened, cutC, simultaneous_restriction.SimultaneousRestrictionCompose))
					cutD := b.Have(
						"the attachment to D's grouped truncations at n + 1 restrict to those at n",
						"simultaneous_restriction(K, "+
							"    ν, "+
							"    «legSites», "+
							"    cone_assignments(«attachC»), "+
							"    λx:(num → num). "+
							"        site_group(field_ring(K), "+
							"            site_truncate(field_ring(K), n, «attachD».body(x)), "+
							"            «attachD».site), "+
							"    λx:(num → num). "+
							"        site_group(field_ring(K), "+
							"            site_truncate(field_ring(K), n + 1, «attachD».body(x)), "+
							"            «attachD».site))",
						By(
							isField,
							oneIntegral,
							contextAttachD,
							finiteSites,
							imageAttachD,
							bounds,
							sameAssignments,
							cone_restriction.ConeTruncationCut.At(K, ν, attachD, legSites, n, next)))
					stepped := b.Have(
						"and the attachment to C's at m + (n + 1) restrict to those at n + 1",
						"simultaneous_restriction(K, "+
							"    ν, "+
							"    «legSites», "+
							"    cone_assignments(«attachC»), "+
							"    λx:(num → num). "+
							"        site_group(field_ring(K), "+
							"            site_truncate(field_ring(K), n + 1, «attachD».body(x)), "+
							"            «attachD».site), "+
							"    λx:(num → num). "+
							"        site_group(field_ring(K), "+
							"            site_truncate(field_ring(K), m + (n + 1), «attachC».body(x)), "+
							"            «attachC».site))",
						By(
							isField,
							oneIntegral,
							contextC,
							contextD,
							arity,
							variables,
							probe,
							argument,
							finiteSites,
							imageC,
							imageD,
							imageF,
							bounds,
							lifted,
							At(
								ctx.AtTypeVars(attachedLevel, TypeBinder.BindA[A]()),
								K, ν, X, I, C, D, F, f, legSites, next, raised)))
					b.Take(raised)
					b.Show(
						"the level m + (n + 1) serves n",
						By(cutD, stepped, simultaneous_restriction.SimultaneousRestrictionCompose))
				}))
			restricts := a.Have(
				"so the bodies of the attachment to C restrict through truncations to those of the attachment to D",
				"truncation_restriction(K, "+
					"    ν, "+
					"    «legSites», "+
					"    cone_assignments(«attachC»), "+
					"    λx:(num → num). «attachD».body(x), "+
					"    «attachD».site, "+
					"    λx:(num → num). «attachC».body(x), "+
					"    «attachC».site)",
				By(levels, truncation_restriction.TruncationRestrictionDef))
			a.Take(legSites)
			a.Show(
				"on the sites with those of the legs, which lie in the plane",
				By(planeSites, restricts))
		})
	}),
})}
