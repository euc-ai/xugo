// attach_parts.go — the context with a reading attached, read off its definition.
//
// An assignment of an attached context is read in two parts: its old part, an assignment of the
// context, and its probe part, an assignment of the probe.
//
// A restriction through truncations between two readings of a probe's body lifts to the context
// with the probe attached.
//
// Every assignment of a context is the old part of an assignment of the context with a reading
// attached.
//
// The cost of a reading depends on the argument through its values at the assignments of the
// context alone.

package cone_probe

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeAttachData — the context C with the reading F(f) attached, read off its definition: its
// variables are C's followed by copies of F's seeds, with their alphabets and sectors; its legs are
// C's followed by F's at their sites; its body at an assignment x is C's body at the old part of x
// beside F's body at f of the old part on the port and the fresh letters of x on the seeds, so its
// labels are C's on the old legs and F's on the new ones and a coefficient is C's on the old legs
// times F's on the new ones.
var ProbeAttachData = probeAttachDataThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachData",
	Key:  "prop_4ea8836fac26f85a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀F:cone_probe(A). ∀f:((num → num) → num).",
		Conclusion: "«attach».arity = C.arity + (F.context.arity - 1) ∧ " +
			"(∀i:num. " +
			"    «attach».alphabet(i) = " +
			"    COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1))) ∧ " +
			"(∀i:num. " +
			"    «attach».sector(i) = COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1))) ∧ " +
			"«attach».legs = C.legs + F.context.legs ∧ " +
			"(∀j:num. «attach».site(j) = COND(j < C.legs, C.site(j), F.context.site(j - C.legs))) ∧ " +
			"(∀x:(num → num). ∀j:num. " +
			"    «attach».body(x).labels(j) = " +
			"    COND(j < C.legs, " +
			"        C.body(«old»(x)).labels(j), " +
			"        F.context.body(«probe assignment»(x)).labels(j - C.legs))) ∧ " +
			"(∀x:(num → num). ∀j:num. " +
			"    «attach».body(x).labels(C.legs + j) = F.context.body(«probe assignment»(x)).labels(j)) ∧ " +
			"(∀x:(num → num). ∀y:(num → num → num). " +
			"    «attach».body(x).coeff(y) = " +
			"    C.body(«old»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * " +
			"    F.context.body(«probe assignment»(x)).coeff(λj:num. y(C.legs + j))) ∧ " +
			"(∀x:(num → num). " +
			"    «attach».body(x) = " +
			"    site_juxtapose(field_ring(K), " +
			"        C.legs, " +
			"        C.body(«old»(x)), " +
			"        F.context.body(«probe assignment»(x))))",
		Abbrev: Abbrev{
			{Name: "attach", Text: "probe_attach(K, C, F, f)"},
			// The probe's assignment at an assignment x of the attached context: f of the old part
			// at the port, the fresh letters of x at the seeds.
			{Name: "probe assignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), x(C.arity + i - 1))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
	) {
		newLegs := a.Have(
			"a new leg C.legs + j is past the old legs, read back as the probe's leg j",
			"∀j:num. ¬(C.legs + j < C.legs) ∧ C.legs + j - C.legs = j",
			ByArith())
		a.Show(
			"the attached context read off its definition",
			By(
				newLegs,
				ProbeAttachDef,
				tensor_family.SiteJuxtaposeDef,
				site_tensor.SiteLabelsDef,
				site_tensor.SiteCoeffDef))
	}),
})}

// AttachData holds the nine clauses of the attached context's data, as ProbeAttachData states them.
type AttachData struct {
	Arity       Fact // C's variables and then the seeds' copies
	Alphabet    Fact // with their alphabets
	Sector      Fact // and their sectors
	Legs        Fact // C's legs and then the probe's
	Site        Fact // at their sites
	Labels      Fact // the old labels on the old legs and the probe's on the new legs
	ProbeLabels Fact // the new leg C.legs + j carries the probe's labels at j
	Coeff       Fact // a coefficient is the old coefficient times the probe's
	Body        Fact // the body is the old body beside the probe's
}

// AttachClauses reads apart the clauses of the attached context's data, ProbeAttachData at a context,
// a probe and an argument.
func AttachClauses(a *Argument, data Fact) AttachData {
	c := a.Conjuncts(
		data,
		"the attached context has C's variables and then the seeds' copies",
		"with their alphabets",
		"and their sectors",
		"C's legs and then the probe's",
		"at their sites",
		"the old labels on the old legs and the probe's on the new legs",
		"the new leg C.legs + j carries the probe's labels at j",
		"a coefficient is the old coefficient times the probe's",
		"the body is the old body beside the probe's")
	return AttachData{
		Arity:       c[0],
		Alphabet:    c[1],
		Sector:      c[2],
		Legs:        c[3],
		Site:        c[4],
		Labels:      c[5],
		ProbeLabels: c[6],
		Coeff:       c[7],
		Body:        c[8],
	}
}

// ProbeAttachParts — at an assignment x of the context C with the reading F(f) attached, the old
// part, x on C's variables, is an assignment of C, and the probe part, f at the old part on the port
// and the copy of each seed on the seed, is an assignment of the probe: x reads a letter of each
// variable's alphabet, C's on C's variables and the seed's on its copy; f takes its values in X, the
// port's group, whose carrier is the port's alphabet; and past the probe's variables the copies are
// no variables, where x reads 0.
var ProbeAttachParts = probeAttachPartsThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachParts",
	Key:  "prop_cb5a0bb6c77da6cc",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"x ∈ cone_assignments(«attach»)",
		},
		Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ «probe assignment»(x) ∈ cone_assignments(F.context)",
		Abbrev: Abbrev{
			{Name: "attach", Text: "probe_attach(K, C, F, f)"},
			{Name: "probe assignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), x(C.arity + i - 1))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		probe Fact,
		f *Arrow[Fun[Nat, Nat], Nat],
		argument Fact,
		x *Arrow[Nat, Nat],
		assignment Fact,
	) {
		d := AttachClauses(a, ProbeAttachData.At(K, C, F, f))
		letters := a.Conjuncts(
			a.Simplified(
				assignment,
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			"on a variable of the attached context x reads a letter of its alphabet",
			"and off the variables it reads 0")
		values := a.Conjuncts(
			a.Unfolded(argument, ProbeArgumentDef),
			"f has the type I",
			"f takes its values in X")
		oldLetters := a.Have(
			"on a variable of C, x reads a letter of C's alphabet",
			"∀i:num. i < C.arity ⇒ x(i) ∈ C.alphabet(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				below := b.Assume()
				within := b.Have(
					"i is a variable of the attached context",
					"i < «attach».arity",
					ByArith(below, d.Arity))
				b.Show(
					"where the alphabet is C's",
					By(letters[0].At(i), within, below, d.Arity, d.Alphabet.At(i)))
			}))
		oldIn := a.Have(
			"so the old part of x is an assignment of C",
			"«old»(x) ∈ cone_assignments(C)",
			Simp(
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef),
				Fwd(cone_context.ConeAssignmentPullDef)),
			BySets(Normalized, oldLetters))
		port := a.Have(
			"f at the old part is a letter of X, the port's alphabet",
			"f(«old»(x)) ∈ F.context.alphabet(0)",
			By(
				values[1].At(a.TermAs[Fun[Nat, Nat]]("«old»(x)")),
				oldIn,
				ProbeHasPort.Read(probe),
				ProbePortGroup.Read(probe),
				ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0"))))
		seedLetters := a.Have(
			"at the copy of a seed, x reads a letter of the seed's alphabet",
			"∀i:num. 0 < i ∧ i < F.context.arity ⇒ x(C.arity + i - 1) ∈ F.context.alphabet(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				seed := b.Assume()
				seedCopy := b.TermAs[Nat]("C.arity + i - 1")
				within := b.Have(
					"the copy is a variable of the attached context past C's, read back as i",
					"C.arity + i - 1 < «attach».arity ∧ "+
						"¬(C.arity + i - 1 < C.arity) ∧ "+
						"C.arity + i - 1 - C.arity + 1 = i",
					ByArith(seed, d.Arity))
				b.Show(
					"where the alphabet is the seed's",
					By(letters[0].At(seedCopy), within, d.Alphabet.At(seedCopy)))
			}))
		seedZeros := a.Have(
			"past the seeds, x reads 0 at the copies, which are no variables",
			"∀i:num. ¬(i < F.context.arity) ⇒ x(C.arity + i - 1) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				off := b.Assume()
				beyond := b.Have(
					"the copy is no variable of the attached context",
					"¬(C.arity + i - 1 < «attach».arity)",
					ByArith(off, ProbeHasPort.Read(probe), d.Arity))
				b.Show(
					"so x reads 0 there",
					By(letters[1].At(b.TermAs[Nat]("C.arity + i - 1")), beyond, d.Arity))
			}))
		onVariables := a.Have(
			"at the port the probe reads f, and at a seed its copy, each a letter of the variable's alphabet",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < F.context.arity"},
				Conclusion: "COND(i = 0, f(«old»(x)), x(C.arity + i - 1)) ∈ F.context.alphabet(i)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("i = 0"))
				b.When(
					"at the port",
					func(c *Argument, isPort Fact) {
						c.Show(
							"f at the old part",
							By(Normalized, isPort, port))
					})
				b.Otherwise(
					"at a seed",
					func(c *Argument, notPort Fact) {
						positive := c.Have(
							"the seed is past the port",
							"0 < i",
							ByArith(notPort))
						c.Show(
							"its copy",
							By(notPort, positive, below, seedLetters.At(i)))
					})
			}))
		offVariables := a.Have(
			"past the variables of the probe it reads 0",
			"∀i:num. ¬(i < F.context.arity) ⇒ COND(i = 0, f(«old»(x)), x(C.arity + i - 1)) = 0",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				off := b.Assume()
				notPort := b.Have(
					"i is not the port, the probe having one",
					"¬(i = 0)",
					ByArith(off, ProbeHasPort.Read(probe)))
				b.Show(
					"so it reads the copy, which is 0",
					By(notPort, off, seedZeros.At(i)))
			}))
		seedsIn := a.Have(
			"so f at the port and the copies at the seeds make an assignment of the probe",
			"«probe assignment»(x) ∈ cone_assignments(F.context)",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(Normalized, onVariables, offVariables))
		a.Show(
			"the two parts are assignments",
			By(oldIn, seedsIn))
	}),
})}

// ProbeAttachRestriction — maps α and β of the probe's assignments into themselves, with the probe's
// body read along α a restriction through truncations of its body read along β on sites S in the
// plane, give a restriction through truncations between the attached bodies with the probe read along
// α and along β, on a finite set of sites in the plane: the attached body at an assignment is the old
// body at the old part beside the probe's body at the probe part, which is an assignment of the probe
// (ProbeAttachParts); the probe's bodies along α and β vanish off the probe's legs and have
// coefficients in K, the old body has one format and coefficients in K; so the restriction lifts to
// the juxtapositions with the old body (truncation_restriction.TruncationRestrictionLeftFactor) on S
// and the sites of the legs, finitely many sites since S, the sites of a restriction over the
// probe's assignments, which are not empty, is finite (TruncationRestrictionFiniteSites).
var ProbeAttachRestriction = probeAttachRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachRestriction",
	Key:  "prop_d84a047656372c84",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀α β:((num → num) → num → num). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"∀z:(num → num). " +
				"    z ∈ cone_assignments(F.context) ⇒ " +
				"    α(z) ∈ cone_assignments(F.context) ∧ β(z) ∈ cone_assignments(F.context)",
			"S ⊆ vec_plane",
			"truncation_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    cone_assignments(F.context), " +
				"    λz:(num → num). F.context.body(α(z)), " +
				"    F.context.site, " +
				"    λz:(num → num). F.context.body(β(z)), " +
				"    F.context.site)",
		},
		Conclusion: "∃T:set(num → real). " +
			"    T ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        T, " +
			"        cone_assignments(«attach»), " +
			"        λx:(num → num). «read»(α, x), " +
			"        «attach».site, " +
			"        λx:(num → num). «read»(β, x), " +
			"        «attach».site)",
		Abbrev: Abbrev{
			{Name: "attach", Text: "probe_attach(K, C, F, f)"},
			{Name: "probe assignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), x(C.arity + i - 1))"},
			// The attached body with the probe read along γ at the probe part.
			{Name: "read", Text: "λγ:((num → num) → num → num). λx:(num → num). " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs, " +
				"        C.body(«old»(x)), " +
				"        F.context.body(γ(«probe assignment»(x))))"},
			// S and the sites of the old legs and of the probe's legs.
			{Name: "sites", Text: "S ∪ " +
				"image(C.site, {j:num | j < C.legs}) ∪ " +
				"image(F.context.site, {j:num | j < F.context.legs})"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		context cone_context.ConeContextFact[on.K],
		F *Expr[ConeProbe[A]],
		probe Fact,
		f *Arrow[Fun[Nat, Nat], Nat],
		argument Fact,
		α, β *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
		maps Fact,
		S *Expr[Set[Fun[Nat, Real]]],
		inPlane, restricted Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		oneIntegral := a.Have(
			"ν vanishes at one, so one is integral",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		parts := a.Have(
			"an assignment of the attached context has its old part "+
				"an assignment of C and its probe part one of the probe",
			Statement{
				Binders: "∀x:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(«attach»)",
				},
				Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ «probe assignment»(x) ∈ cone_assignments(F.context)",
			},
			By(probe, argument, ProbeAttachParts))
		// The probe's bodies along β and along α, at the assignments of the probe.
		sourceFormat := a.Have(
			"the probe's body along β has one format",
			Statement{
				Binders: "∀d e:(num → num).",
				Hypotheses: []string{
					"d ∈ cone_assignments(F.context)",
					"e ∈ cone_assignments(F.context)",
				},
				Conclusion: "F.context.body(β(d)).labels = F.context.body(β(e)).labels",
			},
			By(maps, cone_context.ConeOneFormat.Read(ProbeContextOn.Read(probe))))
		offLabels := a.Have(
			"off the probe's legs both bodies carry the empty label alone",
			Statement{
				Binders: "∀e:(num → num). ∀j:num.",
				Hypotheses: []string{
					"e ∈ cone_assignments(F.context)",
					"F.context.legs ≤ j",
				},
				Conclusion: "F.context.body(β(e)).labels(j) = {λk:num. 0} ∧ " +
					"F.context.body(α(e)).labels(j) = {λk:num. 0}",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				b.Show(
					"the probe's body vanishes off its legs at every assignment",
					ByArith(
						given,
						ProbeContextOn.Read(probe),
						maps.At(e),
						At(cone_context.ConeBodyOffLegs, K, ν, b.TermAs[ConeContext[A]]("F.context"), β.Apply(e), j),
						At(cone_context.ConeBodyOffLegs, K, ν, b.TermAs[ConeContext[A]]("F.context"), α.Apply(e), j)))
			}))
		inField := a.Have(
			"both bodies have their coefficients in K",
			Statement{
				Binders: "∀e:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"e ∈ cone_assignments(F.context)",
				},
				Conclusion: "F.context.body(β(e)).coeff(y) ∈ K.carrier ∧ F.context.body(α(e)).coeff(y) ∈ K.carrier",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				given := b.Assume()
				b.Show(
					"a context's coefficients lie in K",
					By(
						given,
						isField,
						ProbeContextOn.Read(probe),
						maps.At(e),
						At(cone_context.ConeCoeffInField, K, ν, b.TermAs[ConeContext[A]]("F.context"), β.Apply(e), y),
						At(cone_context.ConeCoeffInField, K, ν, b.TermAs[ConeContext[A]]("F.context"), α.Apply(e), y)))
			}))
		offCoefficients := a.Have(
			"and a coefficient at labels not zero off the probe's legs vanishes",
			Statement{
				Binders: "∀e:(num → num). ∀y:(num → num → num). ∀j:num.",
				Hypotheses: []string{
					"e ∈ cone_assignments(F.context)",
					"F.context.legs ≤ j",
					"y(j) ≠ (λk:num. 0)",
				},
				Conclusion: "F.context.body(β(e)).coeff(y) = K.zero ∧ F.context.body(α(e)).coeff(y) = K.zero",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				off := b.Have(
					"j is no leg of the probe",
					"¬(j < F.context.legs)",
					ByArith(given))
				b.Show(
					"a nonzero coefficient carries zero off the legs",
					By(
						given,
						off,
						ProbeContextOn.Read(probe),
						maps.At(e),
						At(cone_context.ConeCoeffOffLegs, K, ν, b.TermAs[ConeContext[A]]("F.context"), β.Apply(e), y, j),
						At(cone_context.ConeCoeffOffLegs, K, ν, b.TermAs[ConeContext[A]]("F.context"), α.Apply(e), y, j)))
			}))
		// The old body at the old parts.
		oldFormat := a.Have(
			"the old body at the old parts has one format",
			Statement{
				Binders: "∀d e:(num → num).",
				Hypotheses: []string{
					"d ∈ cone_assignments(«attach»)",
					"e ∈ cone_assignments(«attach»)",
				},
				Conclusion: "C.body(«old»(d)).labels = C.body(«old»(e)).labels",
			},
			By(parts, cone_context.ConeOneFormat.Read(context)))
		oldInField := a.Have(
			"and its coefficients in K",
			Statement{
				Binders: "∀e:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"e ∈ cone_assignments(«attach»)",
				},
				Conclusion: "C.body(«old»(e)).coeff(y) ∈ K.carrier",
			},
			By(parts, isField, context, cone_context.ConeCoeffInField))
		finiteS := a.Have(
			"S, the sites of a restriction over the probe's assignments, which are not empty, is finite",
			"finite(S)",
			By(
				restricted,
				cone_context.ConeAssignmentsFinite.Read(ProbeContextOn.Read(probe)),
				truncation_restriction.TruncationRestrictionFiniteSites))
		legSites := a.Conjuncts(
			GroupPremises(
				context,
				ProbeContextOn.Read(probe),
				finiteS,
				inPlane,
				At(cone_context.ContextLegSites, K, ν, C, a.TermAs[ConeContext[A]]("F.context"), S)),
			"S with the sites of the legs is finite",
			"it lies in the plane",
			"it holds S",
			"the sites of C's legs",
			"and those of the probe's legs")
		finiteSites, sitesInPlane, holdsS, holdsC, holdsProbe :=
			legSites[0], legSites[1], legSites[2], legSites[3], legSites[4]
		sites := a.Have(
			"the attached context has the old legs and then the probe's",
			"«attach».site = (λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs)))",
			Funext(),
			By(AttachClauses(a, ProbeAttachData.At(K, C, F, f)).Site))
		a.Take(a.TermAs[Set[Fun[Nat, Real]]]("«sites»"))
		a.Show(
			"the restriction lifts to the juxtapositions with the old body",
			sites.Rw(),
			By(
				sitesInPlane,
				isField,
				oneIntegral,
				restricted,
				parts,
				oldFormat,
				sourceFormat,
				offLabels,
				inField,
				offCoefficients,
				oldInField,
				finiteSites,
				holdsS,
				holdsC,
				holdsProbe,
				At(
					truncation_restriction.TruncationRestrictionLeftFactor,
					K,
					ν,
					S,
					a.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(F.context)"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«attach»)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(β(z))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(α(z))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). C.body(«old»(x))"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("F.context.site"),
					a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«probe assignment»"),
					a.TermAs[Nat]("C.legs"),
					a.TermAs[Nat]("F.context.legs"))))
	}),
})}

// ProbeAttachOnto — an assignment y of the context C is the old part of an assignment of C with the
// reading F(f) attached: the probe has an assignment z, its alphabets being nonempty, and y on C's
// variables beside z's letters of the seeds on their copies is one. The port has no copy, so the copy
// of the seed i stands at C.arity + i - 1, and past the copies both y and z read 0.
var ProbeAttachOnto = probeAttachOntoThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachOnto",
	Key:  "prop_d74e556d84095968",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, F)",
			"y ∈ cone_assignments(C)",
		},
		Conclusion: "∃x:(num → num). x ∈ cone_assignments(«attach») ∧ «old»(x) = y",
		Abbrev: Abbrev{
			{Name: "attach", Text: "probe_attach(K, C, F, f)"},
			// y on C's variables and z's letters of the seeds on their copies.
			{Name: "extended", Text: "λz:(num → num). λi:num. COND(i < C.arity, y(i), z(i - C.arity + 1))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		probe Fact,
		f *Arrow[Fun[Nat, Nat], Nat],
		y *Arrow[Nat, Nat],
		assignment Fact,
	) {
		_, seed := a.ObtainAs[Fun[Nat, Nat]](
			"the probe has an assignment, its alphabets being nonempty",
			"∃z:(num → num). z ∈ cone_assignments(F.context)",
			By(cone_context.ConeAssignmentsFinite.Read(ProbeContextOn.Read(probe)), set_basic.MemberNotEmpty),
			Named("z"))
		oldLetters := a.Conjuncts(
			a.Simplified(
				assignment,
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			"y reads a letter of C's alphabet on each variable of C",
			"and 0 off them")
		seedLetters := a.Conjuncts(
			a.Simplified(
				seed,
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			"z reads a letter of the probe's alphabet on each variable of the probe",
			"and 0 off them")
		onVariables := a.Have(
			"on a variable of the attached context the extension reads a letter of its alphabet",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < C.arity + (F.context.arity - 1)"},
				Conclusion: "«extended»(z, i) ∈ " +
					"COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				variable := b.Assume()
				b.Cases(b.TermAs[Bool]("i < C.arity"))
				b.When(
					"a variable of C reads y's letter",
					func(c *Argument, old Fact) {
						c.Show(
							"a letter of C's alphabet",
							By(old, oldLetters[0].At(i)))
					})
				b.Otherwise(
					"the copy of the seed i - C.arity + 1 reads z's letter of the seed",
					func(c *Argument, copied Fact) {
						c.Show(
							"a letter of the seed's alphabet, the seed being a variable of the probe",
							ByArith(
								copied,
								variable,
								ProbeHasPort.Read(probe),
								seedLetters[0].At(c.TermAs[Nat]("i - C.arity + 1"))))
					})
			}))
		offVariables := a.Have(
			"past the variables of the attached context the extension reads 0",
			"∀i:num. ¬(i < C.arity + (F.context.arity - 1)) ⇒ «extended»(z, i) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				off := b.Assume()
				b.Show(
					"past C's variables it reads z at a copy past the seeds, where z reads 0",
					ByArith(off, ProbeHasPort.Read(probe), seedLetters[1].At(b.TermAs[Nat]("i - C.arity + 1"))))
			}))
		member := a.Have(
			"so the extension is an assignment of the attached context",
			"«extended»(z) ∈ cone_assignments(«attach»)",
			Simp(
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef),
				Fwd(ProbeAttachDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef)),
			By(onVariables, offVariables))
		keepsOld := a.Have(
			"and its old part is y, which reads 0 off C's variables",
			"«old»(«extended»(z)) = y",
			Simp(Fwd(cone_context.ConeAssignmentPullDef)),
			Funext(),
			ByArith(oldLetters[1]))
		a.Take(a.TermAs[Fun[Nat, Nat]]("«extended»(z)"))
		a.Show(
			"the extension is the assignment",
			By(member, keepsOld))
	}),
})}

// ProbeCostCongruence — two arguments of a probe that agree at the assignments of C cost the same in
// C: the two attached contexts have one set of variables, with their alphabets and sectors, and one
// set of legs at their sites, and at an assignment their bodies agree, since the arguments agree at
// its old part, an assignment of C. So the identity is a triangular change of variables between them,
// and they have one cone value (ConeValueReindex).
var ProbeCostCongruence = probeCostCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ProbeCostCongruence",
	Key:  "prop_db0d2b390d60857d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ g(x) = f(x)",
		},
		Conclusion: "probe_cost(K, p, C, F, g) = probe_cost(K, p, C, F, f)",
		Abbrev: Abbrev{
			{Name: "attached f", Text: "probe_attach(K, C, F, f)"},
			{Name: "attached g", Text: "probe_attach(K, C, F, g)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f, g *Arrow[Fun[Nat, Nat], Nat],
		functional, context, probe, argument, agree Fact,
	) {
		attachedF := a.TermAs[ConeContext[A]]("«attached f»")
		extension := a.Have(
			"attaching F(f) extends C along the identity",
			"cone_extension(K, ν, C, «attached f», λi:num. i)",
			By(
				tensor_functional.TensorFunctionalValuation.Read(functional),
				context,
				probe,
				argument,
				ProbeAttachExtension.At(K, ν, X, I, C, F, f)))
		attached := a.Have(
			"so C with F(f) attached is a context",
			"cone_context_on(K, ν, «attached f»)",
			By(extension, cone_context.ConeExtensionDef))
		fields := a.Have(
			"the two attached contexts differ in their bodies alone",
			"«attached g».arity = «attached f».arity ∧ "+
				"«attached g».alphabet = «attached f».alphabet ∧ "+
				"«attached g».sector = «attached f».sector ∧ "+
				"«attached g».legs = «attached f».legs ∧ "+
				"«attached g».site = «attached f».site",
			Simp(
				Fwd(ProbeAttachDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef)),
			Basic())
		sameAssignments := a.Have(
			"so they have the same assignments",
			"cone_assignments(«attached g») = cone_assignments(«attached f»)",
			Simp(Fwd(ProbeAttachDef), Fwd(cone_context.ConeAssignmentsDef)),
			Refl())
		letters := a.Have(
			"the variables of the context at g have finite nonempty alphabets and proper sectors",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < «attached g».arity"},
				Conclusion: "finite(«attached g».alphabet(i)) ∧ " +
					"«attached g».alphabet(i) ≠ ∅ ∧ " +
					"fst(«attached g».sector(i)) < snd(«attached g».sector(i))",
			},
			By(fields, cone_context.ConeAlphabets.Read(attached)))
		triangular := a.Have(
			"the identity is a triangular change of variables between them",
			"cone_triangular(«attached f», «attached g», λx:(num → num). x)",
			By(sameAssignments, fields, cone_reindex.ConeTriangularDef))
		bodies := a.Have(
			"at an assignment the two bodies agree, the arguments agreeing at its old part",
			"∀x:(num → num). x ∈ cone_assignments(«attached g») ⇒ «attached g».body(x) = «attached f».body(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				assignment := b.Assume()
				oldIn := b.Have(
					"the old part of x is an assignment of C",
					"«old»(x) ∈ cone_assignments(C)",
					By(
						cone_context.ConeExtensionPull.At(
							K,
							ν,
							C,
							attachedF,
							b.TermAs[Fun[Nat, Nat]]("λi:num. i"),
							x),
						extension,
						sameAssignments,
						assignment))
				b.Show(
					"there g and f agree, so the two bodies are one",
					By(
						agree,
						oldIn,
						AttachClauses(b, ProbeAttachData.At(K, C, F, g)).Body,
						AttachClauses(b, ProbeAttachData.At(K, C, F, f)).Body))
			}))
		reads := a.Have(
			"the context at g reads the context at f along the identity: one "+
				"set of legs at one set of sites, and one body at each assignment",
			"cone_reads_along(«attached f», «attached g», λx:(num → num). x)",
			Simp(Fwd(cone_context.ConeReadsAlongDef)),
			By(fields, bodies))
		value := a.Have(
			"so the two attached contexts have one cone value",
			"cone_value(K, p, «attached g») = cone_value(K, p, «attached f»)",
			By(
				cone_reindex.ConeValueReindex.At(
					K,
					ν,
					p,
					attachedF,
					a.TermAs[ConeContext[A]]("«attached g»"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). x")),
				functional,
				attached,
				letters,
				triangular,
				reads))
		a.Show(
			"and the two costs subtract the same values from them",
			By(value, ProbeCostDef))
	}),
})}
