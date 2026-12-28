// occurrence_shear.go — where F(f) occurs in C, shearing the attached reading F(g) by the
// occurrence keeps the cone value: the port becomes the product of g and f, and each fresh seed is
// multiplied by the value the occurrence gives it.

package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeOccurrenceShear — let F(f) occur in C on the legs w, with the values h on the seeds and the
// factor e. Attach the reading F(g) and shear it: the port reads the product of g and f, and the
// copy of each seed i is multiplied by h(i). The sheared context has the cone value of the attached
// one. At an attached assignment the sheared reading is the attached reading s plus the occurrence's
// reading ζ at the old part. The probe's sign and shear restrict its bodies on two sets of sites,
// which one finite set of sites of the plane holds with the sites of the attached legs. On it the
// shear, read beside C along the occurrence, restricts the attached body to the sheared one; the
// sign, the shear and the sign again restrict it back, the copies becoming -(-(s + ζ) + ζ) = s;
// and restrictions through truncations do not increase the cone value.
var ProbeOccurrenceShear = probeOccurrenceShearThm{family.Add(registry.ProofEntry{
	Name: "ProbeOccurrenceShear",
	Key:  "prop_5815f0f28670f87b",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f g:((num → num) → num). " +
			"∀w:(num → num). " +
			"∀h:(num → (num → num) → num). " +
			"∀e:((num → num) → (num → num → num) → A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_argument(C, X, I, g)",
			"probe_occurrence(K, C, F, f, w, h, e)",
		},
		Conclusion: "cone_value(K, p, «sheared») = cone_value(K, p, probe_attach(K, C, F, g))",
		Abbrev: Abbrev{
			// The occurrence's reading of F at an assignment of C: f on the port, h on the seeds.
			{Name: "reading", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(x), COND(i < F.context.arity, h(i, x), 0))"},
			// The attached reading of F: g at the old part on the port, the fresh letters on the seeds.
			{Name: "seeds", Text: "λx:(num → num). λi:num. COND(i = 0, g(«old»(x)), x(C.arity + i - 1))"},
			// The sheared reading: the product of g and f on the port, each fresh letter times h.
			{Name: "sheared seeds", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, " +
				"        X.mul(g(«old»(x)), f(«old»(x))), " +
				"        COND(i < F.context.arity, F.group(i).mul(x(C.arity + i - 1), h(i, «old»(x))), 0))"},
			{Name: "legSites", Text: "λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs))"},
			{Name: "sheared", Text: "cone_context_of(C.arity + (F.context.arity - 1), " +
				"    λi:num. COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1)), " +
				"    λi:num. COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1)), " +
				"    C.legs + F.context.legs, " +
				"    «legSites», " +
				"    λx:(num → num). " +
				"        site_juxtapose(field_ring(K), " +
				"            C.legs, " +
				"            C.body(«old»(x)), " +
				"            F.context.body(«sheared seeds»(x))))"},
			// C's body at the old part beside F's body at s(x).
			{Name: "beside", Text: "λs:((num → num) → num → num). λx:(num → num). " +
				"    site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), F.context.body(s(x)))"},
			// The pairs of assignments of the probe, and the sites of the legs of two copies of it.
			{Name: "pairs", Text: "{u:prod(num → num, num → num) | " +
				"    fst(u) ∈ cone_assignments(F.context) ∧ snd(u) ∈ cone_assignments(F.context)}"},
			{Name: "pairSites", Text: "λj:num. " +
				"    COND(j < F.context.legs, F.context.site(j), F.context.site(j - F.context.legs))"},
			// A set S of sites with the sites of the legs of C and of the probe.
			{Name: "withLegs", Text: "λS:set(num → real). " +
				"    S ∪ " +
				"    image(C.site, {j:num | j < C.legs}) ∪ " +
				"    image(F.context.site, {j:num | j < F.context.legs})"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		readings := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f g:((num → num) → num). " +
				"∀w:(num → num). " +
				"∀h:(num → (num → num) → num). " +
				"∀e:((num → num) → (num → num → num) → A).",
			Hypotheses: []string{
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
				"probe_argument(C, X, I, g)",
				"probe_occurrence(K, C, F, f, w, h, e)",
			},
			Conclusion: "(∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ «reading»(x) ∈ cone_assignments(F.context)) ∧ " +
				"(∀x:(num → num). " +
				"    x ∈ cone_assignments(probe_attach(K, C, F, g)) ⇒ " +
				"    «old»(x) ∈ cone_assignments(C) ∧ " +
				"    «seeds»(x) ∈ cone_assignments(F.context) ∧ " +
				"    «reading»(«old»(x)) ∈ cone_assignments(F.context) ∧ " +
				"    «sheared seeds»(x) = probe_add(F, «seeds»(x), «reading»(«old»(x)))) ∧ " +
				"(∀x:(num → num). " +
				"    x ∈ cone_assignments(probe_attach(K, C, F, g)) ⇒ " +
				"    «sheared seeds»(x) ∈ cone_assignments(F.context) ∧ " +
				"    probe_neg(F, «sheared seeds»(x)) ∈ cone_assignments(F.context) ∧ " +
				"    probe_add(F, probe_neg(F, «sheared seeds»(x)), «reading»(«old»(x))) ∈ " +
				"    cone_assignments(F.context) ∧ " +
				"    «seeds»(x) = " +
				"    probe_neg(F, probe_add(F, probe_neg(F, «sheared seeds»(x)), «reading»(«old»(x)))))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			w *Arrow[Nat, Nat],
			h *Arrow2[Nat, Fun[Nat, Nat], Nat],
			e *Arrow2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A],
			probe, argumentF, argumentG, occurs Fact,
		) {
			occurrence := occurrenceClauses(a, occurs)
			port, portGroup, groups :=
				cone_probe.ProbeHasPort.Read(probe),
				cone_probe.ProbePortGroup.Read(probe),
				cone_probe.ProbeGroupsAbelian.Read(probe)
			readingIn := a.Have(
				"the occurrence's reading at an assignment of C is an assignment of the probe",
				"∀x:(num → num). x ∈ cone_assignments(C) ⇒ «reading»(x) ∈ cone_assignments(F.context)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					xIn := b.Assume()
					pointwise := b.Have(
						"f at the port and h at the seeds are letters of the alphabets, and past them 0",
						"(∀i:num. i < F.context.arity ⇒ «reading»(x, i) ∈ F.context.alphabet(i)) ∧ "+
							"(∀i:num. ¬(i < F.context.arity) ⇒ «reading»(x, i) = 0)",
						SplitConj(
							Case(
								"on a variable of the probe",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									below := c.Assume()
									c.Cases(c.TermAs[Bool]("i = 0"))
									c.When(
										"at the port, f takes its values in X, the port's alphabet",
										func(d *Argument, isPort Fact) {
											d.Show(
												"f(x) is a letter of X",
												By(
													isPort,
													argumentF,
													xIn,
													portGroup,
													groups.At(d.TermAs[Nat]("0")),
													port,
													cone_probe.ProbeArgumentDef))
										})
									c.Otherwise(
										"at a seed, h(i) takes its values in the seed's alphabet",
										func(d *Argument, notPort Fact) {
											positive := d.Have(
												"the seed lies past the port",
												"0 < i",
												ByArith(notPort))
											d.Show(
												"h(i, x) is a letter of the seed's alphabet",
												By(notPort, positive, below, xIn, occurrence.seeds.At(i)))
										})
								})),
							Case(
								"past the variables of the probe",
								ByArith(port))))
					b.Show(
						"so it is an assignment",
						Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(Normalized, pointwise))
				}))
			sum := a.Have(
				"the sheared reading is the attached reading plus the occurrence's at the old part",
				"∀x:(num → num). «sheared seeds»(x) = probe_add(F, «seeds»(x), «reading»(«old»(x)))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.Show(
						"variable by variable",
						Simp(Fwd(cone_probe.ProbeAddDef)),
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Cases(c.TermAs[Bool]("i = 0"))
							c.When(
								"at the port the product is taken in X, the port's group",
								func(d *Argument, isPort Fact) {
									d.Show(
										"g times f at the old part",
										By(isPort, port, portGroup))
								})
							c.Otherwise(
								"at a seed the fresh letter is multiplied by h",
								func(d *Argument, notPort Fact) {
									d.Show(
										"in the seed's group, and 0 past the seeds",
										By(notPort))
								})
						}))
				}))
			laws := probeAssignmentLaws(a, K, ν, X, I, F, probe)
			atAttached := a.Have(
				"at an attached assignment the old part, the attached reading and "+
					"the occurrence's are assignments, and the sheared reading is the sum",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(probe_attach(K, C, F, g))"},
					Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ " +
						"«seeds»(x) ∈ cone_assignments(F.context) ∧ " +
						"«reading»(«old»(x)) ∈ cone_assignments(F.context) ∧ " +
						"«sheared seeds»(x) = probe_add(F, «seeds»(x), «reading»(«old»(x)))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					xIn := b.Assume()
					parts := b.Have(
						"the old part and the attached reading are assignments",
						"«old»(x) ∈ cone_assignments(C) ∧ «seeds»(x) ∈ cone_assignments(F.context)",
						By(probe, argumentG, xIn, At(cone_probe.ProbeAttachParts, K, ν, X, I, C, F, g, x)))
					b.Show(
						"and so is the occurrence's reading at the old part",
						By(parts, readingIn.At(b.TermAs[Fun[Nat, Nat]]("«old»(x)")), sum.At(x)))
				}))
			back := a.Have(
				"undoing the shear: -(-(s + ζ) + ζ) = s for the attached reading s and the occurrence's ζ",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(probe_attach(K, C, F, g))"},
					Conclusion: "«sheared seeds»(x) ∈ cone_assignments(F.context) ∧ " +
						"probe_neg(F, «sheared seeds»(x)) ∈ cone_assignments(F.context) ∧ " +
						"probe_add(F, probe_neg(F, «sheared seeds»(x)), «reading»(«old»(x))) ∈ " +
						"cone_assignments(F.context) ∧ " +
						"«seeds»(x) = probe_neg(F, probe_add(F, probe_neg(F, «sheared seeds»(x)), «reading»(«old»(x))))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					xIn := b.Assume()
					seeds := b.TermAs[Fun[Nat, Nat]]("«seeds»(x)")
					occurring := b.TermAs[Fun[Nat, Nat]]("«reading»(«old»(x))")
					shifted := b.TermAs[Fun[Nat, Nat]]("«sheared seeds»(x)")
					b.Show(
						"the group laws of the probe's assignments",
						By(
							xIn,
							atAttached.At(x),
							laws.At(seeds, occurring),
							laws.At(shifted, occurring),
							laws.At(b.TermAs[Fun[Nat, Nat]]("probe_neg(F, «sheared seeds»(x))"), occurring)))
				}))
			a.Show(
				"the occurrence's reading, the readings at an attached assignment, and the shear undone",
				By(readingIn, atAttached, back))
		})
		sites := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A).",
			Hypotheses: []string{
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
			},
			Conclusion: "∃S₁ S₂ T:set(num → real). " +
				"    cone_symmetry(K, ν, S₁, F.context, λz:(num → num). probe_neg(F, z)) ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        S₂, " +
				"        «pairs», " +
				"        λu:prod(num → num, num → num). " +
				"            site_juxtapose(field_ring(K), " +
				"                F.context.legs, " +
				"                F.context.body(fst(u)), " +
				"                F.context.body(probe_add(F, snd(u), fst(u)))), " +
				"        «pairSites», " +
				"        λu:prod(num → num, num → num). " +
				"            site_juxtapose(field_ring(K), " +
				"                F.context.legs, " +
				"                F.context.body(fst(u)), " +
				"                F.context.body(snd(u))), " +
				"        «pairSites») ∧ " +
				"    finite(T) ∧ " +
				"    T ⊆ vec_plane ∧ " +
				"    S₁ ⊆ T ∧ " +
				"    S₂ ⊆ T ∧ " +
				"    (∀j:num. j < C.legs + F.context.legs ⇒ «legSites»(j) ∈ T)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			context cone_context.ConeContextFact[on.K],
			probe Fact,
		) {
			probeContext := cone_probe.ProbeContextOn.Read(probe)
			_, signAt := a.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeSign.Read(probe), "S₁")
			sign := a.Conjuncts(
				signAt,
				"the sign's sites lie in the plane",
				"and the sign is a symmetry of the probe's context")
			_, shearAt := a.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeShear.Read(probe), "S₂")
			shear := a.Conjuncts(
				shearAt,
				"the shear's sites lie in the plane",
				"and the shear restricts the pairs of bodies")
			probeAssignments := a.Have(
				"the probe has finitely many assignments, and at least one",
				"finite(cone_assignments(F.context)) ∧ cone_assignments(F.context) ≠ ∅",
				By(
					probeContext,
					cone_context.ConeAssignmentsFinite.At(K, ν, a.TermAs[ConeContext[A]]("F.context"))))
			_, zIn := a.ObtainAs[Fun[Nat, Nat]](
				"an assignment z of the probe",
				"∃z:(num → num). z ∈ cone_assignments(F.context)",
				BySets(probeAssignments),
				Named("z"))
			pairOfZ := a.Have(
				"so the pair (z, z) is a pair of the probe's assignments",
				",(z, z) ∈ «pairs»",
				BySets(zIn, pairs.Fst, pairs.Snd))
			pairsExist := a.Have(
				"so the probe has pairs of assignments",
				"«pairs» ≠ ∅",
				BySets(pairOfZ))
			pairsOfF := a.TermAs[Set[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]("«pairs»")
			probeSites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("F.context.site")
			pairSites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«pairSites»")
			signFinite := a.Have(
				"the sign's sites are finitely many",
				"finite(S₁)",
				By(
					a.Unfolded(sign[1], cone_restriction.ConeSymmetryDef),
					probeAssignments,
					At(
						truncation_restriction.TruncationRestrictionFiniteSites,
						K,
						ν,
						a.TermAs[Set[Fun[Nat, Real]]]("S₁"),
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(F.context)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(probe_neg(F, z))"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(z)"),
						probeSites,
						probeSites)))
			shearFinite := a.Have(
				"and so are the shear's",
				"finite(S₂)",
				By(
					shear[1],
					pairsExist,
					At(
						truncation_restriction.TruncationRestrictionFiniteSites,
						K,
						ν,
						a.TermAs[Set[Fun[Nat, Real]]]("S₂"),
						pairsOfF,
						a.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]](
							"λu:prod(num → num, num → num). "+
								"    site_juxtapose(field_ring(K), "+
								"        F.context.legs, "+
								"        F.context.body(fst(u)), "+
								"        F.context.body(probe_add(F, snd(u), fst(u))))"),
						a.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]](
							"λu:prod(num → num, num → num). "+
								"    site_juxtapose(field_ring(K), "+
								"        F.context.legs, "+
								"        F.context.body(fst(u)), "+
								"        F.context.body(snd(u)))"),
						pairSites,
						pairSites)))
			both := a.Have(
				"the sites of the two symmetries together are finite and lie in the plane",
				"finite(S₁ ∪ S₂) ∧ S₁ ∪ S₂ ⊆ vec_plane",
				BySets(signFinite, shearFinite, sign[0], shear[0], finite_set.FiniteUnion))
			legSites := a.Conjuncts(
				GroupPremises(
					context,
					probeContext,
					both,
					cone_context.ContextLegSites.At(
						K, ν, C, a.TermAs[ConeContext[A]]("F.context"), a.TermAs[Set[Fun[Nat, Real]]]("S₁ ∪ S₂"))),
				"with the sites of the legs they are finite",
				"they lie in the plane",
				"they hold the sites of the two symmetries",
				"the sites of C's legs",
				"and those of the probe's legs")
			finiteSites, sitesInPlane, holdsC, holdsProbe := legSites[0], legSites[1], legSites[3], legSites[4]
			attachedLegs := a.Have(
				"the attached legs are C's and then the probe's, so their sites lie among them",
				"∀j:num. j < C.legs + F.context.legs ⇒ «legSites»(j) ∈ «withLegs»(S₁ ∪ S₂)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"a leg of C",
						func(c *Argument, onC Fact) {
							c.Show(
								"at a site of C's legs",
								By(onC, holdsC.At(j)))
						})
					b.Otherwise(
						"a leg of the probe",
						func(c *Argument, offC Fact) {
							onF := c.Have(
								"j - C.legs is one of the probe's legs",
								"j - C.legs < F.context.legs",
								ByArith(offC, below))
							c.Show(
								"at a site of the probe's legs",
								By(offC, onF, holdsProbe.At(c.TermAs[Nat]("j - C.legs"))))
						})
				}))
			holds := a.Have(
				"each symmetry's sites lie among them",
				"S₁ ⊆ «withLegs»(S₁ ∪ S₂) ∧ S₂ ⊆ «withLegs»(S₁ ∪ S₂)",
				BySets())
			a.Take(a.TermAs[Set[Fun[Nat, Real]]]("S₁"))
			a.Take(a.TermAs[Set[Fun[Nat, Real]]]("S₂"))
			a.Take(a.TermAs[Set[Fun[Nat, Real]]]("«withLegs»(S₁ ∪ S₂)"))
			a.Show(
				"the two restrictions, and one finite set of sites of the plane holding their sites and the legs'",
				By(sign[1], shear[1], finiteSites, sitesInPlane, holds, attachedLegs))
		})
		mutual := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f g:((num → num) → num). " +
				"∀w:(num → num). " +
				"∀h:(num → (num → num) → num). " +
				"∀e:((num → num) → (num → num → num) → A).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
				"probe_argument(C, X, I, g)",
				"probe_occurrence(K, C, F, f, w, h, e)",
			},
			Conclusion: "∃T:set(num → real). " +
				"    T ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        T, " +
				"        cone_assignments(probe_attach(K, C, F, g)), " +
				"        «beside»(«sheared seeds»), " +
				"        «legSites», " +
				"        «beside»(«seeds»), " +
				"        «legSites») ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        T, " +
				"        cone_assignments(probe_attach(K, C, F, g)), " +
				"        «beside»(«seeds»), " +
				"        «legSites», " +
				"        «beside»(«sheared seeds»), " +
				"        «legSites»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			F *Expr[ConeProbe[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			w *Arrow[Nat, Nat],
			h *Arrow2[Nat, Fun[Nat, Nat], Nat],
			e *Arrow2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			context cone_context.ConeContextFact[on.K],
			probe, argumentF, argumentG, occurs Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			integral := a.Have(
				"one is integral",
				"ν(K.one) ≤ &0",
				ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
			occurrence := occurrenceClauses(a, occurs)
			probeContext := cone_probe.ProbeContextOn.Read(probe)
			assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(probe_attach(K, C, F, g))")
			read := a.Conjuncts(
				GroupPremises(probe, argumentF, argumentG, occurs, At(readings, K, ν, X, I, C, F, f, g, w, h, e)),
				"the occurrence's reading at an assignment of C is an assignment of the probe",
				"at an attached assignment the old part, the attached reading and "+
					"the occurrence's are assignments, and the sheared reading is the sum",
				"undoing the shear: -(-(s + ζ) + ζ) = s for the attached reading s and the occurrence's ζ")
			readingIn, atAttached, back := read[0], read[1], read[2]
			laws := probeAssignmentLaws(a, K, ν, X, I, F, probe)
			addClosed := a.Have(
				"the probe's sum keeps its assignments",
				Statement{
					Binders:    "∀a b:(num → num).",
					Hypotheses: []string{"a ∈ cone_assignments(F.context)", "b ∈ cone_assignments(F.context)"},
					Conclusion: "probe_add(F, b, a) ∈ cone_assignments(F.context)",
				},
				By(laws))
			negClosed := a.Have(
				"and so does its opposite",
				"∀z:(num → num). z ∈ cone_assignments(F.context) ⇒ probe_neg(F, z) ∈ cone_assignments(F.context)",
				By(laws))
			shearedReading := a.Have(
				"at an attached assignment the old part and the attached reading are "+
					"assignments, and the sheared reading is their sum with the occurrence's",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(probe_attach(K, C, F, g))"},
					Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ " +
						"«seeds»(x) ∈ cone_assignments(F.context) ∧ " +
						"«sheared seeds»(x) = probe_add(F, «seeds»(x), «reading»(«old»(x)))",
				},
				By(atAttached))
			_, _, T, placed := a.Unpack3As[Set[Fun[Nat, Real]], Set[Fun[Nat, Real]], Set[Fun[Nat, Real]]](
				GroupPremises(context, probe, At(sites, K, ν, X, I, C, F)),
				"S₁",
				"S₂",
				"T")
			onSites := a.Conjuncts(
				placed,
				"the sign is a symmetry of the probe's context on S₁",
				"the shear restricts the pairs of bodies on S₂",
				"T is finite",
				"it lies in the plane",
				"it holds the sign's sites",
				"the shear's sites",
				"and the attached legs' sites")
			signRestricts, shearRestricts, finiteT, inPlane, holdsSign, holdsShear, holdsLegs :=
				onSites[0], onSites[1], onSites[2], onSites[3], onSites[4], onSites[5], onSites[6]
			oldPart := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«old»")
			occurring := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«reading»")
			attachedSeeds := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«seeds»")
			shearedSeeds := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«sheared seeds»")
			probeContextTerm := a.TermAs[ConeContext[A]]("F.context")
			forward := a.Have(
				"the shear, read beside C along the occurrence, restricts the attached body to the sheared one",
				"truncation_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    cone_assignments(probe_attach(K, C, F, g)), "+
					"    «beside»(«sheared seeds»), "+
					"    «legSites», "+
					"    «beside»(«seeds»), "+
					"    «legSites»)",
				By(
					isField,
					integral,
					context,
					probeContext,
					addClosed,
					shearRestricts,
					occurrence.oneToOne,
					occurrence.legs,
					occurrence.factorIn,
					occurrence.factorReads,
					readingIn,
					occurrence.body,
					shearedReading,
					finiteT,
					holdsShear,
					holdsLegs,
					At(
						cone_restriction.ProbeOccurrenceLift,
						K,
						ν,
						a.TermAs[Set[Fun[Nat, Real]]]("S₂"),
						T,
						C,
						probeContextTerm,
						assignments,
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]]](
							"λa:(num → num). λb:(num → num). probe_add(F, b, a)"),
						oldPart,
						attachedSeeds,
						shearedSeeds,
						occurring,
						w,
						e)))
			negated := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
				"λx:(num → num). probe_neg(F, «sheared seeds»(x))")
			resheared := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
				"λx:(num → num). probe_add(F, probe_neg(F, «sheared seeds»(x)), «reading»(«old»(x)))")
			probeNeg := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λz:(num → num). probe_neg(F, z)")
			signed := a.Have(
				"the sign beside C restricts the sheared body to its opposite",
				"truncation_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    cone_assignments(probe_attach(K, C, F, g)), "+
					"    «beside»(λx:(num → num). probe_neg(F, «sheared seeds»(x))), "+
					"    «legSites», "+
					"    «beside»(«sheared seeds»), "+
					"    «legSites»)",
				By(
					isField,
					integral,
					context,
					probeContext,
					negClosed,
					signRestricts,
					atAttached,
					back,
					finiteT,
					holdsSign,
					holdsLegs,
					At(
						cone_restriction.ProbeBesideLift,
						K,
						ν,
						a.TermAs[Set[Fun[Nat, Real]]]("S₁"),
						T,
						C,
						probeContextTerm,
						assignments,
						probeNeg,
						oldPart,
						shearedSeeds,
						negated)))
			reshear := a.Have(
				"the shear beside C adds the occurrence's reading back",
				"truncation_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    cone_assignments(probe_attach(K, C, F, g)), "+
					"    «beside»( "+
					"        λx:(num → num). probe_add(F, probe_neg(F, «sheared seeds»(x)), «reading»(«old»(x)))), "+
					"    «legSites», "+
					"    «beside»(λx:(num → num). probe_neg(F, «sheared seeds»(x))), "+
					"    «legSites»)",
				By(
					isField,
					integral,
					context,
					probeContext,
					addClosed,
					shearRestricts,
					occurrence.oneToOne,
					occurrence.legs,
					occurrence.factorIn,
					occurrence.factorReads,
					readingIn,
					occurrence.body,
					atAttached,
					back,
					finiteT,
					holdsShear,
					holdsLegs,
					At(
						cone_restriction.ProbeOccurrenceLift,
						K,
						ν,
						a.TermAs[Set[Fun[Nat, Real]]]("S₂"),
						T,
						C,
						probeContextTerm,
						assignments,
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]]](
							"λa:(num → num). λb:(num → num). probe_add(F, b, a)"),
						oldPart,
						negated,
						resheared,
						occurring,
						w,
						e)))
			unsigned := a.Have(
				"and the sign again lands on the attached reading",
				"truncation_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    cone_assignments(probe_attach(K, C, F, g)), "+
					"    «beside»(«seeds»), "+
					"    «legSites», "+
					"    «beside»( "+
					"        λx:(num → num). probe_add(F, probe_neg(F, «sheared seeds»(x)), «reading»(«old»(x)))), "+
					"    «legSites»)",
				By(
					isField,
					integral,
					context,
					probeContext,
					negClosed,
					signRestricts,
					atAttached,
					back,
					finiteT,
					holdsSign,
					holdsLegs,
					At(
						cone_restriction.ProbeBesideLift,
						K,
						ν,
						a.TermAs[Set[Fun[Nat, Real]]]("S₁"),
						T,
						C,
						probeContextTerm,
						assignments,
						probeNeg,
						oldPart,
						resheared,
						attachedSeeds)))
			backward := a.Have(
				"so the sheared body restricts the attached one",
				"truncation_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    cone_assignments(probe_attach(K, C, F, g)), "+
					"    «beside»(«seeds»), "+
					"    «legSites», "+
					"    «beside»(«sheared seeds»), "+
					"    «legSites»)",
				By(signed, reshear, unsigned, truncation_restriction.TruncationRestrictionCompose))
			a.Take(T)
			a.Show(
				"on T, a set of sites of the plane, each body restricts the other",
				By(inPlane, forward, backward))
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
			f, g *Arrow[Fun[Nat, Nat], Nat],
			w *Arrow[Nat, Nat],
			h *Arrow2[Nat, Fun[Nat, Nat], Nat],
			e *Arrow2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context cone_context.ConeContextFact[on.K],
			probe, argumentF, argumentG, occurs Fact,
		) {
			occurrence := occurrenceClauses(a, occurs)
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			port, portGroup, groups :=
				cone_probe.ProbeHasPort.Read(probe),
				cone_probe.ProbePortGroup.Read(probe),
				cone_probe.ProbeGroupsAbelian.Read(probe)
			attach := a.TermAs[ConeContext[A]]("probe_attach(K, C, F, g)")
			groupX := a.Have(
				"X is a group, the port's",
				"group_on(X)",
				By(
					Normalized,
					groups.At(a.TermAs[Nat]("0")),
					port,
					portGroup,
					abelian_group.GroupOn.At(a.TermAs[GroupOps[Nat]]("F.group(0)"))))
			product := a.Have(
				"the product of g and f is an argument of the probe",
				"probe_argument(C, X, I, λx:(num → num). X.mul(g(x), f(x)))",
				By(groupX, argumentF, argumentG, At(cone_probe.ProbeArgumentProduct, C, X, I, f, g)))
			attached := a.Have(
				"the attached context is a context",
				"cone_context_on(K, ν, probe_attach(K, C, F, g))",
				By(
					valuation,
					context,
					argumentG,
					probe,
					cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, F, g),
					cone_context.ConeExtensionContext.At(K, ν, C, attach, a.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
			shearedContext := a.Have(
				"the sheared context is a context: it is the attached "+
					"context of the product, its seeds shifted by h",
				"cone_context_on(K, ν, «sheared»)",
				By(
					functional,
					context,
					probe,
					product,
					occurrence.seeds,
					At(
						ProbeSeedShift,
						K,
						ν,
						p,
						X,
						I,
						C,
						F,
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). X.mul(g(x), f(x))"),
						h)))
			T, mutually := a.UnpackAs[Set[Fun[Nat, Real]]](
				GroupPremises(
					valuation,
					context,
					probe,
					argumentF,
					argumentG,
					occurs,
					At(mutual, K, ν, X, I, C, F, f, g, w, h, e)),
				"T")
			restricts := a.Conjuncts(
				mutually,
				"T lies in the plane",
				"the shear restricts the attached body to the sheared one",
				"and the sheared body restricts the attached one")
			inPlane, forward, backward := restricts[0], restricts[1], restricts[2]
			onBodies := func(restriction Fact) Fact {
				return a.Simplified(
					restriction,
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef))
			}
			bodies := a.Have(
				"read as the contexts' bodies, the two restrictions",
				"truncation_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    cone_assignments(probe_attach(K, C, F, g)), "+
					"    λx:(num → num). «sheared».body(x), "+
					"    «sheared».site, "+
					"    λx:(num → num). probe_attach(K, C, F, g).body(x), "+
					"    probe_attach(K, C, F, g).site) ∧ "+
					"truncation_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    cone_assignments(«sheared»), "+
					"    λx:(num → num). probe_attach(K, C, F, g).body(x), "+
					"    probe_attach(K, C, F, g).site, "+
					"    λx:(num → num). «sheared».body(x), "+
					"    «sheared».site)",
				Simp(
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_context.ConeBodyDef),
					Fwd(cone_context.ConeSiteDef),
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef)),
				By(onBodies(forward), onBodies(backward)))
			d := cone_probe.AttachClauses(a, cone_probe.ProbeAttachData.At(K, C, F, g))
			fields := a.Have(
				"the sheared context has the attached context's variables",
				"«sheared».arity = probe_attach(K, C, F, g).arity ∧ "+
					"(∀i:num. "+
					"    «sheared».alphabet(i) = probe_attach(K, C, F, g).alphabet(i) ∧ "+
					"    «sheared».sector(i) = probe_attach(K, C, F, g).sector(i))",
				By(d.Arity, d.Alphabet, d.Sector))
			toSheared := a.Have(
				"the sheared value is at most the attached one",
				"cone_value(K, p, «sheared») ≤ cone_value(K, p, probe_attach(K, C, F, g))",
				By(
					functional,
					attached,
					shearedContext,
					fields,
					inPlane,
					bodies,
					cone_restriction.ConeValueRestriction.At(
						K, ν, p, attach, a.TermAs[ConeContext[A]]("«sheared»"), T)))
			toAttached := a.Have(
				"and the attached value at most the sheared one",
				"cone_value(K, p, probe_attach(K, C, F, g)) ≤ cone_value(K, p, «sheared»)",
				By(
					functional,
					attached,
					shearedContext,
					fields,
					inPlane,
					bodies,
					cone_restriction.ConeValueRestriction.At(
						K, ν, p, a.TermAs[ConeContext[A]]("«sheared»"), attach, T)))
			a.Show(
				"so the two values are one",
				By(toSheared, toAttached, real_construction.LessEqAntisym))
		})
	}),
})}

// probeAssignmentLaws states that the assignments of the probe F are closed under its sum and its
// opposite, with the two identities -(z + d) + d = -z and -(-z) = z.
func probeAssignmentLaws(
	a *Argument,
	K *Expr[FieldOps[A]],
	ν *Arrow[A, Real],
	X *Expr[GroupOps[Nat]],
	I *Expr[Prod[Real, Real]],
	F *Expr[ConeProbe[A]],
	probe Fact,
) Fact {
	return a.Have(
		"the probe's assignments form a group",
		Statement{
			Binders:    "∀z d:(num → num).",
			Hypotheses: []string{"z ∈ cone_assignments(F.context)", "d ∈ cone_assignments(F.context)"},
			Conclusion: "probe_add(F, z, d) ∈ cone_assignments(F.context) ∧ " +
				"probe_neg(F, z) ∈ cone_assignments(F.context) ∧ " +
				"probe_add(F, probe_neg(F, probe_add(F, z, d)), d) = probe_neg(F, z) ∧ " +
				"probe_neg(F, probe_neg(F, z)) = z",
		},
		Derive(func(b *Argument) {
			z := b.FixAs[Fun[Nat, Nat]]("z")
			d := b.FixAs[Fun[Nat, Nat]]("d")
			both := b.Assume()
			b.Show(
				"the laws of each variable's group",
				By(probe, both, At(cone_probe.ProbeAssignmentGroup, K, ν, X, I, F, z, d)))
		}))
}
