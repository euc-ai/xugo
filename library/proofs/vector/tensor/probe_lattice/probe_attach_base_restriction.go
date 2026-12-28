package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeAttachBaseRestriction — a restriction through truncations of the base bodies lifts
// when the same probe is attached at the same argument. The old legs retain their sites,
// and the probe contributes the same coefficient on the remaining legs on either side.
// The map «old» restricts an assignment to its first C.arity coordinates.
// Adjoin the sites of both blocks to the original finite set.
var ProbeAttachBaseRestriction = probeAttachBaseRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachBaseRestriction",
	Key:  "prop_78bb86d86f4b28c9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"D.arity = C.arity",
			"D.legs = C.legs",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"cone_assignments(D) = cone_assignments(C)",
			"D.site = C.site",
			"finite(S)",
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
			"    finite(T) ∧ " +
			"    T ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        T, " +
			"        cone_assignments(«source»), " +
			"        λx:(num → num). «target».body(x), " +
			"        «target».site, " +
			"        λx:(num → num). «source».body(x), " +
			"        «source».site)",
		Abbrev: Abbrev{
			{Name: "source", Text: "probe_attach(K, C, F, f)"},
			{Name: "target", Text: "probe_attach(K, D, F, f)"},
			{Name: "probe assignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), x(C.arity + i - 1))"},
			{Name: "factor", Text: "λx:(num → num). λy:(num → num → num). " +
				"    F.context.body(«probe assignment»(x)).coeff(λj:num. y(C.legs + j))"},
			{Name: "sites", Text: "S ∪ " +
				"image(C.site, {j:num | j < C.legs}) ∪ " +
				"image(F.context.site, {j:num | j < F.context.legs})"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		C, D *Expr[ConeContext[A]],
		contextC, contextD cone_context.ConeContextFact[on.K],
		arity, legs, assignments, sites Fact,
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		probe Fact,
		f *Arrow[Fun[Nat, Nat], Nat],
		argument Fact,
		S *Expr[Set[Fun[Nat, Real]]],
		finiteS, inPlane, restricted Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		oneIntegral := a.Have(
			"one is integral",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		parts := a.Have(
			"an assignment splits into the old assignment and the probe assignment",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«source»)"},
				Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ «probe assignment»(x) ∈ cone_assignments(F.context)",
			},
			By(probe, argument, cone_probe.ProbeAttachParts))
		attached := a.Have(
			"attaching the probe extends the source context",
			"cone_context_on(K, ν, «source»)",
			By(
				valuation,
				contextC,
				probe,
				argument,
				cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, F, f),
				cone_context.ConeExtensionContext))
		coefficients := a.Have(
			"the old coefficients belong to K",
			"∀e:(num → num). ∀y:(num → num → num). e ∈ cone_assignments(C) ⇒ C.body(e).coeff(y) ∈ K.carrier",
			By(isField, contextC, cone_context.ConeCoeffInField))
		probeContext := cone_probe.ProbeContextOn.Read(probe)
		factorIn := a.Have(
			"the factor on the remaining legs is a coefficient of the probe",
			"∀e:(num → num). ∀y:(num → num → num). e ∈ cone_assignments(«source») ⇒ «factor»(e, y) ∈ K.carrier",
			By(isField, probeContext, parts, cone_context.ConeCoeffInField))

		source := cone_probe.AttachClauses(a, cone_probe.ProbeAttachData.At(K, C, F, f))
		target := cone_probe.ProbeAttachData.At(K, D, F, f)
		sameSites := a.Have(
			"the two blocks have the same sites on both sides",
			"«target».site = «source».site",
			Funext(),
			By(source.Site, target, legs, sites))
		placement := a.Have(
			"the old legs keep their indices and sites",
			"∀j:num. j < C.legs ⇒ j < «source».legs ∧ «source».site(j) = C.site(j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				old := b.Assume()
				b.Show(
					"the probe follows the old legs",
					ByArith(source.Legs, old, source.Site.At(j)))
			}))
		off := a.Have(
			"past the two blocks only the zero label remains",
			Statement{
				Binders:    "∀e:(num → num). ∀k:num.",
				Hypotheses: []string{"e ∈ cone_assignments(«source»)", "«source».legs ≤ k"},
				Conclusion: "«source».body(e).labels(k) = {λk:num. 0}",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				k := b.FixAs[Nat]("k")
				given := b.Assume()
				b.Show(
					"the source body is trivial past its legs",
					ByArith(
						attached,
						given,
						cone_context.ConeBodyOffLegs.At(K, ν, b.TermAs[ConeContext[A]]("«source»"), e, k)))
			}))
		targetLabels := a.Have(
			"the target splits its labels at the same leg count as the source",
			"∀x:(num → num). ∀j:num. "+
				"    «target».body(x).labels(j) = "+
				"    COND(j < C.legs, "+
				"        D.body(«old»(x)).labels(j), "+
				"        F.context.body(«probe assignment»(x)).labels(j - C.legs))",
			By(legs, arity, target))
		sameLabels := a.Have(
			"outside the old block both bodies take their labels from the probe",
			Statement{
				Binders:    "∀e:(num → num). ∀k:num.",
				Hypotheses: []string{"e ∈ cone_assignments(«source»)", "∀j:num. j < C.legs ⇒ k ≠ j"},
				Conclusion: "«target».body(e).labels(k) = «source».body(e).labels(k)",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				k := b.FixAs[Nat]("k")
				outside := b.Assume()
				b.Show(
					"both read the probe at the same shifted index",
					ByArith(outside, source.Labels.At(e, k), targetLabels.At(e, k)))
			}))

		targetBody := a.Have(
			"the same probe assignment supplies the second block of the target",
			"∀x:(num → num). "+
				"    «target».body(x) = "+
				"    site_juxtapose(field_ring(K), "+
				"        C.legs, "+
				"        D.body(«old»(x)), "+
				"        F.context.body(«probe assignment»(x)))",
			By(legs, arity, target))
		sourceFactor := a.Have(
			"the source factors into the old body of C and the probe",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(«source»)"},
				Conclusion: "site_factor_form(field_ring(K), " +
					"    «source».body(e), " +
					"    C.body(«old»(e)), " +
					"    λj:num. j, " +
					"    C.legs, " +
					"    «factor»(e))",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				assignment := b.Assume()
				tail := b.Have(
					"C carries only the zero label beyond the old legs",
					"∀j:num. C.legs ≤ j ⇒ C.body(«old»(e)).labels(j) = {λk:num. 0}",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						past := d.Assume()
						d.Show(
							"the old part is an assignment of C",
							ByArith(
								contextC,
								assignment,
								past,
								parts.At(e),
								cone_context.ConeBodyOffLegs.At(K, ν, C, d.TermAs[Fun[Nat, Nat]]("«old»(e)"), j)))
					}))
				b.Show(
					"the first factor of the juxtaposition is the body of C",
					By(
						tail,
						source.Body.At(e),
						index_placement.SiteFactorFormJuxtaposeFirst.At(
							b.TermAs[module_record.RingOps[A]]("field_ring(K)"),
							b.TermAs[Nat]("C.legs"),
							b.TermAs[SiteTensor[A, Nat]]("C.body(«old»(e))"),
							b.TermAs[SiteTensor[A, Nat]]("F.context.body(«probe assignment»(e))"))))
			}))
		targetFactor := a.Have(
			"the target has the same probe factor beside D",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(«source»)"},
				Conclusion: "site_factor_form(field_ring(K), " +
					"    «target».body(e), " +
					"    D.body(«old»(e)), " +
					"    λj:num. j, " +
					"    C.legs, " +
					"    «factor»(e))",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				assignment := b.Assume()
				tail := b.Have(
					"D carries only the zero label beyond the old legs",
					"∀j:num. C.legs ≤ j ⇒ D.body(«old»(e)).labels(j) = {λk:num. 0}",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						past := d.Assume()
						d.Show(
							"D has the same assignments and leg count as C",
							ByArith(
								contextD,
								assignment,
								past,
								parts.At(e),
								assignments,
								legs,
								cone_context.ConeBodyOffLegs.At(K, ν, D, d.TermAs[Fun[Nat, Nat]]("«old»(e)"), j)))
					}))
				b.Show(
					"the first factor of the juxtaposition is the body of D",
					By(
						tail,
						targetBody.At(e),
						index_placement.SiteFactorFormJuxtaposeFirst.At(
							b.TermAs[module_record.RingOps[A]]("field_ring(K)"),
							b.TermAs[Nat]("C.legs"),
							b.TermAs[SiteTensor[A, Nat]]("D.body(«old»(e))"),
							b.TermAs[SiteTensor[A, Nat]]("F.context.body(«probe assignment»(e))"))))
			}))

		legSites := a.Conjuncts(
			GroupPremises(
				contextC,
				probeContext,
				finiteS,
				inPlane,
				cone_context.ContextLegSites.At(K, ν, C, a.TermAs[ConeContext[A]]("F.context"), S)),
			"adjoining the sites of C and the probe gives a finite set",
			"this set lies in the plane",
			"it contains S",
			"it contains every site of C",
			"and it contains every site of the probe")
		finiteT, planeT, holdsS, holdsC, holdsProbe :=
			legSites[0], legSites[1], legSites[2], legSites[3], legSites[4]
		covers := a.Have(
			"the enlarged set covers every leg after attachment",
			"∀k:num. k < «source».legs ⇒ «source».site(k) ∈ «sites»",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				leg := b.Assume()
				b.Cases(b.TermAs[Bool]("k < C.legs"))
				b.When(
					"an old leg",
					func(d *Argument, old Fact) {
						d.Show(
							"its site belongs to the image of the sites of C",
							By(old, placement.At(k), holdsC.At(k)))
					})
				b.Otherwise(
					"a leg of the probe",
					func(d *Argument, later Fact) {
						d.Show(
							"subtracting the old leg count gives its index in the probe",
							ByArith(later, leg, source.Legs, source.Site.At(k), holdsProbe.At(d.TermAs[Nat]("k - C.legs"))))
					})
			}))
		base := a.Simplified(restricted, Fwd(sites))
		T := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
		a.Take(T)
		a.Show(
			"lift the restriction along the old assignment with the common probe factor",
			sameSites.Rw(),
			By(
				finiteT,
				planeT,
				isField,
				oneIntegral,
				base,
				parts,
				sourceFactor,
				targetFactor,
				cone_context.ConeOneFormat.Read(attached),
				coefficients,
				placement,
				off,
				sameLabels,
				factorIn,
				holdsS,
				covers,
				truncation_restriction.TruncationRestrictionFactor.At(K, ν, S, T,
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«source»)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("C.body"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("D.body"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«source».body"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«target».body"),
					a.TermAs[Fun2[Nat, Nat, Real]]("C.site"),
					a.TermAs[Fun2[Nat, Nat, Real]]("«source».site"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«old»"),
					a.TermAs[Fun[Nat, Nat]]("λj:num. j"),
					a.TermAs[Nat]("C.legs"),
					a.TermAs[Nat]("«source».legs"),
					a.TermAs[Fun2[Fun[Nat, Nat], Op[Nat], A]]("«factor»"))))
	}),
})}
