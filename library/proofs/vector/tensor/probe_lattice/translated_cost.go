// translated_cost.go — a probe moved along the vertical axis: moved by the origin it is itself, and
// the cost of its reading is convex in the height it is moved by.
//
// The shifts of a probe by its assignments are restrictions on one finite set of sites.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeTranslateOrigin — moving a probe by the origin, the point of height zero on the vertical
// axis, leaves it unchanged: every site moves by zero, and a probe is its context and its groups.
var ProbeTranslateOrigin = probeTranslateOriginThm{family.Add(registry.ProofEntry{
	Name: "ProbeTranslateOrigin",
	Key:  "prop_4654d012425e264d",
	Build: family.Theorem("∀F:cone_probe(A). probe_translate(F, depth_site(&0)) = F",
		func(a *Argument, F *Expr[ConeProbe[A]]) {
			unmoved := a.Have(
				"every site moves by zero",
				"(λj:num. λk:num. F.context.site(j, k) + depth_site(&0)(k)) = F.context.site",
				Funext(),
				Unfold(plane_sector.DepthSiteDef),
				ByArith())
			a.Show(
				"so the moved probe has the context and the groups of F",
				By(
					unmoved,
					cone_probe.ProbeTranslateDef,
					cone_translation.ConeTranslateDef,
					cone_context.ConePlaceDef,
					cone_probe.ConeProbeData.Ext,
					cone_context.ConeContextData.Ext,
					cone_probe.ProbeContextDef,
					cone_probe.ProbeGroupDef))
		}),
})}

// ProbeTranslateCostConvex — the cost of a reading at a probe moved by t along the vertical axis is
// convex in t. Attaching the moved probe is attaching the probe with its legs moved, and the legs
// moved to a weighted height are the weighted moved legs, so the value with the reading attached
// is convex in t (ConeValueConvex). The seeds of the moved probe are its seeds moved, whose value
// grows by t times a fixed rate (ConeValueTranslation, ConeWidthSumScale), and the value of the
// context does not move: the cost is a convex function less an affine one.
var ProbeTranslateCostConvex = probeTranslateCostConvexThm{family.Add(registry.ProofEntry{
	Name: "ProbeTranslateCostConvex",
	Key:  "prop_694bbaeeb096b7d9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "real_convex_on(𝕌, λt:real. probe_cost(K, p, C, probe_translate(F, depth_site(t)), f))",
		Abbrev: Abbrev{
			// The sites of the reading attached at F moved by (0, t): the legs of C stay, the legs of
			// F move.
			{Name: "moved", Text: "λt:real. λj:num. " +
				"    COND(j < C.legs, C.site(j), λk:num. F.context.site(j - C.legs, k) + depth_site(t)(k))"},
			// The rate at which the seed value grows with the height the probe is moved by.
			{Name: "rate", Text: "cone_width(probe_seeds(F), {depth_site(&1)})"},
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
		f *Arrow[Fun[Nat, Nat], Nat],
		functional, context, probe, argument Fact,
	) {
		weighted := a.Have(
			"the point of the vertical axis at a weighted height is the weighted point",
			"∀x y t:real. ∀k:num. "+
				"    depth_site(t * x + (&1 - t) * y)(k) = t * depth_site(x)(k) + (&1 - t) * depth_site(y)(k)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("x")
				b.FixAs[Real]("y")
				b.FixAs[Real]("t")
				b.FixAs[Nat]("k")
				b.Show(
					"both read the weighted height at the index 1 and zero elsewhere",
					Unfold(plane_sector.DepthSiteDef),
					ByArith())
			}))
		scaled := a.Have(
			"the point at the height t is t times the point at the height one",
			"∀t:real. (λk:num. t * depth_site(&1)(k)) = depth_site(t)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("t")
				b.Show(
					"coordinate by coordinate",
					Funext(),
					Unfold(plane_sector.DepthSiteDef),
					ByArith())
			}))

		// The value with the reading attached, convex in the height.
		placed := a.Have(
			"attaching the moved probe is attaching the probe with its legs moved",
			"∀t:real. "+
				"    probe_attach(K, C, probe_translate(F, depth_site(t)), f) = "+
				"    cone_place(probe_attach(K, C, F, f), «moved»(t))",
			Derive(func(b *Argument) {
				b.FixAs[Real]("t")
				b.Show(
					"the two records agree field by field",
					Simp(
						Fwd(cone_probe.ProbeAttachDef),
						Fwd(cone_probe.ProbeTranslateDef),
						Fwd(cone_translation.ConeTranslateDef),
						Fwd(cone_context.ConePlaceDef),
						Fwd(cone_probe.ProbeContextDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef),
						Fwd(cone_context.ConeSectorDef),
						Fwd(cone_context.ConeLegsDef),
						Fwd(cone_context.ConeSiteDef),
						Fwd(cone_context.ConeBodyDef)),
					Refl())
			}))
		mixed := a.Have(
			"the legs moved to a weighted height are the weighted moved legs",
			"∀x y t:real. "+
				"    (λj:num. λk:num. (&1 - t) * «moved»(y, j, k) + t * «moved»(x, j, k)) = "+
				"    «moved»(t * x + (&1 - t) * y)",
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				y := b.FixAs[Real]("y")
				t := b.FixAs[Real]("t")
				b.Do(Funext())
				b.FixAs[Nat]("j")
				k := b.FixAs[Nat]("k")
				b.Cases(b.TermAs[Bool]("j < C.legs"))
				b.When(
					"a leg of C stays at its site",
					func(c *Argument, ofC Fact) {
						c.Show(
							"its site weighted with itself",
							ByArith(ofC))
					})
				b.Otherwise(
					"a leg of the probe moves by the weighted height",
					func(c *Argument, ofF Fact) {
						c.Show(
							"its site plus the weighted point of the axis",
							ByArith(ofF, weighted.At(x, y, t, k)))
					})
			}))
		attached := a.Have(
			"the context with the reading attached is a context",
			"cone_context_on(K, ν, probe_attach(K, C, F, f))",
			By(
				tensor_functional.TensorFunctionalValuation.Read(functional),
				context,
				probe,
				argument,
				cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, F, f),
				cone_context.ConeExtensionContext))
		inPlane := a.Have(
			"at every height the moved legs lie in the plane",
			"∀t:real. ∀j:num. j < probe_attach(K, C, F, f).legs ⇒ «moved»(t, j) ∈ vec_plane",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				j := b.FixAs[Nat]("j")
				leg := b.Assume()
				b.Cases(b.TermAs[Bool]("j < C.legs"))
				b.When(
					"a leg of C stays at its site",
					func(c *Argument, ofC Fact) {
						c.Show(
							"a site of C",
							By(ofC, At(cone_context.ConeLegsInPlane.Read(context), j)))
					})
				b.Otherwise(
					"a leg of the probe moves by (0, t)",
					func(c *Argument, ofF Fact) {
						probeLeg := c.Have(
							"it is the leg j − C.legs of the probe",
							"j - C.legs < F.context.legs",
							ByArith(ofF, leg, cone_probe.AttachClauses(c, cone_probe.ProbeAttachData.At(K, C, F, f)).Legs))
						c.Show(
							"a site of the probe plus a point of the plane",
							By(
								ofF,
								probeLeg,
								At(plane_sector.DepthSiteInPlane, t),
								At(
									cone_context.ConeLegsInPlane.Read(cone_probe.ProbeContextOn.Read(probe)),
									c.TermAs[Nat]("j - C.legs")),
								At(
									euclidean.PlaneAdd,
									c.TermAs[Fun[Nat, Real]]("F.context.site(j - C.legs)"),
									c.TermAs[Fun[Nat, Real]]("depth_site(t)"))))
					})
			}))
		attachedConvex := a.Have(
			"so the value with the reading attached is convex in the height",
			Statement{
				Binders:    "∀x y t:real.",
				Hypotheses: []string{"&0 ≤ t", "t ≤ &1"},
				Conclusion: "cone_value(K, " +
					"    p, " +
					"    probe_attach(K, C, probe_translate(F, depth_site(t * x + (&1 - t) * y)), f)) ≤ " +
					"t * cone_value(K, p, probe_attach(K, C, probe_translate(F, depth_site(x)), f)) + " +
					"(&1 - t) * cone_value(K, p, probe_attach(K, C, probe_translate(F, depth_site(y)), f))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				y := b.FixAs[Real]("y")
				t := b.FixAs[Real]("t")
				weight := b.Assume()
				b.Show(
					"the value at the weighted moved legs is at most the weighted values (ConeValueConvex)",
					Simp(Fwd(placed)),
					ByArith(
						inPlane,
						mixed.At(x, y, t),
						weight,
						attached,
						functional,
						cone_translation.ConeValueConvex.At(
							K,
							ν,
							p,
							b.TermAs[ConeContext[A]]("probe_attach(K, C, F, f)"),
							b.TermAs[Fun2[Nat, Nat, Real]]("«moved»(y)"),
							b.TermAs[Fun2[Nat, Nat, Real]]("«moved»(x)"),
							t)))
			}))

		// The seed value, affine in the height.
		seeds := a.Have(
			"the seeds of F are a context",
			"cone_context_on(K, ν, probe_seeds(F))",
			By(probe, cone_probe.ProbeSeedsContext))
		seedsAffine := a.Have(
			"the seed value of the moved probe grows by the height times the rate",
			"∀t:real. "+
				"    probe_seed_value(K, p, probe_translate(F, depth_site(t))) = "+
				"    probe_seed_value(K, p, F) + t * «rate»",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				movedSeeds := b.Have(
					"the seeds of the moved probe are the seeds moved",
					"probe_seeds(probe_translate(F, depth_site(t))) = cone_translate(probe_seeds(F), depth_site(t))",
					Simp(
						Fwd(cone_probe.ProbeSeedsDef),
						Fwd(cone_probe.ProbeTranslateDef),
						Fwd(cone_translation.ConeTranslateDef),
						Fwd(cone_context.ConePlaceDef)),
					Refl())
				seedContext := b.TermAs[ConeContext[A]]("probe_seeds(F)")
				b.Show(
					"moving the seeds by (0, t) adds the widths of (0, t), t times those of (0, 1)",
					ByArith(
						movedSeeds,
						scaled.At(t),
						At(plane_sector.DepthSiteInPlane, t),
						seeds,
						functional,
						cone_translation.ConeValueTranslation.At(
							K, ν, p, seedContext, b.TermAs[Fun[Nat, Real]]("depth_site(t)")),
						At(
							cone_translation.ConeWidthSumScale,
							K,
							ν,
							seedContext,
							t,
							b.TermAs[Fun[Nat, Real]]("depth_site(&1)")),
						cone_probe.ProbeSeedValueDef))
			}))

		a.Show(
			"the cost is the attached value less the value of C and the seed value, convex less affine",
			Unfold(real_convex.RealConvexOnDef),
			Derive(func(b *Argument) {
				x := b.FixAs[Real]("x")
				y := b.FixAs[Real]("y")
				t := b.FixAs[Real]("t")
				weight := b.Assume()
				height := b.TermAs[Real]("t * x + (&1 - t) * y")
				b.Show(
					"the cost at the weighted height is at most the weighted costs",
					ByArith(
						weight,
						attachedConvex.At(x, y, t),
						seedsAffine.At(x),
						seedsAffine.At(y),
						seedsAffine.At(height),
						cone_probe.ProbeCostDef.At(K, p, C, b.TermAs[ConeProbe[A]]("probe_translate(F, depth_site(x))"), f),
						cone_probe.ProbeCostDef.At(K, p, C, b.TermAs[ConeProbe[A]]("probe_translate(F, depth_site(y))"), f),
						cone_probe.ProbeCostDef.At(
							K,
							p,
							C,
							b.TermAs[ConeProbe[A]]("probe_translate(F, depth_site(t * x + (&1 - t) * y))"),
							f)))
			}))
	}),
})}

// ProbeShiftSites — the shifts of a probe by its assignments are symmetries of its context on one
// finite set of sites of the plane. The shift by each assignment d is a symmetry on some set of
// sites of the plane (probe_on): choose one for each d, finite as the set of sites of a restriction
// through truncations is (TruncationRestrictionFiniteSites). The probe has finitely many
// assignments, so the union of the chosen sets is a finite set of sites of the plane, and each shift
// is a symmetry on it (TruncationRestrictionSites).
var ProbeShiftSites = probeShiftSitesThm{family.Add(registry.ProofEntry{
	Name: "ProbeShiftSites",
	Key:  "prop_6d450305ec2fcc75",
	Reading: "The shifts of a probe by its assignments are symmetries " +
		"of its context on one finite set of sites of the plane.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, F)",
		},
		Conclusion: "∃Z:set(num → real). " +
			"    finite(Z) ∧ Z ⊆ vec_plane ∧ (∀d:(num → num). d ∈ cone_assignments(F.context) ⇒ «shift»(Z, d))",
		Abbrev: Abbrev{
			// The shift of F by the assignment d is a symmetry of F's context on the sites S.
			{Name: "shift", Text: "λS:set(num → real). λd:(num → num). " +
				"    cone_symmetry(K, ν, S, F.context, λz:(num → num). probe_add(F, z, d))"},
			// A set of sites of the plane on which the shift by d is a restriction, chosen.
			{Name: "sitesOf", Text: "λd:(num → num). εS:set(num → real). S ⊆ vec_plane ∧ «shift»(S, d)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		probe Fact,
	) {
		assignments := a.Conjuncts(
			cone_context.ConeAssignmentsFinite.Read(cone_probe.ProbeContextOn.Read(probe)),
			"the probe has finitely many assignments",
			"and some")
		gathered := a.Have(
			"sets of sites chosen for the shifts gather into one finite set of the plane",
			Statement{
				Binders: "∀σ:((num → num) → set(num → real)).",
				Hypotheses: []string{
					"∀d:(num → num). d ∈ cone_assignments(F.context) ⇒ σ(d) ⊆ vec_plane ∧ «shift»(σ(d), d)",
				},
				Conclusion: "∃Z:set(num → real). " +
					"    finite(Z) ∧ Z ⊆ vec_plane ∧ (∀d:(num → num). d ∈ cone_assignments(F.context) ⇒ «shift»(Z, d))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Fun[Nat, Nat], Set[Fun[Nat, Real]]]]("σ")
				chosen := b.Assume()
				finiteSites := b.Have(
					"each chosen set is finite, the set of sites of a symmetry",
					"∀d:(num → num). d ∈ cone_assignments(F.context) ⇒ finite(σ(d))",
					Derive(func(c *Argument) {
						d := c.FixAs[Fun[Nat, Nat]]("d")
						assignment := c.Assume()
						shifted := c.Conjuncts(
							GroupPremises(assignment, chosen.At(d)),
							"σ(d) lies in the plane",
							"the shift by d is a symmetry on σ(d)")
						c.Show(
							"a symmetry on σ(d) restricts through truncations there, on the probe's assignments",
							By(
								c.Unfolded(shifted[1], cone_restriction.ConeSymmetryDef),
								assignments[1],
								truncation_restriction.TruncationRestrictionFiniteSites))
					}))
				finiteUnion := b.Have(
					"so their union is finite",
					"finite(⋃image(σ, cone_assignments(F.context)))",
					By(
						finiteSites,
						assignments[0],
						finite_set.FiniteImage,
						finite_set.FiniteFiniteUnions,
						set_image.ForallInImage))
				inPlane := b.Have(
					"and lies in the plane",
					"⋃image(σ, cone_assignments(F.context)) ⊆ vec_plane",
					BySets(chosen))
				shifts := b.Have(
					"each shift is a symmetry on the union, which holds the set chosen for it",
					Statement{
						Binders:    "∀d:(num → num).",
						Hypotheses: []string{"d ∈ cone_assignments(F.context)"},
						Conclusion: "«shift»(⋃image(σ, cone_assignments(F.context)), d)",
					},
					Derive(func(c *Argument) {
						d := c.FixAs[Fun[Nat, Nat]]("d")
						assignment := c.Assume()
						within := c.Have(
							"the set chosen for d lies in the union",
							"σ(d) ⊆ ⋃image(σ, cone_assignments(F.context))",
							BySets(assignment))
						shifted := c.Conjuncts(
							GroupPremises(assignment, chosen.At(d)),
							"σ(d) lies in the plane",
							"the shift by d is a symmetry on σ(d)")
						c.Show(
							"a symmetry on the chosen set is one on the finite union",
							Unfold(cone_restriction.ConeSymmetryDef),
							By(
								c.Unfolded(shifted[1], cone_restriction.ConeSymmetryDef),
								within,
								finiteUnion,
								truncation_restriction.TruncationRestrictionSites))
					}))
				b.Take(b.TermAs[Set[Fun[Nat, Real]]]("⋃image(σ, cone_assignments(F.context))"))
				b.Show(
					"the union is a finite set of sites of the plane on which each shift is a symmetry",
					By(finiteUnion, inPlane, shifts))
			}))
		chosen := a.Have(
			"for each assignment d the chosen set of sites lies in the plane, the shift by d a symmetry on it",
			Statement{
				Binders:    "∀d:(num → num).",
				Hypotheses: []string{"d ∈ cone_assignments(F.context)"},
				Conclusion: "«sitesOf»(d) ⊆ vec_plane ∧ «shift»(«sitesOf»(d), d)",
			},
			By(cone_probe.ProbeShift.Read(probe)))
		a.Show(
			"so the sets chosen for the shifts gather into one",
			By(gathered.At(a.TermAs[Fun[Fun[Nat, Nat], Set[Fun[Nat, Real]]]]("«sitesOf»")), chosen))
	}),
})}

// ProbeTranslateShiftSites — translated by a vector v, a probe's shifts are symmetries on the sites
// moved by v. The translation keeps the variables, the groups and the body and moves every site by v;
// a restriction through truncations carries over to translated sites
// (truncation_restriction.TruncationRestrictionTranslateSites).
var ProbeTranslateShiftSites = probeTranslateShiftSitesThm{family.Add(registry.ProofEntry{
	Name:    "ProbeTranslateShiftSites",
	Key:     "prop_bee68a4cd15b3595",
	Reading: "Translated by a vector, a probe's shifts are symmetries on its sites so translated.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀F:cone_probe(A). " +
			"∀Z:set(num → real). " +
			"∀v:(num → real). " +
			"∀d:(num → num).",
		Hypotheses: []string{
			"∀e:(num → num). e ∈ cone_assignments(F.context) ⇒ «shift»(F, Z, e)",
			"d ∈ cone_assignments(probe_translate(F, v).context)",
		},
		Conclusion: "«shift»(probe_translate(F, v), image(λz:(num → real). λk:num. z(k) + v(k), Z), d)",
		Abbrev: Abbrev{
			// The shift of the probe G by the assignment d is a symmetry of G's context on the sites S.
			{Name: "shift", Text: "λG:cone_probe(A). λS:set(num → real). λd:(num → num). " +
				"    cone_symmetry(K, ν, S, G.context, λz:(num → num). probe_add(G, z, d))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		F *Expr[ConeProbe[A]],
		Z *Expr[Set[Fun[Nat, Real]]],
		v *Arrow[Nat, Real],
		d *Arrow[Nat, Nat],
		shifts, assignment Fact,
	) {
		assignmentOfF := a.Simplified(
			assignment,
			Fwd(cone_probe.ProbeTranslateDef),
			Fwd(cone_probe.ProbeContextDef),
			Fwd(cone_translation.ConeTranslateDef),
			Fwd(cone_context.ConePlaceDef),
			Fwd(cone_context.ConeAssignmentsDef),
			Fwd(cone_context.ConeArityDef),
			Fwd(cone_context.ConeAlphabetDef))
		shiftsRead := a.Simplified(
			shifts,
			Fwd(cone_restriction.ConeSymmetryDef),
			Fwd(cone_context.ConeAssignmentsDef),
			Fwd(cone_probe.ProbeAddDef))
		a.Show(
			"the translated probe is F with its sites moved by "+
				"v, so its shift by d is F's with the sites translated",
			Simp(
				Fwd(cone_probe.ProbeTranslateDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_probe.ProbeGroupDef),
				Fwd(cone_translation.ConeTranslateDef),
				Fwd(cone_context.ConePlaceDef),
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef),
				Fwd(cone_probe.ProbeAddDef),
				Fwd(cone_restriction.ConeSymmetryDef)),
			By(
				shiftsRead.At(d),
				assignmentOfF,
				Where(truncation_restriction.TruncationRestrictionTranslateSites, "v", v)))
	}),
})}
