// translation.go — a probe translated by a vector of the plane is a probe on the same group and
// port sector, with the section that moves the legs of a body beside itself.

package cone_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// movedLegsSideBySide states that the legs of two contexts side by side, each moved by v, are the
// side by side legs moved by v.
func MovedLegsSideBySide(ctx *Script) *GoalStackNode {
	return ctx.Lemma(
		"∀s t:(num → num → real). ∀l:num. ∀v:(num → real). "+
			"    (λj:num. COND(j < l, λk:num. s(j, k) + v(k), λk:num. t(j - l, k) + v(k))) = "+
			"    (λj:num. λk:num. COND(j < l, s(j), t(j - l), k) + v(k))",
		func(a *Argument, s, t *Arrow[Nat, Fun[Nat, Real]], l *Expr[Nat], v *Arrow[Nat, Real]) {
			a.Do(Funext())
			a.FixAs[Nat]("j")
			a.FixAs[Nat]("k")
			a.Cases(a.TermAs[Bool]("j < l"))
			a.When(
				"a leg of the first context",
				func(b *Argument, first Fact) {
					b.Show(
						"both sides read s",
						By(first))
				})
			a.Otherwise(
				"a leg of the second context",
				func(b *Argument, second Fact) {
					b.Show(
						"both sides read t",
						By(second))
				})
		})
}

// ProbeTranslateOn — a probe translated by a vector v of the plane is a probe on the same group with
// the same port sector: its context with every leg moved by v is a context (ConePlaceContext), the
// variables, the groups and the body are kept, and each symmetry restricts at the translated sites,
// a restriction through truncations carrying over to translated sites
// (truncation_restriction.TruncationRestrictionTranslateSites).
var ProbeTranslateOn = probeTranslateOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeTranslateOn",
	Key:  "prop_3d7ff368187e6df",
	Reading: "A probe translated by a vector of the " +
		"plane is a probe on the same group and port sector.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, F)",
			"v ∈ vec_plane",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_translate(F, v))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A restriction through truncations at sites in the plane is one at the sites translated by v,
		// on the translate of the set of sites, which lies in the plane.
		translatedRestriction := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀E:set(D). " +
				"∀U V:(D → site_tensor(A, num)). " +
				"∀x y:(num → num → real). " +
				"∀v:(num → real).",
			Hypotheses: []string{
				"v ∈ vec_plane",
				"∃S:set(num → real). S ⊆ vec_plane ∧ truncation_restriction(K, ν, S, E, U, x, V, y)",
			},
			Conclusion: "∃S:set(num → real). " +
				"    S ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        S, " +
				"        E, " +
				"        U, " +
				"        λj:num. λk:num. x(j, k) + v(k), " +
				"        V, " +
				"        λj:num. λk:num. y(j, k) + v(k))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			E *Expr[Set[D]],
			U, V *Arrow[D, SiteTensor[A, Nat]],
			x, y *Arrow[Nat, Fun[Nat, Real]],
			v *Arrow[Nat, Real],
			inPlane, restricted Fact,
		) {
			S, onS := a.UnpackAs[Set[Fun[Nat, Real]]](restricted, "S")
			sites := a.Conjuncts(
				onS,
				"S lies in the plane",
				"the restriction runs on S")
			a.Take(a.TermAs[Set[Fun[Nat, Real]]]("image(λb:(num → real). λk:num. b(k) + v(k), S)"))
			moved := a.Have(
				"the translate of S lies in the plane",
				"image(λb:(num → real). λk:num. b(k) + v(k), S) ⊆ vec_plane",
				BySets(sites[0], inPlane, euclidean.PlaneAdd))
			a.Show(
				"the restriction runs on the translate of S, every leg moved by v",
				By(
					moved,
					sites[1],
					At(truncation_restriction.TruncationRestrictionTranslateSites, K, ν, S, E, U, V, x, y, v)))
		})
		sideBySide := MovedLegsSideBySide(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			F *Expr[ConeProbe[A]],
			v *Arrow[Nat, Real],
			probe, inPlane Fact,
		) {
			context := ProbeContextOn.Read(probe)
			shift := a.Simplified(
				ProbeShift.Read(probe),
				Fwd(cone_restriction.ConeSymmetryDef),
				Fwd(ProbeAddDef),
				Fwd(cone_context.ConeAssignmentsDef))
			sign := a.Simplified(
				ProbeSign.Read(probe),
				Fwd(cone_restriction.ConeSymmetryDef),
				Fwd(ProbeNegDef),
				Fwd(cone_context.ConeAssignmentsDef))
			shear := a.Simplified(
				ProbeShear.Read(probe),
				Fwd(ProbeAddDef),
				Fwd(cone_context.ConeAssignmentsDef))
			movedLegs := a.Have(
				"each leg moved by v stands in the plane",
				"∀j:num. j < F.context.legs ⇒ (λk:num. F.context.site(j, k) + v(k)) ∈ vec_plane",
				By(inPlane, cone_context.ConeLegsInPlane.Read(context), euclidean.PlaneAdd))
			movedContext := a.Have(
				"so the context with its legs moved by v is a context",
				"cone_context_on(K, ν, cone_place(F.context, λj:num. λk:num. F.context.site(j, k) + v(k)))",
				By(context, movedLegs, cone_context.ConePlaceContext))
			shearSites := a.Have(
				"the two sides of the shear, their legs moved by v, stand at the shear's sites moved by v",
				"(λj:num. "+
					"    COND(j < F.context.legs, "+
					"        λk:num. F.context.site(j, k) + v(k), "+
					"        λk:num. F.context.site(j - F.context.legs, k) + v(k))) = "+
					"(λj:num. λk:num. "+
					"    COND(j < F.context.legs, F.context.site(j), F.context.site(j - F.context.legs), k) + v(k))",
				By(sideBySide))
			a.Show(
				"the translate keeps the variables, groups and body, "+
					"and each symmetry restricts at the translated sites",
				ProbeOn.Intro(
					Simp(
						Fwd(cone_restriction.ConeSymmetryDef),
						Fwd(ProbeTranslateDef),
						Fwd(cone_translation.ConeTranslateDef),
						Fwd(cone_context.ConePlaceDef),
						Fwd(ProbeAddDef),
						Fwd(ProbeNegDef),
						Fwd(cone_context.ConeAssignmentsDef)),
					shearSites.Rw(),
					By(
						movedContext,
						ProbeHasPort.Read(probe),
						ProbePortGroup.Read(probe),
						ProbePortSector.Read(probe),
						ProbeGroupsAbelian.Read(probe),
						shift,
						sign,
						shear,
						inPlane,
						translatedRestriction,
						cone_context.ConePlaceDef)))
		})
	}),
})}
