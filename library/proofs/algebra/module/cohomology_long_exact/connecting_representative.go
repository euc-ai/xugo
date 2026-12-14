// The connecting map of a short exact sequence read through the members of
// a class: a quotient cocycle lifts to a cochain whose coboundary pulls back
// to a cocycle lying in the connecting class.

package cohomology_long_exact

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CoconnectingRepresentative — a cocycle of the quotient complex has a lift
// to the middle complex whose coboundary is the image of a cocycle of the
// subcomplex, and that cocycle lies in the connecting class of the cocycle's
// class.
var CoconnectingRepresentative = coconnectingRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingRepresentative",
	Key:  "prop_fa793c5b7e2521b",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders:    "∀n:num. ∀z:D.",
		Hypotheses: []string{"z ∈ cocycles(Q'', n)"},
		Conclusion: "∃u:C. ∃w:B. " +
			"    u ∈ Q.terms(n) ∧ " +
			"    p(n)(u) = z ∧ " +
			"    w ∈ cocycles(Q', n + 1) ∧ " +
			"    i(n + 1)(w) = Q.d(n)(u) ∧ " +
			"    «connecting» ∈ cohomology(Q', n + 1) ∧ " +
			"    w ∈ «connecting»",
		Abbrev: Abbrev{{
			Name: "connecting",
			Text: "coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, z, coboundaries(Q'', n)))",
		}},
	}, func(
		a *Argument,
		S ShortExactCochainComplexesFact[on.R],
		n *Expr[Nat],
		z *Expr[D],
		cocycle Fact,
	) {
		sub := Read(ShortExactCochainSubComplex, S)
		next := a.TermAs[Nat]("n + 1")
		u, w, lift := a.Obtain2As[C, B](
			"lift z and pull the coboundary of the lift back to the subcomplex",
			"∃u:C. ∃w:B. "+
				"    u ∈ Q.terms(n) ∧ "+
				"    p(n)(u) = z ∧ "+
				"    w ∈ Q'.terms(n + 1) ∧ "+
				"    i(n + 1)(w) = Q.d(n)(u) ∧ "+
				"    w ∈ cocycles(Q', n + 1)",
			By(cocycle, CocycleLiftPullback.Read(S).At(n, z)))
		connecting := a.Have(
			"the connecting map takes the class of z to the class of w",
			"«connecting» = left_coset(Q'.add, w, coboundaries(Q', n + 1))",
			By(lift, CoconnectingHomCoset.Read(S).At(n, z, u, w)))
		a.Take(u)
		a.Take(w)
		a.Show(
			"w lies in its own class",
			By(lift, connecting, Read(cochain_complex.CocycleOwnClass, sub).At(next, w)))
	}),
})}

// ConnectingValueOnCohomologyClass evaluates a connecting map through a map of cocycles
// that carries boundaries into the preceding image. The value depends only on the class.
var ConnectingValueOnCohomologyClass = connectingValueOnCohomologyClassThm{family.Add(registry.ProofEntry{
	Name: "ConnectingValueOnCohomologyClass",
	Key:  "prop_833ea38ad981119e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀Q:complex_ops(B, H). " +
			"∀L:complex_ops(B, D). " +
			"∀G:complex_ops(B, E). " +
			"∀T:complex_ops(B, N). " +
			"∀i:(num → D → E). " +
			"∀p:(num → E → N). " +
			"∀n:num. " +
			"∀α:(H → set(N)). " +
			"∀s:set(H). " +
			"∀u v:H.",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"short_exact_cochain_complexes(R, L, G, T, i, p)",
			"module_homomorphism(R, «cycleModule», cohomology_module(T, 0), α)",
			"∀y:H. " +
				"    y ∈ Q.terms(n) ⇒ ∃t:set(E). t ∈ cohomology(G, 0) ∧ α(Q.d(n, y)) = cohomology_map(T, p, 0)(t)",
			"s ∈ cohomology(Q, n + 1)",
			"u ∈ s",
			"v ∈ s",
		},
		Conclusion: "«connecting»(α(u)) = «connecting»(α(v))",
		Abbrev: Abbrev{
			{Name: "cycleModule", Text: "restrict_module(complex_module(Q, n + 1), cocycles(Q, n + 1))"},
			{Name: "connecting", Text: "coconnecting_hom(L, G, i, p, 0)"},
			{Name: "cycleMap", Text: "«connecting» ∘ α"},
			{Name: "degreeBoundaries", Text: "coboundaries(Q, n + 1)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[B]], Q *Expr[ComplexOps[B, H]],
			L *Expr[ComplexOps[B, D]], G *Expr[ComplexOps[B, E]], T *Expr[ComplexOps[B, N]],
			i *Arrow2[Nat, D, E], p *Arrow2[Nat, E, N], n *Expr[Nat],
			α *Arrow[H, Set[N]], s *Expr[Set[H]], u, v *Expr[H],
			complex, row, linear, projectionValues, class, uRep, vRep Fact,
		) {
			zero, one, rank := a.TermAs[Nat]("0"), a.TermAs[Nat]("1"), a.TermAs[Nat]("n + 1")
			cycleModule := a.TermAs[ModuleOps[B, H]]("«cycleModule»")
			source := a.TermAs[ModuleOps[B, Set[N]]]("cohomology_module(T, 0)")
			target := a.TermAs[ModuleOps[B, Set[D]]]("cohomology_module(L, 1)")
			δ := a.TermAs[Fun[Set[N], Set[D]]]("«connecting»")
			projection := a.TermAs[Fun[Set[E], Set[N]]]("cohomology_map(T, p, 0)")
			δAfter := a.TermAs[Fun[H, Set[D]]]("«cycleMap»")
			boundaries := a.TermAs[Set[H]]("«degreeBoundaries»")
			δLinear := a.Have(
				"the connecting map is linear on degree-zero classes",
				"module_homomorphism(R, cohomology_module(T, 0), cohomology_module(L, 1), «connecting»)",
				ByArith(CoconnectingHom.Read(row).At(zero)))
			zeroClass := a.Have(
				"the zero class is the coboundary coset",
				"cohomology_module(L, 1).zero = coboundaries(L, 1)",
				By(cochain_complex.CohomologyClassCarrier.At(L, one)))
			exact := a.Have(
				"the incoming projection and the connecting map are exact at the quotient",
				"exact_at(cohomology_module(L, 1).zero, "+
					"    cohomology(G, 0), "+
					"    cohomology(T, 0), "+
					"    cohomology_map(T, p, 0), "+
					"    «connecting»)",
				By(zeroClass, CoLongExactQuotient.Read(row).At(zero)))
			composite := a.Have(
				"the connecting map after the cocycle map is linear",
				"module_homomorphism(R, «cycleModule», cohomology_module(L, 1), «cycleMap»)",
				By(linear, δLinear, module_homomorphism.HomCompose.At(R, cycleModule, source, target, α, δ)))
			submodule := cochain_complex.CoboundariesSubmodule.Read(complex).AsFact().At(rank)
			cycleFields := module_record.RestrictModuleFields.At(
				a.TermAs[ModuleOps[B, H]]("complex_module(Q, n + 1)"),
				a.TermAs[Set[H]]("cocycles(Q, n + 1)"))
			cycleCarrier := a.Have(
				"the restricted module has the cocycles as its carrier",
				"«cycleModule».carrier = cocycles(Q, n + 1)",
				By(cycleFields))
			cycleAdd := a.Have(
				"the cocycle module uses the addition of the complex",
				"«cycleModule».add = Q.add",
				By(cycleFields, chain_complex.ComplexModuleDef.At(Q, rank), module_record.ModAddDef))
			image := a.Have(
				"the boundaries are the image of the preceding differential",
				"«degreeBoundaries» = image(Q.d(n), Q.terms(n))",
				By(cochain_complex.CoboundariesSucc.Read(complex).At(n)))
			kills := a.Have(
				"the connecting map kills every projected differential",
				"∀y:H. y ∈ Q.terms(n) ⇒ «cycleMap»(Q.d(n, y)) = cohomology_module(L, 1).zero",
				Derive(func(b *Argument) {
					y := b.FixAs[H]("y")
					in := b.Assume()
					t, lift := b.ObtainAs[Set[E]](
						"the mapped boundary is the projection of a class in the middle complex",
						"∃t:set(E). t ∈ cohomology(G, 0) ∧ α(Q.d(n, y)) = cohomology_map(T, p, 0)(t)",
						By(in, projectionValues.At(y)))
					b.Show(
						"exactness kills the projected class",
						By(
							exact,
							lift,
							module_homomorphism.ExactComposeZero.At(
								b.TermAs[Set[D]]("cohomology_module(L, 1).zero"),
								b.TermAs[Set[Set[E]]]("cohomology(G, 0)"),
								b.TermAs[Set[Set[N]]]("cohomology(T, 0)"), projection, δ, t),
							functions.ComposeApply.At(δ, α)))
				}))
			inside := a.Have(
				"all coboundaries lie in the kernel of the composite",
				"«degreeBoundaries» ⊆ "+
					"group_kernel(cohomology_module(L, 1).zero, «cycleModule».carrier, «cycleMap»)",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[H]("x")
					boundary := b.Assume()
					y, from := b.ObtainAs[H](
						"write the coboundary as the differential of a cochain",
						"∃y:H. x = Q.d(n, y) ∧ y ∈ Q.terms(n)",
						By(
							image,
							boundary,
							set_basic.InImage.At(b.TermAs[Fun[H, H]]("Q.d(n)"), b.TermAs[Set[H]]("Q.terms(n)"), x)))
					b.Show(
						"this boundary is a cocycle and the composite sends it to zero",
						By(
							boundary,
							from,
							cycleCarrier,
							kills.At(y),
							cochain_complex.CoboundariesSubsetCocycles.Read(complex).At(rank),
							set_basic.SubsetDef,
							group_homomorphism.InKernel.At(
								b.TermAs[Set[D]]("cohomology_module(L, 1).zero"),
								b.TermAs[Set[H]]("«cycleModule».carrier"),
								δAfter,
								x)))
				}))
			descends := a.Have(
				"the composite descends to the quotient by coboundaries",
				Statement{
					Binders: "∀z:H.", Hypotheses: []string{"z ∈ «cycleModule».carrier"},
					Conclusion: "induced_map(«cycleMap», left_coset(«cycleModule».add, z, «degreeBoundaries»)) = " +
						"«cycleMap»(z)",
				},
				By(
					submodule,
					composite,
					inside,
					module_homomorphism.InducedMapHom.At(R, cycleModule, target, boundaries, δAfter)))
			atU := a.Have(
				"the first representative determines the class",
				"u ∈ cocycles(Q, n + 1) ∧ s = left_coset(Q.add, u, «degreeBoundaries»)",
				By(class, uRep, cochain_complex.CohomologyClassOfMember.Read(complex).At(rank, s, u)))
			atV := a.Have(
				"the second representative determines the same class",
				"v ∈ cocycles(Q, n + 1) ∧ s = left_coset(Q.add, v, «degreeBoundaries»)",
				By(class, vRep, cochain_complex.CohomologyClassOfMember.Read(complex).At(rank, s, v)))
			uValue := a.Have(
				"the induced map reads at the first representative",
				"induced_map(«cycleMap», s) = «connecting»(α(u))",
				By(atU, cycleCarrier, cycleAdd, descends.At(u), functions.ComposeApply.At(δ, α)))
			vValue := a.Have(
				"the induced map reads at the second representative",
				"induced_map(«cycleMap», s) = «connecting»(α(v))",
				By(atV, cycleCarrier, cycleAdd, descends.At(v), functions.ComposeApply.At(δ, α)))
			a.Show(
				"both representatives give the induced value of the same class",
				By(uValue, vValue))
		}),
})}
