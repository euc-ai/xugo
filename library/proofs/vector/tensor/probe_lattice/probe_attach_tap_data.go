package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeAttachTapData — for contexts agreeing on active variables, legs,
// sites and bodies on assignments, attaching a tap probe to the first
// preserves this agreement with the ordinary tap on the second. The probe
// adds no variables, and surjectivity gives both taps the same labels.
// The map «old» keeps the first C.arity coordinates and pads the rest with zeros.
var ProbeAttachTapData = probeAttachTapDataThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachTapData",
	Key:  "prop_9a3caefa5a72038e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C E:cone_context(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"C.arity = E.arity",
			"∀v:num. v < C.arity ⇒ C.alphabet(v) = E.alphabet(v) ∧ C.sector(v) = E.sector(v)",
			"C.legs = E.legs",
			"C.site = E.site",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ C.body(x) = E.body(x)",
			"image(f, cone_assignments(C)) = X.carrier",
		},
		Conclusion: "«attached».arity = «tapped».arity ∧ " +
			"(∀v:num. " +
			"    v < «attached».arity ⇒ " +
			"    «attached».alphabet(v) = «tapped».alphabet(v) ∧ " +
			"    «attached».sector(v) = «tapped».sector(v)) ∧ " +
			"«attached».legs = «tapped».legs ∧ " +
			"«attached».site = «tapped».site ∧ " +
			"(∀x:(num → num). x ∈ cone_assignments(«attached») ⇒ «attached».body(x) = «tapped».body(x))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "probe_tap(K, X, I, depth_site(h))"},
			{Name: "reading", Text: "λx:(num → num). f(«old»(x))"},
			{Name: "attached", Text: "probe_attach(K, C, «tap», «reading»)"},
			{Name: "tapped", Text: "cone_tap(K, E, f, depth_site(h))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C, E *Expr[ConeContext[A]],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			f *Arrow[Fun[Nat, Nat], Nat],
			h *Expr[Real],
			arity, variables, legs, sites, bodies, onto Fact,
		) {
			sameAssignments := a.Have(
				"Only the active alphabets enter the assignment set",
				Statement{
					Binders: "∀D F:cone_context(A).",
					Hypotheses: []string{
						"D.arity = F.arity",
						"∀v:num. v < F.arity ⇒ D.alphabet(v) = F.alphabet(v)",
					},
					Conclusion: "cone_assignments(D) = cone_assignments(F)",
				},
				Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets())
			common := a.Have(
				"The original contexts admit the same assignments",
				"cone_assignments(E) = cone_assignments(C)",
				By(arity, variables, sameAssignments.At(E, C)))
			labels := a.Have(
				"The values of f on E give every label of the probe port",
				"{number_label(f(y)) | y | y ∈ cone_assignments(E)} = {number_label(c) | c | c ∈ X.carrier}",
				BySets(common, onto))
			noSeeds := a.Have(
				"The tap probe has only its port, so the active variables stay unchanged",
				"«attached».arity = C.arity ∧ "+
					"(∀v:num. "+
					"    v < C.arity ⇒ «attached».alphabet(v) = C.alphabet(v) ∧ «attached».sector(v) = C.sector(v))",
				Simp(
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_probe.ProbeTapDef),
					Fwd(cone_translation.ConeLabelDef)),
				ByArith())
			unchanged := a.Have(
				"Attaching the probe preserves the assignments of C",
				"cone_assignments(«attached») = cone_assignments(C)",
				By(noSeeds, sameAssignments.At(a.TermAs[ConeContext[A]]("«attached»"), C)))
			a.Show(
				"The two taps agree on all active data",
				SplitConj(
					Case(
						"Both leave the variables in place and append one leg at depth h",
						Simp(
							Fwd(cone_probe.ProbeAttachDef),
							Fwd(cone_probe.ProbeTapDef),
							Fwd(cone_translation.ConeLabelDef),
							Fwd(cone_tap.ConeTapDef)),
						sites.Rw(),
						legs.Rw(),
						ByArith(arity, variables)),
					Case(
						"On each assignment both taps append the word for its value under f",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							given := b.Assume()
							inC := b.Have(
								"The assignment already belongs to C",
								"x ∈ cone_assignments(C)",
								By(unchanged, given))
							fixed := b.Have(
								"Restriction to the old variables fixes this assignment",
								"«old»(x) = x",
								By(inC, cone_context.ConeAssignmentPullIdentity.At(C, x)))
							oneLeg := b.Have(
								"The unique tap leg has index zero",
								"∀j:num. j < 1 ⇔ j = 0",
								ByArith())
							b.Show(
								"The appended words coincide and the original bodies agree at x",
								Simp(
									Fwd(cone_probe.ProbeAttachDef),
									Fwd(cone_probe.ProbeTapDef),
									Fwd(cone_translation.ConeLabelDef),
									Fwd(cone_tap.ConeTapDef)),
								fixed.Rw(),
								labels.Rw(),
								Simp(Fwd(oneLeg), Fwd(legs)),
								By(inC, bodies.At(x)))
						}))))
		}),
})}
