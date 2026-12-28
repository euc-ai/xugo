package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeAttachLift — attaching the same reading to contexts related by an identity
// extension of equal arity and leg count preserves the extension. Keep the old
// leg map and fix the new legs. The old factor reads the old labels, with a
// zero factor for a nonempty label beyond both blocks.
var ProbeAttachLift = probeAttachLiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachLift",
	Key:  "prop_7fc1d6f3db2918a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"D.arity = C.arity",
			"D.legs = C.legs",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_argument(D, X, I, f)",
			"cone_extension(C, D, λj:num. j)",
		},
		Conclusion: "cone_extension(K, ν, «source», «target», λj:num. j)",
		Abbrev: Abbrev{
			{Name: "source", Text: "probe_attach(K, C, F, f)"},
			{Name: "target", Text: "probe_attach(K, D, F, f)"},
			{Name: "probeInput", Text: "λx:(num → num). λi:num. COND(i = 0, f(«old»(x)), x(C.arity + i - 1))"},
			{Name: "lift", Text: "λj:num. COND(j < C.legs, w(j), j)"},
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < C.legs, y(j), λk:num. 0)"},
			{Name: "pulled", Text: "λy:(num → num → num). λj:num. COND(j < C.legs, y(w(j)), λk:num. 0)"},
			{Name: "lifted", Text: "λy:(num → num → num). λj:num. " +
				"    COND(j < C.legs + F.context.legs, y(«lift»(j)), λk:num. 0)"},
			{Name: "tail", Text: "λy:(num → num → num). λj:num. y(C.legs + j)"},
			{Name: "probeLabels", Text: "λy:(num → num → num). λi:num. " +
				"    COND(i < F.context.legs, «tail»(y, i), λk:num. 0)"},
			{Name: "emptyTail", Text: "λy:(num → num → num). ∀j:num. " +
				"    C.legs + F.context.legs ≤ j ⇒ y(j) = (λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		C *Expr[ConeContext[A]],
		left cone_context.ConeContextFact[on.K],
		D *Expr[ConeContext[A]],
		right cone_context.ConeContextFact[on.K],
		arity, legs, extension Fact,
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		probe Fact,
		f *Arrow[Fun[Nat, Nat], Nat],
		inC, inD Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		_, _, embedding := a.Unpack2(Read(cone_context.ConeExtensionLegs, extension), "w", "g")
		sites := Read(cone_context.ConeLegEmbeddingSites, embedding)
		body := Read(cone_context.ConeLegEmbeddingBody, embedding)
		factorIn := Read(cone_context.ConeLegEmbeddingFactorIn, embedding)
		contexts := a.Have(
			"Both attachments extend their original contexts",
			"cone_context_on(K, ν, «source») ∧ cone_context_on(K, ν, «target»)",
			By(
				valuation,
				left,
				right,
				inC,
				inD,
				probe,
				cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, F, f),
				cone_probe.ProbeAttachExtension.At(K, ν, X, I, D, F, f),
				cone_context.ConeExtensionContext))

		// Both the labels and the coefficients use the same two parts of x.
		partsOf := func(b *Argument, x *Expr[Fun[Nat, Nat]], given Fact) (Fact, Fact) {
			b.Do(arity.Rw(), legs.Rw())
			pull := b.Have(
				"The two attachments have equal arity, so pulling x back keeps every letter",
				"cone_assignment_pull(C.arity + (F.context.arity - 1), λj:num. j, x) = x",
				By(
					Normalized,
					arity,
					given,
					cone_context.ConeAssignmentPullIdentity.At(b.TermAs[ConeContext[A]]("«target»"), x)))
			b.Do(pull.Rw())
			parts := b.Have(
				"Split x at the common arity of C and D",
				"«old»(x) ∈ cone_assignments(D) ∧ «probeInput»(x) ∈ cone_assignments(F.context)",
				By(Normalized, arity, given, inD, probe, cone_probe.ProbeAttachParts.At(K, ν, X, I, D, F, f, x)))
			fixed := b.Have(
				"The old assignment already vanishes past the old variables",
				"«old»(«old»(x)) = «old»(x)",
				By(
					Normalized,
					arity,
					parts,
					cone_context.ConeAssignmentPullIdentity.At(D, b.TermAs[Fun[Nat, Nat]]("«old»(x)"))))
			return parts, fixed
		}

		a.Do(Simp(Fwd(cone_context.ConeExtensionDef)), SplitConj(
			Case(
				"Both contexts are valid and the identity preserves alphabets and sectors",
				Simp(Fwd(functions.InjectiveOnDef)),
				By(arity, contexts, Read(cone_context.ConeExtensionVariables, extension))),
			Case(
				"Extend w by the identity on the probe legs and impose empty labels beyond both blocks",
				Witness(a.TermAs[Fun[Nat, Nat]]("«lift»")),
				Witness(a.TermAs[Fun2[Fun[Nat, Nat], Op[Nat], A]](
					"λx:(num → num). λy:(num → num → num). COND(«emptyTail»(y), g(«old»(x), «cut»(y)), K.zero)")),
				Simp(Fwd(cone_context.ConeLegEmbeddingDef)),
				SplitConjAll(
					Case(
						"The two blocks have disjoint images and w is injective on the first",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]()
							j := b.FixAs[Nat]()
							b.Show(
								"An equality of images identifies the legs",
								BySets(
									legs,
									sites.At(i),
									sites.At(j),
									Read(cone_context.ConeLegEmbeddingOneToOne, embedding),
									functions.InjectiveOnDef.At(
										b.TermAs[Set[Nat]]("{j:num | j < C.legs}"), b.TermAs[Fun[Nat, Nat]]("w"))))
						})),
					Case(
						"Both blocks map into the attached legs",
						ByArith(legs, sites)),
					Case(
						"Each old leg keeps its site and each probe leg stays fixed",
						By(legs, sites)),
					Case(
						"The extra factor takes values in K",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("x")
							b.FixAs[Op[Nat]]("y")
							b.Show(
								"The old factor and zero lie in the field",
								By(
									factorIn.At(b.TermAs[Fun[Nat, Nat]]("«old»(x)"), b.TermAs[Op[Nat]]("«cut»(y)")),
									comm_ring.ZeroIn.Read(ring)))
						})),
					Case(
						"The factor reads only labels outside the image",
						Derive(func(b *Argument) {
							attachLiftOutside(b, legs, sites, Read(cone_context.ConeLegEmbeddingFactorOutside, embedding))
						})),
					Case(
						"The old legs carry the original labels and the new ones carry the probe labels",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							parts, fixed := partsOf(b, x, b.Assume())
							j := b.FixAs[Nat]()
							// The label clause of the embedding holds for any word, so take the zero word.
							b.Show(
								"Use the old embedding for old labels and the common probe for new ones",
								By(
									fixed,
									legs,
									parts,
									sites.At(j),
									body.At(b.TermAs[Fun[Nat, Nat]]("«old»(x)"), b.TermAs[Op[Nat]]("λi k:num. 0"))))
						})),
					Case(
						"The original factor passes through the probe coefficient",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							y := b.FixAs[Op[Nat]]("y")
							parts, fixed := partsOf(b, x, b.Assume())
							old := b.TermAs[Fun[Nat, Nat]]("«old»(x)")
							cut := b.TermAs[Op[Nat]]("«cut»(y)")
							oldLabels := attachLiftLabels(b, legs, sites)
							factorization := b.Have(
								"Reading the old block along w gives C's coefficient times the old factor",
								"D.body(«old»(x)).coeff(«cut»(y)) = C.body(«old»(x)).coeff(«pulled»(y)) * g(«old»(x), «cut»(y))",
								By(oldLabels, fixed, parts, body.At(old, cut)))
							probeContext := cone_probe.ProbeContextOn.Read(probe)
							shifted := b.Have(
								"The probe coefficient vanishes unless all labels past both blocks are empty",
								"F.context.body(«probeInput»(x)).coeff(«tail»(y)) = "+
									"COND(«emptyTail»(y), F.context.body(«probeInput»(x)).coeff(«probeLabels»(y)), K.zero)",
								By(
									parts,
									cone_context.ConeCoeffShifted.Read(probeContext).At(
										b.TermAs[Fun[Nat, Nat]]("«probeInput»(x)"), y, b.TermAs[Nat]("C.legs"))))
							original := b.Have(
								"The old part is also an assignment of C",
								"«old»(x) ∈ cone_assignments(C)",
								By(
									fixed,
									parts,
									extension,
									cone_context.ConeExtensionPull.At(K, ν, C, D, b.TermAs[Fun[Nat, Nat]]("λj:num. j"), old)))
							values := b.Have(
								"Both coefficients and the factor lie in K",
								"C.body(«old»(x)).coeff(«pulled»(y)) ∈ K.carrier ∧ "+
									"F.context.body(«probeInput»(x)).coeff(«probeLabels»(y)) ∈ K.carrier ∧ "+
									"g(«old»(x), «cut»(y)) ∈ K.carrier",
								By(
									original,
									parts,
									left,
									isField,
									probeContext,
									factorIn.At(old, cut),
									cone_context.ConeCoeffInField))
							b.Do(factorization.Rw(), shifted.Rw())
							b.Cases(b.TermAs[Bool]("«emptyTail»(y)"))
							b.When(
								"With empty labels beyond the two blocks the factors commute",
								func(c *Argument, empty Fact) {
									c.Show(
										"Exchange the probe and the extra factor",
										ByArith(empty, values, isField))
								})
							b.Otherwise(
								"A nonempty label there kills both products",
								func(c *Argument, nonempty Fact) {
									c.Show(
										"The last factor on each side is zero",
										By(nonempty, values, comm_ring.MulIn.Read(ring), comm_ring.MulRightZeroOn.Read(ring)))
								})
						})),
				))))
	}),
})}

// attachLiftOutside compares the tail condition and the original factor on
// two labelings that agree outside the enlarged embedding.
func attachLiftOutside(a *Argument, legs, sites, outside Fact) {
	a.FixAs[Fun[Nat, Nat]]("x")
	a.FixAs[Op[Nat]]("y")
	a.FixAs[Op[Nat]]("z")
	agree := a.Assume()
	past := a.Have(
		"The two labelings agree beyond both blocks",
		"∀j:num. C.legs + F.context.legs ≤ j ⇒ y(j) = z(j)",
		Derive(func(b *Argument) {
			j := b.FixAs[Nat]("j")
			beyond := b.Assume()
			off := b.Have(
				"Neither block maps to j",
				"∀k:num. k < C.legs + F.context.legs ⇒ j ≠ «lift»(k)",
				Derive(func(c *Argument) {
					k := c.FixAs[Nat]()
					c.Show(
						"Each image lies before j",
						ByArith(beyond, legs, sites.At(k)))
				}))
			b.Show(
				"Apply agreement at j",
				By(off, agree.At(j)))
		}))
	old := a.Have(
		"On restricting to the old block the labelings agree outside w",
		"∀j:num. (∀k:num. k < C.legs ⇒ j ≠ w(k)) ⇒ «cut»(y, j) = «cut»(z, j)",
		Derive(func(b *Argument) {
			j := b.FixAs[Nat]()
			off := b.Assume()
			b.Show(
				"Inside the block j misses the enlarged image and outside it both labels are empty",
				By(off, agree.At(j)))
		}))
	tail := a.Have(
		"The two tails are empty together",
		"«emptyTail»(y) ⇔ «emptyTail»(z)",
		Derive(func(b *Argument) {
			b.Iff()
			b.Forward(
				"Transfer empty labels from y to z",
				func(c *Argument, empty Fact) {
					j := c.FixAs[Nat]()
					beyond := c.Assume()
					c.Show(
						"The labels agree at j",
						By(beyond, past.At(j), empty.At(j)))
				})
			b.Backward(
				"Transfer empty labels from z to y",
				func(c *Argument, empty Fact) {
					j := c.FixAs[Nat]()
					beyond := c.Assume()
					c.Show(
						"The labels agree at j",
						By(beyond, past.At(j), empty.At(j)))
				})
		}))
	a.Show(
		"The two evaluations of the original factor agree",
		tail.Rw(),
		By(
			old,
			outside.At(
				a.TermAs[Fun[Nat, Nat]]("«old»(x)"), a.TermAs[Op[Nat]]("«cut»(y)"), a.TermAs[Op[Nat]]("«cut»(z)"))))
}

// attachLiftLabels separates the labels read along the enlarged embedding
// into the labels read along w and those of the probe.
func attachLiftLabels(a *Argument, legs, sites Fact) Fact {
	first := a.Have(
		"On C's block the lifted map reads along w",
		"«cut»(«lifted»(y)) = «pulled»(y)",
		Funext(),
		Derive(func(b *Argument) {
			b.FixAs[Nat]("j")
			b.FixAs[Nat]()
			within := b.Have(
				"An old leg belongs to the enlarged block",
				"j < C.legs ⇒ j < C.legs + F.context.legs",
				ByArith())
			b.Show(
				"Truncation therefore keeps the label at w(j)",
				By(within))
		}))
	a.Do(first.Rw())
	second := a.Have(
		"On the probe block the lifted map keeps each label and truncates after the probe",
		"«tail»(«lifted»(y)) = «probeLabels»(y)",
		Funext(),
		Derive(func(b *Argument) {
			b.FixAs[Nat]("j")
			b.FixAs[Nat]()
			shift := b.Have(
				"The shift places precisely the probe legs in the second block",
				"¬(C.legs + j < C.legs) ∧ (C.legs + j < C.legs + F.context.legs ⇔ j < F.context.legs)",
				ByArith())
			b.Show(
				"The shifted label is unchanged inside this block and empty beyond it",
				By(shift))
		}))
	a.Do(second.Rw())
	return a.Have(
		"Restricting to D's legs keeps every label read along w",
		"«pulled»(«cut»(y)) = «pulled»(y)",
		Funext(),
		Derive(func(b *Argument) {
			j := b.FixAs[Nat]()
			b.FixAs[Nat]()
			b.Show(
				"Each image under w is an old leg",
				By(legs, sites.At(j)))
		}))
}
