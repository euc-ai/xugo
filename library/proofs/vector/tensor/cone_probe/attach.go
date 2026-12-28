// attach.go — attaching a reading of a probe to a context: the attached context extends the context
// along the identity, and the reading occurs in it.

package cone_probe

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeAttachExtension — attaching the reading F(f) to the context C gives an extension of C along
// the identity in which the reading occurs. The new body at an assignment x is the body of C at the
// old part of x beside the body of the probe read at f on the port and at the fresh letters of x on
// the seeds, so a coefficient of the new body is the old coefficient on the old legs times the
// probe's on the new legs. The probe's coefficient is the factor of the extension, read at the
// assignments; the old coefficient is the factor of the occurrence, which renumbers the probe's legs
// past the old ones and takes the fresh letters for the seeds, cut off where a label off the legs
// is not the empty label: there the probe's coefficient vanishes. The new body is that of a
// context: its alphabets, sectors and sites are the old ones and the probe's; a truncation is the
// two truncations side by side, the old infinite legs being old legs, so from past both levels it is
// a nonzero tensor on the legs; the old taps on the old legs and the probe's on the new legs separate the
// assignments, the old ones recovering the old part and the probe's the seeds; and a product of two
// decaying coefficients decays at the smaller rate, ν adding on products.
var ProbeAttachExtension = probeAttachExtensionThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachExtension",
	Key:  "prop_b7f47d10d744cdee",
	Reading: "Attaching a reading to a context gives an extension " +
		"of the context along the identity, in which the reading occurs.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "cone_extension(K, ν, C, probe_attach(K, C, F, f), λi:num. i) ∧ " +
			"probe_occurs(K, probe_attach(K, C, F, f), F, λx:(num → num). f(«old»(x)))",
		Abbrev: Abbrev{
			{Name: "attach", Text: "probe_attach(K, C, F, f)"},
			{Name: "probe assignment", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), x(C.arity + i - 1))"},
			{Name: "oldCoeff", Text: "λx:(num → num). λy:(num → num → num). " +
				"    C.body(«old»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0))"},
			{Name: "seedCoeff", Text: "λx:(num → num). λy:(num → num → num). " +
				"    F.context.body(«probe assignment»(x)).coeff(λj:num. y(C.legs + j))"},
			{Name: "old indices", Text: "λx:(num → num). λy:(num → num → num). " +
				"    Σ_{j<C.legs} COND(finite(C.body(«old»(x)).labels(j)), &0, &COND(j < C.legs, y(j), λk:num. 0, 0))"},
			{Name: "seed indices", Text: "λx:(num → num). λy:(num → num → num). " +
				"    Σ_{j<F.context.legs} COND(finite(F.context.body(«probe assignment»(x)).labels(j)), &0, &y(C.legs + j, 0))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		parts := ctx.Lemma(Statement{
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
			Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ " +
				"«probe assignment»(x) ∈ cone_assignments(F.context) ∧ " +
				"(∀i:num. «attach».arity ≤ i ⇒ x(i) = 0) ∧ " +
				"(∀i:num. 0 < i ∧ i < F.context.arity ⇒ x(C.arity + i - 1) ∈ F.context.alphabet(i)) ∧ " +
				"(∀i:num. ¬(i < F.context.arity) ⇒ x(C.arity + i - 1) = 0)",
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
			d := AttachClauses(a, At(ProbeAttachData, K, C, F, f))
			both := a.Conjuncts(
				GroupPremises(probe, argument, assignment, At(ProbeAttachParts, K, ν, X, I, C, F, f, x)),
				"the old part of x is an assignment of C",
				"f at the port and the copies at the seeds make an assignment of the probe")
			letters := a.Conjuncts(
				a.Simplified(
					assignment,
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(indexed_functions.IndexedFunctionsDef)),
				"on a variable of the attached context x reads a letter of its alphabet",
				"and off the variables it reads 0")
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
			tail := a.Have(
				"x reads 0 off the variables of the attached context",
				"∀i:num. «attach».arity ≤ i ⇒ x(i) = 0",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					past := b.Assume()
					beyond := b.Have(
						"i is no variable",
						"¬(i < «attach».arity)",
						ByArith(past))
					b.Show(
						"so x reads 0 at i",
						By(letters[1].At(i), beyond, d.Arity))
				}))
			a.Show(
				"the two parts are assignments, and x is 0 past its variables",
				By(both[0], both[1], tail, seedLetters, seedZeros))
		})
		coefficients := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f:((num → num) → num). " +
				"∀x:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
				"x ∈ cone_assignments(«attach»)",
			},
			Conclusion: "(∀y:(num → num → num). " +
				"    «oldCoeff»(x, y) ∈ K.carrier ∧ «seedCoeff»(x, y) ∈ K.carrier) ∧ " +
				"(∀y:(num → num → num). " +
				"    «attach».body(x).coeff(y) ≠ K.zero ⇒ «oldCoeff»(x, y) ≠ K.zero ∧ «seedCoeff»(x, y) ≠ K.zero)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			context cone_context.ConeContextFact[on.K],
			F *Expr[ConeProbe[A]],
			probe Fact,
			f *Arrow[Fun[Nat, Nat], Nat],
			argument Fact,
			x *Arrow[Nat, Nat],
			assignment Fact,
		) {
			d := AttachClauses(a, At(ProbeAttachData, K, C, F, f))
			pts := partsClauses(
				a, GroupPremises(probe, argument, assignment, At(parts, K, ν, X, I, C, F, f, x)))
			probeContext := ProbeContextOn.Read(probe)
			oldPart := a.TermAs[Fun[Nat, Nat]]("«old»(x)")
			seedPart := a.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)")
			probeContextTerm := a.TermAs[ConeContext[A]]("F.context")
			inField := a.Have(
				"both coefficients are coefficients of contexts at assignments, so lie in K",
				"∀y:(num → num → num). «oldCoeff»(x, y) ∈ K.carrier ∧ «seedCoeff»(x, y) ∈ K.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[Nat, Nat, Nat]]()
					b.Show(
						"the old body at the old part and the probe's at the seeds",
						By(
							cone_context.ConeCoeffInField.At(
								K,
								ν,
								C,
								oldPart,
								b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)")),
							cone_context.ConeCoeffInField.At(
								K,
								ν,
								probeContextTerm,
								seedPart,
								b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(C.legs + j)")),
							isField,
							context,
							probeContext,
							pts.old,
							pts.probe))
				}))
			nonzero := a.Have(
				"a nonzero product of two elements of K has both factors nonzero",
				Statement{
					Binders:    "∀y:(num → num → num).",
					Hypotheses: []string{"«attach».body(x).coeff(y) ≠ K.zero"},
					Conclusion: "«oldCoeff»(x, y) ≠ K.zero ∧ «seedCoeff»(x, y) ≠ K.zero",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Nat, Nat, Nat]]()
					given := b.Assume()
					b.Show(
						"the coefficient is the old one times the probe's, both in K",
						By(
							given,
							d.Coeff.At(x, y),
							inField.At(y),
							At(
								field.MulEqZeroOn.Read(isField),
								b.TermAs[A]("«oldCoeff»(x, y)"),
								b.TermAs[A]("«seedCoeff»(x, y)"))))
				}))
			a.Show(
				"both coefficients lie in K, and neither vanishes where their product does not",
				By(inField, nonzero))
		})
		taps := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f:((num → num) → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
			},
			Conclusion: "∃J:set(num). ∃l:(num → (num → num) → num → num). cone_separating(K, «attach», J, l)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			context cone_context.ConeContextFact[on.K],
			F *Expr[ConeProbe[A]],
			probe Fact,
			f *Arrow[Fun[Nat, Nat], Nat],
			argument Fact,
		) {
			d := AttachClauses(a, At(ProbeAttachData, K, C, F, f))
			_, _, oldSeparating := a.Unpack2(cone_context.ConeSeparatingTaps.Read(context), "J₁", "l₁")
			oldTaps := separatingClauses(a, oldSeparating)
			_, _, seedSeparating := a.Unpack2(
				cone_context.ConeSeparatingTaps.Read(ProbeContextOn.Read(probe)), "J₂", "l₂")
			seedTaps := separatingClauses(a, seedSeparating)
			a.Take(a.TermAs[Set[Nat]]("{j:num | j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂}"))
			a.Take(a.TermAs[Fun2[Nat, Fun[Nat, Nat], Fun[Nat, Nat]]](
				"λj:num. λx:(num → num). COND(j < C.legs, l₁(j, «old»(x)), l₂(j - C.legs, «probe assignment»(x)))"))
			tapLegs := a.Have(
				"an old tap is an old leg, and the copy of a tap of the probe is a new leg",
				"∀j:num. j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂ ⇒ j < «attach».legs",
				Derive(func(b *Argument) {
					b.FixAs[Nat]()
					tap := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"an old leg",
						func(c *Argument, old Fact) {
							c.Show(
								"lies below the legs",
								ByArith(old, d.Legs))
						})
					b.Otherwise(
						"a new leg",
						func(c *Argument, fresh Fact) {
							seedTap := c.Have(
								"j - C.legs is a tap of the probe, so one of its legs",
								"j - C.legs < F.context.legs",
								By(tap, fresh, seedTaps.legs.At(c.TermAs[Nat]("j - C.legs"))))
							c.Show(
								"so j lies below the legs",
								ByArith(seedTap, fresh, d.Legs))
						})
				}))
			finiteTaps := a.Have(
				"on a tap the attached body carries the old or the probe's labels, finitely many",
				Statement{
					Binders: "∀j:num. ∀x:(num → num).",
					Hypotheses: []string{
						"j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂",
						"x ∈ cone_assignments(«attach»)",
					},
					Conclusion: "finite(«attach».body(x).labels(j))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]()
					x := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					pts := partsClauses(b, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"an old tap",
						func(c *Argument, old Fact) {
							notNew := c.Have(
								"j is no new leg",
								"¬(C.legs ≤ j)",
								ByArith(old))
							c.Show(
								"carries the old labels at the old part",
								By(
									d.Labels.At(x, j),
									old,
									notNew,
									given,
									oldTaps.finite.At(j, c.TermAs[Fun[Nat, Nat]]("«old»(x)")),
									pts.old))
						})
					b.Otherwise(
						"the copy of a tap of the probe",
						func(c *Argument, fresh Fact) {
							c.Show(
								"carries the probe's labels at the seeds",
								By(
									d.Labels.At(x, j),
									fresh,
									given,
									seedTaps.finite.At(c.TermAs[Nat]("j - C.legs"), c.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)")),
									pts.probe))
						})
				}))
			tapReads := a.Have(
				"a nonzero coefficient of the attached body carries the "+
					"old tap's label on an old tap and the probe's on a new one",
				Statement{
					Binders: "∀j:num. ∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂",
						"x ∈ cone_assignments(«attach»)",
						"«attach».body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "y(j) = COND(j < C.legs, l₁(j, «old»(x)), l₂(j - C.legs, «probe assignment»(x)))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]()
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun2[Nat, Nat, Nat]]()
					given := b.Assume()
					pts := partsClauses(b, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
					coefficient := coefficientClauses(
						b,
						GroupPremises(isField, context, probe, argument, given, At(coefficients, K, ν, X, I, C, F, f, x)))
					nonzero := b.Conjuncts(
						GroupPremises(given, coefficient.nonzero.At(y)),
						"the old coefficient is not zero",
						"nor the probe's")
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"on an old tap",
						func(c *Argument, old Fact) {
							notNew := c.Have(
								"j is no new leg",
								"¬(C.legs ≤ j)",
								ByArith(old))
							c.Show(
								"y reads the old tap's label at the old part",
								By(
									given,
									old,
									notNew,
									pts.old,
									nonzero[0],
									oldTaps.reads.At(
										j,
										c.TermAs[Fun[Nat, Nat]]("«old»(x)"),
										c.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, y(i), λk:num. 0)"))))
						})
					b.Otherwise(
						"on the copy of a tap of the probe",
						func(c *Argument, fresh Fact) {
							back := c.Have(
								"the copy of j - C.legs is j",
								"C.legs + (j - C.legs) = j",
								ByArith(fresh))
							c.Show(
								"y reads the probe's tap label at the seeds",
								By(
									given,
									fresh,
									back,
									pts.probe,
									nonzero[1],
									seedTaps.reads.At(
										c.TermAs[Nat]("j - C.legs"),
										c.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"),
										c.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. y(C.legs + i)"))))
						})
				}))
			separates := a.Have(
				"the labels on the taps tell the assignments apart: "+
					"the old ones the old part, the probe's the seeds",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»)",
						"y ∈ cone_assignments(«attach»)",
						"∀j:num. " +
							"    j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂ ⇒ " +
							"    COND(j < C.legs, l₁(j, «old»(x)), l₂(j - C.legs, «probe assignment»(x))) = " +
							"    COND(j < C.legs, l₁(j, «old»(y)), l₂(j - C.legs, «probe assignment»(y)))",
					},
					Conclusion: "x = y",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					ptsX := partsClauses(b, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
					ptsY := partsClauses(b, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, y)))
					agreeOld := b.Have(
						"the old taps carry the same labels at the two old parts",
						"∀j:num. j ∈ J₁ ⇒ l₁(j, «old»(x)) = l₁(j, «old»(y))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]()
							tap := c.Assume()
							old := c.Have(
								"an old tap is an old leg",
								"j < C.legs ∧ ¬(C.legs ≤ j)",
								ByArith(oldTaps.legs.At(j), tap))
							c.Show(
								"where the attached taps read the old ones",
								By(given, tap, old))
						}))
					agreeSeeds := b.Have(
						"the probe's taps carry the same labels at the two seed assignments",
						"∀j:num. j ∈ J₂ ⇒ l₂(j, «probe assignment»(x)) = l₂(j, «probe assignment»(y))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							tap := c.Assume()
							shifted := c.Have(
								"the copy C.legs + j of the tap j is a new leg, read back as j",
								"¬(C.legs + j < C.legs) ∧ C.legs ≤ C.legs + j ∧ C.legs + j - C.legs = j",
								ByArith())
							c.Show(
								"where the attached taps read the probe's",
								By(given, tap, shifted))
						}))
					sameOld := b.Have(
						"the old taps recover the old part",
						"«old»(x) = «old»(y)",
						By(
							oldTaps.separate.At(b.TermAs[Fun[Nat, Nat]]("«old»(x)"), b.TermAs[Fun[Nat, Nat]]("«old»(y)")),
							ptsX.old,
							ptsY.old,
							agreeOld))
					sameSeeds := b.Have(
						"the probe's taps recover the seeds",
						"«probe assignment»(x) = «probe assignment»(y)",
						By(
							seedTaps.separate.At(
								b.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"), b.TermAs[Fun[Nat, Nat]]("«probe assignment»(y)")),
							ptsX.probe,
							ptsY.probe,
							agreeSeeds))
					pointwise := b.Have(
						"so x and y agree at every number",
						"∀i:num. x(i) = y(i)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							c.Cases(c.TermAs[Bool]("i < C.arity"))
							c.When(
								"on a variable of C, the old parts agree",
								func(e *Argument, old Fact) {
									e.Show(
										"at i",
										By(sameOld, old, cone_context.ConeAssignmentPullDef))
								})
							c.Otherwise(
								"past them, i is the copy of the seed i - C.arity + 1",
								func(e *Argument, fresh Fact) {
									back := e.Have(
										"the copy of i - C.arity + 1 is i, and it is no port",
										"C.arity + (i - C.arity + 1) - 1 = i ∧ ¬(i - C.arity + 1 = 0)",
										ByArith(fresh))
									e.Show(
										"where the seed assignments agree",
										By(sameSeeds, back))
								})
						}))
					b.Show(
						"x and y are the same assignment",
						By(pointwise))
				}))
			a.Show(
				"the old taps and the copies of the probe's taps separate the attached context",
				Simp(Fwd(cone_context.ConeSeparatingDef)),
				By(tapLegs, finiteTaps, tapReads, separates))
		})
		decay := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f:((num → num) → num).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
			},
			Conclusion: "∃e M:real. cone_decays(K, ν, «attach», e, M)",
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
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			d := AttachClauses(a, At(ProbeAttachData, K, C, F, f))
			_, _, oldDecay := a.Unpack2(cone_context.ConeDecay.Read(context), "e₁", "M₁")
			d1 := a.Conjuncts(
				a.Unfolded(oldDecay, cone_context.ConeDecaysDef),
				"e₁ is positive",
				"the old coefficients decay at the rate e₁")
			_, _, seedDecay := a.Unpack2(cone_context.ConeDecay.Read(ProbeContextOn.Read(probe)), "e₂", "M₂")
			d2 := a.Conjuncts(
				a.Unfolded(seedDecay, cone_context.ConeDecaysDef),
				"e₂ is positive",
				"the probe's coefficients decay at the rate e₂")
			e, rate := a.ObtainAs[Real](
				"the smaller of the two rates is a positive rate below both",
				"∃e:real. &0 < e ∧ e ≤ e₁ ∧ e ≤ e₂",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("e₁ ≤ e₂"))
					b.When(
						"e₁ is the smaller",
						func(c *Argument, smaller Fact) {
							c.Take(c.TermAs[Real]("e₁"))
							c.Show(
								"e₁ is positive and at most e₂",
								ByArith(d1[0], smaller))
						})
					b.Otherwise(
						"e₂ is the smaller",
						func(c *Argument, larger Fact) {
							c.Take(c.TermAs[Real]("e₂"))
							c.Show(
								"e₂ is positive and below e₁",
								ByArith(d2[0], larger))
						})
				}))
			a.Take(e)
			a.Take(a.TermAs[Real]("M₁ + M₂"))
			termsNonneg := a.Have(
				"each term of an index sum is zero or the real of a number",
				"∀b:bool. ∀n:num. &0 ≤ COND(b, &0, &n)",
				Derive(func(b *Argument) {
					b.FixAs[Bool]()
					b.FixAs[Nat]()
					b.Cases(b.TermAs[Bool]("b"))
					b.When(
						"zero",
						func(c *Argument, holds Fact) {
							c.Show(
								"is not negative",
								ByArith(holds))
						})
					b.Otherwise(
						"the real of a number",
						func(c *Argument, fails Fact) {
							c.Show(
								"is not negative",
								ByArith(fails))
						})
				}))
			bound := a.Have(
				"a nonzero coefficient of the attached body is a product of an "+
					"old and a probe's nonzero coefficient, and decays at the rate e",
				Statement{
					Binders: "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attach»)",
						"«attach».body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "(∀j:num. ¬finite(«attach».body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ " +
						"ν(«attach».body(x).coeff(y)) ≤ " +
						"M₁ + M₂ - e * Σ_{j<«attach».legs} COND(finite(«attach».body(x).labels(j)), &0, &y(j, 0))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun2[Nat, Nat, Nat]]()
					given := b.Assume()
					pts := partsClauses(b, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
					coefficient := coefficientClauses(
						b,
						GroupPremises(isField, context, probe, argument, given, At(coefficients, K, ν, X, I, C, F, f, x)))
					inField := b.Conjuncts(
						coefficient.inField.At(y),
						"the old coefficient lies in K",
						"and the probe's")
					nonzero := b.Conjuncts(
						GroupPremises(given, coefficient.nonzero.At(y)),
						"the old coefficient is not zero",
						"nor the probe's")
					oldBound := b.Conjuncts(
						GroupPremises(
							pts.old,
							nonzero[0],
							d1[1].At(
								b.TermAs[Fun[Nat, Nat]]("«old»(x)"),
								b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)"))),
						"on an infinite old leg the old part of y carries the label of a number",
						"and the old coefficient decays")
					seedBound := b.Conjuncts(
						GroupPremises(
							pts.probe,
							nonzero[1],
							d2[1].At(
								b.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"),
								b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(C.legs + j)"))),
						"on an infinite leg of the probe y carries the label of a number from C.legs on",
						"and the probe's coefficient decays")
					numbers := b.Have(
						"on an infinite leg of the attached body, an old one or a probe's, y carries the label of a number",
						"∀j:num. ¬finite(«attach».body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]()
							infinite := c.Assume()
							c.Cases(c.TermAs[Bool]("j < C.legs"))
							c.When(
								"an infinite old leg",
								func(g *Argument, old Fact) {
									g.Show(
										"where y is its old part",
										By(d.Labels.At(x, j), old, infinite, oldBound[0].At(j)))
								})
							c.Otherwise(
								"an infinite leg of the probe, j - C.legs",
								func(g *Argument, fresh Fact) {
									back := g.Have(
										"the copy of j - C.legs is j",
										"C.legs + (j - C.legs) = j",
										ByArith(fresh))
									g.Show(
										"where y is read from C.legs on",
										By(d.Labels.At(x, j), fresh, infinite, back, seedBound[0].At(g.TermAs[Nat]("j - C.legs"))))
								})
						}))
					value := b.Have(
						"ν adds on the product of the two coefficients",
						"ν(«attach».body(x).coeff(y)) = ν(«oldCoeff»(x, y)) + ν(«seedCoeff»(x, y))",
						By(
							d.Coeff.At(x, y),
							ultrametric_log_abs.LogAbsProduct.Read(valuation).AsFact().At(
								b.TermAs[A]("«oldCoeff»(x, y)"),
								b.TermAs[A]("«seedCoeff»(x, y)")),
							inField[0],
							inField[1],
							nonzero[0],
							nonzero[1]))
					indices := b.TermAs[Fun[Nat, Real]](
						"λj:num. COND(finite(«attach».body(x).labels(j)), &0, &y(j, 0))")
					split := b.Have(
						"the index sum over the attached legs is the sum over the old legs and over the new ones",
						"Σ_{j<«attach».legs} COND(finite(«attach».body(x).labels(j)), &0, &y(j, 0)) = "+
							"Σ_{j<C.legs} COND(finite(«attach».body(x).labels(j)), &0, &y(j, 0)) + "+
							"Σ_{j<F.context.legs} COND(finite(«attach».body(x).labels(C.legs + j)), &0, &y(C.legs + j, 0))",
						By(
							d.Legs,
							real_sum.BelowSplit.At(b.TermAs[Nat]("C.legs"), b.TermAs[Nat]("F.context.legs"), indices)))
					oldSummand := b.TermAs[Fun[Nat, Real]](
						"λj:num. COND(finite(C.body(«old»(x)).labels(j)), &0, &COND(j < C.legs, y(j), λk:num. 0, 0))")
					seedSummand := b.TermAs[Fun[Nat, Real]](
						"λj:num. COND(finite(F.context.body(«probe assignment»(x)).labels(j)), &0, &y(C.legs + j, 0))")
					oldLegs := b.TermAs[Set[Nat]]("{j:num | j < C.legs}")
					seedLegs := b.TermAs[Set[Nat]]("{j:num | j < F.context.legs}")
					oldSum := b.Have(
						"on the old legs the attached body carries the old labels, and y is its old part",
						"Σ_{j<C.legs} COND(finite(«attach».body(x).labels(j)), &0, &y(j, 0)) = «old indices»(x, y)",
						By(d.Labels, real_sum.Congruence.At(oldLegs, indices, oldSummand)))
					seedSum := b.Have(
						"on the new legs it carries the probe's labels, so the sum "+
							"over them is the probe's index sum of y read from C.legs on",
						"Σ_{j<F.context.legs} COND(finite(«attach».body(x).labels(C.legs + j)), &0, &y(C.legs + j, 0)) = "+
							"«seed indices»(x, y)",
						By(
							d.ProbeLabels,
							real_sum.Congruence.At(
								seedLegs,
								b.TermAs[Fun[Nat, Real]](
									"λj:num. COND(finite(«attach».body(x).labels(C.legs + j)), &0, &y(C.legs + j, 0))"),
								seedSummand)))
					nonnegative := b.Have(
						"both index sums are sums of terms that are not negative",
						"&0 ≤ «old indices»(x, y) ∧ &0 ≤ «seed indices»(x, y)",
						By(termsNonneg, real_sum.Nonneg.At(oldLegs, oldSummand), real_sum.Nonneg.At(seedLegs, seedSummand)))
					oldSlower := b.Have(
						"at the rate e the old index sum counts for no more than at e₁",
						"e * «old indices»(x, y) ≤ e₁ * «old indices»(x, y)",
						By(
							rate,
							nonnegative,
							real_order_ring.LessEqMulRight.At(e, b.TermAs[Real]("e₁"), b.TermAs[Real]("«old indices»(x, y)"))))
					seedSlower := b.Have(
						"and the probe's no more than at e₂",
						"e * «seed indices»(x, y) ≤ e₂ * «seed indices»(x, y)",
						By(
							rate,
							nonnegative,
							real_order_ring.LessEqMulRight.At(e, b.TermAs[Real]("e₂"), b.TermAs[Real]("«seed indices»(x, y)"))))
					decays := b.Have(
						"ν of the product is the sum of the two values, each bounded by its "+
							"decay, and the rate e counts the index sums for no more than e₁ and e₂ do",
						"ν(«attach».body(x).coeff(y)) ≤ "+
							"M₁ + M₂ - e * Σ_{j<«attach».legs} COND(finite(«attach».body(x).labels(j)), &0, &y(j, 0))",
						ByArith(value, oldBound[1], seedBound[1], split, oldSum, seedSum, oldSlower, seedSlower))
					b.Show(
						"numbers on the infinite legs, and the decay",
						By(numbers, decays))
				}))
			a.Show(
				"the attached coefficients decay at the rate e from M₁ + M₂",
				Simp(Fwd(cone_context.ConeDecaysDef)),
				By(rate, bound))
		})
		attached := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f:((num → num) → num).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
			},
			Conclusion: "cone_context_on(K, ν, «attach»)",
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
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			d := AttachClauses(a, At(ProbeAttachData, K, C, F, f))
			seedContext := ProbeContextOn.Read(probe)
			fieldRing := field.RingOn.Read(isField)
			fieldRingTerm := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
			legsC := a.TermAs[Nat]("C.legs")
			legsP := a.TermAs[Nat]("F.context.legs")
			variables := a.Have(
				"each variable of the attached context, C's or a seed's copy, "+
					"has a finite nonempty alphabet and a sector of positive length",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < «attach».arity"},
					Conclusion: "finite(«attach».alphabet(i)) ∧ " +
						"«attach».alphabet(i) ≠ ∅ ∧ " +
						"fst(«attach».sector(i)) < snd(«attach».sector(i))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					below := b.Assume()
					b.Cases(b.TermAs[Bool]("i < C.arity"))
					b.When(
						"a variable of C",
						func(c *Argument, old Fact) {
							c.Show(
								"has C's alphabet and sector",
								By(old, d.Alphabet.At(i), d.Sector.At(i), cone_context.ConeAlphabets.Read(context).At(i)))
						})
					b.Otherwise(
						"the copy of the seed i - C.arity + 1",
						func(c *Argument, fresh Fact) {
							seed := c.TermAs[Nat]("i - C.arity + 1")
							back := c.Have(
								"i - C.arity + 1 is a variable of the probe",
								"i - C.arity + 1 < F.context.arity",
								ByArith(below, fresh, d.Arity))
							c.Show(
								"has the seed's alphabet and sector",
								By(
									fresh,
									back,
									d.Alphabet.At(i),
									d.Sector.At(i),
									cone_context.ConeAlphabets.Read(seedContext).At(seed)))
						})
				}))
			sites := a.Have(
				"its legs stand in the plane: the old legs at their sites, the new legs at the probe's",
				"∀j:num. j < «attach».legs ⇒ «attach».site(j) ∈ vec_plane",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]()
					below := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"an old leg stands at its old site",
						func(c *Argument, old Fact) {
							c.Show(
								"in the plane",
								By(d.Site.At(j), old, cone_context.ConeLegsInPlane.Read(context).At(j)))
						})
					b.Otherwise(
						"a new leg stands at the site of the probe's leg j - C.legs",
						func(c *Argument, fresh Fact) {
							back := c.Have(
								"j - C.legs is a leg of the probe",
								"j - C.legs < F.context.legs",
								ByArith(below, fresh, d.Legs))
							c.Show(
								"in the plane",
								By(
									d.Site.At(j),
									fresh,
									back,
									cone_context.ConeLegsInPlane.Read(seedContext).At(c.TermAs[Nat]("j - C.legs"))))
						})
				}))
			formats := a.Have(
				"its terms share one format: the old one on the old legs, the probe's on the new legs",
				Statement{
					Binders:    "∀x y:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attach»)", "y ∈ cone_assignments(«attach»)"},
					Conclusion: "«attach».body(x).labels = «attach».body(y).labels",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					ptsX := partsClauses(b, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
					ptsY := partsClauses(b, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, y)))
					oldSame := b.Have(
						"C has one format at the two old parts",
						"C.body(«old»(x)).labels = C.body(«old»(y)).labels",
						By(
							cone_context.ConeOneFormat.Read(context).At(
								b.TermAs[Fun[Nat, Nat]]("«old»(x)"), b.TermAs[Fun[Nat, Nat]]("«old»(y)")),
							ptsX.old,
							ptsY.old))
					seedSame := b.Have(
						"the probe has one format at the two seed assignments",
						"F.context.body(«probe assignment»(x)).labels = F.context.body(«probe assignment»(y)).labels",
						By(
							cone_context.ConeOneFormat.Read(seedContext).At(
								b.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"), b.TermAs[Fun[Nat, Nat]]("«probe assignment»(y)")),
							ptsX.probe,
							ptsY.probe))
					b.Show(
						"so the attached body has one format",
						By(d.Labels, oldSame, seedSame))
				}))
			infinite := a.Have(
				"an infinite leg of the attached body is an old leg or the copy of a probe's leg",
				Statement{
					Binders:    "∀x:(num → num). ∀j:num.",
					Hypotheses: []string{"x ∈ cone_assignments(«attach»)", "¬finite(«attach».body(x).labels(j))"},
					Conclusion: "j < «attach».legs",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					j := b.FixAs[Nat]()
					given := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"an old leg",
						func(c *Argument, old Fact) {
							c.Show(
								"is a leg",
								ByArith(old, d.Legs))
						})
					b.Otherwise(
						"past the old legs",
						func(c *Argument, fresh Fact) {
							pts := partsClauses(c, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
							seedLeg := c.Have(
								"j - C.legs is an infinite leg of the probe, so one of its legs",
								"j - C.legs < F.context.legs",
								By(
									cone_context.ConeInfiniteLegs.Read(seedContext).At(
										c.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"), c.TermAs[Nat]("j - C.legs")),
									pts.probe,
									given,
									d.Labels.At(x, j),
									fresh))
							c.Show(
								"so j is a leg",
								ByArith(seedLeg, fresh, d.Legs))
						})
				}))
			_, oldLevels := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N₁")
			_, seedLevels := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(seedContext), "N₂")
			levels := a.Have(
				"every level from N₁ + N₂ on is a level of the attached context",
				"∃N:num. ∀n:num. N ≤ n ⇒ cone_level(K, «attach», n)",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Nat]("N₁ + N₂"))
					n := b.FixAs[Nat]()
					above := b.Assume()
					oldLevel := b.Have(
						"n, at least N₁, is a level of C",
						"cone_level(K, C, n)",
						ByArith(oldLevels.At(n), above))
					seedLevel := b.Have(
						"and, at least N₂, a level of the probe's context",
						"cone_level(K, F.context, n)",
						ByArith(seedLevels.At(n), above))
					terms := b.Have(
						"at each assignment the truncated attached term is a nonzero tensor on its legs",
						Statement{
							Binders:    "∀x:(num → num).",
							Hypotheses: []string{"x ∈ cone_assignments(«attach»)"},
							Conclusion: "site_tensor_on(field_ring(K), " +
								"    {j:num | j < «attach».legs}, " +
								"    site_truncate(field_ring(K), n, «attach».body(x))) ∧ " +
								"site_nonzero(field_ring(K), site_truncate(field_ring(K), n, «attach».body(x)))",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Nat]]()
							given := c.Assume()
							pts := partsClauses(c, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
							oldPart := c.TermAs[Fun[Nat, Nat]]("«old»(x)")
							seedPart := c.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)")
							oldBody := c.TermAs[SiteTensor[A, Nat]]("C.body(«old»(x))")
							seedBody := c.TermAs[SiteTensor[A, Nat]]("F.context.body(«probe assignment»(x))")
							truncatedOld := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, C.body(«old»(x)))")
							truncatedSeed := c.TermAs[SiteTensor[A, Nat]](
								"site_truncate(field_ring(K), n, F.context.body(«probe assignment»(x)))")
							oldInfinite := c.Have(
								"the old body's infinite legs are among C's legs",
								"∀j:num. ¬finite(C.body(«old»(x)).labels(j)) ⇒ j < C.legs",
								By(pts.old, cone_context.ConeInfiniteLegs.Read(context)))
							inField := c.Have(
								"the old body's coefficients at the old part and the probe's at the seeds lie in K",
								"∀y:(num → num → num). "+
									"    C.body(«old»(x)).coeff(y) ∈ K.carrier ∧ "+
									"    F.context.body(«probe assignment»(x)).coeff(y) ∈ K.carrier",
								By(cone_context.ConeCoeffInField, isField, context, seedContext, pts.old, pts.probe))
							oldTerm := c.Conjuncts(
								GroupPremises(pts.old, c.Unfolded(oldLevel, cone_context.ConeLevelDef).At(oldPart)),
								"the old truncated term is a tensor on the old legs",
								"and it is nonzero")
							seedTerm := c.Conjuncts(
								GroupPremises(pts.probe, c.Unfolded(seedLevel, cone_context.ConeLevelDef).At(seedPart)),
								"the probe's truncated term is a tensor on its legs",
								"and it is nonzero")
							truncation := c.Have(
								"the truncated attached term is the two truncated terms side by side",
								"site_truncate(field_ring(K), n, «attach».body(x)) = "+
									"site_juxtapose(field_ring(K), "+
									"    C.legs, "+
									"    site_truncate(field_ring(K), n, C.body(«old»(x))), "+
									"    site_truncate(field_ring(K), n, F.context.body(«probe assignment»(x))))",
								By(
									d.Body.At(x),
									isField,
									oldInfinite,
									inField,
									tensor_family.SiteTruncateJuxtapose.At(K, legsC, n, oldBody, seedBody)))
							c.Show(
								"side by side, two nonzero tensors on their legs are a nonzero tensor on the attached legs",
								By(
									d.Legs,
									truncation,
									oldTerm[0],
									oldTerm[1],
									seedTerm[0],
									seedTerm[1],
									fieldRing,
									field.FieldIntegralDomain.Read(isField),
									tensor_family.SiteJuxtaposeOn.At(fieldRingTerm, legsC, legsP, truncatedOld, truncatedSeed),
									tensor_family.SiteJuxtaposeNonzero.At(fieldRingTerm, legsC, legsP, truncatedOld, truncatedSeed)))
						}))
					b.Show(
						"so n is a level of the attached context",
						Simp(Fwd(cone_context.ConeLevelDef)),
						By(terms))
				}))
			a.Show(
				"the clauses of a context",
				cone_context.ConeContextOn.Intro(
					Case(
						"the alphabets of the attached context are finite",
						By(variables)),
					Case(
						"and not empty",
						By(variables)),
					Case(
						"its sectors have positive length",
						By(variables)),
					Case(
						"its legs stand in the plane",
						By(sites)),
					Case(
						"its terms share one format",
						By(formats)),
					Case(
						"its infinite legs are legs",
						By(infinite)),
					Case(
						"every level from N₁ + N₂ on is a level of it",
						By(levels)),
					Case(
						"the old taps and the copies of the probe's taps separate it",
						By(GroupPremises(isField, context, probe, argument, At(taps, K, ν, X, I, C, F, f)))),
					Case(
						"and its coefficients decay",
						By(GroupPremises(valuation, context, probe, argument, At(decay, K, ν, X, I, C, F, f))))))
		})
		occurs := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀C:cone_context(A). " +
				"∀F:cone_probe(A). " +
				"∀f:((num → num) → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"probe_on(K, ν, X, I, F)",
				"probe_argument(C, X, I, f)",
			},
			Conclusion: "probe_occurs(K, «attach», F, λx:(num → num). f(«old»(x)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			context cone_context.ConeContextFact[on.K],
			F *Expr[ConeProbe[A]],
			probe Fact,
			f *Arrow[Fun[Nat, Nat], Nat],
			argument Fact,
		) {
			d := AttachClauses(a, At(ProbeAttachData, K, C, F, f))
			ring := field.RingOn.Read(isField)
			probeContextTerm := a.TermAs[ConeContext[A]]("F.context")
			reading := a.Have(
				"at an assignment the probe reads f at the old part on the port and the copies on the seeds",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attach»)"},
					Conclusion: "(λi:num. " +
						"    COND(i = 0, f(«old»(x)), COND(i < F.context.arity, x(C.arity + i - 1), 0))) = " +
						"«probe assignment»(x)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					pts := partsClauses(b, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
					pointwise := b.Have(
						"at each variable of the probe x reads f at the old part on "+
							"the port and the copy on a seed, and past them 0 either way",
						"∀i:num. "+
							"    COND(i = 0, f(«old»(x)), COND(i < F.context.arity, x(C.arity + i - 1), 0)) = "+
							"    COND(i = 0, f(«old»(x)), x(C.arity + i - 1))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]()
							c.Cases(c.TermAs[Bool]("i < F.context.arity"))
							c.When(
								"at a variable of the probe",
								func(e *Argument, variable Fact) {
									e.Show(
										"f at the old part or the copy",
										By(variable))
								})
							c.Otherwise(
								"past the variables",
								func(e *Argument, off Fact) {
									e.Show(
										"the copy reads 0",
										By(off, pts.seedZeros.At(i)))
								})
						}))
					b.Show(
						"so the two readings of the probe are one",
						By(pointwise))
				}))
			a.Show(
				"the reading occurs: the probe's legs past the old ones, "+
					"the seeds at their copies, the old coefficient the factor",
				Simp(Fwd(ProbeOccursDef), Fwd(ProbeOccurrenceDef)),
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Fun[Nat, Nat]]("λj:num. C.legs + j"))
					b.Take(b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λi:num. λx:(num → num). x(C.arity + i - 1)"))
					b.Take(b.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]](
						"λx:(num → num). λy:(num → num → num). " +
							"    COND(x ∈ cone_assignments(«attach») ∧ " +
							"        (∀j:num. C.legs + F.context.legs ≤ j ⇒ y(j) = (λk:num. 0)), " +
							"        «oldCoeff»(x, y), " +
							"        K.zero)"))
					oneToOne := b.Have(
						"the renumbering past the old legs is one-to-one",
						"injective_on({j:num | j < F.context.legs}, λj:num. C.legs + j)",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							c.FixAs[Nat]()
							same := c.Assume()
							c.Show(
								"C.legs + j cancels",
								ByArith(same))
						}))
					newLegs := b.Have(
						"the probe's leg j goes to the new leg C.legs + j, at the probe's site",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < F.context.legs"},
							Conclusion: "C.legs + j < «attach».legs ∧ «attach».site(C.legs + j) = F.context.site(j)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							below := c.Assume()
							shift := c.Have(
								"C.legs + j is a new leg, read back as j",
								"C.legs + j < «attach».legs ∧ ¬(C.legs + j < C.legs) ∧ C.legs + j - C.legs = j",
								ByArith(below, d.Legs))
							c.Show(
								"at the probe's site",
								By(shift, d.Site.At(c.TermAs[Nat]("C.legs + j"))))
						}))
					seedCopies := b.Have(
						"the copy of a seed has the seed's type and reads letters of its alphabet",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"0 < i ∧ i < F.context.arity"},
							Conclusion: "cone_type(«attach», F.context.sector(i), λx:(num → num). x(C.arity + i - 1)) ∧ " +
								"(∀x:(num → num). x ∈ cone_assignments(«attach») ⇒ x(C.arity + i - 1) ∈ F.context.alphabet(i))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]()
							seed := c.Assume()
							seedCopy := c.TermAs[Nat]("C.arity + i - 1")
							index := c.Have(
								"the copy of the seed i is a variable of the attached context, read back as i",
								"C.arity + i - 1 < «attach».arity ∧ "+
									"¬(C.arity + i - 1 < C.arity) ∧ "+
									"C.arity + i - 1 - C.arity + 1 = i",
								ByArith(seed, d.Arity))
							sector := c.Have(
								"with the seed's sector",
								"«attach».sector(C.arity + i - 1) = F.context.sector(i)",
								By(d.Sector.At(seedCopy), index))
							within := c.Have(
								"a sector lies within itself",
								"sector_within(F.context.sector(i), F.context.sector(i))",
								Simp(Fwd(plane_sector.SectorWithinDef)),
								ByArith())
							typed := c.Have(
								"so the copy has the seed's type",
								"cone_type(«attach», F.context.sector(i), λx:(num → num). x(C.arity + i - 1))",
								Simp(Fwd(cone_context.ConeTypeDef)),
								By(index, sector, within))
							letters := c.Have(
								"at an assignment the copy reads a letter of the seed's alphabet",
								"∀x:(num → num). x ∈ cone_assignments(«attach») ⇒ x(C.arity + i - 1) ∈ F.context.alphabet(i)",
								Derive(func(e *Argument) {
									x := e.FixAs[Fun[Nat, Nat]]()
									given := e.Assume()
									pts := partsClauses(e, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
									e.Show(
										"the attached assignment's letter at the copy",
										By(pts.seedLetters.At(i), seed))
								}))
							c.Show(
								"its type and its letters",
								By(typed, letters))
						}))
					factorIn := b.Have(
						"the factor lies in K: the old coefficient at an assignment, zero elsewhere",
						"∀x:(num → num). ∀y:(num → num → num). "+
							"    COND(x ∈ cone_assignments(«attach») ∧ "+
							"        (∀j:num. C.legs + F.context.legs ≤ j ⇒ y(j) = (λk:num. 0)), "+
							"        «oldCoeff»(x, y), "+
							"        K.zero) ∈ "+
							"    K.carrier",
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Nat]]()
							y := c.FixAs[Fun2[Nat, Nat, Nat]]()
							c.Cases(c.TermAs[Bool]("x ∈ cone_assignments(«attach»)"))
							c.When(
								"at an assignment",
								func(e *Argument, given Fact) {
									coefficient := coefficientClauses(
										e,
										GroupPremises(isField, context, probe, argument, given, At(coefficients, K, ν, X, I, C, F, f, x)))
									e.Show(
										"the old coefficient or zero",
										By(given, coefficient.inField.At(y), comm_ring.ZeroIn.Read(ring)))
								})
							c.Otherwise(
								"elsewhere",
								func(e *Argument, notGiven Fact) {
									e.Show(
										"zero",
										By(notGiven, comm_ring.ZeroIn.Read(ring)))
								})
						}))
					otherLegs := b.Have(
						"the factor reads the labels of the old legs and of the "+
							"legs past the attached ones, which are none of the new legs",
						Statement{
							Binders:    "∀x:(num → num). ∀y z:(num → num → num).",
							Hypotheses: []string{"∀j:num. (∀k:num. k < F.context.legs ⇒ j ≠ C.legs + k) ⇒ y(j) = z(j)"},
							Conclusion: "COND(x ∈ cone_assignments(«attach») ∧ " +
								"    (∀j:num. C.legs + F.context.legs ≤ j ⇒ y(j) = (λk:num. 0)), " +
								"    «oldCoeff»(x, y), " +
								"    K.zero) = " +
								"COND(x ∈ cone_assignments(«attach») ∧ " +
								"    (∀j:num. C.legs + F.context.legs ≤ j ⇒ z(j) = (λk:num. 0)), " +
								"    «oldCoeff»(x, z), " +
								"    K.zero)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Nat]]()
							c.FixAs[Fun2[Nat, Nat, Nat]]()
							c.FixAs[Fun2[Nat, Nat, Nat]]()
							agree := c.Assume()
							oldAgree := c.Have(
								"y and z agree on the old legs",
								"∀j:num. j < C.legs ⇒ y(j) = z(j)",
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]()
									below := e.Assume()
									apart := e.Have(
										"an old leg is no new leg",
										"∀k:num. k < F.context.legs ⇒ j ≠ C.legs + k",
										ByArith(below))
									e.Show(
										"so y and z agree there",
										By(agree.At(j), apart))
								}))
							farAgree := c.Have(
								"and past the attached legs",
								"∀j:num. C.legs + F.context.legs ≤ j ⇒ y(j) = z(j)",
								Derive(func(e *Argument) {
									j := e.FixAs[Nat]()
									far := e.Assume()
									apart := e.Have(
										"a leg past the attached ones is no new leg",
										"∀k:num. k < F.context.legs ⇒ j ≠ C.legs + k",
										ByArith(far))
									e.Show(
										"so y and z agree there",
										By(agree.At(j), apart))
								}))
							oldPart := c.Have(
								"so they have one old part",
								"(λj:num. COND(j < C.legs, y(j), λk:num. 0)) = (λj:num. COND(j < C.legs, z(j), λk:num. 0))",
								By(Normalized, oldAgree))
							c.Cases(c.TermAs[Bool]("∀j:num. C.legs + F.context.legs ≤ j ⇒ y(j) = (λk:num. 0)"))
							c.When(
								"y is zero past the attached legs",
								func(e *Argument, yZero Fact) {
									zZero := e.Have(
										"so is z",
										"∀j:num. C.legs + F.context.legs ≤ j ⇒ z(j) = (λk:num. 0)",
										By(yZero, farAgree))
									e.Show(
										"both factors are the one old coefficient",
										By(yZero, zZero, oldPart))
								})
							c.Otherwise(
								"y is not zero past the attached legs",
								func(e *Argument, yNotZero Fact) {
									zNotZero := e.Have(
										"nor is z",
										"¬(∀j:num. C.legs + F.context.legs ≤ j ⇒ z(j) = (λk:num. 0))",
										By(yNotZero, farAgree))
									e.Show(
										"both factors are zero",
										By(yNotZero, zNotZero))
								})
						}))
					body := b.Have(
						"at an assignment the attached coefficient is the probe's, read on the new legs, times the factor",
						Statement{
							Binders:    "∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{"x ∈ cone_assignments(«attach»)"},
							Conclusion: "«attach».body(x).coeff(y) = " +
								"F.context.body(«probe assignment»(x)).coeff( " +
								"    λj:num. COND(j < F.context.legs, y(C.legs + j), λk:num. 0)) * " +
								"COND(x ∈ cone_assignments(«attach») ∧ " +
								"    (∀j:num. C.legs + F.context.legs ≤ j ⇒ y(j) = (λk:num. 0)), " +
								"    «oldCoeff»(x, y), " +
								"    K.zero)",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Nat]]()
							y := c.FixAs[Fun2[Nat, Nat, Nat]]()
							given := c.Assume()
							pts := partsClauses(c, GroupPremises(probe, argument, given, At(parts, K, ν, X, I, C, F, f, x)))
							coefficient := coefficientClauses(
								c,
								GroupPremises(isField, context, probe, argument, given, At(coefficients, K, ν, X, I, C, F, f, x)))
							inField := c.Conjuncts(
								coefficient.inField.At(y),
								"the old coefficient lies in K",
								"and the probe's")
							oldCoefficient := c.TermAs[A]("«oldCoeff»(x, y)")
							seedCoefficient := c.TermAs[A]("«seedCoeff»(x, y)")
							c.Cases(c.TermAs[Bool]("∀j:num. C.legs + F.context.legs ≤ j ⇒ y(j) = (λk:num. 0)"))
							c.When(
								"y is zero past the attached legs",
								func(e *Argument, onLegs Fact) {
									past := e.Have(
										"so read on the new legs y is y from C.legs on",
										"∀j:num. ¬(j < F.context.legs) ⇒ y(C.legs + j) = (λk:num. 0)",
										Derive(func(g *Argument) {
											g.FixAs[Nat]()
											off := g.Assume()
											far := g.Have(
												"C.legs + j is past the attached legs",
												"C.legs + F.context.legs ≤ C.legs + j",
												ByArith(off))
											g.Show(
												"where y is zero",
												By(onLegs, far))
										}))
									cut := e.Have(
										"the probe reads y on its legs as it reads y from C.legs on",
										"(λj:num. COND(j < F.context.legs, y(C.legs + j), λk:num. 0)) = (λj:num. y(C.legs + j))",
										By(past))
									commute := e.Have(
										"the two coefficients commute in K",
										"«oldCoeff»(x, y) * «seedCoeff»(x, y) = «seedCoeff»(x, y) * «oldCoeff»(x, y)",
										By(At(comm_ring.MulCommOn.Read(ring), oldCoefficient, seedCoefficient), inField[0], inField[1]))
									e.Show(
										"the coefficient is the probe's times the old one",
										By(given, onLegs, cut, commute, d.Coeff.At(x, y)))
								})
							c.Otherwise(
								"y is not zero at some leg past the attached ones",
								func(e *Argument, offLegsLabel Fact) {
									_, far := e.ObtainAs[Nat](
										"a leg j past the attached legs where y is not zero",
										"∃j:num. C.legs + F.context.legs ≤ j ∧ ¬(y(j) = (λk:num. 0))",
										By(offLegsLabel))
									seedZero := e.Have(
										"there the probe's coefficient vanishes, its labels off its legs being zero",
										"«seedCoeff»(x, y) = K.zero",
										Derive(func(g *Argument) {
											nonzero := g.SupposeNot()
											back := g.Have(
												"j is the copy of the leg j - C.legs, which is past the probe's legs",
												"C.legs + (j - C.legs) = j ∧ ¬(j - C.legs < F.context.legs)",
												ByArith(far))
											g.Show(
												"where a nonzero coefficient of the probe reads zero, which y does not",
												By(
													far,
													back,
													ProbeContextOn.Read(probe),
													pts.probe,
													nonzero,
													At(
														cone_context.ConeCoeffOffLegs,
														K,
														ν,
														probeContextTerm,
														g.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"),
														g.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(C.legs + j)"),
														g.TermAs[Nat]("j - C.legs"))))
										}))
									cutIn := e.Have(
										"the probe's coefficient at y read on its legs lies in K",
										"F.context.body(«probe assignment»(x)).coeff( "+
											"    λj:num. COND(j < F.context.legs, y(C.legs + j), λk:num. 0)) ∈ "+
											"K.carrier",
										By(
											cone_context.ConeCoeffInField.At(
												K,
												ν,
												probeContextTerm,
												e.TermAs[Fun[Nat, Nat]]("«probe assignment»(x)"),
												e.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < F.context.legs, y(C.legs + j), λk:num. 0)")),
											isField,
											ProbeContextOn.Read(probe),
											pts.probe))
									e.Show(
										"both sides vanish",
										By(
											offLegsLabel,
											seedZero,
											inField[0],
											cutIn,
											d.Coeff.At(x, y),
											At(comm_ring.MulRightZeroOn.Read(ring), oldCoefficient),
											At(
												comm_ring.MulRightZeroOn.Read(ring),
												e.TermAs[A](
													"F.context.body(«probe assignment»(x)).coeff( "+
														"    λj:num. COND(j < F.context.legs, y(C.legs + j), λk:num. 0))"))))
								})
						}))
					b.Show(
						"a one-to-one renumbering at the probe's sites, the copies "+
							"for the seeds, and a factor in K reading the other legs",
						SplitConjAll(
							Case(
								"the renumbering is one-to-one",
								By(oneToOne)),
							Case(
								"it sends each leg of the probe to a new leg",
								By(newLegs)),
							Case(
								"at the probe's site",
								By(newLegs)),
							Case(
								"the copy of each seed has the seed's type",
								By(seedCopies)),
							Case(
								"and reads letters of the seed's alphabet",
								By(seedCopies)),
							Case(
								"the factor lies in K",
								By(factorIn)),
							Case(
								"the factor reads the legs that are no new legs",
								By(otherLegs)),
							Case(
								"at an assignment the new legs carry the probe's labels",
								By(reading, d.ProbeLabels)),
							Case(
								"and the coefficient is the probe's times the factor",
								By(body, reading))))
				}))
		})
		return ctx.Theorem(headline, func(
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
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			d := AttachClauses(a, At(ProbeAttachData, K, C, F, f))
			attachedContext := a.Have(
				"the attached context is a context",
				"cone_context_on(K, ν, «attach»)",
				By(At(attached, K, ν, X, I, C, F, f), valuation, context, probe, argument))
			variables := a.Have(
				"the attached context keeps the variables of C, with their alphabets and sectors",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < C.arity"},
					Conclusion: "i < «attach».arity ∧ " +
						"«attach».alphabet(i) = C.alphabet(i) ∧ " +
						"«attach».sector(i) = C.sector(i)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					below := b.Assume()
					within := b.Have(
						"i is a variable of the attached context",
						"i < «attach».arity",
						ByArith(below, d.Arity))
					b.Show(
						"where the alphabet and the sector are C's",
						By(within, below, d.Alphabet.At(i), d.Sector.At(i)))
				}))
			identity := a.Have(
				"the identity is one-to-one",
				"∀s:set(num). injective_on(s, λi:num. i)",
				By(functions.InjectiveOnDef))
			oldLegs := a.Have(
				"an old leg is a leg of the attached context, at its old site",
				"∀j:num. j < C.legs ⇒ j < «attach».legs ∧ «attach».site(j) = C.site(j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]()
					below := b.Assume()
					b.Show(
						"the attached context has C's legs first",
						ByArith(below, d.Legs, d.Site.At(j)))
				}))
			factorIn := a.Have(
				"the factor lies in K: the probe's coefficient at an assignment, zero elsewhere",
				"∀x:(num → num). ∀y:(num → num → num). "+
					"    COND(x ∈ cone_assignments(«attach»), «seedCoeff»(x, y), K.zero) ∈ K.carrier",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun2[Nat, Nat, Nat]]()
					b.Cases(b.TermAs[Bool]("x ∈ cone_assignments(«attach»)"))
					b.When(
						"at an assignment",
						func(c *Argument, given Fact) {
							coefficient := coefficientClauses(
								c,
								GroupPremises(isField, context, probe, argument, given, At(coefficients, K, ν, X, I, C, F, f, x)))
							c.Show(
								"the probe's coefficient",
								By(given, coefficient.inField.At(y)))
						})
					b.Otherwise(
						"elsewhere",
						func(c *Argument, notGiven Fact) {
							c.Show(
								"zero",
								By(notGiven, comm_ring.ZeroIn.Read(ring)))
						})
				}))
			newOnly := a.Have(
				"the factor reads the new legs only",
				Statement{
					Binders:    "∀x:(num → num). ∀y z:(num → num → num).",
					Hypotheses: []string{"∀j:num. (∀k:num. k < C.legs ⇒ j ≠ k) ⇒ y(j) = z(j)"},
					Conclusion: "COND(x ∈ cone_assignments(«attach»), «seedCoeff»(x, y), K.zero) = " +
						"COND(x ∈ cone_assignments(«attach»), «seedCoeff»(x, z), K.zero)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]()
					b.FixAs[Fun2[Nat, Nat, Nat]]()
					b.FixAs[Fun2[Nat, Nat, Nat]]()
					agree := b.Assume()
					shifted := b.Have(
						"y and z agree from C.legs on, where no old leg is",
						"∀j:num. y(C.legs + j) = z(C.legs + j)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							apart := c.Have(
								"C.legs + j is no old leg",
								"∀k:num. k < C.legs ⇒ C.legs + j ≠ k",
								ByArith())
							c.Show(
								"so y and z agree there",
								By(agree.At(c.TermAs[Nat]("C.legs + j")), apart))
						}))
					b.Show(
						"so the probe's coefficient reads the same",
						By(shifted))
				}))
			body := a.Have(
				"on the old legs the attached body carries the old labels, "+
					"and its coefficient is the old one times the factor",
				Statement{
					Binders:    "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«attach»)"},
					Conclusion: "(∀j:num. j < C.legs ⇒ «attach».body(x).labels(j) = C.body(«old»(x)).labels(j)) ∧ " +
						"«attach».body(x).coeff(y) = " +
						"C.body(«old»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * " +
						"COND(x ∈ cone_assignments(«attach»), «seedCoeff»(x, y), K.zero)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun2[Nat, Nat, Nat]]()
					given := b.Assume()
					b.Show(
						"the old coefficient times the probe's",
						By(given, d.Labels, d.Coeff.At(x, y)))
				}))
			factor := a.Have(
				"the identity on the old legs and the probe's coefficient "+
					"renumber the old legs into the attached context with a factor",
				"∃w:(num → num). ∃g:((num → num) → (num → num → num) → A). "+
					"    cone_leg_embedding(K, C, «attach», λi:num. i, w, g)",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Fun[Nat, Nat]]("λj:num. j"))
					b.Take(b.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]](
						"λx:(num → num). λy:(num → num → num). " +
							"    COND(x ∈ cone_assignments(«attach»), «seedCoeff»(x, y), K.zero)"))
					b.Show(
						"one-to-one, at the old sites, a factor in K reading "+
							"the new legs only, and the body as the old one times it",
						Simp(Fwd(cone_context.ConeLegEmbeddingDef)),
						By(identity, oldLegs, factorIn, newOnly, body))
				}))
			extension := a.Have(
				"so the attached context extends C along the identity",
				"cone_extension(K, ν, C, «attach», λi:num. i)",
				By(cone_context.ConeExtensionDef, context, attachedContext, identity, variables, factor))
			a.Show(
				"an extension along the identity, in which the reading occurs",
				By(extension, GroupPremises(isField, context, probe, argument, At(occurs, K, ν, X, I, C, F, f))))
		})
	}),
})}

// separatingTaps holds the four clauses of separating taps of a context.
type separatingTaps struct {
	legs     Fact // the taps are legs
	finite   Fact // a tap has finitely many labels
	reads    Fact // a nonzero coefficient carries the tap's label on each tap
	separate Fact // the labels on the taps tell the assignments apart
}

// separatingClauses reads the clauses of separating taps apart.
func separatingClauses(a *Argument, taps Fact) separatingTaps {
	c := a.Conjuncts(
		a.Unfolded(taps, cone_context.ConeSeparatingDef),
		"the taps are legs",
		"a tap has finitely many labels",
		"a nonzero coefficient carries the tap's label on each tap",
		"the labels on the taps tell the assignments apart")
	return separatingTaps{legs: c[0], finite: c[1], reads: c[2], separate: c[3]}
}

// assignmentParts holds the clauses of the parts of an assignment of the attached context, as its
// section in ProbeAttachExtension states them.
type assignmentParts struct {
	old         Fact // the old part is an assignment of C
	probe       Fact // the probe assignment is an assignment of the probe
	tail        Fact // x is 0 past the variables
	seedLetters Fact // at the copy of a seed x reads a letter of the seed's alphabet
	seedZeros   Fact // past the seeds the copies read 0
}

// partsClauses reads the clauses of an assignment of the attached context apart.
func partsClauses(a *Argument, parts Fact) assignmentParts {
	c := a.Conjuncts(
		parts,
		"the old part is an assignment of C",
		"f at the port and the copies at the seeds make an assignment of the probe",
		"x is 0 past the variables",
		"at the copy of a seed x reads a letter of the seed's alphabet",
		"past the seeds the copies read 0")
	return assignmentParts{old: c[0], probe: c[1], tail: c[2], seedLetters: c[3], seedZeros: c[4]}
}

// coefficientFacts holds the two clauses of the coefficients of the attached body at an assignment.
type coefficientFacts struct {
	inField Fact // both coefficients lie in K
	nonzero Fact // neither vanishes where the product does not
}

// coefficientClauses reads the clauses of the coefficients of the attached body apart.
func coefficientClauses(a *Argument, coefficients Fact) coefficientFacts {
	c := a.Conjuncts(
		coefficients,
		"both coefficients lie in K",
		"neither vanishes where the product does not")
	return coefficientFacts{inField: c[0], nonzero: c[1]}
}
