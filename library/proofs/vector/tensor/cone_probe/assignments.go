// assignments.go — the port of a probe is an argument of the probe's context.
//
// The product of two admissible arguments of a probe is an admissible argument.
//
// An argument of a context is an argument of the context with one more tap.
//
// The assignments of a probe are closed under the sum and the opposite taken variable by variable,
// and the opposite undoes a shift and itself.
//
// The seeds of a probe are a context.
//
// An admissible argument of a context is one of every context with the same variables and, read at
// the old part of the assignments, of every extension of the context; a function of values of the
// sector type that takes its values in a group is an admissible argument.
//
// The seeds of a probe with the port fixed at any letter of the port's group: they are a context,
// read off the probe's context, and they have the seed value, the shift of the port carrying the
// seeds at one letter to the seeds at another.

package cone_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbePortArgument — the port of a probe on X with the port sector I is an argument of type I in
// the probe's own context, with values in X: two assignments that agree on the variables whose
// sectors lie within I agree at the port, whose sector is I, and the port's letters lie in its
// alphabet, the carrier of X.
var ProbePortArgument = probePortArgumentThm{family.Add(registry.ProofEntry{
	Name: "ProbePortArgument",
	Key:  "prop_cc1fbf01335b111a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{"probe_on(K, ν, X, I, F)"},
		Conclusion: "probe_argument(F.context, X, I, λx:(num → num). x(0))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		probe Fact,
	) {
		port := a.Have(
			"the port's group is abelian on the port's alphabet",
			"abelian_group_on(F.group(0)) ∧ F.group(0).carrier = F.context.alphabet(0)",
			By(ProbeHasPort.Read(probe), ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0"))))
		within := a.Have(
			"the port's sector lies within I",
			"sector_within(F.context.sector(0), I)",
			Unfold(plane_sector.SectorWithinDef),
			ByArith(ProbePortSector.Read(probe)))
		letters := a.Have(
			"the port's letters lie in the carrier of X",
			"∀x:(num → num). x ∈ cone_assignments(F.context) ⇒ x(0) ∈ X.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				variable := b.Have(
					"0 is a variable of F",
					"0 ∈ {i:num | i < F.context.arity}",
					BySets(ProbeHasPort.Read(probe)))
				choice := b.Simplified(xIn, Fwd(cone_context.ConeAssignmentsDef))
				b.Show(
					"the letter at the port lies in the port's alphabet",
					BySets(IndexLaws(choice, variable), port, ProbePortGroup.Read(probe)))
			}))
		a.Show(
			"so the port has the type I and its values lie in X",
			Unfold(ProbeArgumentDef),
			By(letters, ProbeHasPort.Read(probe), within, cone_context.ConeTypeDef))
	}),
})}

// ProbeArgumentProduct — in a group X, the product of two arguments of type I with values in X is
// again an argument of type I with values in X: two assignments that agree on the variables of
// sectors within I give each factor one value, hence the product one value, and the group's
// product keeps its carrier.
var ProbeArgumentProduct = probeArgumentProductThm{family.Add(registry.ProofEntry{
	Name: "ProbeArgumentProduct",
	Key:  "prop_4331eb5a2fa79422",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). ∀X:group_ops(num). ∀I:prod(real, real). ∀f g:((num → num) → num).",
		Hypotheses: []string{
			"group_on(X)",
			"probe_argument(C, X, I, f)",
			"probe_argument(C, X, I, g)",
		},
		Conclusion: "probe_argument(C, X, I, λx:(num → num). X.mul(g(x), f(x)))",
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		f, g *Arrow[Fun[Nat, Nat], Nat],
		groupX, argumentF, argumentG Fact,
	) {
		fParts := a.Conjuncts(
			a.Unfolded(argumentF, ProbeArgumentDef),
			"f has the type I",
			"f takes its values in X")
		gParts := a.Conjuncts(
			a.Unfolded(argumentG, ProbeArgumentDef),
			"g has the type I",
			"g takes its values in X")
		a.Show(
			"so the product has the type I, and its values lie in X",
			Unfold(ProbeArgumentDef),
			By(fParts[0], fParts[1], gParts[0], gParts[1], group.MulIn.Read(groupX), cone_context.ConeTypeDef))
	}),
})}

// ProbeArgumentTap — an argument f of type I with values in X in a context C is one in C with one
// more tap, of any function g at any site b: a tap adds a leg and no variable, so C with the tap has
// the assignments, the arity and the sectors of C, through which alone an argument is read.
var ProbeArgumentTap = probeArgumentTapThm{family.Add(registry.ProofEntry{
	Name:    "ProbeArgumentTap",
	Key:     "prop_2b5d0dad660bc413",
	Reading: "An argument of a context is an argument of the context with one more tap.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f g:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_argument(cone_tap(K, C, g, b), X, I, f)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		f, g *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		argument Fact,
	) {
		sameVariables := a.Have(
			"a tap adds a leg and no variable: C with the tap "+
				"has the assignments, the arity and the sectors of C",
			"cone_assignments(cone_tap(K, C, g, b)) = cone_assignments(C) ∧ "+
				"cone_tap(K, C, g, b).arity = C.arity ∧ "+
				"cone_tap(K, C, g, b).sector = C.sector",
			Simp(
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(cone_tap.ConeTapDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef)),
			Basic())
		a.Show(
			"so f, an argument in C, is one in C with the tap",
			Simp(Fwd(ProbeArgumentDef), Fwd(cone_context.ConeTypeDef), Fwd(sameVariables)),
			Derive(func(c *Argument) {
				c.Show(
					"read through the variables of C, the two say the same",
					By(c.Simplified(argument, Fwd(ProbeArgumentDef), Fwd(cone_context.ConeTypeDef))))
			}))
	}),
})}

// ProbeAssignmentGroup — for two assignments z and d of a probe, the sum z + d and the opposite -z
// are assignments, -(z + d) + d = -z, and -(-z) = z. At each variable these are the laws of the
// variable's abelian group, whose carrier is the variable's alphabet; past the variables both sides
// read 0, as every assignment does.
var ProbeAssignmentGroup = probeAssignmentGroupThm{family.Add(registry.ProofEntry{
	Name: "ProbeAssignmentGroup",
	Key:  "prop_509256aa04d96c51",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀z d:(num → num).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, F)",
			"z ∈ cone_assignments(F.context)",
			"d ∈ cone_assignments(F.context)",
		},
		Conclusion: "probe_add(F, z, d) ∈ cone_assignments(F.context) ∧ " +
			"probe_neg(F, z) ∈ cone_assignments(F.context) ∧ " +
			"probe_add(F, probe_neg(F, probe_add(F, z, d)), d) = probe_neg(F, z) ∧ " +
			"probe_neg(F, probe_neg(F, z)) = z",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		z, d *Arrow[Nat, Nat],
		probe, zIn, dIn Fact,
	) {
		letters := a.Have(
			"an assignment of the probe reads a letter of each variable's alphabet, and 0 past the variables",
			"∀u:(num → num). "+
				"    u ∈ cone_assignments(F.context) ⇔ "+
				"    (∀i:num. i < F.context.arity ⇒ u(i) ∈ F.context.alphabet(i)) ∧ "+
				"    (∀i:num. ¬(i < F.context.arity) ⇒ u(i) = 0)",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets())
		// The group of the variable i, which holds the letters of z and d there.
		groupAt := func(b *Argument) (*Expr[GroupOps[Nat]], *Expr[Nat], *Expr[Nat]) {
			return b.TermAs[GroupOps[Nat]]("F.group(i)"), b.TermAs[Nat]("z(i)"), b.TermAs[Nat]("d(i)")
		}
		sumIn := a.Have(
			"the sum reads a product of letters in each variable's group, and 0 past the variables",
			"(∀i:num. i < F.context.arity ⇒ probe_add(F, z, d, i) ∈ F.context.alphabet(i)) ∧ "+
				"(∀i:num. ¬(i < F.context.arity) ⇒ probe_add(F, z, d, i) = 0)",
			SplitConj(
				Case(
					"at a variable",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						G, zi, di := groupAt(b)
						b.Show(
							"the group's product keeps its carrier, the variable's alphabet",
							By(
								letters.At(z),
								letters.At(d),
								ProbeGroupsAbelian.Read(probe).At(i),
								below,
								zIn,
								dIn,
								ProbeAddDef,
								group.MulIn.At(G, zi, di),
								abelian_group.GroupOn.At(G)))
					})),
				Case(
					"past the variables",
					By(ProbeAddDef))))
		negIn := a.Have(
			"the opposite reads an inverse in each variable's group, and 0 past the variables",
			"(∀i:num. i < F.context.arity ⇒ probe_neg(F, z, i) ∈ F.context.alphabet(i)) ∧ "+
				"(∀i:num. ¬(i < F.context.arity) ⇒ probe_neg(F, z, i) = 0)",
			SplitConj(
				Case(
					"at a variable",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						G, zi, _ := groupAt(b)
						b.Show(
							"the group's inverse keeps its carrier",
							By(
								letters.At(z),
								ProbeGroupsAbelian.Read(probe).At(i),
								below,
								zIn,
								ProbeNegDef,
								group.InvIn.At(G, zi),
								abelian_group.GroupOn.At(G)))
					})),
				Case(
					"past the variables",
					By(ProbeNegDef))))
		cancel := a.Have(
			"-(z + d) + d = -z",
			"probe_add(F, probe_neg(F, probe_add(F, z, d)), d) = probe_neg(F, z)",
			Simp(Fwd(ProbeAddDef), Fwd(ProbeNegDef)),
			Funext(),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Cases(b.TermAs[Bool]("i < F.context.arity"))
				b.When(
					"at a variable the group is abelian, so (z d)⁻¹ d = z⁻¹ d⁻¹ d = z⁻¹",
					func(c *Argument, below Fact) {
						G, zi, di := groupAt(c)
						c.Show(
							"the inverse of a product is the product of the inverses, and d⁻¹ d cancels",
							By(
								letters.At(z),
								letters.At(d),
								ProbeGroupsAbelian.Read(probe).At(i),
								below,
								zIn,
								dIn,
								abelian_group.NegAddOn.At(G, zi, di),
								group.InvMulCancelRightOn.At(G, di, c.TermAs[Nat]("F.group(i).inv(z(i))")),
								group.InvIn.At(G, zi),
								abelian_group.GroupOn.At(G)))
					})
				b.Otherwise(
					"past the variables both read 0",
					func(c *Argument, off Fact) {
						c.Show(
							"neither side reads a letter there",
							By(off))
					})
			}))
		twice := a.Have(
			"-(-z) = z",
			"probe_neg(F, probe_neg(F, z)) = z",
			Simp(Fwd(ProbeNegDef)),
			Funext(),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Cases(b.TermAs[Bool]("i < F.context.arity"))
				b.When(
					"at a variable an inverse inverted is the letter",
					func(c *Argument, below Fact) {
						G, zi, _ := groupAt(c)
						c.Show(
							"in the variable's group",
							By(
								letters.At(z),
								ProbeGroupsAbelian.Read(probe).At(i),
								below,
								zIn,
								group.InvInvOn.At(G, zi),
								abelian_group.GroupOn.At(G)))
					})
				b.Otherwise(
					"past the variables z reads 0",
					func(c *Argument, off Fact) {
						c.Show(
							"as z is an assignment",
							By(off, letters.At(z), zIn))
					})
			}))
		a.Show(
			"so the sum and the opposite are assignments, and the two identities hold",
			By(
				sumIn,
				negIn,
				cancel,
				twice,
				letters.At(a.TermAs[Fun[Nat, Nat]]("probe_add(F, z, d)")),
				letters.At(a.TermAs[Fun[Nat, Nat]]("probe_neg(F, z)"))))
	}),
})}

// ProbeSeedsContext — the seeds of a probe are a context: the port's group is abelian on the port's
// alphabet, so its identity is a letter of the port, and the seeds are the probe's context with the
// port fixed at that letter (ProbeFixedPortContext).
var ProbeSeedsContext = probeSeedsContextThm{family.Add(registry.ProofEntry{
	Name:    "ProbeSeedsContext",
	Key:     "prop_3212cbef53235b0b",
	Reading: "The seeds of a probe are a context.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{"probe_on(K, ν, X, I, F)"},
		Conclusion: "cone_context_on(K, ν, probe_seeds(F))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		probe Fact,
	) {
		port := a.Conjuncts(
			GroupPremises(ProbeHasPort.Read(probe), ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0"))),
			"the port's group is abelian",
			"its carrier is the port's alphabet")
		identity := a.Have(
			"the identity of the port's group is a letter of the port",
			"F.group(0).one ∈ F.context.alphabet(0)",
			By(Normalized, port[1], group.OneIn.Read(abelian_group.GroupOn.Read(port[0]))))
		a.Show(
			"the seeds are the context with the port fixed at the identity of its group",
			By(
				ProbeContextOn.Read(probe),
				ProbeHasPort.Read(probe),
				identity,
				ProbeSeedsDef,
				At(ProbeFixedPortContext, K, ν, F, a.TermAs[Nat]("F.group(0).one"))))
	}),
})}

// ProbeFixedPortContext — where the context of F is a context with a port, fixing the port at a
// letter c of its alphabet leaves a context on the seeds, whose assignments with c set at the port
// are assignments of F's context: an assignment y of the seeds gives c at the port, y(i - 1) at the
// seed i and 0 past the variables, each a letter of its alphabet; y is read back off the seeds one
// variable further on, so setting c at the port is one to one; and the body at y is F's at that
// assignment (ConeEmbeddedContext).
var ProbeFixedPortContext = probeFixedPortContextThm{family.Add(registry.ProofEntry{
	Name: "ProbeFixedPortContext",
	Key:  "prop_795ca071841822a5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀F:cone_probe(A). ∀c:num.",
		Hypotheses: []string{
			"cone_context_on(K, ν, F.context)",
			"0 < F.context.arity",
			"c ∈ F.context.alphabet(0)",
		},
		Conclusion: "cone_context_on(K, ν, «seedsAt»(c)) ∧ " +
			"(∀y:(num → num). " +
			"    y ∈ cone_assignments(«seedsAt»(c)) ⇒ «withPort»(c, y) ∈ cone_assignments(F.context))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		F *Expr[ConeProbe[A]],
		c *Expr[Nat],
		context, port, portLetter Fact,
	) {
		lifted := a.Have(
			"an assignment of the seeds with c at the port is an assignment of the probe",
			Statement{
				Binders:    "∀y:(num → num).",
				Hypotheses: []string{"y ∈ cone_assignments(«seedsAt»(c))"},
				Conclusion: "«withPort»(c, y) ∈ cone_assignments(F.context)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("y")
				letters := b.Conjuncts(
					b.Simplified(
						b.Assume(),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(indexed_functions.IndexedFunctionsDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef)),
					"on a seed y reads a letter of the alphabet one variable further on",
					"and off the seeds it reads 0")
				onVariables := b.Have(
					"at the port the assignment reads c, at a seed i the letter y(i - 1)",
					"∀i:num. i < F.context.arity ⇒ «withPort»(c, y, i) ∈ F.context.alphabet(i)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						below := d.Assume()
						d.Cases(d.TermAs[Bool]("i = 0"))
						d.When(
							"at the port, c",
							func(e *Argument, isPort Fact) {
								e.Show(
									"a letter of the port",
									By(Normalized, isPort, portLetter))
							})
						d.Otherwise(
							"past the port, y's letter at i - 1",
							func(e *Argument, pastPort Fact) {
								e.Show(
									"a letter of the variable i",
									ByArith(pastPort, letters[0].At(e.TermAs[Nat]("i - 1")), below))
							})
					}))
				offVariables := b.Have(
					"past the variables the assignment reads y past the seeds, which is 0",
					"∀i:num. ¬(i < F.context.arity) ⇒ «withPort»(c, y, i) = 0",
					ByArith(port, letters[1]))
				b.Show(
					"so the assignment with c at the port is one of the probe",
					Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(Normalized, onVariables, offVariables))
			}))
		alphabets := a.Have(
			"each seed has the finite alphabet and the sector of the variable one further on",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < F.context.arity - 1"},
				Conclusion: "finite(F.context.alphabet(i + 1)) ∧ " +
					"F.context.alphabet(i + 1) ≠ ∅ ∧ " +
					"fst(F.context.sector(i + 1)) < snd(F.context.sector(i + 1))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				seed := b.Assume()
				next := b.Have(
					"i + 1 is a variable of the probe",
					"i + 1 < F.context.arity",
					ByArith(seed))
				b.Show(
					"the probe's variable i + 1",
					By(next, cone_context.ConeAlphabets.Read(context).At(b.TermAs[Nat]("i + 1"))))
			}))
		oneToOne := a.Have(
			"setting c at the port keeps an assignment's letter at i at i + 1, so it is one to one",
			"injective_on(cone_assignments(«seedsAt»(c)), «withPort»(c))",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				same := b.Assume()
				b.Do(Funext())
				b.FixAs[Nat]("i")
				atSeed := b.Have(
					"the two assignments with c at the port agree at the seed i + 1",
					"«withPort»(c, x, i + 1) = «withPort»(c, y, i + 1)",
					By(same))
				b.Show(
					"where they read x(i) and y(i)",
					ByArith(atSeed))
			}))
		reads := a.Have(
			"the seeds at c have the probe's legs at its sites, "+
				"and their body at y is the probe's with c at the port",
			"cone_reads_along(F.context, «seedsAt»(c), «withPort»(c))",
			Simp(
				Fwd(cone_context.ConeReadsAlongDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef),
				Fwd(cone_context.ConeBodyDef)),
			Basic())
		a.Show(
			"so the seeds at c are the probe's context read along setting c at the port, a context",
			By(
				context,
				alphabets,
				lifted,
				oneToOne,
				reads,
				cone_context.ConeArityDef,
				cone_context.ConeAlphabetDef,
				cone_context.ConeSectorDef,
				At(
					cone_context.ConeEmbeddedContext,
					K,
					ν,
					a.TermAs[ConeContext[A]]("F.context"),
					a.TermAs[ConeContext[A]]("«seedsAt»(c)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«withPort»(c)"))))
	}),
})}

// ProbeFixedPortValue — the seeds of a probe with the port fixed at any letter c of its group have
// the seed value: for letters a and b of X the probe's shift by the assignment with a⁻¹b at the port
// and the identity at the seeds carries the assignments of the seeds with a at the port to those with
// b, so, read along setting a at the port (TruncationRestrictionReindex) and on the assignments of
// the seeds at a alone (TruncationRestrictionOnIndexSet), it restricts the seeds at b to the seeds
// at a, and the seeds at b have no larger cone value (ConeValueRestriction); moving the port from
// the identity to c and back, the two values agree.
var ProbeFixedPortValue = probeFixedPortValueThm{family.Add(registry.ProofEntry{
	Name: "ProbeFixedPortValue",
	Key:  "prop_25ac08d15d1aef03",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀c:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"c ∈ X.carrier",
		},
		Conclusion: "cone_value(K, p, «seedsAt»(c)) = probe_seed_value(K, p, F)",
		Abbrev: Abbrev{
			// The assignment of the probe moving the port from a to b: a⁻¹b at the port, the
			// identity at each seed.
			{Name: "portShift", Text: "λa b:num. λi:num. " +
				"    COND(i < F.context.arity, " +
				"        COND(i = 0, F.group(0).mul(F.group(0).inv(a), b), F.group(i).one), " +
				"        0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		c *Expr[Nat],
		functional, probe, letter Fact,
	) {
		portGroup := a.TermAs[GroupOps[Nat]]("F.group(0)")
		moving := a.Have(
			"moving the port from a to b does not raise the cone value of the seeds",
			Statement{
				Binders:    "∀a b:num.",
				Hypotheses: []string{"a ∈ X.carrier", "b ∈ X.carrier"},
				Conclusion: "cone_value(K, p, «seedsAt»(b)) ≤ cone_value(K, p, «seedsAt»(a))",
			},
			Derive(func(b *Argument) {
				from := b.FixAs[Nat]("a")
				to := b.FixAs[Nat]("b")
				letters := b.Conjuncts(
					b.Assume(),
					"a is a letter of X",
					"and so is b")
				port := b.Conjuncts(
					b.Have(
						"the port's group is a group holding a and b",
						"group_on(F.group(0)) ∧ a ∈ F.group(0).carrier ∧ b ∈ F.group(0).carrier",
						By(
							Normalized,
							ProbeGroupsAbelian.Read(probe).At(b.TermAs[Nat]("0")),
							ProbeHasPort.Read(probe),
							ProbePortGroup.Read(probe),
							letters[0],
							letters[1],
							abelian_group.GroupOn.At(portGroup))),
					"the port's group is a group",
					"holding a",
					"and b")
				portLetters := b.Have(
					"a and b are letters of the port's alphabet, the carrier of its group",
					"a ∈ F.context.alphabet(0) ∧ b ∈ F.context.alphabet(0)",
					By(
						Normalized,
						ProbeGroupsAbelian.Read(probe).At(b.TermAs[Nat]("0")),
						ProbeHasPort.Read(probe),
						port[1],
						port[2]))
				fromSeeds := b.Conjuncts(
					GroupPremises(
						ProbeContextOn.Read(probe),
						ProbeHasPort.Read(probe),
						portLetters,
						At(ProbeFixedPortContext, K, ν, F, from)),
					"the seeds at a are a context",
					"whose assignments with a at the port are the probe's")
				toSeeds := b.Conjuncts(
					GroupPremises(
						ProbeContextOn.Read(probe),
						ProbeHasPort.Read(probe),
						portLetters,
						At(ProbeFixedPortContext, K, ν, F, to)),
					"the seeds at b are a context",
					"whose assignments with b at the port are the probe's")
				shiftLetters := b.Have(
					"the shift reads a⁻¹b at the port and the identity at a seed, letters of their alphabets",
					"∀i:num. i < F.context.arity ⇒ «portShift»(a, b, i) ∈ F.context.alphabet(i)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						d.Cases(d.TermAs[Bool]("i = 0"))
						d.When(
							"at the port, a product in the port's group",
							func(e *Argument, isPort Fact) {
								e.Show(
									"which the group's product and inverse keep",
									By(
										isPort,
										below,
										port[1],
										port[2],
										ProbeGroupsAbelian.Read(probe).At(e.TermAs[Nat]("0")),
										group.MulIn.Read(port[0]),
										group.InvIn.Read(port[0])))
							})
						d.Otherwise(
							"at a seed, the identity of the seed's group",
							func(e *Argument, isSeed Fact) {
								seedGroup := e.TermAs[GroupOps[Nat]]("F.group(i)")
								e.Show(
									"which lies in the seed's alphabet",
									By(
										Normalized,
										isSeed,
										below,
										ProbeGroupsAbelian.Read(probe).At(i),
										abelian_group.GroupOn.At(seedGroup),
										group.OneIn.At(seedGroup)))
							})
					}))
				shift := b.TermAs[Fun[Nat, Nat]]("«portShift»(a, b)")
				shiftIn := b.Have(
					"so the shift is an assignment of the probe",
					"«portShift»(a, b) ∈ cone_assignments(F.context)",
					Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(shiftLetters))
				S, restriction := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(shiftIn, ProbeShift.Read(probe).At(shift)),
					"S")
				shifted := b.Conjuncts(
					restriction,
					"the shift's sites lie in the plane",
					"and the shift is a symmetry of the probe's context there")
				shiftedBodies := b.Unfolded(shifted[1], cone_restriction.ConeSymmetryDef)
				moved := b.Have(
					"the shift carries an assignment of the seeds with a at the port to the one with b",
					Statement{
						Binders:    "∀y:(num → num).",
						Hypotheses: []string{"y ∈ cone_assignments(«seedsAt»(a))"},
						Conclusion: "probe_add(F, «withPort»(a, y), «portShift»(a, b)) = «withPort»(b, y)",
					},
					Derive(func(d *Argument) {
						y := d.FixAs[Fun[Nat, Nat]]("y")
						assigned := d.Assume()
						lift := d.Conjuncts(
							d.Simplified(
								GroupPremises(assigned, fromSeeds[1].At(y)),
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(indexed_functions.IndexedFunctionsDef)),
							"with a at the port, y gives a letter of each variable's alphabet",
							"and 0 past the variables")
						d.Show(
							"at each variable the shift multiplies the letter by the shift's",
							Simp(Fwd(ProbeAddDef)),
							Funext(),
							Derive(func(e *Argument) {
								i := e.FixAs[Nat]("i")
								e.Cases(e.TermAs[Bool]("i < F.context.arity"))
								e.When(
									"on a variable",
									func(f *Argument, variable Fact) {
										f.Cases(f.TermAs[Bool]("i = 0"))
										f.When(
											"at the port a times a⁻¹b is b",
											func(g *Argument, isPort Fact) {
												g.Show(
													"a cancels",
													By(variable, isPort, port[0], port[1], port[2], group.MulInvCancelLeftOn.At(portGroup, from, to)))
											})
										f.Otherwise(
											"at a seed the letter y(i - 1) times the identity is the letter",
											func(g *Argument, isSeed Fact) {
												seedGroup := g.TermAs[GroupOps[Nat]]("F.group(i)")
												g.Show(
													"the identity of the seed's group",
													By(
														isSeed,
														variable,
														lift[0].At(i),
														ProbeGroupsAbelian.Read(probe).At(i),
														abelian_group.GroupOn.At(seedGroup),
														group.RightIdentityOn.At(seedGroup, g.TermAs[Nat]("y(i - 1)"))))
											})
									})
								e.Otherwise(
									"past the variables both read 0",
									func(f *Argument, off Fact) {
										f.Show(
											"y is 0 past the seeds",
											ByArith(off, ProbeHasPort.Read(probe), lift[1]))
									})
							}))
					}))
				agree := b.Have(
					"on the assignments of the seeds at a, the seeds at b and at a are "+
						"the probe's body at the shifted and at the unshifted assignment",
					Statement{
						Binders:    "∀y:(num → num).",
						Hypotheses: []string{"y ∈ cone_assignments(«seedsAt»(a))"},
						Conclusion: "«withPort»(a, y) ∈ cone_assignments(F.context) ∧ " +
							"«seedsAt»(b).body(y) = F.context.body(probe_add(F, «withPort»(a, y), «portShift»(a, b))) ∧ " +
							"«seedsAt»(a).body(y) = F.context.body(«withPort»(a, y))",
					},
					Derive(func(d *Argument) {
						y := d.FixAs[Fun[Nat, Nat]]("y")
						assigned := d.Assume()
						d.Show(
							"the body of the seeds at a letter is the probe's with that letter at the port",
							By(assigned, moved.At(y), fromSeeds[1].At(y), cone_context.ConeBodyDef))
					}))
				fromAssignments := b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«seedsAt»(a))")
				sites := b.TermAs[Fun[Nat, Fun[Nat, Real]]]("F.context.site")
				reindexed := b.Have(
					"read along setting a at the port, the shifted probe restricts to the probe",
					"truncation_restriction(K, "+
						"    ν, "+
						"    S, "+
						"    cone_assignments(«seedsAt»(a)), "+
						"    λy:(num → num). F.context.body(probe_add(F, «withPort»(a, y), «portShift»(a, b))), "+
						"    F.context.site, "+
						"    λy:(num → num). F.context.body(«withPort»(a, y)), "+
						"    F.context.site)",
					By(
						agree,
						shiftedBodies,
						At(
							truncation_restriction.TruncationRestrictionReindex,
							K,
							ν,
							S,
							fromAssignments,
							b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(F.context)"),
							b.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«withPort»(a)"),
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
								"λz:(num → num). F.context.body(probe_add(F, z, «portShift»(a, b)))"),
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). F.context.body(z)"),
							sites,
							sites)))
				pulled := b.Have(
					"on those assignments the two are the seeds at b and the seeds at a",
					"truncation_restriction(K, "+
						"    ν, "+
						"    S, "+
						"    cone_assignments(«seedsAt»(a)), "+
						"    λy:(num → num). «seedsAt»(b).body(y), "+
						"    F.context.site, "+
						"    λy:(num → num). «seedsAt»(a).body(y), "+
						"    F.context.site)",
					By(
						agree,
						reindexed,
						At(
							truncation_restriction.TruncationRestrictionOnIndexSet,
							K,
							ν,
							S,
							fromAssignments,
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
								"λy:(num → num). F.context.body(probe_add(F, «withPort»(a, y), «portShift»(a, b)))"),
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
								"λy:(num → num). F.context.body(«withPort»(a, y))"),
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). «seedsAt»(b).body(y)"),
							b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). «seedsAt»(a).body(y)"),
							sites,
							sites)))
				b.Show(
					"so the seeds at b, restricted from the seeds at a, have no larger cone value",
					By(
						functional,
						fromSeeds[0],
						toSeeds[0],
						shifted[0],
						pulled,
						cone_context.ConeArityDef,
						cone_context.ConeAlphabetDef,
						cone_context.ConeSectorDef,
						cone_context.ConeSiteDef,
						cone_restriction.ConeValueRestriction.At(
							K,
							ν,
							p,
							b.TermAs[ConeContext[A]]("«seedsAt»(a)"),
							b.TermAs[ConeContext[A]]("«seedsAt»(b)"),
							S)))
			}))
		one := a.TermAs[Nat]("F.group(0).one")
		identity := a.Have(
			"the identity of the port's group is a letter of X",
			"F.group(0).one ∈ X.carrier",
			By(
				Normalized,
				ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0")),
				ProbeHasPort.Read(probe),
				ProbePortGroup.Read(probe),
				abelian_group.GroupOn.At(portGroup),
				group.OneIn.At(portGroup)))
		a.Show(
			"moving the port from the identity to c and back, the seeds at c have the seeds' value",
			By(
				moving.At(one, c),
				moving.At(c, one),
				identity,
				letter,
				ProbeSeedValueDef,
				ProbeSeedsDef,
				real_construction.LessEqAntisym))
	}),
})}

// ProbeArgumentSameVariables — an admissible argument of a context C is one
// of every context D with the same variables (cone_same_variables: the arity
// of C and, at each variable of C, its alphabet and its sector): the two
// have the same assignments (IndexedFunctionsCongruence), and two assignments
// that agree on the variables of the sector in D agree on those in C, the
// sectors of the variables being the same.
var ProbeArgumentSameVariables = probeArgumentSameVariablesThm{family.Add(registry.ProofEntry{
	Name: "ProbeArgumentSameVariables",
	Key:  "prop_d3bd84d6e313ad3c",
	Build: family.Theorem(Statement{
		Binders: "∀C D:cone_context(A). ∀X:group_ops(num). ∀I:prod(real, real). ∀f:((num → num) → num).",
		Hypotheses: []string{
			"cone_same_variables(C, D)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_argument(D, X, I, f)",
	}, func(
		a *Argument,
		C, D *Expr[ConeContext[A]],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		same, argument Fact,
	) {
		shared := a.Conjuncts(
			a.Unfolded(same, cone_context.ConeSameVariablesDef),
			"D has the arity of C",
			"and, at each variable of C, the alphabet and the sector of C")
		arity, variables := shared[0], shared[1]
		assignments := a.Have(
			"the two contexts have the same assignments",
			"cone_assignments(D) = cone_assignments(C)",
			Simp(Fwd(cone_context.ConeAssignmentsDef)),
			arity.Rw(),
			By(variables, indexed_functions.IndexedFunctionsCongruence))
		onC := a.Simplified(argument, Fwd(ProbeArgumentDef), Fwd(cone_context.ConeTypeDef))
		a.Show(
			"on D the value reads the variables it reads on C and lies in X",
			Simp(Fwd(ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
			assignments.Rw(),
			arity.Rw(),
			SplitConj(
				Case(
					"two assignments that agree on the variables of the sector in D have one value",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("x")
						b.FixAs[Fun[Nat, Nat]]("y")
						agreeD := b.Assume()
						agreeC := b.Have(
							"they agree on the variables of the sector in C",
							"∀i:num. i < C.arity ∧ sector_within(C.sector(i), I) ⇒ x(i) = y(i)",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								inside := c.Assume()
								c.Show(
									"where the sector of the variable in D is the one in C",
									By(variables.At(i), inside, agreeD))
							}))
						b.Show(
							"so the value is the same on both",
							By(agreeC, onC, agreeD))
					})),
				Case(
					"the values lie in X",
					By(onC))))
	}),
})}

// ProbeArgumentExtension — an admissible argument of a context, read at the
// old part of the assignments, is one of every extension of the context: it
// keeps its sector type (ConeExtensionType), and the old part of an
// assignment of the extension is one of the context (ConeExtensionPull).
var ProbeArgumentExtension = probeArgumentExtensionThm{family.Add(registry.ProofEntry{
	Name: "ProbeArgumentExtension",
	Key:  "prop_6216126279f6bd3b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C E:cone_context(A). " +
			"∀u:(num → num). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"cone_extension(K, ν, C, E, u)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_argument(E, X, I, λx:(num → num). f(cone_assignment_pull(C.arity, u, x)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, E *Expr[ConeContext[A]],
		u *Arrow[Nat, Nat],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		extension, argument Fact,
	) {
		a.Show(
			"read at the old part, f keeps its sector type and its values",
			Simp(Fwd(ProbeArgumentDef)),
			SplitConj(
				Case(
					"it keeps the sector type of f",
					By(argument, extension, ProbeArgumentDef, cone_context.ConeExtensionType)),
				Case(
					"and its values, the old part of an assignment of E being one of C",
					By(argument, extension, ProbeArgumentDef, cone_context.ConeExtensionPull))))
	}),
})}

// ProbeArgumentFunction — a function of values of the sector type is an
// argument. Let f(j), j < n, be values of the sector type I in a context C,
// and let g take its values in a group Y and one value at two assignments of
// C where every f(j) does. Then g is an argument of C of the type I with
// values in Y: two assignments that agree on the variables within the sector
// give each f(j) one value, which is its sector type, so they give g one
// value.
var ProbeArgumentFunction = probeArgumentFunctionThm{family.Add(registry.ProofEntry{
	Name: "ProbeArgumentFunction",
	Key:  "prop_f7e7bb5600fa61f0",
	Reading: "A function of values of the sector type is an argument. No map from the values " +
		"of the f(j) to the value of g is named: g is a function of them on the assignments of C " +
		"because it takes one value at two assignments where each of them does. The group Y is " +
		"asked only to hold the values of g, and the f(j) need not take their values in any " +
		"group: an argument of the type I, in whatever group, is a value of the sector type. " +
		"With n = 0 the value g is constant on the assignments, an argument of every sector type.",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). " +
			"∀n:num. " +
			"∀Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f:(num → (num → num) → num). " +
			"∀g:((num → num) → num).",
		Hypotheses: []string{
			"∀j:num. j < n ⇒ cone_type(C, I, f(j))",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ g(x) ∈ Y.carrier",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ∧ (∀j:num. j < n ⇒ f(j, x) = f(j, y)) ⇒ " +
				"    g(x) = g(y)",
		},
		Conclusion: "probe_argument(C, Y, I, g)",
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		n *Expr[Nat],
		Y *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		g *Arrow[Fun[Nat, Nat], Nat],
		types, values, function Fact,
	) {
		sectorType := a.Have(
			"two assignments that agree on the variables within the sector give g one value",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"y ∈ cone_assignments(C)",
					"∀k:num. k < C.arity ∧ sector_within(C.sector(k), I) ⇒ x(k) = y(k)",
				},
				Conclusion: "g(x) = g(y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				agree := b.Conjuncts(
					b.Assume(),
					"x is an assignment",
					"y is an assignment",
					"they agree within the sector")
				xIn, yIn, within := agree[0], agree[1], agree[2]
				same := b.Have(
					"every f(j), being of the sector type, takes one value at them",
					"∀j:num. j < n ⇒ f(j, x) = f(j, y)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						c.Show(
							"which is what the sector type says of two such assignments",
							By(
								types.At(j),
								below,
								xIn,
								yIn,
								within,
								cone_context.ConeTypeDef.At(C, I, c.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(j)"))))
					}))
				b.Show(
					"and g takes one value where every f(j) does",
					By(function.At(x, y), xIn, yIn, same))
			}))
		a.Show(
			"an argument is a value of the sector type with values in the group",
			By(sectorType, values, ProbeArgumentDef.At(C, Y, I, g), cone_context.ConeTypeDef.At(C, I, g)))
	}),
})}

// ProbeArgumentSameVariablesPull — an admissible argument of a context C,
// read on the variables of C, is one of every context D with the same
// variables: it is an argument of D (ProbeArgumentSameVariables), and an
// assignment of D is 0 off the variables of D, which are those of C, so read
// on them it is itself (ConeAssignmentPullIdentity) and the value read there
// is the value.
var ProbeArgumentSameVariablesPull = probeArgumentSameVariablesPullThm{family.Add(registry.ProofEntry{
	Name: "ProbeArgumentSameVariablesPull",
	Key:  "prop_41b1e12bac2f5d9",
	Build: family.Theorem(Statement{
		Binders: "∀C D:cone_context(A). ∀X:group_ops(num). ∀I:prod(real, real). ∀f:((num → num) → num).",
		Hypotheses: []string{
			"cone_same_variables(C, D)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_argument(D, " +
			"    X, " +
			"    I, " +
			"    λx:(num → num). f(cone_assignment_pull(C.arity, λi:num. i, x)))",
	}, func(
		a *Argument,
		C, D *Expr[ConeContext[A]],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		same, argument Fact,
	) {
		onD := a.Have(
			"f is an argument of D, which has the variables of C",
			"probe_argument(D, X, I, f)",
			By(same, argument, ProbeArgumentSameVariables.At(C, D, X, I, f)))
		arity := a.Have(
			"D has the arity of C",
			"D.arity = C.arity",
			By(same, cone_context.ConeSameVariablesDef))
		itself := a.Have(
			"an assignment of D, read on the variables of C, is itself",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ cone_assignment_pull(C.arity, λi:num. i, x) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				assignment := b.Assume()
				b.Show(
					"it is 0 off the variables of D, which are those of C",
					By(Normalized, assignment, arity, cone_context.ConeAssignmentPullIdentity.At(D, x)))
			}))
		a.Show(
			"so on the assignments of D the value read on the variables of C is f, an argument of D",
			Simp(Fwd(ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
			By(itself, a.Simplified(onD, Fwd(ProbeArgumentDef), Fwd(cone_context.ConeTypeDef))))
	}),
})}
