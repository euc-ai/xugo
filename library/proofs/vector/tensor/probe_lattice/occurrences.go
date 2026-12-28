// occurrences.go — occurrences of a reading in a context: a context supplies every reading that
// occurs in it; where a reading occurs its cost at an argument g is its cost at the product of g
// and f; it occurs in every extension at the value read on the old variables; and the readers of an
// occurrence and of the legs of an extension.

package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeOccurrenceSupplied — a context supplies every reading F(f) that occurs in it: in an
// extension E of C the reading still occurs at f read at the old part (ProbeOccurrencePull), so
// shifting the constant argument at the identity by it costs what the constant costs
// (ProbeOccurrenceShift); the shifted argument agrees with the reading at the assignments of E, so
// it costs what the reading costs (cone_probe.ProbeCostCongruence); and a constant costs nothing in an
// extension of C (ProbeConstantSupplied).
var ProbeOccurrenceSupplied = probeOccurrenceSuppliedThm{family.Add(registry.ProofEntry{
	Name:    "ProbeOccurrenceSupplied",
	Key:     "prop_d2306bc39d4af3bf",
	Reading: "A context supplies every reading that occurs in it.",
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
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_occurs(K, C, F, f)",
		},
		Conclusion: "probe_supplied(K, ν, p, C, F, f)",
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
		functional, probe, argument, occurs Fact,
	) {
		a.Do(Unfold(ProbeSuppliedDef))
		E := a.FixAs[ConeContext[A]]("E")
		u := a.FixAs[Fun[Nat, Nat]]("u")
		extension := a.Assume()
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		extended := a.Have(
			"an extension of C is a context",
			"cone_context_on(K, ν, E)",
			By(extension, cone_context.ConeExtensionContext))
		pulled := a.Conjuncts(
			GroupPremises(
				isField, probe, argument, occurs, extension, At(ProbeOccurrencePull, K, ν, X, I, C, F, f, E, u)),
			"the reading occurs in E at f read at the old part",
			"which is an argument of F in E")
		groupX := a.Have(
			"X is a group, the port's",
			"group_on(X)",
			By(
				Normalized,
				cone_probe.ProbeHasPort.Read(probe),
				cone_probe.ProbePortGroup.Read(probe),
				cone_probe.ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0")),
				abelian_group.GroupOn))
		pulledValue := a.TermAs[Fun[Fun[Nat, Nat], Nat]](
			"λx:(num → num). f(cone_assignment_pull(C.arity, u, x))")
		shiftedValue := a.TermAs[Fun[Fun[Nat, Nat], Nat]](
			"λx:(num → num). X.mul(X.one, f(cone_assignment_pull(C.arity, u, x)))")
		one := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). X.one")
		oneArgument := a.Have(
			"the constant at the identity is an argument of F in E",
			"probe_argument(E, X, I, λx:(num → num). X.one)",
			By(cone_probe.ProbeArgumentDef, cone_context.ConeTypeDef, group.OneIn.Read(groupX)))
		identity := a.Have(
			"at an assignment of E the reading is a letter of X, which the identity leaves alone",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(E)"},
				Conclusion: "X.mul(X.one, f(cone_assignment_pull(C.arity, u, x))) = " +
					"f(cone_assignment_pull(C.arity, u, x))",
			},
			By(pulled[1], cone_probe.ProbeArgumentDef, group.LeftIdentityOn.Read(groupX)))
		a.Show(
			"the reading costs in E what its product with the identity costs, which is the constant's, nothing",
			CalcEq(
				Leg(
					a.TermAs[Real](
						"probe_cost(K, p, E, F, λx:(num → num). X.mul(X.one, f(cone_assignment_pull(C.arity, u, x))))"),
					"the two arguments agree at the assignments of E",
					By(
						At(
							cone_probe.ProbeCostCongruence,
							K,
							ν,
							p,
							X,
							I,
							E,
							F,
							pulledValue,
							shiftedValue),
						functional,
						extended,
						probe,
						pulled[1],
						identity)),
				Leg(
					a.TermAs[Real]("probe_cost(K, p, E, F, λx:(num → num). X.one)"),
					"shifting the constant at the identity by the reading, which occurs in E",
					By(
						ProbeOccurrenceShift.At(K, ν, p, X, I, E, F, pulledValue, one),
						functional,
						extended,
						probe,
						pulled[1],
						oneArgument,
						pulled[0])),
				FinalLeg(
					"a constant costs nothing in an extension of C",
					By(
						ProbeConstantSupplied.At(K, ν, p, X, I, C, F, a.TermAs[Nat]("X.one")),
						ProbeSuppliedDef,
						functional,
						probe,
						group.OneIn.Read(groupX),
						extension))))
	}),
})}

// ProbeOccurrenceShift — where F(f) occurs in C, attaching F(g · f) costs what attaching F(g) does.
// Shearing the attached reading F(g) by the occurrence keeps its cone value
// (ProbeOccurrenceShear), and the sheared context is the attached context of g · f with each fresh
// seed multiplied by the value the occurrence gives it, a triangular change of variables that keeps
// the cone value too (ProbeSeedShift); the seed value and the value of C are the same on both sides.
var ProbeOccurrenceShift = probeOccurrenceShiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeOccurrenceShift",
	Key:  "prop_ec03b5fe7118abcf",
	Reading: "Where a reading F(f) occurs in a context, the cost " +
		"of F at an argument g is its cost at the product of g and f.",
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
			"probe_argument(C, X, I, g)",
			"probe_occurs(K, C, F, f)",
		},
		Conclusion: "probe_cost(K, p, C, F, λx:(num → num). X.mul(g(x), f(x))) = probe_cost(K, p, C, F, g)",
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
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		probe, argumentF, argumentG, occurrence Fact,
	) {
		w, h, e, occurs := a.Unpack3As[Fun[Nat, Nat], Fun2[Nat, Fun[Nat, Nat], Nat], Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]](
			a.Unfolded(occurrence, cone_probe.ProbeOccursDef),
			"w",
			"h",
			"e")
		parts := occurrenceClauses(a, occurs)
		groupX := a.Have(
			"X is a group, the port's",
			"group_on(X)",
			By(
				Normalized,
				cone_probe.ProbeHasPort.Read(probe),
				cone_probe.ProbePortGroup.Read(probe),
				cone_probe.ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0")),
				abelian_group.GroupOn.At(X)))
		product := a.Have(
			"the product of g and f is an argument of the probe",
			"probe_argument(C, X, I, λx:(num → num). X.mul(g(x), f(x)))",
			By(groupX, argumentF, argumentG, At(cone_probe.ProbeArgumentProduct, C, X, I, f, g)))
		shifted := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). X.mul(g(x), f(x))")
		values := a.Have(
			"the readings at g and at g · f attach with one cone value, both that of the sheared reading",
			"cone_value(K, p, probe_attach(K, C, F, g)) = "+
				"cone_value(K, p, probe_attach(K, C, F, λx:(num → num). X.mul(g(x), f(x))))",
			By(
				functional,
				context,
				probe,
				argumentF,
				argumentG,
				product,
				occurs,
				parts.seeds,
				At(ProbeOccurrenceShear, K, ν, p, X, I, C, F, f, g, w, h, e),
				At(ProbeSeedShift, K, ν, p, X, I, C, F, shifted, h)))
		a.Show(
			"so the two costs agree, the value of C and the seed value being the same",
			Unfold(cone_probe.ProbeCostDef),
			By(values))
	}),
})}

// ProbeOccurrencePull — where the reading F(f) occurs in C, with f an argument of F in C, it occurs
// in every extension E of C along u at the value f read at the old part of the assignment, which is
// an argument of F in E. The legs of F go to C along the occurrence's renumbering w and on to E along
// the extension's q; the seed values h(i) are read at the old part too; and the factor is the
// occurrence's factor e, read at the old part and at the labels y puts on the legs of C, times the
// extension's factor d. A value of a type J read at the old part has the type J in E
// (ConeExtensionType). The coefficient of E is that of C times d, that of C is
// the probe's times e, and the product regroups in K, the probe's coefficient lying in K because the
// probe is read at one of its assignments.
var ProbeOccurrencePull = probeOccurrencePullThm{family.Add(registry.ProofEntry{
	Name: "ProbeOccurrencePull",
	Key:  "prop_b2c16f500fb9f7a8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀E:cone_context(A). " +
			"∀u:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"probe_occurs(K, C, F, f)",
			"cone_extension(K, ν, C, E, u)",
		},
		Conclusion: "probe_occurs(K, E, F, λx:(num → num). f(cone_assignment_pull(C.arity, u, x))) ∧ " +
			"probe_argument(E, X, I, λx:(num → num). f(cone_assignment_pull(C.arity, u, x)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		C *Expr[ConeContext[A]],
		F *Expr[ConeProbe[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		E *Expr[ConeContext[A]],
		u *Arrow[Nat, Nat],
		probe, argument, occurs, extension Fact,
	) {
		fParts := a.Conjuncts(
			a.Unfolded(argument, cone_probe.ProbeArgumentDef),
			"f has the type I",
			"f takes its values in X")
		_, _, legsCE := a.Unpack2(Read(cone_context.ConeExtensionLegs, extension), "q", "d")
		qLegs := extensionLegClauses(legsCE)
		_, _, _, occurrence := a.Unpack3(a.Unfolded(occurs, cone_probe.ProbeOccursDef), "w", "h", "e")
		wLegs := occurrenceClauses(a, occurrence)
		pulledArgument := a.Have(
			"The original argument carries to the extension",
			"probe_argument(E, X, I, λx:(num → num). f(cone_assignment_pull(C.arity, u, x)))",
			By(argument, extension, At(cone_probe.ProbeArgumentExtension, K, ν, C, E, u, X, I, f)))
		oneToOne := a.Have(
			"q∘w is one-to-one on the legs of F",
			"injective_on({j:num | j < F.context.legs}, λj:num. q(w(j)))",
			By(
				functions.InjectiveOnCompose.At(
					a.TermAs[Fun[Nat, Nat]]("q"),
					a.TermAs[Fun[Nat, Nat]]("w"),
					a.TermAs[Set[Nat]]("{j:num | j < F.context.legs}"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs}")),
				wLegs.oneToOne,
				qLegs.oneToOne,
				wLegs.legs,
				functions.ComposeApply))
		sites := a.Have(
			"q∘w sends each leg of F to a leg of E at its site",
			"∀j:num. j < F.context.legs ⇒ q(w(j)) < E.legs ∧ E.site(q(w(j))) = F.context.site(j)",
			By(Normalized, wLegs.legs, qLegs.legs))
		seeds := a.Have(
			"each seed value read at the old part keeps the seed's type and reads letters of its alphabet",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"0 < i ∧ i < F.context.arity"},
				Conclusion: "cone_type(E, " +
					"    F.context.sector(i), " +
					"    λx:(num → num). h(i, cone_assignment_pull(C.arity, u, x))) ∧ " +
					"(∀x:(num → num). " +
					"    x ∈ cone_assignments(E) ⇒ h(i, cone_assignment_pull(C.arity, u, x)) ∈ F.context.alphabet(i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				seed := b.Assume()
				b.Show(
					"the seed value has the type in C, and an old part is an assignment of C",
					By(
						wLegs.seeds.At(i),
						seed,
						At(
							cone_context.ConeExtensionType,
							K,
							ν,
							C,
							E,
							u,
							b.TermAs[Prod[Real, Real]]("F.context.sector(i)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("h(i)")),
						extension,
						cone_context.ConeExtensionPull))
			}))
		factor := a.Let("pulled", a.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]](
			"λx:(num → num). λy:(num → num → num). "+
				"    e(cone_assignment_pull(C.arity, u, x), λj:num. COND(j < C.legs, y(q(j)), λk:num. 0)) * "+
				"    d(x, y)"))
		inK := a.Have(
			"the pulled factor takes its values in K, a product of two values in K",
			"∀x:(num → num). ∀y:(num → num → num). pulled(x, y) ∈ K.carrier",
			By(wLegs.factorIn, qLegs.factorIn, factor, comm_ring.MulIn.Read(field.RingOn.Read(isField))))
		reads := a.Have(
			"the pulled factor reads only the legs of E outside the image of q∘w",
			Statement{
				Binders:    "∀x:(num → num). ∀y z:(num → num → num).",
				Hypotheses: []string{"∀j:num. (∀k:num. k < F.context.legs ⇒ j ≠ q(w(k))) ⇒ y(j) = z(j)"},
				Conclusion: "pulled(x, y) = pulled(x, z)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				z := b.FixAs[Fun2[Nat, Nat, Nat]]("z")
				agree := b.Assume()
				secondFactor := b.Have(
					"d reads only legs outside the image of q, and the image of q∘w lies in it",
					"d(x, y) = d(x, z)",
					By(qLegs.factorReads.At(x, y, z), agree, wLegs.legs))
				relabeled := b.Have(
					"y and z put the same labels on the legs of C outside the image of w",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"∀k:num. k < F.context.legs ⇒ j ≠ w(k)"},
						Conclusion: "COND(j < C.legs, y(q(j)), λk:num. 0) = COND(j < C.legs, z(q(j)), λk:num. 0)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						outside := c.Assume()
						c.Cases(c.TermAs[Bool]("j < C.legs"))
						c.When(
							"on a leg of C, q(j) lies outside the image of q∘w, q being one-to-one",
							func(d *Argument, leg Fact) {
								apart := d.Have(
									"q(j) is none of the legs q(w(k))",
									"∀k:num. k < F.context.legs ⇒ q(j) ≠ q(w(k))",
									By(outside, wLegs.legs, leg, qLegs.oneToOne, functions.InjectiveOnDef))
								d.Show(
									"y and z agree at q(j)",
									By(agree.At(d.TermAs[Nat]("q(j)")), apart, leg))
							})
						c.Otherwise(
							"off the legs of C both put the label of zero",
							func(d *Argument, notLeg Fact) {
								d.Show(
									"both sides are the label of zero",
									By(notLeg))
							})
					}))
				firstFactor := b.Have(
					"e reads the two relabelings alike",
					"e(cone_assignment_pull(C.arity, u, x), λj:num. COND(j < C.legs, y(q(j)), λk:num. 0)) = "+
						"e(cone_assignment_pull(C.arity, u, x), λj:num. COND(j < C.legs, z(q(j)), λk:num. 0))",
					By(
						wLegs.factorReads.At(
							b.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, x)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(q(j)), λk:num. 0)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, z(q(j)), λk:num. 0)")),
						relabeled))
				b.Show(
					"so the two products agree",
					Simp(Fwd(factor)),
					By(firstFactor, secondFactor))
			}))
		probeAssignment := a.Have(
			"at an assignment of C, f at the port and the seed "+
				"values at the seeds make an assignment of the probe",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)"},
				Conclusion: "(λi:num. COND(i = 0, f(x), COND(i < F.context.arity, h(i, x), 0))) ∈ " +
					"cone_assignments(F.context)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				assignment := b.Assume()
				portLetter := b.Have(
					"f(x) is a letter of X, the alphabet of the port",
					"f(x) ∈ F.context.alphabet(0)",
					By(
						Normalized,
						fParts[1].At(x),
						assignment,
						cone_probe.ProbeHasPort.Read(probe),
						cone_probe.ProbePortGroup.Read(probe),
						cone_probe.ProbeGroupsAbelian.Read(probe).At(b.TermAs[Nat]("0"))))
				onVariables := b.Have(
					"at the port the reading is f(x), at a seed i the seed value h(i, x)",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < F.context.arity"},
						Conclusion: "COND(i = 0, f(x), COND(i < F.context.arity, h(i, x), 0)) ∈ F.context.alphabet(i)",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Cases(c.TermAs[Bool]("i = 0"))
						c.When(
							"at the port, f(x)",
							func(d *Argument, isPort Fact) {
								d.Show(
									"a letter of the port",
									By(Normalized, isPort, portLetter))
							})
						c.Otherwise(
							"past the port, the seed value",
							func(d *Argument, pastPort Fact) {
								d.Show(
									"a letter of the seed",
									ByArith(pastPort, below, assignment, wLegs.seeds.At(i)))
							})
					}))
				offVariables := b.Have(
					"past the variables the reading is 0, the port being a variable",
					"∀i:num. ¬(i < F.context.arity) ⇒ COND(i = 0, f(x), COND(i < F.context.arity, h(i, x), 0)) = 0",
					ByArith(cone_probe.ProbeHasPort.Read(probe)))
				b.Show(
					"so the reading is an assignment of the probe",
					Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(Normalized, onVariables, offVariables))
			}))
		body := a.Have(
			"the body of E is the probe's body read along q∘w, at f and "+
				"the seed values read at the old part, times the pulled factor",
			Statement{
				Binders:    "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(E)"},
				Conclusion: "(∀j:num. " +
					"    j < F.context.legs ⇒ " +
					"    E.body(x).labels(q(w(j))) = " +
					"    F.context.body(λi:num. " +
					"            COND(i = 0, " +
					"                f(cone_assignment_pull(C.arity, u, x)), " +
					"                COND(i < F.context.arity, " +
					"                    h(i, cone_assignment_pull(C.arity, u, x)), " +
					"                    0))).labels(j)) ∧ " +
					"E.body(x).coeff(y) = " +
					"F.context.body(λi:num. " +
					"        COND(i = 0, " +
					"            f(cone_assignment_pull(C.arity, u, x)), " +
					"            COND(i < F.context.arity, h(i, cone_assignment_pull(C.arity, u, x)), 0))).coeff( " +
					"    λj:num. COND(j < F.context.legs, y(q(w(j))), λk:num. 0)) * " +
					"pulled(x, y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				assignment := b.Assume()
				old := b.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, x)")
				relabel := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(q(j)), λk:num. 0)")
				oldIn := b.Have(
					"the old part of x is an assignment of C",
					"cone_assignment_pull(C.arity, u, x) ∈ cone_assignments(C)",
					By(cone_context.ConeExtensionPull.At(K, ν, C, E, u, x), extension, assignment))
				labels := b.Have(
					"E carries on the leg q(w(j)) the labels C carries on w(j), those the probe carries on j",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < F.context.legs"},
						Conclusion: "E.body(x).labels(q(w(j))) = " +
							"F.context.body(λi:num. " +
							"        COND(i = 0, " +
							"            f(cone_assignment_pull(C.arity, u, x)), " +
							"            COND(i < F.context.arity, h(i, cone_assignment_pull(C.arity, u, x)), 0))).labels(j)",
					},
					By(qLegs.body.At(x, y), wLegs.body.At(old, y), wLegs.legs, assignment, oldIn))
				throughC := b.Have(
					"the coefficient of E at y is that of C at the labels y puts on C's legs, times d",
					"E.body(x).coeff(y) = "+
						"C.body(cone_assignment_pull(C.arity, u, x)).coeff( "+
						"    λj:num. COND(j < C.legs, y(q(j)), λk:num. 0)) * "+
						"d(x, y)",
					By(qLegs.body.At(x, y), assignment))
				throughF := b.Have(
					"and that coefficient of C is the probe's at those labels read along w, times e",
					"C.body(cone_assignment_pull(C.arity, u, x)).coeff( "+
						"    λj:num. COND(j < C.legs, y(q(j)), λk:num. 0)) = "+
						"F.context.body(λi:num. "+
						"        COND(i = 0, "+
						"            f(cone_assignment_pull(C.arity, u, x)), "+
						"            COND(i < F.context.arity, h(i, cone_assignment_pull(C.arity, u, x)), 0))).coeff( "+
						"    λj:num. COND(j < F.context.legs, COND(w(j) < C.legs, y(q(w(j))), λk:num. 0), λk:num. 0)) * "+
						"e(cone_assignment_pull(C.arity, u, x), λj:num. COND(j < C.legs, y(q(j)), λk:num. 0))",
					By(wLegs.body.At(old, relabel), oldIn))
				alongBoth := b.Have(
					"read along q and then along w, y is read along q∘w",
					"(λj:num. COND(j < F.context.legs, COND(w(j) < C.legs, y(q(w(j))), λk:num. 0), λk:num. 0)) = "+
						"(λj:num. COND(j < F.context.legs, y(q(w(j))), λk:num. 0))",
					By(wLegs.legs))
				coefficientInK := b.Have(
					"the probe's coefficient lies in K, the probe being read at one of its assignments",
					"F.context.body(λi:num. "+
						"        COND(i = 0, "+
						"            f(cone_assignment_pull(C.arity, u, x)), "+
						"            COND(i < F.context.arity, h(i, cone_assignment_pull(C.arity, u, x)), 0))).coeff( "+
						"    λj:num. COND(j < F.context.legs, y(q(w(j))), λk:num. 0)) ∈ "+
						"K.carrier",
					By(
						cone_context.ConeCoeffInField.At(
							K,
							ν,
							b.TermAs[ConeContext[A]]("F.context"),
							b.TermAs[Fun[Nat, Nat]](
								"λi:num. "+
									"    COND(i = 0, "+
									"        f(cone_assignment_pull(C.arity, u, x)), "+
									"        COND(i < F.context.arity, h(i, cone_assignment_pull(C.arity, u, x)), 0))"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < F.context.legs, y(q(w(j))), λk:num. 0)")),
						isField,
						cone_probe.ProbeContextOn.Read(probe),
						probeAssignment.At(old),
						oldIn))
				coefficient := b.Have(
					"so the coefficient of E is the probe's times e times "+
						"d, which regroups as the probe's times the pulled factor",
					"E.body(x).coeff(y) = "+
						"F.context.body(λi:num. "+
						"        COND(i = 0, "+
						"            f(cone_assignment_pull(C.arity, u, x)), "+
						"            COND(i < F.context.arity, h(i, cone_assignment_pull(C.arity, u, x)), 0))).coeff( "+
						"    λj:num. COND(j < F.context.legs, y(q(w(j))), λk:num. 0)) * "+
						"pulled(x, y)",
					ByArith(
						isField,
						wLegs.factorIn.At(old, relabel),
						qLegs.factorIn.At(x, y),
						coefficientInK,
						throughC,
						throughF,
						alongBoth,
						factor))
				b.Show(
					"both the labels and the coefficients",
					By(labels, coefficient))
			}))
		pulledOccurrence := a.Have(
			"q∘w, the seed values read at the old part and the pulled factor make the reading occur in E",
			"probe_occurs(K, E, F, λx:(num → num). f(cone_assignment_pull(C.arity, u, x)))",
			Unfold(cone_probe.ProbeOccursDef),
			Unfold(cone_probe.ProbeOccurrenceDef),
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Fun[Nat, Nat]]("λj:num. q(w(j))"))
				b.Take(b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]](
					"λi:num. λx:(num → num). h(i, cone_assignment_pull(C.arity, u, x))"))
				b.Take(b.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]]("pulled"))
				b.Show(
					"one-to-one, at the probe's sites, the seeds typed, a factor in K "+
						"reading the other legs only, and the body as the probe's times it",
					By(oneToOne, sites, seeds, inK, reads, body))
			}))
		a.Show(
			"the reading occurs in E, at an argument of F",
			By(pulledOccurrence, pulledArgument))
	}),
})}

// occurrenceData holds the six clauses of an occurrence of a reading of a probe in a context, on the
// legs w, with the seed values h and the factor e on the other legs.
type occurrenceData struct {
	oneToOne    Fact // w is one-to-one on the probe's legs
	legs        Fact // w sends each leg of the probe to a leg of the context at its site
	seeds       Fact // each seed value h(i) has the seed's type and reads letters of its alphabet
	factorIn    Fact // the factor takes its values in K
	factorReads Fact // the factor reads only the legs of the context outside the image of w
	body        Fact // the context's body is the probe's body read along w, times the factor
}

// occurrenceClauses reads apart the clauses of an occurrence on given legs, with given seed values
// and a given factor, that the fact occurrence states.
func occurrenceClauses(a *Argument, occurrence Fact) occurrenceData {
	c := a.Conjuncts(
		a.Unfolded(occurrence, cone_probe.ProbeOccurrenceDef),
		"w is one-to-one on the probe's legs",
		"w sends each leg of the probe to a leg of the context at its site",
		"each seed value h(i) has the seed's type and reads letters of its alphabet",
		"the factor takes its values in K",
		"the factor reads only the legs of the context outside the image of w",
		"the context's body is the probe's body read along w, times the factor")
	return occurrenceData{
		oneToOne:    c[0],
		legs:        c[1],
		seeds:       c[2],
		factorIn:    c[3],
		factorReads: c[4],
		body:        c[5],
	}
}

// extensionLegs holds the five clauses of the legs of an extension of a context, placed by q, with a
// factor on the other legs.
type extensionLegs struct {
	oneToOne    Fact // q is one-to-one on the legs of the context
	legs        Fact // q sends each leg of the context to a leg of the extension at its site
	factorIn    Fact // the factor takes its values in K
	factorReads Fact // the factor reads only the legs of the extension outside the image of q
	body        Fact // the extension's body is the context's body read along q, times the factor
}

// extensionLegClauses reads the clauses of the embedding of the legs of a context in an extension,
// along the renumbering q of the legs with the factor d.
func extensionLegClauses(embedding Fact) extensionLegs {
	return extensionLegs{
		oneToOne:    Read(cone_context.ConeLegEmbeddingOneToOne, embedding),
		legs:        Read(cone_context.ConeLegEmbeddingSites, embedding),
		factorIn:    Read(cone_context.ConeLegEmbeddingFactorIn, embedding),
		factorReads: Read(cone_context.ConeLegEmbeddingFactorOutside, embedding),
		body:        Read(cone_context.ConeLegEmbeddingBody, embedding),
	}
}
