// extensions.go — extensions of a context: along the identity the old part of an assignment is the
// assignment; the old part of an assignment of an extension is an assignment of the context; an
// extension of an extension is an extension; and a value of a type keeps it in every extension.
//
// The old part of the old part, along two renumberings, is the old part along their composite.
// Every context extends itself along the identity. A function of a value of a type has the type.

package cone_context

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeExtensionPull — the old part of an assignment of an extension is an
// assignment of the context: at a variable i of C it reads the letter of x
// at u(i), a letter of E's alphabet there, which is the alphabet of i, and it
// is 0 off the variables.
var ConeExtensionPull = coneExtensionPullThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionPull",
	Key:  "prop_bf2da68f9d201e5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C E:cone_context(A). ∀u x:(num → num).",
		Hypotheses: []string{
			"cone_extension(K, ν, C, E, u)",
			"x ∈ cone_assignments(E)",
		},
		Conclusion: "cone_assignment_pull(C.arity, u, x) ∈ cone_assignments(C)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, E *Expr[ConeContext[A]],
		u *Arrow[Nat, Nat],
		extension Fact,
		x *Arrow[Nat, Nat],
		assignment Fact,
	) {
		letters := a.Have(
			"x reads at u(i) a letter of the alphabet of i, for each variable i of C",
			"∀i:num. i < C.arity ⇒ x(u(i)) ∈ C.alphabet(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				variable := b.Assume()
				b.Show(
					"x reads a letter of E's alphabet at its variable u(i), the alphabet of i",
					ByIndex(
						Read(ConeExtensionVariables, extension).At(i),
						variable,
						b.Simplified(assignment, Fwd(ConeAssignmentsDef))))
			}))
		a.Show(
			"the old part reads those letters on the variables of C and 0 elsewhere",
			Simp(
				Fwd(ConeAssignmentsDef),
				Fwd(ConeAssignmentPullDef),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(Normalized, letters))
	}),
})}

// ConeAssignmentPullIdentity — along the identity the old part of an assignment of a context is the
// assignment itself: the old part reads x at the variables and 0 off them, where x is 0 too.
var ConeAssignmentPullIdentity = coneAssignmentPullIdentityThm{family.Add(registry.ProofEntry{
	Name: "ConeAssignmentPullIdentity",
	Key:  "prop_a2654a17f88a86ee",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A). ∀x:(num → num).",
		Hypotheses: []string{"x ∈ cone_assignments(C)"},
		Conclusion: "cone_assignment_pull(C.arity, λi:num. i, x) = x",
	}, func(a *Argument, C *Expr[ConeContext[A]], x *Arrow[Nat, Nat], assignment Fact) {
		inactive := a.Have(
			"x is 0 off the variables",
			"∀i:num. ¬(i < C.arity) ⇒ x(i) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				off := b.Assume()
				b.Show(
					"an assignment reads the default 0 off its variables",
					ByIndex(off, b.Simplified(assignment, Fwd(ConeAssignmentsDef))))
			}))
		a.Show(
			"so the old part reads x everywhere",
			Simp(Fwd(ConeAssignmentPullDef)),
			By(inactive))
	}),
})}

// ConeExtensionCompose — an extension of an extension of a context is an
// extension of it, along the composite renumbering w∘u of the variables. The
// legs go along the composite q∘p of the two renumberings of the legs, and
// the factor is f(x, y) = g(x', y') · h(x, y), the factor g of the first
// extension read at the old part x' of the assignment in D and at the labels
// y' that y puts on the legs of D, times the factor h of the second. The body
// of E is the body of D times h, the body of D the body of C times g, and the
// product regroups, every factor lying in K. The factor h reads only legs
// outside the image of q, and g only legs of D outside the image of p, whose
// images under the one-to-one q lie outside the image of q∘p: so f reads only
// legs outside the image of q∘p.
var ConeExtensionCompose = coneExtensionComposeThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionCompose",
	Key:  "prop_4e832174f9142dcd",
	Reading: "An extension of an extension of a context is " +
		"an extension of it, along the composite renumbering.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D E:cone_context(A). ∀u w:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_extension(K, ν, C, D, u)",
			"cone_extension(K, ν, D, E, w)",
		},
		Conclusion: "cone_extension(K, ν, C, E, λi:num. w(u(i)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C, D, E *Expr[ConeContext[A]],
		u, w *Arrow[Nat, Nat],
		firstExtension, secondExtension Fact,
	) {
		firstVariables := Read(ConeExtensionVariables, firstExtension)
		secondVariables := Read(ConeExtensionVariables, secondExtension)
		_, _, firstLegs := a.Unpack2(Read(ConeExtensionLegs, firstExtension), "p", "g")
		_, _, secondLegs := a.Unpack2(Read(ConeExtensionLegs, secondExtension), "q", "h")
		pSites := Read(ConeLegEmbeddingSites, firstLegs)
		qSites := Read(ConeLegEmbeddingSites, secondLegs)
		pBody := Read(ConeLegEmbeddingBody, firstLegs)
		qBody := Read(ConeLegEmbeddingBody, secondLegs)
		pInField := Read(ConeLegEmbeddingFactorIn, firstLegs)
		qInField := Read(ConeLegEmbeddingFactorIn, secondLegs)
		oneToOne := a.Have(
			"w∘u is one-to-one on the variables of C",
			"injective_on({i:num | i < C.arity}, λi:num. w(u(i)))",
			By(
				functions.InjectiveOnCompose.At(
					w, u, a.TermAs[Set[Nat]]("{i:num | i < C.arity}"), a.TermAs[Set[Nat]]("{i:num | i < D.arity}")),
				Read(ConeExtensionOneToOne, firstExtension),
				Read(ConeExtensionOneToOne, secondExtension),
				firstVariables,
				functions.ComposeApply))
		variables := a.Have(
			"w∘u sends each variable of C to a variable of E with its alphabet and sector",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < C.arity"},
				Conclusion: "w(u(i)) < E.arity ∧ " +
					"E.alphabet(w(u(i))) = C.alphabet(i) ∧ " +
					"E.sector(w(u(i))) = C.sector(i)",
			},
			By(Normalized, firstVariables, secondVariables))
		legsOneToOne := a.Have(
			"q∘p is one-to-one on the legs of C",
			"injective_on({j:num | j < C.legs}, λj:num. q(p(j)))",
			By(
				functions.InjectiveOnCompose.At(
					a.TermAs[Fun[Nat, Nat]]("q"),
					a.TermAs[Fun[Nat, Nat]]("p"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
					a.TermAs[Set[Nat]]("{j:num | j < D.legs}")),
				Read(ConeLegEmbeddingOneToOne, firstLegs),
				Read(ConeLegEmbeddingOneToOne, secondLegs),
				pSites,
				functions.ComposeApply))
		sites := a.Have(
			"q∘p sends each leg of C to a leg of E at its site",
			"∀j:num. j < C.legs ⇒ q(p(j)) < E.legs ∧ E.site(q(p(j))) = C.site(j)",
			By(Normalized, pSites, qSites))
		pulls := a.Have(
			"the old part in C of the old part in D is the old part along w∘u",
			"∀x:(num → num). "+
				"    cone_assignment_pull(C.arity, u, cone_assignment_pull(D.arity, w, x)) = "+
				"    cone_assignment_pull(C.arity, λi:num. w(u(i)), x)",
			Simp(Fwd(ConeAssignmentPullDef)),
			By(firstVariables))
		fDef := a.Let("f", a.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]](
			"λx:(num → num). λy:(num → num → num). "+
				"    g(cone_assignment_pull(D.arity, w, x), λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)) * "+
				"    h(x, y)"))
		ring := field.RingOn.Read(isField)
		inK := a.Have(
			"f takes its values in K, a product of two values in K",
			"∀x:(num → num). ∀y:(num → num → num). f(x, y) ∈ K.carrier",
			By(pInField, qInField, fDef, comm_ring.MulIn.Read(ring)))
		reads := a.Have(
			"f reads only the legs of E outside the image of q∘p",
			Statement{
				Binders:    "∀x:(num → num). ∀y z:(num → num → num).",
				Hypotheses: []string{"∀j:num. (∀k:num. k < C.legs ⇒ j ≠ q(p(k))) ⇒ y(j) = z(j)"},
				Conclusion: "f(x, y) = f(x, z)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				y := b.FixAs[Fun2[Nat, Nat, Nat]]()
				z := b.FixAs[Fun2[Nat, Nat, Nat]]()
				agree := b.Assume()
				secondFactor := b.Have(
					"h reads only legs outside the image of q, and the image of q∘p lies in it",
					"h(x, y) = h(x, z)",
					By(Read(ConeLegEmbeddingFactorOutside, secondLegs).At(x, y, z), agree, pSites))
				relabeled := b.Have(
					"y and z put the same labels on the legs of D outside the image of p",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"∀k:num. k < C.legs ⇒ j ≠ p(k)"},
						Conclusion: "COND(j < D.legs, y(q(j)), λk:num. 0) = COND(j < D.legs, z(q(j)), λk:num. 0)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]()
						outside := c.Assume()
						c.Cases(c.TermAs[Bool]("j < D.legs"))
						c.When(
							"on a leg of D, q(j) lies outside the image of q∘p, q being one-to-one",
							func(d *Argument, leg Fact) {
								apart := d.Have(
									"q(j) is none of the legs q(p(k))",
									"∀k:num. k < C.legs ⇒ q(j) ≠ q(p(k))",
									By(outside, pSites, leg, Read(ConeLegEmbeddingOneToOne, secondLegs), functions.InjectiveOnDef))
								d.Show(
									"y and z agree at q(j)",
									By(agree.At(d.TermAs[Nat]("q(j)")), apart, leg))
							})
						c.Otherwise(
							"off the legs of D both put the label of zero",
							func(d *Argument, notLeg Fact) {
								d.Show(
									"both sides are the label of zero",
									By(notLeg))
							})
					}))
				firstFactor := b.Have(
					"g reads the two relabelings alike",
					"g(cone_assignment_pull(D.arity, w, x), λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)) = "+
						"g(cone_assignment_pull(D.arity, w, x), λj:num. COND(j < D.legs, z(q(j)), λk:num. 0))",
					By(
						Read(ConeLegEmbeddingFactorOutside, firstLegs).At(
							b.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(D.arity, w, x)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < D.legs, z(q(j)), λk:num. 0)")),
						relabeled))
				b.Show(
					"so the two products agree",
					Simp(Fwd(fDef)),
					By(firstFactor, secondFactor))
			}))
		body := a.Have(
			"the body of E is the body of C read along q∘p at the old part along w∘u, times f",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(E)",
				},
				Conclusion: "(∀j:num. " +
					"    j < C.legs ⇒ " +
					"    E.body(x).labels(q(p(j))) = " +
					"    C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).labels(j)) ∧ " +
					"E.body(x).coeff(y) = " +
					"C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).coeff( " +
					"    λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0)) * " +
					"f(x, y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]()
				y := b.FixAs[Fun2[Nat, Nat, Nat]]()
				assignment := b.Assume()
				old := b.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(D.arity, w, x)")
				relabel := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)")
				inD := b.Have(
					"the old part of x in D is an assignment of D",
					"cone_assignment_pull(D.arity, w, x) ∈ cone_assignments(D)",
					By(At(ConeExtensionPull, K, ν, D, E, w, x), secondExtension, assignment))
				inC := b.Have(
					"and its old part in C, the old part of x along w∘u, is an assignment of C",
					"cone_assignment_pull(C.arity, λi:num. w(u(i)), x) ∈ cone_assignments(C)",
					By(pulls.At(x), At(ConeExtensionPull, K, ν, C, D, u, old), firstExtension, inD))
				labels := b.Have(
					"E carries on the leg q(p(j)) the labels D carries on p(j), those C carries on j",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < C.legs"},
						Conclusion: "E.body(x).labels(q(p(j))) = " +
							"C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).labels(j)",
					},
					By(pBody.At(old, y), qBody.At(x, y), pulls.At(x), pSites, assignment, inD))
				throughD := b.Have(
					"the coefficient of E at y is that of D at the labels y puts on D's legs, times h",
					"E.body(x).coeff(y) = "+
						"D.body(cone_assignment_pull(D.arity, w, x)).coeff( "+
						"    λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)) * "+
						"h(x, y)",
					By(qBody.At(x, y), assignment))
				alongBoth := b.Have(
					"read along q and then along p, y is read along q∘p",
					"(λj:num. COND(j < C.legs, COND(p(j) < D.legs, y(q(p(j))), λk:num. 0), λk:num. 0)) = "+
						"(λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0))",
					By(pSites))
				throughC := b.Have(
					"and that coefficient of D is the coefficient of C at y read along q∘p, times g",
					"D.body(cone_assignment_pull(D.arity, w, x)).coeff( "+
						"    λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)) = "+
						"C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).coeff( "+
						"    λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0)) * "+
						"g(cone_assignment_pull(D.arity, w, x), λj:num. COND(j < D.legs, y(q(j)), λk:num. 0))",
					By(pBody.At(old, relabel), pulls.At(x), alongBoth, inD))
				coefficientInK := b.Have(
					"the coefficient of C lies in K",
					"C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).coeff( "+
						"    λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0)) ∈ "+
						"K.carrier",
					By(
						At(
							ConeCoeffInField,
							K,
							ν,
							C,
							b.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, λi:num. w(u(i)), x)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0)")),
						isField,
						Read(ConeExtensionSource, firstExtension),
						inC))
				coefficient := b.Have(
					"so the coefficient of E is that of C times g times h, which regroups as C's times f",
					"E.body(x).coeff(y) = "+
						"C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).coeff( "+
						"    λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0)) * "+
						"f(x, y)",
					ByArith(
						isField,
						pInField.At(old, relabel),
						qInField.At(x, y),
						coefficientInK,
						throughD,
						throughC,
						fDef))
				b.Show(
					"both the labels and the coefficients",
					By(labels, coefficient))
			}))
		legs := a.Have(
			"q∘p and f embed the legs of C in E along w∘u",
			"cone_leg_embedding(K, C, E, λi:num. w(u(i)), λj:num. q(p(j)), f)",
			Simp(Fwd(ConeLegEmbeddingDef)),
			By(legsOneToOne, sites, inK, reads, body))
		a.Show(
			"C and E are contexts, and w∘u and q∘p with f make E an extension of C",
			Simp(Fwd(ConeExtensionDef)),
			By(
				Read(ConeExtensionSource, firstExtension),
				Read(ConeExtensionContext, secondExtension),
				oneToOne,
				variables,
				legs))
	}),
})}

// ConeExtensionType — a value of the type J in C, read at the old part of the assignment, has the
// type J in every extension E of C along u: two assignments of E that agree on the variables whose
// sectors lie within J have old parts, assignments of C, that agree on the variables of C whose
// sectors lie within J, the extension keeping the sectors of the old variables.
var ConeExtensionType = coneExtensionTypeThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionType",
	Key:  "prop_64414051a73d489f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C E:cone_context(A). " +
			"∀u:(num → num). " +
			"∀J:prod(real, real). " +
			"∀φ:((num → num) → num).",
		Hypotheses: []string{
			"cone_extension(K, ν, C, E, u)",
			"cone_type(C, J, φ)",
		},
		Conclusion: "cone_type(E, J, λx:(num → num). φ(cone_assignment_pull(C.arity, u, x)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, E *Expr[ConeContext[A]],
		u *Arrow[Nat, Nat],
		J *Expr[Prod[Real, Real]],
		φ *Arrow[Fun[Nat, Nat], Nat],
		extension, typed Fact,
	) {
		oneValue := a.Unfolded(typed, ConeTypeDef)
		a.Do(Simp(Fwd(ConeTypeDef)))
		x := a.FixAs[Fun[Nat, Nat]]("x")
		y := a.FixAs[Fun[Nat, Nat]]("y")
		given := a.Conjuncts(
			a.Assume(),
			"x is an assignment of E",
			"so is y",
			"and the two agree on the variables whose sectors lie within J")
		agreeOnC := a.Have(
			"read at the old parts, x and y agree on the variables of C whose sectors lie within J",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < C.arity ∧ sector_within(C.sector(i), J)"},
				Conclusion: "cone_assignment_pull(C.arity, u, x, i) = cone_assignment_pull(C.arity, u, y, i)",
			},
			By(Read(ConeExtensionVariables, extension), given[2], ConeAssignmentPullDef))
		a.Show(
			"the old parts are assignments of C, so φ takes one value there",
			By(
				oneValue.At(
					a.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, x)"),
					a.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, u, y)")),
				agreeOnC,
				extension,
				given[0],
				given[1],
				ConeExtensionPull.At(K, ν, C, E, u, x),
				ConeExtensionPull.At(K, ν, C, E, u, y)))
	}),
})}

// ConeJuxtaposeExtension — adjoining a tensor to each body extends a context
// along the identity when the original variables and sites stay in place.
// The new factor reads the appended tensor on the labels after the old legs.
// A fixed assignment supplies its values outside the assignment set.
var ConeJuxtaposeExtension = coneJuxtaposeExtensionThm{family.Add(registry.ProofEntry{
	Name: "ConeJuxtaposeExtension",
	Key:  "prop_67ae21d23ae7c11",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C E:cone_context(A). " +
			"∀B:((num → num) → site_tensor(A, num)).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, E)",
			"C.arity ≤ E.arity",
			"∀i:num. i < C.arity ⇒ E.alphabet(i) = C.alphabet(i) ∧ E.sector(i) = C.sector(i)",
			"C.legs ≤ E.legs",
			"∀j:num. j < C.legs ⇒ E.site(j) = C.site(j)",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(E) ⇒ " +
				"    E.body(x) = " +
				"    site_juxtapose(field_ring(K), " +
				"        C.legs, " +
				"        C.body(cone_assignment_pull(C.arity, λj:num. j, x)), " +
				"        B(x))",
			"∀x:(num → num). ∀y:(num → num → num). x ∈ cone_assignments(E) ⇒ B(x).coeff(y) ∈ K.carrier",
		},
		Conclusion: "cone_extension(K, ν, C, E, λi:num. i)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, E *Expr[ConeContext[A]],
			B *Arrow[Fun[Nat, Nat], SiteTensor[A, Nat]],
			source, target ConeContextFact[on.K],
			arity, variables, legs, sites, bodies, coefficients Fact,
		) {
			a.Do(Unfold(ConeExtensionDef), SplitConj(
				Case(
					"The original variables keep their alphabets and sectors",
					By(source, target, arity, variables, functions.InjectiveOnDef, nat_order.LessThanLessEqTrans)),
				Case(
					"Keep the original legs and take the coefficient of the appended tensor",
					Derive(func(b *Argument) {
						_, fallback := b.ObtainAs[Fun[Nat, Nat]](
							"Choose an assignment of E for inputs outside its assignment set",
							"∃d:(num → num). d ∈ cone_assignments(E)",
							BySets(ConeAssignmentsFinite.Read(target)))
						b.Take(b.TermAs[Fun[Nat, Nat]]("λj:num. j"))
						b.Take(b.TermAs[Fun2[Fun[Nat, Nat], Op[Nat], A]](
							"λx:(num → num). λy:(num → num → num). " +
								"    B(COND(x ∈ cone_assignments(E), x, d)).coeff(λj:num. y(C.legs + j))"))
						b.Do(Unfold(ConeLegEmbeddingDef), SplitConjAll(
							Case(
								"Distinct legs stay distinct",
								By(functions.InjectiveOnDef)),
							Case(
								"Each original leg remains at its site",
								By(sites, legs, nat_order.LessThanLessEqTrans)),
							Case(
								"Both choices of assignment give coefficients in K",
								By(fallback, coefficients)),
							Case(
								"Agreement outside the original legs determines the factor",
								Derive(func(c *Argument) {
									c.FixAs[Fun[Nat, Nat]]("x")
									c.FixAs[Op[Nat]]("y")
									c.FixAs[Op[Nat]]("z")
									agree := c.Assume()
									tail := c.Have(
										"Every shifted index lies beyond the original legs",
										"∀j:num. y(C.legs + j) = z(C.legs + j)",
										Derive(func(d *Argument) {
											d.FixAs[Nat]("j")
											d.Show(
												"Apply agreement at the shifted index",
												ByArith(agree.At(d.TermAs[Nat]("C.legs + j"))))
										}))
									c.Show(
										"The appended tensor receives the same labels",
										By(tail))
								})),
							Case(
								"Juxtaposition preserves the original labels and multiplies the two coefficients",
								Derive(func(c *Argument) {
									c.FixAs[Fun[Nat, Nat]]("x")
									c.FixAs[Op[Nat]]("y")
									c.Assume()
									c.Do(Simp(
										Fwd(bodies),
										Fwd(tensor_family.SiteJuxtaposeDef),
										Fwd(site_tensor.SiteLabelsDef),
										Fwd(site_tensor.SiteCoeffDef)), Basic())
									c.FixAs[Nat]("j")
									below := c.Assume()
									c.Show(
										"On an original leg the label set comes from C",
										By(below))
								})),
						))
					}))))
		}),
})}

// ConeExtensionPrefix — an extension fixing the variables cannot decrease the arity.
// Truncating first to E leaves the projection to C unchanged. Every assignment of C
// lifts by filling the extra coordinates from an arbitrary assignment of E.
var ConeExtensionPrefix = coneExtensionPrefixThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionPrefix",
	Key:  "prop_fecfd1c208825099",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C E:cone_context(A).",
		Hypotheses: []string{
			"cone_extension(K, ν, C, E, λi:num. i)",
		},
		Conclusion: "C.arity ≤ E.arity ∧ " +
			"(∀x:(num → num). " +
			"    cone_assignment_pull(C.arity, λi:num. i, cone_assignment_pull(E.arity, λi:num. i, x)) = " +
			"    cone_assignment_pull(C.arity, λi:num. i, x)) ∧ " +
			"(∀z:(num → num). " +
			"    z ∈ cone_assignments(C) ⇒ " +
			"    ∃x:(num → num). x ∈ cone_assignments(E) ∧ cone_assignment_pull(C.arity, λi:num. i, x) = z)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, E *Expr[ConeContext[A]],
		extension ConeExtensionDefFact[on.K],
	) {
		variables := ConeExtensionVariables.Read(extension)
		arity := a.Have(
			"If E.arity were a variable of C, it would be strictly below itself",
			"C.arity ≤ E.arity",
			ByArith(variables.At(a.TermAs[Nat]("E.arity"))))
		a.Do(SplitConj(
			Case(
				"Truncation to E retains every coordinate that C reads",
				Simp(Fwd(ConeAssignmentPullDef)),
				ByArith(arity)),
			Case(
				"Lift any assignment of C to E",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("z")
					old := b.Assume()
					_, extra := b.ObtainAs[Fun[Nat, Nat]](
						"Choose an assignment of E for the extra variables",
						"∃d:(num → num). d ∈ cone_assignments(E)",
						BySets(ConeAssignmentsFinite.Read(ConeExtensionContext.Read(extension))))
					b.Show(
						"Replace the initial coordinates of d by z",
						Witness(b.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < C.arity, z(i), d(i))")),
						SplitConj(
							Case(
								"The old alphabets agree and d supplies the remaining letters and zero padding",
								SimpAll(Fwd(ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
								BySets(Normalized, variables, extra, old)),
							Case(
								"Projection recovers z",
								CalcEq(
									Leg(
										b.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(C.arity, λi:num. i, z)"),
										"Only coordinates taken from z survive the projection",
										Simp(Fwd(ConeAssignmentPullDef)),
										Basic()),
									FinalLeg(
										"An assignment of C is already zero off its variables",
										By(old, ConeAssignmentPullIdentity))))))
				}))))
	}),
})}

// ConeAssignmentPullTwice — along the identity, the old part at n variables of the old part at
// m ≥ n variables is the old part at n variables: a variable below n lies below m, where the
// wider part reads x, and off the variables below n both sides are 0.
var ConeAssignmentPullTwice = coneAssignmentPullTwiceThm{family.Add(registry.ProofEntry{
	Name: "ConeAssignmentPullTwice",
	Key:  "prop_76de0cf771d00586",
	Build: family.Theorem(Statement{
		Binders:    "∀n m:num. ∀x:(num → num).",
		Hypotheses: []string{"n ≤ m"},
		Conclusion: "cone_assignment_pull(n, λi:num. i, cone_assignment_pull(m, λi:num. i, x)) = " +
			"cone_assignment_pull(n, λi:num. i, x)",
	}, func(a *Argument, n, m *Expr[Nat], x *Arrow[Nat, Nat], within Fact) {
		a.Show(
			"a variable below n lies below m, where the wider part reads x; off them both sides are 0",
			Simp(Fwd(ConeAssignmentPullDef)),
			Funext(),
			ByArith(within))
	}),
})}

// ConeExtensionSelf — every context extends itself along the identity: the
// identity renumbers its variables and its legs, and the factor is one at a
// choice of labels that is empty past the legs and zero at any other, where
// the coefficient of the body is zero too.
var ConeExtensionSelf = coneExtensionSelfThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionSelf",
	Key:  "prop_17381866f5a67e18",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "cone_extension(K, ν, C, C, λi:num. i)",
		Abbrev: Abbrev{
			{Name: "factor", Text: "λx:(num → num). λy:(num → num → num). " +
				"    COND(∀j:num. ¬(j < C.legs) ⇒ y(j) = (λk:num. 0), K.one, K.zero)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		context Fact,
	) {
		ring := field.RingOn.Read(isField)
		a.Show(
			"the identity on the legs and the factor of the empty labels past them extend C to itself",
			Unfold(ConeExtensionDef),
			Unfold(ConeLegEmbeddingDef),
			SplitConj(
				Case(
					"C is a context and the identity is one-to-one on its variables",
					By(context, functions.InjectiveOnDef)),
				Case(
					"the legs go to themselves and the factor carries the body",
					Witness(a.TermAs[Fun[Nat, Nat]]("λj:num. j")),
					Witness(a.TermAs[Fun2[Fun[Nat, Nat], Op[Nat], A]]("«factor»")),
					SplitConjAll(
						Case(
							"the identity is one-to-one on the legs",
							By(functions.InjectiveOnDef)),
						Case(
							"each leg stays at its site",
							Basic()),
						Case(
							"the factor is one or zero, both in K",
							By(comm_ring.ZeroIn.Read(ring), comm_ring.OneIn.Read(ring))),
						Case(
							"the factor reads only the labels past the legs",
							Derive(func(b *Argument) {
								b.FixAs[Fun[Nat, Nat]]("x")
								b.FixAs[Op[Nat]]("y")
								b.FixAs[Op[Nat]]("z")
								agree := b.Assume()
								same := b.Have(
									"y and z are empty past the legs together, agreeing there",
									"(∀j:num. ¬(j < C.legs) ⇒ y(j) = (λk:num. 0)) ⇔ (∀j:num. ¬(j < C.legs) ⇒ z(j) = (λk:num. 0))",
									By(agree))
								b.Show(
									"so the two conditions of the factor are one",
									By(same))
							})),
						Case(
							"the body is its own coefficient at the labels on the legs times the factor",
							Derive(func(b *Argument) {
								x := b.FixAs[Fun[Nat, Nat]]("x")
								y := b.FixAs[Op[Nat]]("y")
								assignment := b.Assume()
								itself := b.Have(
									"the old part of x along the identity is x",
									"cone_assignment_pull(C.arity, λi:num. i, x) = x",
									By(assignment, ConeAssignmentPullIdentity))
								b.Show(
									"read at x itself, the coefficient is one or zero times its value at the cut labels",
									itself.Rw(),
									Derive(func(d *Argument) {
										d.Cases(d.TermAs[Bool]("∀j:num. ¬(j < C.legs) ⇒ y(j) = (λk:num. 0)"))
										d.When(
											"where y is empty past the legs, cutting it at the legs leaves it, and the factor is one",
											func(c *Argument, empty Fact) {
												cut := c.Have(
													"y cut at the legs is y",
													"(λj:num. COND(j < C.legs, y(j), λk:num. 0)) = y",
													Funext(),
													By(Normalized, empty))
												c.Show(
													"a coefficient in K times one",
													cut.Rw(),
													ByArith(isField, empty, assignment, context, ConeCoeffInField))
											})
										d.Otherwise(
											"where y has a label past the legs, the coefficient is zero, and so is the factor",
											func(c *Argument, label Fact) {
												j, past := c.ObtainAs[Nat](
													"y has a label at an index j past the legs",
													"∃j:num. ¬(j < C.legs) ∧ y(j) ≠ (λk:num. 0)",
													By(label))
												vanishes := c.Have(
													"a nonzero coefficient carries the empty label at j",
													"C.body(x).coeff(y) = K.zero",
													By(past, ConeCoeffOffLegs.At(K, ν, C, x, y, j), assignment, context))
												c.Show(
													"a coefficient in K times zero is zero",
													By(
														comm_ring.MulRightZeroOn.Read(ring),
														label,
														vanishes,
														assignment,
														context,
														ConeCoeffInField.At(
															K, ν, C, x, c.TermAs[Op[Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)"))))
											})
									}))
							}))))))
	}),
})}

// ConeTypeCompose — a value g ∘ f of a context, read through the values of a
// value f of the type I, has the type I: two assignments that agree on the
// variables with sector within I have one value of f, so one value of g ∘ f.
var ConeTypeCompose = coneTypeComposeThm{family.Add(registry.ProofEntry{
	Name: "ConeTypeCompose",
	Key:  "prop_ef30f571bd1a6e50",
	Build: family.Theorem(Statement{
		Binders:    "∀C:cone_context(A). ∀I:prod(real, real). ∀f:((num → num) → num). ∀g:(num → num).",
		Hypotheses: []string{"cone_type(C, I, f)"},
		Conclusion: "cone_type(C, I, λx:(num → num). g(f(x)))",
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		g *Arrow[Nat, Nat],
		typed Fact,
	) {
		a.Show(
			"two assignments with one value of f have one value of g ∘ f",
			By(typed, ConeTypeDef))
	}),
})}
