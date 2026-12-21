package cone_value

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeCoeffInField — every coefficient of a term of a context at an
// assignment lies in K. A zero coefficient does. A nonzero one carries the
// label of a number on each infinite leg, and the infinite legs are among the
// finitely many legs, so one level bounds those numbers; past it and past the
// level from which the truncated terms are tensors over K on the legs, the
// truncation keeps the coefficient, and the coefficients of such a tensor lie
// in K or are zero.
var ConeCoeffInField = coneCoeffInFieldThm{family.Add(registry.ProofEntry{
	Name: "ConeCoeffInField",
	Key:  "prop_1a27bbdb12e2ffe1",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀x:(num → num). " +
			"∀y:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"x ∈ cone_assignments(C)",
		},
		Conclusion: "C.body(x).coeff(y) ∈ K.carrier",
	}, func(ctx *Script, headline string) *GoalStackNode {
		bounded := ctx.Lemma("∀f:(num → num). ∀L:num. ∃n:num. ∀j:num. j < L ⇒ f(j) < n",
			func(a *Argument, f *Arrow[Nat, Nat], L *Expr[Nat]) {
				a.Induct(L)
				a.Base(
					"no number lies below zero",
					ByArith())
				a.Step(
					"a bound n of the values below L, raised past f(L), bounds the values below L + 1",
					func(b *Argument, previous Fact) {
						_, below := b.UnpackAs[Nat](previous, "n")
						b.Take(b.TermAs[Nat]("n + f(L) + 1"))
						j := b.FixAs[Nat]()
						b.Cases(b.TermAs[Bool]("j < L"))
						b.When(
							"below L, f(j) lies below n",
							func(c *Argument, earlier Fact) {
								c.Show(
									"n bounds f(j)",
									ByArith(below.At(j), earlier))
							})
						b.Otherwise(
							"otherwise j is L itself",
							func(c *Argument, notEarlier Fact) {
								c.Show(
									"f(L) lies below f(L) + 1",
									ByArith(notEarlier))
							})
					})
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context Fact,
			x *Arrow[Nat, Nat],
			assignment Fact,
			y *Arrow2[Nat, Nat, Nat],
		) {
			parts := a.Conjuncts(
				a.Unfolded(context, ConeContextOnDef),
				"each variable has a finite nonempty alphabet and a sector of positive length",
				"the legs stand in the plane",
				"the body has one format",
				"an infinite leg is a leg",
				"from some level on the truncated terms are nonzero tensors on the legs",
				"there are separating taps",
				"the coefficients decay along the infinite legs")
			a.Cases(a.TermAs[Bool]("C.body(x).coeff(y) = K.zero"))
			a.When(
				"the coefficient is zero",
				func(b *Argument, zero Fact) {
					b.Show(
						"zero lies in K",
						By(Normalized, zero, comm_ring.ZeroIn.Read(field.RingOn.Read(isField))))
				})
			a.Otherwise(
				"the coefficient is not zero",
				func(b *Argument, nonzero Fact) {
					_, levels := b.UnpackAs[Nat](parts[4], "N")
					_, _, decay := b.Unpack2(parts[6], "e", "M")
					decays := b.Conjuncts(
						decay,
						"e is positive",
						"a nonzero coefficient sits at labels of numbers on the infinite legs and decays")
					numbers := b.Have(
						"on each infinite leg y carries the label of the number y(j, 0)",
						"∀j:num. ¬finite(C.body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))",
						By(decays[1].At(x, y), assignment, nonzero))
					_, below := b.ObtainAs[Nat](
						"some m bounds the numbers y(j, 0) of the legs",
						"∃m:num. ∀j:num. j < C.legs ⇒ y(j, 0) < m",
						By(At(bounded, b.TermAs[Fun[Nat, Nat]]("λj:num. y(j, 0)"), b.TermAs[Nat]("C.legs"))))
					level := b.TermAs[Nat]("N + m")
					kept := b.Have(
						"the truncation at N + m keeps y: each infinite leg is "+
							"a leg, where y carries the label of a number below m",
						"∀j:num. ¬finite(C.body(x).labels(j)) ⇒ y(j) ∈ number_labels(N + m)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]()
							infinite := c.Assume()
							index := c.Have(
								"the number y(j, 0) lies below N + m",
								"y(j, 0) < N + m",
								ByArith(parts[3].At(x, j), assignment, infinite, below.At(j)))
							c.Show(
								"y carries the label of the number y(j, 0) on the leg j",
								By(numbers.At(j), infinite, index))
						}))
					same := b.Have(
						"so the truncation at N + m has the coefficient of C.body(x) at y",
						"site_truncate(field_ring(K), N + m, C.body(x)).coeff(y) = C.body(x).coeff(y)",
						Simp(Fwd(SiteTruncateDef), Fwd(site_tensor.SiteCoeffDef), Fwd(kept)),
						Refl())
					onLegs := b.Have(
						"the truncation at N + m, a level past N, is a tensor over K on the legs",
						"site_tensor_on(field_ring(K), "+
							"    {j:num | j < C.legs}, "+
							"    site_truncate(field_ring(K), N + m, C.body(x)))",
						ByArith(levels.At(level, x), assignment))
					b.Show(
						"its coefficient at y lies in K or is zero, and it is not zero",
						By(nonzero, same, kept, b.Unfolded(onLegs, site_tensor.SiteTensorOnDef)))
				})
		})
	}),
})}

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
		parts := a.Conjuncts(
			a.Unfolded(extension, ConeExtensionDef),
			"C is a context",
			"E is a context",
			"u is one-to-one on the variables of C",
			"u sends each variable of C to a variable of E with its alphabet and sector",
			"the legs of C go to legs of E, the body of E being that of C times a factor")
		letters := a.Have(
			"x reads at u(i) a letter of the alphabet of i, for each variable i of C",
			"∀i:num. i < C.arity ⇒ x(u(i)) ∈ C.alphabet(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				variable := b.Assume()
				b.Show(
					"x reads a letter of E's alphabet at its variable u(i), the alphabet of i",
					By(
						parts[3].At(i),
						variable,
						assignment,
						ConeAssignmentsDef.At(E),
						indexed_functions.IndexedFunctionsCoordinate.At(
							b.TermAs[Set[Nat]]("{i:num | i < E.arity}"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
							b.TermAs[Fun[Nat, Set[Nat]]]("E.alphabet"),
							b.TermAs[Nat]("u(i)"),
							x)))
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
		first := a.Conjuncts(
			a.Unfolded(firstExtension, ConeExtensionDef),
			"C is a context",
			"D is a context",
			"u is one-to-one on the variables of C",
			"u sends each variable of C to a variable of D with its alphabet and sector",
			"the legs of C go to legs of D, the body of D being that of C times a factor")
		second := a.Conjuncts(
			a.Unfolded(secondExtension, ConeExtensionDef),
			"D is a context",
			"E is a context",
			"w is one-to-one on the variables of D",
			"w sends each variable of D to a variable of E with its alphabet and sector",
			"the legs of D go to legs of E, the body of E being that of D times a factor")
		_, _, legsCD := a.Unpack2(first[4], "p", "g")
		pLegs := a.Conjuncts(
			legsCD,
			"p is one-to-one on the legs of C",
			"p sends each leg of C to a leg of D at its site",
			"g takes its values in K",
			"g reads only the legs of D outside the image of p",
			"the body of D is the body of C read along p, times g")
		_, _, legsDE := a.Unpack2(second[4], "q", "h")
		qLegs := a.Conjuncts(
			legsDE,
			"q is one-to-one on the legs of D",
			"q sends each leg of D to a leg of E at its site",
			"h takes its values in K",
			"h reads only the legs of E outside the image of q",
			"the body of E is the body of D read along q, times h")
		oneToOne := a.Have(
			"w∘u is one-to-one on the variables of C",
			"injective_on({i:num | i < C.arity}, λi:num. w(u(i)))",
			By(
				functions.InjectiveOnCompose.At(
					w, u, a.TermAs[Set[Nat]]("{i:num | i < C.arity}"), a.TermAs[Set[Nat]]("{i:num | i < D.arity}")),
				first[2],
				second[2],
				first[3],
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
			By(Normalized, first[3], second[3]))
		legsOneToOne := a.Have(
			"q∘p is one-to-one on the legs of C",
			"injective_on({j:num | j < C.legs}, λj:num. q(p(j)))",
			By(
				functions.InjectiveOnCompose.At(
					a.TermAs[Fun[Nat, Nat]]("q"),
					a.TermAs[Fun[Nat, Nat]]("p"),
					a.TermAs[Set[Nat]]("{j:num | j < C.legs}"),
					a.TermAs[Set[Nat]]("{j:num | j < D.legs}")),
				pLegs[0],
				qLegs[0],
				pLegs[1],
				functions.ComposeApply))
		sites := a.Have(
			"q∘p sends each leg of C to a leg of E at its site",
			"∀j:num. j < C.legs ⇒ q(p(j)) < E.legs ∧ E.site(q(p(j))) = C.site(j)",
			By(Normalized, pLegs[1], qLegs[1]))
		pulls := a.Have(
			"the old part in C of the old part in D is the old part along w∘u",
			"∀x:(num → num). "+
				"    cone_assignment_pull(C.arity, u, cone_assignment_pull(D.arity, w, x)) = "+
				"    cone_assignment_pull(C.arity, λi:num. w(u(i)), x)",
			Simp(Fwd(ConeAssignmentPullDef)),
			By(first[3]))
		fDef := a.Let("f", a.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]](
			"λx:(num → num). λy:(num → num → num). "+
				"    g(cone_assignment_pull(D.arity, w, x), λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)) * "+
				"    h(x, y)"))
		ring := field.RingOn.Read(isField)
		inK := a.Have(
			"f takes its values in K, a product of two values in K",
			"∀x:(num → num). ∀y:(num → num → num). f(x, y) ∈ K.carrier",
			By(pLegs[2], qLegs[2], fDef, comm_ring.MulIn.Read(ring)))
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
					By(qLegs[3].At(x, y, z), agree, pLegs[1]))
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
									By(outside, pLegs[1], leg, qLegs[0], functions.InjectiveOnDef))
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
						pLegs[3].At(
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
					By(pLegs[4].At(old, y), qLegs[4].At(x, y), pulls.At(x), pLegs[1], assignment, inD))
				throughD := b.Have(
					"the coefficient of E at y is that of D at the labels y puts on D's legs, times h",
					"E.body(x).coeff(y) = "+
						"D.body(cone_assignment_pull(D.arity, w, x)).coeff( "+
						"    λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)) * "+
						"h(x, y)",
					By(qLegs[4].At(x, y), assignment))
				alongBoth := b.Have(
					"read along q and then along p, y is read along q∘p",
					"(λj:num. COND(j < C.legs, COND(p(j) < D.legs, y(q(p(j))), λk:num. 0), λk:num. 0)) = "+
						"(λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0))",
					By(pLegs[1]))
				throughC := b.Have(
					"and that coefficient of D is the coefficient of C at y read along q∘p, times g",
					"D.body(cone_assignment_pull(D.arity, w, x)).coeff( "+
						"    λj:num. COND(j < D.legs, y(q(j)), λk:num. 0)) = "+
						"C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).coeff( "+
						"    λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0)) * "+
						"g(cone_assignment_pull(D.arity, w, x), λj:num. COND(j < D.legs, y(q(j)), λk:num. 0))",
					By(pLegs[4].At(old, relabel), pulls.At(x), alongBoth, inD))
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
						first[0],
						inC))
				coefficient := b.Have(
					"so the coefficient of E is that of C times g times h, which regroups as C's times f",
					"E.body(x).coeff(y) = "+
						"C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).coeff( "+
						"    λj:num. COND(j < C.legs, y(q(p(j))), λk:num. 0)) * "+
						"f(x, y)",
					ByArith(
						isField,
						pLegs[2].At(old, relabel),
						qLegs[2].At(x, y),
						coefficientInK,
						throughD,
						throughC,
						fDef))
				b.Show(
					"both the labels and the coefficients",
					By(labels, coefficient))
			}))
		legs := a.Have(
			"q∘p and f renumber the legs of C into E with the factor f",
			"∃r:(num → num). ∃c:((num → num) → (num → num → num) → A). "+
				"    injective_on({j:num | j < C.legs}, r) ∧ "+
				"    (∀j:num. j < C.legs ⇒ r(j) < E.legs ∧ E.site(r(j)) = C.site(j)) ∧ "+
				"    (∀x:(num → num). ∀y:(num → num → num). c(x, y) ∈ K.carrier) ∧ "+
				"    (∀x:(num → num). ∀y z:(num → num → num). "+
				"        (∀j:num. (∀k:num. k < C.legs ⇒ j ≠ r(k)) ⇒ y(j) = z(j)) ⇒ c(x, y) = c(x, z)) ∧ "+
				"    (∀x:(num → num). ∀y:(num → num → num). "+
				"        x ∈ cone_assignments(E) ⇒ "+
				"        (∀j:num. "+
				"            j < C.legs ⇒ "+
				"            E.body(x).labels(r(j)) = "+
				"            C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).labels(j)) ∧ "+
				"        E.body(x).coeff(y) = "+
				"        C.body(cone_assignment_pull(C.arity, λi:num. w(u(i)), x)).coeff( "+
				"            λj:num. COND(j < C.legs, y(r(j)), λk:num. 0)) * "+
				"        c(x, y))",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Fun[Nat, Nat]]("λj:num. q(p(j))"))
				b.Take(b.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]]("f"))
				b.Show(
					"q∘p and f have the five properties",
					By(legsOneToOne, sites, inK, reads, body))
			}))
		a.Show(
			"C and E are contexts, and w∘u and q∘p with f make E an extension of C",
			Unfold(ConeExtensionDef),
			By(first[0], second[1], oneToOne, variables, legs))
	}),
})}
