package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pa "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	pv "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	fs "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	sb "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	si "github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CoordinateProductEquations — asking a polynomial to have value one and
// finitely many polynomials to have values given by products of coordinates
// is the simultaneous vanishing of a fixed finite set of polynomials.
var CoordinateProductEquations = coordinateProductEquationsThm{family.Add(registry.ProofEntry{
	Name: "CoordinateProductEquations",
	Key:  "prop_89da543ca569cfd6",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "vx", Text: "λe:B. polynomial_algebra_var(R, x(e))"},
			{Name: "vy", Text: "λe:B. polynomial_algebra_var(R, y(e))"},
			{Name: "xy", Text: "λe:B. polynomial_algebra_ring(R, S).mul(«vx»(e), «vy»(e))"},
			{Name: "uEq", Text: "polynomial_algebra_ring(R, S).sub(p, polynomial_algebra_ring(R, S).one)"},
			{Name: "pEq", Text: "λe:B. polynomial_algebra_ring(R, S).sub(q(e), «xy»(e))"},
			{Name: "allEq", Text: "insert(«uEq», image(«pEq», I))"},
			{Name: "valq", Text: "λρ:(num → A). λu:((num → num) → A). polynomial_value(R, u, ρ)"},
			{Name: "pEval", Text: "λρ:(num → A). polynomial_algebra_eval(R, R, λc:A. c, ρ)"},
		},
		Binders: "∀R:ring_ops(A). " +
			"∀S:set(num). " +
			"∀I:set(B). " +
			"∀p:((num → num) → A). " +
			"∀q:(B → (num → num) → A). " +
			"∀x y:(B → num).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(I)",
			"p ∈ polynomial_algebra(R, S)",
			"∀e:B. e ∈ I ⇒ q(e) ∈ polynomial_algebra(R, S) ∧ x(e) ∈ S ∧ y(e) ∈ S",
		},
		Conclusion: "∃D:set((num → num) → A). " +
			"    finite(D) ∧ " +
			"    D ⊆ polynomial_algebra(R, S) ∧ " +
			"    (∀ρ:(num → A). " +
			"        (∀j:num. j ∈ S ⇒ ρ(j) ∈ R.carrier) ⇒ " +
			"        ((∀u:((num → num) → A). u ∈ D ⇒ «valq»(ρ, u) = R.zero) ⇔ " +
			"            «valq»(ρ, p) = R.one ∧ (∀e:B. e ∈ I ⇒ «valq»(ρ, q(e)) = R.mul(ρ(x(e)), ρ(y(e))))))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		S *Expr[Set[Nat]],
		I *Expr[Set[B]],
		p *Arrow[Fun[Nat, Nat], A],
		q *Arrow[B, Fun[Fun[Nat, Nat], A]],
		x, y *Arrow[B, Nat],
		ring, finite, unit, rows Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		T := a.TermAs[RingOps[poly]]("polynomial_algebra_ring(R, S)")
		u := a.TermAs[poly]("«uEq»")
		eq := a.TermAs[Fun[B, poly]]("«pEq»")
		image := a.TermAs[Set[poly]]("image(«pEq», I)")
		D := a.TermAs[Set[poly]]("«allEq»")
		id := a.TermAs[Fun[A, A]]("λc:A. c")
		a.Take(D)
		fin := a.Have(
			"the unit equation and indexed product equations are finite",
			"finite(«allEq»)",
			By(finite, fs.FiniteImage.At(eq, I), fs.FiniteInsert.At(u, image)))
		algebra := a.Have(
			"the polynomial algebra is a ring with the stated carrier",
			"comm_ring_on(polynomial_algebra_ring(R, S)) ∧ "+
				"polynomial_algebra_ring(R, S).carrier = polynomial_algebra(R, S) ∧ "+
				"polynomial_algebra_ring(R, S).one ∈ polynomial_algebra_ring(R, S).carrier",
			By(
				ring,
				pa.PolynomialAlgebraCommRingOn.At(R, S),
				pa.PolynomialAlgebraRingDef.At(R, S),
				cr.OneIn.At(T)))
		d0 := a.Have(
			"subtracting the unit gives a polynomial",
			"«uEq» ∈ polynomial_algebra_ring(R, S).carrier",
			By(unit, algebra, cr.SubIn.At(T, p, a.TermAs[poly]("polynomial_algebra_ring(R, S).one"))))
		factors := a.Have(
			"the variable factors and their products belong to the algebra",
			Statement{
				Binders: "∀e:B.",
				Hypotheses: []string{
					"e ∈ I",
				},
				Conclusion: "«vx»(e) ∈ polynomial_algebra_ring(R, S).carrier ∧ " +
					"«vy»(e) ∈ polynomial_algebra_ring(R, S).carrier ∧ " +
					"«xy»(e) ∈ polynomial_algebra_ring(R, S).carrier ∧ " +
					"«pEq»(e) ∈ polynomial_algebra_ring(R, S).carrier",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[B]("e")
				inside := b.Assume()
				vx := b.TermAs[poly]("«vx»(e)")
				vy := b.TermAs[poly]("«vy»(e)")
				xy := b.TermAs[poly]("«xy»(e)")
				coords := b.Have(
					"the coordinate variables and the specified row belong to the algebra",
					"«vx»(e) ∈ polynomial_algebra_ring(R, S).carrier ∧ "+
						"«vy»(e) ∈ polynomial_algebra_ring(R, S).carrier ∧ "+
						"q(e) ∈ polynomial_algebra_ring(R, S).carrier",
					By(
						inside,
						rows.At(e),
						ring,
						algebra,
						pa.PolynomialAlgebraVarIn.At(R, S, x.Apply(e)),
						pa.PolynomialAlgebraVarIn.At(R, S, y.Apply(e))))
				prod := b.Have(
					"their product is a polynomial",
					"«xy»(e) ∈ polynomial_algebra_ring(R, S).carrier",
					By(algebra, coords, cr.MulIn.At(T, vx, vy)))
				b.Show(
					"subtract this product from the row",
					By(algebra, coords, prod, cr.SubIn.At(T, q.Apply(e), xy)))
			}))
		cover := a.Have(
			"membership selects either the unit or an indexed product equation",
			"∀v:((num → num) → A). v ∈ «allEq» ⇔ v = «uEq» ∨ (∃e:B. e ∈ I ∧ v = «pEq»(e))",
			a.ForEach(func(v *Expr[poly]) Action {
				return By(sb.InInsert.At(image, u, v), sb.InImage.At(eq, I, v))
			}))
		member := a.Have(
			"the whole set consists of polynomials",
			"«allEq» ⊆ polynomial_algebra(R, S)",
			Simp(Fwd(sb.SubsetDef)),
			By(cover, d0, algebra, factors))
		values := a.Have(
			"the zero locus is precisely the unit and multiplication test",
			Statement{
				Binders: "∀ρ:(num → A).",
				Hypotheses: []string{
					"∀j:num. j ∈ S ⇒ ρ(j) ∈ R.carrier",
				},
				Conclusion: "(∀u:((num → num) → A). u ∈ «allEq» ⇒ «valq»(ρ, u) = R.zero) ⇔ " +
					"«valq»(ρ, p) = R.one ∧ (∀e:B. e ∈ I ⇒ «valq»(ρ, q(e)) = R.mul(ρ(x(e)), ρ(y(e))))",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				valid := b.Assume()
				ev := b.TermAs[Fun[poly, A]]("«pEval»(ρ)")
				hom := b.Have(
					"evaluating the tuple is a homomorphism",
					"ring_homomorphism(polynomial_algebra_ring(R, S), R, «pEval»(ρ))",
					By(ring, valid, rh.RingHomIdentity.At(R), pv.PolynomialAlgebraEvalHom.At(R, R, id, rho, S)))
				vanishes := b.Have(
					"the difference of two polynomials vanishes exactly when their values agree",
					Statement{
						Binders: "∀v w:((num → num) → A).",
						Hypotheses: []string{
							"v ∈ polynomial_algebra_ring(R, S).carrier",
							"w ∈ polynomial_algebra_ring(R, S).carrier",
						},
						Conclusion: "«valq»(ρ, polynomial_algebra_ring(R, S).sub(v, w)) = R.zero ⇔ " +
							"«valq»(ρ, v) = «valq»(ρ, w)",
					},
					Derive(func(c *Argument) {
						v := c.FixAs[poly]("v")
						w := c.FixAs[poly]("w")
						ins := c.Assume()
						legal := c.Have(
							"both polynomial values belong to the target ring",
							"«pEval»(ρ, v) ∈ R.carrier ∧ «pEval»(ρ, w) ∈ R.carrier",
							By(ins, hom, rh.MapIn.At(T, R, ev, v), rh.MapIn.At(T, R, ev, w)))
						c.Show(
							"evaluation keeps differences and a zero difference tests equality",
							Simp(Fwd(PolynomialValueDef)),
							GroupPremises(ins, rh.MapSub.Read(hom).AsFact().At(v, w)).Rw(),
							ByArith(ring, legal))
					}))
				un := b.Have(
					"the unit difference tests value one",
					"«valq»(ρ, «uEq») = R.zero ⇔ «valq»(ρ, p) = R.one",
					By(
						algebra,
						unit,
						hom,
						vanishes.At(p, b.TermAs[poly]("polynomial_algebra_ring(R, S).one")),
						rh.MapOne.At(T, R, ev),
						PolynomialValueDef.At(R, b.TermAs[poly]("polynomial_algebra_ring(R, S).one"), rho)))
				test := b.Have(
					"each row difference tests the product of its two coordinates",
					"∀e:B. e ∈ I ⇒ («valq»(ρ, «pEq»(e)) = R.zero ⇔ «valq»(ρ, q(e)) = R.mul(ρ(x(e)), ρ(y(e))))",
					Derive(func(z *Argument) {
						e := z.FixAs[B]("e")
						inside := z.Assume()
						vx := z.TermAs[poly]("«vx»(e)")
						vy := z.TermAs[poly]("«vy»(e)")
						xy := z.TermAs[poly]("«xy»(e)")
						vars := z.Have(
							"the variables evaluate to the chosen coordinate slots",
							"«pEval»(ρ, «vx»(e)) = ρ(x(e)) ∧ «pEval»(ρ, «vy»(e)) = ρ(y(e))",
							By(
								valid,
								inside,
								rows.At(e),
								ring,
								rh.RingHomIdentity.At(R),
								pv.PolynomialAlgebraEvalVar.At(R, R, id, rho, x.Apply(e)),
								pv.PolynomialAlgebraEvalVar.At(R, R, id, rho, y.Apply(e))))
						val := z.Have(
							"their polynomial product evaluates to the coordinate product",
							"«valq»(ρ, «xy»(e)) = R.mul(ρ(x(e)), ρ(y(e)))",
							By(
								inside,
								hom,
								factors.At(e),
								vars,
								rh.MapMul.At(T, R, ev, vx, vy),
								PolynomialValueDef.At(R, xy, rho)))
						z.Show(
							"use the difference test at the row and product",
							By(inside, algebra, rows.At(e), factors.At(e), val, vanishes.At(q.Apply(e), xy)))
					}))
				clauses := b.Have(
					"vanishing on the set tests the unit difference and each row difference",
					"(∀v:((num → num) → A). v ∈ «allEq» ⇒ «valq»(ρ, v) = R.zero) ⇔ "+
						"«valq»(ρ, «uEq») = R.zero ∧ (∀e:B. e ∈ I ⇒ «valq»(ρ, «pEq»(e)) = R.zero)",
					Simp(Fwd(sb.ForallInInsert), Fwd(si.ForallInImage)),
					Basic())
				every := b.Have(
					"the indexed tests may all be replaced by their equivalent product equations",
					"(∀e:B. e ∈ I ⇒ «valq»(ρ, «pEq»(e)) = R.zero) ⇔ "+
						"∀e:B. e ∈ I ⇒ «valq»(ρ, q(e)) = R.mul(ρ(x(e)), ρ(y(e)))",
					Derive(func(d *Argument) {
						d.Iff()
						d.Forward(
							"evaluate each indexed difference",
							func(z *Argument, all Fact) {
								e := z.FixAs[B]("e")
								mem := z.Assume()
								z.Show(
									"apply its zero test",
									By(mem, all.At(e), test.At(e)))
							})
						d.Backward(
							"recover each indexed difference",
							func(z *Argument, all Fact) {
								e := z.FixAs[B]("e")
								mem := z.Assume()
								z.Show(
									"apply its product test",
									By(mem, all.At(e), test.At(e)))
							})
					}))
				b.Show(
					"apply the unit and product tests",
					By(clauses, un, every))
			}))
		a.Show(
			"this finite set of polynomials has the asserted zero locus",
			By(fin, member, values))
	}),
})}
