package polynomial_division

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

type coefficientPolynomial = Fun[Nat, A]
type columnCoefficients = Fun[B, coefficientPolynomial]
type rowCoordinates = Fun[C, coefficientPolynomial]

// UniformPolynomialCombination — for polynomial columns whose span holds every multiple of a
// nonzero modulus q of degree at most H, a target w with entries vanishing past D is a combination
// of the columns exactly when w = Σ uᵢCᵢ + qv with each uᵢ vanishing from H on and each coordinate
// of v from D + H + 1 on: dividing each coefficient of a combination by q leaves remainders
// vanishing from deg q ≤ H on, the quotients' combination is bounded by cancellation, and
// conversely the multiple qv is absorbed into the span.
var UniformPolynomialCombination = uniformPolynomialCombinationThm{family.Add(registry.ProofEntry{
	Name: "UniformPolynomialCombination", Key: "prop_d1e6cb251c04586e",
	Build: field.FieldOn.Law(
		Statement{
			Abbrev: Abbrev{
				{Name: "P", Text: "polynomial_ring(field_ring(F))"},
				{Name: "row", Text: "λa:(B→num→A). λe:C. " +
					"    module_sum(«P».add,«P».zero,G,λg:B. «P».mul(a(g),T(g,e)))"},
				{Name: "coefficients", Text: "λa:(B→num→A). ∀g:B. g∈G ⇒ a(g)∈«P».carrier"},
				{Name: "coordinates", Text: "λv:(C→num→A). ∀e:C. e∈E ⇒ v(e)∈«P».carrier"},
				{Name: "represented", Text: "λz:(C→num→A). ∃a:(B→num→A). " +
					"    «coefficients»(a) ∧ (∀e:C. e∈E ⇒ z(e)=«row»(a,e))"},
			},
			Binders: "∀E:set(C). ∀G:set(B). ∀T:(B→C→num→A). ∀w:(C→num→A). ∀q:(num→A). ∀D H:num.",
			Hypotheses: []string{
				"finite(G)",
				"q∈«P».carrier",
				"q≠«P».zero",
				"∀g:B. ∀e:C. g∈G ∧ e∈E ⇒ T(g,e)∈«P».carrier ∧ vec⟨suc(D)⟩(F.zero,T(g,e))",
				"«coordinates»(w)",
				"∀e:C. e∈E ⇒ vec⟨suc(D)⟩(F.zero,w(e))",
				"∀v:(C→num→A). «coordinates»(v) ⇒ «represented»(λe:C. «P».mul(q,v(e)))",
				"polynomial_degree(F.zero,q)≤H",
			},
			Conclusion: "«represented»(w) ⇔ " +
				"∃u:(B→num→A). ∃v:(C→num→A). " +
				"    «coefficients»(u) ∧ " +
				"    «coordinates»(v) ∧ " +
				"    (∀g:B. g∈G ⇒ vec⟨H⟩(F.zero,u(g))) ∧ " +
				"    (∀e:C. e∈E ⇒ vec⟨suc(D+H)⟩(F.zero,v(e))) ∧ " +
				"    (∀e:C. e∈E ⇒ w(e)=«P».add(«row»(u,e),«P».mul(q,v(e))))",
		}, func(
			a *Argument,
			F field.FieldFact[on.F],
			E *Expr[Set[C]],
			G *Expr[Set[B]],
			T *Expr[Fun[B, rowCoordinates]],
			w *Expr[rowCoordinates],
			q *Expr[coefficientPolynomial],
			D, H *Expr[Nat],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"the columns form a finite family",
				"the modulus is a polynomial",
				"the modulus is nonzero",
				"each matrix entry is polynomial and bounded",
				"the target has polynomial coordinates",
				"the target coordinates are bounded",
				"multiples of the modulus have column representations",
				"the modulus degree is at most the uniform bound")
			ops := polynomialRowOperations(a, F, G, T, h[0], h[3])
			rowBound := boundedPolynomialRows(a, F, G, T, D, h[0], h[3], ops.addMonoid)
			quotientBound := quotientOfBoundedDifference(a, F, D, q, h[1], h[2])
			zero := a.TermAs[A]("F.zero")
			deg := a.TermAs[Nat]("polynomial_degree(F.zero,q)")
			cut := a.TermAs[Nat]("suc(D+polynomial_degree(F.zero,q))")
			maxCut := a.TermAs[Nat]("suc(D+H)")
			widen := a.Have(
				"the uniform bound also enlarges the residual range",
				"suc(D+polynomial_degree(F.zero,q))≤suc(D+H)",
				ByArith(h[7]))
			a.Iff()
			a.Forward(
				"divide each coefficient by the modulus",
				func(b *Argument, representation Fact) {
					z, represented := b.UnpackAs[columnCoefficients](representation, "z")
					quotientRelation := b.TermAs[Fun2[B, coefficientPolynomial, Bool]](
						"λg:B. λs:(num→A). ∃u:(num→A). «division»(F.carrier,z(g),q,s,u)")
					quotients := b.Have(
						"each coefficient has a quotient and remainder",
						"∀g:B. g∈G ⇒ ∃s u:(num→A). «division»(F.carrier,z(g),q,s,u)",
						Derive(func(c *Argument) {
							c.FixAs[B]("g")
							c.Show(
								"divide the given coefficient in the field polynomial ring",
								By(
									represented,
									h[1],
									h[2],
									DivisionExists.Read(F).At(c.TermAs[coefficientPolynomial]("z(g)"), q),
									polynomial.PolynomialRingDef,
									field.FieldRingDef))
						}))
					s, quotient := b.ObtainAs[columnCoefficients](
						"choose the quotients on the columns",
						"∃s:(B→num→A). ∀g:B. g∈G ⇒ ∃u:(num→A). «division»(F.carrier,z(g),q,s(g),u)",
						By(quotients, functions.ChooseOn.At(quotientRelation, G)))
					remainderRelation := b.TermAs[Fun2[B, coefficientPolynomial, Bool]](
						"λg:B. λu:(num→A). «division»(F.carrier,z(g),q,s(g),u)")
					u, remainder := b.ObtainAs[columnCoefficients](
						"choose a remainder for every chosen quotient",
						"∃u:(B→num→A). ∀g:B. g∈G ⇒ «division»(F.carrier,z(g),q,s(g),u(g))",
						By(quotient, functions.ChooseOn.At(remainderRelation, G)))
					over := b.Have(
						"both families have polynomial coefficients",
						"«coefficients»(s) ∧ «coefficients»(u)",
						By(remainder, polynomial.PolynomialRingDef, field.FieldRingDef))
					short := b.Have(
						"the remainders vanish from the degree of the modulus on",
						"∀g:B. g∈G ⇒ vec⟨polynomial_degree(F.zero,q)⟩(F.zero,u(g))",
						By(remainder))
					scale := b.TermAs[columnCoefficients]("λg:B. «P».mul(q,s(g))")
					scaleIn := b.Have(
						"the scaled quotient coefficients are polynomials",
						"«coefficients»(λg:B. «P».mul(q,s(g)))",
						By(over, h[1], ops.mulIn))
					split := b.Have(
						"the input coefficient is the remainder plus the scaled quotient",
						"∀g:B. g∈G ⇒ z(g)=«P».add(u(g),«P».mul(q,s(g)))",
						b.ForEach(func(g *Expr[B]) Action {
							return By(
								over,
								scaleIn,
								remainder.At(g),
								ops.addComm,
								polynomial.PolynomialRingDef,
								field.FieldRingDef)
						}))
					v := b.TermAs[rowCoordinates]("λe:C. «row»(s,e)")
					vIn := b.Have(
						"the quotient combination has polynomial coordinates",
						"«coordinates»(λe:C. «row»(s,e))",
						By(over, ops.rowIn.At(s)))
					eq := b.Have(
						"the target is the remainder combination plus the modulus times the quotient combination",
						"∀e:C. e∈E ⇒ w(e)=«P».add(«row»(u,e),«P».mul(q,«row»(s,e)))",
						By(over, h[1], represented, split, scaleIn, ops.addRows.At(u, scale, z), ops.scaleRows.At(s, q)))
					sumShort := b.Have(
						"the remainder combination satisfies the common bound",
						"∀e:C. e∈E ⇒ vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,«row»(u,e))",
						By(over, short, rowBound.At(u)))
					vShort := b.Have(
						"cancellation bounds every quotient coordinate",
						"∀e:C. e∈E ⇒ vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,«row»(s,e))",
						Derive(func(c *Argument) {
							e := c.FixAs[C]("e")
							c.Show(
								"apply the quotient bound at this row",
								By(
									eq.At(e),
									h[4],
									h[5].At(e),
									over,
									vIn,
									sumShort.At(e),
									ops.rowIn.At(u),
									quotientBound.At(
										c.TermAs[coefficientPolynomial]("w(e)"),
										c.TermAs[coefficientPolynomial]("«row»(u,e)"),
										c.TermAs[coefficientPolynomial]("«row»(s,e)"))))
						}))
					long := b.Have(
						"the remainders fit the uniform length",
						"∀g:B. g∈G ⇒ vec⟨H⟩(F.zero,u(g))",
						Derive(func(c *Argument) {
							c.FixAs[B]("g")
							c.Show(
								"extend the zero padding",
								By(short, h[7], vec_space.VecMono.At(zero, deg, H, c.TermAs[coefficientPolynomial]("u(g)"))))
						}))
					vLong := b.Have(
						"the quotient coordinates fit the uniform residual length",
						"∀e:C. e∈E ⇒ vec⟨suc(D+H)⟩(F.zero,«row»(s,e))",
						Derive(func(c *Argument) {
							c.FixAs[C]("e")
							c.Show(
								"extend the residual padding",
								By(
									vShort,
									widen,
									vec_space.VecMono.At(zero, cut, maxCut, c.TermAs[coefficientPolynomial]("«row»(s,e)"))))
						}))
					b.Show(
						"use the remainders and the quotient combination",
						Witness(u),
						Witness(v),
						By(over, vIn, long, vLong, eq))
				})
			a.Backward(
				"absorb the modulus multiple into the column span",
				func(b *Argument, bounded Fact) {
					u, v, data := b.Unpack2As[columnCoefficients, rowCoordinates](bounded, "u", "v")
					z, rep := b.ObtainAs[columnCoefficients](
						"the multiple has a column representation",
						"∃z:(B→num→A). «coefficients»(z) ∧ (∀e:C. e∈E ⇒ «P».mul(q,v(e))=«row»(z,e))",
						By(data, h[6].At(v)))
					sum := b.TermAs[columnCoefficients]("λg:B. «P».add(u(g),z(g))")
					in := b.Have(
						"adding the coefficient families stays in the polynomial ring",
						"«coefficients»(λg:B. «P».add(u(g),z(g)))",
						By(data, rep, ops.addIn))
					b.Show(
						"adding the two representations represents the target",
						Witness(sum),
						By(data, rep, in, ops.addRows.At(u, z, sum)))
				})
		}),
})}

type polynomialRowLaws struct{ addIn, mulIn, addComm, rowIn, addRows, scaleRows, addMonoid Fact }

func polynomialRowOperations(
	a *Argument,
	F field.FieldFact[on.F],
	G *Expr[Set[B]],
	T *Expr[Fun[B, rowCoordinates]],
	finite, matrix Fact,
) polynomialRowLaws {
	P := a.TermAs[RingOps[coefficientPolynomial]]("«P»")
	pc, add, zero :=
		a.TermAs[Set[coefficientPolynomial]]("«P».carrier"),
		a.TermAs[Op[coefficientPolynomial]]("«P».add"),
		a.TermAs[coefficientPolynomial]("«P».zero")
	ring := polynomial.PolynomialRingOn.Read(field.RingOn.Read(F))
	monoid := a.Have(
		"polynomial addition is a commutative monoid",
		"comm_monoid_on(«P».carrier,«P».add,«P».zero)",
		By(ring, comm_ring.AddMonoidOn.At(P)))
	addIn := a.Have(
		"sums of two polynomials are polynomials",
		"∀x y:(num→A). x∈«P».carrier ∧ y∈«P».carrier ⇒ «P».add(x,y)∈«P».carrier",
		By(ring, comm_ring.AddIn.AsFact().At(P)))
	mulIn := a.Have(
		"products of two polynomials are polynomials",
		"∀x y:(num→A). x∈«P».carrier ∧ y∈«P».carrier ⇒ «P».mul(x,y)∈«P».carrier",
		By(ring, comm_ring.MulIn.AsFact().At(P)))
	addComm := a.Have(
		"polynomial addition commutes",
		"∀x y:(num→A). x∈«P».carrier ∧ y∈«P».carrier ⇒ «P».add(x,y)=«P».add(y,x)",
		By(monoid, comm_monoid.CommMonoidOn.At(pc, add, zero)))
	rowIn := a.Have(
		"each row of a column combination is polynomial",
		"∀z:(B→num→A). «coefficients»(z) ⇒ ∀e:C. e∈E ⇒ «row»(z,e)∈«P».carrier",
		Derive(func(b *Argument) {
			b.FixAs[columnCoefficients]("z")
			polys := b.Assume()
			e := b.FixAs[C]("e")
			in := b.Assume()
			terms := b.TermAs[columnCoefficients]("λg:B. «P».mul(z(g),T(g,e))")
			values := b.Have(
				"each summand is a product of polynomials",
				"∀g:B. g∈G ⇒ «P».mul(z(g),T(g,e))∈«P».carrier",
				b.ForEach(func(g *Expr[B]) Action { return By(in, polys.At(g), matrix.At(g, e), mulIn) }))
			b.Show(
				"fold in the additive monoid",
				By(monoid, finite, values, finite_sum.ModuleSumIn.At(pc, add, zero, G, terms)))
		}))
	addRows := a.Have(
		"adding coefficients adds their row sums",
		"∀u z h:(B→num→A). "+
			"    «coefficients»(u) ∧ «coefficients»(z) ∧ (∀g:B. g∈G ⇒ h(g)=«P».add(u(g),z(g))) ⇒ "+
			"    ∀e:C. e∈E ⇒ «row»(h,e)=«P».add(«row»(u,e),«row»(z,e))",
		Derive(func(b *Argument) {
			b.FixAs[columnCoefficients]("u")
			b.FixAs[columnCoefficients]("z")
			b.FixAs[columnCoefficients]("h")
			hyp := b.Assume()
			e := b.FixAs[C]("e")
			in := b.Assume()
			U, Z, H :=
				b.TermAs[columnCoefficients]("λg:B. «P».mul(u(g),T(g,e))"),
				b.TermAs[columnCoefficients]("λg:B. «P».mul(z(g),T(g,e))"),
				b.TermAs[columnCoefficients]("λg:B. «P».mul(h(g),T(g,e))")
			sum := b.TermAs[columnCoefficients]("λg:B. «P».add(«P».mul(u(g),T(g,e)),«P».mul(z(g),T(g,e)))")
			values := b.Have(
				"both summand families lie in the polynomial ring",
				"∀g:B. g∈G ⇒ «P».mul(u(g),T(g,e))∈«P».carrier ∧ «P».mul(z(g),T(g,e))∈«P».carrier",
				b.ForEach(func(g *Expr[B]) Action { return By(in, hyp, matrix.At(g, e), mulIn) }))
			distribute := b.Have(
				"right distribution splits each summand",
				"∀g:B. g∈G ⇒ «P».mul(h(g),T(g,e))=«P».add(«P».mul(u(g),T(g,e)),«P».mul(z(g),T(g,e)))",
				b.ForEach(func(g *Expr[B]) Action {
					return By(in, hyp, matrix.At(g, e), ring, comm_ring.RightDistribOn.AsFact().At(P))
				}))
			b.Show(
				"split the finite sum of the sums",
				By(
					finite,
					monoid,
					values,
					distribute,
					finite_sum.ModuleSumCongruence.At(add, zero, G, H, sum),
					finite_sum.ModuleSumAdd.At(pc, add, zero, G, U, Z)))
		}))
	scaleRows := a.Have(
		"a common polynomial factor passes through each row sum",
		"∀z:(B→num→A). ∀c:(num→A). "+
			"    «coefficients»(z) ∧ c∈«P».carrier ⇒ "+
			"    ∀e:C. e∈E ⇒ «row»(λg:B. «P».mul(c,z(g)),e)=«P».mul(c,«row»(z,e))",
		Derive(func(b *Argument) {
			b.FixAs[columnCoefficients]("z")
			c := b.FixAs[coefficientPolynomial]("c")
			hyp := b.Assume()
			e := b.FixAs[C]("e")
			in := b.Assume()
			Z := b.TermAs[columnCoefficients]("λg:B. «P».mul(z(g),T(g,e))")
			lhs := b.TermAs[columnCoefficients]("λg:B. «P».mul(«P».mul(c,z(g)),T(g,e))")
			rhs := b.TermAs[columnCoefficients]("λg:B. «P».mul(c,«P».mul(z(g),T(g,e)))")
			scale := b.TermAs[Fun[coefficientPolynomial, coefficientPolynomial]]("λx:(num→A). «P».mul(c,x)")
			values := b.Have(
				"the unscaled summands are polynomials",
				"∀g:B. g∈G ⇒ «P».mul(z(g),T(g,e))∈«P».carrier",
				b.ForEach(func(g *Expr[B]) Action { return By(in, hyp, matrix.At(g, e), mulIn) }))
			assoc := b.Have(
				"associate the common factor with the complete product",
				"∀g:B. g∈G ⇒ «P».mul(«P».mul(c,z(g)),T(g,e))=«P».mul(c,«P».mul(z(g),T(g,e)))",
				b.ForEach(func(g *Expr[B]) Action { return ByArith(ring, hyp, in, matrix.At(g, e)) }))
			keepsZero := b.Have(
				"multiplication by c fixes zero",
				"«P».mul(c,«P».zero)=«P».zero",
				By(hyp, ring, comm_ring.MulRightZeroOn.At(P, c)))
			dist := b.Have(
				"multiplication by c preserves addition",
				Statement{
					Binders: "∀x y:(num → A).",
					Hypotheses: []string{
						"x ∈ «P».carrier",
						"y ∈ «P».carrier",
					},
					Conclusion: "«P».mul(c, «P».add(x, y)) = «P».add(«P».mul(c, x), «P».mul(c, y))",
				},
				ByArith(ring, hyp))
			b.Show(
				"the additive homomorphism carries the finite sum to the scaled sum",
				By(
					monoid,
					finite,
					values,
					assoc,
					keepsZero,
					dist,
					finite_sum.ModuleSumCongruence.At(add, zero, G, lhs, rhs),
					finite_sum.ModuleSumMonoidHomomorphism.At(pc, add, zero, add, zero, scale, G, Z)))
		}))
	return polynomialRowLaws{addIn, mulIn, addComm, rowIn, addRows, scaleRows, monoid}
}

// boundedPolynomialRows sums in the additive monoid of polynomials supported
// through D+deg(q), using the product degree bound on each summand.
func boundedPolynomialRows(
	a *Argument,
	F field.FieldFact[on.F],
	G *Expr[Set[B]],
	T *Expr[Fun[B, rowCoordinates]],
	D *Expr[Nat],
	finite, matrix, ambient Fact,
) Fact {
	ring := field.RingOn.Read(F)
	pr := polynomial.PolynomialRingOn.Read(ring)
	P := a.TermAs[RingOps[coefficientPolynomial]]("«P»")
	zero := a.TermAs[A]("F.zero")
	add, pz :=
		a.TermAs[Op[coefficientPolynomial]]("«P».add"), a.TermAs[coefficientPolynomial]("«P».zero")
	length, bound :=
		a.TermAs[Nat]("polynomial_degree(F.zero,q)"), a.TermAs[Nat]("suc(D+polynomial_degree(F.zero,q))")
	trunc := a.TermAs[Set[coefficientPolynomial]](
		"{p:(num→A) | p∈«P».carrier ∧ vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,p)}")
	zBound := a.Have(
		"the zero polynomial satisfies the cutoff",
		"vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,«P».zero)",
		By(vec_space.VecZero.At(zero, bound), polynomial.PolynomialRingDef, field.FieldRingDef))
	aBound := a.Have(
		"addition preserves the coefficient cutoff",
		Statement{
			Binders: "∀p r:(num → A).",
			Hypotheses: []string{
				"vec⟨suc(D + polynomial_degree(F.zero, q))⟩(F.zero, p)",
				"vec⟨suc(D + polynomial_degree(F.zero, q))⟩(F.zero, r)",
			},
			Conclusion: "vec⟨suc(D + polynomial_degree(F.zero, q))⟩(F.zero, «P».add(p, r))",
		},
		By(
			vec_space.VecAddOn.Read(ring).AsFact().At(bound),
			polynomial.PolynomialRingDef,
			field.FieldRingDef))
	laws := a.Conjuncts(
		a.Unfolded(ambient, comm_monoid.CommMonoidOn),
		"zero lies in the polynomial ring",
		"sums lie in the polynomial ring",
		"addition commutes",
		"addition associates",
		"zero is a left identity")
	boundedMonoid := a.Have(
		"bounded polynomials form an additive monoid under the same addition",
		"comm_monoid_on( "+
			"    {p:(num→A) | p∈«P».carrier ∧ vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,p)},«P».add,«P».zero)",
		Unfold(comm_monoid.CommMonoidOn),
		BySets(laws[0], laws[1], laws[2], laws[3], laws[4], zBound, aBound))
	next := a.Have(
		"the strict degree cutoff implies the weak cutoff",
		"polynomial_degree(F.zero,q) ≤ suc(polynomial_degree(F.zero,q))",
		ByArith())
	commute := a.Have(
		"the product bound can put the column degree first",
		"polynomial_degree(F.zero,q)+D=D+polynomial_degree(F.zero,q)",
		ByArith())
	return a.Have(
		"the combination of bounded remainders and columns satisfies the product bound",
		"∀u:(B→num→A). "+
			"    «coefficients»(u) ∧ (∀g:B. g∈G ⇒ vec⟨polynomial_degree(F.zero,q)⟩(F.zero,u(g))) ⇒ "+
			"    ∀e:C. e∈E ⇒ vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,«row»(u,e))",
		Derive(func(b *Argument) {
			b.FixAs[columnCoefficients]("u")
			short := b.Assume()
			e := b.FixAs[C]("e")
			in := b.Assume()
			terms := b.TermAs[columnCoefficients]("λg:B. «P».mul(u(g),T(g,e))")
			small := b.Have(
				"each remainder also vanishes past the degree of the modulus",
				"∀g:B. g∈G ⇒ vec⟨suc(polynomial_degree(F.zero,q))⟩(F.zero,u(g))",
				Derive(func(c *Argument) {
					c.FixAs[B]("g")
					c.Show(
						"extend the remainder cutoff by one",
						By(
							short,
							next,
							vec_space.VecMono.At(
								zero,
								length,
								c.TermAs[Nat]("suc(polynomial_degree(F.zero,q))"),
								c.TermAs[coefficientPolynomial]("u(g)"))))
				}))
			bounds := b.Have(
				"the individual products vanish past the sum of the two degree bounds",
				"∀g:B. g∈G ⇒ vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,«P».mul(u(g),T(g,e)))",
				Derive(func(c *Argument) {
					g := c.FixAs[B]("g")
					c.Show(
						"apply the product bound at this matrix entry",
						By(
							short,
							in,
							matrix.At(g, e),
							small.At(g),
							commute,
							polynomial.PolynomialMulVec.Read(ring).AsFact().At(
								length, D, c.TermAs[coefficientPolynomial]("u(g)"), c.TermAs[coefficientPolynomial]("T(g,e)")),
							polynomial.PolynomialRingDef,
							field.FieldRingDef))
				}))
			over := b.Have(
				"the summands belong to the bounded additive monoid",
				Statement{
					Binders: "∀g:B.",
					Hypotheses: []string{
						"g ∈ G",
					},
					Conclusion: "«P».mul(u(g), T(g, e)) ∈ " +
						"{p:num → A | p ∈ «P».carrier ∧ vec⟨suc(D + polynomial_degree(F.zero, q))⟩(F.zero, p)}",
				},
				b.ForEach(func(g *Expr[B]) Action {
					return BySets(
						Normalized,
						short,
						in,
						matrix.At(g, e),
						bounds.At(g),
						pr,
						comm_ring.MulIn.AsFact().At(P))
				}))
			b.Show(
				"add the products in the bounded monoid",
				BySets(
					Normalized,
					boundedMonoid,
					finite,
					over,
					finite_sum.ModuleSumIn.At(trunc, add, pz, G, terms)))
		}))
}

// quotientOfBoundedDifference uses additivity of degree for a nonzero product.
func quotientOfBoundedDifference(
	a *Argument,
	F field.FieldFact[on.F],
	D *Expr[Nat],
	q *Expr[coefficientPolynomial],
	qIn, qNonzero Fact,
) Fact {
	ring := field.RingOn.Read(F)
	pr := polynomial.PolynomialRingOn.Read(ring)
	zero := a.TermAs[A]("F.zero")
	bound := a.TermAs[Nat]("D+polynomial_degree(F.zero,q)")
	length := a.TermAs[Nat]("suc(D+polynomial_degree(F.zero,q))")
	extend := a.Have(
		"the new cutoff includes the original cutoff",
		"suc(D) ≤ suc(D+polynomial_degree(F.zero,q))",
		ByArith())
	return a.Have(
		"a bounded difference divisible by the modulus has a bounded quotient",
		Statement{
			Binders: "∀x r v:(num → A).",
			Hypotheses: []string{
				"x ∈ «P».carrier",
				"r ∈ «P».carrier",
				"v ∈ «P».carrier",
				"vec⟨suc(D)⟩(F.zero, x)",
				"vec⟨suc(D + polynomial_degree(F.zero, q))⟩(F.zero, r)",
				"x = «P».add(r, «P».mul(q, v))",
			},
			Conclusion: "vec⟨suc(D + polynomial_degree(F.zero, q))⟩(F.zero, v)",
		},
		Derive(func(b *Argument) {
			x, r, v :=
				b.FixAs[coefficientPolynomial]("x"),
				b.FixAs[coefficientPolynomial]("r"),
				b.FixAs[coefficientPolynomial]("v")
			h := b.Assume()
			b.Cases(b.Term("v=«P».zero"))
			b.When(
				"the zero quotient satisfies every bound",
				func(c *Argument, z Fact) {
					c.Show(
						"the zero vector vanishes everywhere",
						By(z, vec_space.VecZero.At(zero, length), polynomial.PolynomialRingDef, field.FieldRingDef))
				})
			b.Otherwise(
				"the degree of the product is the sum of degrees",
				func(c *Argument, nz Fact) {
					wider := c.Have(
						"the target also satisfies the enlarged cutoff",
						"vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,x)",
						By(h, extend, vec_space.VecMono.At(zero, c.TermAs[Nat]("suc(D)"), length, x)))
					eq := c.Have(
						"the product is the target minus the remainder",
						"«P».mul(q,v)=«P».sub(x,r)",
						ByArith(pr, h, qIn))
					bounded := c.Have(
						"subtract bounded polynomials at the enlarged cutoff",
						"vec⟨suc(D+polynomial_degree(F.zero,q))⟩(F.zero,«P».mul(q,v))",
						By(
							eq,
							h,
							wider,
							vec_space.VecSubOn.Read(ring).AsFact().At(length, x, r),
							polynomial.PolynomialRingDef,
							field.FieldRingDef))
					product := c.TermAs[coefficientPolynomial]("«P».mul(q,v)")
					upper := c.Have(
						"the degree of the product is at most the common bound",
						"polynomial_degree(F.zero,«P».mul(q,v))≤D+polynomial_degree(F.zero,q)",
						By(bounded, polynomial.DegreeLeast.At(zero, product, bound)))
					exact := c.Have(
						"the product of the nonzero polynomials has degree the sum of the degrees",
						"polynomial_degree(F.zero,«P».mul(q,v))=polynomial_degree(F.zero,q)+polynomial_degree(F.zero,v)",
						By(
							h,
							qIn,
							qNonzero,
							nz,
							polynomial.DegreeMul.Read(integral_domain.FieldIntegralDomain.Read(F)).AsFact().At(q, v),
							polynomial.PolynomialRingDef,
							field.FieldRingDef))
					smaller := c.Have(
						"the quotient's degree fits under the common bound",
						"suc(polynomial_degree(F.zero,v))≤suc(D+polynomial_degree(F.zero,q))",
						ByArith(exact, upper))
					c.Show(
						"enlarge the quotient's degree cutoff to the common cutoff",
						By(
							h,
							smaller,
							polynomial.DegreeVec.At(zero, c.TermAs[Set[A]]("F.carrier"), v),
							vec_space.VecMono.At(zero, c.TermAs[Nat]("suc(polynomial_degree(F.zero,v))"), length, v),
							polynomial.PolynomialRingDef))
				})
		}))
}
