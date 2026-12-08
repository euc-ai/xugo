// tower_rigidity.go — homomorphisms that agree on the base of a tower of standard
// étale extensions, and agree after a map that separates roots, agree on the
// whole tower.

package etale_algebra

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// StandardEtaleTowerRigid — two homomorphisms between subfields that agree on the base of a tower of standard étale extensions, carry the tower into a subring D and agree there after a homomorphism φ of D into the field, agree on the whole tower: each step adjoins a root θ of a monic polynomial over the ring before it at which the derivative is a unit, the two images of θ are roots in D of one transported polynomial, the derivative a unit at the first, and φ, which separates such roots when they differ, does not separate them.
var StandardEtaleTowerRigid = standardEtaleTowerRigidThm{family.Add(registry.ProofEntry{
	Name: "StandardEtaleTowerRigid",
	Key:  "prop_e0a1e03705755956",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀S B E T D:set(A). ∀σ τ φ:(A → A). ∀x:A.",
		Hypotheses: []string{
			"subfield(F, E)",
			"subfield(F, T)",
			"standard_etale_tower(F, S, B)",
			"B ⊆ E",
			"ring_homomorphism(restrict_ring(field_ring(F), E), restrict_ring(field_ring(F), T), σ)",
			"ring_homomorphism(restrict_ring(field_ring(F), E), restrict_ring(field_ring(F), T), τ)",
			"∀y:A. y ∈ S ⇒ σ(y) = τ(y)",
			"subring(field_ring(F), D)",
			"image(σ, B) ⊆ D",
			"image(τ, B) ⊆ D",
			"ring_homomorphism(restrict_ring(field_ring(F), D), field_ring(F), φ)",
			"∀y:A. y ∈ B ⇒ φ(σ(y)) = φ(τ(y))",
			"x ∈ B",
		},
		Conclusion: "σ(x) = τ(x)",
		Abbrev: Abbrev{
			// The members of E on which the two homomorphisms agree.
			{Name: "agree", Text: "{y:A | y ∈ E ∧ σ(y) = τ(y)}"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		S, B, E, T, D *Expr[Set[A]],
		σ, τ, φ *Arrow[A, A],
		x *Expr[A],
		given Fact,
	) {
		site := a.TermAs[FieldOps[A]]("F")
		ringF := a.TermAs[RingOps[A]]("field_ring(F)")
		ringE := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), E)")
		ringT := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), T)")
		fieldE := a.TermAs[FieldOps[A]]("restrict_field(F, E)")
		fieldT := a.TermAs[FieldOps[A]]("restrict_field(F, T)")
		agree := a.TermAs[Set[A]]("«agree»")
		parts := a.Conjuncts(
			given,
			"E is a subfield",
			"T is a subfield",
			"B is a tower of standard étale extensions of S",
			"B lies in E",
			"σ is a homomorphism from E to T",
			"so is τ",
			"σ and τ agree on S",
			"D is a subring",
			"σ carries B into D",
			"so does τ",
			"φ is a homomorphism from D to the field",
			"σ and τ agree on B after φ",
			"x lies in B")
		fields := a.Have(
			"E and T are fields",
			"field_on(restrict_field(F, E)) ∧ field_on(restrict_field(F, T))",
			By(parts[0], parts[1], field.SubfieldFieldOn.Read(F).At(E), field.SubfieldFieldOn.Read(F).At(T)))
		homs := a.Have(
			"σ and τ are homomorphisms of the fields E and T",
			"ring_homomorphism(field_ring(restrict_field(F, E)), field_ring(restrict_field(F, T)), σ) ∧ "+
				"ring_homomorphism(field_ring(restrict_field(F, E)), field_ring(restrict_field(F, T)), τ)",
			By(parts[4], parts[5], field.RestrictFieldRing.At(site, E), field.RestrictFieldRing.At(site, T)))
		agreeField := a.Have(
			"the members of E on which σ and τ agree are a subfield",
			"subfield(F, «agree»)",
			By(
				parts[0],
				fields,
				homs,
				ring_homomorphism.FieldMapEqualizerSubfield.At(fieldE, fieldT, σ, τ),
				field.SubfieldTrans.At(site, E, agree)))
		agreeLaws := a.Conjuncts(
			a.Unfolded(agreeField, field.SubfieldDef),
			"they lie in F",
			"they hold zero",
			"they hold one",
			"they are closed under sums",
			"they are closed under negatives",
			"they are closed under products",
			"they are closed under inverses")
		agreeRing := a.Have(
			"so they are a commutative ring",
			"subring(field_ring(F), «agree») ∧ comm_ring_on(restrict_ring(field_ring(F), «agree»))",
			By(
				agreeField,
				field.SubfieldSubring.Read(F).At(agree),
				field.RingOn.Read(F),
				comm_ring.SubringRingOn))
		tower := a.Conjuncts(
			a.Unfolded(parts[2], StandardEtaleTowerDef),
			"S is a subring",
			"a finite chain of standard étale extensions joins S to B")
		n, _, chain := a.Unpack2As[Nat, Fun[Nat, Set[A]]](tower[1], "n", "C")
		links := a.Conjuncts(
			chain,
			"the chain starts at S",
			"it ends at B",
			"each ring of the chain is a standard étale extension of the one before it")
		descent := a.Have(
			"a ring of the chain lies in every later one up to the last",
			"∀j:num. ∀i:num. i + j = n ⇒ C(i) ⊆ C(n)",
			Derive(func(b *Argument) {
				b.Induct("j")
				b.Base(
					"the last ring lies in itself",
					func(c *Argument) {
						i := c.FixAs[Nat]("i")
						last := c.Have(
							"the ring is the last one",
							"i = n",
							ByArith(c.Assume()))
						c.Show(
							"and lies in itself",
							By(last, set_order.SubsetRefl.At(c.TermAs[Set[A]]("C(i)"))))
						_ = i
					})
				b.Step(
					"the ring before lies in the next, which lies in the last",
					func(c *Argument, later Fact) {
						i := c.FixAs[Nat]("i")
						sum := c.Assume()
						inChain := c.Have(
							"the ring at i is not the last",
							"i < n ∧ (i + 1) + j = n",
							ByArith(sum))
						c.Show(
							"C(i) lies in C(i + 1), which lies in C(n)",
							By(
								inChain,
								later.At(c.TermAs[Nat]("i + 1")),
								links[2].At(i),
								At(
									Read(StandardEtaleExtensionSubring, F),
									c.TermAs[Set[A]]("C(i)"),
									c.TermAs[Set[A]]("C(i + 1)")),
								set_order.SubsetTrans.At(
									c.TermAs[Set[A]]("C(i)"),
									c.TermAs[Set[A]]("C(i + 1)"),
									c.TermAs[Set[A]]("C(n)"))))
					})
			}))
		inside := a.Have(
			"every ring of the chain lies in B, the last",
			"∀i:num. i ≤ n ⇒ C(i) ⊆ B",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				bound := b.Assume()
				gap := b.TermAs[Nat]("n - i")
				sum := b.Have(
					"the gap from i to n",
					"i + (n - i) = n",
					ByArith(bound))
				b.Show(
					"C(i) lies in C(n), which is B",
					By(Normalized, links[1], sum, descent.At(gap, i)))
			}))
		climb := a.Have(
			"σ and τ agree on every ring of the chain",
			"∀i:num. i ≤ n ⇒ C(i) ⊆ «agree»",
			Derive(func(b *Argument) {
				b.Induct("i")
				b.Base(
					"the chain starts at S, inside B, where they agree",
					func(c *Argument) {
						start := c.Assume()
						c.Show(
							"S lies in E and σ and τ agree on it",
							BySets(start, links[0], parts[6], parts[3], inside.At(c.TermAs[Nat]("0"))))
					})
				b.Step(
					"the next ring adjoins a simple root, whose two images φ does not separate",
					func(c *Argument, earlier Fact) {
						i := c.TermAs[Nat]("i")
						bound := c.Assume()
						below := c.Have(
							"the step lies inside the chain",
							"i < n ∧ i ≤ n ∧ i + 1 ≤ n",
							ByArith(bound))
						agreeBefore := c.Have(
							"σ and τ agree on C(i)",
							"C(i) ⊆ «agree»",
							By(below, earlier))
						step := c.Have(
							"C(i + 1) is a standard étale extension of C(i)",
							"standard_etale_extension(F, C(i), C(i + 1))",
							By(below, links[2].At(i)))
						extension := c.Conjuncts(
							c.Unfolded(step, StandardEtaleExtensionDef),
							"C(i) is a subring",
							"C(i + 1) adjoins a root of a monic polynomial over C(i) and inverts an element")
						θ, p, β, datum := c.Unpack3As[A, Fun[Nat, A], A](extension[1], "θ", "p", "β")
						facts := c.Conjuncts(
							datum,
							"θ lies in F",
							"p has its coefficients in C(i)",
							"p is monic",
							"θ is a root of p",
							"β lies in C(i) with θ adjoined",
							"β is not zero",
							"C(i + 1) is C(i) with θ adjoined and β inverted",
							"the derivative of p at θ is a unit of C(i + 1)")
						base := c.TermAs[Set[A]]("C(i)")
						adjoinedRing := c.TermAs[Set[A]]("polynomial_image(field_ring(F), C(i), θ)")
						adjoined := c.Conjuncts(
							GroupPremises(
								extension[0],
								algebraic_element.PolynomialImageSubring.Read(F).At(base, c.MemberOf[on.F](θ, facts[0]))),
							"C(i) with θ adjoined is a subring",
							"it holds C(i)",
							"it holds θ")
						away := c.Conjuncts(
							GroupPremises(
								field.RingOn.Read(F),
								adjoined[0],
								facts[4],
								ring_away.RingAwaySubring.At(ringF, adjoinedRing, β)),
							"C(i) with θ adjoined lies in it with β inverted",
							"which is a subring",
							"and holds every inverse of β")
						next := c.Have(
							"C(i) and θ lie in C(i + 1), which lies in B and in E",
							"C(i) ⊆ C(i + 1) ∧ θ ∈ C(i + 1) ∧ C(i + 1) ⊆ B ∧ C(i + 1) ⊆ E",
							BySets(
								adjoined[1],
								adjoined[2],
								away[0],
								facts[6],
								below,
								inside.At(c.TermAs[Nat]("i + 1")),
								parts[3]))
						_, inverse := c.ObtainAs[A](
							"an inverse of the derivative of p at θ in C(i + 1)",
							"∃w:A. w ∈ C(i + 1) ∧ polynomial_eval(polynomial_derivative(p), θ) * w = F.one",
							By(facts[7], ring_ideal.RingUnitDef))
						coefficients := c.Conjuncts(
							c.Unfolded(facts[1], polynomial.PolynomialOverDef),
							"p has finitely many nonzero coefficients",
							"each coefficient lies in C(i)")
						mapped := c.Have(
							"σ carries C(i) into D, and σ and τ agree on the coefficients of p",
							"(∀x:A. x ∈ C(i) ⇒ σ(x) ∈ D) ∧ (∀j:num. σ(p(j)) = τ(p(j)))",
							BySets(coefficients[1], next, parts[8], agreeBefore))
						overD := c.Have(
							"the polynomial σ carries p to has its coefficients in D",
							"polynomial_over(D, λj:num. σ(p(j)))",
							By(
								facts[1],
								mapped,
								Read(ring_homomorphism.MapZero, parts[4]),
								polynomial.PolynomialOverMap.At(σ, c.TermAs[A]("F.zero"), c.TermAs[A]("F.zero"), base, D, p)))
						members := c.Have(
							"C(i) lies in E, and θ and w lie in B and in E",
							"C(i) ⊆ E ∧ θ ∈ B ∧ θ ∈ E ∧ w ∈ B ∧ w ∈ E",
							BySets(next, inverse))
						monic := c.Have(
							"it is monic",
							"polynomial_monic(λj:num. σ(p(j)))",
							By(
								fields,
								homs,
								members,
								field.RestrictFieldDef.At(site, E),
								facts[1],
								facts[2],
								algebraic_element.FieldEmbeddingMonic.At(fieldE, fieldT, σ, base, p)))
						carried := c.Have(
							"τ carries p to the same polynomial",
							"(λj:num. σ(p(j))) = (λj:num. τ(p(j)))",
							By(mapped))
						inE := c.Have(
							"so p has its coefficients in E",
							"polynomial_over(E, p)",
							By(members, facts[1], polynomial.PolynomialOverMono.At(c.TermAs[A]("F.zero"), base, E, p)))
						rootσ := c.Have(
							"σ(θ) is a root of the carried polynomial",
							"polynomial_eval(λj:num. σ(p(j)), σ(θ)) = F.zero",
							By(
								facts[3],
								inE,
								members,
								Read(ring_homomorphism.MapZero, parts[4]),
								polynomial_evaluation.EvalAlongHomomorphism.At(ringE, ringT, σ, p, θ)))
						rootτ := c.Have(
							"so is τ(θ)",
							"polynomial_eval(λj:num. σ(p(j)), τ(θ)) = F.zero",
							By(
								facts[3],
								inE,
								members,
								carried,
								Read(ring_homomorphism.MapZero, parts[5]),
								polynomial_evaluation.EvalAlongHomomorphism.At(ringE, ringT, τ, p, θ)))
						derivativeOver := c.Have(
							"the derivative of p has its coefficients in E",
							"polynomial_over(E, polynomial_derivative(p))",
							By(
								parts[0],
								inE,
								field.RingOn.Read(F),
								field.SubfieldSubring.Read(F).At(E),
								polynomial.DerivativeOver.At(ringF, E, p)))
						derivativeValue := c.Have(
							"σ carries the derivative of p at θ to the derivative of the carried polynomial at σ(θ)",
							"σ(polynomial_eval(polynomial_derivative(p), θ)) = "+
								"polynomial_eval(polynomial_derivative(λj:num. σ(p(j))), σ(θ))",
							By(
								parts[4],
								derivativeOver,
								inE,
								members,
								polynomial_evaluation.EvalAlongHomomorphism.At(
									ringE,
									ringT,
									σ,
									c.TermAs[Fun[Nat, A]]("polynomial_derivative(p)"),
									θ),
								polynomial_evaluation.CoefficientMapDerivative.At(ringE, ringT, σ, p)))
						unitMember := c.Have(
							"the derivative of p at θ, a unit of C(i + 1), lies in it",
							"polynomial_eval(polynomial_derivative(p), θ) ∈ C(i + 1)",
							By(facts[7], ring_ideal.RingUnitDef))
						unitIn := c.Have(
							"so it lies in E",
							"polynomial_eval(polynomial_derivative(p), θ) ∈ E",
							BySets(unitMember, next))
						derivative := c.Have(
							"so that derivative is a unit, σ(w) its inverse",
							"polynomial_eval(polynomial_derivative(λj:num. σ(p(j))), σ(θ)) * σ(w) = F.one",
							By(
								inverse,
								unitIn,
								members,
								derivativeValue,
								At(
									Read(ring_homomorphism.MapMul, parts[4]),
									c.TermAs[A]("polynomial_eval(polynomial_derivative(p), θ)"),
									c.TermAs[A]("w")),
								Read(ring_homomorphism.MapOne, parts[4])))
						inD := c.Have(
							"the images of θ and w lie in D",
							"σ(θ) ∈ D ∧ τ(θ) ∈ D ∧ σ(w) ∈ D",
							BySets(next, members, parts[8], parts[9]))
						nonzero := c.Have(
							"a monic polynomial is not zero",
							"(λj:num. σ(p(j))) ≠ vec_zero(F.zero)",
							By(monic, field.OneNotZeroOn.Read(F), polynomial.PolynomialMonicDef, vec_space.VecZeroDef))
						nontrivial := c.Have(
							"the field is not the zero ring",
							"field_ring(F).one ≠ field_ring(F).zero",
							By(field.OneNotZeroOn.Read(F)))
						same := c.Have(
							"φ does not separate the two images of θ, so they are equal",
							"σ(θ) = τ(θ)",
							Derive(func(d *Argument) {
								distinct := d.SupposeNot()
								d.Show(
									"distinct simple roots would have distinct values under φ",
									By(
										F,
										distinct,
										nontrivial,
										members,
										parts[11].At(θ),
										parts[10],
										parts[7],
										overD,
										nonzero,
										inD,
										rootσ,
										rootτ,
										derivative,
										integral_element.HomomorphismSeparatesSimpleRoots.At(
											site,
											ringF,
											D,
											φ,
											d.TermAs[Fun[Nat, A]]("λj:num. σ(p(j))"),
											d.TermAs[A]("σ(θ)"),
											d.TermAs[A]("τ(θ)"),
											d.TermAs[A]("σ(w)"))))
							}))
						agreeAtθ := c.Have(
							"so σ and τ agree at θ, a member of E",
							"θ ∈ «agree»",
							BySets(members, same))
						adjoinedAgree := c.Have(
							"σ and τ agree on C(i) with θ adjoined",
							"polynomial_image(field_ring(F), C(i), θ) ⊆ «agree»",
							By(
								agreeRing,
								agreeBefore,
								agreeAtθ,
								algebraic_element.PolynomialImageLeast.Read(F).At(base, agree, θ)))
						agreeAtβ := c.Have(
							"σ and τ agree at β",
							"β ∈ «agree»",
							BySets(adjoinedAgree, facts[4]))
						βIn := c.Have(
							"β lies in F",
							"β ∈ F.carrier",
							BySets(agreeAtβ, agreeLaws[0]))
						inverted := c.Have(
							"its inverse lies where σ and τ agree, a subfield",
							"F.inv(β) ∈ «agree»",
							By(agreeAtβ, agreeLaws[6].At(β)))
						c.Show(
							"so they agree on C(i + 1), that ring with β inverted",
							By(
								facts[6],
								agreeRing,
								adjoinedAgree,
								βIn,
								facts[5],
								inverted,
								nat_arith.Add1.At(i),
								At(Read(ring_away.RingAwayLeast, F), adjoinedRing, agree, β)))
					})
			}))
		a.Show(
			"B is the last ring of the chain, where they agree",
			BySets(parts[12], climb.At(n), links[1], nat_order.LessEqRefl.At(n)))
	}),
})}

// StandardEtaleTowerRationalRigid — two homomorphisms between subfields that fix the base of a standard étale tower, carry the tower into a subring D, and pull a rational ideal N of D back to one set of members of the tower agree on the tower: a residue map φ of D modulo N, the identity on the constants k, sends both images of a member y to the constant c that σ(y) is congruent to, since y − c lies in the common preimage; and the tower is rigid under homomorphisms that agree after φ.
var StandardEtaleTowerRationalRigid = standardEtaleTowerRationalRigidThm{family.Add(registry.ProofEntry{
	Name: "StandardEtaleTowerRationalRigid",
	Key:  "prop_9fb4a9e11953a905",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀k S B E T D N:set(A). ∀σ τ:(A → A). ∀x:A.",
		Hypotheses: []string{
			"subfield(F, k)",
			"subfield(F, E)",
			"subfield(F, T)",
			"standard_etale_tower(F, S, B)",
			"k ⊆ S",
			"B ⊆ E",
			"ring_homomorphism(restrict_ring(field_ring(F), E), restrict_ring(field_ring(F), T), σ)",
			"ring_homomorphism(restrict_ring(field_ring(F), E), restrict_ring(field_ring(F), T), τ)",
			"∀y:A. y ∈ S ⇒ σ(y) = y ∧ τ(y) = y",
			"subring(field_ring(F), D)",
			"image(σ, B) ⊆ D",
			"image(τ, B) ⊆ D",
			"rational_ideal(field_ring(F), k, D, N)",
			"{y:A | y ∈ B ∧ σ(y) ∈ N} = {y:A | y ∈ B ∧ τ(y) ∈ N}",
			"x ∈ B",
		},
		Conclusion: "σ(x) = τ(x)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		k, S, B, E, T, D, N *Expr[Set[A]],
		σ, τ *Arrow[A, A],
		x *Expr[A],
		given Fact,
	) {
		ringF := a.TermAs[RingOps[A]]("field_ring(F)")
		inverse := a.TermAs[Fun[A, A]]("F.inv")
		parts := a.Conjuncts(
			given,
			"k is a subfield",
			"E is a subfield",
			"T is a subfield",
			"B is a tower of standard étale extensions of S",
			"S holds the constants",
			"B lies in E",
			"σ is a homomorphism from E to T",
			"so is τ",
			"both fix S",
			"D is a subring",
			"σ carries B into D",
			"so does τ",
			"N is a rational ideal of D",
			"σ and τ pull N back to one set of members of B",
			"x lies in B")
		tower := a.Have(
			"B is a subring holding S",
			"S ⊆ B ∧ subring(field_ring(F), B)",
			By(parts[3], StandardEtaleTowerSubring.Read(F).At(S, B)))
		constants := a.Have(
			"the constants lie in B, in E, and in D, where σ carries them",
			"k ⊆ B ∧ k ⊆ E ∧ k ⊆ D",
			BySets(parts[8], parts[4], parts[10], parts[5], tower))
		ringSubfield := a.Have(
			"the constants are a field under the operations of F",
			"ring_subfield(field_ring(F), F.inv, k)",
			By(
				parts[0],
				field.SubfieldRingSubfield.Read(F).At(k, D),
				At(field.RingSubfieldRestrict.Inst[A](), ringF, D, inverse, k)))
		φ, residue := a.ObtainAs[Fun[A, A]](
			"D has a residue map modulo N onto the constants, the identity on them",
			"∃φ:(A → A). "+
				"    ring_homomorphism(restrict_ring(field_ring(F), D), restrict_ring(field_ring(F), k), φ) ∧ "+
				"    (∀c:A. c ∈ k ⇒ φ(c) = c) ∧ "+
				"    N = ring_kernel(field_ring(F).zero, D, φ)",
			By(
				field.RingOn.Read(F),
				ringSubfield,
				parts[9],
				constants,
				parts[12],
				At(quotient_ring.FieldResiduesHomomorphism.Inst[A](), ringF, k, inverse, D, N)),
			Named("φ"))
		residues := a.Conjuncts(
			residue,
			"φ is a homomorphism from D onto the constants",
			"it fixes them",
			"its kernel is N")
		intoField := a.Have(
			"φ is a homomorphism from D into F",
			"ring_homomorphism(restrict_ring(field_ring(F), D), field_ring(F), φ)",
			By(
				field.RingOn.Read(F),
				residues[0],
				parts[0],
				At(field.SubfieldSubset.Inst[A](), a.TermAs[FieldOps[A]]("F"), k),
				At(
					ring_homomorphism.RingHomExtendTarget.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), D)"),
					ringF,
					φ,
					k)))
		after := a.Have(
			"σ and τ agree on B after φ",
			"∀y:A. y ∈ B ⇒ φ(σ(y)) = φ(τ(y))",
			Derive(func(b *Argument) {
				y := b.FixAs[A]("y")
				inB := b.Assume()
				images := b.Have(
					"σ(y) and τ(y) lie in D, and y in E",
					"σ(y) ∈ D ∧ τ(y) ∈ D ∧ y ∈ E",
					BySets(inB, parts[5], parts[10], parts[11]))
				c, congruent := b.ObtainAs[A](
					"σ(y) is congruent modulo N to a constant c",
					"∃c:A. c ∈ k ∧ σ(y) + -c ∈ N",
					By(parts[12], images, At(quotient_ring.RationalIdealDef.Inst[A](), ringF, k, D, N)),
					Named("c"))
				fixed := b.Have(
					"c lies in B, E and D, and σ and τ fix it",
					"c ∈ B ∧ c ∈ E ∧ c ∈ D ∧ σ(c) = c ∧ τ(c) = c",
					BySets(congruent, constants, parts[4], parts[8].At(c)))
				negative := b.TermAs[A]("-c")
				inTower := b.Have(
					"so -c and y - c lie in the subring B",
					"-c ∈ B ∧ y + -c ∈ B",
					By(
						tower,
						fixed,
						inB,
						At(comm_ring.SubringNeg.Inst[A](), ringF, B, c),
						At(comm_ring.SubringAdd.Inst[A](), ringF, B, y, negative)))
				inE := b.Have(
					"and in E",
					"-c ∈ E ∧ y + -c ∈ E",
					BySets(inTower, parts[5]))
				shifted := b.Have(
					"σ and τ take y - c to their images of y minus c",
					"σ(y + -c) = σ(y) + -c ∧ τ(y + -c) = τ(y) + -c",
					By(
						Normalized,
						inE,
						fixed,
						images,
						At(ring_homomorphism.MapAdd.Read(parts[6]), y, negative),
						At(ring_homomorphism.MapNeg.Read(parts[6]), c),
						At(ring_homomorphism.MapAdd.Read(parts[7]), y, negative),
						At(ring_homomorphism.MapNeg.Read(parts[7]), c)))
				pulled := b.Have(
					"y - c lies in the preimage of N under σ, which is the one under τ",
					"τ(y) + -c ∈ N",
					BySets(shifted, inTower, congruent, parts[13]))
				killed := b.Have(
					"φ kills both differences, which lie in its kernel N",
					"φ(σ(y) + -c) = F.zero ∧ φ(τ(y) + -c) = F.zero",
					BySets(Normalized, pulled, congruent, residues[2], ring_homomorphism.RingKernelDef))
				residuesOf := b.Have(
					"so φ sends σ(y) and τ(y) to c",
					"φ(σ(y)) + -c = F.zero ∧ φ(τ(y)) + -c = F.zero",
					By(
						killed,
						fixed,
						images,
						residues[1].At(c),
						congruent,
						parts[9],
						At(ring_homomorphism.MapAdd.Read(intoField), b.TermAs[A]("σ(y)"), negative),
						At(ring_homomorphism.MapAdd.Read(intoField), b.TermAs[A]("τ(y)"), negative),
						At(ring_homomorphism.MapNeg.Read(intoField), c),
						At(comm_ring.SubringNeg.Inst[A](), ringF, D, c)))
				members := b.Have(
					"the residues and c lie in F",
					"φ(σ(y)) ∈ F.carrier ∧ φ(τ(y)) ∈ F.carrier ∧ c ∈ F.carrier",
					BySets(
						Normalized,
						images,
						congruent,
						parts[0],
						At(ring_homomorphism.MapIn.Read(intoField), b.TermAs[A]("σ(y)")),
						At(ring_homomorphism.MapIn.Read(intoField), b.TermAs[A]("τ(y)")),
						At(field.SubfieldSubset.Inst[A](), b.TermAs[FieldOps[A]]("F"), k)))
				b.Show(
					"both residues are c",
					ByArith(F, residuesOf, members))
			}))
		base := a.Have(
			"σ and τ agree on S, fixing it",
			"∀y:A. y ∈ S ⇒ σ(y) = τ(y)",
			By(Normalized, parts[8]))
		a.Show(
			"so they agree on the tower",
			By(
				parts[1],
				parts[2],
				parts[3],
				parts[5],
				parts[6],
				parts[7],
				base,
				parts[9],
				parts[10],
				parts[11],
				intoField,
				after,
				parts[14],
				At(Read(StandardEtaleTowerRigid, F), S, B, E, T, D, σ, τ, φ, x)))
	}),
})}
