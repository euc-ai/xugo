package polynomial_evaluation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// InverseLineLift — inverse to an isomorphic polynomial evaluation is a ring
// homomorphism sending every base scalar to its constant polynomial.
var InverseLineLift = inverseLineLiftThm{family.Add(registry.ProofEntry{
	Name: "InverseLineLift",
	Key:  "prop_fbd31a203a6920b",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "P", Text: "polynomial_ring(restrict_ring(R,k))"},
			{Name: "atPoint", Text: "λp:(num → A). polynomial_eval(R.add,R.zero,R.mul,R.one,p,t)"},
			{Name: "lift", Text: "inverse_on(«P».carrier,«atPoint»)"},
			{Name: "const", Text: "λc:A. vec_scalar_mul(R.mul,c,basis_vector(R.zero,R.one,0))"},
		},
		Binders: "∀R:ring_ops(A). ∀k U:set(A). ∀t:A.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"subring(R,k)",
			"t ∈ R.carrier",
			"ring_isomorphism(«P»,restrict_ring(R,U),«atPoint»)",
		},
		Conclusion: "ring_homomorphism(restrict_ring(R,U),«P»,«lift») ∧ " +
			"(∀u:A. u ∈ U ⇒ «atPoint»(«lift»(u))=u) ∧ " +
			"(∀c:A. c ∈ k ⇒ «lift»(c)=«const»(c))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		k, U *Expr[Set[A]],
		t *Expr[A],
		ring, sub, tIn, iso Fact,
	) {
		K := a.TermAs[RingOps[A]]("restrict_ring(R,k)")
		B := a.TermAs[RingOps[A]]("restrict_ring(R,U)")
		P := a.TermAs[RingOps[Fun[Nat, A]]]("«P»")
		C := a.TermAs[Set[Fun[Nat, A]]]("«P».carrier")
		eval := a.TermAs[Fun[Fun[Nat, A], A]]("«atPoint»")
		h := a.TermAs[Fun[A, Fun[Nat, A]]]("«lift»")
		constP := a.TermAs[Fun[A, Fun[Nat, A]]]("«const»")
		ops := a.Have(
			"the subrings keep the ambient polynomial operations",
			"restrict_ring(R,k).carrier=k ∧ "+
				"restrict_ring(R,U).carrier=U ∧ "+
				"restrict_ring(R,k).mul=R.mul ∧ "+
				"restrict_ring(R,k).one=R.one ∧ "+
				"restrict_ring(R,k).zero=R.zero",
			Simp(Fwd(mr.RestrictRingDef)),
			Basic())
		bij := a.Have(
			"evaluation maps the polynomial carrier bijectively onto U",
			"injective_on(«P».carrier,«atPoint») ∧ image(«atPoint»,«P».carrier)=U",
			By(iso, ops, rh.RingIsomorphismDef.At(P, B, eval)))
		hom := a.Have(
			"its inverse is a ring homomorphism",
			"ring_homomorphism(restrict_ring(R,U),«P»,«lift»)",
			By(iso, rh.IsomorphismInverse.At(P, B, eval), rh.RingIsomorphismDef.At(B, P, h)))
		right := a.Have(
			"evaluating the lift recovers the source element",
			"∀u:A. u ∈ U ⇒ «atPoint»(«lift»(u))=u",
			a.ForEach(func(u *Expr[A]) Action { return By(bij, functions.InverseOnRight.At(C, eval, u)) }))
		constants := a.Have(
			"lifting a scalar gives exactly its constant polynomial",
			"∀c:A. c ∈ k ⇒ «lift»(c)=«const»(c)",
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				inside := b.Assume()
				p := b.TermAs[Fun[Nat, A]]("«const»(c)")
				maps := b.Have(
					"the constant polynomial belongs to the polynomial ring",
					"«const»(c) ∈ «P».carrier",
					By(
						ops,
						inside,
						ring,
						sub,
						cr.SubringRingOn.At(R, k),
						polynomial.ConstantPolynomialHomomorphism.At(K),
						rh.MapIn.At(K, P, constP, c)))
				value := b.Have(
					"this polynomial evaluates to c at t",
					"«atPoint»(«const»(c))=c",
					BySets(ring, sub, inside, tIn, cr.SubringSubset.At(R, k), At(EvalConstant, R, c, t)))
				b.Show(
					"injectivity singles out the constant lift",
					By(bij, maps, value, functions.InverseOnLeft.At(C, eval, p)))
			}))
		a.Show(
			"the inverse has the required value and constant laws",
			By(hom, right, constants))
	}),
})}
