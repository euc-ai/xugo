package polynomial_evaluation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	cm "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	mh "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// LiftCoefficientLinear — the coefficient of a polynomial lift is a
// linear functional when the lift sends each scalar to its constant polynomial.
var LiftCoefficientLinear = liftCoefficientLinearThm{family.Add(registry.ProofEntry{
	Name: "LiftCoefficientLinear",
	Key:  "prop_8af06a4d790b981f",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "P", Text: "polynomial_ring(restrict_ring(R,k))"},
			{Name: "source", Text: "restrict_module(regular_module(R),U)"},
			{Name: "target", Text: "restrict_module(regular_module(R),k)"},
			{Name: "q", Text: "λx:A. h(x,i)"},
			{Name: "const", Text: "λc:A. vec_scalar_mul(R.mul,c,basis_vector(R.zero,R.one,0))"},
		},
		Binders: "∀R:ring_ops(A). ∀k U:set(A). ∀h:(A → num → A). ∀i:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"subring(R,k)",
			"k ⊆ U",
			"module_on(restrict_ring(R,k),«source»)",
			"ring_homomorphism(restrict_ring(R,U),«P»,h)",
			"∀c:A. c ∈ k ⇒ h(c)=«const»(c)",
		},
		Conclusion: "module_homomorphism(restrict_ring(R,k),«source»,«target»,«q»)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		k, U *Expr[Set[A]],
		h *Arrow[A, Fun[Nat, A]],
		i *Expr[Nat],
		ring, sub, included, moduleOn, hom, constant Fact,
	) {
		K := a.TermAs[RingOps[A]]("restrict_ring(R,k)")
		B := a.TermAs[RingOps[A]]("restrict_ring(R,U)")
		P := a.TermAs[RingOps[Fun[Nat, A]]]("«P»")
		M := a.TermAs[mr.ModuleOps[A, A]]("«source»")
		N := a.TermAs[mr.ModuleOps[A, A]]("«target»")
		q := a.TermAs[Fun[A, A]]("«q»")
		kr := a.Have(
			"the scalar ring is commutative",
			"comm_ring_on(restrict_ring(R,k))",
			By(ring, sub, cr.SubringRingOn.At(R, k)))
		target := a.Have(
			"the target is the regular scalar module",
			"module_on(restrict_ring(R,k),«target»)",
			By(kr, module.RegularModuleOn.At(K), mr.RegularModuleRestrict.At(R, k)))
		ops := a.Have(
			"the two modules use the ambient addition and multiplication",
			"«source».carrier=U ∧ "+
				"«target».carrier=k ∧ "+
				"«source».add=R.add ∧ "+
				"«target».add=R.add ∧ "+
				"«source».smul=R.mul ∧ "+
				"«target».smul=R.mul ∧ "+
				"restrict_ring(R,U).carrier=U ∧ "+
				"restrict_ring(R,k).carrier=k ∧ "+
				"restrict_ring(R,U).mul=R.mul ∧ "+
				"restrict_ring(R,U).add=R.add ∧ "+
				"restrict_ring(R,k).add=R.add ∧ "+
				"restrict_ring(R,k).mul=R.mul ∧ "+
				"restrict_ring(R,k).one=R.one ∧ "+
				"restrict_ring(R,k).zero=R.zero",
			Simp(Fwd(mr.RestrictModuleDef), Fwd(mr.RegularModuleDef), Fwd(mr.RestrictRingDef)),
			Basic())
		polys := a.Have(
			"the lift of each source element is a polynomial over the scalar ring",
			"∀x:A. x ∈ U ⇒ polynomial_over(R.zero,k,h(x))",
			a.ForEach(func(x *Expr[A]) Action {
				return BySets(ops, hom, rh.MapIn.At(B, P, h, x), polynomial.PolynomialRingDef.At(K))
			}))
		members := a.Have(
			"every coefficient belongs to the scalar ring",
			"∀x:A. x ∈ U ⇒ h(x,i) ∈ k",
			a.ForEach(func(x *Expr[A]) Action {
				return By(polys.At(x), polynomial.PolynomialOverDef.At(a.TermAs[A]("R.zero"), k, h.Apply(x)))
			}))
		adds := a.Have(
			"the coefficients of a sum are its pointwise sums",
			"∀x y:A. x ∈ U ∧ y ∈ U ⇒ h(R.add(x,y),i)=R.add(h(x,i),h(y,i))",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				xy := b.Assume()
				sum := b.Have(
					"the lift adds the two polynomials",
					"h(R.add(x,y))=vec_add(R.add,h(x),h(y))",
					By(ops, xy, hom, rh.MapAdd.At(B, P, h, x, y), polynomial.PolynomialRingDef.At(K)))
				b.Show(
					"read the equality at i",
					By(sum, vec_space.VecAddDef.At(b.TermAs[Op[A]]("R.add"), h.Apply(x), h.Apply(y), i)))
			}))
		scale := a.Have(
			"multiplication by a scalar multiplies each coefficient",
			"∀c x:A. c ∈ k ∧ x ∈ U ⇒ h(R.mul(c,x),i)=R.mul(c,h(x,i))",
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				x := b.FixAs[A]("x")
				cx := b.Assume()
				placed := b.Have(
					"the scalar and the source element belong to the source ring",
					"c ∈ restrict_ring(R,U).carrier ∧ x ∈ restrict_ring(R,U).carrier",
					BySets(included, ops, cx))
				comm := b.Have(
					"commute the scalar and the source element",
					"R.mul(c,x)=R.mul(x,c)",
					By(
						ops,
						placed,
						rh.Source.Read(hom),
						cm.CommOn.Read(cr.MulMonoidOn.Read(rh.Source.Read(hom))).AsFact().At(c, x)))
				product := b.Have(
					"the lifted product is a polynomial times the constant polynomial",
					"h(R.mul(c,x))=polynomial_mul(R.add,R.zero,R.mul,h(x),«const»(c))",
					By(
						ops,
						comm,
						hom,
						constant.At(c),
						cx,
						placed,
						rh.MapMul.At(B, P, h, x, c),
						polynomial.PolynomialRingDef.At(K)))
				coeff := b.Have(
					"a constant polynomial acts by scalar multiplication",
					"polynomial_mul(R.add,R.zero,R.mul,h(x),«const»(c))=vec_scalar_mul(R.mul,c,h(x))",
					By(ops, kr, cx, polys.At(x), At(polynomial.PolynomialMulConstant, K, c, h.Apply(x))))
				b.Show(
					"read the scaled coefficient at i",
					By(product, coeff, vec_space.VecScalarMulDef.At(b.TermAs[Op[A]]("R.mul"), c, h.Apply(x), i)))
			}))
		a.Show(
			"these are the module homomorphism laws for the coefficient",
			By(ops, moduleOn, target, members, adds, scale, mh.ModuleHomomorphismDef.At(K, M, N, q)))
	}),
})}
