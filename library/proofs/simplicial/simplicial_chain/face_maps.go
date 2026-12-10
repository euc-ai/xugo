// face_maps.go — the face sum and the boundary read at face maps of any
// kind, with no simplicial set around them: the face sum of a point is a
// chain on any set holding its faces, and the boundary, the face sum
// extended linearly, is a homomorphism of the chains on all points.

package simplicial_chain

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FaceSumWithin — the alternating sum of the faces of x is a chain on any
// set holding those faces: each term is the generator at a face scaled by a
// sign of the ring, and the chains on the set are closed under finite sums.
var FaceSumWithin = faceSumWithinThm{family.Add(registry.ProofEntry{
	Name: "FaceSumWithin",
	Key:  "prop_32da9fa99ade9770",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:(num → num → D → D). ∀P:set(D). ∀n:num. ∀x:D.",
		Hypotheses: []string{
			"∀i:num. i ≤ n ⇒ d(n, i, x) ∈ P",
		},
		Conclusion: "face_sum(R.add, R.zero, R.one, R.neg, R.mul, d, n, x) ∈ " +
			"finite_supp(R.zero, R.carrier, P)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Fun3[Nat, Nat, D, D]],
		P *Expr[Set[D]],
		n *Expr[Nat],
		x *Expr[D],
		faces Fact,
	) {
		chains := a.Have(
			"the chains on P are a module",
			"module_on(R, free_module_record(R, P))",
			By(free_module.FreeModuleOn.Read(R)))
		terms := a.Have(
			"each term scales the generator at a face of x by a sign",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ≤ n",
				},
				Conclusion: "fun_smul(R.mul, " +
					"    alternating_sign(R.one, R.neg, i), " +
					"    delta_at(R.zero, R.one, d(n, i, x))) ∈ " +
					"finite_supp(R.zero, R.carrier, P)",
			},
			By(
				faces,
				module.SmulIn.Read(chains),
				free_module.DeltaAtIn.Read(R),
				comm_ring.AlternatingSignIn.Read(R)))
		a.Show(
			"so is their sum over the finite segment 0 .. n",
			Simp(Fwd(FaceSumDef)),
			By(
				terms,
				num_segment.Finite,
				module.ModuleSumIn.Read(chains).At(
					a.TermAs[Set[Nat]]("0 .. n"),
					a.TermAs[Fun[Nat, Fun[D, A]]](
						"λi:num. "+
							"    fun_smul(R.mul, alternating_sign(R.one, R.neg, i), delta_at(R.zero, R.one, d(n, i, x)))"))))
	}),
})}

// BoundaryLinear — the boundary of any face maps, extended linearly, is a
// homomorphism of the chains on all points: the face sum of every point is
// a chain.
var BoundaryLinear = boundaryLinearThm{family.Add(registry.ProofEntry{
	Name: "BoundaryLinear",
	Key:  "prop_1ee9d0a01def52bc",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:(num → num → D → D). ∀n:num.",
		Conclusion: "module_homomorphism(R, " +
			"    free_module_record(R, 𝕌⟨A:D⟩), " +
			"    free_module_record(R, 𝕌⟨A:D⟩), " +
			"    simplicial_boundary(R.add, R.zero, R.one, R.neg, R.mul, d, n))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Fun3[Nat, Nat, D, D]],
		n *Expr[Nat],
	) {
		chains := a.Have(
			"all chains form a module",
			"module_on(R, free_module_record(R, 𝕌⟨A:D⟩))",
			By(free_module.FreeModuleOn.Read(R)))
		a.Show(
			"the boundary is the linear extension of the face sum, a chain at every point",
			Simp(Fwd(SimplicialBoundaryDef)),
			By(
				FaceSumWithin.Read(R),
				set_basic.InUniv,
				free_module.FreeLiftHom.Read(chains).At(
					a.TermAs[Set[D]]("𝕌"),
					a.TermAs[Fun2[D, D, A]]("λx:D. face_sum(R.add, R.zero, R.one, R.neg, R.mul, d, n, x)"))))
	}),
})}
