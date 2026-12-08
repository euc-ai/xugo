// Differences under a homomorphism: the image of a difference is the
// difference of the images, so two vectors with one image differ by a
// vector the map sends to zero.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/registry"
)

// HomSub — the difference of two vectors is a vector, and a homomorphism
// carries it to the difference of their images.
var HomSub = homSubThm{family.Add(registry.ProofEntry{
	Name: "HomSub",
	Key:  "prop_a4054add1e49743f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C). ∀f:(B → C). ∀u v:B.",
		Hypotheses: []string{
			"module_homomorphism(R, M, N, f)",
			"u ∈ M.carrier",
			"v ∈ M.carrier",
		},
		Conclusion: "M.add(u, M.neg(v)) ∈ M.carrier ∧ f(M.add(u, M.neg(v))) = N.add(f(u), N.neg(f(v)))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, C]],
			f *Arrow[B, C],
			u, v *Expr[B],
			linear, uIn, vIn Fact,
		) {
			negative := a.Have(
				"the negative of v is a vector of M",
				"M.neg(v) ∈ M.carrier",
				By(vIn, group.InvIn.Read(module.AddGroupOn.Read(HomSource.Read(linear))).AsFact().At(v)))
			a.Show(
				"M is closed under sums, f is additive and carries the negative of v to the negative of f(v)",
				By(
					Normalized,
					group.MulIn.Read(module.AddGroupOn.Read(HomSource.Read(linear))).AsFact().At(
						u, a.TermAs[B]("M.neg(v)")),
					uIn,
					vIn,
					negative,
					linear,
					HomAdd.Read(linear).AsFact().At(u, a.TermAs[B]("M.neg(v)")),
					HomNeg.At(R, M, N, f, v)))
		}),
})}

// HomSubEqualImages — two vectors with one image under a homomorphism
// differ by a vector the homomorphism sends to zero.
var HomSubEqualImages = homSubEqualImagesThm{family.Add(registry.ProofEntry{
	Name: "HomSubEqualImages",
	Key:  "prop_76331720a4b54fef",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, C). ∀f:(B → C). ∀u v:B.",
		Hypotheses: []string{
			"module_homomorphism(R, M, N, f)",
			"u ∈ M.carrier",
			"v ∈ M.carrier",
			"f(u) = f(v)",
		},
		Conclusion: "f(M.add(u, M.neg(v))) = N.zero",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, C]],
			f *Arrow[B, C],
			u, v *Expr[B],
			linear, uIn, vIn, same Fact,
		) {
			image := a.Have(
				"the image of v is a vector of N",
				"f(v) ∈ N.carrier",
				By(vIn, HomIn.Read(linear).AsFact().At(v)))
			a.Show(
				"the image of the difference is f(v) minus itself",
				By(
					same,
					image,
					At(HomSub, R, M, N, f, u, v),
					linear,
					uIn,
					vIn,
					group.RightInverseOn.Read(module.AddGroupOn.Read(HomTarget.Read(linear))).AsFact().At(
						a.TermAs[C]("f(v)"))))
		}),
})}
