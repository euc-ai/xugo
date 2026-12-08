// A difference read back through a one-to-one map: when the image of x
// under a one-to-one homomorphism j is the image of u − v under a
// homomorphism e, and e carries u and v to the images of s and t, x is
// s − t; when e kills v, x is the vector s whose image e(u) is, and when e
// kills u, the vector whose image e(v) is is −x.

package module_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// HomDifferenceThroughInjective — if j is one-to-one, j(x) = e(u − v),
// e(u) = j(s) and e(v) = j(t), then x = s − t.
var HomDifferenceThroughInjective = homDifferenceThroughInjectiveThm{family.Add(registry.ProofEntry{
	Name: "HomDifferenceThroughInjective",
	Key:  "prop_c8c267f3d156e286",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀K:module_ops(A, B). " +
			"∀L:module_ops(A, C). " +
			"∀M:module_ops(A, D). " +
			"∀e:(B → D). " +
			"∀j:(C → D). " +
			"∀x:C. " +
			"∀u v:B. " +
			"∀s t:C.",
		Hypotheses: []string{
			"module_homomorphism(R, K, M, e)",
			"module_homomorphism(R, L, M, j)",
			"injective_on(L.carrier, j)",
			"x ∈ L.carrier",
			"u ∈ K.carrier",
			"v ∈ K.carrier",
			"s ∈ L.carrier",
			"t ∈ L.carrier",
			"j(x) = e(K.add(u, K.neg(v)))",
			"e(u) = j(s)",
			"e(v) = j(t)",
		},
		Conclusion: "x = L.add(s, L.neg(t))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			K *Expr[ModuleOps[A, B]],
			L *Expr[ModuleOps[A, C]],
			M *Expr[ModuleOps[A, D]],
			e *Arrow[B, D],
			j *Arrow[C, D],
			x *Expr[C],
			u, v *Expr[B],
			s, t *Expr[C],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"e is linear",
				"j is linear",
				"j is one-to-one",
				"x is a vector of L",
				"u is a vector of K",
				"v is a vector of K",
				"s is a vector of L",
				"t is a vector of L",
				"j(x) is the image of u − v",
				"e(u) is the image of s",
				"e(v) is the image of t")
			top := a.Conjuncts(
				GroupPremises(h[0], h[4], h[5], HomSub.At(R, K, M, e, u, v)),
				"u − v is a vector of K",
				"e carries u − v to e(u) − e(v)")
			bottom := a.Conjuncts(
				GroupPremises(h[1], h[6], h[7], HomSub.At(R, L, M, j, s, t)),
				"s − t is a vector of L",
				"j carries s − t to j(s) − j(t)")
			image := a.Have(
				"x and s − t have one image under j",
				"j(x) = j(L.add(s, L.neg(t)))",
				By(h[8], h[9], h[10], top[1], bottom[1]))
			a.Show(
				"j is one-to-one",
				By(h[2], h[3], bottom[0], image, functions.InjectiveOnDef.At(a.TermAs[Set[C]]("L.carrier"), j)))
		}),
})}

// HomDifferenceThroughInjectiveRight — if j is one-to-one, j(x) = e(u − v),
// e(u) = j(s) and e kills v, then x = s.
var HomDifferenceThroughInjectiveRight = homDifferenceThroughInjectiveRightThm{family.Add(registry.ProofEntry{
	Name: "HomDifferenceThroughInjectiveRight",
	Key:  "prop_795bcee5abe3de3c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀K:module_ops(A, B). " +
			"∀L:module_ops(A, C). " +
			"∀M:module_ops(A, D). " +
			"∀e:(B → D). " +
			"∀j:(C → D). " +
			"∀x:C. " +
			"∀u v:B. " +
			"∀s:C.",
		Hypotheses: []string{
			"module_homomorphism(R, K, M, e)",
			"module_homomorphism(R, L, M, j)",
			"injective_on(L.carrier, j)",
			"x ∈ L.carrier",
			"u ∈ K.carrier",
			"v ∈ K.carrier",
			"s ∈ L.carrier",
			"j(x) = e(K.add(u, K.neg(v)))",
			"e(u) = j(s)",
			"e(v) = M.zero",
		},
		Conclusion: "x = s",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			K *Expr[ModuleOps[A, B]],
			L *Expr[ModuleOps[A, C]],
			M *Expr[ModuleOps[A, D]],
			e *Arrow[B, D],
			j *Arrow[C, D],
			x *Expr[C],
			u, v *Expr[B],
			s *Expr[C],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"e is linear",
				"j is linear",
				"j is one-to-one",
				"x is a vector of L",
				"u is a vector of K",
				"v is a vector of K",
				"s is a vector of L",
				"j(x) is the image of u − v",
				"e(u) is the image of s",
				"e kills v")
			top := a.Conjuncts(
				GroupPremises(h[0], h[4], h[5], HomSub.At(R, K, M, e, u, v)),
				"u − v is a vector of K",
				"e carries u − v to e(u) − e(v)")
			additive := module.AddGroupOn.Read(HomTarget.Read(h[1]))
			js := a.TermAs[D]("j(s)")
			image := a.Have(
				"j(s) is a vector of M",
				"j(s) ∈ M.carrier",
				By(h[6], HomIn.Read(h[1]).AsFact().At(s)))
			same := a.Have(
				"x and s have one image under j",
				"j(x) = j(s)",
				By(
					h[7],
					h[8],
					h[9],
					top[1],
					image,
					group.InvOneOn.Read(additive).AsFact(),
					group.RightIdentityOn.Read(additive).AsFact().At(js),
					module_record.ModuleAdditiveGroupFields.At(M)))
			a.Show(
				"j is one-to-one",
				By(h[2], h[3], h[6], same, functions.InjectiveOnDef.At(a.TermAs[Set[C]]("L.carrier"), j)))
		}),
})}

// HomDifferenceThroughInjectiveLeft — if j is one-to-one, j(x) = e(u − v),
// e kills u and e(v) = j(t), then t = −x.
var HomDifferenceThroughInjectiveLeft = homDifferenceThroughInjectiveLeftThm{family.Add(registry.ProofEntry{
	Name: "HomDifferenceThroughInjectiveLeft",
	Key:  "prop_9c1d1eae18d89486",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀K:module_ops(A, B). " +
			"∀L:module_ops(A, C). " +
			"∀M:module_ops(A, D). " +
			"∀e:(B → D). " +
			"∀j:(C → D). " +
			"∀x:C. " +
			"∀u v:B. " +
			"∀t:C.",
		Hypotheses: []string{
			"module_homomorphism(R, K, M, e)",
			"module_homomorphism(R, L, M, j)",
			"injective_on(L.carrier, j)",
			"x ∈ L.carrier",
			"u ∈ K.carrier",
			"v ∈ K.carrier",
			"t ∈ L.carrier",
			"j(x) = e(K.add(u, K.neg(v)))",
			"e(u) = M.zero",
			"e(v) = j(t)",
		},
		Conclusion: "t = L.neg(x)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			K *Expr[ModuleOps[A, B]],
			L *Expr[ModuleOps[A, C]],
			M *Expr[ModuleOps[A, D]],
			e *Arrow[B, D],
			j *Arrow[C, D],
			x *Expr[C],
			u, v *Expr[B],
			t *Expr[C],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"e is linear",
				"j is linear",
				"j is one-to-one",
				"x is a vector of L",
				"u is a vector of K",
				"v is a vector of K",
				"t is a vector of L",
				"j(x) is the image of u − v",
				"e kills u",
				"e(v) is the image of t")
			top := a.Conjuncts(
				GroupPremises(h[0], h[4], h[5], HomSub.At(R, K, M, e, u, v)),
				"u − v is a vector of K",
				"e carries u − v to e(u) − e(v)")
			target := module.AddGroupOn.Read(HomTarget.Read(h[1]))
			source := module.AddGroupOn.Read(HomSource.Read(h[1]))
			jt := a.TermAs[D]("j(t)")
			negJt := a.TermAs[D]("M.neg(j(t))")
			image := a.Have(
				"j(t) is a vector of M",
				"j(t) ∈ M.carrier",
				By(h[6], HomIn.Read(h[1]).AsFact().At(t)))
			negative := a.Have(
				"−t is a vector of L",
				"L.neg(t) ∈ L.carrier",
				By(h[6], group.InvIn.Read(source).AsFact().At(t), module_record.ModuleAdditiveGroupFields.At(L)))
			same := a.Have(
				"x and −t have one image under j",
				"j(x) = j(L.neg(t))",
				By(
					h[1],
					h[6],
					h[7],
					h[8],
					h[9],
					top[1],
					image,
					group.InvIn.Read(target).AsFact().At(jt),
					group.LeftIdentityOn.Read(target).AsFact().At(negJt),
					module_record.ModuleAdditiveGroupFields.At(M),
					HomNeg.At(R, L, M, j, t)))
			x0 := a.Have(
				"so x = −t",
				"x = L.neg(t)",
				By(h[2], h[3], negative, same, functions.InjectiveOnDef.At(a.TermAs[Set[C]]("L.carrier"), j)))
			a.Show(
				"negating again gives t",
				By(
					Normalized,
					x0,
					h[6],
					group.InvInvOn.Read(source).AsFact().At(t),
					module_record.ModuleAdditiveGroupFields.At(L)))
		}),
})}
