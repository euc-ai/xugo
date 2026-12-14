// codegeneracy_contraction.go — an extra codegeneracy contracts an alternating
// coface complex. Over modules M(k) whose d(k) is the alternating sum of
// cofaces δ(k, i), maps s from M(n + 1) to M(n) and a linear t from M(n + 2) to
// M(n + 1) that split an end coface and commute with the others make every
// cocycle x of degree n + 1 a coboundary. Splitting the first coface,
// t ∘ δ(n + 1, 0) = id and t ∘ δ(n + 1, i + 1) = δ(n, i) ∘ s, x is the coboundary
// of s(x); splitting the last, t ∘ δ(n + 1, n + 2) = id and t ∘ δ(n + 1, i) =
// δ(n, i) ∘ s for i ≤ n + 1, x is the coboundary of (−1)^(n+1)·s(x). Both read
// the vanishing coboundary of x through t.

package cochain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// FirstCodegeneracyPrimitive — over modules M(k) whose d(k) is the alternating
// sum of cofaces δ(k, i), let s carry M(n + 1) into M(n) and the linear t carry
// M(n + 2) to M(n + 1), with t ∘ δ(n + 1, 0) the identity and
// t ∘ δ(n + 1, i + 1) = δ(n, i) ∘ s for i ≤ n + 1. Then a cocycle x of degree
// n + 1 is the coboundary of s(x): t carries the alternating sum of the cofaces
// of x, which vanishes, to x minus the coboundary of s(x)
// (module.AlternatingSumFirstTerm).
var FirstCodegeneracyPrimitive = firstCodegeneracyPrimitiveThm{family.Add(registry.ProofEntry{
	Name: "FirstCodegeneracyPrimitive",
	Key:  "prop_71cb07601448da95",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:(num → module_ops(A, B)). " +
			"∀δ:(num → num → B → B). " +
			"∀d:(num → B → B). " +
			"∀s t:(B → B). " +
			"∀n:num. " +
			"∀x:B.",
		Hypotheses: []string{
			"∀i:num. ∀y:B. i ≤ n + 1 + 1 ∧ y ∈ M(n + 1).carrier ⇒ δ(n + 1, i, y) ∈ M(n + 1 + 1).carrier",
			"∀k:num. ∀y:B. " +
				"    y ∈ M(k).carrier ⇒ " +
				"    d(k, y) = " +
				"    module_sum(M(k + 1).add, " +
				"        M(k + 1).zero, " +
				"        0 .. k + 1, " +
				"        λi:num. M(k + 1).smul(alternating_sign(i), δ(k, i, y)))",
			"∀y:B. y ∈ M(n + 1).carrier ⇒ s(y) ∈ M(n).carrier",
			"module_homomorphism(R, M(n + 1 + 1), M(n + 1), t)",
			"∀y:B. y ∈ M(n + 1).carrier ⇒ t(δ(n + 1, 0, y)) = y",
			"∀i:num. ∀y:B. i ≤ n + 1 ∧ y ∈ M(n + 1).carrier ⇒ t(δ(n + 1, i + 1, y)) = δ(n, i, s(y))",
			"x ∈ M(n + 1).carrier",
			"d(n + 1, x) = M(n + 1 + 1).zero",
		},
		Conclusion: "d(n, s(x)) = x",
		Abbrev: Abbrev{
			{Name: "images", Text: "λj:num. M(n + 1).smul(alternating_sign(j), t(δ(n + 1, j, x)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Arrow[Nat, ModuleOps[A, B]],
		δ *Expr[Fun3[Nat, Nat, B, B]],
		d *Arrow2[Nat, B, B],
		s, t *Arrow[B, B],
		n *Expr[Nat],
		x *Expr[B],
		cofacesIn, differential, sIn, tLinear, splits, commutes, xIn, cocycle Fact,
	) {
		zero := a.TermAs[Nat]("0")
		next, top := a.TermAs[Nat]("n + 1"), a.TermAs[Nat]("n + 1 + 1")
		middle := module_homomorphism.HomTarget.Read(tLinear)
		signs := a.Have(
			"the signs are scalars",
			"∀j:num. alternating_sign(j) ∈ R.carrier",
			By(comm_ring.AlternatingSignIn.Read(module.RingOn.Read(middle))))
		expanded := a.Have(
			"t carries the coboundary of x to the alternating sum of the images of its cofaces",
			"t(d(n + 1, x)) = module_sum(M(n + 1).add, M(n + 1).zero, 0 .. n + 1 + 1, «images»)",
			By(
				xIn,
				differential.At(next, x),
				cofacesIn,
				tLinear,
				signs,
				num_segment.Finite.At(zero, top),
				At(module_homomorphism.HomCombination, R, M.Apply(top), M.Apply(next), t,
					a.TermAs[Set[Nat]]("0 .. n + 1 + 1"),
					a.TermAs[Fun[Nat, A]]("λj:num. alternating_sign(j)"),
					a.TermAs[Fun[Nat, B]]("λj:num. δ(n + 1, j, x)"))))
		images := a.Have(
			"the images of the cofaces lie in M(n + 1)",
			"∀j:num. j ≤ n + 1 + 1 ⇒ t(δ(n + 1, j, x)) ∈ M(n + 1).carrier",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"t maps M(n + 2) into M(n + 1)",
					By(
						b.Assume(),
						xIn,
						cofacesIn.At(j, x),
						module_homomorphism.HomIn.Read(tLinear).AsFact().At(b.TermAs[B]("δ(n + 1, j, x)"))))
			}))
		shifted := a.Have(
			"past the first, the images are the cofaces of s(x)",
			"∀j:num. j ≤ n + 1 ⇒ t(δ(n + 1, j + 1, x)) = δ(n, j, s(x))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"t commutes with the cofaces past the first",
					By(b.Assume(), xIn, commutes.At(j, x)))
			}))
		a.Show(
			"the alternating sum of the images vanishes, its first "+
				"term is x and the rest sum to the coboundary of s(x)",
			By(
				cocycle,
				module_homomorphism.HomZero.Read(tLinear),
				expanded,
				xIn,
				splits.At(x),
				sIn.At(x),
				differential.At(n, s.Apply(x)),
				module.AlternatingSumFirstTerm.Read(middle).AsFact().At(next,
					a.TermAs[Fun[Nat, B]]("λj:num. t(δ(n + 1, j, x))"),
					a.TermAs[Fun[Nat, B]]("λj:num. δ(n, j, s(x))")),
				images,
				shifted))
	}),
})}

// LastCodegeneracyPrimitive — over modules M(k) whose d(k) is the alternating
// sum of cofaces δ(k, i), let s carry M(n + 1) into M(n) and the linear t carry
// M(n + 2) to M(n + 1), with t ∘ δ(n + 1, i) = δ(n, i) ∘ s for i ≤ n + 1 and
// t ∘ δ(n + 1, n + 2) the identity. Then a cocycle x of degree n + 1 is the
// coboundary of (−1)^(n+1)·s(x): t carries the alternating sum of the cofaces of
// x, which vanishes, to the coboundary of s(x) plus (−1)^(n+2)·x.
var LastCodegeneracyPrimitive = lastCodegeneracyPrimitiveThm{family.Add(registry.ProofEntry{
	Name: "LastCodegeneracyPrimitive",
	Key:  "prop_53333336e529c55b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:(num → module_ops(A, B)). " +
			"∀δ:(num → num → B → B). " +
			"∀d:(num → B → B). " +
			"∀s t:(B → B). " +
			"∀n:num. " +
			"∀x:B.",
		Hypotheses: []string{
			"module_homomorphism(R, M(n), M(n + 1), d(n))",
			"∀i:num. ∀y:B. i ≤ n + 1 + 1 ∧ y ∈ M(n + 1).carrier ⇒ δ(n + 1, i, y) ∈ M(n + 1 + 1).carrier",
			"∀k:num. ∀y:B. " +
				"    y ∈ M(k).carrier ⇒ " +
				"    d(k, y) = " +
				"    module_sum(M(k + 1).add, " +
				"        M(k + 1).zero, " +
				"        0 .. k + 1, " +
				"        λi:num. M(k + 1).smul(alternating_sign(i), δ(k, i, y)))",
			"∀y:B. y ∈ M(n + 1).carrier ⇒ s(y) ∈ M(n).carrier",
			"module_homomorphism(R, M(n + 1 + 1), M(n + 1), t)",
			"∀i:num. ∀y:B. i ≤ n + 1 ∧ y ∈ M(n + 1).carrier ⇒ t(δ(n + 1, i, y)) = δ(n, i, s(y))",
			"∀y:B. y ∈ M(n + 1).carrier ⇒ t(δ(n + 1, n + 1 + 1, y)) = y",
			"x ∈ M(n + 1).carrier",
			"d(n + 1, x) = M(n + 1 + 1).zero",
		},
		Conclusion: "«primitive» ∈ M(n).carrier ∧ d(n, «primitive») = x",
		Abbrev: Abbrev{
			{Name: "primitive", Text: "M(n).smul(alternating_sign(n + 1), s(x))"},
			{Name: "images", Text: "λj:num. M(n + 1).smul(alternating_sign(j), t(δ(n + 1, j, x)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Arrow[Nat, ModuleOps[A, B]],
		δ *Expr[Fun3[Nat, Nat, B, B]],
		d *Arrow2[Nat, B, B],
		s, t *Arrow[B, B],
		n *Expr[Nat],
		x *Expr[B],
		dLinear, cofacesIn, differential, sIn, tLinear, commutes, splits, xIn, cocycle Fact,
	) {
		zero := a.TermAs[Nat]("0")
		next, top := a.TermAs[Nat]("n + 1"), a.TermAs[Nat]("n + 1 + 1")
		lower, middle :=
			module_homomorphism.HomSource.Read(dLinear), module_homomorphism.HomTarget.Read(tLinear)
		ring := module.RingOn.Read(middle)
		signs := a.Have(
			"the signs are scalars",
			"∀j:num. alternating_sign(j) ∈ R.carrier",
			By(comm_ring.AlternatingSignIn.Read(ring)))
		images := a.TermAs[Fun[Nat, B]]("«images»")
		expanded := a.Have(
			"t carries the coboundary of x to the alternating sum of the images of its cofaces",
			"t(d(n + 1, x)) = module_sum(M(n + 1).add, M(n + 1).zero, 0 .. n + 1 + 1, «images»)",
			By(
				xIn,
				differential.At(next, x),
				cofacesIn,
				tLinear,
				signs,
				num_segment.Finite.At(zero, top),
				At(module_homomorphism.HomCombination, R, M.Apply(top), M.Apply(next), t,
					a.TermAs[Set[Nat]]("0 .. n + 1 + 1"),
					a.TermAs[Fun[Nat, A]]("λj:num. alternating_sign(j)"),
					a.TermAs[Fun[Nat, B]]("λj:num. δ(n + 1, j, x)"))))
		terms := a.Have(
			"the signed images lie in M(n + 1)",
			"∀j:num. j ≤ n + 1 + 1 ⇒ «images»(j) ∈ M(n + 1).carrier",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				face := b.TermAs[B]("δ(n + 1, j, x)")
				b.Show(
					"a signed image of a coface",
					By(
						bound,
						xIn,
						cofacesIn.At(j, x),
						signs.At(j),
						module_homomorphism.HomIn.Read(tLinear).AsFact().At(face),
						module.SmulIn.Read(middle).AsFact().At(b.TermAs[A]("alternating_sign(j)"), t.Apply(face))))
			}))
		split := a.Have(
			"the last term splits off",
			"module_sum(M(n + 1).add, M(n + 1).zero, 0 .. n + 1 + 1, «images») = "+
				"M(n + 1).add(module_sum(M(n + 1).add, M(n + 1).zero, 0 .. n + 1, «images»), «images»(n + 1 + 1))",
			By(terms, finite_sum.ModuleSumSegmentClauses.Read(module.AddMonoidOn.Read(middle)).At(images)))
		termwise := a.Have(
			"the other terms are the signed cofaces of s(x)",
			"∀j:num. j ∈ 0 .. n + 1 ⇒ «images»(j) = M(n + 1).smul(alternating_sign(j), δ(n, j, s(x)))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inRange := b.Assume()
				b.Show(
					"t commutes with the cofaces below the last",
					By(inRange, num_segment.MembershipFromZero.At(j, next), xIn, commutes.At(j, x)))
			}))
		rest := a.Have(
			"so they sum to the coboundary of s(x)",
			"module_sum(M(n + 1).add, M(n + 1).zero, 0 .. n + 1, «images») = d(n, s(x))",
			By(
				xIn,
				sIn.At(x),
				differential.At(n, s.Apply(x)),
				termwise,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Fun2[B, B, B]]("M(n + 1).add"),
					a.TermAs[B]("M(n + 1).zero"),
					a.TermAs[Set[Nat]]("0 .. n + 1"),
					images,
					a.TermAs[Fun[Nat, B]]("λj:num. M(n + 1).smul(alternating_sign(j), δ(n, j, s(x)))"))))
		relation := a.Have(
			"t of the vanishing coboundary of x is the coboundary of s(x) plus (−1)^(n+2)·x",
			"M(n + 1).add(d(n, s(x)), M(n + 1).smul(alternating_sign(n + 1 + 1), x)) = M(n + 1).zero",
			By(cocycle, module_homomorphism.HomZero.Read(tLinear), expanded, split, rest, xIn, splits.At(x)))
		sign := a.TermAs[A]("alternating_sign(n + 1)")
		boundary := a.Have(
			"the coboundary of s(x) is (−1)^(n+1)·x, the opposite of (−1)^(n+2)·x",
			"d(n, s(x)) = M(n + 1).smul(alternating_sign(n + 1), x)",
			ByChase(
				Depth(0),
				middle,
				relation,
				xIn,
				sIn.At(x),
				dLinear,
				signs,
				comm_ring.AlternatingSignSuc.Read(ring).At(next),
				module.SmulAddRight.Read(middle).AsFact().At(a.TermAs[A]("alternating_sign(n + 1 + 1)"), sign, x),
				module.ZeroSmul.Read(middle).AsFact().At(x)))
		a.Show(
			"(−1)^(n+1)·s(x) is a cochain of degree n, and its coboundary is (−1)^(n+1)·(−1)^(n+1)·x = x",
			SplitConj(
				Case(
					"a scalar multiple of s(x)",
					By(xIn, sIn.At(x), signs, module.SmulIn.Read(lower).AsFact().At(sign, s.Apply(x)))),
				Case(
					"the coboundary of the multiple is the multiple of the coboundary",
					By(
						xIn,
						sIn.At(x),
						signs,
						boundary,
						comm_ring.AlternatingSignSquare.Read(ring).At(next),
						module_homomorphism.HomSmul.Read(dLinear).AsFact().At(sign, s.Apply(x)),
						module.SmulMul.Read(middle).AsFact().At(sign, sign, x),
						module.SmulOne.Read(middle).AsFact().At(x))),
			))
	}),
})}

// FirstCodegeneracyAcyclic — a cochain complex Q whose differential is the
// alternating sum of cofaces δ(k, i) has no cohomology in degree n + 1 once s
// carries Q.terms(n + 1) into Q.terms(n) and a linear t carries degree n + 2 to
// degree n + 1 with t ∘ δ(n + 1, 0) the identity and t ∘ δ(n + 1, i + 1) =
// δ(n, i) ∘ s for i ≤ n + 1: a cocycle u is the coboundary of s(u)
// (FirstCodegeneracyPrimitive on the modules of Q).
var FirstCodegeneracyAcyclic = firstCodegeneracyAcyclicThm{family.Add(registry.ProofEntry{
	Name: "FirstCodegeneracyAcyclic",
	Key:  "prop_9a92398d061c48fe",
	Build: CochainComplex.Law(Statement{
		Binders: "∀δ:(num → num → B → B). ∀s t:(B → B). ∀n:num.",
		Hypotheses: []string{
			"∀i:num. ∀u:B. i ≤ n + 1 + 1 ∧ u ∈ Q.terms(n + 1) ⇒ δ(n + 1, i, u) ∈ Q.terms(n + 1 + 1)",
			"∀k:num. ∀u:B. " +
				"    u ∈ Q.terms(k) ⇒ " +
				"    Q.d(k, u) = " +
				"    module_sum(Q.add, Q.zero, 0 .. k + 1, λi:num. Q.smul(alternating_sign(i), δ(k, i, u)))",
			"∀u:B. u ∈ Q.terms(n + 1) ⇒ s(u) ∈ Q.terms(n)",
			"module_homomorphism(R, complex_module(Q, n + 1 + 1), complex_module(Q, n + 1), t)",
			"∀u:B. u ∈ Q.terms(n + 1) ⇒ t(δ(n + 1, 0, u)) = u",
			"∀i:num. ∀u:B. i ≤ n + 1 ∧ u ∈ Q.terms(n + 1) ⇒ t(δ(n + 1, i + 1, u)) = δ(n, i, s(u))",
		},
		Conclusion: "cochain_exact_at(Q, n + 1)",
	}, func(
		a *Argument,
		complexQ CochainComplexFact[on.R],
		δ *Expr[Fun3[Nat, Nat, B, B]],
		s, t *Arrow[B, B],
		n *Expr[Nat],
		cofacesIn, differential, sIn, tLinear, splits, commutes Fact,
	) {
		Q := a.TermAs[ComplexOps[A, B]]("Q")
		next := a.TermAs[Nat]("n + 1")
		ops := a.Have(
			"the module in each degree carries Q's operations on Q.terms(k)",
			"∀k:num. "+
				"    complex_module(Q, k).add = Q.add ∧ "+
				"    complex_module(Q, k).zero = Q.zero ∧ "+
				"    complex_module(Q, k).smul = Q.smul ∧ "+
				"    complex_module(Q, k).carrier = Q.terms(k)",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModZeroDef),
				Fwd(module_record.ModSmulDef),
				Fwd(module_record.ModCarrierDef)),
			Basic())
		contained := a.Have(
			"every cocycle of degree n + 1 is a coboundary",
			"cocycles(Q, n + 1) ⊆ coboundaries(Q, n + 1)",
			Simp(Fwd(set_basic.SubsetDef), Fwd(CoboundariesSucc.Read(complexQ))),
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				cocycle := b.Assume()
				parts := b.Conjuncts(
					b.Have(
						"u lies in Q.terms(n + 1) and Q.d(n + 1) kills it",
						"u ∈ Q.terms(n + 1) ∧ Q.d(n + 1)(u) = Q.zero",
						BySets(cocycle, CocyclesDef.At(Q, next))),
					"u lies in Q.terms(n + 1)",
					"Q.d(n + 1) kills u")
				primitive := b.Have(
					"u is the coboundary of s(u)",
					"Q.d(n, s(u)) = u",
					By(
						ops,
						parts[0],
						parts[1],
						cofacesIn,
						differential,
						sIn,
						tLinear,
						splits,
						commutes,
						FirstCodegeneracyPrimitive.At(
							a.TermAs[RingOps[A]]("R"),
							b.TermAs[Fun[Nat, ModuleOps[A, B]]]("λk:num. complex_module(Q, k)"),
							δ,
							b.TermAs[Fun2[Nat, B, B]]("Q.d"),
							s,
							t,
							n,
							u)))
				b.Show(
					"which places u in the image of Q.d(n)",
					By(
						parts[0],
						sIn.At(u),
						primitive,
						set_image.FunInImage.At(
							b.TermAs[Fun[B, B]]("Q.d(n)"),
							b.TermAs[Set[B]]("Q.terms(n)"),
							s.Apply(u))))
			}))
		a.Show(
			"and every coboundary is a cocycle",
			Unfold(CochainExactAtDef),
			BySets(contained, CoboundariesSubsetCocycles.Read(complexQ).At(next)))
	}),
})}

// LastCodegeneracyAcyclic — a cochain complex Q whose differential is the
// alternating sum of cofaces δ(k, i) has no cohomology in degree n + 1 once s
// carries Q.terms(n + 1) into Q.terms(n) and a linear t carries degree n + 2 to
// degree n + 1 with t ∘ δ(n + 1, i) = δ(n, i) ∘ s for i ≤ n + 1 and
// t ∘ δ(n + 1, n + 2) the identity: a cocycle u is the coboundary of
// (−1)^(n+1)·s(u) (LastCodegeneracyPrimitive on the modules of Q).
var LastCodegeneracyAcyclic = lastCodegeneracyAcyclicThm{family.Add(registry.ProofEntry{
	Name: "LastCodegeneracyAcyclic",
	Key:  "prop_bb1d95e377f7bc1e",
	Build: CochainComplex.Law(Statement{
		Binders: "∀δ:(num → num → B → B). ∀s t:(B → B). ∀n:num.",
		Hypotheses: []string{
			"∀i:num. ∀u:B. i ≤ n + 1 + 1 ∧ u ∈ Q.terms(n + 1) ⇒ δ(n + 1, i, u) ∈ Q.terms(n + 1 + 1)",
			"∀k:num. ∀u:B. " +
				"    u ∈ Q.terms(k) ⇒ " +
				"    Q.d(k, u) = " +
				"    module_sum(Q.add, Q.zero, 0 .. k + 1, λi:num. Q.smul(alternating_sign(i), δ(k, i, u)))",
			"∀u:B. u ∈ Q.terms(n + 1) ⇒ s(u) ∈ Q.terms(n)",
			"module_homomorphism(R, complex_module(Q, n + 1 + 1), complex_module(Q, n + 1), t)",
			"∀i:num. ∀u:B. i ≤ n + 1 ∧ u ∈ Q.terms(n + 1) ⇒ t(δ(n + 1, i, u)) = δ(n, i, s(u))",
			"∀u:B. u ∈ Q.terms(n + 1) ⇒ t(δ(n + 1, n + 1 + 1, u)) = u",
		},
		Conclusion: "cochain_exact_at(Q, n + 1)",
	}, func(
		a *Argument,
		complexQ CochainComplexFact[on.R],
		δ *Expr[Fun3[Nat, Nat, B, B]],
		s, t *Arrow[B, B],
		n *Expr[Nat],
		cofacesIn, differential, sIn, tLinear, commutes, splits Fact,
	) {
		Q := a.TermAs[ComplexOps[A, B]]("Q")
		next := a.TermAs[Nat]("n + 1")
		ops := a.Have(
			"the module in each degree carries Q's operations on Q.terms(k)",
			"∀k:num. "+
				"    complex_module(Q, k).add = Q.add ∧ "+
				"    complex_module(Q, k).zero = Q.zero ∧ "+
				"    complex_module(Q, k).smul = Q.smul ∧ "+
				"    complex_module(Q, k).carrier = Q.terms(k)",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModZeroDef),
				Fwd(module_record.ModSmulDef),
				Fwd(module_record.ModCarrierDef)),
			Basic())
		contained := a.Have(
			"every cocycle of degree n + 1 is a coboundary",
			"cocycles(Q, n + 1) ⊆ coboundaries(Q, n + 1)",
			Simp(Fwd(set_basic.SubsetDef), Fwd(CoboundariesSucc.Read(complexQ))),
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				cocycle := b.Assume()
				parts := b.Conjuncts(
					b.Have(
						"u lies in Q.terms(n + 1) and Q.d(n + 1) kills it",
						"u ∈ Q.terms(n + 1) ∧ Q.d(n + 1)(u) = Q.zero",
						BySets(cocycle, CocyclesDef.At(Q, next))),
					"u lies in Q.terms(n + 1)",
					"Q.d(n + 1) kills u")
				primitive := b.Have(
					"(−1)^(n+1)·s(u) is a cochain of degree n whose coboundary is u",
					"Q.smul(alternating_sign(n + 1), s(u)) ∈ Q.terms(n) ∧ "+
						"Q.d(n, Q.smul(alternating_sign(n + 1), s(u))) = u",
					By(
						ops,
						parts[0],
						parts[1],
						CochainCoboundaryHom.Read(complexQ).At(n),
						cofacesIn,
						differential,
						sIn,
						tLinear,
						commutes,
						splits,
						LastCodegeneracyPrimitive.At(
							a.TermAs[RingOps[A]]("R"),
							b.TermAs[Fun[Nat, ModuleOps[A, B]]]("λk:num. complex_module(Q, k)"),
							δ,
							b.TermAs[Fun2[Nat, B, B]]("Q.d"),
							s,
							t,
							n,
							u)))
				b.Show(
					"which places u in the image of Q.d(n)",
					By(
						primitive,
						set_image.FunInImage.At(
							b.TermAs[Fun[B, B]]("Q.d(n)"),
							b.TermAs[Set[B]]("Q.terms(n)"),
							b.TermAs[B]("Q.smul(alternating_sign(n + 1), s(u))"))))
			}))
		a.Show(
			"and every coboundary is a cocycle",
			Unfold(CochainExactAtDef),
			BySets(contained, CoboundariesSubsetCocycles.Read(complexQ).At(next)))
	}),
})}
