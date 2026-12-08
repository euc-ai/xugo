// coface_maps.go — a map between two alternating coface complexes that is
// linear in every degree and commutes with each coface is a cochain map:
// it carries the alternating sum of the cofaces to the alternating sum of
// their images.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CofaceCochainMap — linear maps f(n) between the degrees of two complexes
// whose differentials are the alternating sums of cofaces δ and δ' form a
// cochain map when f(n + 1) ∘ δ(n, i) = δ'(n, i) ∘ f(n) for every coface:
// f(n + 1) carries the alternating sum of the δ(n, i, u) to the alternating
// sum of the δ'(n, i, f(n, u)).
var CofaceCochainMap = cofaceCochainMapThm{family.Add(registry.ProofEntry{
	Name: "CofaceCochainMap",
	Key:  "prop_91471a491f354818",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀Q':complex_ops(A, C). " +
			"∀δ:(num → num → B → B). " +
			"∀δ':(num → num → C → C). " +
			"∀f:(num → B → C).",
		Hypotheses: []string{
			"∀n i:num. " +
				"    i ≤ n + 1 ⇒ module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), δ(n, i))",
			"∀n:num. module_homomorphism(R, complex_module(Q, n), complex_module(Q', n), f(n))",
			"∀n i:num. ∀u:B. u ∈ Q.terms(n) ∧ i ≤ n + 1 ⇒ f(n + 1, δ(n, i, u)) = δ'(n, i, f(n, u))",
			"∀n:num. ∀u:B. " +
				"    u ∈ Q.terms(n) ⇒ " +
				"    Q.d(n, u) = " +
				"    module_sum(Q.add, Q.zero, 0 .. n + 1, λi:num. Q.smul(alternating_sign(i), δ(n, i, u)))",
			"∀n:num. ∀v:C. " +
				"    v ∈ Q'.terms(n) ⇒ " +
				"    Q'.d(n, v) = " +
				"    module_sum(Q'.add, Q'.zero, 0 .. n + 1, λi:num. Q'.smul(alternating_sign(i), δ'(n, i, v)))",
		},
		Conclusion: "cochain_map(R, Q, Q', f)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		QPrime *Expr[ComplexOps[A, C]],
		δ *Expr[Fun3[Nat, Nat, B, B]],
		δPrime *Expr[Fun3[Nat, Nat, C, C]],
		f *Expr[Fun2[Nat, B, C]],
		cofaces, maps, commute, differential, differentialPrime Fact,
	) {
		zero := a.TermAs[Nat]("0")
		ring := a.Have(
			"the scalars form a commutative ring",
			"comm_ring_on(R)",
			By(maps.At(zero), module_homomorphism.HomSource, module.RingOn))
		signs := comm_ring.AlternatingSignIn.Read(ring)
		ops := a.Have(
			"the module in each degree carries the complex's operations on its terms",
			"∀n:num. "+
				"    complex_module(Q, n).add = Q.add ∧ "+
				"    complex_module(Q, n).zero = Q.zero ∧ "+
				"    complex_module(Q, n).smul = Q.smul ∧ "+
				"    complex_module(Q, n).carrier = Q.terms(n) ∧ "+
				"    complex_module(Q', n).add = Q'.add ∧ "+
				"    complex_module(Q', n).zero = Q'.zero ∧ "+
				"    complex_module(Q', n).smul = Q'.smul ∧ "+
				"    complex_module(Q', n).carrier = Q'.terms(n)",
			Simp(Fwd(chain_complex.ComplexModuleDef)),
			Basic())
		a.Show(
			"f is linear in every degree and carries each differential to the other",
			Simp(Fwd(CochainMapDef)),
			SplitConj(
				Case(
					"f is linear in every degree",
					By(maps)),
				Case(
					"f carries the alternating sum of the cofaces to the alternating sum of their images",
					Derive(func(b *Argument) {
						n, u := b.FixAs[Nat]("n"), b.FixAs[B]("u")
						uIn := b.Assume()
						next := b.TermAs[Nat]("n + 1")
						faces := b.Have(
							"the cofaces of u are terms of degree n + 1",
							"∀i:num. i ∈ 0 .. n + 1 ⇒ δ(n, i, u) ∈ complex_module(Q, n + 1).carrier",
							Simp(Fwd(num_segment.MembershipFromZero)),
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								inRange := c.Assume()
								c.Show(
									"a homomorphism maps the source carrier into the target",
									By(inRange, uIn, ops.At(n), cofaces.At(n, i), module_homomorphism.HomIn))
							}))
						termwise := b.Have(
							"f carries each signed coface of u to the signed coface of f(n, u)",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i ∈ 0 .. n + 1"},
								Conclusion: "Q'.smul(alternating_sign(i), f(n + 1, δ(n, i, u))) = " +
									"Q'.smul(alternating_sign(i), δ'(n, i, f(n, u)))",
							},
							Simp(Fwd(num_segment.MembershipFromZero)),
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								inRange := c.Assume()
								c.Show(
									"f commutes with the coface",
									By(inRange, uIn, commute.At(n, i, u)))
							}))
						image := b.Have(
							"f(n, u) is a term of degree n of the second complex",
							"f(n, u) ∈ Q'.terms(n)",
							By(uIn, ops.At(n), maps.At(n), module_homomorphism.HomIn))
						b.Show(
							"expand both differentials and apply f term by term",
							CalcEq(
								Leg(
									b.TermAs[C]("f(n + 1, "+
										"    module_sum(Q.add, Q.zero, 0 .. n + 1, λi:num. Q.smul(alternating_sign(i), δ(n, i, u))))"),
									"expand Q.d(n, u)",
									By(uIn, differential.At(n, u))),
								Leg(
									b.TermAs[C]("module_sum(Q'.add, "+
										"    Q'.zero, "+
										"    0 .. n + 1, "+
										"    λi:num. Q'.smul(alternating_sign(i), f(n + 1, δ(n, i, u))))"),
									"f(n + 1) is linear",
									By(
										faces,
										signs,
										ops.At(next),
										maps.At(next),
										num_segment.Finite.At(zero, next),
										module_homomorphism.HomCombination.At(R,
											b.TermAs[ModuleOps[A, B]]("complex_module(Q, n + 1)"),
											b.TermAs[ModuleOps[A, C]]("complex_module(Q', n + 1)"),
											b.TermAs[Fun[B, C]]("f(n + 1)"),
											b.TermAs[Set[Nat]]("0 .. n + 1"),
											b.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(i)"),
											b.TermAs[Fun[Nat, B]]("λi:num. δ(n, i, u)")))),
								Leg(
									b.TermAs[C]("module_sum(Q'.add, "+
										"    Q'.zero, "+
										"    0 .. n + 1, "+
										"    λi:num. Q'.smul(alternating_sign(i), δ'(n, i, f(n, u))))"),
									"f commutes with each coface",
									By(termwise, finite_sum.ModuleSumCongruence)),
								FinalLeg(
									"which is the second differential at f(n, u)",
									By(image, differentialPrime.At(n, b.TermAs[C]("f(n, u)")))),
							))
					})),
			))
	}),
})}
