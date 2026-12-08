// cohomology_isomorphisms.go — cochain maps read on cohomology: the
// termwise inverses of a cochain map whose terms are isomorphisms, the
// isomorphism such a map induces on cohomology, and an endomorphism that
// fixes the cocycles fixes the classes.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CochainIsomorphismInverse — a cochain map whose every term is an
// isomorphism of modules has the termwise inverses as a cochain map back,
// inverse to it on the terms of both complexes (CochainMapInverse).
var CochainIsomorphismInverse = cochainIsomorphismInverseThm{family.Add(registry.ProofEntry{
	Name: "CochainIsomorphismInverse",
	Key:  "prop_ca4d042850bbb263",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀Q':complex_ops(A, C). ∀f:(num → B → C).",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"cochain_map(R, Q, Q', f)",
			"∀m:num. module_isomorphism(R, complex_module(Q, m), complex_module(Q', m), f(m))",
		},
		Conclusion: "cochain_map(R, Q', Q, «inverse») ∧ " +
			"(∀m:num. ∀x:B. x ∈ Q.terms(m) ⇒ «inverse»(m)(f(m)(x)) = x) ∧ " +
			"(∀m:num. ∀y:C. y ∈ Q'.terms(m) ⇒ f(m)(«inverse»(m)(y)) = y)",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "λm:num. inverse_on(Q.terms(m), f(m))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		QPrime *Expr[ComplexOps[A, C]],
		f *Arrow2[Nat, B, C],
		complex, cochain, isomorphisms Fact,
	) {
		carriers := a.Have(
			"the carriers of the term modules are the terms",
			"∀m:num. complex_module(Q, m).carrier = Q.terms(m) ∧ complex_module(Q', m).carrier = Q'.terms(m)",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		bijective := a.Have(
			"each term map is a bijection of the terms",
			"∀m:num. injective_on(Q.terms(m), f(m)) ∧ image(f(m), Q.terms(m)) = Q'.terms(m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Show(
					"an isomorphism of the term modules is one-to-one and onto",
					By(
						carriers.At(m),
						isomorphisms.At(m),
						module_homomorphism.ModuleIsomorphismDef.At(
							R,
							b.TermAs[ModuleOps[A, B]]("complex_module(Q, m)"),
							b.TermAs[ModuleOps[A, C]]("complex_module(Q', m)"),
							b.TermAs[Fun[B, C]]("f(m)"))))
			}))
		left := a.Have(
			"the inverse undoes f on the terms of Q",
			"∀m:num. ∀x:B. x ∈ Q.terms(m) ⇒ «inverse»(m)(f(m)(x)) = x",
			Derive(func(b *Argument) {
				m, x := b.FixAs[Nat]("m"), b.FixAs[B]("x")
				b.Show(
					"f(m) is one-to-one on the terms",
					By(
						b.Assume(),
						bijective.At(m),
						functions.InverseOnLeft.At(b.TermAs[Set[B]]("Q.terms(m)"), b.TermAs[Fun[B, C]]("f(m)"), x)))
			}))
		right := a.Have(
			"the inverse takes a term of Q' to a term of Q that f carries back to it",
			"∀m:num. ∀y:C. y ∈ Q'.terms(m) ⇒ «inverse»(m)(y) ∈ Q.terms(m) ∧ f(m)(«inverse»(m)(y)) = y",
			Derive(func(b *Argument) {
				m, y := b.FixAs[Nat]("m"), b.FixAs[C]("y")
				terms, forward := b.TermAs[Set[B]]("Q.terms(m)"), b.TermAs[Fun[B, C]]("f(m)")
				b.Show(
					"f(m) is onto the terms of Q'",
					By(
						b.Assume(),
						bijective.At(m),
						functions.InverseOnIn.At(terms, forward, y),
						functions.InverseOnRight.At(terms, forward, y)))
			}))
		a.Show(
			"the termwise inverses are a cochain map, inverse to f on both sides",
			By(
				cochain,
				left,
				right,
				CochainMapInverse.Read(complex).At(QPrime, f, a.TermAs[Fun2[Nat, C, B]]("«inverse»"))))
	}),
})}

// CochainMapCohomologyIsomorphism — a cochain map whose every term is an
// isomorphism of modules induces an isomorphism of the cohomology modules
// in every degree: the termwise inverses are a cochain map back, inverse to
// it on the cocycles (CohomologyMapIsomorphism).
var CochainMapCohomologyIsomorphism = cochainMapCohomologyIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CochainMapCohomologyIsomorphism",
	Key:  "prop_e308c4023382fed2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀Q':complex_ops(A, C). " +
			"∀f:(num → B → C). " +
			"∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"cochain_complex(R, Q')",
			"cochain_map(R, Q, Q', f)",
			"∀m:num. module_isomorphism(R, complex_module(Q, m), complex_module(Q', m), f(m))",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(Q, n), " +
			"    cohomology_module(Q', n), " +
			"    cohomology_map(Q', f, n))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		QPrime *Expr[ComplexOps[A, C]],
		f *Arrow2[Nat, B, C],
		n *Expr[Nat],
		source, target, cochain, isomorphisms Fact,
	) {
		g := a.TermAs[Fun2[Nat, C, B]]("λm:num. inverse_on(Q.terms(m), f(m))")
		inverse := a.Conjuncts(
			GroupPremises(source, cochain, isomorphisms, At(CochainIsomorphismInverse, R, Q, QPrime, f)),
			"the termwise inverses are a cochain map back",
			"they undo f on the terms of Q",
			"f undoes them on the terms of Q'")
		back := a.Have(
			"the inverse undoes f on the cocycles of Q",
			"∀u:B. u ∈ cocycles(Q, n) ⇒ inverse_on(Q.terms(n), f(n))(f(n)(u)) = u",
			Simp(Fwd(CocyclesDef)),
			By(inverse[1].At(n)))
		forth := a.Have(
			"f undoes the inverse on the cocycles of Q'",
			"∀v:C. v ∈ cocycles(Q', n) ⇒ f(n)(inverse_on(Q.terms(n), f(n))(v)) = v",
			Simp(Fwd(CocyclesDef)),
			By(inverse[2].At(n)))
		a.Show(
			"cochain maps inverse on the cocycles give an isomorphism of cohomology",
			By(
				target,
				cochain,
				inverse[0],
				back,
				forth,
				CohomologyMapIsomorphism.Read(source).At(QPrime, f, g, n)))
	}),
})}

// CohomologyMapFixesClasses — a cochain endomorphism that fixes every
// cocycle of degree n fixes every class of degree n: a class is the class
// of a cocycle u, which the map sends to the class of u.
var CohomologyMapFixesClasses = cohomologyMapFixesClassesThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapFixesClasses",
	Key:  "prop_7bfb82ee772feaf2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀f:(num → B → B). ∀n:num. ∀s:set(B).",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"cochain_map(R, Q, Q, f)",
			"∀u:B. u ∈ cocycles(Q, n) ⇒ f(n)(u) = u",
			"s ∈ cohomology(Q, n)",
		},
		Conclusion: "cohomology_map(Q, f, n, s) = s",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[ComplexOps[A, B]],
		f *Arrow2[Nat, B, B],
		n *Expr[Nat],
		s *Expr[Set[B]],
		complex, cochain, fixed, class Fact,
	) {
		u, sIs := a.ObtainAs[B](
			"s is the class of a cocycle u",
			"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
			By(class, InCohomology.Read(complex).AsFact().At(n, s)))
		parts := a.Conjuncts(
			sIs,
			"s is the class of u",
			"u is a cocycle")
		a.Show(
			"f sends the class of u to the class of f(n)(u), which is u",
			parts[0].Rw(),
			By(complex, cochain, parts[1], fixed.At(u), CohomologyMapCoset.At(R, Q, Q, f, n, u)))
	}),
})}
