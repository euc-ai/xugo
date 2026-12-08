// The connecting map of a short exact sequence read class by class: it
// keeps the zero class, and it is one-to-one where the middle complex has no
// cohomology in its degree, onto where it has none one degree up, and so an
// isomorphism where it has none in either; with it, the quotient has no
// cohomology in degree n, or the subcomplex none in degree n + 1, where the
// other two complexes have none at the neighbouring places of the long exact
// sequence, and the projection is onto the classes of degree n where the
// subcomplex has none in degree n + 1.

package cohomology_long_exact

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CoconnectingZero — the connecting map carries the zero class to the zero
// class.
var CoconnectingZero = coconnectingZeroThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingZero",
	Key:  "prop_79bf6ca981eb8493",
	Build: ShortExactCochainComplexes.Law(
		"∀n:num. coconnecting_hom(Q', Q, i, p, n, coboundaries(Q'', n)) = coboundaries(Q', n + 1)",
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat]) {
			connecting := a.Have(
				"the connecting map is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q'', n), "+
					"    cohomology_module(Q', n + 1), "+
					"    coconnecting_hom(Q', Q, i, p, n))",
				Simp(Fwd(cochain_complex.CohomologyModuleDef)),
				By(CoconnectingHom.Read(S)))
			a.Show(
				"a linear map keeps the zero",
				By(module_homomorphism.HomZero.Read(connecting)))
		}),
})}

// CoconnectingInjective — the connecting map out of degree n is one-to-one
// on the classes when the middle complex has no cohomology in degree n: its
// kernel is the image of the middle classes.
var CoconnectingInjective = coconnectingInjectiveThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingInjective",
	Key:  "prop_ca340779ab0d008b",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cocycles(Q, n) = coboundaries(Q, n)",
		},
		Conclusion: "injective_on(cohomology(Q'', n), coconnecting_hom(Q', Q, i, p, n))",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], acyclic Fact) {
			middle := ShortExactCochainMiddleComplex.Read(S)
			quotient := ShortExactCochainQuotientComplex.Read(S)
			connecting := a.Have(
				"the connecting map is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q'', n), "+
					"    cohomology_module(Q', n + 1), "+
					"    coconnecting_hom(Q', Q, i, p, n))",
				Simp(Fwd(cochain_complex.CohomologyModuleDef)),
				By(CoconnectingHom.Read(S)))
			trivial := a.Have(
				"the middle has the zero class alone in degree n",
				"cohomology(Q, n) = {coboundaries(Q, n)}",
				By(acyclic, cochain_complex.CohomologyTrivialIffExact.Read(middle)))
			projectionZero := a.Have(
				"the projection keeps the zero class",
				"cohomology_map(Q'', p, n, coboundaries(Q, n)) = coboundaries(Q'', n)",
				By(
					ShortExactCochainProjectionMap.Read(S),
					Read(cochain_complex.CohomologyMapZero, middle, quotient).At(a.TermAs[Fun2[Nat, C, D]]("p"), n)))
			exact := a.Unfolded(CoLongExactQuotient.Read(S).At(n), module_homomorphism.ExactAtDef)
			kernel := a.Have(
				"the kernel of the connecting map is the image of the zero class, the zero class",
				"group_kernel(coboundaries(Q', n + 1), cohomology(Q'', n), coconnecting_hom(Q', Q, i, p, n)) = "+
					"{coboundaries(Q'', n)}",
				Simp(Rev(exact)),
				Simp(Fwd(trivial), Fwd(set_image.ImageClauses), Fwd(projectionZero)),
				Basic())
			a.Show(
				"a linear map with zero kernel is one-to-one",
				By(
					kernel,
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, D]]("Q''"), n),
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, B]]("Q'"), a.TermAs[Nat]("n + 1")),
					module_homomorphism.KernelTrivialIffInjective.Read(connecting)))
		}),
})}

// CoconnectingOnto — the connecting map out of degree n is onto the classes
// of degree n + 1 of the subcomplex when the middle complex has no
// cohomology in degree n + 1: its image is the kernel of the map into the
// middle, and every class goes to the one class there.
var CoconnectingOnto = coconnectingOntoThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingOnto",
	Key:  "prop_47631160512531d4",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cocycles(Q, n + 1) = coboundaries(Q, n + 1)",
		},
		Conclusion: "image(coconnecting_hom(Q', Q, i, p, n), cohomology(Q'', n)) = cohomology(Q', n + 1)",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], acyclic Fact) {
			sub := ShortExactCochainSubComplex.Read(S)
			middle := ShortExactCochainMiddleComplex.Read(S)
			trivial := a.Have(
				"the middle has the zero class alone in degree n + 1",
				"cohomology(Q, n + 1) = {coboundaries(Q, n + 1)}",
				By(acyclic, cochain_complex.CohomologyTrivialIffExact.Read(middle)))
			classes := Read(cochain_complex.CohomologyMapClass, sub, middle).At(
				a.TermAs[Fun2[Nat, B, C]]("i"), a.TermAs[Nat]("n + 1"))
			maps := a.Have(
				"every class of the subcomplex is carried to the zero class of the middle",
				"∀s:set(B). s ∈ cohomology(Q', n + 1) ⇒ cohomology_map(Q, i, n + 1, s) = coboundaries(Q, n + 1)",
				Derive(func(b *Argument) {
					s := b.FixAs[Set[B]]("s")
					b.Show(
						"it goes to a class of the middle, and the middle has no other class",
						By(b.Assume(), trivial, ShortExactCochainInclusionMap.Read(S), classes.At(s), set_basic.InSing))
				}))
			kernel := a.Have(
				"so the kernel of the map into the middle is every class",
				"group_kernel(coboundaries(Q, n + 1), cohomology(Q', n + 1), cohomology_map(Q, i, n + 1)) = "+
					"cohomology(Q', n + 1)",
				Simp(Fwd(set_basic.Extension)),
				Simp(Fwd(group_homomorphism.InKernel)),
				By(Normalized, maps))
			a.Show(
				"the image of the connecting map is that kernel",
				By(kernel, a.Unfolded(CoLongExactSub.Read(S).At(n), module_homomorphism.ExactAtDef)))
		}),
})}

// CoconnectingIsomorphism — the connecting map out of degree n is an
// isomorphism of the cohomology modules when the middle complex has no
// cohomology in degrees n and n + 1.
var CoconnectingIsomorphism = coconnectingIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingIsomorphism",
	Key:  "prop_ddad9366d07591e",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cocycles(Q, n) = coboundaries(Q, n)",
			"cocycles(Q, n + 1) = coboundaries(Q, n + 1)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(Q'', n), " +
			"    cohomology_module(Q', n + 1), " +
			"    coconnecting_hom(Q', Q, i, p, n))",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], acyclic, nextAcyclic Fact) {
			connecting := a.Have(
				"the connecting map is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q'', n), "+
					"    cohomology_module(Q', n + 1), "+
					"    coconnecting_hom(Q', Q, i, p, n))",
				Simp(Fwd(cochain_complex.CohomologyModuleDef)),
				By(CoconnectingHom.Read(S)))
			a.Show(
				"a linear map that is one-to-one and onto",
				Simp(Fwd(module_homomorphism.ModuleIsomorphismDef)),
				By(
					connecting,
					acyclic,
					nextAcyclic,
					Read(CoconnectingInjective, S),
					Read(CoconnectingOnto, S),
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, D]]("Q''"), n),
					cochain_complex.CohomologyClassCarrier.At(
						a.TermAs[ComplexOps[A, B]]("Q'"), a.TermAs[Nat]("n + 1"))))
		}),
})}

// CoconnectingVanishing — the quotient complex has no cohomology in degree
// n when the middle complex has none in degree n and the subcomplex none in
// degree n + 1: the connecting map is then one-to-one into the one class of
// the subcomplex.
var CoconnectingVanishing = coconnectingVanishingThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingVanishing",
	Key:  "prop_da3ef94d3045147",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cocycles(Q, n) = coboundaries(Q, n)",
			"cocycles(Q', n + 1) = coboundaries(Q', n + 1)",
		},
		Conclusion: "cocycles(Q'', n) = coboundaries(Q'', n)",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], acyclic, subAcyclic Fact) {
			sub := ShortExactCochainSubComplex.Read(S)
			quotient := ShortExactCochainQuotientComplex.Read(S)
			connecting := a.Have(
				"the connecting map is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q'', n), "+
					"    cohomology_module(Q', n + 1), "+
					"    coconnecting_hom(Q', Q, i, p, n))",
				Simp(Fwd(cochain_complex.CohomologyModuleDef)),
				By(CoconnectingHom.Read(S)))
			injective := a.Have(
				"the connecting map is one-to-one on the classes of the quotient",
				"injective_on(cohomology(Q'', n), coconnecting_hom(Q', Q, i, p, n))",
				By(acyclic, Read(CoconnectingInjective, S)))
			subTrivial := a.Have(
				"the subcomplex has the zero class alone in degree n + 1",
				"cohomology(Q', n + 1) = {coboundaries(Q', n + 1)}",
				By(subAcyclic, cochain_complex.CohomologyTrivialIffExact.Read(sub)))
			zero := a.Conjuncts(
				Read(cochain_complex.CohomologyZeroClass, quotient).At(n),
				"the zero of Q'' is a cocycle",
				"its class is the coboundaries",
				"which are a class")
			classes := a.Have(
				"every class of the quotient is the zero class",
				"cohomology(Q'', n) = {coboundaries(Q'', n)}",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					s := b.FixAs[Set[D]]("s")
					b.Iff()
					b.Forward(
						"a class goes to the one class of Q', where the zero class goes",
						func(c *Argument, member Fact) {
							into := c.Have(
								"the connecting map carries s to a class of Q'",
								"coconnecting_hom(Q', Q, i, p, n, s) ∈ cohomology(Q', n + 1)",
								By(
									member,
									Read(module_homomorphism.HomIn, connecting).At(s),
									cochain_complex.CohomologyClassCarrier.At(c.TermAs[ComplexOps[A, D]]("Q''"), n),
									cochain_complex.CohomologyClassCarrier.At(
										c.TermAs[ComplexOps[A, B]]("Q'"), c.TermAs[Nat]("n + 1"))))
							same := c.Have(
								"s and the zero class have the same image, the one class of Q'",
								"coconnecting_hom(Q', Q, i, p, n, s) = coconnecting_hom(Q', Q, i, p, n, coboundaries(Q'', n))",
								By(into, subTrivial, Read(CoconnectingZero, S).At(n), set_basic.InSing))
							c.Show(
								"the connecting map is one-to-one",
								By(
									member,
									zero[2],
									same,
									c.Unfolded(injective, functions.InjectiveOnDef).At(
										s, c.TermAs[Set[D]]("coboundaries(Q'', n)")),
									set_basic.InSing))
						})
					b.Backward(
						"the zero class is a class",
						func(c *Argument, member Fact) {
							c.Show(
								"the coboundaries are a class",
								By(member, zero[2], set_basic.InSing))
						})
				}))
			a.Show(
				"one class means every cocycle is a coboundary",
				By(classes, cochain_complex.CohomologyTrivialIffExact.Read(quotient)))
		}),
})}

// SubcomplexVanishing — the subcomplex has no cohomology in degree n + 1
// when the quotient complex has none in degree n and the middle complex
// none in degree n + 1: the connecting map is then onto the classes of the
// subcomplex, and it sends the one class of the quotient to the zero class.
var SubcomplexVanishing = subcomplexVanishingThm{family.Add(registry.ProofEntry{
	Name: "SubcomplexVanishing",
	Key:  "prop_9bc88ecb59c75c5d",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cocycles(Q'', n) = coboundaries(Q'', n)",
			"cocycles(Q, n + 1) = coboundaries(Q, n + 1)",
		},
		Conclusion: "cocycles(Q', n + 1) = coboundaries(Q', n + 1)",
	},
		func(
			a *Argument,
			S ShortExactCochainComplexesFact[on.R],
			n *Expr[Nat],
			quotientAcyclic, acyclic Fact,
		) {
			sub := ShortExactCochainSubComplex.Read(S)
			quotient := ShortExactCochainQuotientComplex.Read(S)
			onto := a.Have(
				"the connecting map is onto the classes of the subcomplex in degree n + 1",
				"image(coconnecting_hom(Q', Q, i, p, n), cohomology(Q'', n)) = cohomology(Q', n + 1)",
				By(acyclic, Read(CoconnectingOnto, S)))
			trivial := a.Have(
				"the quotient has the zero class alone in degree n",
				"cohomology(Q'', n) = {coboundaries(Q'', n)}",
				By(quotientAcyclic, cochain_complex.CohomologyTrivialIffExact.Read(quotient)))
			classes := a.Have(
				"so the classes of the subcomplex are the image of the zero class, the zero class",
				"cohomology(Q', n + 1) = {coboundaries(Q', n + 1)}",
				onto.RwRev(),
				trivial.Rw(),
				Simp(Fwd(set_image.ImageClauses)),
				By(Read(CoconnectingZero, S).At(n)))
			a.Show(
				"one class means every cocycle is a coboundary",
				By(classes, cochain_complex.CohomologyTrivialIffExact.Read(sub)))
		}),
})}

// CohomologyProjectionOnto — the projection of a short exact sequence is
// onto the classes of degree n of the quotient complex when the subcomplex
// has no cohomology in degree n + 1: the image is the kernel of the
// connecting map, which then sends every class to the one class of degree
// n + 1.
var CohomologyProjectionOnto = cohomologyProjectionOntoThm{family.Add(registry.ProofEntry{
	Name: "CohomologyProjectionOnto",
	Key:  "prop_9f6b770c89c5678a",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cocycles(Q', n + 1) = coboundaries(Q', n + 1)",
		},
		Conclusion: "image(cohomology_map(Q'', p, n), cohomology(Q, n)) = cohomology(Q'', n)",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], acyclic Fact) {
			sub := ShortExactCochainSubComplex.Read(S)
			connecting := a.Have(
				"the connecting map is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q'', n), "+
					"    cohomology_module(Q', n + 1), "+
					"    coconnecting_hom(Q', Q, i, p, n))",
				Simp(Fwd(cochain_complex.CohomologyModuleDef)),
				By(CoconnectingHom.Read(S)))
			trivial := a.Have(
				"the subcomplex has the zero class alone in degree n + 1",
				"cohomology(Q', n + 1) = {coboundaries(Q', n + 1)}",
				By(acyclic, cochain_complex.CohomologyTrivialIffExact.Read(sub)))
			maps := a.Have(
				"the connecting map sends every class to the zero class",
				"∀s:set(D). s ∈ cohomology(Q'', n) ⇒ coconnecting_hom(Q', Q, i, p, n, s) = coboundaries(Q', n + 1)",
				Derive(func(b *Argument) {
					s := b.FixAs[Set[D]]("s")
					b.Show(
						"it lands in the one class of degree n + 1",
						By(
							b.Assume(),
							trivial,
							Read(module_homomorphism.HomIn, connecting).At(s),
							cochain_complex.CohomologyClassCarrier.At(b.TermAs[ComplexOps[A, D]]("Q''"), n),
							cochain_complex.CohomologyClassCarrier.At(b.TermAs[ComplexOps[A, B]]("Q'"), b.TermAs[Nat]("n + 1")),
							set_basic.InSing))
				}))
			kernel := a.Have(
				"so its kernel is every class",
				"group_kernel(coboundaries(Q', n + 1), cohomology(Q'', n), coconnecting_hom(Q', Q, i, p, n)) = "+
					"cohomology(Q'', n)",
				Simp(Fwd(set_basic.Extension)),
				Simp(Fwd(group_homomorphism.InKernel)),
				By(Normalized, maps))
			a.Show(
				"the image of the projection is that kernel",
				By(kernel, a.Unfolded(CoLongExactQuotient.Read(S).At(n), module_homomorphism.ExactAtDef)))
		}),
})}
