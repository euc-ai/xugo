// The connecting map of a short exact sequence read class by class: it
// keeps the zero class, and it is one-to-one where the middle complex has no
// cohomology in its degree, onto where it has none one degree up, and so an
// isomorphism where it has none in either; with it, the quotient has no
// cohomology in degree n, or the subcomplex none in degree n + 1, where the
// other two complexes have none at the neighbouring places of the long exact
// sequence, and the projection is onto the classes of degree n where the
// subcomplex has none in degree n + 1; the subcomplex has no cohomology in
// degree n where the projection is an isomorphism in degrees n and n − 1, and
// the projection is an isomorphism in degree k where the subcomplex has no
// cohomology in degrees k and k + 1.

package cohomology_long_exact

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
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
				By(CoconnectingHom.Read(S)))
			a.Show(
				"a linear map keeps the zero",
				By(module_homomorphism.HomZero.Read(connecting)))
		}),
})}

// NextMapVanishes — a map of the long exact sequence sends every class to
// the zero class when the map before it is onto, or when its own target is
// exact: in the first case every class is a value of the map before, so in
// the kernel by exactness; in the second the map lands among the classes of
// its target, the zero class alone.
var NextMapVanishes = nextMapVanishesThm{family.Add(registry.ProofEntry{
	Name: "NextMapVanishes",
	Key:  "prop_b5d24d9610e23eeb",
	Build: ShortExactCochainComplexes.Law("∀n:num. "+
		"    (image(cohomology_map(Q, i, n), cohomology(Q', n)) = cohomology(Q, n) ∨ "+
		"        cochain_exact_at(Q'', n) ⇒ "+
		"        (∀s:set(C). "+
		"            s ∈ cohomology(Q, n) ⇒ cohomology_map(Q'', p, n, s) = coboundaries(Q'', n))) ∧ "+
		"    (image(cohomology_map(Q'', p, n), cohomology(Q, n)) = cohomology(Q'', n) ∨ "+
		"        cochain_exact_at(Q', n + 1) ⇒ "+
		"        (∀s:set(D). "+
		"            s ∈ cohomology(Q'', n) ⇒ "+
		"            coconnecting_hom(Q', Q, i, p, n, s) = coboundaries(Q', n + 1))) ∧ "+
		"    (image(coconnecting_hom(Q', Q, i, p, n), cohomology(Q'', n)) = cohomology(Q', n + 1) ∨ "+
		"        cochain_exact_at(Q, n + 1) ⇒ "+
		"        (∀s:set(B). "+
		"            s ∈ cohomology(Q', n + 1) ⇒ cohomology_map(Q, i, n + 1, s) = coboundaries(Q, n + 1)))",
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat]) {
			sub := ShortExactCochainSubComplex.Read(S)
			middle := ShortExactCochainMiddleComplex.Read(S)
			quotient := ShortExactCochainQuotientComplex.Read(S)
			next := a.TermAs[Nat]("n + 1")
			connecting := a.Have(
				"the connecting map is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q'', n), "+
					"    cohomology_module(Q', n + 1), "+
					"    coconnecting_hom(Q', Q, i, p, n))",
				By(CoconnectingHom.Read(S)))
			a.Show(
				"each map of the sequence, after an onto map or into an exact degree",
				SplitConjAll(
					Case(
						"the projection after an inclusion onto the classes, or into an exact quotient",
						Derive(func(b *Argument) {
							either := b.Assume()
							b.Cases(b.Term("image(cohomology_map(Q, i, n), cohomology(Q', n)) = cohomology(Q, n)"))
							b.When(
								"every class is a value of the inclusion, so in the kernel of the projection",
								func(c *Argument, onto Fact) {
									c.Show(
										"the image of the inclusion is the kernel of the projection",
										By(
											onto,
											c.Unfolded(CoLongExactMiddle.Read(S).At(n), module_homomorphism.ExactAtDef),
											group_homomorphism.InKernel))
								})
							b.Otherwise(
								"the quotient is exact in degree n, so the projection lands in its one class",
								func(c *Argument, notOnto Fact) {
									trivial := c.Have(
										"the quotient has the zero class alone in degree n",
										"cohomology(Q'', n) = {coboundaries(Q'', n)}",
										By(either, notOnto, cochain_complex.CohomologyTrivialIffExact.Read(quotient)))
									classes := Read(cochain_complex.CohomologyMapClass, middle, quotient).At(
										c.TermAs[Fun2[Nat, C, D]]("p"), n)
									c.Show(
										"a class goes to a class of the quotient",
										Derive(func(d *Argument) {
											s := d.FixAs[Set[C]]("s")
											d.Show(
												"the one class of the quotient",
												By(d.Assume(), trivial, ShortExactCochainProjectionMap.Read(S), classes.At(s), set_basic.InSing))
										}))
								})
						})),
					Case(
						"the connecting map after a projection onto the classes, or into an exact subcomplex",
						Derive(func(b *Argument) {
							either := b.Assume()
							b.Cases(b.Term("image(cohomology_map(Q'', p, n), cohomology(Q, n)) = cohomology(Q'', n)"))
							b.When(
								"every class is a value of the projection, so in the kernel of the connecting map",
								func(c *Argument, onto Fact) {
									c.Show(
										"the image of the projection is the kernel of the connecting map",
										By(
											onto,
											c.Unfolded(CoLongExactQuotient.Read(S).At(n), module_homomorphism.ExactAtDef),
											group_homomorphism.InKernel))
								})
							b.Otherwise(
								"the subcomplex is exact in degree n + 1, so the connecting map lands in its one class",
								func(c *Argument, notOnto Fact) {
									trivial := c.Have(
										"the subcomplex has the zero class alone in degree n + 1",
										"cohomology(Q', n + 1) = {coboundaries(Q', n + 1)}",
										By(either, notOnto, cochain_complex.CohomologyTrivialIffExact.Read(sub)))
									c.Show(
										"a class goes to a class of the subcomplex",
										Derive(func(d *Argument) {
											s := d.FixAs[Set[D]]("s")
											d.Show(
												"the one class of the subcomplex",
												By(
													d.Assume(),
													trivial,
													Read(module_homomorphism.HomIn, connecting).At(s),
													cochain_complex.CohomologyClassCarrier.At(
														d.TermAs[ComplexOps[A, D]]("Q''"), n),
													cochain_complex.CohomologyClassCarrier.At(
														d.TermAs[ComplexOps[A, B]]("Q'"), next),
													set_basic.InSing))
										}))
								})
						})),
					Case(
						"the inclusion after a connecting map onto the classes, or into an exact middle",
						Derive(func(b *Argument) {
							either := b.Assume()
							b.Cases(b.Term(
								"image(coconnecting_hom(Q', Q, i, p, n), cohomology(Q'', n)) = cohomology(Q', n + 1)"))
							b.When(
								"every class is a value of the connecting map, so in the kernel of the inclusion",
								func(c *Argument, onto Fact) {
									c.Show(
										"the image of the connecting map is the kernel of the inclusion",
										By(
											onto,
											c.Unfolded(CoLongExactSub.Read(S).At(n), module_homomorphism.ExactAtDef),
											group_homomorphism.InKernel))
								})
							b.Otherwise(
								"the middle is exact in degree n + 1, so the inclusion lands in its one class",
								func(c *Argument, notOnto Fact) {
									trivial := c.Have(
										"the middle has the zero class alone in degree n + 1",
										"cohomology(Q, n + 1) = {coboundaries(Q, n + 1)}",
										By(either, notOnto, cochain_complex.CohomologyTrivialIffExact.Read(middle)))
									classes := Read(cochain_complex.CohomologyMapClass, sub, middle).At(
										c.TermAs[Fun2[Nat, B, C]]("i"), next)
									c.Show(
										"a class goes to a class of the middle",
										Derive(func(d *Argument) {
											s := d.FixAs[Set[B]]("s")
											d.Show(
												"the one class of the middle",
												By(d.Assume(), trivial, ShortExactCochainInclusionMap.Read(S), classes.At(s), set_basic.InSing))
										}))
								})
						}))))
		}),
})}

// CoconnectingInjective — the connecting map out of degree n is one-to-one
// on the classes when the middle complex has no cohomology in degree n: its
// kernel is the image of the middle classes.
var CoconnectingInjective = coconnectingInjectiveThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingInjective",
	Key:  "prop_3c1fed3082ae7dec",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cochain_exact_at(Q, n)",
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
	Key:  "prop_1f9cc6cefcc32833",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cochain_exact_at(Q, n + 1)",
		},
		Conclusion: "image(coconnecting_hom(Q', Q, i, p, n), cohomology(Q'', n)) = cohomology(Q', n + 1)",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], acyclic Fact) {
			maps := a.Have(
				"every class of the subcomplex is carried to the zero class of the middle, exact in degree n + 1",
				"∀s:set(B). s ∈ cohomology(Q', n + 1) ⇒ cohomology_map(Q, i, n + 1, s) = coboundaries(Q, n + 1)",
				By(acyclic, NextMapVanishes.Read(S).At(n)))
			kernel := a.Have(
				"so the kernel of the map into the middle is every class",
				"group_kernel(coboundaries(Q, n + 1), cohomology(Q', n + 1), cohomology_map(Q, i, n + 1)) = "+
					"cohomology(Q', n + 1)",
				Simp(Fwd(set_basic.Extension)),
				Simp(Fwd(group_homomorphism.InKernel)),
				By(maps))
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
	Key:  "prop_581d4cd8867f0090",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cochain_exact_at(Q, n)",
			"cochain_exact_at(Q, n + 1)",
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
	Key:  "prop_9cf882216399f23b",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cochain_exact_at(Q, n)",
			"cochain_exact_at(Q', n + 1)",
		},
		Conclusion: "cochain_exact_at(Q'', n)",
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
	Key:  "prop_58681ac9e4dda6a5",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cochain_exact_at(Q'', n)",
			"cochain_exact_at(Q, n + 1)",
		},
		Conclusion: "cochain_exact_at(Q', n + 1)",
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
	Key:  "prop_fd00df84518194b4",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"cochain_exact_at(Q', n + 1)",
		},
		Conclusion: "image(cohomology_map(Q'', p, n), cohomology(Q, n)) = cohomology(Q'', n)",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], n *Expr[Nat], acyclic Fact) {
			maps := a.Have(
				"the connecting map sends every class to the zero "+
					"class, the subcomplex being exact in degree n + 1",
				"∀s:set(D). s ∈ cohomology(Q'', n) ⇒ coconnecting_hom(Q', Q, i, p, n, s) = coboundaries(Q', n + 1)",
				By(acyclic, NextMapVanishes.Read(S).At(n)))
			kernel := a.Have(
				"so its kernel is every class",
				"group_kernel(coboundaries(Q', n + 1), cohomology(Q'', n), coconnecting_hom(Q', Q, i, p, n)) = "+
					"cohomology(Q'', n)",
				Simp(Fwd(set_basic.Extension)),
				Simp(Fwd(group_homomorphism.InKernel)),
				By(maps))
			a.Show(
				"the image of the projection is that kernel",
				By(kernel, a.Unfolded(CoLongExactQuotient.Read(S).At(n), module_homomorphism.ExactAtDef)))
		}),
})}

// SubcomplexAcyclic — when the projection of a short exact sequence is an
// isomorphism on cohomology in degrees n and n − 1, the subcomplex has no
// cohomology in degree n. Where the projection is one-to-one, the map into
// the middle has for image its kernel, the zero class, so it sends every class
// to zero; in degree 0 it is one-to-one, so there is one class; in degree
// m + 1 every class is the image of the connecting map, whose kernel is the
// image of the projection in degree m, every class, so again one class.
var SubcomplexAcyclic = subcomplexAcyclicThm{family.Add(registry.ProofEntry{
	Name: "SubcomplexAcyclic",
	Key:  "prop_5b10fc492f3250ee",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀n:num.",
		Hypotheses: []string{
			"module_isomorphism(R, " +
				"    cohomology_module(Q, n), " +
				"    cohomology_module(Q'', n), " +
				"    cohomology_map(Q'', p, n))",
			"module_isomorphism(R, " +
				"    cohomology_module(Q, n - 1), " +
				"    cohomology_module(Q'', n - 1), " +
				"    cohomology_map(Q'', p, n - 1))",
		},
		Conclusion: "cochain_exact_at(Q', n)",
	},
		func(
			a *Argument,
			S ShortExactCochainComplexesFact[on.R],
			n *Expr[Nat],
			isomorphism, isomorphismBelow Fact,
		) {
			sub := ShortExactCochainSubComplex.Read(S)
			bijective := a.Have(
				"where the projection is an isomorphism it is linear, one-to-one and onto the classes",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"module_isomorphism(R, " +
							"    cohomology_module(Q, j), " +
							"    cohomology_module(Q'', j), " +
							"    cohomology_map(Q'', p, j))",
					},
					Conclusion: "module_homomorphism(R, " +
						"    cohomology_module(Q, j), " +
						"    cohomology_module(Q'', j), " +
						"    cohomology_map(Q'', p, j)) ∧ " +
						"injective_on(cohomology(Q, j), cohomology_map(Q'', p, j)) ∧ " +
						"image(cohomology_map(Q'', p, j), cohomology(Q, j)) = cohomology(Q'', j)",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"the carriers of the cohomology modules are the classes",
						By(
							b.Unfolded(b.Assume(), module_homomorphism.ModuleIsomorphismDef),
							cochain_complex.CohomologyClassCarrier.At(b.TermAs[ComplexOps[A, C]]("Q"), j),
							cochain_complex.CohomologyClassCarrier.At(b.TermAs[ComplexOps[A, D]]("Q''"), j)))
				}))
			toZero := a.Have(
				"where the projection is an isomorphism, the map into the "+
					"middle sends every class of the subcomplex to the zero class",
				Statement{
					Binders: "∀j:num. ∀s:set(B).",
					Hypotheses: []string{
						"module_isomorphism(R, " +
							"    cohomology_module(Q, j), " +
							"    cohomology_module(Q'', j), " +
							"    cohomology_map(Q'', p, j))",
						"s ∈ cohomology(Q', j)",
					},
					Conclusion: "cohomology_map(Q, i, j, s) = coboundaries(Q, j)",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					s := b.FixAs[Set[B]]("s")
					given := b.Conjuncts(
						b.Assume(),
						"the projection is an isomorphism in degree j",
						"s is a class of the subcomplex")
					projection := b.Conjuncts(
						GroupPremises(given[0], bijective.At(j)),
						"the projection is linear",
						"one-to-one",
						"onto the classes")
					kernel := b.Have(
						"the kernel of the projection is the zero class",
						"group_kernel(coboundaries(Q'', j), cohomology(Q, j), cohomology_map(Q'', p, j)) = "+
							"{coboundaries(Q, j)}",
						By(
							projection[1],
							cochain_complex.CohomologyClassCarrier.At(b.TermAs[ComplexOps[A, C]]("Q"), j),
							cochain_complex.CohomologyClassCarrier.At(b.TermAs[ComplexOps[A, D]]("Q''"), j),
							module_homomorphism.KernelTrivialIffInjective.Read(projection[0])))
					b.Show(
						"the image of the map into the middle is that kernel",
						By(
							given[1],
							kernel,
							b.Unfolded(CoLongExactMiddle.Read(S).At(j), module_homomorphism.ExactAtDef),
							set_image.FunInImage.At(
								b.TermAs[Fun[Set[B], Set[C]]]("cohomology_map(Q, i, j)"),
								b.TermAs[Set[Set[B]]]("cohomology(Q', j)"),
								s),
							set_basic.InSing))
				}))
			a.Cases(a.Term("n = 0"))
			a.When(
				"in degree 0 the map into the middle is one-to-one and constant, so there is one class",
				func(b *Argument, zero Fact) {
					zeroDegree := b.TermAs[Nat]("0")
					atZero := b.Have(
						"the projection is an isomorphism in degree 0",
						"module_isomorphism(R, "+
							"    cohomology_module(Q, 0), "+
							"    cohomology_module(Q'', 0), "+
							"    cohomology_map(Q'', p, 0))",
						By(Normalized, zero, isomorphism))
					zeroClass := cochain_complex.CohomologyZeroClass.Read(sub).At(zeroDegree)
					oneToOne := b.Unfolded(CoLongExactStart.Read(S), functions.InjectiveOnDef)
					single := b.Have(
						"a class of degree 0 has the image of the zero class, so it is the zero class",
						"∀s:set(B). s ∈ cohomology(Q', 0) ⇒ s = coboundaries(Q', 0)",
						Derive(func(c *Argument) {
							s := c.FixAs[Set[B]]("s")
							class := c.Assume()
							coboundaries := c.TermAs[Set[B]]("coboundaries(Q', 0)")
							c.Show(
								"the map into the middle is one-to-one on the classes of degree 0",
								By(
									class,
									zeroClass,
									atZero,
									toZero.At(zeroDegree, s),
									toZero.At(zeroDegree, coboundaries),
									oneToOne.At(s, coboundaries)))
						}))
					trivial := b.Have(
						"the zero class is the only class of degree 0",
						"cohomology(Q', 0) = {coboundaries(Q', 0)}",
						BySets(single, zeroClass))
					b.Show(
						"so the cocycles of degree 0 are the coboundaries",
						By(zero, trivial, cochain_complex.CohomologyTrivialIffExact.Read(sub).At(zeroDegree)))
				})
			a.Otherwise(
				"in degree m + 1 every class comes from the connecting map, which kills every class",
				func(b *Argument, positive Fact) {
					m, successor := b.ObtainAs[Nat](
						"the degree is m + 1",
						"∃m:num. n = m + 1",
						By(positive, nat_arith.NonzeroIsSucc.At(n)))
					next := b.TermAs[Nat]("m + 1")
					atNext := b.Have(
						"the projection is an isomorphism in degree m + 1",
						"module_isomorphism(R, "+
							"    cohomology_module(Q, m + 1), "+
							"    cohomology_module(Q'', m + 1), "+
							"    cohomology_map(Q'', p, m + 1))",
						By(Normalized, successor, isomorphism))
					atM := b.Have(
						"and in degree m",
						"module_isomorphism(R, "+
							"    cohomology_module(Q, m), "+
							"    cohomology_module(Q'', m), "+
							"    cohomology_map(Q'', p, m))",
						By(Normalized, successor, isomorphismBelow, nat_monus.AddSubCancel.At(m, b.TermAs[Nat]("1"))))
					connecting := b.Have(
						"the connecting map out of degree m sends every class to the zero class",
						"∀t:set(D). t ∈ cohomology(Q'', m) ⇒ coconnecting_hom(Q', Q, i, p, m, t) = coboundaries(Q', m + 1)",
						By(GroupPremises(atM, bijective.At(m)), NextMapVanishes.Read(S).At(m)))
					classes := b.Have(
						"every class of degree m + 1 is a value of the connecting map",
						"cohomology(Q', m + 1) = image(coconnecting_hom(Q', Q, i, p, m), cohomology(Q'', m))",
						Simp(Fwd(b.Unfolded(CoLongExactSub.Read(S).At(m), module_homomorphism.ExactAtDef))),
						Simp(Fwd(set_basic.Extension), Fwd(group_homomorphism.InKernel)),
						By(atNext, toZero))
					single := b.Have(
						"a class of degree m + 1 is the connecting map's value at a class, the zero class",
						"∀s:set(B). s ∈ cohomology(Q', m + 1) ⇒ s = coboundaries(Q', m + 1)",
						BySets(classes, connecting))
					trivial := b.Have(
						"so the zero class is the only class of degree m + 1",
						"cohomology(Q', m + 1) = {coboundaries(Q', m + 1)}",
						BySets(single, cochain_complex.CohomologyZeroClass.Read(sub).At(next)))
					b.Show(
						"so the cocycles of degree m + 1 are the coboundaries",
						By(successor, trivial, cochain_complex.CohomologyTrivialIffExact.Read(sub).At(next)))
				})
		}),
})}

// ProjectionIsomorphism — when the subcomplex of a short exact sequence has
// no cohomology in degrees k and k + 1, the projection is an isomorphism on
// cohomology in degree k: its kernel is the image of the one class of the
// subcomplex, the zero class, so it is one-to-one, and it is onto
// (CohomologyProjectionOnto).
var ProjectionIsomorphism = projectionIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "ProjectionIsomorphism",
	Key:  "prop_bc70e1826f865b19",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders: "∀k:num.",
		Hypotheses: []string{
			"cochain_exact_at(Q', k)",
			"cochain_exact_at(Q', k + 1)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(Q, k), " +
			"    cohomology_module(Q'', k), " +
			"    cohomology_map(Q'', p, k))",
	},
		func(a *Argument, S ShortExactCochainComplexesFact[on.R], k *Expr[Nat], acyclic, acyclicNext Fact) {
			sub := ShortExactCochainSubComplex.Read(S)
			middle := ShortExactCochainMiddleComplex.Read(S)
			quotient := ShortExactCochainQuotientComplex.Read(S)
			linear := a.Have(
				"the projection is linear on cohomology",
				"module_homomorphism(R, "+
					"    cohomology_module(Q, k), "+
					"    cohomology_module(Q'', k), "+
					"    cohomology_map(Q'', p, k))",
				By(
					ShortExactCochainProjectionMap.Read(S),
					Read(cochain_complex.CohomologyMapHom, middle, quotient).At(a.TermAs[Fun2[Nat, C, D]]("p"), k)))
			trivial := a.Have(
				"the subcomplex has the zero class alone in degree k",
				"cohomology(Q', k) = {coboundaries(Q', k)}",
				By(acyclic, cochain_complex.CohomologyTrivialIffExact.Read(sub)))
			toZero := a.Have(
				"so the map into the middle sends every class of degree k to the zero class",
				"∀s:set(B). s ∈ cohomology(Q', k) ⇒ cohomology_map(Q, i, k, s) = coboundaries(Q, k)",
				By(
					trivial,
					set_basic.InSing,
					ShortExactCochainInclusionMap.Read(S),
					Read(cochain_complex.CohomologyMapZero, sub, middle).At(a.TermAs[Fun2[Nat, B, C]]("i"), k)))
			injective := a.Have(
				"its kernel is the image of the zero class, so it is one-to-one",
				"injective_on(cohomology(Q, k), cohomology_map(Q'', p, k))",
				By(
					linear,
					CoLongExactMiddle.Read(S).At(k),
					toZero,
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, C]]("Q"), k),
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, D]]("Q''"), k),
					module_homomorphism.ExactAfterZeroInjective))
			a.Show(
				"a one-to-one linear map onto the classes",
				Unfold(module_homomorphism.ModuleIsomorphismDef),
				By(
					linear,
					injective,
					CohomologyProjectionOnto.Read(S).At(k),
					acyclicNext,
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, C]]("Q"), k),
					cochain_complex.CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, D]]("Q''"), k)))
		}),
})}
