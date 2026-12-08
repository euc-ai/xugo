// Maps on cohomology read class by class: a cochain map carries classes to
// classes and the zero class to the zero class, two cochain maps inverse on
// the cocycles are inverse bijections of the classes and so an isomorphism
// of the cohomology modules, and a square commuting on the cocycles commutes
// on the classes.

package cochain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CohomologyZeroClass — the zero of a degree is a cocycle, its class is the
// set of coboundaries, and that set is a class.
var CohomologyZeroClass = cohomologyZeroClassThm{family.Add(registry.ProofEntry{
	Name: "CohomologyZeroClass",
	Key:  "prop_34c5a674e302efd4",
	Build: CochainComplex.Law(
		"∀n:num. "+
			"    Q.zero ∈ cocycles(Q, n) ∧ "+
			"    left_coset(Q.add, Q.zero, coboundaries(Q, n)) = coboundaries(Q, n) ∧ "+
			"    coboundaries(Q, n) ∈ cohomology(Q, n)",
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat]) {
			parts := a.Conjuncts(
				CocycleGroup.Read(complexQ).At(n),
				"the cocycles are a group under the addition",
				"the coboundaries are a subgroup of it")
			cocycleGroup, coboundaries := parts[0], parts[1]
			zero := a.Have(
				"the zero is the identity of the cocycle group",
				"Q.zero ∈ cocycles(Q, n)",
				By(group.OneIn.Read(cocycleGroup)))
			coset := a.Have(
				"the class of the identity is the subgroup",
				"left_coset(Q.add, Q.zero, coboundaries(Q, n)) = coboundaries(Q, n)",
				By(
					group.SubgroupSubset.Read(coboundaries),
					group.LeftCosetOneOn.Read(cocycleGroup).At(a.TermAs[Set[B]]("coboundaries(Q, n)"))))
			a.Show(
				"so the coboundaries are the class of a cocycle",
				By(zero, coset, InCohomology.Read(complexQ).At(n, a.TermAs[Set[B]]("coboundaries(Q, n)"))))
		}),
})}

// CohomologyClassEq — two cocycles of one degree have the same class
// exactly when they differ by a coboundary; in particular a cocycle's class
// is the zero class exactly when it is a coboundary, and adding a
// coboundary keeps the class.
var CohomologyClassEq = cohomologyClassEqThm{family.Add(registry.ProofEntry{
	Name: "CohomologyClassEq",
	Key:  "prop_19537c30b79c770f",
	Build: CochainComplex.Law(
		"∀n:num. "+
			"    (∀u:B. "+
			"        u ∈ cocycles(Q, n) ⇒ "+
			"        (left_coset(Q.add, u, coboundaries(Q, n)) = coboundaries(Q, n) ⇔ "+
			"            u ∈ coboundaries(Q, n))) ∧ "+
			"    (∀u v:B. "+
			"        u ∈ cocycles(Q, n) ∧ v ∈ coboundaries(Q, n) ⇒ "+
			"        left_coset(Q.add, Q.add(u, v), coboundaries(Q, n)) = "+
			"        left_coset(Q.add, u, coboundaries(Q, n))) ∧ "+
			"    (∀u v:B. "+
			"        u ∈ cocycles(Q, n) ∧ v ∈ cocycles(Q, n) ⇒ "+
			"        (left_coset(Q.add, u, coboundaries(Q, n)) = left_coset(Q.add, v, coboundaries(Q, n)) ⇔ "+
			"            Q.add(Q.neg(u), v) ∈ coboundaries(Q, n)))",
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat]) {
			parts := a.Conjuncts(
				CocycleGroup.Read(complexQ).At(n),
				"the cocycles are a group under the addition",
				"the coboundaries are a subgroup of it")
			cocycleGroup, coboundaries := parts[0], parts[1]
			boundaries := a.TermAs[Set[B]]("coboundaries(Q, n)")
			a.Do(SplitConjAll(
				Case(
					"a class is the zero class exactly when its cocycle is a coboundary",
					Derive(func(b *Argument) {
						u := b.FixAs[B]("u")
						b.Show(
							"a coset is the subgroup exactly for its members",
							By(
								b.Assume(),
								coboundaries,
								Read(quotient_group.LeftCosetIsSubgroupIffIn, cocycleGroup).At(u, boundaries)))
					})),
				Case(
					"adding a coboundary keeps the class",
					Derive(func(b *Argument) {
						u, v := b.FixAs[B]("u"), b.FixAs[B]("v")
						members := b.Conjuncts(
							b.Assume(),
							"u is a cocycle",
							"v is a coboundary")
						vIn := b.Have(
							"a coboundary is a cocycle",
							"v ∈ cocycles(Q, n)",
							By(members[1], CoboundariesSubsetCocycles.Read(complexQ), set_basic.SubsetDef))
						sum := b.TermAs[B]("Q.add(u, v)")
						sumIn := b.Have(
							"the sum is a cocycle",
							"Q.add(u, v) ∈ cocycles(Q, n)",
							By(members[0], vIn, group.MulIn.Read(cocycleGroup)))
						b.Show(
							"the two cocycles differ by v",
							By(
								members[0],
								members[1],
								vIn,
								sumIn,
								coboundaries,
								Read(group.InvMulCancelLeftOn, cocycleGroup).At(u, v),
								Read(group.LeftCosetEqOn, cocycleGroup).At(u, sum, boundaries)))
					})),
				Case(
					"two classes agree exactly when the cocycles differ by a coboundary",
					Derive(func(b *Argument) {
						u, v := b.FixAs[B]("u"), b.FixAs[B]("v")
						b.Show(
							"the coset criterion in the cocycle group",
							By(b.Assume(), coboundaries, Read(group.LeftCosetEqOn, cocycleGroup).At(u, v, boundaries)))
					})),
			))
		}),
})}

// CohomologyMapClass — a cochain map carries every class of its source to a
// class of its target.
var CohomologyMapClass = cohomologyMapClassThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapClass",
	Key:  "prop_b0014b5cac4e9491",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀n:num. ∀s:set(B).",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"s ∈ cohomology(Q, n)",
		},
		Conclusion: "cohomology_map(Q', f, n, s) ∈ cohomology(Q', n)",
	},
		func(
			a *Argument,
			source Fact,
			target Fact,
			f *Arrow2[Nat, B, C],
			n *Expr[Nat],
			s *Expr[Set[B]],
			hyps Fact,
		) {
			given := a.Conjuncts(
				hyps,
				"f is a cochain map",
				"s is a class of Q")
			u, class := a.ObtainAs[B](
				"s is the class of a cocycle u",
				"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
				By(given[1], InCohomology.Read(source).At(n, s)))
			image := a.Have(
				"f carries u to a cocycle",
				"f(n)(u) ∈ cocycles(Q', n)",
				By(class, given[0], Read(CochainMapCocycles, source, target).At(f, n)))
			a.Show(
				"the image of s is the class of f(n)(u)",
				By(
					class,
					image,
					given[0],
					Read(CohomologyMapCoset, source, target).At(f, n, u),
					InCohomology.Read(target).At(n, a.TermAs[Set[C]]("cohomology_map(Q', f, n, s)"))))
		}),
})}

// CohomologyMapZero — a cochain map carries the zero class to the zero
// class.
var CohomologyMapZero = cohomologyMapZeroThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapZero",
	Key:  "prop_c85748c1a0a1d5b3",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
		},
		Conclusion: "cohomology_map(Q', f, n, coboundaries(Q, n)) = coboundaries(Q', n)",
	},
		func(a *Argument, source Fact, target Fact, f *Arrow2[Nat, B, C], n *Expr[Nat], cochainMap Fact) {
			sourceZero := a.Conjuncts(
				Read(CohomologyZeroClass, source).At(n),
				"the zero of Q is a cocycle",
				"its class is the coboundaries of Q",
				"which are a class of Q")
			targetZero := a.Conjuncts(
				Read(CohomologyZeroClass, target).At(n),
				"the zero of Q' is a cocycle",
				"its class is the coboundaries of Q'",
				"which are a class of Q'")
			linear := a.Have(
				"f(n) is linear",
				"module_homomorphism(R, complex_module(Q, n), complex_module(Q', n), f(n))",
				By(CochainMapHom.Read(cochainMap)))
			a.Show(
				"f(n) keeps the zero, and the zero cochain represents the zero class on both sides",
				By(
					sourceZero[0],
					sourceZero[1],
					targetZero[1],
					cochainMap,
					module_homomorphism.HomZero.Read(linear),
					Read(CohomologyMapCoset, source, target).At(f, n, a.TermAs[B]("Q.zero"))))
		}),
})}

// CohomologyMapRetract — where g undoes f on the cocycles, the map of g on
// cohomology undoes that of f on the classes.
var CohomologyMapRetract = cohomologyMapRetractThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapRetract",
	Key:  "prop_c2acfee933ad827e",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀g:(num → C → B). ∀n:num. ∀s:set(B).",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"cochain_map(Q', Q, g)",
			"∀u:B. u ∈ cocycles(Q, n) ⇒ g(n)(f(n)(u)) = u",
			"s ∈ cohomology(Q, n)",
		},
		Conclusion: "cohomology_map(Q, g, n, cohomology_map(Q', f, n, s)) = s",
	},
		func(
			a *Argument,
			source Fact,
			target Fact,
			f *Arrow2[Nat, B, C],
			g *Arrow2[Nat, C, B],
			n *Expr[Nat],
			s *Expr[Set[B]],
			hyps Fact,
		) {
			given := a.Conjuncts(
				hyps,
				"f is a cochain map",
				"g is a cochain map",
				"g undoes f on the cocycles",
				"s is a class of Q")
			in := given[3]
			u, class := a.ObtainAs[B](
				"s is the class of a cocycle u",
				"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
				By(in, InCohomology.Read(source).At(n, s)))
			image := a.Have(
				"f carries u to a cocycle",
				"f(n)(u) ∈ cocycles(Q', n)",
				By(class, given[0], Read(CochainMapCocycles, source, target).At(f, n)))
			forward := a.Have(
				"f carries s to the class of f(n)(u)",
				"cohomology_map(Q', f, n, s) = left_coset(Q'.add, f(n)(u), coboundaries(Q', n))",
				By(class, given[0], Read(CohomologyMapCoset, source, target).At(f, n, u)))
			a.Show(
				"g carries that class back to the class of g(n)(f(n)(u)), which is u",
				By(
					class,
					image,
					forward,
					given[1],
					given[2].At(u),
					Read(CohomologyMapCoset, target, source).At(g, n, a.TermAs[C]("f(n)(u)"))))
		}),
})}

// CohomologyMapBijective — two cochain maps inverse to each other on the
// cocycles of a degree are inverse bijections of its classes: the map of f
// on cohomology is one-to-one and onto.
var CohomologyMapBijective = cohomologyMapBijectiveThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapBijective",
	Key:  "prop_21c0174571991133",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀g:(num → C → B). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"cochain_map(Q', Q, g)",
			"∀u:B. u ∈ cocycles(Q, n) ⇒ g(n)(f(n)(u)) = u",
			"∀v:C. v ∈ cocycles(Q', n) ⇒ f(n)(g(n)(v)) = v",
		},
		Conclusion: "image(cohomology_map(Q', f, n), cohomology(Q, n)) = cohomology(Q', n) ∧ " +
			"injective_on(cohomology(Q, n), cohomology_map(Q', f, n))",
	},
		func(
			a *Argument,
			source Fact,
			target Fact,
			f *Arrow2[Nat, B, C],
			g *Arrow2[Nat, C, B],
			n *Expr[Nat],
			hyps Fact,
		) {
			given := a.Conjuncts(
				hyps,
				"f is a cochain map",
				"g is a cochain map",
				"g undoes f on the cocycles",
				"f undoes g on the cocycles")
			back := a.Have(
				"g on cohomology undoes f",
				"∀s:set(B). s ∈ cohomology(Q, n) ⇒ cohomology_map(Q, g, n, cohomology_map(Q', f, n, s)) = s",
				By(given[0], given[1], given[2], Read(CohomologyMapRetract, source, target).At(f, g, n)))
			forth := a.Have(
				"f on cohomology undoes g",
				"∀t:set(C). t ∈ cohomology(Q', n) ⇒ cohomology_map(Q', f, n, cohomology_map(Q, g, n, t)) = t",
				By(given[0], given[1], given[3], Read(CohomologyMapRetract, target, source).At(g, f, n)))
			fClass := Read(CohomologyMapClass, source, target).At(f, n)
			gClass := Read(CohomologyMapClass, target, source).At(g, n)
			fₙ := a.TermAs[Fun[Set[B], Set[C]]]("cohomology_map(Q', f, n)")
			classes := a.TermAs[Set[Set[B]]]("cohomology(Q, n)")
			onto := a.Have(
				"every class of Q' is the image of its image under g",
				"image(cohomology_map(Q', f, n), cohomology(Q, n)) = cohomology(Q', n)",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					t := b.FixAs[Set[C]]("t")
					inImage := set_basic.InImage.At(fₙ, classes, t)
					b.Iff()
					b.Forward(
						"the image of a class is a class",
						func(c *Argument, member Fact) {
							s, pre := c.ObtainAs[Set[B]](
								"t is the image of a class s",
								"∃s:set(B). s ∈ cohomology(Q, n) ∧ cohomology_map(Q', f, n, s) = t",
								By(member, inImage))
							c.Show(
								"f carries the class s to a class",
								By(Normalized, pre, given[0], fClass.At(s)))
						})
					b.Backward(
						"a class t is the image of its image under g",
						func(c *Argument, member Fact) {
							back := c.Have(
								"g carries t to a class of Q",
								"cohomology_map(Q, g, n, t) ∈ cohomology(Q, n)",
								By(member, given[1], gClass.At(t)))
							c.Show(
								"and f carries that class back to t",
								By(member, back, forth.At(t), inImage))
						})
				}))
			injective := a.Have(
				"g recovers each class from its image",
				"injective_on(cohomology(Q, n), cohomology_map(Q', f, n))",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(b *Argument) {
					x, y := b.FixAs[Set[B]]("x"), b.FixAs[Set[B]]("y")
					b.Show(
						"apply g to the two equal images",
						By(b.Assume(), back.At(x), back.At(y)))
				}))
			a.Show(
				"f is onto and one-to-one on the classes",
				By(onto, injective))
		}),
})}

// CohomologyMapIsomorphism — two cochain maps inverse to each other on the
// cocycles of a degree give an isomorphism of the cohomology modules of
// that degree: the map of f on cohomology is linear (CohomologyMapHom), and
// one-to-one and onto (CohomologyMapBijective).
var CohomologyMapIsomorphism = cohomologyMapIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapIsomorphism",
	Key:  "prop_d464140ed6aac68e",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀g:(num → C → B). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"cochain_map(Q', Q, g)",
			"∀u:B. u ∈ cocycles(Q, n) ⇒ g(n)(f(n)(u)) = u",
			"∀v:C. v ∈ cocycles(Q', n) ⇒ f(n)(g(n)(v)) = v",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(Q, n), " +
			"    cohomology_module(Q', n), " +
			"    cohomology_map(Q', f, n))",
	},
		func(
			a *Argument,
			source Fact,
			target Fact,
			f *Arrow2[Nat, B, C],
			g *Arrow2[Nat, C, B],
			n *Expr[Nat],
			hyps Fact,
		) {
			given := a.Conjuncts(
				hyps,
				"f is a cochain map",
				"g is a cochain map",
				"g undoes f on the cocycles",
				"f undoes g on the cocycles")
			linear := a.Have(
				"the map of f on cohomology is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q, n), "+
					"    cohomology_module(Q', n), "+
					"    cohomology_map(Q', f, n))",
				Simp(Fwd(CohomologyModuleDef)),
				By(given[0], Read(CohomologyMapHom, source, target).At(f, n)))
			a.Show(
				"a linear map that is one-to-one and onto",
				By(
					linear,
					hyps,
					Read(CohomologyMapBijective, source, target).At(f, g, n),
					module_homomorphism.ModuleIsomorphismDef,
					CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, B]]("Q"), n),
					CohomologyClassCarrier.At(a.TermAs[ComplexOps[A, C]]("Q'"), n)))
		}),
})}

// CohomologyMapSquare — a square of cochain maps that commutes on the
// cocycles of a degree commutes on its classes.
var CohomologyMapSquare = cohomologyMapSquareThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapSquare",
	Key:  "prop_a3378ea89a3547a",
	Build: CochainComplex.Law(Statement{
		Binders: "∀P:complex_ops(A, C). " +
			"∀Q':complex_ops(A, D). " +
			"∀P':complex_ops(A, E). " +
			"∀f:(num → B → C). " +
			"∀g:(num → D → E). " +
			"∀a:(num → B → D). " +
			"∀b:(num → C → E). " +
			"∀n:num. " +
			"∀s:set(B).",
		Hypotheses: []string{
			"cochain_complex(R, P)",
			"cochain_complex(R, Q')",
			"cochain_complex(R, P')",
			"cochain_map(Q, P, f)",
			"cochain_map(Q', P', g)",
			"cochain_map(Q, Q', a)",
			"cochain_map(P, P', b)",
			"∀u:B. u ∈ cocycles(Q, n) ⇒ b(n)(f(n)(u)) = g(n)(a(n)(u))",
			"s ∈ cohomology(Q, n)",
		},
		Conclusion: "cohomology_map(P', b, n, cohomology_map(P, f, n, s)) = " +
			"cohomology_map(P', g, n, cohomology_map(Q', a, n, s))",
	},
		func(
			arg *Argument,
			source Fact,
			top Fact,
			left Fact,
			corner Fact,
			f *Arrow2[Nat, B, C],
			g *Arrow2[Nat, D, E],
			a *Arrow2[Nat, B, D],
			b *Arrow2[Nat, C, E],
			n *Expr[Nat],
			s *Expr[Set[B]],
			hyps Fact,
		) {
			given := arg.Conjuncts(
				hyps,
				"f is a cochain map",
				"g is a cochain map",
				"a is a cochain map",
				"b is a cochain map",
				"the square commutes on the cocycles",
				"s is a class of Q")
			in := given[5]
			u, class := arg.ObtainAs[B](
				"s is the class of a cocycle u",
				"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
				By(in, InCohomology.Read(source).At(n, s)))
			right := arg.Have(
				"along f then b, s goes to the class of b(n)(f(n)(u))",
				"cohomology_map(P', b, n, cohomology_map(P, f, n, s)) = "+
					"left_coset(P'.add, b(n)(f(n)(u)), coboundaries(P', n))",
				By(
					class,
					given[0],
					given[3],
					Read(CochainMapCocycles, source, top).At(f, n),
					Read(CohomologyMapCoset, source, top).At(f, n, u),
					Read(CohomologyMapCoset, top, corner).At(b, n, arg.TermAs[C]("f(n)(u)"))))
			down := arg.Have(
				"along a then g, s goes to the class of g(n)(a(n)(u))",
				"cohomology_map(P', g, n, cohomology_map(Q', a, n, s)) = "+
					"left_coset(P'.add, g(n)(a(n)(u)), coboundaries(P', n))",
				By(
					class,
					given[1],
					given[2],
					Read(CochainMapCocycles, source, left).At(a, n),
					Read(CohomologyMapCoset, source, left).At(a, n, u),
					Read(CohomologyMapCoset, left, corner).At(g, n, arg.TermAs[D]("a(n)(u)"))))
			arg.Show(
				"both routes take the class of one cocycle",
				By(class, right, down, given[4].At(u)))
		}),
})}
