// Cocycles and their classes read through representatives: the cocycles of
// a degree are closed under the module operations, the operations of the
// cohomology module are those of representatives, two cocycles have one
// class exactly when their difference is a coboundary, a cochain map keeps
// such differences coboundaries, and a cochain map with no kernel one
// degree up reflects cocycles.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/registry"
)

// CocycleOperations — the cocycles of a degree are closed under addition,
// negation and scaling.
var CocycleOperations = cocycleOperationsThm{family.Add(registry.ProofEntry{
	Name: "CocycleOperations",
	Key:  "prop_2caf056a8e91a720",
	Build: CochainComplex.Law(Statement{
		Binders: "∀n:num. ∀a:A. ∀u v:B.",
		Hypotheses: []string{
			"a ∈ R.carrier",
			"u ∈ cocycles(Q, n)",
			"v ∈ cocycles(Q, n)",
		},
		Conclusion: "Q.add(u, v) ∈ cocycles(Q, n) ∧ " +
			"Q.neg(u) ∈ cocycles(Q, n) ∧ " +
			"Q.smul(a, u) ∈ cocycles(Q, n)",
	},
		func(b *Argument, complexQ Fact, n *Expr[Nat], a *Expr[A], u, v *Expr[B], scalar, uIn, vIn Fact) {
			cocycles := b.Have(
				"the cocycles are a submodule of the degree",
				"submodule(R, complex_module(Q, n), cocycles(Q, n))",
				By(CocyclesSubmodule.Read(complexQ)))
			b.Show(
				"a submodule is closed under the operations",
				SplitConjAll(
					Case(
						"the sum",
						By(uIn, vIn, submodule.SubmoduleAdd.Read(cocycles).AsFact().At(u, v))),
					Case(
						"the negative",
						By(uIn, submodule.SubmoduleNeg.Read(cocycles).AsFact().At(u))),
					Case(
						"the scalar multiple",
						By(scalar, uIn, submodule.SubmoduleSmul.Read(cocycles).AsFact().At(a, u)))))
		}),
})}

// CohomologyClassOperations — the sum, negative and scalar multiple of
// classes in the cohomology module are the classes of the sum, negative
// and scalar multiple of representatives.
var CohomologyClassOperations = cohomologyClassOperationsThm{family.Add(registry.ProofEntry{
	Name: "CohomologyClassOperations",
	Key:  "prop_dde32249f12891cd",
	Build: CochainComplex.Law(Statement{
		Binders: "∀n:num.",
		Conclusion: "(∀u v:B. " +
			"    u ∈ cocycles(Q, n) ∧ v ∈ cocycles(Q, n) ⇒ " +
			"    cohomology_module(Q, n).add(«class»(u), «class»(v)) = «class»(Q.add(u, v))) ∧ " +
			"(∀u:B. u ∈ cocycles(Q, n) ⇒ cohomology_module(Q, n).neg(«class»(u)) = «class»(Q.neg(u))) ∧ " +
			"(∀a:A. ∀u:B. " +
			"    a ∈ R.carrier ∧ u ∈ cocycles(Q, n) ⇒ " +
			"    cohomology_module(Q, n).smul(a, «class»(u)) = «class»(Q.smul(a, u)))",
		Abbrev: Abbrev{
			{Name: "class", Text: "λu:B. left_coset(Q.add, u, coboundaries(Q, n))"},
			{Name: "Z", Text: "restrict_module(complex_module(Q, n), cocycles(Q, n))"},
		},
	},
		func(b *Argument, complexQ Fact, n *Expr[Nat]) {
			R := b.TermAs[RingOps[A]]("R")
			Z := b.TermAs[ModuleOps[A, B]]("«Z»")
			boundaries := b.TermAs[Set[B]]("coboundaries(Q, n)")
			cocycles := b.Have(
				"the cocycles are a module",
				"module_on(R, «Z»)",
				By(
					CochainModules.Read(complexQ),
					CocyclesSubmodule.Read(complexQ),
					submodule.SubmoduleModuleOn.At(
						R, b.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"), b.TermAs[Set[B]]("cocycles(Q, n)"))))
			sub := b.Have(
				"the coboundaries are a submodule of it",
				"submodule(R, «Z», coboundaries(Q, n))",
				By(CoboundariesSubmodule.Read(complexQ)))
			ops := b.Have(
				"the cocycle module computes with the operations of the complex",
				"«Z».add = Q.add ∧ «Z».neg = Q.neg ∧ «Z».smul = Q.smul",
				Simp(
					Fwd(module_record.RestrictModuleDef),
					Fwd(chain_complex.ComplexModuleDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef)),
				Basic())
			quotient := b.Have(
				"the cohomology module is the quotient of the cocycles by the coboundaries",
				"cohomology_module(Q, n) = quotient_module(«Z», coboundaries(Q, n))",
				By(CohomologyModuleDef.At(b.TermAs[ComplexOps[A, B]]("Q"), n)))
			carrier := b.Have(
				"the cocycle module's carrier is the cocycles",
				"«Z».carrier = cocycles(Q, n)",
				Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
				Basic())
			b.Show(
				"the quotient operations are read on representatives",
				SplitConjAll(
					Case(
						"the sum of two classes",
						Derive(func(c *Argument) {
							u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
							c.Show(
								"the quotient adds representatives",
								By(
									c.Assume(),
									cocycles,
									sub,
									ops,
									carrier,
									quotient,
									submodule.QuotientAddCoset.At(R, Z, boundaries, u, v)))
						})),
					Case(
						"the negative of a class",
						Derive(func(c *Argument) {
							u := c.FixAs[B]("u")
							c.Show(
								"the quotient negates representatives",
								By(
									c.Assume(),
									cocycles,
									sub,
									ops,
									carrier,
									quotient,
									submodule.QuotientNegCoset.At(R, Z, boundaries, u)))
						})),
					Case(
						"a scalar multiple of a class",
						Derive(func(c *Argument) {
							a, u := c.FixAs[A]("a"), c.FixAs[B]("u")
							c.Show(
								"the quotient scales representatives",
								By(
									c.Assume(),
									cocycles,
									sub,
									ops,
									carrier,
									quotient,
									submodule.QuotientSmulCoset.At(R, Z, boundaries, a, u)))
						}))))
		}),
})}

// CohomologyClassDifference — two cocycles of one degree have the same
// class exactly when the first minus the second is a coboundary.
var CohomologyClassDifference = cohomologyClassDifferenceThm{family.Add(registry.ProofEntry{
	Name: "CohomologyClassDifference",
	Key:  "prop_d2eedadd5c3f44a2",
	Build: CochainComplex.Law(Statement{
		Binders: "∀n:num. ∀u v:B.",
		Hypotheses: []string{
			"u ∈ cocycles(Q, n)",
			"v ∈ cocycles(Q, n)",
		},
		Conclusion: "left_coset(Q.add, u, coboundaries(Q, n)) = " +
			"left_coset(Q.add, v, coboundaries(Q, n)) ⇔ " +
			"Q.add(u, Q.neg(v)) ∈ coboundaries(Q, n)",
	},
		func(b *Argument, complexQ Fact, n *Expr[Nat], u, v *Expr[B], uIn, vIn Fact) {
			R := b.TermAs[RingOps[A]]("R")
			cocycles := b.Have(
				"the cocycles are a module",
				"module_on(R, restrict_module(complex_module(Q, n), cocycles(Q, n)))",
				By(
					CochainModules.Read(complexQ),
					CocyclesSubmodule.Read(complexQ),
					submodule.SubmoduleModuleOn.At(
						R, b.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"), b.TermAs[Set[B]]("cocycles(Q, n)"))))
			swap := b.Have(
				"the difference may be written with the negative first",
				"Q.add(Q.neg(v), u) = Q.add(u, Q.neg(v))",
				ByChase(Depth(0), cocycles, uIn, vIn))
			criterion := b.Conjuncts(
				CohomologyClassEq.Read(complexQ).At(n),
				"a class is zero exactly for a coboundary",
				"adding a coboundary keeps the class",
				"two classes agree exactly when the cocycles differ by a coboundary")[2]
			b.Show(
				"read the class criterion at v and u",
				By(uIn, vIn, swap, criterion.At(v, u)))
		}),
})}

// CochainMapCoboundaryDifference — a cochain map carries two cochains of a
// degree whose difference is a coboundary to two whose difference is one.
var CochainMapCoboundaryDifference = cochainMapCoboundaryDifferenceThm{family.Add(registry.ProofEntry{
	Name: "CochainMapCoboundaryDifference",
	Key:  "prop_7762c0a4d041ea2f",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀n:num. ∀u v:B.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"u ∈ Q.terms(n)",
			"v ∈ Q.terms(n)",
			"Q.add(u, Q.neg(v)) ∈ coboundaries(Q, n)",
		},
		Conclusion: "Q'.add(f(n)(u), Q'.neg(f(n)(v))) ∈ coboundaries(Q', n)",
	},
		func(
			b *Argument,
			complexQ Fact,
			target *Expr[ComplexOps[A, C]],
			f *Arrow2[Nat, B, C],
			n *Expr[Nat],
			u, v *Expr[B],
			complexTarget, maps, uIn, vIn, boundary Fact,
		) {
			linear := b.Have(
				"the cochain map is linear in degree n",
				"module_homomorphism(R, complex_module(Q, n), complex_module(Q', n), f(n))",
				By(maps, CochainMapDef))
			degree := b.Have(
				"the degree is a module",
				"module_on(R, complex_module(Q, n))",
				By(CochainModules.Read(complexQ)))
			ops := b.Have(
				"the degree modules compute with the operations of the complexes",
				"complex_module(Q, n).add = Q.add ∧ "+
					"complex_module(Q, n).neg = Q.neg ∧ "+
					"complex_module(Q, n).carrier = Q.terms(n) ∧ "+
					"complex_module(Q', n).add = Q'.add ∧ "+
					"complex_module(Q', n).neg = Q'.neg",
				Simp(
					Fwd(chain_complex.ComplexModuleDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModCarrierDef)),
				Basic())
			negative := b.Have(
				"the negative of v is a cochain of degree n",
				"Q.neg(v) ∈ Q.terms(n)",
				By(vIn, ops, group.InvIn.Read(module.AddGroupOn.Read(degree)).AsFact().At(v)))
			difference := b.Have(
				"the map carries the difference to the difference of the images",
				"f(n)(Q.add(u, Q.neg(v))) = Q'.add(f(n)(u), Q'.neg(f(n)(v)))",
				By(
					ops,
					uIn,
					vIn,
					negative,
					module_homomorphism.HomAdd.Read(linear).AsFact().At(u, b.TermAs[B]("Q.neg(v)")),
					module_homomorphism.HomNeg.Read(linear).AsFact().At(v)))
			b.Show(
				"a cochain map keeps coboundaries",
				By(boundary, difference, CochainMapCocycles.Read(complexQ).At(target, f, n), complexTarget, maps))
		}),
})}

// TrivialKernelReflectsCocycle — a cochain map with no kernel in degree
// n + 1 reflects cocycles of degree n: a cochain whose image is a cocycle
// has a coboundary the map sends to zero.
var TrivialKernelReflectsCocycle = trivialKernelReflectsCocycleThm{family.Add(registry.ProofEntry{
	Name: "TrivialKernelReflectsCocycle",
	Key:  "prop_97aa971281ba499e",
	Build: CochainComplex.Law(Statement{
		Binders: "∀P:complex_ops(A, C). ∀f:(num → B → C). ∀n:num. ∀u:B.",
		Hypotheses: []string{
			"cochain_map(Q, P, f)",
			"∀x:B. x ∈ Q.terms(n + 1) ∧ f(n + 1)(x) = P.zero ⇒ x = Q.zero",
			"u ∈ Q.terms(n)",
			"f(n)(u) ∈ cocycles(P, n)",
		},
		Conclusion: "u ∈ cocycles(Q, n)",
	},
		func(
			b *Argument,
			complexQ Fact,
			P *Expr[ComplexOps[A, C]],
			f *Arrow2[Nat, B, C],
			n *Expr[Nat],
			u *Expr[B],
			maps, kernel, uIn, image Fact,
		) {
			R := b.TermAs[RingOps[A]]("R")
			Q := b.TermAs[ComplexOps[A, B]]("Q")
			closed := b.Have(
				"the image of u has zero coboundary",
				"P.d(n)(f(n)(u)) = P.zero",
				BySets(image, CocyclesDef.At(P, n)))
			square := b.Have(
				"so the map sends the coboundary of u to zero",
				"f(n + 1)(Q.d(n)(u)) = P.zero",
				By(uIn, closed, CochainMapSquare.At(R, Q, P, f, n, u), maps))
			next := b.Simplified(GroupPremises(uIn, CochainCoboundaryIn.Read(complexQ).At(n, u)))
			b.Show(
				"with no kernel the coboundary of u is zero",
				BySets(uIn, kernel.At(b.TermAs[B]("Q.d(n)(u)")), next, square, CocyclesDef.At(Q, n)))
		}),
})}
