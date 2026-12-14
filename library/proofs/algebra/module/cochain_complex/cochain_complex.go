// Cochain complexes of modules and their cohomology: cocycles and
// coboundaries, the cohomology module, cochain maps and cochain homotopies,
// and the maps they induce on cohomology.

package cochain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ---------------------------------------------------------------------------
// Cochain complexes, cochain maps and their cohomology
// ---------------------------------------------------------------------------

// CochainComplex — `cochain_complex(R, Q)`: modules Q.terms(n) with
// coboundaries Q.d(n) to degree n+1, composing to zero.
var CochainComplex = cochainComplexThm{family.DefineStructure(registry.DefEntry{
	Name: "CochainComplex", Const: "cochain_complex", Type: "ring_ops(A) → complex_ops(A, B) → bool",
	Key:     "prop_63a3120d3a636d46",
	Subject: "Q",
	Equations: []string{
		"∀R:ring_ops(A). ∀Q:complex_ops(A, B). " +
			"    cochain_complex(R, Q) ⇔ " +
			"    (∀n:num. module_on(R, complex_module(Q, n))) ∧ " +
			"    (∀n:num. module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), Q.d(n))) ∧ " +
			"    (∀n:num. ∀u:B. u ∈ Q.terms(n) ⇒ Q.d(n + 1)(Q.d(n)(u)) = Q.zero)",
	},
})}

// CochainModules — every term is a module.
var CochainModules = cochainModulesThm{family.Add(registry.ProofEntry{
	Name:  "CochainModules",
	Key:   "prop_87ad06c019c14b0b",
	Build: CochainComplex.Axiom("∀n:num. module_on(R, complex_module(Q, n))"),
})}

// CochainCoboundaryHom — every coboundary map is a homomorphism.
var CochainCoboundaryHom = cochainCoboundaryHomThm{family.Add(registry.ProofEntry{
	Name: "CochainCoboundaryHom",
	Key:  "prop_afd3bcb48eef390a",
	Build: CochainComplex.Axiom(
		"∀n:num. module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), Q.d(n))"),
})}

// CochainCoboundaryTwice — two coboundaries in a row are zero.
var CochainCoboundaryTwice = cochainCoboundaryTwiceThm{family.Add(registry.ProofEntry{
	Name: "CochainCoboundaryTwice",
	Key:  "prop_b8521afbd8f41276",
	Build: CochainComplex.Axiom(Statement{
		Binders: "∀n:num. ∀u:B.",
		Hypotheses: []string{
			"u ∈ Q.terms(n)",
		},
		Conclusion: "Q.d(n + 1)(Q.d(n)(u)) = Q.zero",
	}),
})}

// CocyclesDef — `cocycles(Q, n)`, the complex record Q: the members
// of Q.terms(n) that Q.d(n) kills.
var CocyclesDef = cocyclesDefThm{family.Define(registry.DefEntry{
	Name: "CocyclesDef", Const: "cocycles", Type: "complex_ops(A, B) → num → set(B)",
	Key: "prop_1c388dc9582f8b34",

	Equations: []string{
		"∀Q:complex_ops(A, B). ∀n:num. cocycles(Q, n) = {u:B | u ∈ Q.terms(n) ∧ Q.d(n)(u) = Q.zero}",
	},
})}

// CocyclesKernel — cocycles are the kernel of the differential at every degree.
var CocyclesKernel = cocyclesKernelThm{family.Add(registry.ProofEntry{
	Name: "CocyclesKernel",
	Key:  "prop_a74ee73a0bca2abd",
	Build: family.Theorem("∀Q:complex_ops(A, B). ∀n:num. "+
		"    cocycles(Q, n) = group_kernel(Q.zero, Q.terms(n), Q.d(n))",
		func(a *Argument, Q *Expr[ComplexOps[A, B]], n *Expr[Nat]) {
			a.Do(Simp(Fwd(CocyclesDef), Fwd(group_homomorphism.GroupKernelDef)), Refl())
		}),
})}

// CoboundariesDef — `coboundaries(Q, n)`: the image of Q.d(n−1), and
// {Q.zero} at degree 0.
var CoboundariesDef = coboundariesDefThm{family.Define(registry.DefEntry{
	Name: "CoboundariesDef", Const: "coboundaries", Type: "complex_ops(A, B) → num → set(B)",
	Key: "prop_8a0bd8a6c63b533b",

	Equations: []string{
		"∀Q:complex_ops(A, B). ∀n:num. " +
			"    coboundaries(Q, n) = COND(n = 0, {Q.zero}, image(Q.d(n - 1), Q.terms(n - 1)))",
	},
})}

// CoboundariesSucc — a successor degree selects the preceding differential's image.
var CoboundariesSucc = coboundariesSuccThm{family.Add(registry.ProofEntry{
	Name: "CoboundariesSucc",
	Key:  "prop_55bac8bd0d70b1d0",
	Build: CochainComplex.Law("∀n:num. coboundaries(Q, n + 1) = image(Q.d(n), Q.terms(n))",
		func(a *Argument, complex CochainComplexFact[on.R], n *Expr[Nat]) {
			// The opened goal has the guard 0 = n + 1; normalized AddEqZero matches this orientation.
			a.Do(Simp(
				Fwd(CoboundariesDef),
				Fwd(nat_monus.AddSubCancel),
				Fwd(MakeFact(a.Ctx().DepNormalized(nat_arith.AddEqZero))),
				Fwd(nat_arith.OneNotZero)), Basic())
		}),
})}

// CocyclesSubmodule — the cocycles of every degree are a submodule of
// the degree's module: they are the kernel of the coboundary map Q.d(n),
// a homomorphism of the degree modules, and a kernel is a submodule of
// its source.
var CocyclesSubmodule = cocyclesSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "CocyclesSubmodule",
	Key:  "prop_ec5d8d4d12a25537",
	Build: CochainComplex.Law("∀n:num. submodule(R, complex_module(Q, n), cocycles(Q, n))",
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat]) {
			hom := a.Have(
				"the coboundary out of degree n is a homomorphism of the degree modules",
				"module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), Q.d(n))",
				By(CochainCoboundaryHom.Read(complexQ)))
			Q := a.TermAs[ComplexOps[A, B]]("Q")
			a.Show(
				"so its kernel, the cocycles of degree n, is a submodule of Q.terms(n)",
				By(module_homomorphism.KernelSubmodule.Read(hom), CocyclesKernel.At(Q, n)))
		}),
})}

// CoboundariesSubsetCocycles — every coboundary is a cocycle: at degree
// 0 the coboundaries are the zero alone, which Q.d(0) kills; at a degree
// m + 1 they are the image of Q.d(m), which Q.d(m + 1) kills, two
// coboundaries in a row being zero.
var CoboundariesSubsetCocycles = coboundariesSubsetCocyclesThm{family.Add(registry.ProofEntry{
	Name: "CoboundariesSubsetCocycles",
	Key:  "prop_b3a16237a56de5a2",
	Build: CochainComplex.Law("∀n:num. coboundaries(Q, n) ⊆ cocycles(Q, n)",
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat]) {
			modules, coboundaryHoms := CochainModules.Read(complexQ), CochainCoboundaryHom.Read(complexQ)
			a.Cases(a.Term("n = 0"))
			a.When(
				"at degree 0 the coboundaries are the zero alone, which Q.d(0) kills",
				func(b *Argument, isZero Fact) {
					b.Do(isZero.Rw(), Unfold(CoboundariesDef), Simp(Fwd(set_order.SingSubset)), Unfold(CocyclesDef))
					zero := b.Have(
						"Q.zero lies in Q.terms(0) and Q.d(0) kills it",
						"Q.zero ∈ Q.terms(0) ∧ Q.d(0)(Q.zero) = Q.zero",
						ByChase(Depth(0), modules, coboundaryHoms))
					b.Show(
						"so the zero is a cocycle",
						BySets(zero))
				})
			a.Otherwise(
				"above degree 0 the coboundaries are the image of Q.d(m), which Q.d(m + 1) kills",
				func(b *Argument, positive Fact) {
					_, isSuc := b.ObtainAs[Nat](
						"a positive degree is a successor",
						"∃m:num. n = m + 1",
						By(positive, nat_arith.NonzeroIsSucc.At(n)))
					b.Do(isSuc.Rw(), Simp(Fwd(CoboundariesSucc.Read(complexQ)), Fwd(CocyclesDef)))
					killed := b.Have(
						"Q.d(m) carries Q.terms(m) into Q.terms(m + 1), and two coboundaries in a row are zero",
						"∀u:B. u ∈ Q.terms(m) ⇒ Q.d(m)(u) ∈ Q.terms(m + 1) ∧ Q.d(m + 1)(Q.d(m)(u)) = Q.zero",
						ByChase(Depth(0), modules, coboundaryHoms, CochainCoboundaryTwice.Read(complexQ)))
					b.Show(
						"so every coboundary is a cocycle",
						BySets(killed))
				})
		}),
})}

// CoboundariesSubmodule — the coboundaries of every degree are a
// submodule of the cocycles: at degree 0 they are the zero submodule, at a
// degree m + 1 the image of the homomorphism Q.d(m), and either way they
// lie in the cocycles.
var CoboundariesSubmodule = coboundariesSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "CoboundariesSubmodule",
	Key:  "prop_568e634053a20fa4",
	Build: CochainComplex.Law(
		"∀n:num. submodule(R, restrict_module(complex_module(Q, n), cocycles(Q, n)), coboundaries(Q, n))",
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat]) {
			inTerms := a.Have(
				"the coboundaries are a submodule of the degree's module",
				"submodule(R, complex_module(Q, n), coboundaries(Q, n))",
				Derive(func(b *Argument) {
					b.Cases(b.Term("n = 0"))
					b.When(
						"at degree 0 they are the zero submodule",
						func(c *Argument, isZero Fact) {
							c.Do(isZero.Rw(), Unfold(CoboundariesDef))
							moduleAtZero := c.Have(
								"Q.terms(0) is a module",
								"module_on(R, complex_module(Q, 0))",
								By(CochainModules.Read(complexQ)))
							c.Show(
								"whose zero submodule is {Q.zero}",
								By(submodule.ZeroSubmodule.Read(moduleAtZero)))
						})
					b.Otherwise(
						"above degree 0 they are the image of a homomorphism",
						func(c *Argument, positive Fact) {
							m, isSuc := c.ObtainAs[Nat](
								"a positive degree is a successor",
								"∃m:num. n = m + 1",
								By(positive, nat_arith.NonzeroIsSucc.At(n)))
							c.Do(isSuc.Rw(), Simp(Fwd(CoboundariesSucc.Read(complexQ))))
							hom := c.Have(
								"the coboundary out of degree m is a homomorphism",
								"module_homomorphism(R, complex_module(Q, m), complex_module(Q, m + 1), Q.d(m))",
								By(CochainCoboundaryHom.Read(complexQ).At(m)))
							c.Show(
								"and the image of a homomorphism is a submodule of its target",
								By(module_homomorphism.ImageSubmodule.Read(hom)))
						})
				}))
			a.Show(
				"lying in the cocycles, they are a submodule of them",
				By(inTerms, CoboundariesSubsetCocycles.Read(complexQ).At(n), submodule.SubmoduleRestrict))
		}),
})}

// CohomologyDef — `cohomology(Q, n)`: the cocycles modulo the
// coboundaries, as cosets.
var CohomologyDef = cohomologyDefThm{family.Define(registry.DefEntry{
	Name: "CohomologyDef", Const: "cohomology", Type: "complex_ops(A, B) → num → set(set(B))",
	Key: "prop_8e30a7ae7db80ca1",

	Equations: []string{
		"∀Q:complex_ops(A, B). ∀n:num. " +
			"    cohomology(Q, n) = left_cosets(Q.add, cocycles(Q, n), coboundaries(Q, n))",
	},
	Deps: []registry.EntryLike{
		CocyclesDef,
		CoboundariesDef,
	},
})}

// InCohomology — a cohomology class is the coset of a cocycle by the
// coboundaries, and the coset of every cocycle is a class: the cocycles
// are a submodule of Q.terms(n), so a module and a group under Q.add,
// and the coboundaries lie in them, so the cosets of the coboundaries by
// the cocycles are read off as the quotient group chapter reads them.
var InCohomology = inCohomologyThm{family.Add(registry.ProofEntry{
	Name: "InCohomology",
	Key:  "prop_b3006f79d9efbd16",
	Build: CochainComplex.Law("∀n:num. ∀s:set(B). "+
		"    s ∈ cohomology(Q, n) ⇔ "+
		"    ∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat], s *Expr[Set[B]]) {
			moduleAtN := a.Have(
				"Q.terms(n) is a module",
				"module_on(R, complex_module(Q, n))",
				By(CochainModules.Read(complexQ)))
			cocyclesModule := a.Have(
				"the cocycles, a submodule of it, are a module",
				"module_on(R, restrict_module(complex_module(Q, n), cocycles(Q, n)))",
				By(submodule.SubmoduleModuleOn.Read(moduleAtN), CocyclesSubmodule.Read(complexQ)))
			// so the cocycles are a group under Q.add, the additive group of their module
			cocyclesGroup := a.Simplified(
				module.AddGroupOn.Read(cocyclesModule),
				Fwd(module_record.ModuleAdditiveGroupDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(chain_complex.ComplexModuleDef))
			a.Show(
				"the coboundaries lie in the cocycles, so a class, a "+
					"coset of them by a cocycle, is the coset of some cocycle",
				Unfold(CohomologyDef),
				By(quotient_group.InLeftCosets.Read(cocyclesGroup), CoboundariesSubsetCocycles.Read(complexQ)))
		}),
})}

// CohomologyModuleDef — the cocycles modulo the coboundaries, as a module record.
var CohomologyModuleDef = cohomologyModuleDefThm{family.Define(registry.DefEntry{
	Name: "CohomologyModuleDef", Const: "cohomology_module",
	Key:  "prop_2694963e101af19a",
	Type: "complex_ops(A, B) → num → module_ops(A, set(B))",
	Equations: []string{
		"∀Q:complex_ops(A, B). ∀n:num. " +
			"    cohomology_module(Q, n) = " +
			"    quotient_module(restrict_module(complex_module(Q, n), cocycles(Q, n)), coboundaries(Q, n))",
	},
	Deps: []registry.EntryLike{CocyclesDef, CoboundariesDef},
})}

// CohomologyClassCarrier — the cohomology module has the classes as its
// carrier and the class of the coboundaries as its zero.
var CohomologyClassCarrier = cohomologyClassCarrierThm{family.Add(registry.ProofEntry{
	Name: "CohomologyClassCarrier",
	Key:  "prop_8af5df6531f5e5fc",
	Build: family.Theorem(Statement{
		Binders: "∀Q:complex_ops(A, B). ∀n:num.",
		Conclusion: "cohomology_module(Q, n).carrier = cohomology(Q, n) ∧ " +
			"cohomology_module(Q, n).zero = coboundaries(Q, n)",
	}, func(a *Argument, Q *Expr[ComplexOps[A, B]], n *Expr[Nat]) {
		a.Show(
			"the quotient module and its cosets have the same carrier",
			Simp(
				Fwd(CohomologyModuleDef),
				Fwd(CohomologyDef),
				Fwd(submodule.QuotientModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(chain_complex.ComplexModuleDef)),
			Basic())
	}),
})}

// CocycleGroup — the cocycles of a degree form a group under the addition
// of the complex, and the coboundaries are a subgroup of it: it is the
// additive group of the cocycles' module, in which the coboundaries are a
// submodule.
var CocycleGroup = cocycleGroupThm{family.Add(registry.ProofEntry{
	Name: "CocycleGroup",
	Key:  "prop_12dd54115d80ace7",
	Build: CochainComplex.Law(Statement{
		Binders:    "∀n:num.",
		Conclusion: "group_on(«cocycleGroup») ∧ subgroup(«cocycleGroup», coboundaries(Q, n))",
		Abbrev:     Abbrev{{Name: "cocycleGroup", Text: "mk_group(Q.add, Q.zero, Q.neg, cocycles(Q, n))"}},
	}, func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat]) {
		moduleAtN := a.Have(
			"Q.terms(n) is a module",
			"module_on(R, complex_module(Q, n))",
			By(CochainModules.Read(complexQ)))
		cocyclesModule := a.Have(
			"the cocycles, a submodule of it, are a module",
			"module_on(R, restrict_module(complex_module(Q, n), cocycles(Q, n)))",
			By(submodule.SubmoduleModuleOn.Read(moduleAtN), CocyclesSubmodule.Read(complexQ)))
		cocyclesGroup := a.Simplified(
			module.AddGroupOn.Read(cocyclesModule),
			Fwd(module_record.ModuleAdditiveGroupDef),
			Fwd(module_record.RestrictModuleDef),
			Fwd(chain_complex.ComplexModuleDef))
		coboundaries := a.Have(
			"the coboundaries are a submodule of the cocycles",
			"submodule(R, restrict_module(complex_module(Q, n), cocycles(Q, n)), coboundaries(Q, n))",
			By(CoboundariesSubmodule.Read(complexQ)))
		coboundariesSubgroup := a.Simplified(
			submodule.SubmoduleSubgroup.Read(coboundaries),
			Fwd(module_record.ModuleAdditiveGroupDef),
			Fwd(module_record.RestrictModuleDef),
			Fwd(chain_complex.ComplexModuleDef))
		a.Show(
			"the additive group of the cocycles' module, the coboundaries a subgroup of it",
			By(cocyclesGroup, coboundariesSubgroup))
	}),
})}

// CochainExactAtDef — `cochain_exact_at(X, m)`: the complex X is exact in
// degree m, every cocycle of degree m a coboundary.
var CochainExactAtDef = cochainExactAtDefThm{family.Define(registry.DefEntry{
	Name:  "CochainExactAtDef",
	Key:   "prop_22249e26652321eb",
	Const: "cochain_exact_at",
	Type:  "complex_ops(A, B) → num → bool",
	Equations: []string{
		"∀X:complex_ops(A, B). ∀m:num. cochain_exact_at(X, m) ⇔ cocycles(X, m) = coboundaries(X, m)",
	},
	Deps: []registry.EntryLike{CocyclesDef, CoboundariesDef},
	Reading: "The coboundaries lie among the cocycles in a cochain complex " +
		"(CoboundariesSubsetCocycles), so exactness asks the converse inclusion; it is " +
		"the cohomology of degree m being the zero class alone (CohomologyTrivialIffExact).",
})}

// CohomologyTrivialIffExact — the cohomology at n is the zero class alone
// exactly when every cocycle is a coboundary: the classes are the cosets of
// the coboundaries in the group of cocycles, and a subgroup has one coset
// exactly when it is the whole group.
var CohomologyTrivialIffExact = cohomologyTrivialIffExactThm{family.Add(registry.ProofEntry{
	Name: "CohomologyTrivialIffExact",
	Key:  "prop_2ff84328043ded0a",
	Build: CochainComplex.Law(
		"∀n:num. (cohomology(Q, n) = {coboundaries(Q, n)} ⇔ cochain_exact_at(Q, n))",
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat]) {
			parts := a.Conjuncts(
				CocycleGroup.Read(complexQ).At(n),
				"the cocycles are a group under the addition",
				"the coboundaries are a subgroup of it")
			cocycleGroup, coboundaries := parts[0], parts[1]
			a.Show(
				"a subgroup has the one coset exactly when it is the whole group",
				Unfold(CohomologyDef),
				Unfold(CochainExactAtDef),
				By(
					coboundaries,
					quotient_group.QuotientTrivialIff.Read(cocycleGroup).At(a.TermAs[Set[B]]("coboundaries(Q, n)"))))
		}),
})}

// CochainMapDef — `cochain_map(Q, Q', f)`, the complex records: f(n):
// Q.terms(n) → Q'.terms(n) are homomorphisms commuting with the coboundaries.
var CochainMapDef = cochainMapDefThm{family.Define(registry.DefEntry{
	Name:     "CochainMapDef",
	Const:    "cochain_map",
	Type:     "ring_ops(A) → complex_ops(A, B) → complex_ops(A, C) → (num → B → C) → bool",
	Key:      "prop_21f4c92fe5dbe17c",
	Implicit: []string{"R"},
	Equations: []string{
		"∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀Q':complex_ops(A, C). ∀f:(num → B → C). " +
			"    cochain_map(R, Q, Q', f) ⇔ " +
			"    (∀n:num. module_homomorphism(R, complex_module(Q, n), complex_module(Q', n), f(n))) ∧ " +
			"    (∀n:num. ∀u:B. u ∈ Q.terms(n) ⇒ f(n + 1)(Q.d(n)(u)) = Q'.d(n)(f(n)(u)))",
	},
})}

// CochainMapHom — every component is a module homomorphism.
var CochainMapHom = cochainMapHomThm{family.Add(registry.ProofEntry{
	Name: "CochainMapHom",
	Key:  "prop_8fdc0dd46b24f2bf",
	Build: CochainMapDef.Entry().Conjunct(
		"∀n:num. module_homomorphism(R, complex_module(Q, n), complex_module(Q', n), f(n))"),
})}

// CochainMapSquare — each differential square commutes on its source.
var CochainMapSquare = cochainMapSquareThm{family.Add(registry.ProofEntry{
	Name: "CochainMapSquare",
	Key:  "prop_2e8def84703537ce",
	Build: CochainMapDef.Entry().Conjunct(Statement{
		Binders: "∀n:num. ∀u:B.",
		Hypotheses: []string{
			"u ∈ Q.terms(n)",
		},
		Conclusion: "f(n + 1)(Q.d(n)(u)) = Q'.d(n)(f(n)(u))",
	}),
})}

// CochainMapIdentity — the identity of a cochain complex is a cochain map:
// each component is the identity of a module, and both sides of each
// square are the coboundary.
var CochainMapIdentity = cochainMapIdentityThm{family.Add(registry.ProofEntry{
	Name: "CochainMapIdentity",
	Key:  "prop_43f0b498834af054",
	Build: CochainComplex.Law("cochain_map(R, Q, Q, (λn:num. λx:B. x))",
		func(a *Argument, complexQ CochainComplexFact[on.R]) {
			a.Show(
				"each component is the identity of a module, and each square reads Q.d(n)(u) on both sides",
				Unfold(CochainMapDef),
				Unfold(module_homomorphism.ModuleHomomorphismDef),
				By(CochainModules.Read(complexQ)))
		}),
})}

// CochainMapCompose — cochain maps compose: each component of the
// composite is linear, and its square is f's square followed by g's.
var CochainMapCompose = cochainMapComposeThm{family.Add(registry.ProofEntry{
	Name: "CochainMapCompose",
	Key:  "prop_d0e6dbc54be26195",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀Q':complex_ops(A, C). " +
			"∀Q'':complex_ops(A, D). " +
			"∀f:(num → B → C). " +
			"∀g:(num → C → D).",
		Hypotheses: []string{
			"cochain_map(R, Q, Q', f)",
			"cochain_map(R, Q', Q'', g)",
		},
		Conclusion: "cochain_map(R, Q, Q'', λn:num. λx:B. g(n)(f(n)(x)))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			Q *Expr[ComplexOps[A, B]],
			Qʹ *Expr[ComplexOps[A, C]],
			Qʺ *Expr[ComplexOps[A, D]],
			f *Arrow2[Nat, B, C],
			g *Arrow2[Nat, C, D],
			maps Fact,
		) {
			given := a.Conjuncts(
				maps,
				"f is a cochain map",
				"g is a cochain map")
			cochainF, cochainG := given[0], given[1]
			linear := a.Have(
				"each component of the composite is linear",
				"∀n:num. module_homomorphism(R, complex_module(Q, n), complex_module(Q'', n), λx:B. g(n)(f(n)(x)))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					composite := b.Have(
						"g(n) ∘ f(n) is linear",
						"module_homomorphism(R, complex_module(Q, n), complex_module(Q'', n), g(n) ∘ f(n))",
						By(
							module_homomorphism.HomCompose,
							CochainMapHom.Read(cochainF).At(n),
							CochainMapHom.Read(cochainG).At(n)))
					b.Show(
						"g(n) ∘ f(n) is λx. g(n)(f(n)(x)) read pointwise",
						composite.Simp(Fwd(functions.ComposeApply)),
						By(composite))
				}))
			squares := a.Have(
				"the composite commutes with the coboundaries",
				"∀n:num. ∀u:B. u ∈ Q.terms(n) ⇒ g(n + 1)(f(n + 1)(Q.d(n)(u))) = Q''.d(n)(g(n)(f(n)(u)))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					u := b.FixAs[B]("u")
					inQ := b.Assume()
					linearF := b.Have(
						"f(n) is linear",
						"module_homomorphism(R, complex_module(Q, n), complex_module(Q', n), f(n))",
						By(CochainMapHom.Read(cochainF).At(n)))
					b.Show(
						"f's square at u, then g's at f(n)(u), which lies in Q'.terms(n)",
						By(
							CochainMapSquare.Read(cochainF).At(n, u),
							CochainMapSquare.Read(cochainG).At(n, b.TermAs[C]("f(n)(u)")),
							module_homomorphism.HomIn.Read(linearF).At(proof.MemberOf(u, inQ))))
				}))
			a.Show(
				"both clauses of a cochain map",
				By(CochainMapDef, linear, squares))
		}),
})}

// CochainMapInverse — maps g(n) of the terms of Q' back to those of Q,
// inverse to a cochain map f in every degree, form a cochain map: in each
// degree g(n) is linear as the inverse of the linear f(n)
// (module_homomorphism.HomTwoSidedInverse), and Q'.d(n)(u) is
// Q'.d(n)(f(n)(g(n)(u))), which f's square writes f(n + 1)(Q.d(n)(g(n)(u))),
// so g(n + 1) takes it to Q.d(n)(g(n)(u)).
var CochainMapInverse = cochainMapInverseThm{family.Add(registry.ProofEntry{
	Name: "CochainMapInverse",
	Key:  "prop_e3bda461e42e3a9e",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀g:(num → C → B).",
		Hypotheses: []string{
			"cochain_map(Q, Q', f)",
			"∀n:num. ∀v:C. v ∈ Q'.terms(n) ⇒ g(n)(v) ∈ Q.terms(n)",
			"∀n:num. ∀u:B. u ∈ Q.terms(n) ⇒ g(n)(f(n)(u)) = u",
			"∀n:num. ∀v:C. v ∈ Q'.terms(n) ⇒ f(n)(g(n)(v)) = v",
		},
		Conclusion: "cochain_map(Q', Q, g)",
	}, func(
		a *Argument,
		complexQ CochainComplexFact[on.R],
		Qʹ *Expr[ComplexOps[A, C]],
		f *Arrow2[Nat, B, C],
		g *Arrow2[Nat, C, B],
		hyps Fact,
	) {
		given := a.Conjuncts(
			hyps,
			"f is a cochain map",
			"g carries terms to terms",
			"g undoes f",
			"f undoes g")
		cochainF, into, left, right := given[0], given[1], given[2], given[3]
		a.Show(
			"g is linear in each degree and commutes with the coboundaries",
			Simp(Fwd(CochainMapDef)),
			SplitConj(
				Case(
					"in each degree g is the inverse of the linear f(n)",
					a.ForEach(func(n *Expr[Nat]) Action {
						return By(
							CochainMapHom.Read(cochainF).At(n),
							into.At(n),
							left.At(n),
							right.At(n),
							module_homomorphism.HomTwoSidedInverse)
					})),
				Case(
					"g commutes with the coboundaries",
					Derive(func(b *Argument) {
						n, u := b.FixAs[Nat]("n"), b.FixAs[C]("u")
						term := b.Assume()
						gu := b.TermAs[B]("g(n)(u)")
						back := b.Have(
							"g(n)(u) is a term of Q",
							"g(n)(u) ∈ Q.terms(n)",
							By(term, into.At(n, u)))
						image := b.Have(
							"so is its coboundary, in degree n + 1",
							"Q.d(n)(g(n)(u)) ∈ Q.terms(n + 1)",
							ByChase(Depth(0), back, CochainModules.Read(complexQ), CochainCoboundaryHom.Read(complexQ)))
						b.Show(
							"f(n + 1) carries Q.d(n)(g(n)(u)) to Q'.d(n)(u), and g(n + 1) undoes f(n + 1)",
							By(
								term,
								back,
								right.At(n, u),
								CochainMapSquare.Read(cochainF).At(n, gu),
								image,
								left.At(b.TermAs[Nat]("n + 1"), b.TermAs[B]("Q.d(n)(g(n)(u))"))))
					}))))
	}),
})}

// CochainHomotopyDef — `cochain_homotopy(Q, Q', f, g, h)`:
// h(n+1): Q.terms(n+1) → Q'.terms(n) with f − g = Q'.d ∘ h + h ∘ Q.d in every degree
// (and f − g = h ∘ Q.d at degree 0, where no coboundary comes in).
var CochainHomotopyDef = cochainHomotopyDefThm{family.Define(registry.DefEntry{
	Name:  "CochainHomotopyDef",
	Const: "cochain_homotopy",
	Type: "ring_ops(A) → " +
		"complex_ops(A, B) → " +
		"complex_ops(A, C) → " +
		"(num → B → C) → " +
		"(num → B → C) → " +
		"(num → B → C) → " +
		"bool",
	Key:      "prop_e8903bcbc0cce03",
	Implicit: []string{"R"},
	Equations: []string{
		"∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀Q':complex_ops(A, C). ∀f g h:(num → B → C). " +
			"    cochain_homotopy(R, Q, Q', f, g, h) ⇔ " +
			"    (∀n:num. " +
			"        module_homomorphism(R, complex_module(Q, n + 1), complex_module(Q', n), h(n + 1))) ∧ " +
			"    (∀n:num. ∀u:B. " +
			"        u ∈ Q.terms(n + 1) ⇒ " +
			"        Q'.add(f(n + 1)(u), Q'.neg(g(n + 1)(u))) = " +
			"        Q'.add(Q'.d(n)(h(n + 1)(u)), h(n + 2)(Q.d(n + 1)(u)))) ∧ " +
			"    (∀u:B. u ∈ Q.terms(0) ⇒ Q'.add(f(0)(u), Q'.neg(g(0)(u))) = h(1)(Q.d(0)(u)))",
	},
})}

// CochainHomotopyEquivalenceDef — `cochain_homotopy_equivalence(R, Q, Q',
// f, g)`: f: Q → Q' and g: Q' → Q are cochain maps whose two composites,
// taken degree by degree, are each cochain homotopic to the identity. The
// inverse g is part of the data, as in chain_homotopy_equivalence.
var CochainHomotopyEquivalenceDef = cochainHomotopyEquivalenceDefThm{family.Define(registry.DefEntry{
	Name: "CochainHomotopyEquivalenceDef", Const: "cochain_homotopy_equivalence",
	Key: "prop_12d8d9f3eefbc32c",
	Type: "ring_ops(A) → " +
		"complex_ops(A, B) → " +
		"complex_ops(A, C) → " +
		"(num → B → C) → " +
		"(num → C → B) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀Q':complex_ops(A, C). " +
			"∀f:(num → B → C). " +
			"∀g:(num → C → B). " +
			"    cochain_homotopy_equivalence(R, Q, Q', f, g) ⇔ " +
			"    cochain_map(R, Q, Q', f) ∧ " +
			"    cochain_map(R, Q', Q, g) ∧ " +
			"    (∃k:(num → B → B). " +
			"        cochain_homotopy(R, Q, Q, (λn:num. λx:B. g(n)(f(n)(x))), (λn:num. λx:B. x), k)) ∧ " +
			"    (∃l:(num → C → C). " +
			"        cochain_homotopy(R, Q', Q', (λn:num. λy:C. f(n)(g(n)(y))), (λn:num. λy:C. y), l))",
	},
	Deps: []registry.EntryLike{CochainMapDef, CochainHomotopyDef},
	Reading: "The mirror of chain_homotopy_equivalence: the homotopies are " +
		"existential and the inverse is an argument. No hypothesis makes Q or Q' a " +
		"cochain complex; the laws that read cohomology take cochain_complex beside it.",
})}

// CohomologyMapDef — `cohomology_map(Q, f, n, s)`, the target complex record Q: the image of a cohomology class under a cochain map, no
// representative chosen.
var CohomologyMapDef = cohomologyMapDefThm{family.Define(registry.DefEntry{
	Name:  "CohomologyMapDef",
	Const: "cohomology_map",
	Type:  "complex_ops(A, C) → (num → B → C) → num → set(B) → set(C)",
	Key:   "prop_145e6f0375809868",

	Equations: []string{
		"∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀n:num. ∀s:set(B). " +
			"    cohomology_map(Q', f, n, s) = set_mul(Q'.add, image(f(n), s), coboundaries(Q', n))",
	},
	Deps: []registry.EntryLike{
		CoboundariesDef,
	},
})}

// CohomologyModuleOn — cohomology is a module: the cocycles, a submodule of
// Q.terms(n), are a module, the coboundaries a submodule of it, and the
// quotient of a module by a submodule is a module.
var CohomologyModuleOn = cohomologyModuleOnThm{family.Add(registry.ProofEntry{
	Name: "CohomologyModuleOn",
	Key:  "prop_ebe12c66b4a40906",
	Build: CochainComplex.Law("∀n:num. module_on(R, cohomology_module(Q, n))",
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat]) {
			moduleAtN := a.Have(
				"Q.terms(n) is a module",
				"module_on(R, complex_module(Q, n))",
				By(CochainModules.Read(complexQ)))
			cocyclesModule := a.Have(
				"the cocycles, a submodule of it, are a module",
				"module_on(R, restrict_module(complex_module(Q, n), cocycles(Q, n)))",
				By(submodule.SubmoduleModuleOn.Read(moduleAtN), CocyclesSubmodule.Read(complexQ)))
			a.Show(
				"so the cohomology, the quotient of the cocycles by "+
					"the coboundaries, a submodule of them, is a module",
				Unfold(CohomologyModuleDef),
				By(submodule.QuotientModuleOn.Read(cocyclesModule), CoboundariesSubmodule.Read(complexQ)))
		}),
})}

// CochainMapCocycles — a cochain map carries cocycles to cocycles and
// coboundaries to coboundaries: the square f(m + 1) ∘ Q.d(m) = Q'.d(m) ∘ f(m)
// turns a member Q.d(n) kills into one Q'.d(n) kills and a value of Q.d(m)
// into a value of Q'.d(m), and at degree 0, where the coboundaries are the
// zero alone, f(0) sends the zero of Q to the zero of Q'.
var CochainMapCocycles = cochainMapCocyclesThm{family.Add(registry.ProofEntry{
	Name: "CochainMapCocycles",
	Key:  "prop_50d52ab2bbdb70a0",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
		},
		Conclusion: "(∀u:B. u ∈ cocycles(Q, n) ⇒ f(n)(u) ∈ cocycles(Q', n)) ∧ " +
			"(∀u:B. u ∈ coboundaries(Q, n) ⇒ f(n)(u) ∈ coboundaries(Q', n))",
	},
		func(
			a *Argument,
			sourceComplex Fact,
			targetComplex CochainComplexFact[on.R],
			_ *Arrow2[Nat, B, C],
			n *Expr[Nat],
			cochainMap Fact,
		) {
			clauses := []Fact{Read(CochainMapHom, cochainMap), Read(CochainMapSquare, cochainMap)}
			homs, square := clauses[0], clauses[1]
			modules, targetModules := CochainModules.Read(sourceComplex), CochainModules.Read(targetComplex)
			coboundaryHoms, targetCoboundaryHoms :=
				CochainCoboundaryHom.Read(sourceComplex), CochainCoboundaryHom.Read(targetComplex)
			a.Do(SplitConj(
				Case(
					"a cocycle goes to a cocycle",
					Unfold(CocyclesDef),
					Derive(func(b *Argument) {
						b.FixAs[B]("u")
						cocycle := b.Assume()
						opened := b.Have(
							"u lies in Q.terms(n) and Q.d(n) kills it",
							"u ∈ Q.terms(n) ∧ Q.d(n)(u) = Q.zero",
							BySets(cocycle))
						mappedCocycle := b.Have(
							"f(n)(u) lies in Q'.terms(n), and Q'.d(n)(f(n)(u)) "+
								"= f(n + 1)(Q.d(n)(u)) = f(n + 1)(Q.zero) = Q'.zero",
							"f(n)(u) ∈ Q'.terms(n) ∧ Q'.d(n)(f(n)(u)) = Q'.zero",
							ByChase(Depth(0), modules, targetModules, coboundaryHoms, homs, square, opened))
						b.Show(
							"so f(n)(u) is a cocycle of Q'",
							BySets(mappedCocycle))
					})),
				Case(
					"a coboundary goes to a coboundary",
					Derive(func(b *Argument) {
						b.Cases(b.Term("n = 0"))
						b.When(
							"at degree 0 the coboundaries are {Q.zero}, and f(0) keeps zero",
							func(c *Argument, isZero Fact) {
								c.Do(isZero.Rw(), Unfold(CoboundariesDef), Simp(
									Fwd(set_basic.InSing.Inst[B]()),
									Fwd(set_basic.InSing.Inst[C]())))
								c.FixAs[B]("u")
								coboundary := c.Assume()
								c.Show(
									"u = Q.zero, and f(0)(Q.zero) = Q'.zero",
									ByChase(Depth(0), modules, targetModules, homs, coboundary))
							})
						b.Otherwise(
							"above degree 0 the coboundaries are the image of "+
								"Q.d(m), and f(m + 1)(Q.d(m)(v)) = Q'.d(m)(f(m)(v))",
							func(c *Argument, positive Fact) {
								_, isSuc := c.ObtainAs[Nat](
									"a positive degree is a successor",
									"∃m:num. n = m + 1",
									By(positive, nat_arith.NonzeroIsSucc.At(n)))
								c.Do(isSuc.Rw(), Simp(
									Fwd(Read(CoboundariesSucc, sourceComplex)),
									Fwd(Read(CoboundariesSucc, targetComplex))))
								c.FixAs[B]("u")
								coboundary := c.Assume()
								c.Show(
									"f(m + 1)(u) = Q'.d(m)(f(m)(v)) lies in the image of Q'.d(m)",
									ByChase(
										Depth(0),
										modules,
										targetModules,
										coboundaryHoms,
										targetCoboundaryHoms,
										homs,
										square,
										coboundary))
							})
					})),
			))
		}),
})}

// CohomologyMapCoset — write N and N' for the two coboundary submodules
// at n. They are zero submodules at degree 0 and differential images in
// positive degree. CochainMapCocycles gives f(n)(N) ⊆ N', and f(n) is an
// additive group homomorphism. ImageLeftCosetMul then identifies
// f(n)(u + N) + N' with f(n)(u) + N'.
var CohomologyMapCoset = cohomologyMapCosetThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapCoset",
	Key:  "prop_d876027393affe50",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀n:num. ∀u:B.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"u ∈ cocycles(Q, n)",
		},
		Conclusion: "cohomology_map(Q', f, n, left_coset(Q.add, u, coboundaries(Q, n))) = " +
			"left_coset(Q'.add, f(n)(u), coboundaries(Q', n))",
	},
		func(
			a *Argument,
			sourceComplex Fact,
			targetComplex Fact,
			f *Arrow2[Nat, B, C],
			n *Expr[Nat],
			u *Expr[B],
			hyps Fact,
		) {
			given := a.Conjuncts(
				hyps,
				"f is a cochain map",
				"u is a cocycle of Q")
			homs := Read(CochainMapHom, given[0])
			modules, targetModules := CochainModules.Read(sourceComplex), CochainModules.Read(targetComplex)
			coboundaryHoms, targetCoboundaryHoms :=
				CochainCoboundaryHom.Read(sourceComplex), CochainCoboundaryHom.Read(targetComplex)
			uIn := a.Have(
				"u lies in Q.terms(n)",
				"u ∈ Q.terms(n)",
				BySets(a.Unfolded(given[1], CocyclesDef)))

			coboundarySubmodules := a.Conjuncts(
				a.Have(
					"the coboundaries in both complexes are submodules",
					"submodule(R, complex_module(Q, n), coboundaries(Q, n)) ∧ "+
						"submodule(R, complex_module(Q', n), coboundaries(Q', n))",
					Derive(func(b *Argument) {
						b.Cases(b.Term("n = 0"))
						b.When(
							"at degree 0 the coboundaries are the zero submodules",
							func(c *Argument, isZero Fact) {
								c.Do(isZero.Rw(), Unfold(CoboundariesDef))
								zero := c.TermAs[Nat]("0")
								source := c.Have(
									"Q at degree 0 is a module",
									"module_on(R, complex_module(Q, 0))",
									By(modules.At(zero)))
								target := c.Have(
									"and so is Q' at degree 0",
									"module_on(R, complex_module(Q', 0))",
									By(targetModules.At(zero)))
								c.Show(
									"the zero alone is a submodule in each module",
									By(submodule.ZeroSubmodule.Read(source), submodule.ZeroSubmodule.Read(target)))
							})
						b.Otherwise(
							"in a positive degree the coboundaries are the images of the preceding differentials",
							func(c *Argument, positive Fact) {
								m, isSuc := c.ObtainAs[Nat](
									"a positive degree is a successor",
									"∃m:num. n = m + 1",
									By(positive, nat_arith.NonzeroIsSucc.At(n)))
								c.Do(isSuc.Rw(), Simp(
									Fwd(Read(CoboundariesSucc, sourceComplex)),
									Fwd(Read(CoboundariesSucc, targetComplex))))
								source := c.Have(
									"Q.d(m) is a homomorphism of the degree modules",
									"module_homomorphism(R, complex_module(Q, m), complex_module(Q, m + 1), Q.d(m))",
									By(coboundaryHoms.At(m)))
								target := c.Have(
									"and so is Q'.d(m)",
									"module_homomorphism(R, complex_module(Q', m), complex_module(Q', m + 1), Q'.d(m))",
									By(targetCoboundaryHoms.At(m)))
								c.Show(
									"so their images are submodules of their target modules",
									By(
										module_homomorphism.ImageSubmodule.Read(source),
										module_homomorphism.ImageSubmodule.Read(target)))
							})
					})),
				"the source coboundaries form a submodule",
				"the target coboundaries form a submodule")
			additiveHom := a.Have(
				"f(n) is an additive group homomorphism",
				"group_homomorphism(mk_group(Q.add, Q.zero, Q.neg, Q.terms(n)), "+
					"    mk_group(Q'.add, Q'.zero, Q'.neg, Q'.terms(n)), "+
					"    f(n))",
				Derive(func(b *Argument) {
					hom := b.Have(
						"f(n) is a homomorphism of the degree modules",
						"module_homomorphism(R, complex_module(Q, n), complex_module(Q', n), f(n))",
						By(homs.At(n)))
					additive := b.Simplified(
						module_homomorphism.HomGroup.Read(hom),
						Fwd(module_record.ModuleAdditiveGroupDef))
					b.Show(
						"so it is one of their additive groups",
						By(additive))
				}))
			sourceSubgroup := a.Simplified(
				submodule.SubmoduleSubgroup.Read(coboundarySubmodules[0]),
				Fwd(module_record.ModuleAdditiveGroupDef))
			targetSubgroup := a.Simplified(
				submodule.SubmoduleSubgroup.Read(coboundarySubmodules[1]),
				Fwd(module_record.ModuleAdditiveGroupDef))
			subgroups := a.Have(
				"the two coboundary submodules are additive subgroups",
				"subgroup(mk_group(Q.add, Q.zero, Q.neg, Q.terms(n)), coboundaries(Q, n)) ∧ "+
					"subgroup(mk_group(Q'.add, Q'.zero, Q'.neg, Q'.terms(n)), coboundaries(Q', n))",
				By(sourceSubgroup, targetSubgroup))
			mapsCoboundaries := a.Have(
				"f(n) carries source coboundaries to target coboundaries",
				"∀v:B. v ∈ coboundaries(Q, n) ⇒ f(n)(v) ∈ coboundaries(Q', n)",
				By(Read(CochainMapCocycles, sourceComplex, targetComplex).At(f, n), given[0]))
			a.Show(
				"the image coset enlarged by the target coboundaries is the coset of f(n)(u)",
				Simp(Fwd(CohomologyMapDef)),
				By(
					quotient_group.ImageLeftCosetMul.Read(additiveHom).At(
						a.TermAs[Set[B]]("coboundaries(Q, n)"),
						a.TermAs[Set[C]]("coboundaries(Q', n)"),
						proof.MemberOf(u, uIn)),
					subgroups,
					mapsCoboundaries))
		}),
})}

// CohomologyMapHom — the map a cochain map induces on cohomology is a
// homomorphism of the cohomology modules: f(n) restricts to a homomorphism of
// the cocycle modules, whose graph induces one of their quotients by the
// coboundaries.
var CohomologyMapHom = cohomologyMapHomThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapHom",
	Key:  "prop_5811fb468691d7f4",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
		},
		Conclusion: "module_homomorphism(R, " +
			"    cohomology_module(Q, n), " +
			"    cohomology_module(Q', n), " +
			"    cohomology_map(Q', f, n))",
	},
		func(
			a *Argument,
			complexQ CochainComplexFact[on.R],
			Qʹ *Expr[ComplexOps[A, C]],
			f *Arrow2[Nat, B, C],
			n *Expr[Nat],
			complexQʹ CochainComplexFact[on.R],
			cochainMap Fact,
		) {
			onCocycles := a.Have(
				"f(n), carrying cocycles to cocycles, restricts to a homomorphism of the cocycle modules",
				"module_homomorphism(R, "+
					"    restrict_module(complex_module(Q, n), cocycles(Q, n)), "+
					"    restrict_module(complex_module(Q', n), cocycles(Q', n)), "+
					"    f(n))",
				By(
					module_homomorphism.HomRestrict,
					CochainMapHom.Read(cochainMap),
					CocyclesSubmodule.Read(complexQ),
					CocyclesSubmodule.Read(complexQʹ),
					cochainMap,
					Read(CochainMapCocycles, complexQ, complexQʹ).At(f, n)))
			total := a.Have(
				"every cocycle of Q has its image among the cocycles of Q'",
				"∀u:B. u ∈ cocycles(Q, n) ⇒ ∃v:C. v ∈ cocycles(Q', n) ∧ f(n)(u) = v",
				a.ForEach(func(u *Expr[B]) Action {
					return By(module_homomorphism.HomIn.Read(onCocycles).AsFact().At(u))
				}))
			sums := a.Have(
				"the images of two cocycles add to the image of their sum",
				Statement{
					Binders: "∀u v:B. ∀x y:C.",
					Hypotheses: []string{
						"u ∈ cocycles(Q, n)",
						"v ∈ cocycles(Q, n)",
						"x ∈ cocycles(Q', n)",
						"y ∈ cocycles(Q', n)",
						"f(n)(u) = x",
						"f(n)(v) = y",
					},
					Conclusion: "f(n)(Q.add(u, v)) = Q'.add(x, y)",
				},
				Derive(func(b *Argument) {
					u, v := b.FixAs[B]("u"), b.FixAs[B]("v")
					b.Show(
						"f(n) is additive on the cocycles",
						By(Normalized, module_homomorphism.HomAdd.Read(onCocycles).AsFact().At(u, v)))
				}))
			multiples := a.Have(
				"and the image of a multiple of a cocycle is the multiple of its image",
				Statement{
					Binders: "∀c:A. ∀u:B. ∀v:C.",
					Hypotheses: []string{
						"c ∈ R.carrier",
						"u ∈ cocycles(Q, n)",
						"v ∈ cocycles(Q', n)",
						"f(n)(u) = v",
					},
					Conclusion: "f(n)(Q.smul(c, u)) = Q'.smul(c, v)",
				},
				Derive(func(b *Argument) {
					c, u := b.FixAs[A]("c"), b.FixAs[B]("u")
					b.Show(
						"f(n) is linear on the cocycles",
						By(Normalized, module_homomorphism.HomSmul.Read(onCocycles).AsFact().At(c, u)))
				}))
			cosets := a.Have(
				"the map on cohomology sends the class of a cocycle to the class of its image",
				Statement{
					Binders: "∀u:B. ∀v:C.",
					Hypotheses: []string{
						"u ∈ cocycles(Q, n)",
						"v ∈ cocycles(Q', n)",
						"f(n)(u) = v",
					},
					Conclusion: "cohomology_map(Q', f, n, left_coset(Q.add, u, coboundaries(Q, n))) = " +
						"left_coset(Q'.add, v, coboundaries(Q', n))",
				},
				a.ForEach(func(u *Expr[B]) Action {
					return By(Read(CohomologyMapCoset, complexQ, complexQʹ).At(f, n, u), cochainMap)
				}))
			a.Show(
				"so the graph of f(n) on the cocycles induces a "+
					"homomorphism of their quotients by the coboundaries",
				Unfold(CohomologyModuleDef),
				By(
					module_homomorphism.HomSource.Read(onCocycles),
					module_homomorphism.HomTarget.Read(onCocycles),
					CoboundariesSubmodule.Read(complexQ),
					CoboundariesSubmodule.Read(complexQʹ),
					total,
					sums,
					multiples,
					cosets,
					Where(
						module_homomorphism.QuotientRelationHom,
						"T",
						a.TermAs[Fun2[B, C, Bool]]("λu:B. λv:C. f(n)(u) = v"))))
		}),
})}

// HomotopicSameCohomologyMap — cochain-homotopic cochain maps induce
// the same map on cohomology. A class is u + N with u a cocycle and N
// the coboundaries of Q at n, and each map carries it to the class of
// its value at u, so what is to be shown is that f(n)(u) − g(n)(u) lies
// in the coboundaries of Q'. Above degree 0 the homotopy makes it
// Q'.d(n − 1)(h(n)(u)) + h(n + 1)(Q.d(n)(u)), and Q.d(n) kills the
// cocycle u, so it is the coboundary Q'.d(n − 1)(h(n)(u)); at degree 0
// it is h(1)(Q.d(0)(u)), zero for the same reason.
var HomotopicSameCohomologyMap = homotopicSameCohomologyMapThm{family.Add(registry.ProofEntry{
	Name: "HomotopicSameCohomologyMap",
	Key:  "prop_90e19237469f2aa1",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f g h:(num → B → C). ∀n:num. ∀s:set(B).",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"cochain_map(Q, Q', g)",
			"cochain_homotopy(Q, Q', f, g, h)",
			"s ∈ cohomology(Q, n)",
		},
		Conclusion: "cohomology_map(Q', f, n, s) = cohomology_map(Q', g, n, s)",
	},
		func(
			a *Argument,
			sourceComplex Fact,
			targetComplex CochainComplexFact[on.R],
			f, g, _ *Arrow2[Nat, B, C],
			hyps Fact,
			n *Expr[Nat],
			_ *Expr[Set[B]],
			sIn Fact,
		) {
			given := a.Conjuncts(
				hyps,
				"f is a cochain map",
				"g is a cochain map",
				"h is a cochain homotopy from f to g")
			fHoms := Read(CochainMapHom, given[0])
			gHoms := Read(CochainMapHom, given[1])
			homotopy := a.Conjuncts(
				a.Unfolded(given[2], CochainHomotopyDef),
				"each h(m + 1) is a homomorphism from Q.terms(m + 1) to Q'.terms(m)",
				"f(m + 1) − g(m + 1) = Q'.d(m) ∘ h(m + 1) + h(m + 2) ∘ Q.d(m + 1) on Q.terms(m + 1)",
				"f(0) − g(0) = h(1) ∘ Q.d(0) on Q.terms(0)")
			hHoms, above, atZeroDegree := homotopy[0], homotopy[1], homotopy[2]
			modules, targetModules := CochainModules.Read(sourceComplex), CochainModules.Read(targetComplex)
			coboundaryHoms, targetCoboundaryHoms :=
				CochainCoboundaryHom.Read(sourceComplex), CochainCoboundaryHom.Read(targetComplex)

			u, sIs := a.ObtainAs[B](
				"s is the class of a cocycle u",
				"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
				By(sIn, InCohomology.Read(sourceComplex)))
			class := a.Conjuncts(
				sIs,
				"s is the class of u",
				"u is a cocycle of Q")
			sEq, cocycle := class[0], class[1]
			opened := a.Have(
				"u lies in Q.terms(n) and Q.d(n) kills it",
				"u ∈ Q.terms(n) ∧ Q.d(n)(u) = Q.zero",
				BySets(a.Unfolded(cocycle, CocyclesDef)))
			// Each map carries the class of u to the class of its value at u.
			fClass := a.Have(
				"f sends the class of u to the class of f(n)(u)",
				"cohomology_map(Q', f, n, left_coset(Q.add, u, coboundaries(Q, n))) = "+
					"left_coset(Q'.add, f(n)(u), coboundaries(Q', n))",
				By(Read(CohomologyMapCoset, sourceComplex, targetComplex).At(f, n, u), given[0], cocycle))
			gClass := a.Have(
				"g sends the class of u to the class of g(n)(u)",
				"cohomology_map(Q', g, n, left_coset(Q.add, u, coboundaries(Q, n))) = "+
					"left_coset(Q'.add, g(n)(u), coboundaries(Q', n))",
				By(Read(CohomologyMapCoset, sourceComplex, targetComplex).At(g, n, u), given[1], cocycle))
			a.Do(sEq.Rw(), fClass.Rw(), gClass.Rw())
			a.Cases(a.Term("n = 0"))
			a.When(
				"at degree 0, f(0)(u) − g(0)(u) = h(1)(Q.d(0)(u)) = "+
					"h(1)(Q.zero) = Q'.zero, and equal representatives have one class",
				func(b *Argument, isZero Fact) {
					atZero := b.Have(
						"so u lies in Q.terms(0) and Q.d(0) kills it",
						"u ∈ Q.terms(0) ∧ Q.d(0)(u) = Q.zero",
						isZero.Rw(),
						Basic())
					same := b.Have(
						"f(0) and g(0) agree at u",
						"f(0)(u) = g(0)(u)",
						ByChase(
							Depth(0),
							modules,
							targetModules,
							coboundaryHoms,
							fHoms,
							gHoms,
							hHoms,
							atZeroDegree,
							atZero))
					b.Show(
						"so the two classes agree",
						isZero.Rw(),
						same.Rw(),
						Basic())
				})
			a.Otherwise(
				"above degree 0 the coboundaries are the image of Q'.d(m), and "+
					"f(m + 1)(u) − g(m + 1)(u) = Q'.d(m)(h(m + 1)(u)) lies in it",
				func(b *Argument, positive Fact) {
					m, isSuc := b.ObtainAs[Nat](
						"a positive degree is a successor",
						"∃m:num. n = m + 1",
						By(positive, nat_arith.NonzeroIsSucc.At(n)))
					lifted := b.Have(
						"so u lies in Q.terms(m + 1) and Q.d(m + 1) kills it",
						"u ∈ Q.terms(m + 1) ∧ Q.d(m + 1)(u) = Q.zero",
						By(Normalized, opened, isSuc))
					b.Do(isSuc.Rw())
					targetCoboundaries := b.Have(
						"the coboundaries of Q' at m + 1 are the image of Q'.d(m)",
						"coboundaries(Q', m + 1) = image(Q'.d(m), Q'.terms(m))",
						By(Read(CoboundariesSucc, targetComplex).At(m)))
					b.Do(targetCoboundaries.Rw())
					images := b.Have(
						"the image of Q'.d(m) is a submodule of Q'.terms(m + 1)",
						"submodule(R, complex_module(Q', m + 1), image(Q'.d(m), Q'.terms(m)))",
						Derive(func(c *Argument) {
							hom := c.Have(
								"Q'.d(m) is a homomorphism of the degree modules",
								"module_homomorphism(R, complex_module(Q', m), complex_module(Q', m + 1), Q'.d(m))",
								By(targetCoboundaryHoms.At(m)))
							c.Show(
								"so its image is a submodule of its target module",
								By(module_homomorphism.ImageSubmodule.Read(hom)))
						}))
					b.Show(
						"the classes agree: −f(m + 1)(u) + g(m + 1)(u) = Q'.d(m)(−h(m + 1)(u))",
						ByChase(
							Depth(0),
							modules,
							targetModules,
							coboundaryHoms,
							targetCoboundaryHoms,
							fHoms,
							gHoms,
							hHoms,
							above,
							lifted,
							images))
				})
		}),
})}

// CohomologyMapIdentity — the identity cochain map induces the identity on
// cohomology: a class is the class of a cocycle u, and the identity, a
// cochain map, sends it to the class of u.
var CohomologyMapIdentity = cohomologyMapIdentityThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapIdentity",
	Key:  "prop_1c077005ce0f362d",
	Build: CochainComplex.Law(Statement{
		Binders: "∀n:num. ∀s:set(B).",
		Hypotheses: []string{
			"s ∈ cohomology(Q, n)",
		},
		Conclusion: "cohomology_map(Q, λm:num. λx:B. x, n, s) = s",
	},
		func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat], s *Expr[Set[B]], sIn Fact) {
			u, sIs := a.ObtainAs[B](
				"s is the class of a cocycle u",
				"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
				By(sIn, InCohomology.Read(complexQ)))
			class := a.Conjuncts(
				sIs,
				"s is the class of u",
				"u is a cocycle of Q")
			Q, identity := a.TermAs[ComplexOps[A, B]]("Q"), a.TermAs[Fun2[Nat, B, B]]("λm:num. λx:B. x")
			a.Show(
				"the identity, a cochain map, sends the class of u to the class of u",
				class[0].Rw(),
				By(
					CohomologyMapCoset.Read(complexQ).At(Q, identity, n, u),
					complexQ,
					CochainMapIdentity.Read(complexQ),
					class[1]))
		}),
})}

// CohomologyMapCompose — on every cohomology class, the map of a composite of
// cochain maps is the map of the second after the map of the first: a class
// is the class of a cocycle u, f(n)(u) is a cocycle of Q', and both sides
// send the class of u to the class of g(n)(f(n)(u)).
var CohomologyMapCompose = cohomologyMapComposeThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapCompose",
	Key:  "prop_db6786cc0eb08ee9",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). " +
			"∀Q'':complex_ops(A, D). " +
			"∀f:(num → B → C). " +
			"∀g:(num → C → D). " +
			"∀n:num. " +
			"∀s:set(B).",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_complex(R, Q'')",
			"cochain_map(R, Q, Q', f)",
			"cochain_map(R, Q', Q'', g)",
			"s ∈ cohomology(Q, n)",
		},
		Conclusion: "cohomology_map(Q'', λm:num. λx:B. g(m)(f(m)(x)), n, s) = " +
			"cohomology_map(Q'', g, n, cohomology_map(Q', f, n, s))",
	},
		func(
			a *Argument,
			complexQ CochainComplexFact[on.R],
			Qʹ *Expr[ComplexOps[A, C]],
			Qʺ *Expr[ComplexOps[A, D]],
			f *Arrow2[Nat, B, C],
			g *Arrow2[Nat, C, D],
			n *Expr[Nat],
			s *Expr[Set[B]],
			complexQʹ, complexQʺ CochainComplexFact[on.R],
			fMap, gMap, sIn Fact,
		) {
			gf := a.TermAs[Fun2[Nat, B, D]]("λm:num. λx:B. g(m)(f(m)(x))")
			composite := a.Have(
				"the composite is a cochain map",
				"cochain_map(R, Q, Q'', λm:num. λx:B. g(m)(f(m)(x)))",
				By(CochainMapCompose, fMap, gMap))

			u, sIs := a.ObtainAs[B](
				"s is the class of a cocycle u",
				"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
				By(sIn, InCohomology.Read(complexQ)))
			class := a.Conjuncts(
				sIs,
				"s is the class of u",
				"u is a cocycle of Q")
			fCocycle := a.Have(
				"f(n) carries the cocycle u to a cocycle of Q'",
				"f(n)(u) ∈ cocycles(Q', n)",
				By(Read(CochainMapCocycles, complexQ, complexQʹ).At(f, n), fMap, class[1]))
			byComposite := a.Have(
				"the composite's map sends the class of u to the class of g(n)(f(n)(u))",
				"cohomology_map(Q'', λm:num. λx:B. g(m)(f(m)(x)), n, left_coset(Q.add, u, coboundaries(Q, n))) = "+
					"left_coset(Q''.add, g(n)(f(n)(u)), coboundaries(Q'', n))",
				By(CohomologyMapCoset.Read(complexQ).At(Qʺ, gf, n, u), complexQʺ, composite, class[1]))
			byF := a.Have(
				"the map of f sends it to the class of f(n)(u)",
				"cohomology_map(Q', f, n, left_coset(Q.add, u, coboundaries(Q, n))) = "+
					"left_coset(Q'.add, f(n)(u), coboundaries(Q', n))",
				By(CohomologyMapCoset.Read(complexQ), complexQʹ, fMap, class[1]))
			byG := a.Have(
				"and the map of g sends that to the class of g(n)(f(n)(u))",
				"cohomology_map(Q'', g, n, left_coset(Q'.add, f(n)(u), coboundaries(Q', n))) = "+
					"left_coset(Q''.add, g(n)(f(n)(u)), coboundaries(Q'', n))",
				By(CohomologyMapCoset.Read(complexQʹ), complexQʺ, gMap, fCocycle))
			a.Show(
				"so both sides are the class of g(n)(f(n)(u))",
				By(class[0], byComposite, byF, byG))
		}),
})}

// CohomologyMapCongruence — maps that agree on the terms of a cochain
// complex Q induce the same map on its cohomology: a class is the coset of a
// cocycle u by the coboundaries, so it lies in the cocycles and in
// Q.terms(n), where f'(n) and f(n) agree; their images of it are one set,
// and cohomology_map reads the map only through that image.
var CohomologyMapCongruence = cohomologyMapCongruenceThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapCongruence",
	Key:  "prop_4ee63c168e64cf87",
	Reading: "Nothing is asked of f or f' but their values on Q's terms, and nothing of Q' at " +
		"all: a class lies in Q.terms(n), and cohomology_map reads each map only through its image of " +
		"the class. It is what lets a map written by another formula that agrees on the terms, such " +
		"as a composite unfolded or an identity written out, stand for a cochain map on cohomology.",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f f':(num → B → C). ∀n:num. ∀s:set(B).",
		Hypotheses: []string{
			"∀m:num. ∀x:B. x ∈ Q.terms(m) ⇒ f(m)(x) = f'(m)(x)",
			"s ∈ cohomology(Q, n)",
		},
		Conclusion: "cohomology_map(Q', f', n, s) = cohomology_map(Q', f, n, s)",
	},
		func(
			a *Argument,
			complexQ CochainComplexFact[on.R],
			Qʹ *Expr[ComplexOps[A, C]],
			f, fʹ *Arrow2[Nat, B, C],
			n *Expr[Nat],
			s *Expr[Set[B]],
			agree, sIn Fact,
		) {
			u, sIs := a.ObtainAs[B](
				"s is the class of a cocycle u",
				"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
				By(sIn, InCohomology.Read(complexQ)))
			class := a.Conjuncts(
				sIs,
				"s is the class of u",
				"u is a cocycle of Q")
			cocycleGroup := a.Have(
				"the cocycles are a group under Q.add",
				"group_on(mk_group(Q.add, Q.zero, Q.neg, cocycles(Q, n)))",
				By(CocycleGroup.Read(complexQ).At(n)))
			inCocycles := a.Have(
				"the class of u lies in the cocycles, the coboundaries being cocycles",
				"s ⊆ cocycles(Q, n)",
				By(
					Normalized,
					class[0],
					group.LeftCosetIn.Read(cocycleGroup).At(
						proof.MemberOf(u, class[1]),
						a.TermAs[Set[B]]("coboundaries(Q, n)")),
					CoboundariesSubsetCocycles.Read(complexQ).At(n)))
			inTerms := a.Have(
				"and so in Q.terms(n)",
				"s ⊆ Q.terms(n)",
				BySets(inCocycles, CocyclesDef))
			agreeOnS := a.Have(
				"f'(n) and f(n) agree on the class",
				"∀x:B. x ∈ s ⇒ f'(n)(x) = f(n)(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[B]("x")
					xIn := b.Assume()
					b.Show(
						"x lies in Q.terms(n), where the two maps agree",
						By(agree.At(n, x), xIn, inTerms, set_basic.SubsetDef))
				}))
			images := a.Have(
				"so they have one image of it",
				"image(f'(n), s) = image(f(n), s)",
				By(
					agreeOnS,
					set_image.ImageCongruence.At(a.TermAs[Fun[B, C]]("f'(n)"), a.TermAs[Fun[B, C]]("f(n)"), s)))
			a.Show(
				"cohomology_map reads the map only through that image",
				Unfold(CohomologyMapDef),
				images.Rw(),
				Basic())
		}),
})}

// CochainHomotopyCongruence — a cochain homotopy between two maps is one
// between any two maps that agree with them on the terms: every clause of
// cochain_homotopy evaluates the maps at a point of Q's terms.
var CochainHomotopyCongruence = cochainHomotopyCongruenceThm{family.Add(registry.ProofEntry{
	Name: "CochainHomotopyCongruence",
	Key:  "prop_9dafa883e41f78c3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀Q':complex_ops(A, C). " +
			"∀f g h f' g':(num → B → C).",
		Hypotheses: []string{
			"cochain_homotopy(R, Q, Q', f, g, h)",
			"∀n:num. ∀u:B. u ∈ Q.terms(n) ⇒ f'(n)(u) = f(n)(u) ∧ g'(n)(u) = g(n)(u)",
		},
		Conclusion: "cochain_homotopy(R, Q, Q', f', g', h)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			Q *Expr[ComplexOps[A, B]],
			Qʹ *Expr[ComplexOps[A, C]],
			f, g, h, fʹ, gʹ *Arrow2[Nat, B, C],
			given Fact,
		) {
			a.Show(
				"every clause of cochain_homotopy evaluates the maps "+
					"at a point of Q's terms, where f' is f and g' is g",
				By(given, CochainHomotopyDef))
		}),
})}

// CochainHomotopyEquivalenceIsomorphism — a cochain homotopy equivalence
// induces an isomorphism on cohomology in every degree. The map g induces
// is a two-sided inverse of f's: the map of g ∘ f is g's after f's, and
// g ∘ f, homotopic to the identity, induces the identity; likewise f ∘ g.
// A linear map with a two-sided inverse is a bijection of the classes.
var CochainHomotopyEquivalenceIsomorphism = cochainHomotopyEquivalenceIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CochainHomotopyEquivalenceIsomorphism",
	Key:  "prop_95e0c3db2dc7e3f1",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀g:(num → C → B). ∀n:num.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_homotopy_equivalence(R, Q, Q', f, g)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(Q, n), " +
			"    cohomology_module(Q', n), " +
			"    cohomology_map(Q', f, n))",
	},
		func(
			a *Argument,
			sourceComplex CochainComplexFact[on.R],
			QPrime *Expr[ComplexOps[A, C]],
			f *Arrow2[Nat, B, C],
			g *Arrow2[Nat, C, B],
			n *Expr[Nat],
			hyps Fact,
		) {
			given := a.Conjuncts(
				hyps,
				"Q' is a cochain complex",
				"f and g are a cochain homotopy equivalence")
			targetComplex := given[0]
			equivalence := a.Conjuncts(
				a.Unfolded(given[1], CochainHomotopyEquivalenceDef),
				"f is a cochain map from Q to Q'",
				"g is a cochain map from Q' to Q",
				"some k is a cochain homotopy from g ∘ f to the identity of Q",
				"some l is a cochain homotopy from f ∘ g to the identity of Q'")
			fMap, gMap := equivalence[0], equivalence[1]
			k, kHomotopy := a.UnpackAs[Fun2[Nat, B, B]](equivalence[2], "k")
			l, lHomotopy := a.UnpackAs[Fun2[Nat, C, C]](equivalence[3], "l")

			R := a.TermAs[RingOps[A]]("R")
			Q := a.TermAs[ComplexOps[A, B]]("Q")
			gAfterF := a.TermAs[Fun2[Nat, B, B]]("λm:num. λx:B. g(m)(f(m)(x))")
			fAfterG := a.TermAs[Fun2[Nat, C, C]]("λm:num. λy:C. f(m)(g(m)(y))")
			identity := a.TermAs[Fun2[Nat, B, B]]("λm:num. λx:B. x")
			identityPrime := a.TermAs[Fun2[Nat, C, C]]("λm:num. λy:C. y")
			gfMap := a.Have(
				"g ∘ f is a cochain map from Q to itself",
				"cochain_map(R, Q, Q, (λm:num. λx:B. g(m)(f(m)(x))))",
				By(CochainMapCompose.At(R, Q, QPrime, Q, f, g), fMap, gMap))
			fgMap := a.Have(
				"f ∘ g is a cochain map from Q' to itself",
				"cochain_map(R, Q', Q', (λm:num. λy:C. f(m)(g(m)(y))))",
				By(CochainMapCompose.At(R, QPrime, Q, QPrime, g, f), gMap, fMap))

			backAndForth := a.Have(
				"g's map undoes f's on the classes of Q",
				"∀s:set(B). s ∈ cohomology(Q, n) ⇒ cohomology_map(Q, g, n, cohomology_map(Q', f, n, s)) = s",
				Derive(func(b *Argument) {
					s := b.FixAs[Set[B]]("s")
					sIn := b.Assume()
					b.Show(
						"through the map of g ∘ f, which is the identity's",
						CalcEq(
							Leg(
								b.TermAs[Set[B]]("cohomology_map(Q, (λm:num. λx:B. g(m)(f(m)(x))), n, s)"),
								"g's map after f's is the map of g ∘ f",
								By(
									CohomologyMapCompose.Read(sourceComplex).At(QPrime, Q, f, g, n, s),
									targetComplex,
									sourceComplex,
									fMap,
									gMap,
									sIn)),
							Leg(
								b.TermAs[Set[B]]("cohomology_map(Q, (λm:num. λx:B. x), n, s)"),
								"k makes g ∘ f homotopic to the identity, so the two agree on cohomology",
								By(
									HomotopicSameCohomologyMap.Read(sourceComplex).At(Q, gAfterF, identity, k, n, s),
									sourceComplex,
									gfMap,
									CochainMapIdentity.Read(sourceComplex),
									kHomotopy,
									sIn)),
							FinalLeg(
								"the identity induces the identity",
								By(CohomologyMapIdentity.Read(sourceComplex).At(n, s), sIn)),
						))
				}))
			forthAndBack := a.Have(
				"f's map undoes g's on the classes of Q'",
				"∀t:set(C). t ∈ cohomology(Q', n) ⇒ cohomology_map(Q', f, n, cohomology_map(Q, g, n, t)) = t",
				Derive(func(b *Argument) {
					t := b.FixAs[Set[C]]("t")
					tIn := b.Assume()
					b.Show(
						"through the map of f ∘ g, which is the identity's",
						CalcEq(
							Leg(
								b.TermAs[Set[C]]("cohomology_map(Q', (λm:num. λy:C. f(m)(g(m)(y))), n, t)"),
								"f's map after g's is the map of f ∘ g",
								By(
									CohomologyMapCompose.Read(targetComplex).At(Q, QPrime, g, f, n, t),
									sourceComplex,
									targetComplex,
									gMap,
									fMap,
									tIn)),
							Leg(
								b.TermAs[Set[C]]("cohomology_map(Q', (λm:num. λy:C. y), n, t)"),
								"l makes f ∘ g homotopic to the identity, so the two agree on cohomology",
								By(
									HomotopicSameCohomologyMap.Read(targetComplex).At(QPrime, fAfterG, identityPrime, l, n, t),
									targetComplex,
									fgMap,
									CochainMapIdentity.Read(targetComplex),
									lHomotopy,
									tIn)),
							FinalLeg(
								"the identity induces the identity",
								By(CohomologyMapIdentity.Read(targetComplex).At(n, t), tIn)),
						))
				}))

			fLinear := a.Have(
				"f's map is linear",
				"module_homomorphism(R, "+
					"    cohomology_module(Q, n), "+
					"    cohomology_module(Q', n), "+
					"    cohomology_map(Q', f, n))",
				By(CohomologyMapHom.Read(sourceComplex).At(QPrime, f, n), targetComplex, fMap))
			gLinear := a.Have(
				"and so is g's",
				"module_homomorphism(R, "+
					"    cohomology_module(Q', n), "+
					"    cohomology_module(Q, n), "+
					"    cohomology_map(Q, g, n))",
				By(CohomologyMapHom.Read(targetComplex).At(Q, g, n), sourceComplex, gMap))
			fInto := a.Have(
				"f's map carries the classes of Q to classes of Q'",
				"∀s:set(B). s ∈ cohomology(Q, n) ⇒ cohomology_map(Q', f, n, s) ∈ cohomology(Q', n)",
				Unfold(CohomologyDef),
				By(module_homomorphism.HomIn.Read(fLinear)))
			gInto := a.Have(
				"and g's those of Q' to classes of Q",
				"∀t:set(C). t ∈ cohomology(Q', n) ⇒ cohomology_map(Q, g, n, t) ∈ cohomology(Q, n)",
				Unfold(CohomologyDef),
				By(module_homomorphism.HomIn.Read(gLinear)))

			classes := a.TermAs[Set[Set[B]]]("cohomology(Q, n)")
			classesPrime := a.TermAs[Set[Set[C]]]("cohomology(Q', n)")
			fStar := a.TermAs[Fun[Set[B], Set[C]]]("cohomology_map(Q', f, n)")
			gStar := a.TermAs[Fun[Set[C], Set[B]]]("cohomology_map(Q, g, n)")
			bijective := a.Have(
				"so f's map is a bijection of the classes, g's its inverse",
				"injective_on(cohomology(Q, n), cohomology_map(Q', f, n)) ∧ "+
					"image(cohomology_map(Q', f, n), cohomology(Q, n)) = cohomology(Q', n)",
				By(
					backAndForth,
					forthAndBack,
					fInto,
					gInto,
					functions.TwoSidedInverseBijection.At(classes, classesPrime, fStar, gStar)))
			cohomologyModule := a.TermAs[ModuleOps[A, Set[B]]]("cohomology_module(Q, n)")
			cohomologyModulePrime := a.TermAs[ModuleOps[A, Set[C]]]("cohomology_module(Q', n)")
			a.Show(
				"a linear bijection of the classes, the carriers of the cohomology modules, is an isomorphism",
				By(
					module_homomorphism.ModuleIsomorphismDef.At(R, cohomologyModule, cohomologyModulePrime, fStar),
					fLinear,
					bijective,
					CohomologyDef.At(Q, n),
					CohomologyDef.At(QPrime, n)))
		}),
})}

// CohomologyZeroCocycles — Taking classes is an isomorphism of the degree-zero
// cocycles of a cochain complex onto its zeroth cohomology.
var CohomologyZeroCocycles = cohomologyZeroCocyclesThm{family.Add(registry.ProofEntry{
	Name: "CohomologyZeroCocycles",
	Key:  "prop_363fa8c6b87919b2",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀Q:complex_ops(A, B).",
		Hypotheses: []string{"cochain_complex(R, Q)"},
		Conclusion: "module_isomorphism(R, " +
			"    «zeroCocycles», " +
			"    cohomology_module(Q, 0), " +
			"    coset_map(Q.add, coboundaries(Q, 0)))",
		Abbrev: Abbrev{
			{Name: "zeroCocycles", Text: "restrict_module(complex_module(Q, 0), cocycles(Q, 0))"},
		},
	}, func(a *Argument, R *Expr[RingOps[A]], Q *Expr[ComplexOps[A, B]], complex Fact) {
		zero := a.TermAs[Nat]("0")
		zeroCocycles := a.TermAs[ModuleOps[A, B]]("«zeroCocycles»")
		boundaries := a.TermAs[Set[B]]("coboundaries(Q, 0)")
		carrier := CohomologyClassCarrier.At(Q, zero)
		cocycleModule := a.Have(
			"the degree-zero cocycles form a module",
			"module_on(R, «zeroCocycles»)",
			By(complex, CochainModules, CocyclesSubmodule, submodule.SubmoduleModuleOn))
		zeroSub := a.Have(
			"in which the degree-zero coboundaries, zero alone, form a submodule",
			"submodule(R, «zeroCocycles», coboundaries(Q, 0))",
			Simp(Fwd(CoboundariesDef)),
			By(
				cocycleModule,
				submodule.ZeroSubmodule,
				module_record.RestrictModuleFields,
				chain_complex.ComplexModuleDef,
				module_record.ModZeroDef))
		sameAddition := a.Have(
			"the cocycles add as the complex does",
			"«zeroCocycles».add = Q.add",
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModAddDef)),
			Basic())
		linear := a.Have(
			"taking classes is the projection onto the quotient by the coboundaries",
			"module_homomorphism(R, "+
				"    «zeroCocycles», "+
				"    cohomology_module(Q, 0), "+
				"    coset_map(Q.add, coboundaries(Q, 0)))",
			Simp(Fwd(CohomologyModuleDef)),
			By(
				zeroSub,
				cocycleModule,
				sameAddition,
				module_homomorphism.ProjectionHom.At(R, zeroCocycles, boundaries)))
		kernel := a.Have(
			"whose kernel, the coboundaries, is zero alone",
			"group_kernel(cohomology_module(Q, 0).zero, "+
				"    «zeroCocycles».carrier, "+
				"    coset_map(Q.add, coboundaries(Q, 0))) = "+
				"{«zeroCocycles».zero}",
			By(
				Normalized,
				zeroSub,
				cocycleModule,
				sameAddition,
				module_homomorphism.ProjectionKernel.At(R, zeroCocycles, boundaries),
				carrier,
				CoboundariesDef,
				module_record.RestrictModuleFields,
				chain_complex.ComplexModuleDef,
				module_record.ModZeroDef))
		oneToOne := a.Have(
			"so it is one-to-one",
			"injective_on(«zeroCocycles».carrier, coset_map(Q.add, coboundaries(Q, 0)))",
			By(
				linear,
				kernel,
				module_homomorphism.KernelTrivialIffInjective.At(R, zeroCocycles,
					a.TermAs[ModuleOps[A, Set[B]]]("cohomology_module(Q, 0)"),
					a.TermAs[Fun2[B, B, Bool]]("coset_map(Q.add, coboundaries(Q, 0))"))))
		onto := a.Have(
			"and which reaches every class",
			"image(coset_map(Q.add, coboundaries(Q, 0)), «zeroCocycles».carrier) = "+
				"cohomology_module(Q, 0).carrier",
			By(
				zeroSub,
				cocycleModule,
				sameAddition,
				At(
					quotient_group.LeftCosetsImage,
					a.TermAs[group.GroupOps[B]]("module_additive_group(«zeroCocycles»)"),
					boundaries),
				module.AddGroupOn,
				module_record.ModuleAdditiveGroupDef,
				module_record.RestrictModuleFields,
				submodule.SubmoduleSubset,
				CohomologyDef,
				carrier))
		a.Show(
			"so it is an isomorphism",
			By(linear, oneToOne, onto, module_homomorphism.ModuleIsomorphismDef))
	}),
})}
