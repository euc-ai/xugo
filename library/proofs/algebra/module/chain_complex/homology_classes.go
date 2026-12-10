// homology_classes.go — homology classes read through their members: the
// homology module has the classes as its carrier and the boundaries as its
// zero; the boundaries are a submodule of the cycles, and the cycles are
// closed under the module operations; the cycles of a degree are a group
// under the addition of the complex, the boundaries a subgroup of it; a
// cycle lies in its own class, a member of a class is a cycle whose class
// it is, so every class has a cycle in it; and the sum, negative and
// scalar multiple of classes are the classes of the sum, negative and
// scalar multiple of representatives.

package chain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/registry"

	. "github.com/euc-ai/xugo/library/authoring"
)

// HomologyClassCarrier — the homology module has the classes as its
// carrier and the class of the boundaries as its zero.
var HomologyClassCarrier = homologyClassCarrierThm{family.Add(registry.ProofEntry{
	Name: "HomologyClassCarrier",
	Key:  "prop_fb0e5a8abc8ea926",
	Build: family.Theorem("∀P:complex_ops(A, B). ∀n:num. "+
		"    homology_module(P, n).carrier = homology(P, n) ∧ "+
		"    homology_module(P, n).zero = boundaries(P, n)",
		func(a *Argument, P *Expr[ComplexOps[A, B]], n *Expr[Nat]) {
			a.Show(
				"the quotient of the cycles by the boundaries has their "+
					"cosets as its carrier and the boundaries as its zero",
				Simp(
					Fwd(HomologyModuleDef),
					Fwd(HomologyDef),
					Fwd(submodule.QuotientModuleDef),
					Fwd(module_record.RestrictModuleDef),
					Fwd(ComplexModuleDef)),
				Basic())
		}),
})}

// BoundariesSubmoduleOfCycles — the boundaries of every degree are a
// submodule of the cycles: they are a submodule of P.terms(n) lying in
// the cycles, which are a submodule of P.terms(n) too.
var BoundariesSubmoduleOfCycles = boundariesSubmoduleOfCyclesThm{family.Add(registry.ProofEntry{
	Name: "BoundariesSubmoduleOfCycles",
	Key:  "prop_26f0f7fb63a289cb",
	Build: ChainComplex.Law(
		"∀n:num. submodule(R, restrict_module(complex_module(P, n), cycles(P, n)), boundaries(P, n))",
		func(a *Argument, complexP ChainComplexFact[on.R], n *Expr[Nat]) {
			a.Show(
				"a submodule of P.terms(n) lying in the cycles is a submodule of them",
				By(
					BoundariesSubmodule.Read(complexP),
					BoundariesSubsetCycles.Read(complexP),
					submodule.SubmoduleRestrict))
		}),
})}

// CycleOperations — the cycles of a degree are closed under addition,
// negation and scaling.
var CycleOperations = cycleOperationsThm{family.Add(registry.ProofEntry{
	Name: "CycleOperations",
	Key:  "prop_1207e9f17fefa69d",
	Build: ChainComplex.Law(Statement{
		Binders: "∀n:num. ∀a:A. ∀u v:B.",
		Hypotheses: []string{
			"a ∈ R.carrier",
			"u ∈ cycles(P, n)",
			"v ∈ cycles(P, n)",
		},
		Conclusion: "P.add(u, v) ∈ cycles(P, n) ∧ P.neg(u) ∈ cycles(P, n) ∧ P.smul(a, u) ∈ cycles(P, n)",
	},
		func(
			b *Argument,
			complexP ChainComplexFact[on.R],
			n *Expr[Nat],
			a *Expr[A],
			u, v *Expr[B],
			scalar, uIn, vIn Fact,
		) {
			cycles := b.Have(
				"the cycles are a submodule of the degree",
				"submodule(R, complex_module(P, n), cycles(P, n))",
				By(CyclesSubmodule.Read(complexP)))
			b.Show(
				"a submodule is closed under the operations",
				SplitConjAll(
					Case(
						"the sum",
						By(uIn, vIn, submodule.SubmoduleAdd.Read(cycles).AsFact().At(u, v))),
					Case(
						"the negative",
						By(uIn, submodule.SubmoduleNeg.Read(cycles).AsFact().At(u))),
					Case(
						"the scalar multiple",
						By(scalar, uIn, submodule.SubmoduleSmul.Read(cycles).AsFact().At(a, u)))))
		}),
})}

// CycleGroup — the cycles of a degree form a group under the addition of
// the complex, and the boundaries are a subgroup of it: it is the additive
// group of the cycles' module, in which the boundaries are a submodule.
var CycleGroup = cycleGroupThm{family.Add(registry.ProofEntry{
	Name: "CycleGroup",
	Key:  "prop_3c509baea85b4f65",
	Build: ChainComplex.Law(Statement{
		Binders:    "∀n:num.",
		Conclusion: "group_on(«cycleGroup») ∧ subgroup(«cycleGroup», boundaries(P, n))",
		Abbrev:     Abbrev{{Name: "cycleGroup", Text: "mk_group(P.add, P.zero, P.neg, cycles(P, n))"}},
	}, func(a *Argument, complexP ChainComplexFact[on.R], n *Expr[Nat]) {
		cyclesModule := a.Have(
			"the cycles, a submodule of P.terms(n), are a module",
			"module_on(R, restrict_module(complex_module(P, n), cycles(P, n)))",
			By(ComplexModules.Read(complexP), CyclesSubmodule.Read(complexP), submodule.SubmoduleModuleOn))
		boundaries := a.Have(
			"the boundaries are a submodule of the cycles",
			"submodule(R, restrict_module(complex_module(P, n), cycles(P, n)), boundaries(P, n))",
			By(BoundariesSubmoduleOfCycles.Read(complexP)))
		a.Show(
			"the additive group of the cycles' module, the boundaries a subgroup of it",
			By(
				module.AddGroupOn.Read(cyclesModule),
				submodule.SubmoduleSubgroup.Read(boundaries),
				module_record.ModuleAdditiveGroupDef,
				module_record.RestrictModuleDef,
				ComplexModuleDef))
	}),
})}

// CycleOwnClass — the coset of a cycle by the boundaries is a class, and
// the cycle lies in it.
var CycleOwnClass = cycleOwnClassThm{family.Add(registry.ProofEntry{
	Name: "CycleOwnClass",
	Key:  "prop_26fdd834cca86cc0",
	Build: ChainComplex.Law(Statement{
		Binders:    "∀n:num. ∀u:B.",
		Hypotheses: []string{"u ∈ cycles(P, n)"},
		Conclusion: "«class» ∈ homology(P, n) ∧ u ∈ «class»",
		Abbrev:     Abbrev{{Name: "class", Text: "left_coset(P.add, u, boundaries(P, n))"}},
	}, func(a *Argument, complexP ChainComplexFact[on.R], n *Expr[Nat], u *Expr[B], cycle Fact) {
		parts := a.Conjuncts(
			CycleGroup.Read(complexP).At(n),
			"the cycles are a group under the addition",
			"the boundaries are a subgroup of it")
		cycleGroup, boundaries := parts[0], parts[1]
		a.Do(SplitConjAll(
			Case(
				"the coset of a cycle is a class",
				By(cycle, InHomology.Read(complexP).At(n, a.TermAs[Set[B]]("«class»")))),
			Case(
				"a member of a group lies in its own coset",
				By(
					cycle,
					boundaries,
					Read(group.InOwnLeftCosetOn, cycleGroup).At(u, a.TermAs[Set[B]]("boundaries(P, n)"))))))
	}),
})}

// HomologyClassOfMember — a member of a class is a cycle, and the class is
// its coset by the boundaries.
var HomologyClassOfMember = homologyClassOfMemberThm{family.Add(registry.ProofEntry{
	Name: "HomologyClassOfMember",
	Key:  "prop_9541283164caf28",
	Build: ChainComplex.Law(Statement{
		Binders:    "∀n:num. ∀s:set(B). ∀u:B.",
		Hypotheses: []string{"s ∈ homology(P, n)", "u ∈ s"},
		Conclusion: "u ∈ cycles(P, n) ∧ s = left_coset(P.add, u, boundaries(P, n))",
	}, func(
		a *Argument,
		complexP ChainComplexFact[on.R],
		n *Expr[Nat],
		s *Expr[Set[B]],
		u *Expr[B],
		given Fact,
	) {
		in := a.Conjuncts(
			given,
			"s is a class",
			"u lies in s")
		parts := a.Conjuncts(
			Read(CycleGroup, complexP).At(n),
			"the cycles are a group under the addition",
			"the boundaries are a subgroup of it")
		cycleGroup, boundariesSubgroup := parts[0], parts[1]
		boundaries := a.TermAs[Set[B]]("boundaries(P, n)")
		inCycles := group.SubgroupSubset.Read(boundariesSubgroup)
		v, class := a.ObtainAs[B](
			"s is the class of a cycle v",
			"∃v:B. s = left_coset(P.add, v, boundaries(P, n)) ∧ v ∈ cycles(P, n)",
			By(in[0], InHomology.Read(complexP).At(n, s)))
		cycle := a.Have(
			"a coset of a subgroup stays in the group",
			"u ∈ cycles(P, n)",
			By(class, in[1], inCycles, Read(group.CosetClosedOn, cycleGroup).At(boundaries, v, u)))
		a.Show(
			"u and v differ by a boundary, so their cosets agree",
			By(
				class,
				in[1],
				cycle,
				boundariesSubgroup,
				inCycles,
				Read(group.InLeftCosetOn, cycleGroup).At(v, u, boundaries),
				Read(group.LeftCosetEqOn, cycleGroup).At(v, u, boundaries)))
	}),
})}

// HomologyClassRepresentative — every class has a cycle in it.
var HomologyClassRepresentative = homologyClassRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "HomologyClassRepresentative",
	Key:  "prop_da73593a065ee70e",
	Build: ChainComplex.Law(Statement{
		Binders:    "∀n:num. ∀s:set(B).",
		Hypotheses: []string{"s ∈ homology(P, n)"},
		Conclusion: "∃u:B. u ∈ s ∧ u ∈ cycles(P, n)",
	}, func(a *Argument, complexP ChainComplexFact[on.R], n *Expr[Nat], s *Expr[Set[B]], class Fact) {
		u, rep := a.ObtainAs[B](
			"s is the class of a cycle u",
			"∃u:B. s = left_coset(P.add, u, boundaries(P, n)) ∧ u ∈ cycles(P, n)",
			By(class, InHomology.Read(complexP).At(n, s)))
		a.Take(u)
		a.Show(
			"a cycle lies in its own class",
			By(Normalized, rep, CycleOwnClass.Read(complexP).At(n, u)))
	}),
})}

// HomologyClassOperations — the sum, negative and scalar multiple of
// classes in the homology module are the classes of the sum, negative and
// scalar multiple of representatives.
var HomologyClassOperations = homologyClassOperationsThm{family.Add(registry.ProofEntry{
	Name: "HomologyClassOperations",
	Key:  "prop_ae4ebba60c20c87e",
	Build: ChainComplex.Law(Statement{
		Binders: "∀n:num.",
		Conclusion: "(∀u v:B. " +
			"    u ∈ cycles(P, n) ∧ v ∈ cycles(P, n) ⇒ " +
			"    homology_module(P, n).add(«class»(u), «class»(v)) = «class»(P.add(u, v))) ∧ " +
			"(∀u:B. u ∈ cycles(P, n) ⇒ homology_module(P, n).neg(«class»(u)) = «class»(P.neg(u))) ∧ " +
			"(∀a:A. ∀u:B. " +
			"    a ∈ R.carrier ∧ u ∈ cycles(P, n) ⇒ " +
			"    homology_module(P, n).smul(a, «class»(u)) = «class»(P.smul(a, u)))",
		Abbrev: Abbrev{
			{Name: "class", Text: "λu:B. left_coset(P.add, u, boundaries(P, n))"},
			{Name: "Z", Text: "restrict_module(complex_module(P, n), cycles(P, n))"},
		},
	}, func(b *Argument, complexP ChainComplexFact[on.R], n *Expr[Nat]) {
		R := b.TermAs[RingOps[A]]("R")
		Z := b.TermAs[ModuleOps[A, B]]("«Z»")
		boundaries := b.TermAs[Set[B]]("boundaries(P, n)")
		cycles := b.Have(
			"the cycles, a submodule of P.terms(n), are a module",
			"module_on(R, «Z»)",
			By(ComplexModules.Read(complexP), CyclesSubmodule.Read(complexP), submodule.SubmoduleModuleOn))
		sub := BoundariesSubmoduleOfCycles.Read(complexP).At(n)
		b.Show(
			"homology, the quotient of the cycles by the boundaries, is computed on representatives",
			SplitConjAll(
				Case(
					"the sum of two classes",
					Derive(func(c *Argument) {
						u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
						c.Show(
							"the quotient adds representatives",
							By(c.Assume(), cycles, sub, submodule.QuotientAddCoset.At(R, Z, boundaries, u, v)))
					})),
				Case(
					"the negative of a class",
					Derive(func(c *Argument) {
						u := c.FixAs[B]("u")
						c.Show(
							"the quotient negates representatives",
							By(c.Assume(), cycles, sub, submodule.QuotientNegCoset.At(R, Z, boundaries, u)))
					})),
				Case(
					"a scalar multiple of a class",
					Derive(func(c *Argument) {
						a, u := c.FixAs[A]("a"), c.FixAs[B]("u")
						c.Show(
							"the quotient scales representatives",
							By(c.Assume(), cycles, sub, submodule.QuotientSmulCoset.At(R, Z, boundaries, a, u)))
					}))))
	}),
})}

// HomologyClassDifference — two cycles of one degree have the same class
// exactly when the first minus the second is a boundary.
var HomologyClassDifference = homologyClassDifferenceThm{family.Add(registry.ProofEntry{
	Name: "HomologyClassDifference",
	Key:  "prop_d6ffa6232b6877ef",
	Build: ChainComplex.Law(Statement{
		Binders:    "∀n:num. ∀u v:B.",
		Hypotheses: []string{"u ∈ cycles(P, n)", "v ∈ cycles(P, n)"},
		Conclusion: "left_coset(P.add, u, boundaries(P, n)) = left_coset(P.add, v, boundaries(P, n)) ⇔ " +
			"P.add(u, P.neg(v)) ∈ boundaries(P, n)",
	}, func(a *Argument, complexP ChainComplexFact[on.R], n *Expr[Nat], u, v *Expr[B], uIn, vIn Fact) {
		cycles := a.Have(
			"the cycles, a submodule of P.terms(n), are a module",
			"module_on(R, restrict_module(complex_module(P, n), cycles(P, n)))",
			By(ComplexModules.Read(complexP), CyclesSubmodule.Read(complexP), submodule.SubmoduleModuleOn))
		swap := a.Have(
			"the difference may be written with the negative first",
			"P.add(u, P.neg(v)) = P.add(P.neg(v), u)",
			ByChase(Depth(0), cycles, uIn, vIn))
		parts := a.Conjuncts(
			Read(CycleGroup, complexP).At(n),
			"the cycles are a group under the addition",
			"the boundaries are a subgroup of it")
		a.Show(
			"the coset criterion in the cycle group, read at v and u",
			swap.Rw(),
			By(
				uIn,
				vIn,
				parts[1],
				Read(group.LeftCosetEqOn, parts[0]).At(v, u, a.TermAs[Set[B]]("boundaries(P, n)"))))
	}),
})}
