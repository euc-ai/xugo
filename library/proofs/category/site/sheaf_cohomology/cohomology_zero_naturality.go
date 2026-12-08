package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

// CohomologyZeroCocycleNaturality — a cochain map carries the degree-zero
// class of a cocycle u to the degree-zero class of its image f(0, u): the
// map on cohomology at a coset representative, read at degree zero.
var CohomologyZeroCocycleNaturality = cohomologyZeroCocycleNaturalityThm{family.Add(registry.ProofEntry{
	Name: "CohomologyZeroCocycleNaturality", Key: "prop_1c7c54fdb780fee4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀P:complex_ops(A, C). ∀f:(num → B → C). ∀u:B.",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"cochain_complex(R, P)",
			"cochain_map(R, Q, P, f)",
			"u ∈ cocycles(Q, 0)",
		},
		Conclusion: "cohomology_map(P, f, 0, «from»(u)) = «to»(f(0, u))",
		Abbrev: Abbrev{
			{Name: "from", Text: "coset_map(Q.add, coboundaries(Q, 0))"},
			{Name: "to", Text: "coset_map(P.add, coboundaries(P, 0))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[chain_complex.ComplexOps[A, B]],
		P *Expr[chain_complex.ComplexOps[A, C]],
		f *Arrow2[Nat, B, C],
		u *Expr[B],
		source, target, mapFact, cocycle Fact,
	) {
		a.Show(
			"the map of cohomology carries the degree-zero cocycle class to the class of its image",
			Simp(Fwd(group.CosetMapDef)),
			By(
				target,
				mapFact,
				cocycle,
				At(cochain_complex.CohomologyMapCoset.Read(source), P, f, a.TermAs[Nat]("0"), u)))
	}),
})}

// cohomologyZeroInducedValue — a map induced on degree-zero cohomology classes
// takes the class of a cocycle u to p(u): the class of a degree-zero cocycle
// is the singleton of u.
var cohomologyZeroInducedValue = cohomologyZeroInducedValueThm{family.Add(registry.ProofEntry{
	Name: "cohomologyZeroInducedValue", Key: "prop_d248b867b8a18291",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀p:(B → C). ∀u:B.",
		Hypotheses: []string{"cochain_complex(R, Q)", "u ∈ cocycles(Q, 0)"},
		Conclusion: "induced_map(p, coset_map(Q.add, coboundaries(Q, 0), u)) = p(u)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[chain_complex.ComplexOps[A, B]],
		p *Arrow[B, C],
		u *Expr[B],
		complex, cycle Fact,
	) {
		n := a.TermAs[Nat]("0")
		mod := a.Have(
			"the degree-zero term is a module",
			"module_on(R, complex_module(Q, 0))",
			By(At(cochain_complex.CochainModules.Read(complex), n)))
		id := a.Have(
			"adding zero leaves the cocycle fixed",
			"Q.add(u, Q.zero) = u",
			By(
				cycle,
				a.Unfolded(cycle, cochain_complex.CocyclesDef),
				chain_complex.ComplexModuleDef.At(Q, n),
				group.RightIdentityOn.Read(module.AddGroupOn.Read(mod)).AsFact().At(u),
				module_record.ModCarrierDef))
		one := a.Have(
			"the degree-zero cohomology class is the singleton of the cocycle",
			"coset_map(Q.add, coboundaries(Q, 0), u) = {u}",
			Simp(Fwd(cochain_complex.CoboundariesDef), Fwd(group.CosetMapDef), Fwd(group.LeftCosetDef)),
			BySets(id))
		chosen := a.Have(
			"the chosen element of the singleton is u",
			"(εv:B. v ∈ {u}) = u",
			BySets())
		a.Show(
			"the induced map applies p to the unique representative",
			Simp(Fwd(equivalence.InducedMapDef), Fwd(one)),
			By(Normalized, chosen))
	}),
})}

// CohomologyZeroEvaluationNaturality — a square of evaluations that commutes
// on the degree-zero cocycles commutes on the degree-zero cohomology classes,
// read through a cochain map: each class has a cocycle representative.
var CohomologyZeroEvaluationNaturality = cohomologyZeroEvaluationNaturalityThm{family.Add(registry.ProofEntry{
	Name: "CohomologyZeroEvaluationNaturality", Key: "prop_da98741d86ec8eb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀P:complex_ops(A, C). " +
			"∀f:(num → B → C). " +
			"∀p:(B → D). " +
			"∀q:(C → E). " +
			"∀h:(D → E). " +
			"∀s:set(B).",
		Hypotheses: []string{
			"cochain_complex(R, Q)",
			"cochain_complex(R, P)",
			"cochain_map(R, Q, P, f)",
			"∀u:B. u ∈ cocycles(Q, 0) ⇒ q(f(0, u)) = h(p(u))",
			"s ∈ cohomology_module(Q, 0).carrier",
		},
		Conclusion: "induced_map(q, cohomology_map(P, f, 0, s)) = h(induced_map(p, s))",
		Abbrev: Abbrev{
			{Name: "from", Text: "coset_map(Q.add, coboundaries(Q, 0))"},
			{Name: "to", Text: "coset_map(P.add, coboundaries(P, 0))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[chain_complex.ComplexOps[A, B]],
		P *Expr[chain_complex.ComplexOps[A, C]],
		f *Arrow2[Nat, B, C],
		p *Arrow[B, D],
		q *Arrow[C, E],
		h *Arrow[D, E],
		s *Expr[Set[B]],
		source, target, maps, square, class Fact,
	) {
		n := a.TermAs[Nat]("0")
		onto := a.Have(
			"every degree-zero cohomology class has a cocycle representative",
			"image(«from», cocycles(Q, 0)) = cohomology_module(Q, 0).carrier",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			By(
				source,
				At(cochain_complex.CohomologyZeroCocycles, R, Q),
				module_homomorphism.ModuleIsomorphismDef,
				module_record.RestrictModuleDef,
				module_record.ModCarrierDef))
		u, rep := a.ObtainAs[B](
			"choose a degree-zero cocycle representing the class",
			"∃u:B. u ∈ cocycles(Q, 0) ∧ «from»(u) = s",
			onto.RwRev(),
			BySets(class))
		dest := a.Have(
			"the image of the cocycle is a degree-zero cocycle",
			"f(0, u) ∈ cocycles(P, 0)",
			By(target, maps, rep, At(cochain_complex.CochainMapCocycles.Read(source), P, f, n)))
		image := a.Have(
			"the map on cohomology sends this class to the class of the image",
			"cohomology_map(P, f, 0, s) = «to»(f(0, u))",
			By(source, target, maps, rep, At(CohomologyZeroCocycleNaturality, R, Q, P, f, u)))
		left := a.Have(
			"evaluating the image class evaluates its cocycle",
			"induced_map(q, cohomology_map(P, f, 0, s)) = q(f(0, u))",
			image.Rw(),
			By(target, dest, At(cohomologyZeroInducedValue, R, P, q, f.Apply(n, u))))
		right := a.Have(
			"evaluating the original class evaluates its cocycle",
			"induced_map(p, s) = p(u)",
			By(Normalized, source, rep, At(cohomologyZeroInducedValue, R, Q, p, u)))
		a.Show(
			"the square on cocycles gives the square on classes",
			By(Normalized, rep, left, right, square.At(u)))
	}),
})}
