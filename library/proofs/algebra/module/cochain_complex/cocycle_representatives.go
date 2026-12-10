// Classes read through their members: a cocycle lies in its own class,
// every member of a class is a cocycle whose class it is, so every class
// has a cocycle in it; a class of degree zero is its cocycle alone, and a
// cochain map carries it to the class of the cocycle's image; a cochain map
// carries a member of a class into the image class; and a linear map on the
// cocycles that is onto with the coboundaries for its kernel induces an
// isomorphism on cohomology, computed on any member of a class.

package cochain_complex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// CocycleOwnClass — the coset of a cocycle by the coboundaries is a class,
// and the cocycle lies in it.
var CocycleOwnClass = cocycleOwnClassThm{family.Add(registry.ProofEntry{
	Name: "CocycleOwnClass",
	Key:  "prop_b93c2d445e30d4f0",
	Build: CochainComplex.Law(Statement{
		Binders:    "∀n:num. ∀u:B.",
		Hypotheses: []string{"u ∈ cocycles(Q, n)"},
		Conclusion: "«class» ∈ cohomology(Q, n) ∧ u ∈ «class»",
		Abbrev:     Abbrev{{Name: "class", Text: "left_coset(Q.add, u, coboundaries(Q, n))"}},
	}, func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat], u *Expr[B], cocycle Fact) {
		parts := a.Conjuncts(
			CocycleGroup.Read(complexQ).At(n),
			"the cocycles are a group under the addition",
			"the coboundaries are a subgroup of it")
		cocycleGroup, coboundaries := parts[0], parts[1]
		a.Do(SplitConjAll(
			Case(
				"the coset of a cocycle is a class",
				By(cocycle, InCohomology.Read(complexQ).At(n, a.TermAs[Set[B]]("«class»")))),
			Case(
				"a member of a group lies in its own coset",
				By(
					cocycle,
					coboundaries,
					Read(group.InOwnLeftCosetOn, cocycleGroup).At(u, a.TermAs[Set[B]]("coboundaries(Q, n)"))))))
	}),
})}

// CohomologyClassOfMember — a member of a class is a cocycle, and the class
// is its coset by the coboundaries.
var CohomologyClassOfMember = cohomologyClassOfMemberThm{family.Add(registry.ProofEntry{
	Name: "CohomologyClassOfMember",
	Key:  "prop_acbdbf9e0e42eeda",
	Build: CochainComplex.Law(Statement{
		Binders:    "∀n:num. ∀s:set(B). ∀u:B.",
		Hypotheses: []string{"s ∈ cohomology(Q, n)", "u ∈ s"},
		Conclusion: "u ∈ cocycles(Q, n) ∧ s = left_coset(Q.add, u, coboundaries(Q, n))",
	}, func(
		a *Argument,
		complexQ CochainComplexFact[on.R],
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
			CocycleGroup.Read(complexQ).At(n),
			"the cocycles are a group under the addition",
			"the coboundaries are a subgroup of it")
		cocycleGroup, coboundaries := parts[0], parts[1]
		boundaries := a.TermAs[Set[B]]("coboundaries(Q, n)")
		v, class := a.ObtainAs[B](
			"s is the class of a cocycle v",
			"∃v:B. s = left_coset(Q.add, v, coboundaries(Q, n)) ∧ v ∈ cocycles(Q, n)",
			By(in[0], InCohomology.Read(complexQ).At(n, s)))
		inner := a.Have(
			"the coboundaries lie in the cocycles",
			"coboundaries(Q, n) ⊆ cocycles(Q, n)",
			By(CoboundariesSubsetCocycles.Read(complexQ)))
		cocycle := a.Have(
			"a coset of a subgroup stays in the group",
			"u ∈ cocycles(Q, n)",
			By(Normalized, class, in[1], inner, Read(group.CosetClosedOn, cocycleGroup).At(boundaries, v, u)))
		a.Show(
			"u and v differ by a coboundary, so their cosets agree",
			By(
				class,
				in[1],
				cocycle,
				inner,
				coboundaries,
				Read(group.InLeftCosetOn, cocycleGroup).At(v, u, boundaries),
				Read(group.LeftCosetEqOn, cocycleGroup).At(v, u, boundaries)))
	}),
})}

// CohomologyClassRepresentative — every class has a cocycle in it.
var CohomologyClassRepresentative = cohomologyClassRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "CohomologyClassRepresentative",
	Key:  "prop_6ee297465295e0",
	Build: CochainComplex.Law(Statement{
		Binders:    "∀n:num. ∀s:set(B).",
		Hypotheses: []string{"s ∈ cohomology(Q, n)"},
		Conclusion: "∃u:B. u ∈ s ∧ u ∈ cocycles(Q, n)",
	}, func(a *Argument, complexQ CochainComplexFact[on.R], n *Expr[Nat], s *Expr[Set[B]], class Fact) {
		u, rep := a.ObtainAs[B](
			"s is the class of a cocycle u",
			"∃u:B. s = left_coset(Q.add, u, coboundaries(Q, n)) ∧ u ∈ cocycles(Q, n)",
			By(class, InCohomology.Read(complexQ).At(n, s)))
		a.Take(u)
		a.Show(
			"the cocycle lies in its own class",
			By(Normalized, rep, Read(CocycleOwnClass, complexQ).At(n, u)))
	}),
})}

// DegreeZeroClassSingleton — in degree zero the only coboundary is zero, so
// the class of a cocycle is the cocycle alone.
var DegreeZeroClassSingleton = degreeZeroClassSingletonThm{family.Add(registry.ProofEntry{
	Name: "DegreeZeroClassSingleton",
	Key:  "prop_8ad23632a3eae0",
	Build: CochainComplex.Law(Statement{
		Binders:    "∀z:B.",
		Hypotheses: []string{"z ∈ cocycles(Q, 0)"},
		Conclusion: "left_coset(Q.add, z, coboundaries(Q, 0)) = {z}",
	}, func(a *Argument, complexQ CochainComplexFact[on.R], z *Expr[B], cocycle Fact) {
		zero := a.TermAs[Nat]("0")
		parts := a.Conjuncts(
			CocycleGroup.Read(complexQ).At(zero),
			"the cocycles are a group under the addition",
			"the coboundaries are a subgroup of it")
		identity := a.Have(
			"adding zero fixes the cocycle",
			"Q.add(z, Q.zero) = z",
			By(cocycle, Read(group.RightIdentityOn, parts[0]).At(z)))
		a.Show(
			"the coboundaries of degree zero are zero alone",
			Simp(Fwd(CoboundariesDef), Fwd(group.LeftCosetDef)),
			BySets(identity))
	}),
})}

// DegreeZeroClassImage — a cochain map carries the degree-zero class of a
// cocycle u to the degree-zero class of its image f(0, u): the map on
// cohomology at a coset representative, read at degree zero.
var DegreeZeroClassImage = degreeZeroClassImageThm{family.Add(registry.ProofEntry{
	Name: "DegreeZeroClassImage", Key: "prop_1c7c54fdb780fee4",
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
			By(target, mapFact, cocycle, At(CohomologyMapCoset.Read(source), P, f, a.TermAs[Nat]("0"), u)))
	}),
})}

// CohomologyMapRepresentative — a cochain map carries a member of a class
// into the image class.
var CohomologyMapRepresentative = cohomologyMapRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "CohomologyMapRepresentative",
	Key:  "prop_ae2b31d89ad28de6",
	Build: CochainComplex.Law(Statement{
		Binders: "∀Q':complex_ops(A, C). ∀f:(num → B → C). ∀n:num. ∀s:set(B). ∀u:B.",
		Hypotheses: []string{
			"cochain_complex(R, Q')",
			"cochain_map(Q, Q', f)",
			"s ∈ cohomology(Q, n)",
			"u ∈ s",
		},
		Conclusion: "cohomology_map(Q', f, n, s) ∈ cohomology(Q', n) ∧ " +
			"f(n)(u) ∈ cohomology_map(Q', f, n, s)",
	},
		func(
			a *Argument,
			source Fact,
			target Fact,
			f *Arrow2[Nat, B, C],
			n *Expr[Nat],
			s *Expr[Set[B]],
			u *Expr[B],
			hyps Fact,
		) {
			given := a.Conjuncts(
				hyps,
				"f is a cochain map",
				"s is a class of Q",
				"u lies in s")
			member := a.Have(
				"u is a cocycle whose class s is",
				"u ∈ cocycles(Q, n) ∧ s = left_coset(Q.add, u, coboundaries(Q, n))",
				By(given[1], given[2], Read(CohomologyClassOfMember, source).At(n, s, u)))
			image := a.Have(
				"f carries u to a cocycle",
				"f(n)(u) ∈ cocycles(Q', n)",
				By(member, given[0], Read(CochainMapCocycles, source, target).At(f, n)))
			a.Show(
				"the image of s is the class of f(n)(u), in which f(n)(u) lies",
				By(
					member,
					image,
					given[0],
					Read(CohomologyMapCoset, source, target).At(f, n, u),
					Read(CocycleOwnClass, target).At(n, a.TermAs[C]("f(n)(u)"))))
		}),
})}

// CohomologyInducedIsomorphism — a linear map on the cocycles of a degree
// that is onto and whose kernel is the coboundaries induces an isomorphism
// from the cohomology, which takes a class to the value at any of its
// members.
var CohomologyInducedIsomorphism = cohomologyInducedIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CohomologyInducedIsomorphism",
	Key:  "prop_a1fd80efbdbf4e83",
	Build: CochainComplex.Law(Statement{
		Binders: "∀n:num. ∀T:module_ops(A, C). ∀f:(B → C).",
		Hypotheses: []string{
			"module_homomorphism(R, «cocycleModule», T, f)",
			"image(f, cocycles(Q, n)) = T.carrier",
			"group_kernel(T.zero, cocycles(Q, n), f) = coboundaries(Q, n)",
		},
		Conclusion: "module_isomorphism(R, cohomology_module(Q, n), T, induced_map(f)) ∧ " +
			"(∀s:set(B). ∀u:B. s ∈ cohomology(Q, n) ∧ u ∈ s ⇒ induced_map(f, s) = f(u))",
		Abbrev: Abbrev{
			{Name: "cocycleModule", Text: "restrict_module(complex_module(Q, n), cocycles(Q, n))"},
		},
	}, func(
		a *Argument,
		complexQ CochainComplexFact[on.R],
		n *Expr[Nat],
		T *Expr[ModuleOps[A, C]],
		f *Arrow[B, C],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"f is linear on the cocycles",
			"f is onto",
			"its kernel is the coboundaries")
		R := a.TermAs[RingOps[A]]("R")
		Z := a.TermAs[ModuleOps[A, B]]("«cocycleModule»")
		carrier := a.Have(
			"the cocycle module's carrier is the cocycles",
			"«cocycleModule».carrier = cocycles(Q, n)",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		iso := a.Have(
			"the first isomorphism theorem for f",
			"module_isomorphism(R, cohomology_module(Q, n), T, induced_map(f))",
			Simp(Fwd(CohomologyModuleDef), Rev(h[2]), Rev(carrier)),
			By(
				h[0],
				h[1],
				carrier,
				module_record.RestrictModuleCarrier.At(T),
				module_homomorphism.FirstIsomorphism.At(R, Z, T, f)))
		hom := module_homomorphism.HomGroup.Read(h[0])
		fields := a.Have(
			"the additive group of the cocycle module adds and negates as the complex does",
			"module_additive_group(«cocycleModule»).carrier = cocycles(Q, n) ∧ "+
				"module_additive_group(«cocycleModule»).mul = Q.add",
			Simp(
				Fwd(module_record.ModuleAdditiveGroupDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.ModCarrierDef),
				Fwd(module_record.ModAddDef)),
			Basic())
		values := a.Have(
			"the induced map takes a class to the value at a member",
			"∀s:set(B). ∀u:B. s ∈ cohomology(Q, n) ∧ u ∈ s ⇒ induced_map(f, s) = f(u)",
			Derive(func(c *Argument) {
				s, u := c.FixAs[Set[B]]("s"), c.FixAs[B]("u")
				in := c.Conjuncts(
					c.Assume(),
					"s is a class",
					"u lies in s")
				member := c.Have(
					"u is a cocycle whose class s is",
					"u ∈ cocycles(Q, n) ∧ s = left_coset(Q.add, u, coboundaries(Q, n))",
					By(in[0], in[1], Read(CohomologyClassOfMember, complexQ).At(n, s, u)))
				um := c.MemberOf[on.Any](u, c.Have(
					"u lies in the additive group of the cocycles",
					"u ∈ module_additive_group(«cocycleModule»).carrier",
					By(member, fields)))
				c.Show(
					"the induced map reads the coset of u",
					By(
						Normalized,
						member,
						fields,
						h[2],
						module_record.ModuleAdditiveGroupFields,
						quotient_group.InducedMapCoset.Read(hom).At(um)))
			}))
		a.Show(
			"the cohomology comparison is an isomorphism and is computed on members",
			By(iso, values))
	}),
})}
