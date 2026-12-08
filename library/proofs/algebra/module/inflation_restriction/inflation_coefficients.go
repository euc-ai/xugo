// Inflation and restriction across an isomorphism of coefficients: inverse
// homomorphisms of modules of G induce inverse bijections of cohomology that
// commute with inflation and restriction, so the exactness of the
// inflation–restriction sequence passes from one module to the other.

package inflation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// coefficientCohomologyBijection — inverse homomorphisms f, g of modules
// of G induce inverse bijections of cohomology in every degree, f carrying
// the classes of M onto those of N one to one.
var coefficientCohomologyBijection = coefficientCohomologyBijectionThm{family.Add(registry.ProofEntry{
	Name: "coefficientCohomologyBijection",
	Key:  "prop_2271b6b5cb22a4d0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A,B). " +
			"∀N:module_ops(A,D). " +
			"∀act:(C → B → B). " +
			"∀β:(C → D → D). " +
			"∀f:(B → D). " +
			"∀g:(D → B). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module_homomorphism(R,G,M,act,N,β,f)", "group_module_homomorphism(R,G,N,β,M,act,g)",
			"∀u:B. u ∈ M.carrier ⇒ g(f(u)) = u", "∀v:D. v ∈ N.carrier ⇒ f(g(v)) = v",
		},
		Conclusion: "image(cohomology_map(«P»,«f cochain»,n),cohomology(«Q»,n)) = cohomology(«P»,n) ∧ " +
			"injective_on(cohomology(«Q»,n),cohomology_map(«P»,«f cochain»,n))",
		Abbrev: Abbrev{
			{Name: "Q", Text: "group_cochain_complex(R,G,M,act)"},
			{Name: "P", Text: "group_cochain_complex(R,G,N,β)"},
			{Name: "f cochain", Text: "λk:num. λc:((num→C)→B). λt:(num→C). f(c(t))"},
			{Name: "g cochain", Text: "λk:num. λc:((num→C)→D). λt:(num→C). g(c(t))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, D]],
		act *Arrow2[C, B, B],
		β *Arrow2[C, D, D],
		f *Arrow[B, D],
		g *Arrow[D, B],
		n *Expr[Nat],
		forward, backward, left, right Fact,
	) {
		type Src = Fun[Fun[Nat, C], B]
		type Dst = Fun[Fun[Nat, C], D]
		first := b.Have(
			"g after f fixes each cocycle of M",
			"∀u:((num→C)→B). u ∈ cocycles(«Q»,n) ⇒ «g cochain»(n,«f cochain»(n,u)) = u",
			Derive(func(c *Argument) {
				c.FixAs[Src]("u")
				values := c.Have(
					"all values of the cocycle lie in M",
					"∀t:(num→C). u(t) ∈ M.carrier",
					BySets(c.Assume(), group_cohomology.GroupCocycleCondition, function_module.FunModuleDef))
				c.Show(
					"g undoes f at each value",
					Funext(),
					c.ForEach(func(t *Expr[Fun[Nat, C]]) Action { return By(left, values.At(t)) }))
			}))
		second := b.Have(
			"f after g fixes each cocycle of N",
			"∀v:((num→C)→D). v ∈ cocycles(«P»,n) ⇒ «f cochain»(n,«g cochain»(n,v)) = v",
			Derive(func(c *Argument) {
				c.FixAs[Dst]("v")
				values := c.Have(
					"all values of the cocycle lie in N",
					"∀t:(num→C). v(t) ∈ N.carrier",
					BySets(c.Assume(), group_cohomology.GroupCocycleCondition, function_module.FunModuleDef))
				c.Show(
					"f undoes g at each value",
					Funext(),
					c.ForEach(func(t *Expr[Fun[Nat, C]]) Action { return By(right, values.At(t)) }))
			}))
		b.Show(
			"so the induced maps on cohomology are inverse bijections",
			By(
				group_cohomology.GroupCochainComplex.Read(group_module.GroupModuleHomSource.Read(forward)),
				group_cohomology.GroupCochainComplex.Read(group_module.GroupModuleHomTarget.Read(forward)),
				group_cohomology.GroupCoefficientCochainMap.Read(forward),
				group_cohomology.GroupCoefficientCochainMap.Read(backward),
				first,
				second,
				cochain_complex.CohomologyMapBijective))
	}),
})}

// coefficientInflationRestrictionSquares — a homomorphism f of modules of G
// commutes in cohomology with inflation from G/H, f acting on the vectors
// fixed by the normal subgroup H, and with restriction to H.
var coefficientInflationRestrictionSquares = coefficientInflationRestrictionSquaresThm{family.Add(registry.ProofEntry{
	Name: "coefficientInflationRestrictionSquares",
	Key:  "prop_5cb4ea92ca0549b5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A,B). " +
			"∀N:module_ops(A,D). " +
			"∀act:(C→B→B). " +
			"∀β:(C→D→D). " +
			"∀H:set(C). " +
			"∀f:(B→D). " +
			"∀n:num.",
		Hypotheses: []string{"group_module_homomorphism(R,G,M,act,N,β,f)", "normal_subgroup(G,H)"},
		Conclusion: "(∀u:set((num→set(C))→B). " +
			"    u ∈ cohomology(«Q M»,n) ⇒ " +
			"    «vertical G»(«inflation M»(u)) = «inflation N»(«vertical Q»(u))) ∧ " +
			"(∀v:set((num→C)→B). " +
			"    v ∈ cohomology(«G M»,n) ⇒ " +
			"    «vertical H»(«restriction M»(v)) = «restriction N»(«vertical G»(v)))",
		Abbrev: Abbrev{
			{Name: "fixed M", Text: "restrict_module(M, group_invariants(restrict_group(G,H),M.carrier,act))"},
			{Name: "fixed N", Text: "restrict_module(N, group_invariants(restrict_group(G,H),N.carrier,β))"},
			{Name: "Q M", Text: "group_cochain_complex(R,quotient_group(G,H),«fixed M»,coset_action(act))"},
			{Name: "Q N", Text: "group_cochain_complex(R,quotient_group(G,H),«fixed N»,coset_action(β))"},
			{Name: "G M", Text: "group_cochain_complex(R,G,M,act)"},
			{Name: "G N", Text: "group_cochain_complex(R,G,N,β)"},
			{Name: "H M", Text: "group_cochain_complex(R,restrict_group(G,H),M,act)"},
			{Name: "H N", Text: "group_cochain_complex(R,restrict_group(G,H),N,β)"},
			{Name: "inclusion", Text: "λx:C. x"},
			{Name: "inflate M", Text: "λk:num. group_cochain_pullback(G,M,coset_map(G.mul,H),k)"},
			{Name: "inflate N", Text: "λk:num. group_cochain_pullback(G,N,coset_map(G.mul,H),k)"},
			{Name: "restrict M", Text: "λk:num. group_cochain_pullback(restrict_group(G,H),M,«inclusion»,k)"},
			{Name: "restrict N", Text: "λk:num. group_cochain_pullback(restrict_group(G,H),N,«inclusion»,k)"},
			{Name: "coefficient groups", Text: "λk:num. λu:((num→C)→B). λt:(num→C). f(u(t))"},
			{Name: "coefficient quotients", Text: "λk:num. λu:((num→set(C))→B). λt:(num→set(C)). f(u(t))"},
			{Name: "inflation M", Text: "cohomology_map(«G M»,«inflate M»,n)"},
			{Name: "inflation N", Text: "cohomology_map(«G N»,«inflate N»,n)"},
			{Name: "restriction M", Text: "cohomology_map(«H M»,«restrict M»,n)"},
			{Name: "restriction N", Text: "cohomology_map(«H N»,«restrict N»,n)"},
			{Name: "vertical Q", Text: "cohomology_map(«Q N»,«coefficient quotients»,n)"},
			{Name: "vertical G", Text: "cohomology_map(«G N»,«coefficient groups»,n)"},
			{Name: "vertical H", Text: "cohomology_map(«H N»,«coefficient groups»,n)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, D]],
		act *Arrow2[C, B, B],
		β *Arrow2[C, D, D],
		H *Expr[Set[C]],
		f *Arrow[B, D],
		n *Expr[Nat],
		equivariant, normal Fact,
	) {
		type S = Fun[Fun[Nat, C], B]
		type SQ = Fun[Fun[Nat, Set[C]], B]
		subgroup := b.Have(
			"H is a subgroup of G",
			"subgroup(G,H)",
			By(normal, group.NormalSubgroupSubgroup))
		onH := b.Have(
			"f stays equivariant for H",
			"group_module_homomorphism(R,restrict_group(G,H),M,act,N,β,f)",
			By(equivariant, subgroup, group_module.GroupModuleHomRestrict))
		onQuotient := b.Have(
			"on the vectors fixed by H, f is equivariant for G/H",
			"group_module_homomorphism( "+
				"    R,quotient_group(G,H),«fixed M»,coset_action(act),«fixed N»,coset_action(β),f)",
			By(equivariant, normal, group_module.EquivariantQuotientFixedMap))
		sourceG, targetG :=
			group_module.GroupModuleHomSource.Read(equivariant),
			group_module.GroupModuleHomTarget.Read(equivariant)
		linear := group_module.GroupModuleHomLinear.Read(equivariant)
		infSquare := b.Have(
			"coefficients commute with inflation on the cochains",
			Statement{
				Binders: "∀u:((num → set(C)) → B).",
				Hypotheses: []string{
					"u ∈ cocycles(«Q M», n)",
				},
				Conclusion: "«coefficient groups»(n, «inflate M»(n, u)) = " +
					"«inflate N»(n, «coefficient quotients»(n, u))",
			},
			Derive(func(c *Argument) {
				c.FixAs[SQ]("u")
				c.Assume()
				c.Show(
					"pulling back along the projection commutes with f",
					By(linear, cochainPullbackCoefficientSquare))
			}))
		resSquare := b.Have(
			"coefficients commute with restriction on the cochains",
			Statement{
				Binders: "∀u:((num → C) → B).",
				Hypotheses: []string{
					"u ∈ cocycles(«G M», n)",
				},
				Conclusion: "«coefficient groups»(n, «restrict M»(n, u)) = " +
					"«restrict N»(n, «coefficient groups»(n, u))",
			},
			Derive(func(c *Argument) {
				c.FixAs[S]("u")
				c.Assume()
				c.Show(
					"pulling back along the inclusion commutes with f",
					By(linear, cochainPullbackCoefficientSquare))
			}))
		b.Do(SplitConj(
			Case(
				"the inflation square on classes",
				Derive(func(c *Argument) {
					c.FixAs[Set[SQ]]("u")
					c.Show(
						"the square commutes on the cocycles",
						By(
							c.Assume(),
							group_cohomology.GroupCochainComplex.Read(group_module.GroupModuleHomSource.Read(onQuotient)),
							group_cohomology.GroupCochainComplex.Read(group_module.GroupModuleHomTarget.Read(onQuotient)),
							group_cohomology.GroupCochainComplex.Read(sourceG),
							group_cohomology.GroupCochainComplex.Read(targetG),
							GroupPremises(sourceG, normal, quotientInflationCochainMap.At(R, G, M, act, H)),
							GroupPremises(targetG, normal, quotientInflationCochainMap.At(R, G, N, β, H)),
							group_cohomology.GroupCoefficientCochainMap.Read(onQuotient),
							group_cohomology.GroupCoefficientCochainMap.Read(equivariant),
							infSquare,
							cochain_complex.CohomologyMapSquare))
				})),
			Case(
				"the restriction square on classes",
				Derive(func(c *Argument) {
					c.FixAs[Set[S]]("v")
					c.Show(
						"the square commutes on the cocycles",
						By(
							c.Assume(),
							group_cohomology.GroupCochainComplex.Read(sourceG),
							group_cohomology.GroupCochainComplex.Read(group_module.GroupModuleHomSource.Read(onH)),
							group_cohomology.GroupCochainComplex.Read(targetG),
							group_cohomology.GroupCochainComplex.Read(group_module.GroupModuleHomTarget.Read(onH)),
							GroupPremises(
								sourceG, subgroup, group_cohomology.SubgroupRestrictionCochainMap.At(R, G, M, act, H)),
							GroupPremises(targetG, subgroup, group_cohomology.SubgroupRestrictionCochainMap.At(R, G, N, β, H)),
							group_cohomology.GroupCoefficientCochainMap.Read(equivariant),
							group_cohomology.GroupCoefficientCochainMap.Read(onH),
							resSquare,
							cochain_complex.CohomologyMapSquare))
				})),
		))
	}),
})}

// inflationRestrictionAcrossCoefficients — inflation–restriction exactness
// in degree n passes along inverse homomorphisms f, g of modules of G: when
// inflation from G/H is one-to-one and its image the kernel of restriction
// to H for N, the same holds for M.
var inflationRestrictionAcrossCoefficients = inflationRestrictionAcrossCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "inflationRestrictionAcrossCoefficients",
	Key:  "prop_e743ab7aad7cfef9",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A,B). " +
			"∀N:module_ops(A,D). " +
			"∀act:(C→B→B). " +
			"∀β:(C→D→D). " +
			"∀H:set(C). " +
			"∀f:(B→D). " +
			"∀g:(D→B). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module_homomorphism(R,G,M,act,N,β,f)", "group_module_homomorphism(R,G,N,β,M,act,g)",
			"∀u:B. u ∈ M.carrier ⇒ g(f(u)) = u", "∀v:D. v ∈ N.carrier ⇒ f(g(v)) = v",
			"normal_subgroup(G,H)", "injective_on(cohomology(«Q N»,n),«inflation N»)",
			"exact_at( " +
				"    coboundaries(«H N»,n),cohomology(«Q N»,n),cohomology(«G N»,n),«inflation N»,«restriction N»)",
		},
		Conclusion: "injective_on(cohomology(«Q M»,n),«inflation M») ∧ " +
			"exact_at( " +
			"    coboundaries(«H M»,n),cohomology(«Q M»,n),cohomology(«G M»,n),«inflation M»,«restriction M»)",
		Abbrev: Abbrev{
			{Name: "fixed set M", Text: "group_invariants(restrict_group(G,H),M.carrier,act)"},
			{Name: "fixed set N", Text: "group_invariants(restrict_group(G,H),N.carrier,β)"},
			{Name: "fixed M", Text: "restrict_module(M,«fixed set M»)"},
			{Name: "fixed N", Text: "restrict_module(N,«fixed set N»)"},
			{Name: "Q M", Text: "group_cochain_complex(R,quotient_group(G,H),«fixed M»,coset_action(act))"},
			{Name: "Q N", Text: "group_cochain_complex(R,quotient_group(G,H),«fixed N»,coset_action(β))"},
			{Name: "G M", Text: "group_cochain_complex(R,G,M,act)"},
			{Name: "G N", Text: "group_cochain_complex(R,G,N,β)"},
			{Name: "H M", Text: "group_cochain_complex(R,restrict_group(G,H),M,act)"},
			{Name: "H N", Text: "group_cochain_complex(R,restrict_group(G,H),N,β)"},
			{Name: "inflate M", Text: "λk:num. group_cochain_pullback(G,M,coset_map(G.mul,H),k)"},
			{Name: "inflate N", Text: "λk:num. group_cochain_pullback(G,N,coset_map(G.mul,H),k)"},
			{Name: "restrict M", Text: "λk:num. group_cochain_pullback(restrict_group(G,H),M,λx:C. x,k)"},
			{Name: "restrict N", Text: "λk:num. group_cochain_pullback(restrict_group(G,H),N,λx:C. x,k)"},
			{Name: "coefficient groups", Text: "λk:num. λu:((num→C)→D). λt:(num→C). g(u(t))"},
			{Name: "coefficient quotients", Text: "λk:num. λu:((num→set(C))→D). λt:(num→set(C)). g(u(t))"},
			{Name: "inflation M", Text: "cohomology_map(«G M»,«inflate M»,n)"},
			{Name: "inflation N", Text: "cohomology_map(«G N»,«inflate N»,n)"},
			{Name: "restriction M", Text: "cohomology_map(«H M»,«restrict M»,n)"},
			{Name: "restriction N", Text: "cohomology_map(«H N»,«restrict N»,n)"},
			{Name: "vertical Q", Text: "cohomology_map(«Q M»,«coefficient quotients»,n)"},
			{Name: "vertical H", Text: "cohomology_map(«H M»,«coefficient groups»,n)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		N *Expr[ModuleOps[A, D]],
		act *Arrow2[C, B, B],
		β *Arrow2[C, D, D],
		H *Expr[Set[C]],
		f *Arrow[B, D],
		g *Arrow[D, B],
		n *Expr[Nat],
		forward, backward, left, right, normal, injective, exact Fact,
	) {
		type T = Fun[Fun[Nat, C], D]
		subgroup := b.Have(
			"H is a subgroup of G",
			"subgroup(G,H)",
			By(normal, group.NormalSubgroupSubgroup))
		onH := b.Have(
			"f stays equivariant for H",
			"group_module_homomorphism(R,restrict_group(G,H),M,act,N,β,f)",
			By(forward, subgroup, group_module.GroupModuleHomRestrict))
		backOnH := b.Have(
			"and so does g",
			"group_module_homomorphism(R,restrict_group(G,H),N,β,M,act,g)",
			By(backward, subgroup, group_module.GroupModuleHomRestrict))
		onQuotient := b.Have(
			"on the vectors fixed by H, f is equivariant for G/H",
			"group_module_homomorphism( "+
				"    R,quotient_group(G,H),«fixed M»,coset_action(act),«fixed N»,coset_action(β),f)",
			By(forward, normal, group_module.EquivariantQuotientFixedMap))
		backOnQuotient := b.Have(
			"and so is g",
			"group_module_homomorphism( "+
				"    R,quotient_group(G,H),«fixed N»,coset_action(β),«fixed M»,coset_action(act),g)",
			By(backward, normal, group_module.EquivariantQuotientFixedMap))
		fixedInverse := b.Have(
			"f and g stay inverse on the vectors fixed by H",
			"(∀u:B. u ∈ «fixed M».carrier ⇒ g(f(u)) = u) ∧ (∀v:D. v ∈ «fixed N».carrier ⇒ f(g(v)) = v)",
			By(left, right, group_module.GroupInvariantsMembership, module_record.RestrictModuleFields))
		quotient := b.Have(
			"g is onto in the cohomology of G/H",
			"image(«vertical Q»,cohomology(«Q N»,n)) = cohomology(«Q M»,n)",
			By(backOnQuotient, onQuotient, fixedInverse, coefficientCohomologyBijection))
		middle := b.Conjuncts(
			GroupPremises(
				backward, forward, right, left, coefficientCohomologyBijection.At(R, G, N, M, β, act, g, f, n)),
			"g is onto in the cohomology of G",
			"and one-to-one")
		restricted := b.Have(
			"g is one-to-one in the cohomology of H",
			"injective_on(cohomology(«H N»,n),«vertical H»)",
			By(backOnH, onH, right, left, coefficientCohomologyBijection))
		complexHN := group_cohomology.GroupCochainComplex.Read(
			group_module.GroupModuleHomSource.Read(backOnH))
		carry := b.Have(
			"restriction carries the classes of G to classes of H",
			"∀u:set((num→C)→D). u ∈ cohomology(«G N»,n) ⇒ «restriction N»(u) ∈ cohomology(«H N»,n)",
			Derive(func(c *Argument) {
				c.FixAs[Set[T]]("u")
				c.Show(
					"restriction is a cochain map",
					By(
						c.Assume(),
						group_cohomology.GroupCochainComplex.Read(group_module.GroupModuleHomTarget.Read(forward)),
						complexHN,
						GroupPremises(
							group_module.GroupModuleHomTarget.Read(forward),
							subgroup,
							group_cohomology.SubgroupRestrictionCochainMap.At(R, G, N, β, H)),
						cochain_complex.CohomologyMapClass))
			}))
		zero := b.Conjuncts(
			b.Have(
				"the zero class of H goes to the zero class",
				"coboundaries(«H N»,n) ∈ cohomology(«H N»,n) ∧ "+
					"«vertical H»(coboundaries(«H N»,n)) = coboundaries(«H M»,n)",
				By(
					complexHN,
					group_cohomology.GroupCochainComplex.Read(group_module.GroupModuleHomTarget.Read(backOnH)),
					group_cohomology.GroupCoefficientCochainMap.Read(backOnH),
					cochain_complex.CohomologyZeroClass,
					cochain_complex.CohomologyMapZero)),
			"the zero class is a class",
			"which g keeps")
		squares := b.Conjuncts(
			GroupPremises(
				backward, normal, coefficientInflationRestrictionSquares.At(R, G, N, M, β, act, H, g, n)),
			"g commutes with inflation",
			"and with restriction")
		b.Show(
			"transport injectivity and exactness across the bijections",
			By(
				injective,
				exact,
				zero[0],
				carry,
				quotient,
				middle[0],
				middle[1],
				restricted,
				zero[1],
				squares[0],
				squares[1],
				module_homomorphism.ExactAcrossBijections))
	}),
})}
