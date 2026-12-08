package finite_group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/sylow"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SylowDetectsCohomologyClass — a class of positive degree of a finite
// group whose restriction to every Sylow subgroup is zero is zero: the
// order of the group kills the class, and a prime dividing the class's
// order would divide the index of a Sylow subgroup, which kills it too.
var SylowDetectsCohomologyClass = sylowDetectsCohomologyClassThm{family.Add(registry.ProofEntry{
	Name: "SylowDetectsCohomologyClass",
	Key:  "prop_97a6caeae844eed7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀n:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"0 < n",
			"c ∈ cocycles(«cochains», n)",
			"∀p:num. ∀P:set(C). " +
				"    nat_prime(p) ∧ sylow_subgroup(G, p, P) ⇒ " +
				"    group_cochain_pullback(restrict_group(G, P), M, λx:C. x, n, c) ∈ " +
				"    coboundaries(group_cochain_complex(R, restrict_group(G, P), M, act), n)",
		},
		Conclusion: "c ∈ coboundaries(«cochains», n)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "cocycleGroup", Text: "mk_group(«cochains».add, " +
				"    «cochains».zero, " +
				"    «cochains».neg, " +
				"    cocycles(«cochains», n))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, C], B],
		given Fact,
	) {
		type Cochain = Fun[Fun[Nat, C], B]
		Q := a.TermAs[chain_complex.ComplexOps[A, Cochain]]("«cochains»")
		Z := a.TermAs[GroupOps[Cochain]]("«cocycleGroup»")
		boundaries := a.TermAs[Set[Cochain]]("coboundaries(«cochains», n)")
		size := a.TermAs[Nat]("card(G.carrier)")
		one := a.TermAs[Nat]("1")
		facts := a.Conjuncts(
			given,
			"G acts on M",
			"G is finite",
			"the degree is positive",
			"c is a cocycle",
			"its restriction to every Sylow subgroup is a coboundary")
		acted, finite, positive, member, sylowRestrictions :=
			facts[0], facts[1], facts[2], facts[3], facts[4]
		groupOn := group_action.ActingGroup.Read(group_module.GroupModuleAction.Read(acted))
		complex := a.Have(
			"the group cochains form a complex",
			"cochain_complex(R, «cochains»)",
			By(acted, group_cohomology.GroupCochainComplex.At(R, G, M, act)))
		cocycles := a.Have(
			"the coboundaries form a subgroup of the cocycle group",
			"group_on(«cocycleGroup») ∧ subgroup(«cocycleGroup», coboundaries(«cochains», n))",
			By(complex, At(cochain_complex.CocycleGroup, R, Q, n)))
		d, period := a.ObtainAs[Nat](
			"the exponents reaching the coboundary subgroup are the multiples of the order d of the class",
			"∃d:num. ∀k:num. "+
				"    monoid_pow(«cochains».add, «cochains».zero, c, k) ∈ coboundaries(«cochains», n) ⇔ d ∣ k",
			By(cocycles, member, group.PowInSubgroupIffDivides.At(Z, c, boundaries)))
		killed := a.Have(
			"the group order annihilates the class of c",
			"monoid_pow(«cochains».add, «cochains».zero, c, card(G.carrier)) ∈ coboundaries(«cochains», n)",
			By(member, acted, finite, positive, group_cohomology.RestrictionCorestriction.At(R, G, M, act, n)))
		divides := a.Have(
			"d divides the group order",
			"d ∣ card(G.carrier)",
			By(killed, period.At(size)))
		dPositive := a.Have(
			"d is positive",
			"0 < d",
			ByArith(
				divides,
				finite,
				finite_group.CarrierCardPositive.Read(groupOn),
				nat_divides.ZeroDivides.At(size)))
		unit := a.Unless(
			a.Term("1 < d"),
			"if d is greater than one, a prime divisor of it divides a Sylow index",
			Given(func(e *Argument, larger Fact) {
				p, prime := e.ObtainAs[Nat](
					"choose a prime divisor of d",
					"∃p:num. nat_prime(p) ∧ p ∣ d",
					By(larger, nat_prime.PrimeFactor.At(d)))
				P, sylowP := e.ObtainAs[Set[C]](
					"choose a Sylow p-subgroup of G",
					"∃P:set(C). sylow_subgroup(G, p, P)",
					By(groupOn, finite, prime, sylow.SylowExists.At(G, p)))
				index := e.TermAs[Nat]("card(left_cosets(G.mul, G.carrier, P))")
				finiteIndex := e.Have(
					"there are finitely many cosets of P",
					"finite(left_cosets(G.mul, G.carrier, P))",
					By(
						finite,
						quotient_group.LeftCosetsFinite.At(
							e.TermAs[Fun2[C, C, C]]("G.mul"), e.TermAs[Set[C]]("G.carrier"), P)))
				indexKills := e.Have(
					"by restriction and corestriction the index of P annihilates c",
					"monoid_pow(«cochains».add, «cochains».zero, c, card(left_cosets(G.mul, G.carrier, P))) ∈ "+
						"coboundaries(«cochains», n)",
					By(
						acted,
						sylow.SylowSubgroupSubgroup.Read(sylowP),
						finiteIndex,
						member,
						prime,
						sylowP,
						sylowRestrictions.At(p, P),
						group_cohomology.RestrictionCorestriction.At(R, G, M, act, n)))
				contradiction := e.Have(
					"p divides the index of P through d",
					"p ∣ card(left_cosets(G.mul, G.carrier, P))",
					By(prime, period.At(index), indexKills, nat_divides.DividesTrans.At(p, d, index)))
				e.Show(
					"a Sylow index is prime to p",
					By(contradiction, sylow.SylowSubgroupIndexNotDivisible.Read(sylowP)))
			}))
		first := a.Have(
			"so d is 1, and the first power is a coboundary",
			"monoid_pow(«cochains».add, «cochains».zero, c, 1) ∈ coboundaries(«cochains», n)",
			ByArith(dPositive, unit, period.At(one), nat_divides.DividesRefl.At(one)))
		a.Show(
			"the first power is c itself",
			By(member, cocycles, first, group.PowOne.At(Z, c)))
	}),
})}

// SylowDetectsCohomology — a module of a finite group whose cohomology in a
// positive degree vanishes on every Sylow subgroup has none in that degree:
// a cocycle restricts to a cocycle, so a coboundary, on each Sylow
// subgroup, and the Sylow subgroups detect its class.
var SylowDetectsCohomology = sylowDetectsCohomologyThm{family.Add(registry.ProofEntry{
	Name: "SylowDetectsCohomology",
	Key:  "prop_3260431024e75ae1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num.",
		Hypotheses: []string{
			"group_module(R, G, M, act)",
			"finite(G.carrier)",
			"0 < n",
			"∀p:num. ∀P:set(C). " +
				"    nat_prime(p) ∧ sylow_subgroup(G, p, P) ⇒ " +
				"    cocycles(group_cochain_complex(R, restrict_group(G, P), M, act), n) = " +
				"    coboundaries(group_cochain_complex(R, restrict_group(G, P), M, act), n)",
		},
		Conclusion: "cocycles(«cochains», n) = coboundaries(«cochains», n)",
		Abbrev:     Abbrev{{Name: "cochains", Text: "group_cochain_complex(R, G, M, act)"}},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		M *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		n *Expr[Nat],
		given Fact,
	) {
		type Cochain = Fun[Fun[Nat, C], B]
		facts := a.Conjuncts(
			given,
			"G acts on M",
			"G is finite",
			"the degree is positive",
			"the cohomology of every Sylow subgroup vanishes in degree n")
		acted, finite, positive, sylowVanishing := facts[0], facts[1], facts[2], facts[3]
		complex := a.Have(
			"the group cochains form a complex",
			"cochain_complex(R, «cochains»)",
			By(acted, group_cohomology.GroupCochainComplex.At(R, G, M, act)))
		contained := a.Have(
			"every cocycle is a coboundary",
			"cocycles(«cochains», n) ⊆ coboundaries(«cochains», n)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				c := b.FixAs[Cochain]("c")
				member := b.Assume()
				restricted := b.Have(
					"the restriction of c to every Sylow subgroup is a coboundary",
					Statement{
						Binders:    "∀p:num. ∀P:set(C).",
						Hypotheses: []string{"nat_prime(p)", "sylow_subgroup(G, p, P)"},
						Conclusion: "group_cochain_pullback(restrict_group(G, P), M, λx:C. x, n, c) ∈ " +
							"coboundaries(group_cochain_complex(R, restrict_group(G, P), M, act), n)",
					},
					Derive(func(e *Argument) {
						p, P := e.FixAs[Nat]("p"), e.FixAs[Set[C]]("P")
						chosen := e.Conjuncts(
							e.Assume(),
							"p is prime",
							"P is a Sylow p-subgroup")
						prime, sylowP := chosen[0], chosen[1]
						isP := sylow.SylowSubgroupSubgroup.Read(sylowP)
						H := e.TermAs[GroupOps[C]]("restrict_group(G, P)")
						cochainsP := e.Have(
							"the cochains of P are a complex",
							"cochain_complex(R, group_cochain_complex(R, restrict_group(G, P), M, act))",
							By(
								isP,
								acted,
								At(group_module.GroupModuleRestrict, R, G, M, act, P),
								group_cohomology.GroupCochainComplex.At(R, H, M, act)))
						restriction := e.Have(
							"restriction is a cochain map",
							"cochain_map(R, "+
								"    «cochains», "+
								"    group_cochain_complex(R, restrict_group(G, P), M, act), "+
								"    λk:num. group_cochain_pullback(restrict_group(G, P), M, λx:C. x, k))",
							By(acted, isP, At(group_cohomology.SubgroupRestrictionCochainMap, R, G, M, act, P)))
						cocycle := e.Have(
							"the restriction of c is a cocycle of P",
							"group_cochain_pullback(restrict_group(G, P), M, λx:C. x, n, c) ∈ "+
								"cocycles(group_cochain_complex(R, restrict_group(G, P), M, act), n)",
							By(member, complex, cochainsP, restriction, cochain_complex.CochainMapCocycles))
						e.Show(
							"so a coboundary of P",
							By(prime, sylowP, cocycle, sylowVanishing.At(p, P)))
					}))
				b.Show(
					"so the Sylow subgroups detect the class of c",
					By(
						acted,
						finite,
						positive,
						member,
						restricted,
						At(SylowDetectsCohomologyClass, R, G, M, act, n, c)))
			}))
		a.Show(
			"the two subspaces agree",
			BySets(contained, cochain_complex.CoboundariesSubsetCocycles.Read(complex).At(n)))
	}),
})}
