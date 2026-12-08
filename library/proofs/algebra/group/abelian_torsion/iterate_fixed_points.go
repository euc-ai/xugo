// iterate_fixed_points.go — finite ℓ-torsion from fixed-point counts of the ℓ^k-th iterates of an endomorphism
// that grow at most like ℓ^(c + r·k) (LinearGrowthFiniteLayer), and the lemmas its proof reads.

package abelian_torsion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// LinearGrowthFiniteLayer — if the fixed points of the ℓ^k-th iterate of an endomorphism σ have order at most
// ℓ^(c + r·k) and exhaust the ℓ-torsion, the ℓ-torsion is finite.
var LinearGrowthFiniteLayer = linearGrowthFiniteLayerThm{family.Add(registry.ProofEntry{
	Name: "LinearGrowthFiniteLayer",
	Key:  "prop_8d62b2c35582aecc",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀σ:(A → A). ∀l c r:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"group_homomorphism(G, G, σ)",
			"∀k:num. finite(«fixedPoints»(k)) ∧ card(«fixedPoints»(k)) ≤ l ^ (c + r * k)",
			"∀x:A. x ∈ group_torsion(G, l) ⇒ (∃k:num. function_iterate(σ, l ^ k, x) = x)",
		},
		Conclusion: "finite(group_torsion(G, l))",
		Abbrev: Abbrev{
			// The points of the ℓ-torsion killed by the n-th iterate of σ − 1.
			{Name: "stage", Text: "λn:num. " +
				"    group_kernel(G.one, group_torsion(G, l), function_iterate(«difference»(G, σ), n))"},
		},
	}, boundedFixedPointsFiniteTorsion),
	Reading: "σ need not be invertible and the group need not be torsion: only the " +
		"ℓ-torsion is read, and of the fixed points only their number. Primality is used for " +
		"the identity (σ − 1)^(ℓ^k) = σ^(ℓ^k) − 1 on the ℓ-torsion. Neither hypothesis on the " +
		"fixed points can be dropped. On an infinite direct sum of cyclic groups of order ℓ " +
		"the shift fixes only the unit under every iterate, so the count is bounded while the " +
		"ℓ-torsion is infinite; the identity plus the backward shift has every member fixed " +
		"by some iterate and ℓ^(ℓ^k) fixed points at stage k, which no linear exponent bounds.",
})}

// boundedFixedPointsFiniteTorsion — the kernels of the iterates of σ − 1 on the ℓ-torsion form an increasing
// chain of subgroups that stalls only at the ℓ-torsion; the kernel of the ℓ^k-th iterate lies in the fixed
// points of σ^(ℓ^k), so it has at most ℓ^(c + r·k) points; a chain of finite subgroups so bounded has finite
// union.
func boundedFixedPointsFiniteTorsion(ctx *Script, headline string) *GoalStackNode {
	boundedSubgroupChainFinite := boundedSubgroupChainFinite(ctx)
	differenceEndomorphism := differenceEndomorphism(ctx)
	torsionKernelSubgroup := torsionKernelSubgroup(ctx)
	iterateKernelFiltration := iterateKernelFiltration(ctx)
	return ctx.Theorem(headline, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		σ *Arrow[A, A],
		l, c, r *Expr[Nat],
		prime Fact,
		abelian abelian_group.AbelianGroupFact[on.G],
		hom, fixedBounds, periods Fact,
	) {
		grp := abelian_group.GroupOn.Read(abelian)
		D := a.TermAs[Fun[A, A]]("«difference»(G,σ)")
		torsion := a.TermAs[Set[A]]("group_torsion(G,l)")
		difference := a.Conjuncts(
			GroupPremises(abelian, hom, At(differenceEndomorphism, G, σ)),
			"σ − 1 is an endomorphism",
			"σ(x) is x times (σ − 1)(x)")
		torsionInG := a.Have(
			"ℓ-torsion points lie in G",
			"∀x:A. x∈group_torsion(G,l) ⇒ x∈G.carrier",
			BySets(At(GroupTorsionDef, G, l)))
		fixedCriterion := a.Have(
			"on the ℓ-torsion, σ^(ℓ^k) fixes exactly the points that (σ − 1)^(ℓ^k) kills",
			Statement{
				Binders:    "∀k:num. ∀x:A.",
				Hypotheses: []string{"x∈group_torsion(G,l)"},
				Conclusion: "(function_iterate(σ,l^k,x)=x ⇔ function_iterate(«difference»(G,σ),l^k,x)=G.one)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				x := b.FixAs[A]("x")
				torsionPoint := b.Assume()
				split := b.Have(
					"σ^(ℓ^k)(x) is x times (σ − 1)^(ℓ^k)(x), as σ(z) = z·(σ − 1)(z) on the ℓ-torsion",
					"function_iterate(σ,l^k,x)=G.mul(x,function_iterate(«difference»(G,σ),l^k,x))",
					By(
						prime,
						abelian,
						hom,
						difference[0],
						difference[1],
						torsionInG,
						torsionPoint,
						At(PrimePowerIterateSplit, G, σ, D, l, k, x)))
				members := b.Have(
					"x and its iterated difference lie in G",
					"x∈G.carrier ∧ function_iterate(«difference»(G,σ),l^k,x)∈G.carrier",
					By(
						difference[0],
						torsionPoint,
						torsionInG.At(x),
						At(group_homomorphism.IterateHom, G, D, b.TermAs[Nat]("l^k")),
						At(
							group_homomorphism.MapIn, G, G, b.TermAs[Fun[A, A]]("function_iterate(«difference»(G,σ),l^k)"), x)))
				b.Show(
					"cancel x from x times the iterate against x times one",
					By(
						grp,
						split,
						members,
						At(group.OneIn, G),
						At(group.RightIdentityOn, G, x),
						At(
							group.LeftCancelOn,
							G,
							x,
							b.TermAs[A]("function_iterate(«difference»(G,σ),l^k,x)"),
							b.TermAs[A]("G.one"))))
			}))

		chain := a.Have(
			"the kernels of the iterates of σ − 1 on the ℓ-torsion "+
				"are subgroups, increase, and stall only at the ℓ-torsion",
			"(∀n:num. subgroup(G, «stage»(n))) ∧ "+
				"(∀n:num. «stage»(n) = «stage»(suc(n)) ⇒ group_torsion(G, l) = «stage»(n)) ∧ "+
				"(∀n m:num. n ≤ m ⇒ «stage»(n) ⊆ «stage»(m))",
			Derive(func(b *Argument) {
				killed := b.Have(
					"every ℓ-torsion point is killed by some iterate of σ − 1",
					"∀x:A. x∈group_torsion(G,l) ⇒ ∃m:num. function_iterate(«difference»(G,σ),m,x)=G.one",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						torsionPoint := c.Assume()
						k, period := c.UnpackAs[Nat](GroupPremises(torsionPoint, periods.At(x)), "k")
						c.Take(c.TermAs[Nat]("l^k"))
						c.Show(
							"σ^(ℓ^k) fixes x, so (σ − 1)^(ℓ^k) kills it",
							By(period, torsionPoint, fixedCriterion.At(k, x)))
					}))
				stable := b.Have(
					"σ − 1 keeps the ℓ-torsion",
					"∀x:A. x∈group_torsion(G,l) ⇒ «difference»(G,σ,x)∈group_torsion(G,l)",
					By(difference[0], At(HomomorphismKeepsTorsion, G, G, D, l)))
				unit := b.Have(
					"σ − 1 fixes the unit",
					"«difference»(G,σ,G.one)=G.one",
					By(difference[0], At(group_homomorphism.MapOne, G, G, D)))
				b.Show(
					"the kernels are subgroups, and a locally nilpotent map's kernels stall only at the whole set",
					By(
						abelian,
						difference[0],
						stable,
						unit,
						killed,
						At(torsionKernelSubgroup, G, D, l),
						At(iterateKernelFiltration, torsion, D, b.TermAs[A]("G.one"))))
			}))
		laws := a.Conjuncts(
			chain,
			"each kernel is a subgroup",
			"the chain stalls only at the ℓ-torsion",
			"the kernels increase")

		sampled := a.Have(
			"the kernel of (σ − 1)^(ℓ^k) lies in the fixed points "+
				"of σ^(ℓ^k), so it is finite of order at most ℓ^(c + r·k)",
			"∀k:num. finite(«stage»(l ^ k)) ∧ card(«stage»(l ^ k)) ≤ l ^ (c + r * k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				stageK := b.TermAs[Set[A]]("«stage»(l^k)")
				fixedK := b.TermAs[Set[A]]("«fixedPoints»(k)")
				inFixed := b.Have(
					"an ℓ-torsion point that (σ − 1)^(ℓ^k) kills is fixed by σ^(ℓ^k)",
					"«stage»(l ^ k) ⊆ «fixedPoints»(k)",
					Derive(func(c *Argument) {
						c.Do(Unfold(set_basic.SubsetDef))
						x := c.FixAs[A]("x")
						member := c.Assume()
						kernelPoint := c.Have(
							"x is an ℓ-torsion point that (σ − 1)^(ℓ^k) kills",
							"x∈group_torsion(G,l) ∧ function_iterate(«difference»(G,σ),l^k,x)=G.one",
							By(
								member,
								At(
									group_homomorphism.InKernel,
									c.TermAs[A]("G.one"),
									torsion,
									c.TermAs[Fun[A, A]]("function_iterate(«difference»(G,σ),l^k)"),
									x)))
						c.Show(
							"by the criterion σ^(ℓ^k) fixes x",
							BySets(kernelPoint, fixedCriterion.At(k, x), torsionInG.At(x)))
					}))
				b.Show(
					"a subset of a finite fixed-point set is finite and no larger",
					ByArith(
						fixedBounds.At(k),
						inFixed,
						finite_set.FiniteSubset.At(stageK, fixedK),
						cardinality.CardSubset.At(stageK, fixedK)))
			}))

		base := a.Have(
			"ℓ is at least two",
			"2≤l",
			By(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		finiteStages := a.Have(
			"every kernel lies in the finite kernel at ℓ^n",
			"∀n:num. finite(«stage»(n))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				power := b.TermAs[Nat]("l^n")
				indexBound := b.Have(
					"n is at most ℓ^n",
					"n≤l^n",
					ByArith(base, nat_order.LessThanPowSelf.At(l, n)))
				b.Show(
					"the kernel at n lies in the kernel at ℓ^n",
					By(
						indexBound,
						laws[2].At(n, power),
						sampled.At(n),
						finite_set.FiniteSubset.At(b.TermAs[Set[A]]("«stage»(n)"), b.TermAs[Set[A]]("«stage»(l^n)"))))
			}))
		a.Show(
			"the bounded chain of finite kernels has a finite union, the ℓ-torsion",
			ByArith(
				grp,
				base,
				finiteStages,
				laws[0],
				laws[1],
				laws[2],
				sampled,
				At(boundedSubgroupChainFinite, G, l, c, r, torsion, a.TermAs[Fun[Nat, Set[A]]]("«stage»"))))
	})
}

// differenceEndomorphism — the difference of an endomorphism from the identity is an endomorphism, and a point
// times its difference is its image.
func differenceEndomorphism(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀G:abelian_group_on(A). ∀f:(A→A).",
		Hypotheses: []string{"group_homomorphism(G,G,f)"},
		Conclusion: "group_homomorphism(G,G,«difference»(G,f)) ∧ " +
			"(∀x:A. x∈G.carrier ⇒ f(x)=G.mul(x,«difference»(G,f,x)))",
	}, func(
		a *Argument,
		abelian abelian_group.AbelianGroupFact[on.G],
		f *Arrow[A, A],
		endomorphism Fact,
	) {
		groupLaw := a.Have(
			"an abelian group is a group",
			"group_on(G)",
			By(abelian, At(abelian_group.GroupOn, a.TermAs[GroupOps[A]]("G"))))
		monoid := abelian_group.MonoidOn.Read(abelian)
		factors := a.Have(
			"the inverse and the homomorphic image belong to the group",
			"∀x:A. x∈G.carrier ⇒ G.inv(x)∈G.carrier ∧ f(x)∈G.carrier",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				carrierMember := b.Assume()
				b.Show(
					"the inverse law and the endomorphism's carrier law at x",
					By(
						carrierMember,
						groupLaw,
						endomorphism,
						At(group.InvIn, b.TermAs[GroupOps[A]]("G"), x),
						At(group_homomorphism.MapIn, b.TermAs[GroupOps[A]]("G"), b.Term("G"), f, x)))
			}))
		mapsInto := a.Have(
			"the difference takes values in the group",
			"∀x:A. x∈G.carrier ⇒ «difference»(G,f,x)∈G.carrier",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Show(
					"a product of two group elements is a group element",
					By(
						At(factors, x),
						groupLaw,
						At(group.MulIn, b.TermAs[GroupOps[A]]("G"), b.TermAs[A]("G.inv(x)"), b.TermAs[A]("f(x)"))))
			}))
		preservesProduct := a.Have(
			"the difference of the identity from the given map preserves products",
			Statement{
				Binders:    "∀x y:A.",
				Hypotheses: []string{"x∈G.carrier ∧ y∈G.carrier"},
				Conclusion: "«difference»(G,f,G.mul(x,y))=G.mul(«difference»(G,f,x),«difference»(G,f,y))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				bothMembers := b.Assume()
				rearrangement := b.Have(
					"the four factors regroup into the two differences",
					"G.mul(G.mul(G.inv(y), G.inv(x)), G.mul(f(x), f(y))) = "+
						"G.mul(«difference»(G, f, x), «difference»(G, f, y))",
					By(
						bothMembers,
						At(factors, x),
						At(factors, y),
						comm_monoid.CommOn.Read(monoid).AsFact().At(b.TermAs[A]("G.inv(y)"), b.TermAs[A]("G.inv(x)")),
						comm_monoid.InterchangeOn.Read(monoid).AsFact().At(
							b.TermAs[A]("G.inv(x)"),
							b.TermAs[A]("G.inv(y)"),
							b.TermAs[A]("f(x)"),
							b.TermAs[A]("f(y)"))))
				b.Show(
					"the inverse of a product, the image of a product, and the regrouping",
					By(
						rearrangement,
						groupLaw,
						endomorphism,
						bothMembers,
						At(group.InvMulOn, b.TermAs[GroupOps[A]]("G"), x, y),
						At(
							group_homomorphism.MapMul,
							b.TermAs[GroupOps[A]]("G"),
							b.Term("G"),
							f,
							x,
							y)))
			}))
		differenceEndomorphism := a.Have(
			"the difference preserves the carrier and multiplication",
			"group_homomorphism(G,G,«difference»(G,f))",
			By(
				groupLaw,
				mapsInto,
				preservesProduct,
				At(
					group_homomorphism.GroupHomomorphism,
					a.TermAs[GroupOps[A]]("G"),
					a.Term("G"),
					a.Term("«difference»(G,f)"))))
		recover := a.Have(
			"multiplying the difference by the original point recovers its image",
			"∀x:A. x∈G.carrier ⇒ f(x)=G.mul(x,«difference»(G,f,x))",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Show(
					"x times x⁻¹ cancels",
					By(
						groupLaw,
						At(factors, x),
						At(group.MulInvCancelLeftOn, b.TermAs[GroupOps[A]]("G"), x, b.TermAs[A]("f(x)"))))
			}))
		a.Show(
			"the endomorphism and the recovery formula",
			By(differenceEndomorphism, recover))
	})
}

// torsionKernelSubgroup — the points of the ℓ-torsion killed by an iterate of an endomorphism form a subgroup.
func torsionKernelSubgroup(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀G:abelian_group_on(A). ∀q:(A→A). ∀l:num.",
		Hypotheses: []string{"group_homomorphism(G,G,q)"},
		Conclusion: "∀n:num. subgroup(G,group_kernel(G.one,group_torsion(G,l),function_iterate(q,n)))",
	}, func(
		a *Argument,
		abelian abelian_group.AbelianGroupFact[on.G],
		q *Arrow[A, A],
		l *Expr[Nat],
		endomorphism Fact,
		n *Expr[Nat],
	) {
		torsionSubgroup := a.Have(
			"the ℓ-torsion is a subgroup, the kernel of the ℓ-th power",
			"subgroup(G,group_torsion(G,l))",
			By(GroupTorsionSubgroup.Read(abelian).At(l)))
		iteratedMap := a.Have(
			"every iterate of q is an endomorphism",
			"group_homomorphism(G,G,function_iterate(q,n))",
			By(endomorphism, At(group_homomorphism.IterateHom, a.TermAs[GroupOps[A]]("G"), q, n)))
		iterateKernel := a.Have(
			"its kernel is a subgroup as well",
			"subgroup(G,group_kernel(G.one,G.carrier,function_iterate(q,n)))",
			By(
				iteratedMap,
				At(
					group_homomorphism.KernelSubgroup,
					a.TermAs[GroupOps[A]]("G"),
					a.Term("G"),
					a.Term("function_iterate(q,n)"))))
		intersection := a.Have(
			"the kernel on the ℓ-torsion is the ℓ-torsion intersected with the kernel on G",
			"group_kernel(G.one, group_torsion(G, l), function_iterate(q, n)) = "+
				"group_torsion(G, l) ∩ group_kernel(G.one, G.carrier, function_iterate(q, n))",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(group_homomorphism.GroupKernelDef)))
				b.Show(
					"unfold both kernels and the ℓ-torsion",
					BySets(At(GroupTorsionDef, b.TermAs[GroupOps[A]]("G"), l)))
			}))
		a.Show(
			"an intersection of two subgroups is a subgroup",
			By(
				intersection,
				torsionSubgroup,
				iterateKernel,
				At(
					group_isomorphism.SubgroupInter,
					a.TermAs[GroupOps[A]]("G"),
					a.Term("group_torsion(G,l)"),
					a.Term("group_kernel(G.one,G.carrier,function_iterate(q,n))"))))
	})
}

// iterateKernelFiltration — the kernels on V of the iterates of q increase, and when every point of V is killed by
// some iterate, two equal consecutive kernels are all of V.
func iterateKernelFiltration(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(A). ∀q:(A→A). ∀e:A.",
		Hypotheses: []string{
			"q(e)=e",
			"∀x:A. x∈V ⇒ q(x)∈V",
			"∀x:A. x∈V ⇒ ∃m:num. function_iterate(q,m,x)=e",
		},
		Conclusion: "(∀n:num. " +
			"    group_kernel(e,V,function_iterate(q,n))=group_kernel(e,V,function_iterate(q,suc(n))) ⇒ " +
			"    V=group_kernel(e,V,function_iterate(q,n))) ∧ " +
			"(∀n m:num. n≤m ⇒ group_kernel(e,V,function_iterate(q,n))⊆group_kernel(e,V,function_iterate(q,m)))",
	}, func(a *Argument, V *Expr[Set[A]], q *Arrow[A, A], e *Expr[A], fixesE, stable, nilpotent Fact) {
		fixedIdentity := a.Have(
			"every iterate fixes the distinguished point",
			"∀n:num. function_iterate(q,n,e)=e",
			By(fixesE, At(nat_arith.FunctionIterateFixedPoint, q, e)))
		membership := a.Have(
			"A kernel stage consists of the layer elements killed at that index",
			"∀n:num. ∀x:A. x∈group_kernel(e,V,function_iterate(q,n)) ⇔ x∈V ∧ function_iterate(q,n,x)=e",
			By(group_homomorphism.InKernel))
		stabilization := a.Have(
			"equal consecutive stages exhaust the whole layer",
			Statement{
				Binders: "∀n:num.",
				Hypotheses: []string{
					"group_kernel(e,V,function_iterate(q,n))=group_kernel(e,V,function_iterate(q,suc(n)))",
				},
				Conclusion: "V=group_kernel(e,V,function_iterate(q,n))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				stationary := b.Assume()
				allStages := b.Have(
					"once the chain stalls, every element killed at any index lies in the stationary stage",
					"∀m:num. ∀x:A. x∈V ∧ function_iterate(q,m,x)=e ⇒ x∈group_kernel(e,V,function_iterate(q,n))",
					Derive(func(c *Argument) {
						c.Induct("m")
						c.Base(
							"zero iterations can kill only the designated point",
							func(d *Argument) {
								x := d.FixAs[A]("x")
								d.Show(
									"x is e, which lies in every kernel",
									By(At(nat_arith.FunctionIterateZero, q, x), At(membership, n, x), At(fixedIdentity, n)))
							})
						c.Step(
							"pull the preceding kernel membership back through the map",
							func(d *Argument, inductive Fact) {
								x := d.FixAs[A]("x")
								killedInLayer := d.Assume()
								imageStage := d.Have(
									"the image lies in the stationary stage by the induction hypothesis",
									"q(x)∈group_kernel(e,V,function_iterate(q,n))",
									By(
										killedInLayer,
										stable,
										nat_arith.FunctionIterateSucInner.At(q, d.TermAs[Nat]("m"), x),
										At(inductive, d.Term("q(x)"))))
								successorStage := d.Have(
									"taking its preimage places the point in the next stage",
									"x∈group_kernel(e,V,function_iterate(q,suc(n)))",
									By(
										killedInLayer,
										imageStage,
										At(membership, n, d.Term("q(x)")),
										nat_arith.FunctionIterateSucInner.At(q, n, x),
										At(membership, d.Term("suc(n)"), x)))
								d.Show(
									"the next kernel is the stationary one",
									BySets(successorStage, stationary))
							})
					}))
				exhausted := b.Have(
					"every element enters some stage by local nilpotence",
					"∀x:A. x∈V ⇒ x∈group_kernel(e,V,function_iterate(q,n))",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						layerMember := c.Assume()
						annihilator := c.Have(
							"some iterate kills the given element",
							"∃m:num. function_iterate(q,m,x)=e",
							By(nilpotent, layerMember))
						_, atWitness := c.UnpackAs[Nat](annihilator, "m")
						c.Show(
							"the stationary kernel at the iterate killing x",
							By(At(allStages, c.TermAs[Nat]("m"), x), layerMember, atWitness))
					}))
				b.Show(
					"V and the stationary kernel contain each other",
					BySets(exhausted, At(membership, n)))
			}))
		monotone := a.Have(
			"each stage is contained in every later stage",
			"∀n m:num. n≤m ⇒ group_kernel(e,V,function_iterate(q,n))⊆group_kernel(e,V,function_iterate(q,m))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				m := b.FixAs[Nat]("m")
				ordered := b.Assume()
				remainder := b.Have(
					"the larger index is the smaller one plus the remaining length",
					"∃d:num. m=n+d",
					By(ordered, At(nat_order.LessEqExists, m, n)))
				_, atWitness := b.UnpackAs[Nat](remainder, "d")
				otherOrder := b.Have(
					"the remaining iterations follow the given block",
					"m=d+n",
					ByArith(atWitness))
				contained := b.Have(
					"each killed point stays killed through the remaining block",
					"∀x:A. x∈group_kernel(e,V,function_iterate(q,n)) ⇒ x∈group_kernel(e,V,function_iterate(q,m))",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						c.Show(
							"q^m(x) is q^d(q^n(x)), which is q^d(e) = e",
							By(
								otherOrder,
								At(membership, n, x),
								At(membership, m, x),
								At(fixedIdentity, c.TermAs[Nat]("d")),
								At(nat_arith.FunctionIterateAdd, q, c.TermAs[Nat]("d"), n, x)))
					}))
				b.Show(
					"pointwise inclusion",
					BySets(contained))
			}))
		a.Show(
			"the two laws above",
			By(monotone, stabilization))
	})
}

// boundedSubgroupChainFinite — a chain of finite subgroups that exhausts V once two consecutive stages agree, and
// whose orders at the indices l^k are at most l^(c + r·k), has V finite.
func boundedSubgroupChainFinite(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_on(A). ∀l c r:num. ∀V:set(A). ∀K:(num→set(A)).",
		Hypotheses: []string{
			"2≤l",
			"∀n:num. finite(K(n)) ∧ subgroup(G,K(n)) ∧ K(n)⊆K(suc(n))",
			"∀n:num. K(n)=K(suc(n)) ⇒ V=K(n)",
			"∀k:num. card(K(l^k))≤l^(c+r*k)",
		},
		Conclusion: "finite(V)",
	}, func(
		a *Argument,
		groupInstance group.GroupFact[on.G],
		l *Expr[Nat],
		c *Expr[Nat],
		r *Expr[Nat],
		V *Expr[Set[A]],
		K *Arrow[Nat, Set[A]],
		largeBase, stages, plateau, upperBound Fact,
	) {
		contradiction := a.Have(
			"an infinite exhausted set would violate the growth bound",
			"¬finite(V) ⇒ ⊥",
			Derive(func(b *Argument) {
				infinite := b.Assume()
				strictStages := b.Have(
					"every successive inclusion would then be proper",
					"∀n:num. K(n)≠K(suc(n))",
					Derive(func(c *Argument) {
						n := c.FixAs[Nat]("n")
						c.Show(
							"a repeated stage would make V a finite stage",
							By(Normalized, infinite, At(stages, n), At(plateau, n)))
					}))
				doubling := b.Have(
					"each strict subgroup inclusion at least doubles the order",
					"∀n:num. 2*card(K(n))≤card(K(suc(n)))",
					Derive(func(c *Argument) {
						n := c.FixAs[Nat]("n")
						c.Show(
							"a proper subgroup at the two consecutive stages",
							By(
								At(stages, n),
								At(stages, c.Term("suc(n)")),
								At(strictStages, n),
								finite_group.ProperSubgroupAtMostHalf.Read(groupInstance).At(
									c.TermAs[Set[A]]("K(n)"), c.TermAs[Set[A]]("K(suc(n))"))))
					}))
				lowerBound := b.Have(
					"the order at stage n is at least two to the n",
					"∀n:num. 2^n≤card(K(n))",
					Derive(func(c *Argument) {
						c.Induct("n")
						c.Base(
							"the initial subgroup has at least one element",
							func(d *Argument) {
								d.Do(Simp(Fwd(nat_arith.NatPow)))
								first := d.TermAs[Set[A]]("K(0)")
								nonempty := d.Have(
									"the identity belongs to the initial subgroup",
									"K(0)≠∅",
									BySets(At(stages, d.TermAs[Nat]("0")), At(group.SubgroupOne, d.TermAs[GroupOps[A]]("G"), first)))
								d.Show(
									"a finite nonempty set has positive cardinality",
									ByArith(nonempty, At(stages, d.TermAs[Nat]("0")), At(cardinality.CardEqZero, first)))
							})
						c.Step(
							"every strict inclusion at least doubles the order",
							func(d *Argument, inductive Fact) {
								d.Do(Simp(Fwd(nat_arith.NatPow)))
								d.Show(
									"the doubling at n",
									ByArith(inductive, At(doubling, d.TermAs[Nat]("n"))))
							})
					}))
				crossing := b.Have(
					"at some sampled exponent the two bounds cross",
					"∃k:num. l^(c+r*k)<2^(l^k)",
					By(largeBase, nat_order.DoublyExponentialOvertakes.At(l, c, r)))
				_, chosenExponent := b.UnpackAs[Nat](crossing, "k")
				b.Show(
					"2^(l^k) ≤ |K(l^k)| ≤ l^(c + r·k) < 2^(l^k)",
					ByArith(chosenExponent, At(upperBound, b.TermAs[Nat]("k")), At(lowerBound, b.Term("l^k"))))
			}))
		a.Show(
			"an infinite V is absurd",
			By(contradiction))
	})
}
