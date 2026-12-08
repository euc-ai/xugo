// layer_structure.go — the structure of an abelian group of ℓ-power order with finite ℓ-torsion
// (FiniteLayerStructure), and the two halves of its argument, a basis of the free Tate module in hand:
// evaluation at level k carries the free module onto the ℓ^k-torsion of the divisible part, its kernel
// the multiples of ℓ^k, which vanish at level k; reduction modulo ℓ^k carries it onto (ℤ/ℓ^k)^s; and two
// homomorphisms with the same kernel have isomorphic images.

package tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteLayerStructure — In an abelian group of ℓ-power order with finite ℓ-torsion the divisible part is divisible of finite index, its ℓ^k-torsion is (ℤ/ℓ^k)^s, and the Tate module is free of rank s.
var FiniteLayerStructure = finiteLayerStructureThm{family.Add(registry.ProofEntry{
	Name: "FiniteLayerStructure",
	Key:  "prop_2696fb4af5416460",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"G.carrier ⊆ group_primary_part(G, l)",
			"finite(group_torsion(G, l))",
		},
		Conclusion: "subgroup(G, group_divisible_part(G, l)) ∧ " +
			"(∀x:A. " +
			"    x ∈ group_divisible_part(G, l) ⇒ " +
			"    (∃y:A. y ∈ group_divisible_part(G, l) ∧ monoid_pow(G.mul, G.one, y, l) = x)) ∧ " +
			"finite(left_cosets(G.mul, G.carrier, group_divisible_part(G, l))) ∧ " +
			"(∃s:num. " +
			"    (∀k:num. " +
			"        group_isomorphic( " +
			"            restrict_group(G, group_divisible_part(G, l) ∩ group_torsion(G, l ^ k)), " +
			"            cyclic_power_group(l ^ k, s))) ∧ " +
			"    (∃e:(num → num → A). indexed_module_basis(adic_integer_ring(l), tate_module(G, l), s, e)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		reduction := cyclicReduction(ctx)
		evaluation := evaluationOnFreeBasis(ctx)
		vanish := primePowerVanishes(ctx)
		common := isomorphicImages(ctx)
		return ctx.Theorem(headline, func(arg *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
			arg.Do(SplitConjAll(Case(
				"the infinitely divisible elements form a subgroup",
				By(given, At(abelian_torsion.DivisiblePartSubgroup, G, l))), Case(
				"the prime power is onto on the divisible part",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					inside := b.Assume()
					b.Show(
						"choose a root still in the divisible part",
						By(given, inside, At(abelian_torsion.DivisiblePartPowerSurjective, G, l, x)))
				})), Case(
				"this subgroup has finite index",
				By(given, At(abelian_torsion.DivisiblePartFiniteIndex, G, l))), Case(
				"one basis controls every finite torsion layer",
				Derive(func(b *Argument) {
					R, rDef := b.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
					M, mDef := b.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("M", "tate_module(G,l)")
					positive := b.Have(
						"the prime is positive",
						"0<l",
						ByArith(given, At(nat_prime.PrimeAtLeastTwo, l)))
					structure := b.Have(
						"the Tate module is finitely generated and torsion-free over an adic principal ideal domain",
						"module_on(R,M) ∧ "+
							"principal_ideal_domain(R) ∧ "+
							"module_torsion_free(R,M) ∧ "+
							"module_finitely_generated(R,M)",
						By(
							given,
							positive,
							rDef,
							mDef,
							At(TateModuleOn, G, l),
							At(TateModuleTorsionFree, G, l),
							At(TateModuleFinitelyGenerated, G, l),
							At(adic_integers.AdicIntegerIdeals, l)))
					B, basis := b.ObtainAs[Set[Fun[Nat, A]]](
						"choose a finite basis of the Tate module",
						"∃B:set(num → A). finite(B) ∧ module_basis(R,M,B)",
						By(structure, At(principal_ideal_domain.FiniteTorsionFreeFree, R, M)))
					n, nDef := b.LetAs[Nat]("n", "card(B)")
					b.Do(Witness(n))
					e, indexed := b.ObtainAs[Fun[Nat, Fun[Nat, A]]](
						"enumerate the basis by n indices",
						"∃e:(num → num → A). indexed_module_basis(R,M,n,e)",
						By(Normalized, nDef, basis, At(linear_independence.FiniteBasisIndexed, R, M, B)))
					b.Do(SplitConj(Case(
						"identify each finite layer by reducing the basis coefficients",
						Derive(func(q *Argument) {
							_, iDef := q.LetAs[Set[Nat]]("I", "{i:num | i<n}")
							E, eDef := q.LetAs[Set[Fun[Nat, A]]]("E", "{e(i):(num → A) | i:num | i<n}")
							image := q.Have(
								"E is the image of the index segment",
								"E=image(e,I)",
								BySets(eDef, iDef))
							enum := q.Have(
								"the enumeration gives a finite basis with distinct indices",
								"finite(E) ∧ module_basis(R,M,E) ∧ injective_on(I,e)",
								By(indexed, iDef, eDef, At(linear_independence.IndexedBasisImage, R, M, n, e)))
							F, fDef := q.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Fun[Nat, A], Fun[Nat, Int]]]](
								"F", "free_module_record(R,E)")
							phi, liftDef := q.LetAs[Fun[Fun[Fun[Nat, A], Fun[Nat, Int]], Fun[Nat, A]]](
								"φ", "free_lift(R.zero,M.add,M.zero,M.smul,λu:(num → A). u)")
							iso := q.Have(
								"the basis lift identifies coefficient vectors with the Tate module",
								"module_isomorphism(R,F,M,φ)",
								By(Normalized, enum, structure, fDef, liftDef, At(free_module.BasisFreeLiftIsomorphism, R, M, E)))
							k := q.FixAs[Nat]("k")
							H, hDef := q.LetAs[GroupOps[Fun[Fun[Nat, A], Fun[Nat, Int]]]]("H", "module_additive_group(F)")
							C, cDef := q.LetAs[GroupOps[Fun[Nat, Nat]]]("C", "cyclic_power_group(l^k,n)")
							_, layerDef := q.LetAs[Set[A]]("D", "group_divisible_part(G,l) ∩ group_torsion(G,l^k)")
							_, pDef := q.LetAs[Fun[Nat, Int]]("p", "integer_map(R,int_of_num(l^k))")
							eps, eval := q.ObtainAs[Fun[Fun[Fun[Nat, A], Fun[Nat, Int]], A]](
								"evaluate a basis vector in the k-th torsion layer",
								"∃ε:(((num → A) → num → int) → A). "+
									"    group_homomorphism(H,G,ε) ∧ "+
									"    image(ε,F.carrier)=D ∧ "+
									"    (∀v:((num → A) → num → int). "+
									"        v ∈ F.carrier ⇒ (ε(v)=G.one ⇔ ∃d:((num → A) → num → int). d ∈ F.carrier ∧ v=F.smul(p,d)))",
								hDef.Rw(),
								layerDef.Rw(),
								pDef.Rw(),
								fDef.Rw(),
								mDef.Rw(),
								rDef.Rw(),
								By(iso, given, positive, At(evaluation, G, l, k, E, phi)))
							rho, red := q.ObtainAs[Fun[Fun[Fun[Nat, A], Fun[Nat, Int]], Fun[Nat, Nat]]](
								"reduce all n adic coordinates modulo the k-th power",
								"∃ρ:(((num → A) → num → int) → num → num). "+
									"    group_homomorphism(H,C,ρ) ∧ "+
									"    image(ρ,F.carrier)=C.carrier ∧ "+
									"    (∀v:((num → A) → num → int). v ∈ F.carrier ⇒ (ρ(v)=C.one ⇔ ∀x:(num → A). v(x,k)=0))",
								hDef.Rw(),
								cDef.Rw(),
								fDef.Rw(),
								rDef.Rw(),
								iDef.Rw(),
								By(positive, enum, image, At(reduction, l, k, n, E, e)))
							fields := q.Have(
								"the additive group has the free module as carrier",
								"H.carrier=F.carrier",
								By(Normalized, hDef, At(module_record.ModuleAdditiveGroupFields, F)))
							kernel := q.Have(
								"the k-th residue of every coordinate vanishes exactly when the vector is divisible by the modulus",
								Statement{
									Binders:    "∀v:((num → A) → num → int).",
									Hypotheses: []string{"v ∈ F.carrier"},
									Conclusion: "((∀x:(num → A). v(x,k)=0) ⇔ " +
										"    ∃d:((num → A) → num → int). d ∈ F.carrier ∧ v=F.smul(p,d))",
								},
								Derive(func(t *Argument) {
									v := t.FixAs[Fun[Fun[Nat, A], Fun[Nat, Int]]]("v")
									inF := t.Assume()
									t.Do(pDef.Rw(), fDef.Rw(), rDef.Rw())
									t.Iff()
									t.Forward(
										"divide all coefficients by the modulus",
										func(w *Argument, zero Fact) {
											w.Show(
												"the divided vector still has finite support",
												By(
													zero,
													inF,
													enum,
													positive,
													adic_integers.FreeAdicPowerDivisibility.At(l, k, E, v),
													int_pow.OfNumPow.At(l, k)))
										})
									t.Backward(
										"a multiple of the modulus has vanishing residues",
										func(w *Argument, multiple Fact) {
											d, root := w.UnpackAs[Fun[Fun[Nat, A], Fun[Nat, Int]]](multiple, "d")
											x := w.FixAs[Fun[Nat, A]]("x")
											w.Show(
												"read the scalar product at this index and level",
												By(root, positive, At(vanish, l, k, E, d, x)))
										})
								}))
							same := q.Have(
								"evaluation and reduction have the same kernel",
								"∀v:((num → A) → num → int). v ∈ H.carrier ⇒ (ε(v)=G.one ⇔ ρ(v)=C.one)",
								By(fields, red, eval, kernel))
							groups := q.Have(
								"their images are isomorphic through the common quotient",
								"group_isomorphic(restrict_group(G,D),restrict_group(C,C.carrier))",
								By(fields, red, eval, same, At(common, H, G, C, eps, rho)))
							whole := q.Have(
								"restricting the residue group to its whole carrier keeps the group",
								"restrict_group(C,C.carrier)=C",
								Simp(Fwd(cDef), Fwd(abelian_torsion.CyclicPowerGroupDef), Fwd(group.RestrictGroupDef)),
								Basic())
							q.Show(
								"the torsion layer is the full group of residue vectors",
								By(groups, whole, cDef, layerDef))
						})), Case(
						"the same index length gives a Tate basis",
						Witness(e),
						By(indexed, rDef, mDef))))
				}))))
		})
	}),
	Reading: "The hypothesis that every member has ℓ-power order is what makes the index of " +
		"the divisible part finite: the integers have no ℓ-torsion and a trivial divisible part. " +
		"The number s is the same in every layer and in the Tate module, and may be 0, where the " +
		"group is finite. At k = 0 both groups of the isomorphism are trivial. Finiteness of the " +
		"ℓ-torsion cannot be dropped: an infinite direct sum of cyclic groups of order ℓ has a " +
		"trivial divisible part of infinite index. Nor can primality: at ℓ = 6 every member of " +
		"the Prüfer 2-group has 6-power order and its 6^k-torsion is cyclic of order 2^k.",
})}

func evaluationOnFreeBasis(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k:num. ∀E:set(B). ∀h:((B → num → int) → num → A).",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"0 < l",
			"finite(group_torsion(G,l))",
			"module_isomorphism( " +
				"    adic_integer_ring(l),free_module_record(adic_integer_ring(l),E),tate_module(G,l),h)",
		},
		Conclusion: "∃f:((B → num → int) → A). " +
			"    group_homomorphism(module_additive_group(free_module_record(adic_integer_ring(l),E)),G,f) ∧ " +
			"    image(f,free_module_record(adic_integer_ring(l),E).carrier)=group_divisible_part(G,l) ∩ group_torsion(G,l^k) ∧ " +
			"    (∀c:(B → num → int). " +
			"        c ∈ free_module_record(adic_integer_ring(l),E).carrier ⇒ " +
			"        (f(c)=G.one ⇔ " +
			"            ∃d:(B → num → int). " +
			"                d ∈ free_module_record(adic_integer_ring(l),E).carrier ∧ " +
			"                c=free_module_record(adic_integer_ring(l),E).smul( " +
			"                    integer_map(adic_integer_ring(l),int_of_num(l^k)),d)))",
	}, func(
		arg *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		k *Expr[Nat],
		E *Expr[Set[B]],
		h *Expr[Fun[Fun[B, Fun[Nat, Int]], Fun[Nat, A]]],
		given Fact,
	) {
		R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		M, mDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("M", "tate_module(G,l)")
		F, fDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[B, Fun[Nat, Int]]]](
			"F", "free_module_record(R,E)")
		H, hDef := arg.LetAs[GroupOps[Fun[B, Fun[Nat, Int]]]]("H", "module_additive_group(F)")
		p, pDef := arg.LetAs[Fun[Nat, Int]]("p", "integer_map(R,int_of_num(l^k))")
		f, evalDef := arg.LetAs[Fun[Fun[B, Fun[Nat, Int]], A]]("f", "λc:(B → num → int). h(c,k)")
		arg.Do(Witness(f))
		inP := arg.Have(
			"the modulus is an adic scalar",
			"p ∈ R.carrier",
			By(
				Normalized,
				given,
				rDef,
				pDef,
				adic_integers.AdicPrimePowers.At(l, k),
				int_pow.OfNumPow.At(l, k)))
		iso := arg.Have(
			"the change from coefficients to Tate sequences is bijective and linear",
			"module_homomorphism(R,F,M,h) ∧ injective_on(F.carrier,h) ∧ image(h,F.carrier)=M.carrier",
			By(given, rDef, mDef, fDef, At(module_homomorphism.ModuleIsomorphismDef, R, F, M, h)))
		modules := arg.Have(
			"the source and target carry the module structures",
			"module_on(R,F) ∧ module_on(R,M)",
			By(
				iso,
				At(module_homomorphism.HomSource, R, F, M, h),
				At(module_homomorphism.HomTarget, R, F, M, h)))
		grp := arg.Have(
			"the additive group is the additive structure of F",
			"group_on(H) ∧ H.carrier=F.carrier ∧ H.mul=F.add",
			By(
				Normalized,
				hDef,
				modules,
				At(module.AddGroupOn, R, F),
				At(module_record.ModuleAdditiveGroupFields, F)))
		mapped := arg.Have(
			"coefficient vectors map to Tate sequences",
			"∀c:(B → num → int). c ∈ F.carrier ⇒ h(c) ∈ M.carrier",
			By(iso, At(module_homomorphism.HomIn, R, F, M, h)))
		inside := arg.Have(
			"their evaluations are group elements",
			"∀c:(B → num → int). c ∈ F.carrier ⇒ f(c) ∈ G.carrier",
			Derive(func(s *Argument) {
				s.FixAs[Fun[B, Fun[Nat, Int]]]("c")
				member := s.Assume()
				s.Show(
					"every coordinate of a Tate sequence belongs to G",
					By(
						Normalized,
						given,
						member,
						evalDef,
						mDef,
						mapped,
						At(abelian_group.GroupOn, G),
						At(divisibleCoordinates, G, l, s.TermAs[Fun[Nat, A]]("h(c)"))))
			}))
		add := arg.Have(
			"evaluation sends addition to multiplication",
			"∀c d:(B → num → int). c ∈ F.carrier ∧ d ∈ F.carrier ⇒ f(F.add(c,d))=G.mul(f(c),f(d))",
			Derive(func(s *Argument) {
				c, d := s.FixAs[Fun[B, Fun[Nat, Int]]]("c"), s.FixAs[Fun[B, Fun[Nat, Int]]]("d")
				members := s.Assume()
				sum := s.Have(
					"the coordinate change preserves sums",
					"h(F.add(c,d))=M.add(h(c),h(d))",
					By(members, iso, At(module_homomorphism.HomAdd, R, F, M, h, c, d)))
				s.Show(
					"Tate addition is pointwise multiplication",
					By(
						Normalized,
						sum,
						evalDef,
						mDef,
						At(TateModuleCoordinates, G, l, k, s.TermAs[Fun[Nat, A]]("h(c)"), s.TermAs[Fun[Nat, A]]("h(d)"))))
			}))
		hom := arg.Have(
			"coordinate evaluation is a group homomorphism",
			"group_homomorphism(H,G,f)",
			By(
				given,
				grp,
				inside,
				add,
				At(abelian_group.GroupOn, G),
				At(group_homomorphism.GroupHomomorphism, H, G, f)))
		image := arg.Have(
			"changing basis leaves the coordinate image unchanged",
			"image(f,F.carrier)=image(λs:(num → A). s(k),M.carrier)",
			BySets(iso, evalDef))
		onto := arg.Have(
			"the image equals the divisible torsion layer",
			"image(f,F.carrier)=group_divisible_part(G,l) ∩ group_torsion(G,l^k)",
			By(Normalized, image, mDef, given, At(TateCoordinateImage, G, l, k)))
		kernel := arg.Have(
			"the kernel consists of coefficient vectors divisible by the modulus",
			Statement{
				Binders:    "∀c:(B → num → int).",
				Hypotheses: []string{"c ∈ F.carrier"},
				Conclusion: "(f(c)=G.one ⇔ ∃d:(B → num → int). d ∈ F.carrier ∧ c=F.smul(p,d))",
			},
			Derive(func(s *Argument) {
				s.FixAs[Fun[B, Fun[Nat, Int]]]("c")
				member := s.Assume()
				roots := s.Have(
					"trivial evaluation means divisibility of the Tate sequence",
					"f(c)=G.one ⇔ (∃v:(num → A). v ∈ M.carrier ∧ h(c)=M.smul(p,v))",
					evalDef.Rw(),
					pDef.Rw(),
					mDef.Rw(),
					rDef.Rw(),
					By(given, member, mapped, At(TateCoordinateKernel, G, l, k, s.TermAs[Fun[Nat, A]]("h(c)"))))
				s.Iff()
				s.Forward(
					"pull a root back through the basis isomorphism",
					func(t *Argument, killed Fact) {
						_, root := t.ObtainAs[Fun[Nat, A]](
							"choose a root of the Tate sequence",
							"∃v:(num → A). v ∈ M.carrier ∧ h(c)=M.smul(p,v)",
							By(killed, roots))
						d, pre := t.ObtainAs[Fun[B, Fun[Nat, Int]]](
							"lift that root to a coefficient vector",
							"∃d:(B → num → int). d ∈ F.carrier ∧ h(d)=v",
							BySets(iso, root))
						scaled := t.Have(
							"the scalar multiple has the same image as c",
							"F.smul(p,d) ∈ F.carrier ∧ h(F.smul(p,d))=h(c)",
							By(
								Normalized,
								root,
								pre,
								modules,
								iso,
								inP,
								At(module.SmulIn, R, F, p, d),
								At(module_homomorphism.HomSmul, R, F, M, h, p, d)))
						t.Show(
							"injectivity identifies the two coefficient vectors",
							Witness(d),
							By(
								member,
								scaled,
								pre,
								iso,
								At(functions.InjectiveOnDef, t.TermAs[Set[Fun[B, Fun[Nat, Int]]]]("F.carrier"), h)))
					})
				s.Backward(
					"a scalar multiple maps to a scalar multiple of Tate sequences",
					func(t *Argument, multiple Fact) {
						d, root := t.UnpackAs[Fun[B, Fun[Nat, Int]]](multiple, "d")
						t.Show(
							"its coordinate vanishes",
							By(Normalized, roots, root, iso, mapped, inP, At(module_homomorphism.HomSmul, R, F, M, h, p, d)))
					})
			}))
		arg.Show(
			"the evaluation map has the asserted image and kernel",
			By(hom, onto, kernel, hDef, fDef, mDef, rDef, pDef))

	})
}

// primePowerVanishes — in the free module over the ℓ-adic integers, ℓ^k times any vector vanishes at level k
// in every coordinate.
func primePowerVanishes(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀l k:num. ∀E:set(A). ∀d:(A → num → int). ∀x:A.",
		Hypotheses: []string{"0 < l"},
		Conclusion: "free_module_record(adic_integer_ring(l),E).smul( " +
			"    integer_map(adic_integer_ring(l),int_of_num(l^k)),d,x,k) = " +
			"0",
	}, func(
		arg *Argument,
		l *Expr[Nat],
		k *Expr[Nat],
		E *Expr[Set[A]],
		d *Expr[Fun[A, Fun[Nat, Int]]],
		x *Expr[A],
		given Fact,
	) {
		p := arg.TermAs[Fun[Nat, Int]]("integer_map(adic_integer_ring(l),int_of_num(l^k))")
		dval := arg.TermAs[Fun[Nat, Int]]("d(x)")
		vanishes := arg.Have(
			"the scalar vanishes at level k",
			"integer_map(adic_integer_ring(l),int_of_num(l^k),k)=0",
			By(Normalized, given, adic_integers.AdicPrimePowers.At(l, k), int_pow.OfNumPow.At(l, k)))
		arg.Show(
			"a zero factor gives zero residue",
			Simp(
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(module_record.ModSmulDef),
				Fwd(function_module.FunSmulDef)),
			By(
				vanishes,
				At(adic_integers.AdicIntegerCoordinates, l, k, p, dval),
				At(int_real_lift.MulLeftZero, arg.TermAs[Int]("d(x,k)")),
				At(int_div_rem.ZeroRem, arg.TermAs[Int]("int_pow(int_of_num(l),k)"))))

	})
}

func cyclicReduction(ctx *Script) *GoalStackNode {
	fields := cyclicPowerFields(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀l k s:num. ∀E:set(A). ∀e:(num → A).",
		Hypotheses: []string{
			"0<l",
			"E=image(e,{i:num | i<s})",
			"injective_on({i:num | i<s},e)",
		},
		Conclusion: "∃r:((A → num → int) → num → num). " +
			"    group_homomorphism( " +
			"        module_additive_group(free_module_record(adic_integer_ring(l),E)),cyclic_power_group(l^k,s),r) ∧ " +
			"    image(r,free_module_record(adic_integer_ring(l),E).carrier)=cyclic_power_group(l^k,s).carrier ∧ " +
			"    (∀c:(A → num → int). " +
			"        c∈free_module_record(adic_integer_ring(l),E).carrier ⇒ " +
			"        (r(c)=cyclic_power_group(l^k,s).one ⇔ ∀x:A. c(x,k)=0))",
	}, func(d *Argument, l, k, s *Expr[Nat], E *Expr[Set[A]], e *Arrow[Nat, A], given Fact) {
		R, rd := d.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		F, fd := d.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun2[A, Nat, Int]]](
			"F", "free_module_record(R,E)")
		H, hd := d.LetAs[GroupOps[Fun2[A, Nat, Int]]]("H", "module_additive_group(F)")
		C, cd := d.LetAs[GroupOps[Fun[Nat, Nat]]]("C", "cyclic_power_group(l^k,s)")
		I, id := d.LetAs[Set[Nat]]("I", "{i:num | i<s}")
		r, reduce := d.LetAs[Fun[Fun2[A, Nat, Int], Fun[Nat, Nat]]](
			"r", "λc:(A → num → int). λi:num. COND(i<s,num_of_int(c(e(i),k)),0)")
		d.Take(r)
		order := d.TermAs[Nat]("l^k")
		positive := d.Have(
			"a positive base has positive powers",
			"0<l ∧ 0<l^k",
			ByArith(given, At(nat_arith.PowEqZero, l, k)))
		finiteE := d.Have(
			"E is finite, the image of the finite index segment",
			"finite(E)",
			By(given, id, At(num_segment.FiniteBelowStrict, s), At(finite_set.FiniteImage, e, I)))
		moduleOn := d.Have(
			"the free coefficient module is over the adic ring",
			"comm_ring_on(R) ∧ module_on(R,F)",
			By(
				Normalized,
				given,
				rd,
				fd,
				At(adic_integers.AdicIntegerCommRing, l),
				At(free_module.FreeModuleOn, R, E)))
		source := d.Have(
			"the underlying group has the same carrier and addition",
			"group_on(H) ∧ H.carrier=F.carrier ∧ H.mul=F.add ∧ H.one=F.zero",
			By(
				Normalized,
				hd,
				moduleOn,
				At(module.AddGroupOn, R, F),
				At(module_record.ModuleAdditiveGroupFields, F)))
		target := d.Have(
			"the coordinate residues form a group",
			"group_on(C)",
			By(
				Normalized,
				cd,
				positive,
				abelian_torsion.CyclicPowerGroupAbelian.At(order, s),
				abelian_group.GroupOn.At(C)))
		support := d.Have(
			"free coefficients are adic integers supported in E",
			"∀c:(A → num → int). c∈F.carrier ⇒ (∀x:A. c(x)∈R.carrier) ∧ (∀x:A. x∉E ⇒ c(x)=R.zero)",
			By(Normalized, finiteE, fd, At(free_module.FiniteFreeModuleMember, R, E)))
		bounds := d.Have(
			"every free coefficient has a unique bounded natural residue",
			Statement{
				Binders:    "∀c:(A → num → int). ∀x:A.",
				Hypotheses: []string{"c ∈ F.carrier"},
				Conclusion: "int_of_num(num_of_int(c(x,k)))=c(x,k) ∧ num_of_int(c(x,k))<l^k",
			},
			Derive(func(a *Argument) {
				a.FixAs[Fun2[A, Nat, Int]]("c")
				a.FixAs[A]("x")
				in := a.Assume()
				inRing := a.Have(
					"each value is in the coefficient ring",
					"c(x)∈R.carrier",
					By(Normalized, support, in))
				member := a.Have(
					"the coefficient belongs to the adic integers",
					"c(x)∈adic_integer_ring(l).carrier",
					rd.RwRev(),
					By(inRing))
				a.Show(
					"apply the adic residue bound to the coefficient at x",
					By(member, adic_integers.AdicNaturalResidue.At(l, k, a.TermAs[Fun[Nat, Int]]("c(x)"))))
			}))
		carrier := d.Have(
			"the residue vectors are bounded and padded by zero",
			"∀b:(num → num). b∈C.carrier ⇔ (∀i:num. i<s ⇒ b(i)<l^k) ∧ (∀i:num. s≤i ⇒ b(i)=0)",
			Derive(func(a *Argument) {
				b := a.FixAs[Fun[Nat, Nat]]("b")
				a.Show(
					"read the carrier of the cyclic power",
					cd.Rw(),
					By(At(fields, order, s, b, b, a.TermAs[Nat]("0"))))
			}))
		maps := d.Have(
			"reduction sends free coefficients into the finite layer",
			"∀c:(A → num → int). c∈F.carrier ⇒ r(c)∈C.carrier",
			Derive(func(a *Argument) {
				a.FixAs[Fun2[A, Nat, Int]]("c")
				in := a.Assume()
				small := a.Have(
					"the active coordinates are reduced residues",
					"∀i:num. i<s ⇒ r(c,i)<l^k",
					By(reduce, bounds, in))
				pad := a.Have(
					"coordinates beyond the basis are zero",
					"∀i:num. s≤i ⇒ r(c,i)=0",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						outside := b.Assume()
						b.Show(
							"use zero outside the segment",
							By(reduce, outside, At(nat_order.NotLessThan, i, s)))
					}))
				a.Show(
					"the residue vector satisfies both carrier conditions",
					By(small, pad, carrier))
			}))
		additive := d.Have(
			"addition of coefficients reduces to addition modulo the layer order",
			"∀a b:(A → num → int). a∈F.carrier ∧ b∈F.carrier ⇒ r(F.add(a,b))=C.mul(r(a),r(b))",
			Derive(func(v *Argument) {
				a := v.FixAs[Fun2[A, Nat, Int]]("a")
				b := v.FixAs[Fun2[A, Nat, Int]]("b")
				in := v.Assume()
				v.Do(Funext())
				i := v.FixAs[Nat]("i")
				inRing := v.Have(
					"both coefficients lie in the ring",
					"a(e(i))∈R.carrier ∧ b(e(i))∈R.carrier",
					By(Normalized, in, support))
				members := v.Have(
					"read both coefficients as adic integers",
					"a(e(i))∈adic_integer_ring(l).carrier ∧ b(e(i))∈adic_integer_ring(l).carrier",
					rd.RwRev(),
					By(inRing))
				sum := v.Have(
					"free addition is pointwise",
					"F.add(a,b,e(i))=R.add(a(e(i)),b(e(i)))",
					By(
						Normalized,
						fd,
						free_module.FreeModulePointwise.At(
							R, E, a, b, v.TermAs[Fun[Nat, Int]]("R.zero"), v.TermAs[A]("e(i)"))))
				residueSum := v.Have(
					"the natural residue of the sum is its modular sum",
					"num_of_int(R.add(a(e(i)),b(e(i)),k))=rem(num_of_int(a(e(i),k))+num_of_int(b(e(i),k)),l^k)",
					rd.Rw(),
					By(
						members,
						adic_integers.AdicNaturalResidueAdd.At(
							l, k, v.TermAs[Fun[Nat, Int]]("a(e(i))"), v.TermAs[Fun[Nat, Int]]("b(e(i))"))))
				v.Show(
					"compare the reduced entries in and outside the segment",
					cd.Rw(),
					By(
						reduce,
						sum,
						residueSum,
						At(fields, order, s, v.TermAs[Fun[Nat, Nat]]("r(a)"), v.TermAs[Fun[Nat, Nat]]("r(b)"), i)))
			}))
		hom := d.Have(
			"reduction is a group homomorphism",
			"group_homomorphism(H,C,r)",
			By(source, target, maps, additive, At(group_homomorphism.GroupHomomorphism, H, C, r)))
		onto := d.Have(
			"lift every residue vector along the basis enumeration",
			"∀y:(num → num). y∈C.carrier ⇒ ∃c:(A → num → int). c∈F.carrier ∧ r(c)=y",
			Derive(func(v *Argument) {
				v.FixAs[Fun[Nat, Nat]]("y")
				inside := v.Assume()
				_, jd := v.LetAs[Fun[A, Nat]]("j", "inverse_on(I,e)")
				b, bd := v.LetAs[Fun2[A, Nat, Int]](
					"b", "λx:A. COND(x∈E,integer_map(R,int_of_num(y(j(x)))),R.zero)")
				v.Take(b)
				left := v.Have(
					"the selected inverse recovers the index of each basis element",
					"∀i:num. i<s ⇒ j(e(i))=i ∧ e(i)∈E",
					BySets(jd, id, given, At(functions.InverseOnLeft, I, e)))
				yBounds := v.Have(
					"read the bounds and padding of the chosen residue vector",
					"(∀i:num. i<s ⇒ y(i)<l^k) ∧ (∀i:num. s≤i ⇒ y(i)=0)",
					By(carrier, inside))
				off := v.Have(
					"the lift has zero coefficient outside the basis",
					"∀x:A. x∉E ⇒ b(x)=R.zero",
					By(bd))
				values := v.Have(
					"each lifted coefficient lies in the adic ring",
					"∀x:A. b(x)∈R.carrier",
					Derive(func(u *Argument) {
						u.FixAs[A]("x")
						both := u.Have(
							"integer images and zero belong to the ring",
							"integer_map(R,int_of_num(y(j(x))))∈R.carrier ∧ R.zero∈R.carrier",
							By(
								moduleOn,
								At(characteristic_zero.IntegerMapInCarrier, R, u.TermAs[Int]("int_of_num(y(j(x)))")),
								At(comm_ring.ZeroIn, R)))
						u.Show(
							"both alternatives are valid coefficients",
							By(bd, both))
					}))
				belongs := v.Have(
					"the bounded-support tuple is a free coefficient vector",
					"b∈F.carrier",
					By(Normalized, values, off, finiteE, fd, free_module.FiniteFreeModuleMember.At(R, E, b)))
				v.Do(SplitConj(Case(
					"the lift lies in the free module",
					By(belongs)), Case(
					"reducing the lift returns the chosen vector",
					Derive(func(u *Argument) {
						u.Do(Funext())
						i := u.FixAs[Nat]("i")
						u.Cases(u.Term("i<s"))
						u.When(
							"an active coordinate is its chosen residue",
							func(w *Argument, active Fact) {
								lifted := w.Have(
									"choose the lifted integer at this index",
									"b(e(i))=integer_map(R,int_of_num(y(i)))",
									By(bd, left, active))
								small := w.Have(
									"the chosen representative is below the modulus",
									"y(i)<l^k",
									By(yBounds, active))
								w.Show(
									"recover the same natural residue",
									By(
										rd,
										positive,
										reduce,
										lifted,
										active,
										small,
										adic_integers.AdicNaturalResidueLift.At(l, k, w.TermAs[Nat]("y(i)"))))
							})
						u.Otherwise(
							"outside the segment both vectors vanish",
							func(w *Argument, outside Fact) {
								w.Show(
									"use their zero padding",
									By(Normalized, reduce, outside, yBounds, At(nat_order.NotLessThan, i, s)))
							})
					}))))
			}))
		image := d.Have(
			"the image consists of all cyclic residue vectors",
			"image(r,F.carrier)=C.carrier",
			BySets(maps, onto))
		kernel := d.Have(
			"the kernel is precisely coordinatewise vanishing at level k",
			"∀c:(A → num → int). c∈F.carrier ⇒ (r(c)=C.one ⇔ ∀x:A. c(x,k)=0)",
			Derive(func(v *Argument) {
				v.FixAs[Fun2[A, Nat, Int]]("c")
				in := v.Assume()
				zero := v.Have(
					"the finite group identity is coordinatewise zero",
					"∀i:num. C.one(i)=0",
					Derive(func(u *Argument) {
						i := u.FixAs[Nat]("i")
						z := u.TermAs[Fun[Nat, Nat]]("λj:num. 0")
						u.Show(
							"the identity has zero at every index",
							cd.Rw(),
							By(At(fields, order, s, z, z, i)))
					}))
				fwd := v.Have(
					"a zero residue vector has zero coefficients at the chosen level",
					"r(c)=C.one ⇒ ∀x:A. c(x,k)=0",
					Derive(func(u *Argument) {
						killed := u.Assume()
						u.FixAs[A]("x")
						u.Cases(u.Term("x∈E"))
						u.When(
							"a basis coordinate comes from its index",
							func(w *Argument, selected Fact) {
								_, at := w.ObtainAs[Nat](
									"choose the index of this coefficient",
									"∃i:num. i<s ∧ e(i)=x",
									BySets(given, id, selected))
								natZero := w.Have(
									"its natural representative is zero",
									"num_of_int(c(x,k))=0",
									By(reduce, killed, zero, at))
								w.Show(
									"the canonical integer representative also vanishes",
									By(natZero, bounds, in))
							})
						u.Otherwise(
							"coordinates outside the basis are the zero adic integer",
							func(w *Argument, outside Fact) {
								off := w.Have(
									"the free coefficient vanishes outside its support",
									"c(x)=R.zero",
									By(in, outside, support))
								w.Show(
									"the zero adic integer has zero kth coordinate",
									By(
										Normalized,
										off,
										rd,
										At(
											adic_integers.AdicIntegerCoordinates,
											l,
											k,
											w.TermAs[Fun[Nat, Int]]("c(x)"),
											w.TermAs[Fun[Nat, Int]]("c(x)"))))
							})
					}))
				back := v.Have(
					"coordinatewise vanishing gives the identity residue vector",
					"(∀x:A. c(x,k)=0) ⇒ r(c)=C.one",
					Derive(func(u *Argument) {
						vanish := u.Assume()
						u.Do(Funext())
						u.FixAs[Nat]("i")
						u.Show(
							"the representative of zero is zero",
							By(Normalized, reduce, zero, vanish, At(int_embed.OfNumRetract, u.TermAs[Nat]("0"))))
					}))
				v.Show(
					"the kernel has the stated coordinate criterion",
					By(fwd, back))
			}))
		d.Show(
			"the residue map is onto and has exactly the prescribed kernel",
			By(hom, image, kernel, hd, fd, rd, cd))
	})
}

func cyclicPowerFields(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀n s:num. ∀a b:(num → num). ∀i:num. "+
		"    (a ∈ cyclic_power_group(n,s).carrier ⇔ (∀j:num. j<s ⇒ a(j)<n) ∧ (∀j:num. s≤j ⇒ a(j)=0)) ∧ "+
		"    cyclic_power_group(n,s).mul(a,b,i)=COND(i<s,rem(a(i)+b(i),n),0) ∧ "+
		"    cyclic_power_group(n,s).one(i)=0 ∧ "+
		"    cyclic_power_group(n,s).inv(a,i)=COND(i<s,rem(n-a(i),n),0)",
		func(d *Argument, n, s *Expr[Nat], a, b *Arrow[Nat, Nat], i *Expr[Nat]) {
			d.Show(
				"read the carrier and the three coordinate operations",
				Simp(Fwd(abelian_torsion.CyclicPowerGroupDef)),
				SetTacMembership())
		})
}

func isomorphicImages(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀H:group_ops(A). ∀G:group_ops(B). ∀C:group_ops(D). ∀f:(A → B). ∀r:(A → D).",
		Hypotheses: []string{
			"group_homomorphism(H,G,f)",
			"group_homomorphism(H,C,r)",
			"(∀x:A. x ∈ H.carrier ⇒ (f(x)=G.one ⇔ r(x)=C.one))",
		},
		Conclusion: "group_isomorphic(restrict_group(G,image(f,H.carrier)),restrict_group(C,image( " +
			"            r,H.carrier)))",
	}, func(
		arg *Argument,
		H *Expr[GroupOps[A]],
		G *Expr[GroupOps[B]],
		C *Expr[GroupOps[D]],
		f *Expr[Fun[A, B]],
		r *Expr[Fun[A, D]],
		given Fact,
	) {
		_, kDef := arg.LetAs[Set[A]]("K", "group_kernel(G.one,H.carrier,f)")
		source := arg.TermAs[Set[A]]("H.carrier")
		same := arg.Have(
			"the two kernels agree",
			"K=group_kernel(C.one,H.carrier,r)",
			BySets(
				kDef,
				given,
				At(group_homomorphism.GroupKernelDef, arg.TermAs[B]("G.one"), source, f),
				At(group_homomorphism.GroupKernelDef, arg.TermAs[D]("C.one"), source, r)))
		left := arg.Have(
			"the quotient is isomorphic to the first image",
			"group_isomorphic(quotient_group(H,K),restrict_group(G,image(f,H.carrier)))",
			Simp(Fwd(group_isomorphism.GroupIsomorphicDef)),
			Witness(arg.TermAs[Fun[Set[A], B]]("induced_map(f)")),
			By(Normalized, kDef, given, At(quotient_group.FirstIsomorphism, H, G, f)))
		right := arg.Have(
			"the same quotient is isomorphic to the second image",
			"group_isomorphic(quotient_group(H,K),restrict_group(C,image(r,H.carrier)))",
			Simp(Fwd(group_isomorphism.GroupIsomorphicDef)),
			Witness(arg.TermAs[Fun[Set[A], D]]("induced_map(r)")),
			By(Normalized, same, given, At(quotient_group.FirstIsomorphism, H, C, r)))
		quotient := arg.TermAs[GroupOps[Set[A]]]("quotient_group(H,K)")
		first := arg.TermAs[GroupOps[B]]("restrict_group(G,image(f,H.carrier))")
		second := arg.TermAs[GroupOps[D]]("restrict_group(C,image(r,H.carrier))")
		arg.Show(
			"compose through their common quotient",
			By(
				left,
				right,
				At(group_isomorphism.IsomorphicSym, quotient, first),
				At(group_isomorphism.IsomorphicTrans, first, quotient, second)))

	})
}
