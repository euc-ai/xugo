// cyclic_tower.go — towers whose k-th level is cyclic of order ℓ^k: a
// compatible sequence of generators of the levels is a basis of one member of
// the inverse limit over the ℓ-adic integers, and when the bonds are onto such
// a sequence exists, so the limit is free of rank one.

package adic_integers

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_congruence"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CompatibleGeneratorsBasis — a compatible sequence e of generators of the
// levels of a tower, on the k-th of which the integers act through their
// residues modulo ℓ^k, is a basis of one member of the inverse limit over the
// ℓ-adic integers: c ↦ c·e carries ℤ_ℓ one to one onto the limit, a
// compatible sequence s being c·e for the residues c(k) with s(k) = c(k)·e(k).
var CompatibleGeneratorsBasis = compatibleGeneratorsBasisThm{family.Add(registry.ProofEntry{
	Name: "CompatibleGeneratorsBasis",
	Key:  "prop_d35ec2ce5bdda8f8",
	Build: family.Theorem(Statement{
		Binders: "∀l:num. ∀M:(num → module_ops(int, B)). ∀f:(num → B → B). ∀e:(num → B).",
		Hypotheses: []string{
			"0 < l",
			"tower(int_ring, M, f)",
			"e ∈ inverse_limit(M, f)",
			"∀k:num. ∀x:B. x ∈ M(k).carrier ⇒ (∃z:int. x = M(k).smul(z, e(k)))",
			"∀k:num. ∀a b:int. M(k).smul(a, e(k)) = M(k).smul(b, e(k)) ⇔ a ≡ b (mod «power»(l, k))",
		},
		Conclusion: "indexed_module_basis(adic_integer_ring(l), adic_limit_module(M, f), 1, λi:num. e)",
		Abbrev: Abbrev{
			{Name: "action", Text: "λc:(num → int). adic_limit_module(M, f).smul(c, e)"},
		},
	}, func(
		a *Argument,
		l *Expr[Nat],
		M *Arrow[Nat, module_record.ModuleOps[Int, B]],
		f *Arrow2[Nat, B, B],
		e *Arrow[Nat, B],
		positive, tower, eIn, generates, faithful Fact,
	) {
		Z := a.TermAs[module_record.RingOps[Int]]("int_ring")
		R := a.TermAs[module_record.RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)")
		L := a.TermAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, B]]]("adic_limit_module(M, f)")
		regular := a.TermAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, Int]]](
			"regular_module(adic_integer_ring(l))")
		action := a.TermAs[Fun[Fun[Nat, Int], Fun[Nat, B]]]("«action»")
		structure := a.Have(
			"the levels are modules over the integers, the bonds are linear, and e is compatible",
			"(∀k:num. module_on(int_ring, M(k))) ∧ "+
				"(∀k:num. module_homomorphism(int_ring, M(k + 1), M(k), f(k))) ∧ "+
				"(∀k:num. e(k) ∈ M(k).carrier) ∧ "+
				"(∀k:num. e(k) = f(k, e(k + 1)))",
			By(
				eIn,
				tower,
				derived_limit.TowerDef.At(Z, M, f),
				derived_limit.InverseLimitMembership.At(M, f, e)))
		kills := a.Have(
			"ℓ^k kills M(k): a member is z·e(k), and ℓ^k·z ≡ 0",
			"∀k:num. ∀x:B. x ∈ M(k).carrier ⇒ M(k).smul(«power»(l, k), x) = M(k).zero",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				x := b.FixAs[B]("x")
				xIn := b.Assume()
				z, multiple := b.UnpackAs[Int](GroupPremises(xIn, generates.At(k, x)), "z")
				power := b.TermAs[Int]("«power»(l, k)")
				multipleOfPower := b.Have(
					"ℓ^k·z ≡ 0 modulo ℓ^k",
					"«power»(l, k) * z ≡ &0 (mod «power»(l, k))",
					ByArith(int_congruence.IntCongDef, int_divides.DividesOwnMultiple.At(power, z)))
				b.Show(
					"so ℓ^k acts on z·e(k) as 0 acts on e(k)",
					By(
						multiple,
						structure,
						multipleOfPower,
						faithful.At(k, b.TermAs[Int]("«power»(l, k) * z"), b.TermAs[Int]("&0")),
						int_real_lift.IntegerRingCarrierUniversal,
						int_real_lift.IntRingDef,
						module.SmulMul.At(Z, M.Apply(k), power, z, e.Apply(k)),
						module.ZeroSmul.At(Z, M.Apply(k), e.Apply(k))))
			}))
		ring := a.Have(
			"the ℓ-adic integers form a commutative ring, over which the limit is a module",
			"comm_ring_on(adic_integer_ring(l)) ∧ module_on(adic_integer_ring(l), adic_limit_module(M, f))",
			By(positive, tower, kills, AdicIntegerCommRing.At(l), AdicIntegerLimit.At(l, M, f)))
		inLimit := a.Have(
			"c·e lies in the limit",
			"∀c:(num → int). c ∈ adic_integer_ring(l).carrier ⇒ «action»(c) ∈ inverse_limit(M, f)",
			Derive(func(b *Argument) {
				c := b.FixAs[Fun[Nat, Int]]("c")
				cIn := b.Assume()
				b.Show(
					"the limit is closed under scaling",
					By(cIn, eIn, ring, module.SmulIn.At(R, L, c, e)))
			}))
		homomorphism := a.Have(
			"c ↦ c·e is a homomorphism of ℤ_ℓ, as a module over itself, into the limit",
			"module_homomorphism(adic_integer_ring(l), "+
				"    regular_module(adic_integer_ring(l)), "+
				"    adic_limit_module(M, f), "+
				"    «action»)",
			Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
			SplitConjAll(
				Case(
					"ℤ_ℓ is a module over itself",
					By(ring, module.RegularModuleOn.At(R))),
				Case(
					"the limit is a module over ℤ_ℓ",
					By(ring)),
				Case(
					"c·e lies in the limit",
					By(inLimit)),
				Case(
					"(c + d)·e = c·e + d·e",
					Derive(func(b *Argument) {
						c := b.FixAs[Fun[Nat, Int]]("c")
						d := b.FixAs[Fun[Nat, Int]]("d")
						scalars := b.Assume()
						b.Show(
							"scaling distributes over a sum of scalars",
							By(scalars, eIn, ring, module.SmulAddRight.At(R, L, c, d, e)))
					})),
				Case(
					"(c·d)·e = c·(d·e)",
					Derive(func(b *Argument) {
						c := b.FixAs[Fun[Nat, Int]]("c")
						d := b.FixAs[Fun[Nat, Int]]("d")
						scalars := b.Assume()
						b.Show(
							"a product of scalars acts by successive scaling",
							By(scalars, eIn, ring, module.SmulMul.At(R, L, c, d, e)))
					}))))
		oneToOne := a.Have(
			"c ↦ c·e is one to one: c(k)·e(k) = d(k)·e(k) forces c(k) ≡ d(k), and both are residues below ℓ^k",
			"injective_on(adic_integer_ring(l).carrier, «action»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				c := b.FixAs[Fun[Nat, Int]]("c")
				d := b.FixAs[Fun[Nat, Int]]("d")
				given := b.Conjuncts(
					b.Assume(),
					"c is an ℓ-adic integer",
					"so is d",
					"c·e = d·e")
				each := b.Have(
					"the residues agree at every level",
					"∀k:num. c(k) = d(k)",
					Derive(func(g *Argument) {
						k := g.FixAs[Nat]("k")
						ck, dk := g.TermAs[Int]("c(k)"), g.TermAs[Int]("d(k)")
						level := g.Have(
							"at level k, c(k)·e(k) = d(k)·e(k)",
							"M(k).smul(c(k), e(k)) = M(k).smul(d(k), e(k))",
							By(given[2], AdicLimitModuleDef))
						g.Show(
							"two residues below ℓ^k congruent modulo ℓ^k are equal",
							ByArith(
								level,
								given[0],
								given[1],
								faithful.At(k, ck, dk),
								AdicIntegerMembership.At(l, c),
								AdicIntegerMembership.At(l, d),
								int_congruence.EqOfSmallDifference.At(ck, dk, g.TermAs[Int]("«power»(l, k)"))))
					}))
				b.Show(
					"sequences that agree at every level are equal",
					By(each))
			}))
		lift := a.Have(
			"a compatible sequence s is c·e for its residues c(k), "+
				"compatible since the bonds carry e(k + 1) to e(k)",
			Statement{
				Binders:    "∀s:(num → B).",
				Hypotheses: []string{"s ∈ inverse_limit(M, f)"},
				Conclusion: "∃c:(num → int). c ∈ adic_integer_ring(l).carrier ∧ «action»(c) = s",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, B]]("s")
				sIn := b.Assume()
				coordinates := b.Have(
					"s is a compatible sequence of points of the levels",
					"(∀k:num. s(k) ∈ M(k).carrier) ∧ (∀k:num. s(k) = f(k, s(k + 1)))",
					By(sIn, derived_limit.InverseLimitMembership.At(M, f, s)))
				multiples := b.Have(
					"each s(k) is an integer multiple of e(k)",
					"∀k:num. ∃z:int. s(k) = M(k).smul(z, e(k))",
					Derive(func(g *Argument) {
						k := g.FixAs[Nat]("k")
						g.Show(
							"e(k) generates M(k)",
							By(coordinates, generates.At(k, g.TermAs[B]("s(k)"))))
					}))
				_, zDef := b.ObtainAs[Fun[Nat, Int]](
					"choose the multipliers z(k)",
					"∃z:(num → int). ∀k:num. s(k) = M(k).smul(z(k), e(k))",
					By(multiples))
				c, cDef := b.LetAs[Fun[Nat, Int]]("c", "λk:num. rem(z(k), «power»(l, k))")
				residues := b.Have(
					"s(k) = c(k)·e(k), the residue acting as the multiplier does",
					"∀k:num. s(k) = M(k).smul(c(k), e(k)) ∧ &0 ≤ c(k) ∧ c(k) < «power»(l, k)",
					Derive(func(g *Argument) {
						k := g.FixAs[Nat]("k")
						zk, power := g.TermAs[Int]("z(k)"), g.TermAs[Int]("«power»(l, k)")
						modulus := g.Have(
							"ℓ^k is positive",
							"&0 < «power»(l, k)",
							ByArith(positive, int_pow.OfNumPow.At(l, k)))
						g.Show(
							"a remainder is congruent to its dividend and lies in [0, ℓ^k)",
							ByArith(
								cDef,
								zDef.At(k),
								modulus,
								faithful.At(k, g.TermAs[Int]("rem(z(k), «power»(l, k))"), zk),
								int_congruence.RemCongruent.At(zk, power),
								int_div_rem.RemNonneg.At(zk, power),
								int_div_rem.RemBelowDivisor.At(zk, power)))
					}))
				compatible := b.Have(
					"the residues are compatible: c(k + 1)·e(k) = s(k) = c(k)·e(k)",
					"∀k:num. rem(c(k + 1), «power»(l, k)) = c(k)",
					Derive(func(g *Argument) {
						k := g.FixAs[Nat]("k")
						next := g.TermAs[Nat]("k + 1")
						above := g.TermAs[Int]("c(k + 1)")
						pushed := g.Have(
							"the bond carries c(k + 1)·e(k + 1) to c(k + 1)·e(k)",
							"s(k) = M(k).smul(c(k + 1), e(k))",
							By(
								coordinates,
								residues.At(next),
								structure,
								int_real_lift.IntegerRingCarrierUniversal,
								module_homomorphism.HomSmul.At(
									Z,
									M.Apply(next),
									M.Apply(k),
									g.TermAs[Fun[B, B]]("f(k)"),
									above,
									e.Apply(next))))
						g.Show(
							"so c(k + 1) ≡ c(k) modulo ℓ^k, and c(k) is the residue",
							ByArith(
								pushed,
								residues.At(k),
								faithful.At(k, above, g.TermAs[Int]("c(k)")),
								int_congruence.RemCharacterization.At(
									above, g.TermAs[Int]("«power»(l, k)"), g.TermAs[Int]("c(k)"))))
					}))
				b.Take(c)
				b.Show(
					"c is an ℓ-adic integer and c·e = s",
					SplitConj(
						Case(
							"c is an ℓ-adic integer",
							By(residues, compatible, AdicIntegerMembership.At(l, c))),
						Case(
							"c·e = s level by level",
							Funext(),
							Simp(Fwd(AdicLimitModuleDef)),
							By(residues))))
			}))
		onto := a.Have(
			"so c ↦ c·e is onto the limit",
			"image(«action», adic_integer_ring(l).carrier) = inverse_limit(M, f)",
			BySets(inLimit, lift))
		isomorphism := a.Have(
			"c ↦ c·e is an isomorphism of ℤ_ℓ onto the limit",
			"module_isomorphism(adic_integer_ring(l), "+
				"    regular_module(adic_integer_ring(l)), "+
				"    adic_limit_module(M, f), "+
				"    «action»)",
			By(homomorphism, oneToOne, onto, module_homomorphism.ModuleIsomorphismDef))
		unit := a.Have(
			"the one of ℤ_ℓ is a basis of one member of ℤ_ℓ over itself",
			"indexed_module_basis(adic_integer_ring(l), "+
				"    regular_module(adic_integer_ring(l)), "+
				"    1, "+
				"    λi:num. adic_integer_ring(l).one)",
			Simp(Fwd(linear_independence.IndexedModuleBasisDef)),
			Derive(func(b *Argument) {
				first := b.Have(
					"the only index below 1 is 0",
					"∀i:num. i < 1 ⇔ i = 0",
					b.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
				single := b.Have(
					"so the one is the only vector indexed below 1",
					"{adic_integer_ring(l).one | i:num | i < 1} = {adic_integer_ring(l).one}",
					BySets(first))
				b.Show(
					"a constant is one to one on the single index, and the one is a basis of ℤ_ℓ over itself",
					SplitConj(
						Case(
							"a constant is one to one on the single index",
							BySets(first, functions.InjectiveOnDef)),
						Case(
							"the one is a basis of ℤ_ℓ over itself",
							By(single, ring, linear_independence.RegularModuleBasis.At(R)))))
			}))
		transported := linear_independence.IndexedBasisTransport.At(
			R,
			regular,
			L,
			action,
			a.TermAs[Nat]("1"),
			a.TermAs[Fun[Nat, Fun[Nat, Int]]]("λi:num. adic_integer_ring(l).one"))
		image := a.Have(
			"which c ↦ c·e carries to e",
			"«action» ∘ (λi:num. adic_integer_ring(l).one) = (λi:num. e)",
			Funext(),
			Simp(Fwd(functions.ComposeApply)),
			By(eIn, ring, module.SmulOne.At(R, L, e)))
		a.Show(
			"so e is a basis of one member of the limit",
			By(isomorphism, unit, transported, image))
	}),
})}

// henselStep — an inverse of d modulo n lifts to one modulo any m dividing
// n²: if dc ≡ 1 (mod n), then d·c(2 − dc) − 1 = −(dc − 1)² is a multiple of
// n², so of m.
var henselStep = henselStepThm{family.Add(registry.ProofEntry{
	Name: "henselStep",
	Key:  "prop_3c03fd16f64beb65",
	Build: family.Theorem(Statement{
		Binders:    "∀n m d c:int.",
		Hypotheses: []string{"m ∣ n * n", "d * c ≡ &1 (mod n)"},
		Conclusion: "d * (c * (&2 - d * c)) ≡ &1 (mod m)",
	}, func(a *Argument, n, m, d, c *Expr[Int], square, inverse Fact) {
		_, cofactor := a.UnpackAs[Int](a.Unfolded(square, int_divides.IntDividesDef), "r")
		_, multiple := a.UnpackAs[Int](
			a.Unfolded(a.Unfolded(inverse, int_congruence.IntCongDef), int_divides.IntDividesDef), "q")
		a.Do(Simp(Fwd(int_congruence.IntCongDef), Fwd(int_divides.IntDividesDef)))
		a.Take(a.TermAs[Int]("-(r * q * q)"))
		a.Show(
			"d·c(2 − dc) − 1 = −(dc − 1)² = −(nq)² = −m·r·q²",
			ByArith(
				Scaled(a.TermAs[Int]("d * c - &1"), multiple),
				Scaled(a.TermAs[Int]("n * q"), multiple),
				Scaled(a.TermAs[Int]("q * q"), cofactor)))
	}),
})}

// levelGenerator — a module over the integers whose additive group is
// isomorphic to the residues modulo N has a generator on which the integers
// act through their residues modulo N: reduction modulo N followed by the
// inverse of the isomorphism ψ is a homomorphism h of ℤ onto the module,
// linear over ℤ, so h(z) = z·h(1), and ψ(h(z)) is the residue of z, so
// h(a) = h(b) exactly when a ≡ b (mod N).
var levelGenerator = levelGeneratorThm{family.Add(registry.ProofEntry{
	Name: "levelGenerator",
	Key:  "prop_ca1886f26205310f",
	Build: family.Theorem(Statement{
		Binders: "∀X:module_ops(int, B). ∀N:num.",
		Hypotheses: []string{
			"0 < N",
			"module_on(int_ring, X)",
			"group_isomorphic(module_additive_group(X), cyclic_power_group(N, 1))",
		},
		Conclusion: "∃y:B. «generates»(X, int_of_num(N), y)",
		Abbrev: Abbrev{
			{Name: "generates", Text: "λX:module_ops(int, B). λn:int. λy:B. " +
				"    y ∈ X.carrier ∧ " +
				"    (∀x:B. x ∈ X.carrier ⇒ (∃z:int. x = X.smul(z, y))) ∧ " +
				"    (∀a b:int. X.smul(a, y) = X.smul(b, y) ⇔ a ≡ b (mod n))"},
			{Name: "residue", Text: "λz:int. λi:num. COND(i = 0, num_of_int(rem(z, int_of_num(N))), 0)"},
		},
	}, func(
		a *Argument,
		X *Expr[module_record.ModuleOps[Int, B]],
		N *Expr[Nat],
		positive, moduleX, isomorphic Fact,
	) {
		Z := a.TermAs[module_record.RingOps[Int]]("int_ring")
		regularZ := a.TermAs[module_record.ModuleOps[Int, Int]]("regular_module(int_ring)")
		additiveX := a.TermAs[group.GroupOps[B]]("module_additive_group(X)")
		C := a.TermAs[group.GroupOps[Fun[Nat, Nat]]]("cyclic_power_group(N, 1)")
		modulus := a.TermAs[Int]("int_of_num(N)")
		reduction := a.TermAs[Fun[Int, Fun[Nat, Nat]]]("«residue»")
		ψ, iso := a.UnpackAs[Fun[B, Fun[Nat, Nat]]](
			a.Unfolded(isomorphic, group_isomorphism.GroupIsomorphicDef), "ψ")
		residues := At(abelian_torsion.IntegerResidueHomomorphism, N)
		back := a.TermAs[Fun[Fun[Nat, Nat], B]]("inverse_on(X.carrier, ψ)")
		additive := a.Have(
			"reduction modulo N followed by the inverse of ψ is a homomorphism of ℤ into X",
			"group_homomorphism(additive_group(int_ring), "+
				"    module_additive_group(X), "+
				"    inverse_on(X.carrier, ψ) ∘ «residue»)",
			By(
				positive,
				iso,
				residues,
				group_isomorphism.IsomorphismInverse.At(additiveX, C, ψ),
				group_homomorphism.IsomorphismHomomorphism.At(C, additiveX, back),
				group_homomorphism.ComposeHom.At(
					a.TermAs[group.GroupOps[Int]]("additive_group(int_ring)"), C, reduction, additiveX, back)))
		h, hDef := a.LetAs[Fun[Int, B]]("h", "inverse_on(X.carrier, ψ) ∘ «residue»")
		regular := a.Have(
			"ℤ is a module over itself",
			"module_on(int_ring, regular_module(int_ring))",
			By(int_real_lift.CommRingOn, module.RegularModuleOn.At(Z)))
		sameGroup := a.Have(
			"whose additive group is that of ℤ",
			"module_additive_group(regular_module(int_ring)) = additive_group(int_ring)",
			Simp(
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.ModuleAdditiveGroupDef),
				Fwd(module_record.AdditiveGroupDef)),
			Refl())
		linear := a.Have(
			"so h is linear over ℤ",
			"module_homomorphism(int_ring, regular_module(int_ring), X, h)",
			By(
				Normalized,
				moduleX,
				regular,
				sameGroup,
				additive,
				int_lattice.IntegerLinearFromAdditive.At(regularZ, X, h)))
		one := a.TermAs[Int]("int_of_num(1)")
		value := a.Have(
			"h(z) = z·h(1)",
			"∀z:int. h(z) = X.smul(z, h(int_of_num(1)))",
			a.ForEach(func(z *Expr[Int]) Action {
				return ByArith(
					linear,
					int_real_lift.IntegerRingCarrierUniversal,
					module_homomorphism.HomSmul.At(Z, regularZ, X, h, z, one),
					module_record.RegularModuleDef,
					int_real_lift.IntRingDef)
			}))
		onto := a.Have(
			"h maps ℤ onto X: reduction is onto the residues, and the inverse of ψ maps them onto X",
			"image(h, 𝕌) = X.carrier",
			hDef.Rw(),
			Simp(Fwd(set_image.ImageCompose)),
			By(
				positive,
				residues,
				iso,
				group_isomorphism.IsomorphismInverse.At(additiveX, C, ψ),
				group_homomorphism.GroupIsomorphismDef.At(C, additiveX, back)))
		reached := a.Have(
			"each residue sequence is the image under ψ of a member of X",
			"∀z:int. «residue»(z) ∈ image(ψ, X.carrier)",
			a.ForEach(func(z *Expr[Int]) Action {
				return By(
					positive,
					iso,
					group_homomorphism.GroupIsomorphismDef.At(additiveX, C, ψ),
					residues,
					set_basic.InUniv.At(z),
					set_image.FunInImage.At(reduction, a.TermAs[Set[Int]]("𝕌"), z))
			}))
		pointwise := a.Have(
			"h(z) is the inverse of ψ at the residue of z",
			"∀z:int. h(z) = inverse_on(X.carrier, ψ, «residue»(z))",
			By(hDef, functions.ComposeApply))
		recovers := a.Have(
			"so ψ(h(z)) is the residue of z",
			"∀z:int. ψ(h(z)) = «residue»(z)",
			Derive(func(b *Argument) {
				z := b.FixAs[Int]("z")
				b.Show(
					"ψ inverts its inverse on the residues it reaches",
					By(
						pointwise.At(z),
						reached.At(z),
						functions.InverseOnRight.At(
							b.TermAs[Set[B]]("X.carrier"), ψ, b.TermAs[Fun[Nat, Nat]]("«residue»(z)"))))
			}))
		fibres := a.Have(
			"h(a) = h(b) exactly when a ≡ b modulo N",
			"∀a b:int. h(a) = h(b) ⇔ a ≡ b (mod int_of_num(N))",
			Derive(func(b *Argument) {
				x := b.FixAs[Int]("a")
				y := b.FixAs[Int]("b")
				rx, ry := b.TermAs[Int]("rem(a, int_of_num(N))"), b.TermAs[Int]("rem(b, int_of_num(N))")
				sequences := b.Have(
					"two residue sequences agree exactly when their first coordinates do",
					"«residue»(a) = «residue»(b) ⇔ "+
						"num_of_int(rem(a, int_of_num(N))) = num_of_int(rem(b, int_of_num(N)))",
					Derive(func(c *Argument) {
						c.Iff()
						c.Forward(
							"read the sequences at 0",
							func(d *Argument, same Fact) {
								d.Show(
									"at 0",
									By(same))
							})
						c.Backward(
							"equal first coordinates give equal sequences",
							func(d *Argument, same Fact) {
								d.Show(
									"the other coordinates vanish",
									By(same))
							})
					}))
				step := b.Have(
					"h(a) = h(b) exactly when the residues of a and b agree, as ψ recovers the residue from h",
					"h(a) = h(b) ⇔ num_of_int(rem(a, int_of_num(N))) = num_of_int(rem(b, int_of_num(N)))",
					By(recovers.At(x), recovers.At(y), pointwise.At(x), pointwise.At(y), sequences))
				nonnegative := b.Have(
					"the residues are not negative",
					"&0 ≤ rem(a, int_of_num(N)) ∧ &0 ≤ rem(b, int_of_num(N))",
					ByArith(positive, int_div_rem.RemNonneg.At(x, modulus), int_div_rem.RemNonneg.At(y, modulus)))
				b.Show(
					"equal residues mean congruence modulo N",
					By(
						step,
						nonnegative,
						int_congruence.CongruentIffSameRem.At(x, y, modulus),
						int_embed.NumOfInt.At(rx),
						int_embed.NumOfInt.At(ry)))
			}))
		generated := a.Have(
			"every member of X is h(z) for some integer z",
			"∀x:B. x ∈ X.carrier ⇒ (∃z:int. x = h(z))",
			BySets(onto))
		a.Take(a.TermAs[B]("h(int_of_num(1))"))
		a.Show(
			"so h(1) generates X, the integers acting on it through their residues modulo N",
			By(
				value,
				generated,
				fibres,
				linear,
				int_real_lift.IntegerRingCarrierUniversal,
				module_homomorphism.HomIn.At(Z, regularZ, X, h, one),
				module_record.RegularModuleDef))
	}),
})}

// generatorLift — along a linear map φ of Y onto X, a generator y of X on
// which the integers act through their residues modulo n lifts to such a
// generator of Y modulo any m dividing n², given one, t: a preimage w = d·t of
// y has y = φ(d·t) = d·φ(t) = dc·y, where φ(t) = c·y, so dc ≡ 1 (mod n);
// u = c(2 − dc) then inverts d modulo m, so t = u·w, and w generates Y.
var generatorLift = generatorLiftThm{family.Add(registry.ProofEntry{
	Name: "generatorLift",
	Key:  "prop_a4602ae55e3e2e5a",
	Build: family.Theorem(Statement{
		Binders: "∀X Y:module_ops(int, B). ∀φ:(B → B). ∀n m:int. ∀y t:B.",
		Hypotheses: []string{
			"module_homomorphism(int_ring, Y, X, φ)",
			"image(φ, Y.carrier) = X.carrier",
			"«generates»(X, n, y)",
			"«generates»(Y, m, t)",
			"m ∣ n * n",
		},
		Conclusion: "∃x:B. «generates»(Y, m, x) ∧ φ(x) = y",
		Abbrev: Abbrev{
			{Name: "generates", Text: "λX:module_ops(int, B). λn:int. λy:B. " +
				"    y ∈ X.carrier ∧ " +
				"    (∀x:B. x ∈ X.carrier ⇒ (∃z:int. x = X.smul(z, y))) ∧ " +
				"    (∀a b:int. X.smul(a, y) = X.smul(b, y) ⇔ a ≡ b (mod n))"},
		},
	}, func(
		a *Argument,
		X, Y *Expr[module_record.ModuleOps[Int, B]],
		φ *Arrow[B, B],
		n, m *Expr[Int],
		y, t *Expr[B],
		linear, onto, yGenerates, tGenerates, square Fact,
	) {
		Z := a.TermAs[module_record.RingOps[Int]]("int_ring")
		one := a.TermAs[Int]("int_of_num(1)")
		ys := a.Conjuncts(
			yGenerates,
			"y lies in X",
			"y generates X",
			"the integers act on y through their residues mod n")
		ts := a.Conjuncts(
			tGenerates,
			"t lies in Y",
			"t generates Y",
			"the integers act on t through their residues mod m")
		modules := a.Have(
			"X and Y are modules over the integers",
			"module_on(int_ring, Y) ∧ module_on(int_ring, X)",
			By(linear, module_homomorphism.ModuleHomomorphismDef.At(Z, Y, X, φ)))
		image := a.Have(
			"φ(t) lies in X",
			"φ(t) ∈ X.carrier",
			By(linear, ts[0], module_homomorphism.HomIn.At(Z, Y, X, φ, t)))
		c, cDef := a.UnpackAs[Int](GroupPremises(image, ys[1].At(φ.Apply(t))), "c")
		w, preimage := a.ObtainAs[B](
			"y is the image of a member w of Y",
			"∃w:B. w ∈ Y.carrier ∧ φ(w) = y",
			BySets(onto, ys[0]),
			Named("w"))
		ws := a.Conjuncts(
			preimage,
			"w lies in Y",
			"φ(w) = y")
		d, dDef := a.UnpackAs[Int](GroupPremises(ws[0], ts[1].At(w)), "d")
		cycle := a.Have(
			"y = φ(d·t) = d·φ(t) = dc·y",
			"y = X.smul(d * c, y)",
			By(
				Normalized,
				ws[1],
				dDef,
				cDef,
				linear,
				modules,
				ts[0],
				ys[0],
				int_real_lift.IntegerRingCarrierUniversal,
				module_homomorphism.HomSmul.At(Z, Y, X, φ, d, t),
				module.SmulMul.At(Z, X, d, c, y)))
		unit := a.Have(
			"so dc ≡ 1 modulo n",
			"d * c ≡ &1 (mod n)",
			By(
				cycle,
				modules,
				ys[0],
				ys[2].At(a.TermAs[Int]("d * c"), one),
				int_real_lift.IntRingDef,
				module.SmulOne.At(Z, X, y)))
		u := a.TermAs[Int]("c * (&2 - d * c)")
		inverse := a.Have(
			"u = c(2 − dc) inverts d modulo m",
			"d * (c * (&2 - d * c)) ≡ &1 (mod m)",
			By(square, unit, At(henselStep, n, m, d, c)))
		recover := a.Have(
			"t = (ud)·t = u·(d·t) = u·w",
			"t = Y.smul(c * (&2 - d * c), w)",
			By(
				inverse,
				dDef,
				modules,
				ts[0],
				ts[2].At(a.TermAs[Int]("d * (c * (&2 - d * c))"), one),
				int_real_lift.MulSym.At(u, d),
				int_real_lift.IntegerRingCarrierUniversal,
				int_real_lift.IntRingDef,
				module.SmulMul.At(Z, Y, u, d, t),
				module.SmulOne.At(Z, Y, t)))
		a.Take(w)
		a.Show(
			"w generates Y, the integers acting on it through their residues mod m, and φ carries it to y",
			SplitConjAll(
				Case(
					"w lies in Y",
					By(ws[0])),
				Case(
					"every member of Y is z·t = z·(u·w) = (zu)·w",
					Derive(func(b *Argument) {
						v := b.FixAs[B]("v")
						vIn := b.Assume()
						z, zDef := b.UnpackAs[Int](GroupPremises(vIn, ts[1].At(v)), "z")
						b.Take(b.TermAs[Int]("z * (c * (&2 - d * c))"))
						b.Show(
							"v = z·t = z·(u·w)",
							By(
								zDef,
								recover,
								modules,
								ws[0],
								int_real_lift.IntegerRingCarrierUniversal,
								module.SmulMul.At(Z, Y, z, u, w)))
					})),
				Case(
					"the integers act on w through their residues mod m",
					Derive(func(b *Argument) {
						p := b.FixAs[Int]("p")
						q := b.FixAs[Int]("q")
						b.Iff()
						b.Forward(
							"p·w = q·w gives p·t = (pu)·w = u·(p·w) = u·(q·w) = (qu)·w = q·t",
							func(s *Argument, same Fact) {
								s.Show(
									"so p ≡ q modulo m",
									By(
										same,
										recover,
										int_real_lift.MulSym.At(p, u),
										int_real_lift.MulSym.At(q, u),
										modules,
										ws[0],
										ts[2].At(p, q),
										int_real_lift.IntegerRingCarrierUniversal,
										module.SmulMul.At(Z, Y, p, u, w),
										module.SmulMul.At(Z, Y, u, p, w),
										module.SmulMul.At(Z, Y, u, q, w),
										module.SmulMul.At(Z, Y, q, u, w)))
							})
						b.Backward(
							"p ≡ q gives pd ≡ qd, so p·w = (pd)·t = (qd)·t = q·w",
							func(s *Argument, congruent Fact) {
								scaled := s.Have(
									"pd ≡ qd modulo m",
									"p * d ≡ q * d (mod m)",
									ByArith(
										congruent,
										int_congruence.IntCongDef,
										int_divides.DividesProduct.At(m, s.TermAs[Int]("p - q"), d)))
								s.Show(
									"so p·w = q·w",
									By(
										scaled,
										dDef,
										modules,
										ts[0],
										ts[2].At(s.TermAs[Int]("p * d"), s.TermAs[Int]("q * d")),
										int_real_lift.IntegerRingCarrierUniversal,
										module.SmulMul.At(Z, Y, p, d, t),
										module.SmulMul.At(Z, Y, q, d, t)))
							})
					})),
				Case(
					"φ carries w to y",
					By(ws[1]))))
	}),
})}

// CyclicTowerLimit — a tower of modules over the integers whose j-th level is
// cyclic of order ℓ^j and whose bonds are onto has an inverse limit free of
// rank one over the ℓ-adic integers: each level has a generator on which the
// integers act through their residues modulo ℓ^j; a generator of a level lifts
// along the onto bond to such a generator of the next — at level 0, where
// ℓ^0 = 1, any generator of level 1 does, and above it ℓ^(k+1) divides ℓ^(2k)
// — so lifting level by level from a generator of level 0 gives a compatible
// sequence of generators, which is a basis of one member.
var CyclicTowerLimit = cyclicTowerLimitThm{family.Add(registry.ProofEntry{
	Name: "CyclicTowerLimit",
	Key:  "prop_31e441a79828ccd",
	Build: family.Theorem(Statement{
		Binders: "∀l:num. ∀M:(num → module_ops(int, B)). ∀f:(num → B → B).",
		Hypotheses: []string{
			"0 < l",
			"tower(int_ring, M, f)",
			"∀j:num. group_isomorphic(module_additive_group(M(j)), cyclic_power_group(l ^ j, 1))",
			"tower_onto(M, f)",
		},
		Conclusion: "∃a:(num → num → B). " +
			"    indexed_module_basis(adic_integer_ring(l), adic_limit_module(M, f), 1, a)",
		Abbrev: Abbrev{
			{Name: "generates", Text: "λX:module_ops(int, B). λn:int. λy:B. " +
				"    y ∈ X.carrier ∧ " +
				"    (∀x:B. x ∈ X.carrier ⇒ (∃z:int. x = X.smul(z, y))) ∧ " +
				"    (∀a b:int. X.smul(a, y) = X.smul(b, y) ⇔ a ≡ b (mod n))"},
		},
	}, func(
		a *Argument,
		l *Expr[Nat],
		M *Arrow[Nat, module_record.ModuleOps[Int, B]],
		f *Arrow2[Nat, B, B],
		positive, tower, isomorphic, onto Fact,
	) {
		Z := a.TermAs[module_record.RingOps[Int]]("int_ring")
		one := a.TermAs[Int]("int_of_num(1)")
		structure := a.Conjuncts(
			a.Unfolded(tower, derived_limit.TowerDef),
			"every level is a module over the integers",
			"every bond is linear")
		bondsOnto := a.Unfolded(onto, derived_limit.TowerOntoDef)
		generators := a.Have(
			"each level M(k), isomorphic to the residues modulo ℓ^k, has a generator",
			"∀k:num. ∃y:B. «generates»(M(k), «power»(l, k), y)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				levelPositive := b.Have(
					"ℓ^k is positive",
					"0 < l ^ k",
					ByArith(positive))
				b.Show(
					"the generator of M(k) modulo ℓ^k",
					By(
						levelPositive,
						structure[0].At(k),
						isomorphic.At(k),
						int_pow.OfNumPow.At(l, k),
						At(levelGenerator, M.Apply(k), b.TermAs[Nat]("l ^ k"))))
			}))
		lifts := a.Have(
			"a generator of M(k) lifts along the bond to a generator of M(k + 1)",
			Statement{
				Binders:    "∀k:num. ∀y:B.",
				Hypotheses: []string{"«generates»(M(k), «power»(l, k), y)"},
				Conclusion: "∃x:B. «generates»(M(k + 1), «power»(l, k + 1), x) ∧ f(k, x) = y",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				y := b.FixAs[B]("y")
				yGenerates := b.Assume()
				next := b.TermAs[Nat]("k + 1")
				bond := b.TermAs[Fun[B, B]]("f(k)")
				t, tGenerates := b.UnpackAs[B](generators.At(next), "t")
				b.Cases(b.Term("k = 0"))
				b.When(
					"at level 0, where ℓ^0 = 1, t itself lifts y",
					func(c *Argument, bottom Fact) {
						parts := c.Conjuncts(
							yGenerates,
							"y lies in M(k)",
							"y generates M(k)",
							"the integers act on y through their residues mod ℓ^k")
						image := c.Have(
							"f(k, t) lies in M(k)",
							"f(k, t) ∈ M(k).carrier",
							By(
								structure[1].At(k),
								tGenerates,
								module_homomorphism.HomIn.At(Z, M.Apply(next), M.Apply(k), bond, t)))
						z, multiple := c.UnpackAs[Int](GroupPremises(image, parts[1].At(c.TermAs[B]("f(k, t)"))), "z")
						trivial := c.Have(
							"every integer is congruent to 1 modulo ℓ^0 = 1",
							"z ≡ &1 (mod «power»(l, k))",
							ByArith(
								bottom,
								int_congruence.IntCongDef,
								int_divides.DividesOwnMultiple.At(one, c.TermAs[Int]("z - int_of_num(1)"))))
						c.Take(t)
						c.Show(
							"t generates M(k + 1), and f(k, t) = z·y = 1·y = y",
							By(
								tGenerates,
								multiple,
								trivial,
								parts[0],
								parts[2].At(z, one),
								structure[0].At(k),
								int_real_lift.IntRingDef,
								module.SmulOne.At(Z, M.Apply(k), y)))
					})
				b.Otherwise(
					"above level 0, ℓ^(k+1) divides ℓ^(2k), and the generator lifts",
					func(c *Argument, above Fact) {
						base := c.TermAs[Int]("int_of_num(l)")
						square := c.Have(
							"ℓ^(k+1) divides ℓ^k·ℓ^k = ℓ^(k+1)·ℓ^(k−1)",
							"«power»(l, k + 1) ∣ «power»(l, k) * «power»(l, k)",
							Simp(Fwd(int_divides.IntDividesDef)),
							Witness(c.TermAs[Int]("«power»(l, k - 1)")),
							ByArith(
								above,
								int_pow.PowAdd.At(base, k, k),
								int_pow.PowAdd.At(base, next, c.TermAs[Nat]("k - 1"))))
						c.Show(
							"lift the generator along the onto bond",
							By(
								structure[1].At(k),
								bondsOnto.At(k),
								yGenerates,
								tGenerates,
								square,
								At(
									generatorLift,
									M.Apply(k),
									M.Apply(next),
									bond,
									c.TermAs[Int]("«power»(l, k)"),
									c.TermAs[Int]("«power»(l, k + 1)"),
									y,
									t)))
					})
			}))
		_, choose := a.ObtainAs[Fun2[Nat, B, B]](
			"choose a lift F(k, y) for every level k and generator y",
			"∃F:(num → B → B). ∀k:num. ∀y:B. "+
				"    «generates»(M(k), «power»(l, k), y) ⇒ "+
				"    «generates»(M(k + 1), «power»(l, k + 1), F(k, y)) ∧ f(k, F(k, y)) = y",
			By(lifts),
			Named("F"))
		g, bottom := a.UnpackAs[B](generators.At(a.TermAs[Nat]("0")), "g")
		e, recursion := a.ObtainAs[Fun[Nat, B]](
			"lift level by level from g",
			"∃e:(num → B). e(0) = g ∧ (∀k:num. e(k + 1) = F(k, e(k)))",
			By(peano.Recursion.At(a.TermAs[Fun2[B, Nat, B]]("λy:B. λk:num. F(k, y)"), g), nat_arith.Add1),
			Named("e"))
		steps := a.Conjuncts(
			recursion,
			"e starts at g",
			"e(k + 1) is the lift of e(k)")
		chain := a.Have(
			"every e(k) generates M(k), the integers acting on it through their residues mod ℓ^k",
			"∀k:num. «generates»(M(k), «power»(l, k), e(k))",
			Derive(func(b *Argument) {
				b.Induct("k")
				b.Base(
					"e(0) = g",
					By(Normalized, steps[0], bottom))
				b.Step(
					"e(k + 1) = F(k, e(k)) lifts e(k)",
					func(c *Argument, below Fact) {
						k := c.TermAs[Nat]("k")
						c.Do(Simp(Fwd(nat_arith.Add1)))
						c.Show(
							"F lifts a generator to a generator",
							By(below, steps[1].At(k), choose.At(k, c.TermAs[B]("e(k)"))))
					})
			}))
		member := a.Have(
			"e is a compatible sequence of members of the levels",
			"e ∈ inverse_limit(M, f)",
			Simp(Fwd(derived_limit.InverseLimitMembership)),
			SplitConjAll(
				Case(
					"every e(k) lies in M(k)",
					By(chain)),
				Case(
					"the bond carries e(k + 1), the lift of e(k), to e(k)",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						b.Show(
							"F lifts e(k)",
							By(chain.At(k), steps[1].At(k), choose.At(k, b.TermAs[B]("e(k)"))))
					}))))
		a.Take(a.TermAs[Fun[Nat, Fun[Nat, B]]]("λi:num. e"))
		a.Show(
			"a compatible sequence of generators is a basis of one member",
			By(positive, tower, member, chain, At(CompatibleGeneratorsBasis, l, M, f, e)))
	}),
})}
