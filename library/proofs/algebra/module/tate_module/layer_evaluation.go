// layer_evaluation.go — the ℓ^k-torsion layer of the divisible part read through integer vectors: the
// evaluation sending x to the product of the powers e(i, k)^x(i) of the level-k coordinates of the Tate
// basis is a homomorphism onto the layer, its kernel the vectors divisible by ℓ^k, and it carries an
// integer matrix lifting the Tate matrix of an endomorphism to the endomorphism; then the expansions in
// the Tate basis and the integer linearity this rests on, and the integer lift of an ℓ-adic matrix whose
// determinant lifts the residue of the ℓ-adic one (AdicDeterminantResidue).

package tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// Every Tate expansion has an integer lift at level k. Conversely, embedded
// integer coefficients realize each integer vector as a Tate evaluation.
func tateEvaluationImage(
	ctx *Script,
	expansion, atResidues, vectorMembership *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k n:num. ∀e:(num→num→A).",
		Abbrev: Abbrev{
			{Name: "indices of e", Text: "{i:num | i<n}"},
			{Name: "integer vectors", Text: "free_module_record(int_ring,«indices of e»)"},
			{Name: "Tate layer", Text: "group_divisible_part(G,l) ∩ group_torsion(G,l^k)"},
			{Name: "integer evaluation", Text: "free_lift(int_ring.zero, " +
				"    group_integer_module(G).add, " +
				"    group_integer_module(G).zero, " +
				"    group_integer_module(G).smul, " +
				"    λi:num. e(i,k))"},
		},
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"indexed_module_basis(adic_integer_ring(l),tate_module(G,l),n,e)",
			"finite(group_torsion(G,l))",
		},
		Conclusion: "image(«integer evaluation»,«integer vectors».carrier)=«Tate layer»",
	}, func(s *Argument, G *Expr[GroupOps[A]], l, k, n *Expr[Nat], e *Arrow2[Nat, Nat, A], given Fact) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		_, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		_, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		E, basisSetDef := s.LetAs[Set[Fun[Nat, A]]]("E", "image(e,J)")
		_, latticeDef := s.LetAs[module_record.ModuleOps[Int, Fun[Nat, Int]]](
			"V", "free_module_record(int_ring,J)")
		_, πDef := s.LetAs[Fun[Fun[Nat, Int], A]](
			"π", "free_lift(int_ring.zero,U.add,U.zero,U.smul,λi:num. e(i,k))")
		_, mDef := s.LetAs[Int]("m", "int_pow(int_of_num(l),k)")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
		tate := s.Have(
			"the Tate module is defined over the adic integers",
			"module_on(R,T)",
			By(given, positive, rDef, tDef, TateModuleOn.At[A, A](G, l)))
		basisImage := s.Have(
			"the basis set is the image of the index segment",
			"E={e(i) | i:num | i<n}",
			BySets(basisSetDef, jDef))
		basis := s.Have(
			"the indexed generators form a finite basis",
			"finite(E) ∧ module_basis(R,T,E) ∧ injective_on(J,e)",
			By(given, basisImage, jDef, linear_independence.IndexedBasisImage.At(R, T, n, e)))
		coordinateImage := s.Have(
			"evaluation on the Tate module has image the divisible torsion layer",
			"image(λv:(num→A). v(k),T.carrier)=group_divisible_part(G,l) ∩ group_torsion(G,l^k)",
			By(Normalized, given, positive, tDef, TateCoordinateImage.At(G, l, k)))
		forward := s.Have(
			"each integer vector gives a value of a Tate vector",
			"∀x:(num→int). x∈V.carrier ⇒ ∃v:(num→A). v∈T.carrier ∧ v(k)=π(x)",
			Derive(func(s *Argument) {
				x := s.FixAs[Fun[Nat, Int]]("x")
				member := s.Assume()
				c, cDef := s.LetAs[Fun2[Nat, Nat, Int]]("c", "λi:num. integer_map(R,x(i))")
				v, vDef := s.LetAs[Fun[Nat, A]]("v", "module_sum(T.add,T.zero,J,λi:num. T.smul(c(i),e(i)))")
				s.Take(v)
				s.Do(πDef.Rw(), latticeDef.Rw(), rDef.Rw(), tDef.Rw(), uDef.Rw(), jDef.Rw())
				s.Show(
					"the Tate vector with coordinates x(i) takes the value π(x) at level k",
					By(given, member, cDef, vDef, At(expansion, G, l, k, n, e, x, c, v)))
			}))
		backward := s.Have(
			"every Tate vector has an integer vector with its evaluation",
			"∀v:(num→A). v∈T.carrier ⇒ ∃x:(num→int). x∈V.carrier ∧ π(x)=v(k)",
			Derive(func(s *Argument) {
				v := s.FixAs[Fun[Nat, A]]("v")
				member := s.Assume()
				_, cDef := s.LetAs[Fun2[Nat, Nat, Int]]("c", "λi:num. module_basis_coordinates(R,T,E,v,e(i))")
				x, xDef := s.LetAs[Fun[Nat, Int]]("x", "λi:num. COND(i<n,c(i,k),&0)")
				indexed := s.Have(
					"the indexed generators belong to the basis",
					"∀i:num. i<n ⇒ e(i)∈E",
					BySets(basisSetDef, jDef))
				coefficients := s.Have(
					"the basis coordinates are adic integers",
					"∀i:num. i<n ⇒ c(i)∈R.carrier",
					By(tate, basis, member, indexed, cDef, module_dimension.BasisCoordinatesSpec.At(R, T, E, v)))
				bounds := s.Have(
					"the coordinate values lie in the residue interval",
					"∀i:num. i<n ⇒ &0≤c(i,k) ∧ c(i,k)<m",
					By(Normalized, coefficients, mDef, rDef, At(adic_integers.AdicIntegerMembership, l)))
				reduced := s.Have(
					"the chosen integer coefficients have these residues",
					"∀i:num. i<n ⇒ c(i,k)=rem(x(i),m)",
					By(bounds, xDef, int_div_rem.RemOfSmall))
				integral := s.Have(
					"the chosen coefficients form an integer vector",
					"x∈V.carrier",
					Derive(func(s *Argument) {
						tail := s.Have(
							"the coefficient vector vanishes outside the index segment",
							"∀j:num. n≤j ⇒ x(j)=&0",
							ByArith(xDef, nat_order.NotLessThan))
						s.Do(latticeDef.Rw(), jDef.Rw())
						s.Show(
							"the chosen coefficients form an integer vector",
							By(tail, At(vectorMembership, n, x)))
					}))
				s.Take(x)
				s.Do(
					πDef.Rw(),
					latticeDef.Rw(),
					rDef.Rw(),
					tDef.Rw(),
					uDef.Rw(),
					basisSetDef.Rw(),
					jDef.Rw(),
					mDef.Rw())
				s.Show(
					"x reduces to the coordinates of v modulo ℓ^k, so it evaluates to v(k)",
					By(given, member, integral, reduced, cDef, At(atResidues, G, l, k, n, e, v, x)))
			}))
		s.Show(
			"integer evaluation maps onto the divisible torsion layer",
			BySets(backward, forward, coordinateImage))
	})
}

// An integer vector evaluates to the identity precisely when every
// coefficient vanishes modulo the prime power.
func tateEvaluationKernel(ctx *Script, expansion, residueEvaluation *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k n:num. ∀e:(num→num→A).",
		Abbrev: Abbrev{
			{Name: "indices of e", Text: "{i:num | i<n}"},
			{Name: "integer vectors", Text: "free_module_record(int_ring,«indices of e»)"},
			{Name: "integer evaluation", Text: "free_lift(int_ring.zero, " +
				"    group_integer_module(G).add, " +
				"    group_integer_module(G).zero, " +
				"    group_integer_module(G).smul, " +
				"    λi:num. e(i,k))"},
		},
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"indexed_module_basis(adic_integer_ring(l),tate_module(G,l),n,e)",
		},
		Conclusion: "group_kernel(G.one,«integer vectors».carrier,«integer evaluation»)=image( " +
			"    λx:(num→int). «integer vectors».smul(int_of_num(l^k),x),«integer vectors».carrier)",
	}, func(s *Argument, G *Expr[GroupOps[A]], l, k, n *Expr[Nat], e *Arrow2[Nat, Nat, A], given Fact) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		_, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		J, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		E, basisSetDef := s.LetAs[Set[Fun[Nat, A]]]("E", "image(e,J)")
		V, latticeDef := s.LetAs[module_record.ModuleOps[Int, Fun[Nat, Int]]](
			"V", "free_module_record(int_ring,J)")
		π, πDef := s.LetAs[Fun[Fun[Nat, Int], A]](
			"π", "free_lift(int_ring.zero,U.add,U.zero,U.smul,λi:num. e(i,k))")
		m, mDef := s.LetAs[Int]("m", "int_pow(int_of_num(l),k)")
		h, hDef := s.LetAs[Fun[Nat, Int]]("h", "integer_map(R,int_of_num(l^k))")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
		tate := s.Have(
			"the Tate module is defined over the adic integers",
			"module_on(R,T)",
			By(given, positive, rDef, tDef, TateModuleOn.At[A, A](G, l)))
		modulus := s.Have(
			"the modulus equals the integer prime power",
			"m=int_of_num(l^k)",
			By(Normalized, mDef, int_pow.OfNumPow.At(l, k)))
		basisImage := s.Have(
			"the basis set is the image of the index segment",
			"E={e(i) | i:num | i<n}",
			BySets(basisSetDef, jDef))
		basis := s.Have(
			"the indexed generators form a finite basis",
			"finite(E) ∧ module_basis(R,T,E)",
			By(given, basisImage, jDef, linear_independence.IndexedBasisImage.At(R, T, n, e)))
		residues := s.Have(
			"embedded integers evaluate to their remainders",
			"∀z:int. integer_map(R,z)∈R.carrier ∧ integer_map(R,z,k)=rem(z,m)",
			By(
				given,
				rDef,
				mDef,
				adic_integers.AdicIntegerRing.At(l),
				At(characteristic_zero.IntegerMapInCarrier, R),
				ring_homomorphism.Target))
		scalar := s.Have(
			"the modulus is an adic integer with zero residue",
			"h(k)=&0 ∧ h∈R.carrier",
			By(
				Normalized,
				hDef,
				modulus,
				residues,
				int_div_rem.DividesIffRemZero.At(m, m),
				int_divides.DividesOwnMultiple.At(m, s.TermAs[Int]("int_of_num(1)")),
				int_real_lift.MulLeftIdentity.At(m)))
		vanishes := s.Have(
			"multiples of the modulus vanish at this level",
			"∀b:(num→int). R.mul(h,b,k)=&0",
			By(
				Normalized,
				scalar,
				rDef,
				At(adic_integers.AdicIntegerCoordinates, l, k, h),
				int_real_lift.MulLeftZero,
				int_div_rem.ZeroRem))
		finite := s.Have(
			"the index segment is finite",
			"finite(J)",
			By(jDef, num_segment.FiniteBelowStrict.At(n)))
		forward := s.Have(
			"every kernel vector has zero coefficient residues",
			"∀x:(num→int). x∈V.carrier ∧ π(x)=G.one ⇒ ∀i:num. i<n ⇒ rem(x(i),m)=&0",
			Derive(func(s *Argument) {
				x := s.FixAs[Fun[Nat, Int]]("x")
				member := s.Assume()
				a, aDef := s.LetAs[Fun2[Nat, Nat, Int]]("a", "λi:num. integer_map(R,x(i))")
				v, vDef := s.LetAs[Fun[Nat, A]]("v", "module_sum(T.add,T.zero,J,λi:num. T.smul(a(i),e(i)))")
				entries := s.Have(
					"embedded coefficients have the prescribed residues",
					"∀i:num. a(i)∈R.carrier ∧ a(i,k)=rem(x(i),m)",
					By(Normalized, aDef, residues))
				lift := s.Have(
					"the Tate vector with coordinates x(i) has those coordinates and is the unit at level k",
					"v∈T.carrier ∧ (∀i:num. i<n ⇒ module_basis_coordinates(R,T,E,v,e(i))=a(i)) ∧ v(k)=G.one",
					Derive(func(s *Argument) {
						s.Do(
							πDef.Rw(),
							latticeDef.Rw(),
							rDef.Rw(),
							tDef.Rw(),
							uDef.Rw(),
							basisSetDef.Rw(),
							jDef.Rw())
						s.Show(
							"it is the expansion of x, whose value at level k is π(x), the unit",
							By(given, member, aDef, vDef, At(expansion, G, l, k, n, e, x, a, v)))
					}))
				w, factor := s.ObtainAs[Fun[Nat, A]](
					"the expansion is a multiple of the modulus",
					"∃w:(num→A). w∈T.carrier ∧ v=T.smul(h,w)",
					By(Normalized, given, lift, positive, hDef, rDef, tDef, TateCoordinateKernel.At(G, l, k, v)),
					Named("w"))
				s.FixAs[Nat]("i")
				inside := s.Assume()
				multiple := s.Have(
					"its basis coordinates are multiples of the modulus",
					"module_basis_coordinates(R,T,E,v)=(λu:(num→A). R.mul(h,module_basis_coordinates(R,T,E,w,u)))",
					By(tate, basis, scalar, factor, module_dimension.BasisCoordinatesSmul.At(R, T, E, h, w)))
				s.Show(
					"every kernel vector has zero coefficient residues",
					By(vanishes, entries, inside, multiple, lift))
			}))
		backward := s.Have(
			"zero coefficient residues imply trivial evaluation",
			"∀x:(num→int). x∈V.carrier ∧ (∀i:num. i<n ⇒ rem(x(i),m)=&0) ⇒ π(x)=G.one",
			Derive(func(s *Argument) {
				x := s.FixAs[Fun[Nat, Int]]("x")
				inside := s.Assume()
				zero := s.Have(
					"adic zero has zero residue",
					"R.zero(k)=&0 ∧ R.zero∈R.carrier",
					By(
						tate,
						rDef,
						module.RingOn.At(R, T),
						comm_ring.ZeroIn.At(R),
						adic_integers.AdicIntegerCoordinates.At(
							l, k, s.TermAs[Fun[Nat, Int]]("R.zero"), s.TermAs[Fun[Nat, Int]]("R.zero"))))
				summands := s.Have(
					"each zero summand is the zero vector",
					"∀i:num. i∈J ⇒ T.smul(R.zero,e(i))=T.zero",
					BySets(
						given,
						jDef,
						tate,
						At(linear_independence.IndexedBasisInCarrier, R, T, n, e),
						At(module.ZeroSmul, R, T)))
				sum := s.Have(
					"the sum of zero summands is zero",
					"module_sum(T.add,T.zero,J,λi:num. T.smul(R.zero,e(i)))=T.zero",
					By(
						finite,
						summands,
						finite_sum.ModuleSumIdentity.Read(module.AddMonoidOn.Read(tate)).At(
							J, s.TermAs[Fun[Nat, Fun[Nat, A]]]("λi:num. T.smul(R.zero,e(i))"))))
				evaluation := s.Have(
					"the zero Tate vector evaluates to the identity",
					"T.zero(k)=G.one",
					tDef.Rw(),
					Simp(Fwd(TateModuleCoordinates)),
					Basic())
				reduced := s.Have(
					"zero coefficients match the prescribed remainders",
					"∀i:num. i<n ⇒ R.zero∈R.carrier ∧ R.zero(k)=rem(x(i),m)",
					By(Normalized, zero, inside))
				evaluated := s.Have(
					"the integer vector evaluates as the zero expansion",
					"π(x)=module_sum(T.add,T.zero,J,λi:num. T.smul(R.zero,e(i)))(k)",
					Derive(func(s *Argument) {
						s.Do(πDef.Rw(), latticeDef.Rw(), rDef.Rw(), tDef.Rw(), uDef.Rw(), jDef.Rw(), mDef.Rw())
						s.Show(
							"the integer vector evaluates as the zero expansion",
							By(
								given,
								inside,
								reduced,
								At(
									residueEvaluation,
									G,
									l,
									k,
									n,
									e,
									s.TermAs[Fun2[Nat, Nat, Int]]("λi:num. adic_integer_ring(l).zero"),
									x)))
					}))
				s.Show(
					"zero coefficient residues imply trivial evaluation",
					By(evaluated, evaluation, sum))
			}))
		lattice := s.Have(
			"the integer vectors form a module",
			"module_on(int_ring,V)",
			By(
				latticeDef,
				free_module.FreeModuleOn.At(s.TermAs[module_record.RingOps[Int]]("int_ring"), J),
				int_real_lift.CommRingOn))
		closed := s.Have(
			"multiplication by the modulus preserves the lattice",
			"∀x:(num→int). x∈V.carrier ⇒ V.smul(int_of_num(l^k),x)∈V.carrier",
			By(
				lattice,
				At(
					module.SmulIn,
					s.TermAs[module_record.RingOps[Int]]("int_ring"),
					V,
					s.TermAs[Int]("int_of_num(l^k)")),
				int_real_lift.IntegerRingCarrierUniversal))
		divides := s.Have(
			"divisibility of a vector is equivalent to vanishing of each remainder",
			Statement{
				Binders: "∀x:(num → int).",
				Hypotheses: []string{
					"x ∈ V.carrier",
				},
				Conclusion: "x ∈ image(λy:(num → int). V.smul(m, y), V.carrier) ⇔ " +
					"∀i:num. i < n ⇒ rem(x(i), m) = &0",
			},
			latticeDef.Rw(),
			jDef.Rw(),
			By(At(int_lattice.ScaledLatticeMembership, n, m)))
		kernel := s.Have(
			"vanishing of evaluation characterizes scalar multiples",
			Statement{
				Binders: "∀x:(num → int).",
				Hypotheses: []string{
					"x ∈ V.carrier",
				},
				Conclusion: "π(x) = G.one ⇔ x ∈ image(λy:(num → int). V.smul(m, y), V.carrier)",
			},
			By(divides, backward, forward))
		subset := s.Have(
			"the scalar image belongs to the lattice",
			"image(λy:(num→int). V.smul(m,y),V.carrier)⊆V.carrier",
			BySets(closed, modulus))
		s.Do(modulus.Rw())
		s.Show(
			"the kernel of integer evaluation is the sublattice of multiples of the modulus",
			BySets(
				kernel,
				subset,
				group_homomorphism.GroupKernelDef.At(
					s.TermAs[A]("G.one"), s.TermAs[Set[Fun[Nat, Int]]]("V.carrier"), π)))
	})
}

// The integer matrix and the Tate endomorphism agree on each free
// generator after evaluation, hence on every finitely supported vector.
func tateEvaluationCommutes(
	ctx *Script,
	atResidues, integerLinearity, evaluationLinear *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k n:num. ∀e:(num→num→A). ∀ψ:(A→A). ∀B:(num→num→int).",
		Abbrev: Abbrev{
			{Name: "indices of e", Text: "{i:num | i<n}"},
			{Name: "integer vectors", Text: "free_module_record(int_ring,«indices of e»)"},
			{Name: "Tate matrix", Text: "module_basis_matrix( " +
				"    adic_integer_ring(l),tate_module(G,l),n,e,tate_module_map(ψ))"},
			{Name: "integer column map", Text: "λx:(num→int). λi:num. " +
				"    module_sum(int_ring.add,int_ring.zero,«indices of e»,λj:num. int_ring.mul(B(i,j),x(j)))"},
			{Name: "integer evaluation", Text: "free_lift(int_ring.zero, " +
				"    group_integer_module(G).add, " +
				"    group_integer_module(G).zero, " +
				"    group_integer_module(G).smul, " +
				"    λi:num. e(i,k))"},
		},
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"indexed_module_basis(adic_integer_ring(l),tate_module(G,l),n,e)",
			"group_homomorphism(G,G,ψ)",
			"matrix_over(int_ring,n,B)",
			"(∀i j:num. «Tate matrix»(i,j,k)=rem(B(i,j),int_pow(int_of_num(l),k)))",
		},
		Conclusion: "∀x:(num→int). " +
			"    x∈«integer vectors».carrier ⇒ " +
			"    ψ(«integer evaluation»(x))=«integer evaluation»(«integer column map»(x))",
	}, func(
		s *Argument,
		G *Expr[GroupOps[A]],
		l, k, n *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		ψ *Arrow[A, A],
		B *Arrow2[Nat, Nat, Int],
		given Fact,
	) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		U, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		J, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		_, basisSetDef := s.LetAs[Set[Fun[Nat, A]]]("E", "image(e,J)")
		V, latticeDef := s.LetAs[module_record.ModuleOps[Int, Fun[Nat, Int]]](
			"V", "free_module_record(int_ring,J)")
		π, πDef := s.LetAs[Fun[Fun[Nat, Int], A]](
			"π", "free_lift(int_ring.zero,U.add,U.zero,U.smul,λi:num. e(i,k))")
		F, fDef := s.LetAs[Fun[Fun[Nat, Int], Fun[Nat, Int]]](
			"F",
			"λx:(num→int). λi:num. module_sum(int_ring.add,int_ring.zero,J,λj:num. int_ring.mul(B(i,j),x(j)))")
		_, basisMatrixDef := s.LetAs[Fun2[Nat, Nat, Fun[Nat, Int]]](
			"A", "module_basis_matrix(R,T,n,e,tate_module_map(ψ))")
		_, dDef := s.LetAs[Fun2[Nat, Nat, Int]]("d", "λj:num. delta_at(int_ring.zero,int_ring.one,j)")
		_, mDef := s.LetAs[Int]("m", "int_pow(int_of_num(l),k)")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
		tate := s.Have(
			"the induced endomorphism is adic linear",
			"module_on(R,T) ∧ module_homomorphism(R,T,T,tate_module_map(ψ))",
			By(given, positive, rDef, tDef, TateModuleOn.At[A, A](G, l)))
		endo := s.Have(
			"the group endomorphism is integer linear",
			"module_on(int_ring,U) ∧ module_homomorphism(int_ring,U,U,ψ)",
			By(Normalized, given, uDef, GroupIntegerModuleOn.At(G), At(integerLinearity, G, ψ)))
		evaluation := s.Have(
			"integer evaluation is linear",
			"module_homomorphism(int_ring,V,U,π)",
			Derive(func(s *Argument) {
				s.Do(πDef.Rw(), latticeDef.Rw(), uDef.Rw(), jDef.Rw(), rDef.Rw(), tDef.Rw())
				s.Show(
					"integer evaluation is linear",
					By(given, At(evaluationLinear, G, l, k, n, e)))
			}))
		matrixMap := s.Have(
			"the integer matrix gives a linear map",
			"module_homomorphism(int_ring,V,V,F)",
			By(
				given,
				jDef,
				latticeDef,
				fDef,
				matrix.MatrixColumnMapLinear.At(s.TermAs[module_record.RingOps[Int]]("int_ring"), n, B),
				int_real_lift.CommRingOn))
		entries := s.Have(
			"the basis vectors and their evaluations belong to the respective modules",
			"∀i:num. i∈J ⇒ e(i)∈T.carrier ∧ e(i,k)∈U.carrier",
			Derive(func(s *Argument) {
				indexed := s.Have(
					"the indexed generators lie in the Tate module",
					"∀i:num. i∈J ⇒ e(i)∈T.carrier",
					BySets(given, jDef, At(linear_independence.IndexedBasisInCarrier, R, T, n, e)))
				groupCarrier := s.Have(
					"the integer module has the group carrier",
					"U.carrier=G.carrier",
					By(Normalized, uDef, GroupIntegerModuleDef, module_record.ModCarrierDef))
				s.Show(
					"the basis vectors and their evaluations belong to the respective modules",
					By(
						Normalized,
						indexed,
						given,
						tDef,
						groupCarrier,
						abelian_group.GroupOn.At(G),
						At(divisibleCoordinates, G, l)))
			}))
		generators := s.Have(
			"integer evaluation sends each generator to its basis evaluation",
			"∀j:num. j∈J ⇒ π(d(j))=e(j,k)",
			By(
				Normalized,
				πDef,
				dDef,
				endo,
				entries,
				At(
					free_module.FreeLiftDelta,
					s.TermAs[module_record.RingOps[Int]]("int_ring"),
					U,
					J,
					s.TermAs[Fun[Nat, A]]("λi:num. e(i,k)"))))
		basisImage := s.Have(
			"the basis set is the image of the index segment",
			"E={e(i) | i:num | i<n}",
			BySets(jDef, basisSetDef))
		onBasis := s.Have(
			"the two compositions agree on the free generators",
			"∀j:num. j∈J ⇒ ψ(π(d(j)))=π(F(d(j)))",
			Derive(func(s *Argument) {
				j := s.FixAs[Nat]("j")
				member := s.Assume()
				x, xDef := s.LetAs[Fun[Nat, Int]]("x", "F(d(j))")
				v, vDef := s.LetAs[Fun[Nat, A]]("v", "tate_module_map(ψ,e(j))")
				_, aDef := s.LetAs[Fun2[Nat, Nat, Int]]("a", "λi:num. module_basis_coordinates(R,T,E,v,e(i))")
				inside := s.Have(
					"the column index lies below the rank",
					"j<n",
					BySets(member, jDef))
				column := s.Have(
					"the image of the generator is the corresponding column",
					"x=transpose(B,j)",
					Derive(func(s *Argument) {
						s.Do(Funext())
						s.FixAs[Nat]("row")
						s.Show(
							"the image of the generator is the corresponding column",
							By(
								given,
								inside,
								xDef,
								dDef,
								fDef,
								jDef,
								int_real_lift.CommRingOn,
								matrix.MatrixColumnMapOnDelta.At(s.TermAs[module_record.RingOps[Int]]("int_ring"), n, B, j)))
					}))
				deltaMember := s.Have(
					"the generator is a lattice vector",
					"d(j)∈V.carrier",
					Derive(func(s *Argument) {
						s.Do(latticeDef.Rw(), dDef.Rw())
						s.Do(Simp(Fwd(free_module.FreeModuleRecordDef), Fwd(module_record.ModCarrierDef)))
						s.Show(
							"the generator is a lattice vector",
							By(
								member,
								int_real_lift.CommRingOn,
								free_module.DeltaAtIn.At(s.TermAs[module_record.RingOps[Int]]("int_ring"), J, j)))
					}))
				latticeMember := s.Have(
					"its matrix image is a lattice vector",
					"x∈V.carrier",
					By(
						Normalized,
						matrixMap,
						deltaMember,
						xDef,
						module_homomorphism.HomIn.At(
							s.TermAs[module_record.RingOps[Int]]("int_ring"), V, V, F, s.TermAs[Fun[Nat, Int]]("d(j)"))))
				tateMember := s.Have(
					"the image of the basis vector lies in the Tate module",
					"v∈T.carrier",
					By(
						Normalized,
						tate,
						vDef,
						member,
						entries,
						module_homomorphism.HomIn.At(
							R,
							T,
							T,
							s.TermAs[Fun[Fun[Nat, A], Fun[Nat, A]]]("tate_module_map(ψ)"),
							s.TermAs[Fun[Nat, A]]("e(j)"))))
				matrixEntries := s.Have(
					"the basis matrix column consists of these coordinates",
					"∀i:num. i<n ⇒ A(i,j)=a(i)",
					Derive(func(s *Argument) {
						s.Do(basisMatrixDef.Rw(), aDef.Rw(), vDef.Rw(), basisImage.Rw())
						s.Do(Simp(Fwd(linear_determinant.ModuleBasisMatrixDef)))
						s.Show(
							"the basis matrix column consists of these coordinates",
							By(inside))
					}))
				residues := s.Have(
					"the integer column lifts the coordinate residues",
					"∀i:num. i<n ⇒ a(i,k)=rem(x(i),m)",
					By(Normalized, given, matrixEntries, column, At(matrix.TransposeDef, B, j)))
				evaluated := s.Have(
					"the integer column evaluates to the image of the basis vector at level k",
					"π(x)=v(k)",
					Derive(func(s *Argument) {
						s.Do(
							πDef.Rw(),
							latticeDef.Rw(),
							rDef.Rw(),
							tDef.Rw(),
							uDef.Rw(),
							basisSetDef.Rw(),
							jDef.Rw(),
							mDef.Rw())
						s.Show(
							"x reduces to the coordinates of v modulo ℓ^k",
							By(given, tateMember, latticeMember, residues, aDef, At(atResidues, G, l, k, n, e, v, x)))
					}))
				s.Show(
					"the two compositions agree on the free generators",
					By(generators, evaluated, vDef, member, TateModuleMapDef.At(ψ, s.TermAs[Fun[Nat, A]]("e(j)"), k)))
			}))
		postcompose := s.Have(
			"evaluation followed by the endomorphism is linear",
			"module_homomorphism(int_ring,V,U,λx:(num→int). ψ(π(x)))",
			By(
				Normalized,
				evaluation,
				endo,
				module_homomorphism.HomCompose.At(s.TermAs[module_record.RingOps[Int]]("int_ring"), V, U, U, π, ψ),
				functions.ComposeApply.At(ψ, π)))
		precompose := s.Have(
			"the matrix followed by evaluation is linear",
			"module_homomorphism(int_ring,V,U,λx:(num→int). π(F(x)))",
			By(
				Normalized,
				evaluation,
				matrixMap,
				module_homomorphism.HomCompose.At(s.TermAs[module_record.RingOps[Int]]("int_ring"), V, V, U, F, π),
				functions.ComposeApply.At(π, F)))
		x := s.FixAs[Fun[Nat, Int]]("x")
		member := s.Assume()
		supported := s.Have(
			"the integer vector is supported in the index segment",
			"x∈finite_supp(int_ring.zero,int_ring.carrier,J)",
			Derive(func(s *Argument) {
				s.Do(latticeDef.Rw())
				s.Show(
					"the integer vector is supported in the index segment",
					By(member, free_module.FreeModuleRecordDef, module_record.ModCarrierDef))
			}))
		s.Do(latticeDef.Rw(), dDef.Rw())
		s.Show(
			"the integer matrix lifts the endomorphism on the torsion layer",
			By(
				onBasis,
				supported,
				endo,
				postcompose,
				precompose,
				free_module.FreeLiftUnique.At(
					s.TermAs[module_record.RingOps[Int]]("int_ring"),
					U,
					J,
					s.TermAs[Fun[Fun[Nat, Int], A]]("λx:(num→int). ψ(π(x))"),
					s.TermAs[Fun[Fun[Nat, Int], A]]("λx:(num→int). π(F(x))"),
					x)))
	})
}

// integerVectorExpansion — the Tate vector v whose coordinates in the basis e are the integers x(i) lies in the
// Tate module, has those coordinates, and at level k is the integer evaluation of x.
func integerVectorExpansion(ctx *Script, residueEvaluation *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). " +
			"∀l k n:num. " +
			"∀e:(num→num→A). " +
			"∀x:(num→int). " +
			"∀a:(num→num→int). " +
			"∀v:(num→A).",
		Abbrev: Abbrev{
			{Name: "indices of e", Text: "{i:num | i<n}"},
			{Name: "integer vectors", Text: "free_module_record(int_ring,«indices of e»)"},
			{Name: "integer evaluation", Text: "free_lift(int_ring.zero, " +
				"    group_integer_module(G).add, " +
				"    group_integer_module(G).zero, " +
				"    group_integer_module(G).smul, " +
				"    λi:num. e(i,k))"},
		},
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"indexed_module_basis(adic_integer_ring(l),tate_module(G,l),n,e)",
			"x∈«integer vectors».carrier",
			"a=(λi:num. integer_map(adic_integer_ring(l),x(i)))",
			"v=module_sum( " +
				"    tate_module(G,l).add,tate_module(G,l).zero,«indices of e»,λi:num. tate_module(G,l).smul(a(i),e(i)))",
		},
		Conclusion: "v∈tate_module(G,l).carrier ∧ " +
			"(∀i:num. " +
			"    i<n ⇒ " +
			"    module_basis_coordinates(adic_integer_ring(l),tate_module(G,l),image(e,«indices of e»),v,e(i))=a( " +
			"        i)) ∧ " +
			"v(k)=«integer evaluation»(x)",
	}, func(
		s *Argument,
		G *Expr[GroupOps[A]],
		l, k, n *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		x *Arrow[Nat, Int],
		a *Arrow2[Nat, Nat, Int],
		v *Arrow[Nat, A],
		given Fact,
	) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		_, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		_, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		_, latticeDef := s.LetAs[module_record.ModuleOps[Int, Fun[Nat, Int]]](
			"V", "free_module_record(int_ring,J)")
		_, πDef := s.LetAs[Fun[Fun[Nat, Int], A]](
			"π", "free_lift(int_ring.zero,U.add,U.zero,U.smul,λi:num. e(i,k))")
		_, mDef := s.LetAs[Int]("m", "int_pow(int_of_num(l),k)")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
		tate := s.Have(
			"the Tate module is a module over the adic integers",
			"module_on(R,T)",
			By(given, positive, rDef, tDef, TateModuleOn.At[A, A](G, l)))
		residues := s.Have(
			"the embedded integers are adic integers with the given residues",
			"∀i:num. a(i)∈R.carrier ∧ a(i,k)=rem(x(i),m)",
			By(
				given,
				rDef,
				mDef,
				adic_integers.AdicIntegerRing.At(l),
				At(characteristic_zero.IntegerMapInCarrier, R),
				ring_homomorphism.Target))
		coordinates := s.Have(
			"the expansion lies in the Tate module with these coordinates",
			"v∈T.carrier ∧ (∀i:num. i<n ⇒ module_basis_coordinates(R,T,image(e,{j:num | j<n}),v,e(i))=a(i))",
			By(tate, given, jDef, residues, module_dimension.IndexedBasisSumCoordinates.At(R, T, n, e, a)))
		evaluated := s.Have(
			"the integer evaluation of x is the expansion at level k",
			"π(x)=module_sum(T.add,T.zero,J,λi:num. T.smul(a(i),e(i)))(k)",
			Derive(func(s *Argument) {
				s.Do(πDef.Rw(), latticeDef.Rw(), rDef.Rw(), tDef.Rw(), uDef.Rw(), jDef.Rw(), mDef.Rw())
				s.Show(
					"evaluate the finite expansion at its residues",
					By(given, residues, At(residueEvaluation, G, l, k, n, e, a, x)))
			}))
		s.Show(
			"the expansion, its coordinates and its value at level k",
			By(Normalized, coordinates, evaluated, given, rDef, tDef, jDef, πDef, uDef))
	})
}

// coordinateResidueEvaluation — an integer vector x whose entries reduce modulo ℓ^k to the basis coordinates of
// a Tate vector v evaluates, at level k, to the value of v there: v is the expansion in its coordinates.
func coordinateResidueEvaluation(ctx *Script, residueEvaluation *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k n:num. ∀e:(num→num→A). ∀v:(num→A). ∀x:(num→int).",
		Abbrev: Abbrev{
			{Name: "indices of e", Text: "{i:num | i<n}"},
			{Name: "integer vectors", Text: "free_module_record(int_ring,«indices of e»)"},
			{Name: "integer evaluation", Text: "free_lift(int_ring.zero, " +
				"    group_integer_module(G).add, " +
				"    group_integer_module(G).zero, " +
				"    group_integer_module(G).smul, " +
				"    λi:num. e(i,k))"},
		},
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"indexed_module_basis(adic_integer_ring(l),tate_module(G,l),n,e)",
			"v∈tate_module(G,l).carrier",
			"x∈«integer vectors».carrier",
			"∀i:num. " +
				"    i<n ⇒ " +
				"    module_basis_coordinates( " +
				"        adic_integer_ring(l),tate_module(G,l),image(e,«indices of e»),v,e(i),k)= " +
				"    rem(x(i),int_pow(int_of_num(l),k))",
		},
		Conclusion: "«integer evaluation»(x)=v(k)",
	}, func(
		s *Argument,
		G *Expr[GroupOps[A]],
		l, k, n *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		v *Arrow[Nat, A],
		x *Arrow[Nat, Int],
		given Fact,
	) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		_, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		_, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		E, basisSetDef := s.LetAs[Set[Fun[Nat, A]]]("E", "image(e,J)")
		_, latticeDef := s.LetAs[module_record.ModuleOps[Int, Fun[Nat, Int]]](
			"V", "free_module_record(int_ring,J)")
		_, πDef := s.LetAs[Fun[Fun[Nat, Int], A]](
			"π", "free_lift(int_ring.zero,U.add,U.zero,U.smul,λi:num. e(i,k))")
		_, mDef := s.LetAs[Int]("m", "int_pow(int_of_num(l),k)")
		c, cDef := s.LetAs[Fun2[Nat, Nat, Int]]("c", "λi:num. module_basis_coordinates(R,T,E,v,e(i))")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
		tate := s.Have(
			"the Tate module is a module over the adic integers",
			"module_on(R,T)",
			By(given, positive, rDef, tDef, TateModuleOn.At[A, A](G, l)))
		basisImage := s.Have(
			"the basis set is the image of the index segment",
			"E={e(i) | i:num | i<n}",
			BySets(basisSetDef, jDef))
		basis := s.Have(
			"the indexed generators form a finite basis",
			"finite(E) ∧ module_basis(R,T,E) ∧ injective_on(J,e)",
			By(given, basisImage, jDef, linear_independence.IndexedBasisImage.At(R, T, n, e)))
		indexed := s.Have(
			"the indexed generators belong to the basis",
			"∀i:num. i<n ⇒ e(i)∈E",
			BySets(basisSetDef, jDef))
		coefficients := s.Have(
			"the basis coordinates of v are adic integers",
			"∀i:num. i<n ⇒ c(i)∈R.carrier",
			By(tate, basis, given, indexed, cDef, module_dimension.BasisCoordinatesSpec.At(R, T, E, v)))
		expansion := s.Have(
			"v is the expansion in its basis coordinates",
			"module_sum(T.add,T.zero,J,λi:num. T.smul(c(i),e(i)))=v",
			By(tate, given, cDef, basisSetDef, jDef, module_dimension.IndexedBasisExpansion.At(R, T, n, e, v)))
		evaluated := s.Have(
			"the integer evaluation of x is that expansion at level k",
			"π(x)=module_sum(T.add,T.zero,J,λi:num. T.smul(c(i),e(i)))(k)",
			Derive(func(s *Argument) {
				s.Do(πDef.Rw(), latticeDef.Rw(), rDef.Rw(), tDef.Rw(), uDef.Rw(), jDef.Rw(), mDef.Rw())
				residues := s.Have(
					"the coordinates are adic integers reducing to the entries of x",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < n",
						},
						Conclusion: "c(i) ∈ adic_integer_ring(l).carrier ∧ c(i, k) = rem(x(i), int_pow(int_of_num(l), k))",
					},
					By(given, coefficients, cDef))
				s.Show(
					"evaluate the finite expansion at its residues",
					By(given, residues, At(residueEvaluation, G, l, k, n, e, c, x)))
			}))
		s.Show(
			"the integer evaluation of x is the value of v at level k",
			By(evaluated, expansion, πDef, uDef))
	})
}

func tateResidueEvaluation(ctx *Script, evalSum *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). " +
			"∀l k n:num. " +
			"∀e:(num → num → A). " +
			"∀a:(num → num → int). " +
			"∀x:(num → int).",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"indexed_module_basis(adic_integer_ring(l), tate_module(G, l), n, e)",
			"x ∈ free_module_record(int_ring, {i:num | i < n}).carrier",
			"∀i:num. " +
				"    i < n ⇒ a(i) ∈ adic_integer_ring(l).carrier ∧ a(i, k) = rem(x(i), int_pow(int_of_num(l), k))",
		},
		Conclusion: "free_lift(int_ring.zero, " +
			"    group_integer_module(G).add, " +
			"    group_integer_module(G).zero, " +
			"    group_integer_module(G).smul, " +
			"    λi:num. e(i, k))(x) = " +
			"module_sum(tate_module(G, l).add, " +
			"    tate_module(G, l).zero, " +
			"    {i:num | i < n}, " +
			"    λi:num. tate_module(G, l).smul(a(i), e(i)))(k)",
	}, func(
		s *Argument,
		G *Expr[GroupOps[A]],
		l, k, n *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		a *Arrow2[Nat, Nat, Int],
		x *Arrow[Nat, Int],
		given Fact,
	) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		U, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		J, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		_, vDef := s.LetAs[module_record.ModuleOps[Int, Fun[Nat, Int]]](
			"V", "free_module_record(int_ring,J)")
		_, πDef := s.LetAs[Fun[Fun[Nat, Int], A]](
			"π", "free_lift(int_ring.zero,U.add,U.zero,U.smul,λi:num. e(i,k))")
		m, mDef := s.LetAs[Int]("m", "int_pow(int_of_num(l),k)")
		integers := s.Have(
			"the abelian group is an integer module",
			"module_on(int_ring,U)",
			By(Normalized, given, uDef, GroupIntegerModuleOn.At(G)))
		fields := s.Have(
			"the integer module has the group carrier and identity",
			"U.carrier=G.carrier ∧ U.zero=G.one",
			By(Normalized, uDef, GroupIntegerModuleDef, module_record.ModCarrierDef, module_record.ModZeroDef))
		entries := s.Have(
			"the basis vectors and coefficients belong to their carriers",
			"∀i:num. i∈J ⇒ e(i)∈T.carrier ∧ a(i)∈R.carrier",
			BySets(given, jDef, At(linear_independence.IndexedBasisInCarrier, R, T, n, e)))
		torsion := s.Have(
			"basis evaluations are torsion points in the group",
			"∀i:num. i∈J ⇒ e(i,k)∈U.carrier ∧ e(i,k)∈group_torsion(G,l^k)",
			By(
				Normalized,
				given,
				tDef,
				fields,
				entries,
				abelian_group.GroupOn.At(G),
				At(divisibleCoordinates, G, l)))
		annihilated := s.Have(
			"the modulus annihilates each basis evaluation",
			"∀i:num. i∈J ⇒ U.smul(m,e(i,k))=U.zero",
			Derive(func(s *Argument) {
				powers := s.Have(
					"the level power of each evaluation is the identity",
					"∀i:num. i∈J ⇒ monoid_pow(G.mul,G.one,e(i,k),l^k)=G.one",
					BySets(torsion, abelian_torsion.GroupTorsionDef.At(G, s.TermAs[Nat]("l^k"))))
				natural := s.Have(
					"natural scalar multiplication is group powering",
					"∀x:A. group_integer_module(G).smul(int_of_num(l^k),x)=monoid_pow(G.mul,G.one,x,l^k)",
					Derive(func(s *Argument) {
						s.Do(Simp(Fwd(GroupIntegerModuleDef), Fwd(module_record.ModSmulDef)))
						s.Show(
							"natural scalar multiplication is group powering",
							By(
								Normalized,
								int_embed.EmbedNonneg.At(s.TermAs[Nat]("l^k")),
								int_embed.OfNumRetract.At(s.TermAs[Nat]("l^k"))))
					}))
				s.Show(
					"the modulus annihilates each basis evaluation",
					By(Normalized, natural, uDef, mDef, fields, powers, int_pow.OfNumPow.At(l, k)))
			}))
		action := s.Have(
			"congruent coefficients act identically on the layer",
			"∀i:num. i∈J ⇒ U.smul(x(i),e(i,k))=U.smul(a(i,k),e(i,k))",
			Derive(func(s *Argument) {
				s.FixAs[Nat]("i")
				member := s.Assume()
				inside := s.Have(
					"the index lies below the rank",
					"i<n",
					BySets(member, jDef))
				s.Show(
					"congruent coefficients act identically on the layer",
					By(
						Normalized,
						inside,
						member,
						given,
						integers,
						annihilated,
						torsion,
						adic_integers.IntegerModuleRemainderAction.At(U, s.TermAs[Int]("x(i)"), m, s.TermAs[A]("e(i,k)"))))
			}))
		finite := s.Have(
			"the index segment is finite",
			"finite(J)",
			By(jDef, num_segment.FiniteBelowStrict.At(n)))
		supported := s.Have(
			"the integer vector is supported in the segment",
			"fun_support(int_ring.zero,x)⊆J",
			By(
				Normalized,
				given,
				vDef,
				free_module.FreeModuleRecordDef,
				module_record.ModCarrierDef,
				function_module.FiniteSuppMember))
		evaluation := s.Have(
			"the free lift is the sum of the integer coefficients times the basis evaluations",
			"π(x)=module_sum(U.add,U.zero,J,λi:num. U.smul(x(i),e(i,k)))",
			By(
				πDef,
				integers,
				finite,
				supported,
				torsion,
				free_module.FreeLiftOver.At(
					s.TermAs[module_record.RingOps[Int]]("int_ring"), U, J, s.TermAs[Fun[Nat, A]]("λi:num. e(i,k)"), x),
				int_real_lift.IntegerRingCarrierUniversal))
		congruent := s.Have(
			"congruent coefficients give equal sums",
			"module_sum(U.add,U.zero,J,λi:num. U.smul(x(i),e(i,k)))=module_sum( "+
				"    U.add,U.zero,J,λi:num. U.smul(a(i,k),e(i,k)))",
			By(
				action,
				finite_sum.ModuleSumCongruence.At(
					s.TermAs[Op[A]]("U.add"),
					s.TermAs[A]("U.zero"),
					J,
					s.TermAs[Fun[Nat, A]]("λi:num. U.smul(x(i),e(i,k))"),
					s.TermAs[Fun[Nat, A]]("λi:num. U.smul(a(i,k),e(i,k))"))))
		coordinate := s.Have(
			"the sum of the residue actions evaluates the Tate expansion",
			"module_sum(T.add,T.zero,J,λi:num. T.smul(a(i),e(i)))(k)=module_sum( "+
				"    U.add,U.zero,J,λi:num. U.smul(a(i,k),e(i,k)))",
			Derive(func(s *Argument) {
				s.Do(rDef.Rw())
				s.Do(tDef.Rw())
				s.Do(uDef.Rw())
				s.Do(jDef.Rw())
				s.Show(
					"the sum of the residue actions evaluates the Tate expansion",
					By(given, At(evalSum, G, l, k, n, e, a)))
			}))
		s.Show(
			"the two coefficient expansions have the same value at level k",
			By(evaluation, congruent, coordinate))
	})
}

func tateSumEvaluation(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k n:num. ∀e:(num → num → A). ∀a:(num → num → int).",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"indexed_module_basis(adic_integer_ring(l), tate_module(G, l), n, e)",
			"∀i:num. i < n ⇒ a(i) ∈ adic_integer_ring(l).carrier",
		},
		Conclusion: "module_sum(tate_module(G, l).add, " +
			"    tate_module(G, l).zero, " +
			"    {i:num | i < n}, " +
			"    λi:num. tate_module(G, l).smul(a(i), e(i)))(k) = " +
			"module_sum(group_integer_module(G).add, " +
			"    group_integer_module(G).zero, " +
			"    {i:num | i < n}, " +
			"    λi:num. group_integer_module(G).smul(a(i, k), e(i, k)))",
	}, func(
		s *Argument,
		G *Expr[GroupOps[A]],
		l, k, n *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		a *Arrow2[Nat, Nat, Int],
		given Fact,
	) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		_, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		J, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
		tate := s.Have(
			"the Tate module is a module over the adic integers",
			"module_on(R,T)",
			By(given, positive, tDef, rDef, TateModuleOn.At[A, A](G, l)))
		finite := s.Have(
			"the index segment is finite",
			"finite(J)",
			By(jDef, num_segment.FiniteBelowStrict.At(n)))
		entries := s.Have(
			"all basis vectors and coefficients lie in their carriers",
			"∀i:num. i∈J ⇒ e(i)∈T.carrier ∧ a(i)∈R.carrier",
			BySets(given, jDef, At(linear_independence.IndexedBasisInCarrier, R, T, n, e)))
		products := s.Have(
			"the scalar products belong to the Tate module",
			"∀i:num. i∈J ⇒ T.smul(a(i),e(i))∈T.carrier",
			By(tate, entries, At(module.SmulIn, R, T)))
		monoid := s.Have(
			"addition on the Tate module is a commutative monoid",
			"comm_monoid_on(T.carrier,T.add,T.zero)",
			By(tate, module.AddMonoidOn.At(R, T)))
		additive := s.Have(
			"evaluation preserves addition and zero",
			"∀u v:(num→A). T.add(u,v,k)=U.add(u(k),v(k)) ∧ T.zero(k)=U.zero",
			tDef.Rw(),
			uDef.Rw(),
			Simp(
				Fwd(TateModuleCoordinates),
				Fwd(GroupIntegerModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModZeroDef)),
			Basic())
		scalar := s.Have(
			"scalar multiplication evaluates coordinatewise",
			"∀b:(num→int). ∀t:(num→A). T.smul(b,t,k)=U.smul(b(k),t(k))",
			tDef.Rw(),
			uDef.Rw(),
			Simp(Fwd(TateModuleCoordinates)),
			Basic())
		evaluation := s.Have(
			"evaluation commutes with the finite sum",
			"module_sum(T.add,T.zero,J,λi:num. T.smul(a(i),e(i)))(k)=module_sum( "+
				"    U.add,U.zero,J,λi:num. T.smul(a(i),e(i),k))",
			By(
				monoid,
				additive,
				finite,
				products,
				finite_sum.ModuleSumMonoidHomomorphism.At(
					s.TermAs[Set[Fun[Nat, A]]]("T.carrier"),
					s.TermAs[Op[Fun[Nat, A]]]("T.add"),
					s.TermAs[Fun[Nat, A]]("T.zero"),
					s.TermAs[Op[A]]("U.add"),
					s.TermAs[A]("U.zero"),
					s.TermAs[Fun[Fun[Nat, A], A]]("λu:(num→A). u(k)"),
					J,
					s.TermAs[Fun[Nat, Fun[Nat, A]]]("λi:num. T.smul(a(i),e(i))"))))
		s.Show(
			"evaluation distributes over the Tate basis expansion",
			By(
				evaluation,
				scalar,
				finite_sum.ModuleSumCongruence.At(
					s.TermAs[Op[A]]("U.add"),
					s.TermAs[A]("U.zero"),
					J,
					s.TermAs[Fun[Nat, A]]("λi:num. T.smul(a(i),e(i),k)"),
					s.TermAs[Fun[Nat, A]]("λi:num. U.smul(a(i,k),e(i,k))"))))
	})
}

func tateEvaluationLinear(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k n:num. ∀e:(num → num → A).",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"indexed_module_basis(adic_integer_ring(l), tate_module(G, l), n, e)",
		},
		Conclusion: "module_homomorphism(int_ring, " +
			"    free_module_record(int_ring, {i:num | i < n}), " +
			"    group_integer_module(G), " +
			"    free_lift(int_ring.zero, " +
			"        group_integer_module(G).add, " +
			"        group_integer_module(G).zero, " +
			"        group_integer_module(G).smul, " +
			"        λi:num. e(i, k)))",
	}, func(s *Argument, G *Expr[GroupOps[A]], l, k, n *Expr[Nat], e *Arrow2[Nat, Nat, A], given Fact) {
		R, _ := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		U, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		J, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		integers := s.Have(
			"the abelian group is an integer module",
			"module_on(int_ring,U)",
			By(Normalized, given, uDef, GroupIntegerModuleOn.At(G)))
		basis := s.Have(
			"the basis vectors belong to the Tate module",
			"∀i:num. i∈J ⇒ e(i)∈T.carrier",
			BySets(given, jDef, At(linear_independence.IndexedBasisInCarrier, R, T, n, e)))
		values := s.Have(
			"their evaluations lie in the group",
			"∀i:num. i∈J ⇒ e(i,k)∈G.carrier",
			By(Normalized, given, basis, tDef, abelian_group.GroupOn.At(G), At(divisibleCoordinates, G, l)))
		carrier := s.Have(
			"the integer module has the group carrier",
			"U.carrier=G.carrier",
			By(Normalized, uDef, GroupIntegerModuleDef, module_record.ModCarrierDef))
		s.Show(
			"the free lift of evaluation is integer linear",
			By(
				integers,
				values,
				carrier,
				free_module.FreeLiftHom.At(
					s.TermAs[module_record.RingOps[Int]]("int_ring"), U, J, s.TermAs[Fun[Nat, A]]("λi:num. e(i,k)"))))
	})
}

func groupEndomorphismIntegerLinear(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀ψ:(A → A).",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"group_homomorphism(G, G, ψ)",
		},
		Conclusion: "module_homomorphism(int_ring, group_integer_module(G), group_integer_module(G), ψ)",
	}, func(s *Argument, G *Expr[GroupOps[A]], ψ *Arrow[A, A], given Fact) {
		U, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		integers := s.Have(
			"the abelian group is an integer module",
			"module_on(int_ring,U)",
			By(Normalized, given, uDef, GroupIntegerModuleOn.At(G)))
		fields := s.Have(
			"the module carrier and addition are the group carrier and product",
			"U.carrier=G.carrier ∧ U.add=G.mul",
			By(Normalized, uDef, GroupIntegerModuleDef, module_record.ModCarrierDef, module_record.ModAddDef))
		maps := s.Have(
			"the endomorphism preserves the carrier",
			"∀x:A. x∈U.carrier ⇒ ψ(x)∈U.carrier",
			By(Normalized, given, fields, At(group_homomorphism.MapIn, G, G, ψ)))
		additive := s.Have(
			"the endomorphism preserves addition",
			"∀x y:A. x∈U.carrier ∧ y∈U.carrier ⇒ ψ(U.add(x,y))=U.add(ψ(x),ψ(y))",
			By(given, fields, At(group_homomorphism.MapMul, G, G, ψ)))
		linear := s.Have(
			"the endomorphism commutes with integer multiples",
			"∀z:int. ∀x:A. x∈U.carrier ⇒ ψ(U.smul(z,x))=U.smul(z,ψ(x))",
			Derive(func(s *Argument) {
				s.FixAs[Int]("z")
				x := s.FixAs[A]("x")
				member := s.Assume()
				powers := s.Have(
					"the endomorphism preserves all natural powers",
					"∀n:num. "+
						"    monoid_pow(G.mul,G.one,x,n)∈G.carrier ∧ "+
						"    ψ(monoid_pow(G.mul,G.one,x,n))=monoid_pow(G.mul,G.one,ψ(x),n)",
					By(
						given,
						member,
						fields,
						At(group_homomorphism.MapPow, G, G, ψ, x),
						At(group.PowIn, G, x),
						abelian_group.GroupOn.At(G)))
				inverses := s.Have(
					"the endomorphism preserves inverses of powers",
					"∀n:num. ψ(G.inv(monoid_pow(G.mul,G.one,x,n)))=G.inv(monoid_pow(G.mul,G.one,ψ(x),n))",
					By(given, powers, At(group_homomorphism.MapInv, G, G, ψ)))
				s.Do(uDef.Rw())
				s.Do(Simp(Fwd(GroupIntegerModuleDef), Fwd(module_record.ModSmulDef)))
				s.Do(CondRewrite())
				s.Show(
					"the endomorphism commutes with integer multiples",
					By(powers, inverses))
			}))
		s.Show(
			"the endomorphism respects the integer module operations",
			By(
				integers,
				additive,
				maps,
				linear,
				module_homomorphism.ModuleHomomorphismDef.At(
					s.TermAs[module_record.RingOps[Int]]("int_ring"), U, U, ψ)))
	})
}

func integerVectorMembership(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀w:(num → int).",
		Conclusion: "w ∈ free_module_record(int_ring, {i:num | i < n}).carrier ⇔ ∀i:num. n ≤ i ⇒ w(i) = &0",
	}, func(s *Argument, n *Expr[Nat], w *Arrow[Nat, Int]) {
		s.Show(
			"an integer vector is supported below the rank precisely when its tail vanishes",
			BySets(
				matrix.CoordinateVectorMember.At(s.TermAs[module_record.RingOps[Int]]("int_ring"), n, w),
				int_real_lift.IntRingDef))
	})
}

func nonsingularAdicMatrixLift(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀l k n:num. ∀A:(num → num → num → int).",
		Hypotheses: []string{
			"nat_prime(l)",
			"matrix_over(adic_integer_ring(l), n, A)",
		},
		Conclusion: "∃B:(num → num → int). " +
			"    matrix_over(int_ring, n, B) ∧ " +
			"    determinant(int_ring, n, B) ≠ &0 ∧ " +
			"    (∀i j:num. A(i, j, k) = rem(B(i, j), int_pow(int_of_num(l), k))) ∧ " +
			"    determinant(adic_integer_ring(l), n, A, k) = " +
			"    rem(determinant(int_ring, n, B), int_pow(int_of_num(l), k))",
	}, func(s *Argument, l, k, n *Expr[Nat], A *Arrow2[Nat, Nat, Fun[Nat, Int]], given Fact) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		m, mDef := s.LetAs[Int]("m", "int_pow(int_of_num(l),k)")
		P, pDef := s.LetAs[Fun2[Nat, Nat, Int]]("P", "λi:num. λj:num. A(i,j,k)")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
		ring := s.Have(
			"the adic integers form a commutative ring",
			"comm_ring_on(R)",
			By(Normalized, positive, rDef, adic_integers.AdicIntegerCommRing.At(l)))
		power := s.Have(
			"the prime power is positive",
			"0<l^k",
			ByArith(positive, nat_arith.PowEqZero.At(l, k)))
		modulus := s.Have(
			"the integer modulus is positive",
			"&0<m",
			ByArith(
				power,
				mDef,
				int_pow.OfNumPow.At(l, k),
				int_embed.OfNumLt.At(s.TermAs[Nat]("0"), s.TermAs[Nat]("l^k"))))
		zero := s.Have(
			"the zero entry evaluates to zero",
			"R.zero(k)=&0",
			By(
				Normalized,
				rDef,
				adic_integers.AdicIntegerCoordinates.At(
					l, k, s.TermAs[Fun[Nat, Int]]("R.zero"), s.TermAs[Fun[Nat, Int]]("R.zero"))))
		entries := s.Have(
			"entries are adic integers and vanish outside the matrix",
			"(∀i j:num. A(i,j)∈R.carrier) ∧ (∀i j:num. n≤i ∨ n≤j ⇒ A(i,j)=R.zero)",
			By(given, ring, matrix.MatrixOverEntries.At(R, n, A)))
		outside := s.Have(
			"the residue matrix has zero entries outside the block",
			"∀i j:num. n≤i ∨ n≤j ⇒ P(i,j)= &0",
			By(pDef, zero, entries))
		over := s.Have(
			"the residue matrix is an integer matrix",
			"matrix_over(int_ring,n,P)",
			BySets(
				outside,
				int_real_lift.CommRingOn,
				matrix.MatrixOverEntries.At(s.TermAs[module_record.RingOps[Int]]("int_ring"), n, P)))
		B, lift := s.ObtainAs[Fun2[Nat, Nat, Int]](
			"the residue matrix has a congruent nonsingular lift",
			"∃B:(num→num→int). "+
				"    matrix_over(int_ring,n,B) ∧ "+
				"    determinant(int_ring,n,B)≠&0 ∧ "+
				"    (∀i j:num. ∃z:int. B(i,j)=P(i,j)+m*z)",
			By(modulus, over, At(determinant.IntegerMatrixNonsingularLift, n, m, P)),
			Named("B"))
		bounds := s.Have(
			"the chosen residues lie between zero and the modulus",
			"∀i j:num. &0≤P(i,j) ∧ P(i,j)<m",
			By(Normalized, pDef, mDef, rDef, entries, At(adic_integers.AdicIntegerMembership, l)))
		residues := s.Have(
			"each chosen residue is its own remainder",
			"∀i j:num. rem(P(i,j),m)=P(i,j)",
			By(bounds, int_div_rem.RemOfSmall))
		lifted := s.Have(
			"the lift has the prescribed entrywise remainders",
			"∀i j:num. rem(B(i,j),m)=P(i,j)",
			By(residues, lift, int_div_rem.RemMulAddClauses))
		congruent := s.Have(
			"the adic matrix and the lift agree at level k",
			"∀i j:num. A(i,j,k)=rem(B(i,j),int_pow(int_of_num(l),k))",
			By(Normalized, pDef, mDef, lifted))
		s.Take(B)
		s.Show(
			"the lifted integer matrix realizes both residues",
			By(given, lift, congruent, rDef, mDef, lifted, At(AdicDeterminantResidue, l, k, n, A, B)))
	})
}

// AdicDeterminantResidue — The kth residue of an adic matrix determinant is the residue of the determinant of any entrywise integer lift.
var AdicDeterminantResidue = adicDeterminantResidueThm{family.Add(registry.ProofEntry{
	Name: "AdicDeterminantResidue", Key: "prop_3cb6c16da66519f8",
	Build: family.Theorem(Statement{
		Binders: "∀l k n:num. ∀A:(num→num→num→int). ∀B:(num→num→int).",
		Hypotheses: []string{
			"nat_prime(l)",
			"matrix_over(adic_integer_ring(l),n,A)",
			"matrix_over(int_ring,n,B)",
			"∀i j:num. A(i,j,k)=rem(B(i,j),int_pow(int_of_num(l),k))",
		},
		Conclusion: "determinant(adic_integer_ring(l),n,A,k)=rem(determinant(int_ring,n,B),int_pow( " +
			"        int_of_num(l),k))",
	}, func(
		s *Argument,
		l, k, n *Expr[Nat],
		A *Arrow2[Nat, Nat, Fun[Nat, Int]],
		B *Arrow2[Nat, Nat, Int],
		h Fact,
	) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		P, pDef := s.LetAs[Fun2[Nat, Nat, Fun[Nat, Int]]]("P", "λi:num. λj:num. integer_map(R,B(i,j))")
		c, cDef := s.LetAs[Fun[Nat, Int]]("c", "integer_map(R,int_pow(int_of_num(l),k))")
		Z := s.TermAs[module_record.RingOps[Int]]("int_ring")
		mu := s.TermAs[Fun[Int, Fun[Nat, Int]]]("integer_map(R)")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(h, nat_prime.PrimeAtLeastTwo.At(l)))
		hom := s.Have(
			"the integer map is a homomorphism into the adic ring",
			"integral_domain_on(R) ∧ ring_homomorphism(int_ring,R,integer_map(R))",
			By(Normalized, rDef, h, adic_integers.AdicIntegerRing.At(l)))
		ring := s.Have(
			"the target is a commutative ring",
			"comm_ring_on(R)",
			By(hom, ring_homomorphism.Target.At(Z, R, mu)))
		integers := s.Have(
			"the integer ring is commutative",
			"comm_ring_on(int_ring)",
			By(int_real_lift.CommRingOn))
		coefficient := s.Have(
			"the embedded modulus belongs to the target ring",
			"c∈R.carrier",
			By(
				Normalized,
				ring,
				cDef,
				characteristic_zero.IntegerMapInCarrier.At(R, s.TermAs[Int]("int_pow(int_of_num(l),k)"))))
		entries := s.Have(
			"the entries of the lifted matrix belong to the target ring",
			"∀i j:num. P(i,j)∈R.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Show(
					"the integer map lands in the target ring",
					By(Normalized, pDef, ring, characteristic_zero.IntegerMapInCarrier.At(R, b.TermAs[Int]("B(i,j)"))))
			}))
		outside := s.Have(
			"the integer matrix vanishes outside its square",
			"∀i j:num. n≤i ∨ n≤j ⇒ B(i,j)=0",
			By(h, integers, matrix.MatrixOverEntries.At(Z, n, B), int_real_lift.IntRingDef))
		zero := s.Have(
			"the integer map takes zero to zero",
			"integer_map(R,0)=R.zero",
			By(ring, characteristic_zero.IntegerMapHom.At(R)))
		extended := s.Have(
			"the mapped entries vanish outside the square",
			"∀i j:num. n≤i ∨ n≤j ⇒ P(i,j)=R.zero",
			By(zero, pDef, outside))
		mapped := s.Have(
			"the entrywise image is a matrix over the adic ring",
			"matrix_over(R,n,P)",
			By(extended, entries, ring, matrix.MatrixOverEntries.At(R, n, P)))
		over := s.Have(
			"the original matrix is over the same adic ring",
			"matrix_over(R,n,A)",
			By(h, rDef))
		original := s.Have(
			"the original entries belong to the ring",
			"∀i j:num. A(i,j)∈R.carrier",
			By(over, ring, matrix.MatrixOverEntries.At(R, n, A)))
		residue := s.Have(
			"integer images at k are ordinary remainders",
			"∀z:int. integer_map(R,z,k)=rem(z,int_pow(int_of_num(l),k))",
			By(Normalized, rDef, h, adic_integers.AdicIntegerRing.At(l)))
		agree := s.Have(
			"the two matrices agree at the kth coordinate",
			"∀i j:num. A(i,j,k)=P(i,j,k)",
			By(h, residue, pDef))
		congruent := s.Have(
			"each entry difference is an adic multiple of the modulus",
			"∀i j:num. ∃d:(num→int). d∈R.carrier ∧ A(i,j)=R.add(P(i,j),R.mul(c,d))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				aij := b.TermAs[Fun[Nat, Int]]("A(i,j)")
				pij := b.TermAs[Fun[Nat, Int]]("P(i,j)")
				ai := b.Have(
					"the original entry is an adic integer",
					"A(i,j)∈adic_integer_ring(l).carrier",
					By(Normalized, rDef, At(original, i, j)))
				pi := b.Have(
					"the lifted entry is an adic integer",
					"P(i,j)∈adic_integer_ring(l).carrier",
					By(Normalized, rDef, At(entries, i, j)))
				same := b.Have(
					"this pair of entries has the same residue",
					"A(i,j,k)=P(i,j,k)",
					By(At(agree, i, j)))
				b.Show(
					"shift the difference of the equal residues by k digits",
					cDef.Rw(),
					rDef.Rw(),
					By(positive, ai, pi, same, adic_integers.AdicResidueCongruence.At(l, k, aij, pij)))
			}))
		_, cong := s.ObtainAs[Fun[Nat, Int]](
			"the difference of the determinants is still divisible by the modulus",
			"∃w:(num→int). w∈R.carrier ∧ determinant(R,n,A)=R.add(determinant(R,n,P),R.mul(c,w))",
			By(ring, coefficient, congruent, mapped, over, determinant.DeterminantCongruent.At(R, n, c, A, P)))
		target := s.Have(
			"the determinant of the lifted matrix is an adic integer",
			"determinant(R,n,P)∈R.carrier",
			By(ring, mapped, determinant.DeterminantInCarrier.At(R, n, P)))
		equality := s.Have(
			"the two determinants have the same kth residue",
			"determinant(R,n,A,k)=determinant(R,n,P,k)",
			By(
				Normalized,
				positive,
				rDef,
				cDef,
				ring,
				over,
				target,
				cong,
				determinant.DeterminantInCarrier.At(R, n, A),
				adic_integers.AdicResidueCongruence.At(
					l,
					k,
					s.TermAs[Fun[Nat, Int]]("determinant(R,n,A)"),
					s.TermAs[Fun[Nat, Int]]("determinant(R,n,P)"))))
		commutes := s.Have(
			"the determinant of the lifted matrix is the image of the integer determinant",
			"determinant(R,n,P)=integer_map(R,determinant(int_ring,n,B))",
			By(Normalized, h, hom, pDef, determinant.DeterminantRingMap.At(Z, R, mu, n, B)))
		s.Show(
			"reduce the integer determinant in coordinate k",
			By(rDef, equality, commutes, At(residue, s.TermAs[Int]("determinant(int_ring,n,B)"))))
	}),
})}
