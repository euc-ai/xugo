// kernel_order_determinant.go — the order of the kernel of an endomorphism on the divisible part, read off
// the determinant of its matrix on the Tate module (KernelOrderDeterminant), top down: the route through
// one high torsion layer; the order of the kernel on that layer as the ℓ^k-torsion of the cokernel of an
// integer matrix lifting the Tate matrix; the presentation of the layer by integer vectors modulo ℓ^k; and
// the count of that torsion (IntegerMatrixQuotientTorsion).

package tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// KernelOrderDeterminant — In such a group an endomorphism with finite kernel on the divisible part has a kernel there of order ℓ^v, where the determinant of the induced map of the Tate module is ℓ^v times a unit.
var KernelOrderDeterminant = kernelOrderDeterminantThm{family.Add(registry.ProofEntry{
	Name: "KernelOrderDeterminant",
	Key:  "prop_ab876a105b8f699b",
	Build: family.Sections(Statement{
		Binders: "∀G:group_ops(A). ∀l:num. ∀ψ:(A → A). ∀s:num. ∀e:(num → num → A).",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"G.carrier ⊆ group_primary_part(G, l)",
			"finite(group_torsion(G, l))",
			"group_homomorphism(G, G, ψ)",
			"finite(group_kernel(G.one, group_divisible_part(G, l), ψ))",
			"indexed_module_basis(adic_integer_ring(l), tate_module(G, l), s, e)",
		},
		Conclusion: "∃v:num. ∃u w:(num → int). " +
			"    u ∈ adic_integer_ring(l).carrier ∧ " +
			"    w ∈ adic_integer_ring(l).carrier ∧ " +
			"    adic_integer_ring(l).mul(u, w) = adic_integer_ring(l).one ∧ " +
			"    determinant(adic_integer_ring(l), " +
			"        s, " +
			"        module_basis_matrix(adic_integer_ring(l), " +
			"            tate_module(G, l), " +
			"            s, " +
			"            e, " +
			"            tate_module_map(ψ))) = " +
			"    adic_integer_ring(l).mul(integer_map(adic_integer_ring(l), int_pow(&l, v)), u) ∧ " +
			"    card(group_kernel(G.one, group_divisible_part(G, l), ψ)) = l ^ v",
	}, func(ctx *Script, headline string) *GoalStackNode {
		evaluation := tateSumEvaluation(ctx)
		residues := tateResidueEvaluation(ctx, evaluation)
		vectors := integerVectorMembership(ctx)
		integerLinearity := groupEndomorphismIntegerLinear(ctx)
		linear := tateEvaluationLinear(ctx)
		expansion := integerVectorExpansion(ctx, residues)
		evaluationAtResidues := coordinateResidueEvaluation(ctx, residues)
		surjective := tateEvaluationImage(ctx, expansion, evaluationAtResidues, vectors)
		kernel := tateEvaluationKernel(ctx, expansion, residues)
		commutes := tateEvaluationCommutes(ctx, evaluationAtResidues, integerLinearity, linear)
		layer := tateLayerPresentation(
			ctx, linear, surjective, kernel, commutes)
		matrixOver := tateMatrixOver(ctx)
		count := tateLayerKernelOrder(ctx, nonsingularAdicMatrixLift(ctx), layer, matrixOver)
		return kernelOrderFromLayers(ctx, headline, count, matrixOver)
	}),
	Reading: "The determinant is that of the matrix in the given basis; over a commutative ring it " +
		"is the same in every basis of the same length. The kernel is taken on the divisible part, not " +
		"on G: a finite summand of G contributes kernel that the Tate module does not see. A unit is a " +
		"member with an inverse. At s = 0 the divisible part is trivial, the determinant is one and v = " +
		"0. The ℓ-power order cannot be dropped: on the rationals modulo the integers, multiplication " +
		"by a prime p other than ℓ has a unit determinant on the Tate module and a kernel of p members.",
})}

// kernelOrderFromLayers — the route of KernelOrderDeterminant. The kernel K of ψ on the divisible part is
// finite, so from some layer on it is the kernel of ψ on the ℓ^k-torsion of the divisible part; take k past that
// layer and with |K| < ℓ^k. Through the k-th coordinates of the Tate basis that divisible ℓ^k-torsion layer is
// ℤⁿ/ℓ^kℤⁿ, and ψ acts on it as a nonsingular integer matrix B lifting the matrix of ψ on the Tate module,
// whose determinant det B lifts the residue of the ℓ-adic determinant at k. The kernel of B modulo ℓ^k has the
// order of the ℓ^k-torsion of the cokernel ℤⁿ/Bℤⁿ, a finite abelian group of order |det B|; as |K| < ℓ^k, that
// ℓ^k-torsion is the whole ℓ-part of the cokernel, of order ℓ^v for v the ℓ-adic valuation of det B. So |K| =
// ℓ^v, the ℓ-adic determinant has valuation v, and it is ℓ^v times a unit.
func kernelOrderFromLayers(
	ctx *Script,
	headline string,
	count, matrixOver *GoalStackNode,
) *GoalStackNode {
	return ctx.Theorem(headline, func(
		b *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		ψ *Arrow[A, A],
		rank *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		R, rDef := b.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		_, tDef := b.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		matrix, aDef := b.LetAs[Fun2[Nat, Nat, Fun[Nat, Int]]](
			"A", "module_basis_matrix(R,T,s,e,tate_module_map(ψ))")
		a, detDef := b.LetAs[Fun[Nat, Int]]("a", "determinant(R,s,A)")
		D, dDef := b.LetAs[Set[A]]("D", "group_divisible_part(G,l)")
		_, kDef := b.LetAs[Set[A]]("K", "group_kernel(G.one,D,ψ)")
		two := b.Have(
			"the prime is at least two",
			"2≤l",
			By(given, At(nat_prime.PrimeAtLeastTwo, l)))
		positive := b.Have(
			"the prime is positive",
			"0<l",
			ByArith(two))
		over := b.Have(
			"the induced matrix has adic entries",
			"matrix_over(R,s,A)",
			By(Normalized, given, rDef, tDef, aDef, At(matrixOver, G, l, ψ, rank, e)))
		ring := b.Have(
			"the adic integers form a commutative ring",
			"comm_ring_on(R)",
			By(Normalized, positive, rDef, At(adic_integers.AdicIntegerCommRing, l)))
		member := b.Have(
			"the determinant is an ℓ-adic integer",
			"a∈adic_integer_ring(l).carrier",
			By(Normalized, detDef, over, ring, rDef, At(determinant.DeterminantInCarrier, R, rank, matrix)))
		inGroup := b.Have(
			"the divisible part lies in the group",
			"D ⊆ G.carrier",
			BySets(dDef, abelian_torsion.GroupDivisiblePartDef.At(G, l)))
		_, stable := b.ObtainAs[Nat](
			"a finite divisible-part kernel is captured by every sufficiently high torsion layer",
			"∃m:num. ∀j:num. m≤j ⇒ K=group_kernel(G.one,D ∩ group_torsion(G,l^j),ψ)",
			By(
				given,
				dDef,
				kDef,
				abelian_group.GroupOn.At(G),
				inGroup,
				abelian_torsion.FiniteKernelInTorsionLayer.At(G, l, D, ψ)),
			Named("m"))
		k, level := b.LetAs[Nat]("k", "m+card(K)+1")
		large := b.Have(
			"the level exceeds the order of the kernel and reaches stabilization",
			"m≤k ∧ card(K)<k",
			ByArith(level))
		bound := b.Have(
			"the order of the kernel is smaller than the level modulus",
			"card(K)<l^k",
			ByArith(two, large, nat_order.LessThanPowSelf.At(l, k)))
		fixed := b.Have(
			"the kernel on the divisible part equals the kernel on this layer",
			"K=group_kernel(G.one,D ∩ group_torsion(G,l^k),ψ)",
			By(large, stable))
		C, z, comparison := b.Obtain2As[GroupOps[Set[Fun[Nat, Int]]], Int](
			"the integral determinant computes an order and "+
				"agrees with the adic determinant at the chosen level",
			"∃C:group_ops(set(num→int)). ∃z:int. "+
				"    abelian_group_on(C) ∧ "+
				"    finite(C.carrier) ∧ "+
				"    int_of_num(card(C.carrier))=int_abs(z) ∧ "+
				"    a(k)=rem(z,int_pow(int_of_num(l),k)) ∧ "+
				"    card(K)=card(group_torsion(C,l^k))",
			By(given, fixed, dDef, rDef, tDef, aDef, detDef, At(count, G, l, k, rank, e, ψ)),
			Named("C", "z"))
		v, valuation := b.ObtainAs[Nat](
			"the order of the kernel is ℓ to the ℓ-adic valuation v of "+
				"the determinant: its residue vanishes at v, not at v + 1",
			"∃v:num. a(v)=&0 ∧ a(v+1)≠&0 ∧ card(K)=l^v",
			By(
				given,
				comparison,
				member,
				bound,
				At(AdicValuationFromTorsionOrder, C, l, k, b.TermAs[Nat]("card(K)"), a, z)),
			Named("v"))
		u, decomposition := b.ObtainAs[Fun[Nat, Int]](
			"at its ℓ-adic valuation the determinant is ℓ^v times a unit u",
			"∃u:(num→int). ring_unit(R,u) ∧ a=R.mul(integer_map(R,int_pow(int_of_num(l),v)),u)",
			rDef.Rw(),
			By(given, valuation, member, adic_integers.AdicValuationDecomposition.At(l, v, a)),
			Named("u"))
		b.Take(v)
		b.Show(
			"the same exponent gives the order of the kernel and the "+
				"prime-power factor of the determinant, whose unit u has an inverse",
			By(decomposition, valuation, ring_ideal.RingUnitDef.At(R, u)))
	})
}

func tateLayerKernelOrder(ctx *Script, lift, layer, matrixOver *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k n:num. ∀e:(num→num→A). ∀ψ:(A→A).",
		Abbrev: Abbrev{
			{Name: "Tate layer", Text: "group_divisible_part(G,l) ∩ group_torsion(G,l^k)"},
			{Name: "Tate matrix", Text: "module_basis_matrix( " +
				"    adic_integer_ring(l),tate_module(G,l),n,e,tate_module_map(ψ))"},
		},
		Hypotheses: []string{
			"nat_prime(l) ∧ " +
				"abelian_group_on(G) ∧ " +
				"indexed_module_basis(adic_integer_ring(l),tate_module(G,l),n,e) ∧ " +
				"finite(group_torsion(G,l)) ∧ " +
				"group_homomorphism(G,G,ψ)",
		},
		Conclusion: "∃C:group_ops(set(num→int)). ∃z:int. " +
			"    abelian_group_on(C) ∧ " +
			"    finite(C.carrier) ∧ " +
			"    int_of_num(card(C.carrier))=int_abs(z) ∧ " +
			"    determinant(adic_integer_ring(l),n,«Tate matrix»,k)=rem(z,int_pow(int_of_num(l),k)) ∧ " +
			"    card(group_kernel(G.one,«Tate layer»,ψ))=card(group_torsion(C,l^k))",
	}, func(
		s *Argument,
		G *Expr[GroupOps[A]],
		l, k, n *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		ψ *Arrow[A, A],
		given Fact,
	) {
		_, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		_, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		_, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		_, jDef := s.LetAs[Set[Nat]]("J", "{i:num|i<n}")
		V, vDef := s.LetAs[module_record.ModuleOps[Int, Fun[Nat, Int]]](
			"V", "free_module_record(int_ring,J)")
		π, evalDef := s.LetAs[Fun[Fun[Nat, Int], A]](
			"π", "free_lift(int_ring.zero,U.add,U.zero,U.smul,λi:num. e(i,k))")
		_, dDef := s.LetAs[Set[A]]("D", "group_divisible_part(G,l) ∩ group_torsion(G,l^k)")
		H, hDef := s.LetAs[GroupOps[A]]("H", "restrict_group(G,D)")
		matrixA, aDef := s.LetAs[Fun2[Nat, Nat, Fun[Nat, Int]]](
			"A", "module_basis_matrix(R,T,n,e,tate_module_map(ψ))")
		matrix := s.Have(
			"the coordinate matrix has adic entries",
			"matrix_over(R,n,A)",
			By(Normalized, given, rDef, tDef, aDef, At(matrixOver, G, l, ψ, n, e)))
		B, congruence := s.ObtainAs[Fun2[Nat, Nat, Int]](
			"a nonsingular integral lift realizes the residues of both the matrix and its determinant",
			"∃B:(num→num→int). "+
				"    matrix_over(int_ring,n,B) ∧ "+
				"    determinant(int_ring,n,B)≠&0 ∧ "+
				"    (∀i j:num. A(i,j,k)=rem(B(i,j),int_pow(int_of_num(l),k))) ∧ "+
				"    determinant(R,n,A,k)=rem(determinant(int_ring,n,B),int_pow(int_of_num(l),k))",
			By(given, rDef, matrix, At(lift, l, k, n, matrixA)),
			Named("B"))
		F, fDef := s.LetAs[Fun[Fun[Nat, Int], Fun[Nat, Int]]](
			"F",
			"λx:(num→int). λi:num. module_sum(int_ring.add,int_ring.zero,J,λj:num. int_ring.mul(B(i,j),x(j)))")
		presentation := s.Have(
			"the finite Tate layer is the lattice modulo the "+
				"prime power, with endomorphism induced by its lift",
			"group_homomorphism(module_additive_group(V),H,π) ∧ "+
				"image(π,V.carrier)=H.carrier ∧ "+
				"group_kernel(H.one,V.carrier,π)=image(λx:(num→int). V.smul(int_of_num(l^k),x),V.carrier) ∧ "+
				"group_homomorphism(H,H,ψ) ∧ "+
				"(∀x:(num→int). x∈V.carrier ⇒ ψ(π(x))=π(F(x))) ∧ "+
				"finite(H.carrier) ∧ "+
				"H.one=G.one ∧ "+
				"H.carrier=D",
			Derive(func(d *Argument) {
				d.Do(
					evalDef.Rw(),
					fDef.Rw(),
					vDef.Rw(),
					hDef.Rw(),
					dDef.Rw(),
					aDef.Rw(),
					uDef.Rw(),
					tDef.Rw(),
					rDef.Rw(),
					jDef.Rw())
				d.Show(
					"the integer presentation of the Tate layer applies to the lifted matrix",
					By(given, congruence, At(layer, G, l, k, n, e, ψ, B)))
			}))
		C, order := s.ObtainAs[GroupOps[Set[Fun[Nat, Int]]]](
			"the lattice cokernel has order equal to the absolute "+
				"determinant and its torsion counts the layer kernel",
			"∃C:group_ops(set(num→int)). "+
				"    abelian_group_on(C) ∧ "+
				"    finite(C.carrier) ∧ "+
				"    int_of_num(card(C.carrier))=int_abs(determinant(int_ring,n,B)) ∧ "+
				"    card(group_kernel(H.one,H.carrier,ψ))=card(group_torsion(C,l^k))",
			Derive(func(d *Argument) {
				lattice := d.Have(
					"the lattice is the free module on the first n indices",
					"V=free_module_record(int_ring,{i:num|i<n})",
					By(vDef, jDef))
				matrixAction := d.Have(
					"the map on the lattice is multiplication by the integral matrix",
					"F=(λw:(num→int). λr:num. "+
						"        module_sum(int_ring.add,int_ring.zero,{j:num|j<n},λj:num. int_ring.mul(B(r,j),w(j))))",
					By(fDef, jDef))
				d.Show(
					"the integral matrix quotient counts the kernel on the finite layer",
					By(
						lattice,
						matrixAction,
						congruence,
						presentation,
						At(IntegerMatrixQuotientTorsion, n, d.TermAs[Nat]("l^k"), B, V, F, H, π, ψ)))
			}),
			Named("C"))
		s.Take(C)
		s.Take(s.TermAs[Int]("determinant(int_ring,n,B)"))
		s.Show(
			"the determinant residue and the finite kernel are read from the same integral cokernel",
			By(Normalized, presentation, order, congruence))
	})
}

// tateMatrixOver — the matrix of the map an endomorphism induces on a free Tate module, in a basis of it, has
// ℓ-adic entries: the induced map is linear, so it carries the basis into the module, and the matrix is the
// change to the images of the basis.
func tateMatrixOver(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l:num. ∀ψ:(A → A). ∀n:num. ∀e:(num → num → A).",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"group_homomorphism(G, G, ψ)",
			"indexed_module_basis(adic_integer_ring(l), tate_module(G, l), n, e)",
		},
		Conclusion: "matrix_over(adic_integer_ring(l), " +
			"    n, " +
			"    module_basis_matrix(adic_integer_ring(l), tate_module(G, l), n, e, tate_module_map(ψ)))",
	}, func(
		s *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		ψ *Arrow[A, A],
		n *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		R, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		T, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		induced := s.TermAs[Fun[Fun[Nat, A], Fun[Nat, A]]]("tate_module_map(ψ)")
		positive := s.Have(
			"the prime is positive",
			"0<l",
			ByArith(given, nat_prime.PrimeAtLeastTwo.At(l)))
		linear := s.Have(
			"ψ induces a linear map of the Tate module",
			"module_on(R,T) ∧ module_homomorphism(R,T,T,tate_module_map(ψ))",
			By(given, positive, rDef, tDef, At(TateModuleOn, G, l)))
		columns := s.Have(
			"the images of the basis vectors belong to the Tate module",
			"∀j:num. j<n ⇒ tate_module_map(ψ,e(j))∈T.carrier",
			By(
				given,
				linear,
				At(linear_independence.IndexedBasisInCarrier, R, T, n, e),
				At(module_homomorphism.HomIn, R, T, T, induced)))
		s.Show(
			"the matrix is the change to the images of the basis",
			By(
				given,
				linear,
				columns,
				At(linear_determinant.ModuleBasisMatrixAsChange, R, T, n, e, induced),
				At(
					linear_determinant.BasisChangeMatrixOver,
					R,
					T,
					n,
					e,
					s.TermAs[Fun[Nat, Fun[Nat, A]]]("λj:num. tate_module_map(ψ,e(j))"))))
	})
}

func tateLayerPresentation(
	ctx *Script,
	evaluation, imageOfEvaluation, kernelOfEvaluation, action *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l k n:num. ∀e:(num→num→A). ∀ψ:(A→A). ∀B:(num→num→int).",
		Abbrev: Abbrev{
			{Name: "indices of e", Text: "{i:num | i<n}"},
			{Name: "integer vectors", Text: "free_module_record(int_ring,«indices of e»)"},
			{Name: "Tate layer", Text: "group_divisible_part(G,l) ∩ group_torsion(G,l^k)"},
			{Name: "layer group", Text: "restrict_group(G,«Tate layer»)"},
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
			"nat_prime(l) ∧ " +
				"abelian_group_on(G) ∧ " +
				"indexed_module_basis(adic_integer_ring(l),tate_module(G,l),n,e) ∧ " +
				"finite(group_torsion(G,l)) ∧ " +
				"group_homomorphism(G,G,ψ) ∧ " +
				"matrix_over(int_ring,n,B) ∧ " +
				"(∀i j:num. «Tate matrix»(i,j,k)=rem(B(i,j),int_pow(int_of_num(l),k)))",
		},
		Conclusion: "group_homomorphism( " +
			"    module_additive_group(«integer vectors»),«layer group»,«integer evaluation») ∧ " +
			"image(«integer evaluation»,«integer vectors».carrier)=«layer group».carrier ∧ " +
			"group_kernel(«layer group».one,«integer vectors».carrier,«integer evaluation»)=image( " +
			"    λx:(num→int). «integer vectors».smul(int_of_num(l^k),x),«integer vectors».carrier) ∧ " +
			"group_homomorphism(«layer group»,«layer group»,ψ) ∧ " +
			"(∀x:(num→int). " +
			"    x∈«integer vectors».carrier ⇒ " +
			"    ψ(«integer evaluation»(x))=«integer evaluation»(«integer column map»(x))) ∧ " +
			"finite(«layer group».carrier) ∧ " +
			"«layer group».one=G.one ∧ " +
			"«layer group».carrier=«Tate layer»",
	}, func(
		s *Argument,
		G *Expr[GroupOps[A]],
		l, k, n *Expr[Nat],
		e *Arrow2[Nat, Nat, A],
		ψ *Arrow[A, A],
		B *Arrow2[Nat, Nat, Int],
		given Fact,
	) {
		integers := s.TermAs[module_record.RingOps[Int]]("int_ring")
		_, rDef := s.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		_, tDef := s.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("T", "tate_module(G,l)")
		U, uDef := s.LetAs[module_record.ModuleOps[Int, A]]("U", "group_integer_module(G)")
		_, jDef := s.LetAs[Set[Nat]]("J", "{i:num | i<n}")
		V, vDef := s.LetAs[module_record.ModuleOps[Int, Fun[Nat, Int]]](
			"V", "free_module_record(int_ring,J)")
		π, evaluationDef := s.LetAs[Fun[Fun[Nat, Int], A]](
			"π", "free_lift(int_ring.zero,U.add,U.zero,U.smul,λi:num. e(i,k))")
		F, fDef := s.LetAs[Fun[Fun[Nat, Int], Fun[Nat, Int]]](
			"F",
			"λx:(num→int). λi:num. module_sum(int_ring.add,int_ring.zero,J,λj:num. int_ring.mul(B(i,j),x(j)))")
		D, dDef := s.LetAs[Set[A]]("D", "group_divisible_part(G,l) ∩ group_torsion(G,l^k)")
		H, layerDef := s.LetAs[GroupOps[A]]("H", "restrict_group(G,D)")
		L, latticeDef := s.LetAs[GroupOps[Fun[Nat, Int]]]("L", "module_additive_group(V)")
		linear := s.Have(
			"evaluation of the integer basis is linear",
			"module_homomorphism(int_ring,V,U,π)",
			Derive(func(s *Argument) {
				s.Do(evaluationDef.Rw())
				s.Do(vDef.Rw())
				s.Do(uDef.Rw())
				s.Do(jDef.Rw())
				s.Do(rDef.Rw())
				s.Do(tDef.Rw())
				s.Show(
					"evaluation of the integer basis is linear",
					By(given, At(evaluation, G, l, k, n, e)))
			}))
		image := s.Have(
			"the basis evaluations span the divisible torsion layer",
			"image(π,V.carrier)=D",
			Derive(func(s *Argument) {
				s.Do(evaluationDef.Rw())
				s.Do(vDef.Rw())
				s.Do(uDef.Rw())
				s.Do(jDef.Rw())
				s.Do(dDef.Rw())
				s.Do(rDef.Rw())
				s.Do(tDef.Rw())
				s.Show(
					"the basis evaluations span the divisible torsion layer",
					By(given, At(imageOfEvaluation, G, l, k, n, e)))
			}))
		commutes := s.Have(
			"evaluation intertwines the integer matrix with the endomorphism",
			"∀x:(num→int). x∈V.carrier ⇒ ψ(π(x))=π(F(x))",
			Derive(func(s *Argument) {
				s.Do(evaluationDef.Rw())
				s.Do(vDef.Rw())
				s.Do(fDef.Rw())
				s.Do(uDef.Rw())
				s.Do(jDef.Rw())
				s.Do(rDef.Rw())
				s.Do(tDef.Rw())
				s.Show(
					"evaluation intertwines the integer matrix with the endomorphism",
					By(given, At(action, G, l, k, n, e, ψ, B)))
			}))
		latticeFields := s.Have(
			"the lattice group uses the addition of the free module",
			"L.carrier=V.carrier ∧ L.mul=V.add",
			By(Normalized, latticeDef, At(module_record.ModuleAdditiveGroupFields, V)))
		groupFields := s.Have(
			"the integer module uses the underlying group multiplication",
			"U.carrier=G.carrier ∧ U.add=G.mul",
			By(Normalized, uDef, GroupIntegerModuleDef, module_record.ModCarrierDef, module_record.ModAddDef))
		groups := s.Have(
			"the lattice and the ambient group are groups",
			"group_on(L) ∧ group_on(G)",
			By(
				Normalized,
				given,
				latticeDef,
				linear,
				At(module_homomorphism.HomSource, integers, V, U, π),
				At(module.AddGroupOn, integers, V),
				At(abelian_group.GroupOn, G)))
		additive := s.Have(
			"evaluation carries lattice addition to multiplication in the group",
			"∀x y:(num→int). x∈L.carrier ∧ y∈L.carrier ⇒ π(L.mul(x,y))=G.mul(π(x),π(y))",
			By(linear, latticeFields, groupFields, At(module_homomorphism.HomAdd, integers, V, U, π)))
		ambient := s.Have(
			"integer evaluation is a group homomorphism",
			"group_homomorphism(L,G,π)",
			By(
				groups,
				linear,
				latticeFields,
				groupFields,
				additive,
				At(module_homomorphism.HomIn, integers, V, U, π),
				At(group_homomorphism.GroupHomomorphism, L, G, π)))
		subgroup := s.Have(
			"the image of evaluation is a subgroup",
			"subgroup(G,D)",
			By(ambient, image, latticeFields, At(group_homomorphism.ImageSubgroup, L, G, π)))
		layerFields := s.Have(
			"the group restricted to the layer inherits the ambient operations",
			"group_on(H) ∧ H.carrier=D ∧ H.one=G.one ∧ H.mul=G.mul",
			By(
				Normalized,
				layerDef,
				subgroup,
				groups,
				group.SubgroupGroupOn.At(G, D),
				group.RestrictGroupDef.At(G, D)))
		onto := s.Have(
			"evaluation takes values in the restricted group",
			"group_homomorphism(L,H,π)",
			BySets(
				layerFields,
				groups,
				image,
				latticeFields,
				additive,
				At(group_homomorphism.GroupHomomorphism, L, H, π)))
		finite := s.Have(
			"the divisible layer lies in the finite torsion layer",
			"finite(H.carrier)",
			BySets(
				given,
				dDef,
				layerFields,
				At(abelian_torsion.FiniteTorsionLayers, G, l, k),
				At(finite_set.FiniteSubset, D, s.TermAs[Set[A]]("group_torsion(G,l^k)"))))
		matrixMaps := s.Have(
			"the integer matrix carries lattice vectors to lattice vectors",
			"∀x:(num→int). x∈V.carrier ⇒ F(x)∈V.carrier",
			By(
				given,
				fDef,
				vDef,
				jDef,
				matrix.MatrixColumnMapLinear.Read(int_real_lift.CommRingOn).At(n, B),
				At(module_homomorphism.HomIn, integers, V, V, F)))
		stable := s.Have(
			"the endomorphism preserves the layer because it commutes with evaluation",
			"∀y:A. y∈D ⇒ ψ(y)∈D",
			BySets(image, commutes, matrixMaps))
		subset := s.Have(
			"the layer lies in the ambient carrier",
			"D⊆G.carrier",
			By(subgroup, group.SubgroupSubset))
		kernel := s.Have(
			"the kernel of evaluation consists of multiples of the modulus",
			"group_kernel(G.one,V.carrier,π)=image(λx:(num→int). V.smul(int_of_num(l^k),x),V.carrier)",
			Derive(func(s *Argument) {
				s.Do(evaluationDef.Rw())
				s.Do(vDef.Rw())
				s.Do(uDef.Rw())
				s.Do(jDef.Rw())
				s.Do(rDef.Rw())
				s.Do(tDef.Rw())
				s.Show(
					"the kernel of evaluation consists of multiples of the modulus",
					By(given, At(kernelOfEvaluation, G, l, k, n, e)))
			}))
		restricted := s.Have(
			"the endomorphism restricts to the layer",
			"group_homomorphism(H,H,ψ)",
			Derive(func(s *Argument) {
				carries := s.Have(
					"the endomorphism maps layer elements into the layer",
					"∀x:A. x∈H.carrier ⇒ x∈G.carrier ∧ ψ(x)∈H.carrier",
					BySets(subset, layerFields, stable))
				product := s.Have(
					"multiplication on the layer is the ambient group multiplication",
					"∀x y:A. x∈H.carrier ∧ y∈H.carrier ⇒ ψ(H.mul(x,y))=H.mul(ψ(x),ψ(y))",
					By(given, layerFields, carries, At(group_homomorphism.MapMul, G, G, ψ)))
				s.Show(
					"the endomorphism restricts to the layer",
					By(layerFields, carries, product, At(group_homomorphism.GroupHomomorphism, H, H, ψ)))
			}))
		s.Show(
			"evaluation presents the finite layer and intertwines the two endomorphisms",
			By(Normalized, layerFields, restricted, onto, image, kernel, commutes, finite))
	})
}

// IntegerMatrixQuotientTorsion identifies the kernel order of a matrix
// modulo m with the m-torsion count of its integer cokernel. The determinant
// index formula supplies the order of that finite abelian cokernel.
var IntegerMatrixQuotientTorsion = integerMatrixQuotientTorsionThm{family.Add(registry.ProofEntry{
	Name: "IntegerMatrixQuotientTorsion", Key: "prop_4516d7507b1e8a3d",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. " +
			"∀B:(num → num → int). " +
			"∀V:module_ops(int, num → int). " +
			"∀f:((num → int) → num → int). " +
			"∀H:group_ops(A). " +
			"∀π:((num → int) → A). " +
			"∀ψ:(A → A).",
		Hypotheses: []string{
			"V = free_module_record(int_ring, {i:num | i < n})",
			"f = " +
				"λw:(num → int). λr:num. " +
				"    module_sum(int_ring.add, int_ring.zero, {j:num | j < n}, λj:num. int_ring.mul(B(r, j), w(j)))",
			"matrix_over(int_ring, n, B)",
			"determinant(int_ring, n, B) ≠ 0",
			"finite(H.carrier)",
			"group_homomorphism(H, H, ψ)",
			"group_homomorphism(module_additive_group(V), H, π)",
			"image(π, V.carrier) = H.carrier",
			"group_kernel(H.one, V.carrier, π) = image(λx:(num → int). V.smul(int_of_num(m), x), V.carrier)",
			"∀x:(num → int). x ∈ V.carrier ⇒ ψ(π(x)) = π(f(x))",
		},
		Conclusion: "∃C:group_ops(set(num → int)). " +
			"    abelian_group_on(C) ∧ " +
			"    finite(C.carrier) ∧ " +
			"    int_of_num(card(C.carrier)) = int_abs(determinant(int_ring, n, B)) ∧ " +
			"    card(group_kernel(H.one, H.carrier, ψ)) = card(group_torsion(C, m))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		comparison := integerModuleTorsionComparison(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			n, m *Expr[Nat],
			B *Expr[Fun2[Nat, Nat, Int]],
			V *Expr[module_record.ModuleOps[Int, Fun[Nat, Int]]],
			f *Arrow[Fun[Nat, Int], Fun[Nat, Int]],
			H *Expr[GroupOps[A]],
			π *Arrow[Fun[Nat, Int], A],
			ψ *Arrow[A, A],
			given Fact,
		) {
			h := a.Conjuncts(
				given,
				"the coordinate module",
				"the column map",
				"the matrix has integer entries",
				"the determinant is nonzero",
				"the finite target",
				"the induced endomorphism",
				"the projection",
				"surjectivity",
				"the scalar kernel",
				"the square commutes")
			linear := a.Have(
				"the integer column map is linear",
				"module_homomorphism(int_ring, V, V, f)",
				By(
					h[0],
					h[1],
					h[2],
					matrix.MatrixColumnMapLinear.At(a.TermAs[module_record.RingOps[Int]]("int_ring"), n, B),
					int_real_lift.CommRingOn))
			index := a.Have(
				"the column lattice has index equal to the absolute determinant",
				"finite(left_cosets(V.add, V.carrier, image(f, V.carrier))) ∧ "+
					"int_of_num(card(left_cosets(V.add, V.carrier, image(f, V.carrier)))) = "+
					"int_abs(determinant(int_ring, n, B))",
				h[0].Rw(),
				h[1].Rw(),
				By(h[2], h[3], At(int_lattice.IntegerMatrixImageIndex, n, B)))
			torsion := a.Have(
				"the kernel on H counts the m-torsion in the quotient by the column lattice",
				"∃C:group_ops(set(num → int)). "+
					"    abelian_group_on(C) ∧ "+
					"    C.carrier = left_cosets(V.add, V.carrier, image(f, V.carrier)) ∧ "+
					"    card(group_kernel(H.one, H.carrier, ψ)) = card(group_torsion(C, m))",
				By(
					linear,
					index,
					h[4],
					h[5],
					h[6],
					h[7],
					h[8],
					h[9],
					At(
						ctx.AtTypeVars(comparison, TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Int]]()),
						V,
						f,
						m,
						H,
						π,
						ψ)))
			a.Show(
				"the cokernel has the prescribed order and torsion count",
				By(torsion, index))
		})
	}),
})}

func integerModuleTorsionComparison(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:module_ops(int, B). ∀f:(B → B). ∀m:num. ∀H:group_ops(A). ∀π:(B → A). ∀ψ:(A → A).",
		Hypotheses: []string{
			"module_homomorphism(int_ring, V, V, f)",
			"finite(left_cosets(V.add, V.carrier, image(f, V.carrier)))",
			"finite(H.carrier)",
			"group_homomorphism(H, H, ψ)",
			"group_homomorphism(module_additive_group(V), H, π)",
			"image(π, V.carrier) = H.carrier",
			"group_kernel(H.one, V.carrier, π) = image(λx:B. V.smul(int_of_num(m), x), V.carrier)",
			"∀x:B. x ∈ V.carrier ⇒ ψ(π(x)) = π(f(x))",
		},
		Conclusion: "∃C:group_ops(set(B)). " +
			"    abelian_group_on(C) ∧ " +
			"    C.carrier = left_cosets(V.add, V.carrier, image(f, V.carrier)) ∧ " +
			"    card(group_kernel(H.one, H.carrier, ψ)) = card(group_torsion(C, m))",
	}, func(
		a *Argument,
		V *Expr[module_record.ModuleOps[Int, B]],
		f *Arrow[B, B],
		m *Expr[Nat],
		H *Expr[GroupOps[A]],
		π *Arrow[B, A],
		ψ *Arrow[A, A],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the linear map",
			"its image has finite index",
			"the first quotient is finite",
			"the induced endomorphism",
			"the first projection",
			"surjectivity",
			"the scalar kernel",
			"the first square commutes")
		nd := a.Let("N", a.Term("image(f, V.carrier)"))
		gd := a.Let("G", a.Term("module_additive_group(V)"))
		cd := a.Let("C", a.Term("module_additive_group(quotient_module(V, N))"))
		qd := a.Let("q", a.Term("coset_map(V.add, N)"))
		gdef := a.Let("g", a.Term("λx:B. monoid_pow(G.mul, G.one, x, m)"))
		kdef := a.Let("k", a.Term("λx:set(B). monoid_pow(C.mul, C.one, x, m)"))
		N := a.TermAs[Set[B]]("N")
		G := a.TermAs[GroupOps[B]]("G")
		C := a.TermAs[GroupOps[Set[B]]]("C")
		q := a.TermAs[Fun[B, Set[B]]]("q")
		g := a.TermAs[Fun[B, B]]("g")
		k := a.TermAs[Fun[Set[B], Set[B]]]("k")
		R := a.TermAs[module_record.RingOps[Int]]("int_ring")
		mod := a.Have(
			"the source is an integer module",
			"module_on(int_ring, V)",
			By(h[0], module_homomorphism.HomSource.At(R, V, V, f)))
		sub := a.Have(
			"the image is a submodule",
			"submodule(int_ring, V, N)",
			By(Normalized, h[0], nd, module_homomorphism.ImageSubmodule.At(R, V, V, f)))
		desc := a.Have(
			"the projection to the quotient by the image is onto with that image as kernel",
			"abelian_group_on(C) ∧ "+
				"group_homomorphism(G, C, q) ∧ "+
				"C.carrier = left_cosets(V.add, V.carrier, N) ∧ "+
				"image(q, V.carrier) = C.carrier ∧ "+
				"group_kernel(C.one, V.carrier, q) = N",
			By(Normalized, mod, sub, gd, cd, qd, submodule.QuotientProjectionAdditive.At(R, V, N)))
		projection := a.Conjuncts(
			desc,
			"the quotient is abelian",
			"the quotient projection",
			"the quotient carrier",
			"the quotient projection is onto",
			"its kernel is the image")
		fields := a.Have(
			"the source group uses module addition, zero and carrier",
			"G.carrier = V.carrier ∧ G.mul = V.add ∧ G.one = V.zero",
			By(Normalized, gd, module_record.ModuleAdditiveGroupFields.At(V)))
		abelian := a.Have(
			"the source group is abelian",
			"abelian_group_on(G)",
			By(Normalized, mod, gd, module.AddAbelianGroupOn.At(R, V)))
		homs := a.Have(
			"taking the m-th power is an endomorphism of each abelian group",
			"group_homomorphism(G, G, g) ∧ group_homomorphism(C, C, k)",
			By(
				projection[0],
				abelian,
				gdef,
				kdef,
				group_homomorphism.PowerHomomorphism.At(G, m),
				group_homomorphism.PowerHomomorphism.At(C, m)))
		action := a.Have(
			"the power on the source agrees with the given integer scalar",
			"∀x:B. x ∈ G.carrier ⇒ g(x) = V.smul(int_of_num(m), x)",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				inside := b.Assume()
				b.Show(
					"identify the two ways of adding a vector m times",
					By(mod, fields, gdef, inside, int_lattice.NaturalScalarIteratedSum.At(V, x, m)))
			}))
		scalarImage := a.Have(
			"the power image is the scalar image",
			"image(g, G.carrier) = image(λx:B. V.smul(int_of_num(m), x), V.carrier)",
			BySets(fields, action))
		kernel := a.Have(
			"the first projection has the power image as kernel",
			"group_kernel(H.one, G.carrier, π) = image(g, G.carrier)",
			By(scalarImage, h[6], fields))
		firstSquare := a.Have(
			"the first square commutes on the group's carrier",
			"∀x:B. x ∈ G.carrier ⇒ ψ(π(x)) = π(f(x))",
			By(h[7], fields))
		secondSquare := a.Have(
			"the m-th powers commute with the projection to the quotient",
			"∀x:B. x ∈ G.carrier ⇒ k(q(x)) = q(g(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				inside := b.Assume()
				b.Show(
					"homomorphisms commute with powers",
					By(
						Normalized,
						fields,
						gdef,
						kdef,
						inside,
						projection[1],
						group_homomorphism.MapPow.At(G, C, q, x, m)))
			}))
		finite := a.Have(
			"the second quotient is finite by the index hypothesis",
			"finite(C.carrier)",
			By(Normalized, projection[2], h[1]))
		onto := a.Have(
			"both projections are onto, and the second kills exactly the image of f",
			"image(π, G.carrier) = H.carrier ∧ "+
				"image(q, G.carrier) = C.carrier ∧ "+
				"group_kernel(C.one, G.carrier, q) = image(f, G.carrier)",
			By(Normalized, h[5], projection[3], projection[4], nd, fields))
		count := a.Have(
			"interchanging the quotients identifies the two kernel orders",
			"card(group_kernel(H.one, H.carrier, ψ)) = card(group_kernel(C.one, C.carrier, k))",
			By(
				homs,
				h[4],
				projection[1],
				h[3],
				h[2],
				finite,
				onto,
				kernel,
				firstSquare,
				secondSquare,
				quotient_group.FiniteQuotientKernelInterchange.At(G, H, C, π, q, f, g, ψ, k)))
		torsion := a.Have(
			"the power kernel is the m-torsion subgroup",
			"group_kernel(C.one, C.carrier, k) = group_torsion(C, m)",
			kdef.Rw(),
			Simp(Fwd(group_homomorphism.GroupKernelDef), Fwd(abelian_torsion.GroupTorsionDef)),
			Refl())
		a.Take(C)
		a.Show(
			"use the quotient by the image of the linear map",
			By(Normalized, projection[0], projection[2], count, torsion))
	})
}
