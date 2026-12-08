// tate_finite_generation.go — finite generation of the Tate module (TateModuleFinitelyGenerated), in
// the order of its argument: Tate sequences lifting the finitely many first coordinates, the successive
// ℓ-adic approximations they give every Tate sequence, and the free map onto the Tate module whose finite
// basis then generates it; last, the difference of two members of a module, which the lifts and the
// comparison of two coefficient vectors take.

package tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/principal_ideal_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// TateModuleFinitelyGenerated — with finite ℓ-torsion the Tate module is finitely generated over the ℓ-adic integers,
// for every positive ℓ: Tate sequences lifting its finitely many first coordinates generate it.
var TateModuleFinitelyGenerated = tateModuleFinitelyGeneratedThm{family.Add(registry.ProofEntry{
	Name: "TateModuleFinitelyGenerated", Key: "prop_466f6591c96a1b84",
	Build: family.Sections(Statement{
		Binders:    "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{"abelian_group_on(G)", "0 < l", "finite(group_torsion(G,l))"},
		Conclusion: "module_finitely_generated(adic_integer_ring(l),tate_module(G,l))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		difference := moduleDifference(ctx)
		lifts := firstCoordinateLifts(ctx, firstRepresentatives(ctx), difference)
		surjective := successiveApproximationOnto(ctx, tateLinearMapCongruence(ctx, difference))
		return ctx.Theorem(headline, func(arg *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
			R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
			M, mDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("M", "tate_module(G,l)")
			_, qDef := arg.LetAs[Fun[Nat, Int]]("q", "integer_map(R,int_of_num(l))")
			moduleOn := arg.Have(
				"the Tate module is a module over the adic ring",
				"module_on(R,M) ∧ comm_ring_on(R)",
				By(given, rDef, mDef, At(TateModuleOn, G, l), At(module.RingOn, R, M)))
			E, representatives := arg.ObtainAs[Set[Fun[Nat, A]]](
				"choose finitely many Tate sequences matching every first coordinate",
				"∃E:set(num → A). "+
					"    finite(E) ∧ "+
					"    E ⊆ M.carrier ∧ "+
					"    (∀u:(num → A). "+
					"        u ∈ M.carrier ⇒ ∃e v:(num → A). e ∈ E ∧ v ∈ M.carrier ∧ u=M.add(e,M.smul(q,v)))",
				qDef.Rw(),
				mDef.Rw(),
				rDef.Rw(),
				By(given, At(lifts, G, l)))
			F, fDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Fun[Nat, A], Fun[Nat, Int]]]](
				"F", "free_module_record(R,E)")
			h, hDef := arg.LetAs[Fun[Fun[Fun[Nat, A], Fun[Nat, Int]], Fun[Nat, A]]](
				"h", "free_lift(R.zero,M.add,M.zero,M.smul,λx:(num → A). x)")
			D, dDef := arg.LetAs[Fun[Fun[Nat, A], Fun[Fun[Nat, A], Fun[Nat, Int]]]](
				"D", "λx:(num → A). delta_at(R.zero,R.one,x)")
			S, sDef := arg.LetAs[Set[Fun[Fun[Nat, A], Fun[Nat, Int]]]]("S", "image(D,E)")
			identity := arg.TermAs[Fun[Fun[Nat, A], Fun[Nat, A]]]("λx:(num → A). x")
			inE := arg.Have(
				"every named generator belongs to the Tate module",
				"∀x:(num → A). x ∈ E ⇒ x ∈ M.carrier",
				BySets(representatives))
			linear := arg.Have(
				"extending the generators gives a linear map",
				"module_homomorphism(R,F,M,h)",
				By(Normalized, moduleOn, inE, fDef, hDef, At(free_module.FreeLiftHom, R, M, E, identity)))
			basis := arg.Have(
				"the coordinate vectors form a finite basis",
				"module_basis(R,F,S) ∧ finite(S)",
				By(
					Normalized,
					moduleOn,
					representatives,
					sDef,
					dDef,
					fDef,
					At(free_module.DeltaAtBasis, R, E),
					At(finite_set.FiniteImage, D, E)))
			inS := arg.Have(
				"the basis vectors lie in the free module",
				"S ⊆ F.carrier",
				By(
					basis,
					At(linear_independence.ModuleBasisDef, R, F, S),
					At(linear_independence.IndependentInCarrier, R, F, S)))
			delta := arg.Have(
				"the free lift sends each basis vector to its named generator",
				"∀e:(num → A). e ∈ E ⇒ D(e) ∈ F.carrier ∧ h(D(e))=e",
				Derive(func(s *Argument) {
					e := s.FixAs[Fun[Nat, A]]("e")
					member := s.Assume()
					inside := s.Have(
						"the coordinate vector is a basis member",
						"D(e) ∈ F.carrier",
						BySets(member, inS, sDef))
					s.Show(
						"evaluate the linear extension on the coordinate vector",
						By(
							Normalized,
							inside,
							moduleOn,
							inE,
							member,
							hDef,
							dDef,
							At(free_module.FreeLiftDelta, R, M, E, identity, e)))
				}))
			modPrime := arg.Have(
				"every Tate sequence is the image of a coefficient vector up to l times a Tate sequence",
				Statement{
					Binders:    "∀v:(num → A).",
					Hypotheses: []string{"v ∈ M.carrier"},
					Conclusion: "∃d:((num → A) → num → int). ∃w:(num → A). " +
						"    d ∈ F.carrier ∧ w ∈ M.carrier ∧ v=M.add(h(d),M.smul(q,w))",
				},
				Derive(func(s *Argument) {
					s.FixAs[Fun[Nat, A]]("v")
					inside := s.Assume()
					_, w, rep := s.Obtain2As[Fun[Nat, A], Fun[Nat, A]](
						"choose the matching generator and the remaining tail",
						"∃e w:(num → A). e ∈ E ∧ w ∈ M.carrier ∧ v=M.add(e,M.smul(q,w))",
						By(inside, representatives))
					s.Show(
						"use the corresponding coordinate vector",
						Witness(s.TermAs[Fun[Fun[Nat, A], Fun[Nat, Int]]]("D(e)")),
						Witness(w),
						By(Normalized, delta, rep))
				}))
			onto := arg.Have(
				"successive approximation lifts every Tate sequence",
				"∀u:(num → A). u ∈ M.carrier ⇒ ∃c:((num → A) → num → int). c ∈ F.carrier ∧ h(c)=u",
				qDef.Rw(),
				fDef.Rw(),
				mDef.Rw(),
				rDef.Rw(),
				By(modPrime, linear, representatives, given, At(surjective, G, l, E, h)))
			image := arg.Have(
				"the free lift has full image",
				"image(h,F.carrier)=M.carrier",
				BySets(onto, linear, At(module_homomorphism.HomIn, R, F, M, h)))
			arg.Show(
				"the image of the finite basis generates the Tate module",
				By(
					rDef,
					mDef,
					linear,
					basis,
					image,
					principal_ideal_domain.FiniteBasisFinitelyGenerated.At(R, F),
					principal_ideal_domain.FinitelyGeneratedImage.At(R, F, M, h)))

		})
	}),
	Reading: "Tate sequences lifting the finitely many first coordinates give " +
		"every sequence a digit modulo ℓ, and the digits assemble into successive " +
		"approximations. Their coefficient vectors converge coordinatewise in a finite " +
		"free adic module, and the diagonal vector maps to the prescribed Tate sequence.",
})}

func firstRepresentatives(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{"abelian_group_on(G)", "0 < l", "finite(group_torsion(G,l))"},
		Conclusion: "∃E:set(num → A). " +
			"    finite(E) ∧ " +
			"    E ⊆ tate_module(G,l).carrier ∧ " +
			"    (∀u:(num → A). u ∈ tate_module(G,l).carrier ⇒ ∃e:(num → A). e ∈ E ∧ e(1) = u(1))",
	}, func(arg *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
		T, tDef := arg.LetAs[Set[Fun[Nat, A]]]("T", "tate_module(G,l).carrier")
		f, fDef := arg.LetAs[Fun[Fun[Nat, A], A]]("f", "λu:(num → A). u(1)")
		inside := arg.Have(
			"the first coordinates lie in the ℓ-torsion",
			"image(f,T) ⊆ group_torsion(G,l)",
			BySets(
				given,
				tDef,
				fDef,
				At(TateCoordinateImage, G, l, arg.TermAs[Nat]("1")),
				At(nat_arith.PowOne, l)))
		finite := arg.Have(
			"there are finitely many first coordinates",
			"finite(image(f,T))",
			By(
				given,
				inside,
				At(
					finite_set.FiniteSubset,
					arg.TermAs[Set[A]]("image(f,T)"),
					arg.TermAs[Set[A]]("group_torsion(G,l)"))))
		E, reps := arg.ObtainAs[Set[Fun[Nat, A]]](
			"choose one finite set of representatives",
			"∃E:set(num → A). finite(E) ∧ E ⊆ T ∧ image(f,T) = image(f,E)",
			By(finite, At(finite_set.FiniteImageEq, f, T)))
		arg.Show(
			"each sequence has a representative with its first coordinate",
			Witness(E),
			BySets(reps, tDef, fDef))

	})
}

func firstCoordinateLifts(ctx *Script, first, difference *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀G:group_ops(A). ∀l:num.",
		Hypotheses: []string{"abelian_group_on(G)", "0 < l", "finite(group_torsion(G,l))"},
		Conclusion: "∃E:set(num → A). " +
			"    finite(E) ∧ " +
			"    E ⊆ tate_module(G,l).carrier ∧ " +
			"    (∀u:(num → A). " +
			"        u ∈ tate_module(G,l).carrier ⇒ " +
			"        ∃e v:(num → A). " +
			"            e ∈ E ∧ " +
			"            v ∈ tate_module(G,l).carrier ∧ " +
			"            u = " +
			"            tate_module(G,l).add(e,tate_module(G,l).smul( " +
			"                    integer_map(adic_integer_ring(l),int_of_num(l)),v)))",
	}, func(arg *Argument, G *Expr[GroupOps[A]], l *Expr[Nat], given Fact) {
		M, mDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("M", "tate_module(G,l)")
		R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		E, reps := arg.ObtainAs[Set[Fun[Nat, A]]](
			"choose finitely many lifts of first coordinates",
			"∃E:set(num → A). "+
				"    finite(E) ∧ E ⊆ M.carrier ∧ (∀u:(num → A). u ∈ M.carrier ⇒ ∃e:(num → A). e ∈ E ∧ e(1) = u(1))",
			By(Normalized, given, mDef, At(first, G, l)))
		arg.Do(Witness(E), SplitConj(Case(
			"the representatives form a finite subset of the module",
			By(reps, mDef)), Case(
			"subtracting the matching lift leaves a multiple of l",
			Derive(func(c *Argument) {
				u := c.FixAs[Fun[Nat, A]]("u")
				inU := c.Assume()
				e, matched := c.ObtainAs[Fun[Nat, A]](
					"take a lift with the same first coordinate",
					"∃e:(num → A). e ∈ E ∧ e(1)=u(1)",
					By(reps, inU, mDef))
				w, wDef := c.LetAs[Fun[Nat, A]]("w", "M.add(M.neg(e),u)")
				moduleOn := c.Have(
					"the Tate module is an adic module",
					"module_on(R,M)",
					By(given, mDef, rDef, At(TateModuleOn, G, l)))
				inE := c.Have(
					"the lift is a Tate sequence",
					"e ∈ M.carrier",
					BySets(reps, matched))
				differenceIn := c.Have(
					"the lift plus its difference is the original element",
					"w ∈ M.carrier ∧ u = M.add(e,w)",
					By(moduleOn, inE, inU, mDef, wDef, At(difference, R, M, e, u)))
				level := c.Have(
					"the first coordinate of the lift is a group element",
					"e(1) ∈ G.carrier",
					By(Normalized, inE, given, mDef, At(abelian_group.GroupOn, G), At(divisibleCoordinates, G, l, e)))
				one := c.TermAs[Nat]("1")
				trivial := c.Have(
					"the matching coordinates cancel in their difference",
					"w(1)=G.one",
					By(
						Normalized,
						wDef,
						mDef,
						matched,
						given,
						level,
						At(TateModuleCoordinates, G, l, one, c.TermAs[Fun[Nat, A]]("M.neg(e)"), u),
						At(TateModuleCoordinates, G, l, one, e, u),
						At(abelian_group.GroupOn, G),
						At(group.LeftInverseOn, G, c.TermAs[A]("e(1)"))))
				root := c.Have(
					"the difference is l times a Tate sequence",
					"∃v:(num → A). v ∈ M.carrier ∧ w = M.smul(integer_map(R,int_of_num(l)),v)",
					By(
						Normalized,
						given,
						mDef,
						rDef,
						differenceIn,
						trivial,
						At(TateCoordinateKernel, G, l, one, w),
						At(nat_arith.PowOne, l)))
				c.Show(
					"use the matching lift and a root of the difference",
					By(mDef, rDef, matched, differenceIn, root))
			}))))

	})
}

func tateLinearMapCongruence(ctx *Script, difference *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). " +
			"∀l k:num. " +
			"∀E:set(B). " +
			"∀f:((B → num → int) → num → A). " +
			"∀a b:(B → num → int).",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"0 < l",
			"finite(E)",
			"module_homomorphism( " +
				"    adic_integer_ring(l),free_module_record(adic_integer_ring(l),E),tate_module(G,l),f)",
			"a ∈ free_module_record(adic_integer_ring(l),E).carrier",
			"b ∈ free_module_record(adic_integer_ring(l),E).carrier",
			"(∀x:B. a(x,k) = b(x,k))",
		},
		Conclusion: "f(a,k) = f(b,k)",
	}, func(
		arg *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		k *Expr[Nat],
		E *Expr[Set[B]],
		f *Expr[Fun[Fun[B, Fun[Nat, Int]], Fun[Nat, A]]],
		a *Expr[Fun[B, Fun[Nat, Int]]],
		b *Expr[Fun[B, Fun[Nat, Int]]],
		given Fact,
	) {
		R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		M, mDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("M", "tate_module(G,l)")
		F, fDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[B, Fun[Nat, Int]]]](
			"F", "free_module_record(R,E)")
		w, wDef := arg.LetAs[Fun[B, Fun[Nat, Int]]]("w", "F.add(F.neg(a),b)")
		p, pDef := arg.LetAs[Fun[Nat, Int]]("p", "integer_map(R,int_of_num(l^k))")
		linear := arg.Have(
			"the given map is linear between these modules",
			"module_homomorphism(R,F,M,f) ∧ a ∈ F.carrier ∧ b ∈ F.carrier",
			By(given, rDef, mDef, fDef))
		ring := arg.Have(
			"the prime power is an adic scalar",
			"comm_ring_on(R) ∧ p ∈ R.carrier",
			By(
				given,
				rDef,
				pDef,
				At(adic_integers.AdicIntegerCommRing, l),
				At(characteristic_zero.IntegerMapInCarrier, R, arg.TermAs[Int]("int_of_num(l^k)"))))
		mod := arg.Have(
			"the source is a module",
			"module_on(R,F)",
			By(linear, At(module_homomorphism.HomSource, R, F, M, f)))
		diff := arg.Have(
			"the difference joins the two arguments",
			"w ∈ F.carrier ∧ F.add(a,w)=b ∧ F.add(F.neg(a),a)=F.zero",
			By(Normalized, wDef, linear, mod, At(difference, R, F, a, b)))
		zero := arg.Have(
			"all residues of the difference at level k vanish",
			"∀x:B. w(x,k)=0",
			Derive(func(c *Argument) {
				x := c.FixAs[B]("x")
				same := c.Have(
					"the residues at this index agree",
					"a(x,k)=b(x,k)",
					By(given))
				sumResidues := c.Have(
					"adding the same negative vector preserves this equality of residues",
					"F.add(F.neg(a),a,x,k)=F.add(F.neg(a),b,x,k)",
					fDef.Rw(),
					rDef.Rw(),
					Simp(Fwd(free_module.FreeModulePointwise), Fwd(adic_integers.AdicIntegerCoordinates)),
					By(same))
				eq := c.Have(
					"the residue of the difference equals that of the zero vector",
					"w(x,k)=F.zero(x,k)",
					By(Normalized, sumResidues, diff, wDef))
				z := c.TermAs[Fun[Nat, Int]]("R.zero")
				c.Show(
					"the zero vector has zero residue",
					By(
						Normalized,
						eq,
						fDef,
						rDef,
						free_module.FreeModulePointwise.At(R, E, a, b, p, x),
						At(adic_integers.AdicIntegerCoordinates, l, k, z, z)))
			}))
		v, factor := arg.ObtainAs[Fun[B, Fun[Nat, Int]]](
			"divide the difference by the prime power",
			"∃v:(B → num → int). v ∈ F.carrier ∧ w=F.smul(p,v)",
			pDef.Rw(),
			fDef.Rw(),
			rDef.Rw(),
			By(
				given,
				diff,
				zero,
				adic_integers.FreeAdicPowerDivisibility.At(l, k, E, w),
				int_pow.OfNumPow.At(l, k)))
		inImages := arg.Have(
			"the images are Tate sequences",
			"f(a) ∈ M.carrier ∧ f(w) ∈ M.carrier ∧ f(v) ∈ M.carrier",
			By(
				linear,
				diff,
				factor,
				At(module_homomorphism.HomIn, R, F, M, f, a),
				At(module_homomorphism.HomIn, R, F, M, f, w),
				At(module_homomorphism.HomIn, R, F, M, f, v)))
		mult := arg.Have(
			"linearity sends the difference to the same multiple",
			"f(w)=M.smul(p,f(v))",
			By(Normalized, linear, ring, factor, At(module_homomorphism.HomSmul, R, F, M, f, p, v)))
		fw := arg.TermAs[Fun[Nat, A]]("f(w)")
		fa := arg.TermAs[Fun[Nat, A]]("f(a)")
		rootImage := arg.Have(
			"the image of the divided difference is a root",
			"∃t:(num → A). t ∈ M.carrier ∧ f(w)=M.smul(p,t)",
			Witness(arg.TermAs[Fun[Nat, A]]("f(v)")),
			By(mult, inImages))
		killed := arg.Have(
			"this multiple lies in the coordinate kernel",
			"f(w,k)=G.one",
			pDef.Rw(),
			mDef.Rw(),
			rDef.Rw(),
			By(given, rootImage, inImages, At(TateCoordinateKernel, G, l, k, fw)))
		sum := arg.Have(
			"the image of b is the sum of the two images",
			"M.add(f(a),f(w))=f(b)",
			By(Normalized, linear, diff, At(module_homomorphism.HomAdd, R, F, M, f, a, w)))
		inside := arg.Have(
			"the coordinate of the first image is a group element",
			"f(a,k) ∈ G.carrier",
			By(
				Normalized,
				given,
				inImages,
				mDef,
				At(abelian_group.GroupOn, G),
				At(divisibleCoordinates, G, l, fa)))
		arg.Show(
			"the second image has the same k-th coordinate as the first",
			By(
				Normalized,
				sum,
				killed,
				inside,
				given,
				mDef,
				At(TateModuleCoordinates, G, l, k, fa, fw),
				At(group.RightIdentityOn, G, arg.TermAs[A]("f(a,k)")),
				At(abelian_group.GroupOn, G)))

	})
}

func successiveApproximationOnto(ctx *Script, linearCongruence *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀l:num. ∀E:set(B). ∀h:((B → num → int) → num → A).",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"0 < l",
			"finite(E)",
			"module_homomorphism( " +
				"    adic_integer_ring(l),free_module_record(adic_integer_ring(l),E),tate_module(G,l),h)",
			"(∀v:(num → A). " +
				"    v ∈ tate_module(G,l).carrier ⇒ " +
				"    ∃d:(B → num → int). ∃w:(num → A). " +
				"        d ∈ free_module_record(adic_integer_ring(l),E).carrier ∧ " +
				"        w ∈ tate_module(G,l).carrier ∧ " +
				"        v = " +
				"        tate_module(G,l).add(h(d),tate_module(G,l).smul( " +
				"                integer_map(adic_integer_ring(l),int_of_num(l)),w)))",
		},
		Conclusion: "∀u:(num → A). " +
			"    u ∈ tate_module(G,l).carrier ⇒ " +
			"    ∃c:(B → num → int). c ∈ free_module_record(adic_integer_ring(l),E).carrier ∧ h(c) = u",
	}, func(
		arg *Argument,
		G *Expr[GroupOps[A]],
		l *Expr[Nat],
		E *Expr[Set[B]],
		h *Expr[Fun[Fun[B, Fun[Nat, Int]], Fun[Nat, A]]],
		given Fact,
	) {
		u := arg.FixAs[Fun[Nat, A]]("u")
		inU := arg.Assume()
		first := arg.Have(
			"ℓ is its own first power",
			"int_pow(int_of_num(l),1)=int_of_num(l)",
			By(Normalized, int_pow.OfNumPow.At(l, arg.TermAs[Nat]("1")), nat_arith.PowOne.At(l)))
		modPrime := arg.Have(
			"every Tate sequence is an image up to ℓ times a Tate sequence, ℓ written as its first power",
			Statement{
				Binders:    "∀v:(num → A).",
				Hypotheses: []string{"v ∈ tate_module(G,l).carrier"},
				Conclusion: "∃d:(B → num → int). ∃w:(num → A). " +
					"    d ∈ free_module_record(adic_integer_ring(l),E).carrier ∧ " +
					"    w ∈ tate_module(G,l).carrier ∧ " +
					"    v = " +
					"    tate_module(G,l).add(h(d),tate_module(G,l).smul( " +
					"            integer_map(adic_integer_ring(l),int_pow(int_of_num(l),1)),w))",
			},
			By(given, first))
		R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		F, fDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[B, Fun[Nat, Int]]]](
			"F", "free_module_record(R,E)")
		M, mDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[Nat, A]]]("M", "tate_module(G,l)")
		_, pDef := arg.LetAs[Fun[Nat, Fun[Nat, Int]]](
			"p", "λn:num. integer_map(R,int_pow(int_of_num(l),n))")
		a, path := arg.ObtainAs[Fun[Nat, Fun[B, Fun[Nat, Int]]]](
			"choose approximations, each agreeing with the next at its own level",
			"∃a:(num → B → num → int). "+
				"    (∀n:num. "+
				"        a(n) ∈ F.carrier ∧ (∃w:(num → A). w ∈ M.carrier ∧ u=M.add(h(a(n)),M.smul(p(n),w)))) ∧ "+
				"    (∀n:num. ∀x:B. a(n+1,x,n)=a(n,x,n))",
			pDef.Rw(),
			fDef.Rw(),
			rDef.Rw(),
			By(given, inU, mDef, modPrime, adic_integers.AdicSuccessiveApproximation.At(l, E, M, h, u)))
		c, cDef := arg.LetAs[Fun[B, Fun[Nat, Int]]]("c", "λx:B. λn:num. a(n,x,n)")
		arg.Do(Witness(c))
		inC := arg.Have(
			"the diagonal of the coefficient approximations belongs to the free module",
			"c ∈ F.carrier",
			cDef.Rw(),
			fDef.Rw(),
			rDef.Rw(),
			By(given, path, adic_integers.FreeAdicDiagonalLimit.At(l, E, a)))
		arg.Do(SplitConj(Case(
			"the coefficient vector lies in the free module",
			By(inC, rDef, fDef)), Case(
			"its image is u at every level",
			Funext(),
			Derive(func(s *Argument) {
				n := s.FixAs[Nat]("n")
				row := s.TermAs[Fun[B, Fun[Nat, Int]]]("a(n)")
				old := s.Have(
					"the n-th approximation has residual divisible by the n-th power",
					"a(n) ∈ F.carrier ∧ (∃w:(num → A). w ∈ M.carrier ∧ u=M.add(h(a(n)),M.smul(p(n),w)))",
					By(path))
				w, residual := s.ObtainAs[Fun[Nat, A]](
					"choose its residual",
					"∃w:(num → A). w ∈ M.carrier ∧ u=M.add(h(a(n)),M.smul(p(n),w))",
					By(old))
				same := s.Have(
					"the diagonal and this approximation have the same residues",
					"∀x:B. c(x,n)=a(n,x,n)",
					By(Normalized, cDef))
				image := s.Have(
					"their images have the same n-th coordinate",
					"h(c,n)=h(a(n),n)",
					fDef.Rw(),
					mDef.Rw(),
					rDef.Rw(),
					By(given, inC, old, same, At(linearCongruence, G, l, n, E, h, c, row)))
				z, zDef := s.LetAs[Fun[Nat, A]]("z", "M.smul(p(n),w)")
				pn := s.TermAs[Fun[Nat, Int]]("p(n)")
				powerIn := s.Have(
					"the residual scalar lies in the adic ring",
					"p(n) ∈ R.carrier",
					By(Normalized, pDef, rDef, given, adic_integers.AdicPrimePowers.At(l, n)))
				ha := s.TermAs[Fun[Nat, A]]("h(a(n))")
				inside := s.Have(
					"the approximation and its residual lie in the Tate module",
					"z ∈ M.carrier ∧ h(a(n)) ∈ M.carrier",
					By(
						given,
						powerIn,
						old,
						residual,
						zDef,
						rDef,
						mDef,
						fDef,
						At(module_homomorphism.HomTarget, R, F, M, h),
						At(module.SmulIn, R, M, pn, w),
						At(module_homomorphism.HomIn, R, F, M, h, row)))
				multiple := s.Have(
					"the residual itself exhibits a power multiple",
					"∃t:(num → A). t ∈ M.carrier ∧ z=M.smul(p(n),t)",
					Witness(w),
					By(residual, zDef))
				zero := s.Have(
					"the residual has trivial n-th coordinate",
					"z(n)=G.one",
					pDef.Rw(),
					mDef.Rw(),
					rDef.Rw(),
					By(given, inside, multiple, At(TateCoordinateKernel, G, l, n, z), int_pow.OfNumPow.At(l, n)))
				level := s.Have(
					"the n-th coordinate belongs to the group",
					"h(a(n),n) ∈ G.carrier",
					By(
						Normalized,
						given,
						inside,
						mDef,
						At(abelian_group.GroupOn, G),
						At(divisibleCoordinates, G, l, ha)))
				sum := s.Have(
					"u is the sum of its approximation and residual",
					"u=M.add(h(a(n)),z)",
					By(residual, zDef))
				sumAt := s.Have(
					"the n-th coordinate of u is the group product",
					"u(n)=G.mul(h(a(n),n),z(n))",
					mDef.Rw(),
					By(sum, At(TateModuleCoordinates, G, l, n, ha, z)))
				right := s.Have(
					"multiplication by the identity fixes the coordinate",
					"G.mul(h(a(n),n),G.one)=h(a(n),n)",
					By(
						given,
						level,
						At(abelian_group.GroupOn, G),
						At(group.RightIdentityOn, G, s.TermAs[A]("h(a(n),n)"))))
				s.Show(
					"the residual contributes the identity at this level",
					By(Normalized, image, sumAt, zero, right))
			}))))

	})
}

// moduleDifference — in a module the difference −a + b of two members is a member, and adding it to a
// gives b back: the identities of the additive group, read in the module's operations.
func moduleDifference(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀M:module_ops(A,B). ∀a b:B.",
		Hypotheses: []string{"module_on(R,M)", "a ∈ M.carrier", "b ∈ M.carrier"},
		Conclusion: "M.neg(a) ∈ M.carrier ∧ " +
			"M.add(M.neg(a),b) ∈ M.carrier ∧ " +
			"M.add(a,M.add(M.neg(a),b)) = b ∧ " +
			"M.add(M.neg(a),a) = M.zero ∧ " +
			"M.add(a,M.zero) = a",
	}, func(
		arg *Argument,
		R *Expr[module_record.RingOps[A]],
		M *Expr[module_record.ModuleOps[A, B]],
		a *Expr[B],
		b *Expr[B],
		given Fact,
	) {
		H, hDef := arg.LetAs[GroupOps[B]]("H", "module_additive_group(M)")
		ops := arg.Have(
			"the underlying group has the operations of the module",
			"group_on(H) ∧ H.carrier = M.carrier ∧ H.mul = M.add ∧ H.inv = M.neg ∧ H.one = M.zero",
			By(
				Normalized,
				given,
				hDef,
				At(module.AddGroupOn, R, M),
				At(module_record.ModuleAdditiveGroupFields, M)))
		carrier := arg.Have(
			"the group and module have the same carrier",
			"H.carrier=M.carrier",
			By(ops))
		mul := arg.Have(
			"group multiplication is vector addition",
			"H.mul=M.add",
			By(ops))
		inv := arg.Have(
			"group inversion is vector negation",
			"H.inv=M.neg",
			By(ops))
		one := arg.Have(
			"the identity is the zero vector",
			"H.one=M.zero",
			By(ops))
		inputs := arg.Have(
			"the supplied vectors belong to the additive group",
			"a ∈ H.carrier ∧ b ∈ H.carrier",
			Simp(Fwd(carrier)),
			By(given))
		neg := arg.Have(
			"the inverse belongs to the group",
			"H.inv(a) ∈ H.carrier",
			By(ops, inputs, At(group.InvIn, H, a)))
		inside := arg.Have(
			"the product of the inverse and b belongs to the group",
			"H.mul(H.inv(a),b) ∈ H.carrier",
			By(ops, inputs, neg, At(group.MulIn, H, arg.TermAs[B]("H.inv(a)"), b)))
		restore := arg.Have(
			"left multiplication by a recovers b",
			"H.mul(a,H.mul(H.inv(a),b))=b",
			By(ops, inputs, At(group.MulInvCancelLeftOn, H, a, b)))
		cancel := arg.Have(
			"the inverse times a is the identity",
			"H.mul(H.inv(a),a)=H.one",
			By(ops, inputs, At(group.LeftInverseOn, H, a)))
		unit := arg.Have(
			"right multiplication by the identity fixes a",
			"H.mul(a,H.one)=a",
			By(ops, inputs, At(group.RightIdentityOn, H, a)))
		arg.Show(
			"the five group identities give the asserted module laws",
			Simp(Rev(carrier), Rev(mul), Rev(inv), Rev(one)),
			By(neg, inside, restore, cancel, unit))

	})
}
