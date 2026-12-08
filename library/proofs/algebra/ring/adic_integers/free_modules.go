// free_modules.go — finite free modules over the ℓ-adic integers, read
// coordinate by coordinate: a vector vanishing at level k is ℓ^k times a
// vector, a sequence of vectors each agreeing with the next at its own
// level has its diagonal as a vector, and so a linear map onto a module
// modulo ℓ lifts every vector by successive approximation.

package adic_integers

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// FreeAdicPowerDivisibility — a vector of a finite free module over the
// ℓ-adic integers whose coordinates all vanish at level k is ℓ^k times a
// vector of the module: each coordinate is ℓ^k times its shift by k digits,
// and the shifts vanish off the index set as the coordinates do.
var FreeAdicPowerDivisibility = freeAdicPowerDivisibilityThm{family.Add(registry.ProofEntry{
	Name: "FreeAdicPowerDivisibility",
	Key:  "prop_3d5478c472ce4d5d",
	Build: family.Theorem(Statement{
		Binders: "∀l k:num. ∀E:set(A). ∀a:(A → num → int).",
		Hypotheses: []string{
			"0 < l",
			"finite(E)",
			"a ∈ free_module_record(adic_integer_ring(l), E).carrier",
			"∀x:A. a(x, k) = 0",
		},
		Conclusion: "∃b:(A → num → int). " +
			"    b ∈ free_module_record(adic_integer_ring(l), E).carrier ∧ " +
			"    a = free_module_record(adic_integer_ring(l), E).smul(«generator»(l, k), b)",
	}, func(
		arg *Argument,
		l *Expr[Nat],
		k *Expr[Nat],
		E *Expr[Set[A]],
		a *Expr[Fun[A, Fun[Nat, Int]]],
		given Fact,
	) {
		R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		d, dDef := arg.LetAs[Fun[A, Fun[Nat, Int]]](
			"d", "λx:A. λj:num. div(a(x, k + j), «power»(l, k))")
		arg.Do(Witness(d))
		rows := arg.Have(
			"the given coefficients are integral and vanish off E",
			"(∀x:A. a(x) ∈ R.carrier) ∧ (∀x:A. x ∉ E ⇒ a(x) = R.zero)",
			By(given, rDef, At(free_module.FiniteFreeModuleMember, R, E, a)))
		values := arg.Have(
			"shifting the digits gives adic integer coefficients",
			"∀x:A. d(x) ∈ R.carrier",
			Derive(func(c *Argument) {
				c.FixAs[A]("x")
				c.Show(
					"divide the higher residues by the common prime power",
					By(Normalized, given, rows, dDef, rDef, At(AdicDigitShift, l, k, c.TermAs[Fun[Nat, Int]]("a(x)"))))
			}))
		off := arg.Have(
			"division preserves zero coefficients outside E",
			"∀x:A. x ∉ E ⇒ d(x) = R.zero",
			Derive(func(c *Argument) {
				c.FixAs[A]("x")
				outside := c.Assume()
				c.Do(Funext())
				j := c.FixAs[Nat]("j")
				value := c.TermAs[Fun[Nat, Int]]("a(x)")
				c.Show(
					"both zero residues are zero integers",
					By(
						Normalized,
						outside,
						rows,
						dDef,
						rDef,
						At(AdicIntegerCoordinates, l, c.TermAs[Nat]("k + j"), value, value),
						At(AdicIntegerCoordinates, l, j, value, value),
						At(int_div_rem.ZeroDiv, c.TermAs[Int]("«power»(l, k)"))))
			}))
		arg.Do(SplitConj(Case(
			"the divided coefficients belong to the free module",
			By(given, values, off, rDef, At(free_module.FiniteFreeModuleMember, R, E, d))), Case(
			"multiplication recovers the original coefficients",
			Derive(func(c *Argument) {
				c.Do(Funext())
				x := c.FixAs[A]("x")
				p := c.TermAs[Fun[Nat, Int]]("«generator»(l, k)")
				factor := c.Have(
					"the scalar restores the shifted coefficient",
					"R.mul(«generator»(l, k), d(x)) = a(x)",
					By(
						Normalized,
						given,
						rows,
						rDef,
						dDef,
						At(AdicPowerFactorization, l, k, c.TermAs[Fun[Nat, Int]]("a(x)"))))
				c.Show(
					"free scalar multiplication is pointwise",
					By(factor, rDef, At(free_module.FreeModulePointwise, R, E, d, d, p, x)))
			}))))
	}),
})}

// FreeAdicDiagonalLimit — in a finite free module over the ℓ-adic integers,
// a sequence of vectors each agreeing with the next at its own level has its
// diagonal as a vector: each coordinate of the diagonal is the diagonal of a
// sequence of ℓ-adic integers, and it vanishes off the index set as every
// term does.
var FreeAdicDiagonalLimit = freeAdicDiagonalLimitThm{family.Add(registry.ProofEntry{
	Name: "FreeAdicDiagonalLimit",
	Key:  "prop_dbf895b11df5ab73",
	Build: family.Theorem(Statement{
		Binders: "∀l:num. ∀E:set(A). ∀a:(num → A → num → int).",
		Hypotheses: []string{
			"finite(E)",
			"∀k:num. a(k) ∈ free_module_record(adic_integer_ring(l), E).carrier",
			"∀k:num. ∀x:A. a(k + 1, x, k) = a(k, x, k)",
		},
		Conclusion: "(λx:A. λk:num. a(k, x, k)) ∈ free_module_record(adic_integer_ring(l), E).carrier",
	}, func(
		arg *Argument,
		l *Expr[Nat],
		E *Expr[Set[A]],
		a *Expr[Fun[Nat, Fun[A, Fun[Nat, Int]]]],
		given Fact,
	) {
		R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
		b, bDef := arg.LetAs[Fun[A, Fun[Nat, Int]]]("b", "λx:A. λk:num. a(k, x, k)")
		rows := arg.Have(
			"every approximation is supported on E",
			"∀k:num. (∀x:A. a(k, x) ∈ R.carrier) ∧ (∀x:A. x ∉ E ⇒ a(k, x) = R.zero)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("k")
				c.Show(
					"read each coefficient of the approximation",
					By(
						given,
						rDef,
						At(free_module.FiniteFreeModuleMember, R, E, c.TermAs[Fun[A, Fun[Nat, Int]]]("a(k)"))))
			}))
		values := arg.Have(
			"diagonal coefficients are adic integers",
			"∀x:A. b(x) ∈ R.carrier",
			Derive(func(c *Argument) {
				c.FixAs[A]("x")
				column := c.Have(
					"every entry in this column is an adic integer",
					"∀k:num. a(k, x) ∈ R.carrier",
					By(rows))
				next := c.Have(
					"the adjacent approximations agree in this column",
					"∀k:num. a(k + 1, x, k) = a(k, x, k)",
					By(given))
				c.Show(
					"the column's diagonal is an adic integer",
					bDef.Rw(),
					rDef.Rw(),
					By(column, next, At(AdicDiagonalLimit, l, c.TermAs[Fun[Nat, Fun[Nat, Int]]]("λk:num. a(k, x)"))))
			}))
		off := arg.Have(
			"the diagonal vanishes outside E",
			"∀x:A. x ∉ E ⇒ b(x) = R.zero",
			Derive(func(c *Argument) {
				c.FixAs[A]("x")
				outside := c.Assume()
				c.Do(Funext())
				c.FixAs[Nat]("k")
				c.Show(
					"every term in this column is zero",
					By(rows, bDef, outside))
			}))
		arg.Show(
			"the diagonal belongs to the free module",
			By(given, rDef, bDef, values, off, At(free_module.FiniteFreeModuleMember, R, E, b)))
	}),
})}

// AdicSuccessiveApproximation — let h be a linear map from a finite free
// module over the ℓ-adic integers to a module M that reaches every vector
// of M up to ℓ times a vector of M. Then each vector u of M has a sequence
// of approximations a(n), u being h(a(n)) up to ℓ^n times a vector of M,
// each agreeing with the next at its own level: the residual of a(n) is
// itself h(d) up to ℓ times a vector, and a(n) + ℓ^n d is the next
// approximation, the correction vanishing at level n.
var AdicSuccessiveApproximation = adicSuccessiveApproximationThm{family.Add(registry.ProofEntry{
	Name: "AdicSuccessiveApproximation",
	Key:  "prop_9935f8e87b20cd94",
	Build: family.Sections(Statement{
		Binders: "∀l:num. ∀E:set(A). ∀M:module_ops(num → int, B). ∀h:((A → num → int) → B). ∀u:B.",
		Hypotheses: []string{
			"0 < l",
			"finite(E)",
			"module_homomorphism(adic_integer_ring(l), free_module_record(adic_integer_ring(l), E), M, h)",
			"u ∈ M.carrier",
			"∀v:B. " +
				"    v ∈ M.carrier ⇒ " +
				"    ∃d:(A → num → int). ∃w:B. " +
				"        d ∈ free_module_record(adic_integer_ring(l), E).carrier ∧ " +
				"        w ∈ M.carrier ∧ " +
				"        v = M.add(h(d), M.smul(«generator»(l, 1), w))",
		},
		Conclusion: "∃a:(num → A → num → int). " +
			"    (∀n:num. " +
			"        a(n) ∈ free_module_record(adic_integer_ring(l), E).carrier ∧ " +
			"        (∃w:B. w ∈ M.carrier ∧ u = M.add(h(a(n)), M.smul(«generator»(l, n), w)))) ∧ " +
			"    (∀n:num. ∀x:A. a(n + 1, x, n) = a(n, x, n))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		regrouping := scaledSumRegrouping(ctx)
		stable := freeDigitStability(ctx, primePowerVanishes(ctx))
		return ctx.Theorem(headline, func(
			arg *Argument,
			l *Expr[Nat],
			E *Expr[Set[A]],
			M *Expr[module_record.ModuleOps[Fun[Nat, Int], B]],
			h *Expr[Fun[Fun[A, Fun[Nat, Int]], B]],
			u *Expr[B],
			given Fact,
		) {
			R, rDef := arg.LetAs[module_record.RingOps[Fun[Nat, Int]]]("R", "adic_integer_ring(l)")
			F, fDef := arg.LetAs[module_record.ModuleOps[Fun[Nat, Int], Fun[A, Fun[Nat, Int]]]](
				"F", "free_module_record(R, E)")
			_, pDef := arg.LetAs[Fun[Nat, Fun[Nat, Int]]]("p", "λn:num. «generator»(l, n)")
			q, qDef := arg.LetAs[Fun[Nat, Int]]("q", "«generator»(l, 1)")
			P, pred := arg.LetAs[Fun[Nat, Fun[Fun[A, Fun[Nat, Int]], Bool]]](
				"P",
				"λn:num. λc:(A → num → int). "+
					"    c ∈ F.carrier ∧ (∃w:B. w ∈ M.carrier ∧ u = M.add(h(c), M.smul(p(n), w)))")
			L, link := arg.LetAs[Fun[Nat, Fun[Fun[A, Fun[Nat, Int]], Fun[Fun[A, Fun[Nat, Int]], Bool]]]](
				"L", "λn:num. λc:(A → num → int). λb:(A → num → int). ∀x:A. b(x, n) = c(x, n)")
			linear := arg.Have(
				"the approximating map is linear",
				"module_homomorphism(R, F, M, h)",
				By(given, rDef, fDef))
			modules := arg.Have(
				"source and target are modules",
				"module_on(R, F) ∧ module_on(R, M)",
				By(
					linear,
					At(module_homomorphism.HomSource, R, F, M, h),
					At(module_homomorphism.HomTarget, R, F, M, h)))
			powerLaw := arg.Have(
				"the filtration starts at one and each next power multiplies by q",
				"∀n:num. p(0) = R.one ∧ p(n) ∈ R.carrier ∧ p(n + 1) = R.mul(p(n), q)",
				Derive(func(c *Argument) {
					n := c.FixAs[Nat]("n")
					c.Show(
						"read the integer prime powers inside the adic ring",
						Simp(Fwd(pDef), Fwd(qDef), Fwd(rDef)),
						By(given, At(AdicPrimePowers, l, n)))
				}))
			inQ := arg.Have(
				"the prime, its own first power, is an adic scalar",
				"q ∈ R.carrier",
				By(Normalized, pDef, qDef, powerLaw.At(arg.TermAs[Nat]("1"))))
			fZero := arg.TermAs[Fun[A, Fun[Nat, Int]]]("F.zero")
			fSet := arg.TermAs[Set[Fun[A, Fun[Nat, Int]]]]("F.carrier")
			fAdd := arg.TermAs[Fun[Fun[A, Fun[Nat, Int]], Fun[Fun[A, Fun[Nat, Int]], Fun[A, Fun[Nat, Int]]]]](
				"F.add")
			zeros := arg.Have(
				"zero maps to zero",
				"F.zero ∈ F.carrier ∧ h(F.zero) = M.zero",
				By(
					linear,
					modules,
					At(module.AddMonoidOn, R, F),
					At(comm_monoid.IdentityIn, fSet, fAdd, fZero),
					At(module_homomorphism.HomZero, R, F, M, h)))
			unit := arg.Have(
				"the zeroth power acts by the identity",
				"M.smul(p(0), u) = u ∧ M.add(M.zero, u) = u",
				By(
					Normalized,
					given,
					powerLaw,
					modules,
					At(module.SmulOne, R, M, u),
					At(module.AddMonoidOn, R, M),
					At(
						comm_monoid.LeftIdentityOn,
						arg.TermAs[Set[B]]("M.carrier"),
						arg.TermAs[Fun[B, Fun[B, B]]]("M.add"),
						arg.TermAs[B]("M.zero"),
						u)))
			initial := arg.Have(
				"the zero vector approximates u modulo one",
				"P(0, F.zero)",
				Simp(Fwd(pred)),
				By(given, zeros, unit))
			step := arg.Have(
				"each approximation extends by one digit",
				"∀n:num. ∀c:(A → num → int). P(n, c) ⇒ ∃b:(A → num → int). P(n + 1, b) ∧ L(n, c, b)",
				Derive(func(s *Argument) {
					n := s.FixAs[Nat]("n")
					c := s.FixAs[Fun[A, Fun[Nat, Int]]]("c")
					previous := s.Assume()
					old := s.Have(
						"the approximation has a residual multiple of p(n)",
						"c ∈ F.carrier ∧ (∃v:B. v ∈ M.carrier ∧ u = M.add(h(c), M.smul(p(n), v)))",
						By(pred, previous))
					_, residual := s.ObtainAs[B](
						"choose the old residual",
						"∃v:B. v ∈ M.carrier ∧ u = M.add(h(c), M.smul(p(n), v))",
						By(old))
					d, w, digit := s.Obtain2As[Fun[A, Fun[Nat, Int]], B](
						"lift the residual modulo l by a digit",
						"∃d:(A → num → int). ∃w:B. d ∈ F.carrier ∧ w ∈ M.carrier ∧ v = M.add(h(d), M.smul(q, w))",
						By(given, residual, rDef, fDef, qDef))
					b, bDef := s.LetAs[Fun[A, Fun[Nat, Int]]]("b", "F.add(c, F.smul(p(n), d))")
					s.Do(Witness(b))
					pn := s.TermAs[Fun[Nat, Int]]("p(n)")
					scaled := s.TermAs[Fun[A, Fun[Nat, Int]]]("F.smul(p(n), d)")
					powerAt := s.Have(
						"the correction uses a scalar and its successor",
						"p(n) ∈ R.carrier ∧ p(n + 1) = R.mul(p(n), q)",
						By(powerLaw))
					inScaled := s.Have(
						"the scaled digit lies in the free module",
						"F.smul(p(n), d) ∈ F.carrier",
						By(modules, powerAt, digit, At(module.SmulIn, R, F, pn, d)))
					inB := s.Have(
						"adding the digit gives another coefficient vector",
						"b ∈ F.carrier",
						By(
							Normalized,
							bDef,
							old,
							modules,
							inScaled,
							At(module.AddMonoidOn, R, F),
							At(comm_monoid.OpIn, fSet, fAdd, fZero, c, scaled)))
					images := s.Have(
						"the two summands map into the target",
						"h(c) ∈ M.carrier ∧ h(d) ∈ M.carrier",
						By(
							linear,
							old,
							digit,
							At(module_homomorphism.HomIn, R, F, M, h, c),
							At(module_homomorphism.HomIn, R, F, M, h, d)))
					image := s.Have(
						"linearity evaluates the corrected vector",
						"h(b) = M.add(h(c), M.smul(p(n), h(d)))",
						By(
							Normalized,
							bDef,
							linear,
							old,
							digit,
							inScaled,
							powerAt,
							At(module_homomorphism.HomAdd, R, F, M, h, c, scaled),
							At(module_homomorphism.HomSmul, R, F, M, h, pn, d)))
					next := s.Have(
						"one more factor of the prime divides the new residual",
						"u = M.add(h(b), M.smul(p(n + 1), w))",
						By(
							modules,
							powerAt,
							inQ,
							residual,
							digit,
							images,
							image,
							At(regrouping, R, M, pn, q, s.TermAs[B]("h(c)"), s.TermAs[B]("h(d)"), w)))
					matches := s.Have(
						"the corrected vector still agrees at the previous level",
						"L(n, c, b)",
						link.Rw(),
						bDef.Rw(),
						pDef.Rw(),
						fDef.Rw(),
						rDef.Rw(),
						Derive(func(t *Argument) {
							x := t.FixAs[A]("x")
							t.Show(
								"the scaled digit is zero at level n",
								By(given, old, At(stable, l, n, E, c, d, x)))
						}))
					s.Show(
						"the corrected coefficients and the new residual satisfy the recurrence",
						By(matches, pred, inB, digit, next))
				}))
			a, path := arg.ObtainAs[Fun[Nat, Fun[A, Fun[Nat, Int]]]](
				"choose a compatible sequence of approximations",
				"∃a:(num → A → num → int). a(0) = F.zero ∧ (∀n:num. P(n, a(n)) ∧ L(n, a(n), a(n + 1)))",
				By(initial, step, At(nat_arith.DependentChoice, P, L, fZero)))
			arg.Show(
				"each approximation has a divisible residual and compatible coefficients",
				Witness(a),
				By(path, pred, link, pDef, rDef, fDef))
		})
	}),
})}

// scaledSumRegrouping — in a module, u + a(e + b v) regroups as
// (u + a e) + (a b) v: the outer scalar distributes and the sum reassociates.
func scaledSumRegrouping(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀a b:A. ∀u e v:B.",
		Hypotheses: []string{
			"module_on(R, M)",
			"a ∈ R.carrier",
			"b ∈ R.carrier",
			"u ∈ M.carrier",
			"e ∈ M.carrier",
			"v ∈ M.carrier",
		},
		Conclusion: "M.add(u, M.smul(a, M.add(e, M.smul(b, v)))) = " +
			"M.add(M.add(u, M.smul(a, e)), M.smul(R.mul(a, b), v))",
	}, func(
		arg *Argument,
		R *Expr[module_record.RingOps[A]],
		M *Expr[module_record.ModuleOps[A, B]],
		a *Expr[A],
		b *Expr[A],
		u *Expr[B],
		e *Expr[B],
		v *Expr[B],
		given Fact,
	) {
		bv := arg.TermAs[B]("M.smul(b, v)")
		ae := arg.TermAs[B]("M.smul(a, e)")
		abv := arg.TermAs[B]("M.smul(a, M.smul(b, v))")
		inside := arg.Have(
			"both scaled summands lie in the module",
			"M.smul(b, v) ∈ M.carrier ∧ M.smul(a, e) ∈ M.carrier",
			By(given, At(module.SmulIn, R, M, b, v), At(module.SmulIn, R, M, a, e)))
		nested := arg.Have(
			"the twice scaled remainder lies in the module",
			"M.smul(a, M.smul(b, v)) ∈ M.carrier",
			By(given, inside, At(module.SmulIn, R, M, a, bv)))
		arg.Show(
			"distribute the outer scalar and reassociate the sum",
			By(
				given,
				inside,
				nested,
				At(module.SmulAddLeft, R, M, a, e, bv),
				At(module.SmulMul, R, M, a, b, v),
				At(module.AddMonoidOn, R, M),
				At(
					comm_monoid.AssocOn,
					arg.TermAs[Set[B]]("M.carrier"),
					arg.TermAs[Fun[B, Fun[B, B]]]("M.add"),
					arg.TermAs[B]("M.zero"),
					u,
					ae,
					abv)))
	})
}

// primePowerVanishes — in the free module over the ℓ-adic integers, ℓ^k
// times any vector vanishes at level k in every coordinate.
func primePowerVanishes(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀l k:num. ∀E:set(A). ∀d:(A → num → int). ∀x:A.",
		Hypotheses: []string{"0 < l"},
		Conclusion: "free_module_record(adic_integer_ring(l), E).smul(«generator»(l, k), d, x, k) = 0",
	}, func(
		arg *Argument,
		l *Expr[Nat],
		k *Expr[Nat],
		E *Expr[Set[A]],
		d *Expr[Fun[A, Fun[Nat, Int]]],
		x *Expr[A],
		given Fact,
	) {
		p := arg.TermAs[Fun[Nat, Int]]("«generator»(l, k)")
		dval := arg.TermAs[Fun[Nat, Int]]("d(x)")
		vanishes := arg.Have(
			"the scalar vanishes at level k",
			"«generator»(l, k, k) = 0",
			By(given, At(AdicPrimePowers, l, k)))
		arg.Show(
			"a zero factor gives zero residue",
			Simp(
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(module_record.ModSmulDef),
				Fwd(function_module.FunSmulDef)),
			By(
				vanishes,
				At(AdicIntegerCoordinates, l, k, p, dval),
				At(int_real_lift.MulLeftZero, arg.TermAs[Int]("d(x, k)")),
				At(int_div_rem.ZeroRem, arg.TermAs[Int]("«power»(l, k)"))))
	})
}

// freeDigitStability — adding ℓ^n times a vector to a vector of the finite
// free module leaves its residues at level n unchanged.
func freeDigitStability(ctx *Script, vanishes *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀l n:num. ∀E:set(A). ∀a d:(A → num → int). ∀x:A.",
		Hypotheses: []string{
			"0 < l",
			"finite(E)",
			"a ∈ free_module_record(adic_integer_ring(l), E).carrier",
		},
		Conclusion: "free_module_record(adic_integer_ring(l), E).add(a, " +
			"    free_module_record(adic_integer_ring(l), E).smul(«generator»(l, n), d), " +
			"    x, " +
			"    n) = " +
			"a(x, n)",
	}, func(
		arg *Argument,
		l *Expr[Nat],
		n *Expr[Nat],
		E *Expr[Set[A]],
		a *Expr[Fun[A, Fun[Nat, Int]]],
		d *Expr[Fun[A, Fun[Nat, Int]]],
		x *Expr[A],
		given Fact,
	) {
		R := arg.TermAs[module_record.RingOps[Fun[Nat, Int]]]("adic_integer_ring(l)")
		val := arg.TermAs[Fun[Nat, Int]]("a(x)")
		zero := arg.TermAs[Nat]("0")
		coefficient := arg.Have(
			"the old coefficient is an adic integer",
			"a(x) ∈ adic_integer_ring(l).carrier",
			By(given, At(free_module.FiniteFreeModuleMember, R, E, a)))
		index := arg.Have(
			"adding no levels does not change the index",
			"n + 0 = n",
			ByArith())
		reduced := arg.Have(
			"the old residue is already reduced",
			"rem(a(x, n), «power»(l, n)) = a(x, n)",
			By(Normalized, coefficient, index, At(AdicIntegerCompatibility, l, n, zero, val)))
		p := arg.TermAs[Fun[Nat, Int]]("«generator»(l, n)")
		w := arg.TermAs[Fun[A, Fun[Nat, Int]]](
			"free_module_record(adic_integer_ring(l), E).smul(«generator»(l, n), d)")
		wval := arg.TermAs[Fun[Nat, Int]](
			"free_module_record(adic_integer_ring(l), E).smul(«generator»(l, n), d, x)")
		killed := arg.Have(
			"the correction has zero n-th residue",
			"free_module_record(adic_integer_ring(l), E).smul(«generator»(l, n), d, x, n) = 0",
			By(given, At(vanishes, l, n, E, d, x)))
		arg.Show(
			"adding the correction leaves the old residue unchanged",
			By(
				killed,
				reduced,
				At(free_module.FreeModulePointwise, R, E, a, w, p, x),
				At(AdicIntegerCoordinates, l, n, val, wval),
				At(int_real_lift.AddRightIdentity, arg.TermAs[Int]("a(x, n)"))))
	})
}
