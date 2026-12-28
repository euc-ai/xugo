// soft_bound.go — a tensor functional is bounded by a soft maximum: at a nonzero tensor on a
// nonempty set of sites of the plane it is at most M plus the width w times the logarithm of the
// sum, over the nonzero coefficients, of exp((ν − M) / w); first for integral coefficients, then
// over the field, and for an integral tensor whose legs are placed at the sites.
//
// A tensor functional at the sum of two tensors of one format.

package tensor_functional

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralTensorSoftBound — at a nonzero tensor on a nonempty set S of sites
// of the plane whose coefficients are integral, a tensor functional is at most
// M plus the width w of S times the logarithm of the sum, over the nonzero
// coefficients c, of exp((ν(c) − M) / w), for any M above every ν(c): the soft
// maximum of the ν of the coefficients. By induction on the support: the
// tensor is the sum of the tensor with one coefficient set to zero and the
// tensor that keeps that coefficient alone; a sum is an integral restriction
// of the direct sum, so its value is at most the soft maximum of the two
// values; and the one-coefficient tensor comes from the scalar by integral maps
// with entries zero and one, so its value is at most ν of the coefficient.
var IntegralTensorSoftBound = integralTensorSoftBoundThm{family.Add(registry.ProofEntry{
	Name: "IntegralTensorSoftBound",
	Key:  "prop_82b7abcba96b5adb",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(A, num → real). " +
			"∀M:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(«integers», S, T)",
			"site_nonzero(field_ring(K), T)",
			"∀y:((num → real) → num → num). T.coeff(y) ≠ K.zero ⇒ ν(T.coeff(y)) ≤ M",
		},
		Conclusion: "p(T) ≤ " +
			"M + plane_width(S) * log(Σ_{y∈«support»} exp((ν(T.coeff(y)) - M) / plane_width(S)))",
		Abbrev: Abbrev{
			{Name: "support", Text: "{y:(num → real) → num → num | T.coeff(y) ≠ K.zero}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		overField := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(num → real). ∀T:site_tensor(A, num → real).",
			Hypotheses: []string{"site_tensor_on(«integers», S, T)"},
			Conclusion: "site_tensor_on(field_ring(K), S, T)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S *Expr[Set[Fun[Nat, Real]]],
			T *Expr[SiteTensor[A, Fun[Nat, Real]]],
			integral Fact,
		) {
			a.Show(
				"an integral coefficient lies in the field, and the two rings have one zero",
				By(integral, site_tensor.SiteTensorOnDef))
		})
		zeroOut := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀S:set(num → real). " +
				"∀T:site_tensor(A, num → real). " +
				"∀P:(((num → real) → num → num) → bool).",
			Hypotheses: []string{"comm_ring_on(«integers»)", "site_tensor_on(«integers», S, T)"},
			Conclusion: "site_tensor_on(«integers», " +
				"    S, " +
				"    site_tensor_of(T.labels, λy:(num → real) → num → num. COND(P(y), T.coeff(y), K.zero)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S *Expr[Set[Fun[Nat, Real]]],
			T *Expr[SiteTensor[A, Fun[Nat, Real]]],
			P *Expr[Set[Fun2[Fun[Nat, Real], Nat, Nat]]],
			ring, integral Fact,
		) {
			on := a.Conjuncts(
				a.Unfolded(integral, site_tensor.SiteTensorOnDef),
				"S is finite",
				"each site carries finitely many labels",
				"the sites off S carry the one label",
				"the coefficients at the choices of labels are integral",
				"the other coefficients vanish")
			a.Show(
				"zeroing coefficients keeps the labels, and zero is integral",
				Unfold(site_tensor.SiteTensorOnDef),
				By(on[0], on[1], on[2], on[3], on[4], comm_ring.ZeroIn.Read(ring)))
		})
		sumBound := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀S:set(num → real). " +
				"∀T U:site_tensor(A, num → real).",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"S ⊆ vec_plane",
				"S ≠ ∅",
				"site_tensor_on(«integers», S, T)",
				"site_tensor_on(«integers», S, U)",
				"T.labels = U.labels",
				"site_nonzero(field_ring(K), T)",
				"site_nonzero(field_ring(K), U)",
				"site_nonzero(field_ring(K), site_sum(field_ring(K), T, U))",
			},
			Conclusion: "p(site_sum(field_ring(K), T, U)) ≤ local_tensor_soft(plane_width(S), p(T), p(U))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			S *Expr[Set[Fun[Nat, Real]]],
			T, U *Expr[SiteTensor[A, Fun[Nat, Real]]],
			functional, plane, sNonempty, integralT, integralU, sameFormat, nonzeroT, nonzeroU, nonzeroSum Fact,
		) {
			ring := a.Have(
				"the integral elements form a ring",
				"comm_ring_on(«integers»)",
				By(TensorFunctionalValuation.Read(functional), ultrametric_log_abs.IntegralElementsRing))
			sumInt := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_sum(«integers», T, U)")
			directInt := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_direct_sum(«integers», S, T, U)")
			sum := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_sum(field_ring(K), T, U)")
			direct := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_direct_sum(field_ring(K), S, T, U)")
			restriction := a.Have(
				"over the integral elements the sum is a restriction of the direct sum",
				"site_restriction(«integers», S, site_sum(«integers», T, U), site_direct_sum(«integers», S, T, U))",
				By(sNonempty, sameFormat, integralT, integralU, site_tensor.SumBelowDirectSum.Read(ring)))
			sameOps := a.Have(
				"the sum and the direct sum read only the addition and the zero, which the two rings share",
				"site_sum(«integers», T, U) = site_sum(field_ring(K), T, U) ∧ "+
					"site_direct_sum(«integers», S, T, U) = site_direct_sum(field_ring(K), S, T, U)",
				By(
					site_tensor.RestrictRingOperations.At[A, Fun[Nat, Real]](
						a.TermAs[RingOps[A]]("field_ring(K)"),
						a.TermAs[Set[A]]("«integral»"))))
			integral := a.Have(
				"so the sum is an integral restriction of the direct sum",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    {0}, "+
					"    λe:num. site_sum(field_ring(K), T, U), "+
					"    λe:num. site_direct_sum(field_ring(K), S, T, U))",
				By(sameOps, restriction, IntegralRestrictionSimultaneous))
			overK := a.Have(
				"all four are tensors on S over the field",
				"site_tensor_on(field_ring(K), S, T) ∧ "+
					"site_tensor_on(field_ring(K), S, U) ∧ "+
					"site_tensor_on(field_ring(K), S, site_sum(field_ring(K), T, U)) ∧ "+
					"site_tensor_on(field_ring(K), S, site_direct_sum(field_ring(K), S, T, U))",
				By(
					sameOps,
					integralT,
					integralU,
					restriction,
					At(ctx.AtTypeVars(overField, TypeBinder.BindA[A]()), K, ν, S, T),
					At(ctx.AtTypeVars(overField, TypeBinder.BindA[A]()), K, ν, S, U),
					At(ctx.AtTypeVars(overField, TypeBinder.BindA[A]()), K, ν, S, sum),
					At(ctx.AtTypeVars(overField, TypeBinder.BindA[A]()), K, ν, S, direct),
					site_tensor.RestrictionOn.Read(ring).At(S, sumInt, directInt),
					site_tensor.DirectSumOn.Read(ring).At(S, T, U)))
			directNonzero := a.Have(
				"the direct sum is nonzero, being a source of the nonzero sum",
				"site_nonzero(field_ring(K), site_direct_sum(field_ring(K), S, T, U))",
				By(
					nonzeroSum,
					sameOps,
					restriction,
					site_tensor.RestrictionNonzero.Read(ring).At(S, sumInt, directInt),
					IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν)))
			a.Show(
				"p does not increase from the direct sum to the sum, and is the soft maximum at the direct sum",
				By(
					Normalized,
					TensorFunctionalRestriction.Read(functional).At(S, sum, direct),
					TensorFunctionalDirectSum.Read(functional).At(S, T, U),
					plane,
					sNonempty,
					nonzeroT,
					nonzeroU,
					nonzeroSum,
					directNonzero,
					overK,
					integral))
		})
		entryBound := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀S:set(num → real). " +
				"∀T:site_tensor(A, num → real). " +
				"∀a:((num → real) → num → num).",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"S ⊆ vec_plane",
				"S ≠ ∅",
				"site_tensor_on(«integers», S, T)",
				"T.coeff(a) ≠ K.zero",
				"∀y:((num → real) → num → num). y ≠ a ⇒ T.coeff(y) = K.zero",
			},
			Conclusion: "p(T) ≤ ν(T.coeff(a))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			S *Expr[Set[Fun[Nat, Real]]],
			T *Expr[SiteTensor[A, Fun[Nat, Real]]],
			a *Arrow2[Fun[Nat, Real], Nat, Nat],
			functional, plane, sNonempty, integralT, nonzeroAtA, offA Fact,
		) {
			ring := arg.Have(
				"the integral elements form a ring",
				"comm_ring_on(«integers»)",
				By(TensorFunctionalValuation.Read(functional), ultrametric_log_abs.IntegralElementsRing))
			integers := arg.TermAs[RingOps[A]]("«integers»")
			origin := arg.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:num → real. λk:num. 0")
			scalar := arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scalar(«integers», T.coeff(a))")
			scalarK := arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scalar(field_ring(K), T.coeff(a))")
			choices := arg.TermAs[Set[Fun2[Fun[Nat, Real], Nat, Nat]]](
				"indexed_functions(S, λs:num → real. λk:num. 0, λs:num → real. {λk:num. 0})")
			aChoice := arg.Have(
				"a is a choice of T's labels, its coefficient not being zero",
				"a ∈ indexed_functions(S, λs:num → real. λk:num. 0, T.labels)",
				By(
					nonzeroAtA,
					integralT,
					At(
						site_tensor.OnOffChoiceZero.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]()),
						integers,
						S,
						T,
						a),
					module_record.RestrictRingDef))
			aIntegral := arg.Have(
				"T's coefficient at a is integral",
				"T.coeff(a) ∈ «integral»",
				By(integralT, site_tensor.OnCoeffIn.Read(ring).At(S, T, a), module_record.RestrictRingDef))
			finiteS := arg.Have(
				"S is finite",
				"finite(S)",
				By(integralT, site_tensor.OnFinite))
			zeroIntegral := arg.Have(
				"zero is integral",
				"K.zero ∈ «integral»",
				By(comm_ring.ZeroIn.Read(ring)))
			originChoice := arg.Have(
				"the scalar has the one choice of labels, λk. 0 at every site",
				"(λs:num → real. λk:num. 0) ∈ "+
					"indexed_functions(S, λs:num → real. λk:num. 0, λs:num → real. {λk:num. 0})",
				BySets(At(
					indexed_functions.IndexedFunctionsDef.Inst(
						TypeBinder.BindA[Fun[Nat, Nat]](), TypeBinder.BindI[Fun[Nat, Real]]()),
					S,
					origin,
					arg.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Bool]]("λs:num → real. {λk:num. 0}"))))
			finiteChoices := arg.Have(
				"and finitely many of them",
				"finite(indexed_functions(S, λs:num → real. λk:num. 0, λs:num → real. {λk:num. 0}))",
				ByIndex(finiteS, finite_set.FiniteSing))
			offScalar := arg.Have(
				"the scalar vanishes off its one choice",
				Statement{
					Binders: "∀y:(num → real) → num → num.",
					Hypotheses: []string{
						"y ∉ indexed_functions(S, λs:(num → real). λk:num. 0, λs:(num → real). {λk:num. 0})",
					},
					Conclusion: "COND(y = λs:(num → real). λk:num. 0, T.coeff(a), K.zero) = K.zero",
				},
				By(originChoice))
			onScalar := arg.Have(
				"and its coefficients, T(a) and zero, are integral",
				Statement{
					Binders: "∀y:(num → real) → num → num.",
					Hypotheses: []string{
						"y ∈ indexed_functions(S, λs:(num → real). λk:num. 0, λs:(num → real). {λk:num. 0})",
					},
					Conclusion: "COND(y = λs:(num → real). λk:num. 0, T.coeff(a), K.zero) ∈ «integral»",
				},
				By(zeroIntegral, aIntegral))
			scalarOn := arg.Have(
				"so the scalar T(a) is a tensor on S with an integral coefficient",
				"site_tensor_on(«integers», S, site_scalar(«integers», T.coeff(a)))",
				Unfold(site_tensor.SiteTensorOnDef),
				By(finiteS, finite_set.FiniteSing, offScalar, onScalar))
			entries := arg.Have(
				"the matrices that send the one label to a's label have entries zero and one",
				"∀s:num → real. ∀v u:num → num. COND(v = a(s), K.one, K.zero) ∈ «integral»",
				By(comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring), module_record.RestrictRingDef))
			formula := arg.Have(
				"T's coefficient at y is the product of the entries at y times the scalar",
				Statement{
					Binders:    "∀y:((num → real) → num → num).",
					Hypotheses: []string{"y ∈ indexed_functions(S, λs:num → real. λk:num. 0, T.labels)"},
					Conclusion: "T.coeff(y) = " +
						"module_sum(K.add, " +
						"    K.zero, " +
						"    indexed_functions(S, λs:num → real. λk:num. 0, λs:num → real. {λk:num. 0}), " +
						"    λz:((num → real) → num → num). " +
						"        module_sum(K.mul, K.one, S, λs:num → real. COND(y(s) = a(s), K.one, K.zero)) * " +
						"        COND(z = (λs:num → real. λk:num. 0), T.coeff(a), K.zero))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					yChoice := b.Assume()
					b.Cases(b.Term("y = a"))
					b.When(
						"at a every entry is one and the sum keeps the scalar's coefficient",
						func(c *Argument, isA Fact) {
							c.Do(isA.Rw())
							ones := c.Have(
								"the product of the entries is one",
								"module_sum(K.mul, K.one, S, λs:num → real. K.one) = K.one",
								By(finiteS, finite_sum.ModuleSumIdentity.Read(comm_ring.MulMonoidOn.Read(ring))))
							c.Do(ones.Rw())
							c.Show(
								"so the sum over the one choice is T(a)",
								By(
									finiteChoices,
									originChoice,
									aIntegral,
									zeroIntegral,
									comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring)),
									finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(ring)).At(
										choices,
										origin,
										c.TermAs[Fun[Fun2[Fun[Nat, Real], Nat, Nat], A]](
											"λz:((num → real) → num → num). "+
												"    K.one * COND(z = (λs:num → real. λk:num. 0), T.coeff(a), K.zero)"))))
						})
					b.Otherwise(
						"off a some entry is zero, and T's coefficient is zero",
						func(c *Argument, other Fact) {
							t, apart := c.ObtainAs[Fun[Nat, Real]](
								"a site of S where y and a differ",
								"∃t:num → real. t ∈ S ∧ y(t) ≠ a(t)",
								ByIndex(other, yChoice, aChoice))
							noWeight := c.Have(
								"the product of the entries has the zero factor at t",
								"module_sum(K.mul, K.one, S, λs:num → real. COND(y(s) = a(s), K.one, K.zero)) = K.zero",
								By(
									finiteS,
									apart,
									comm_ring.OneIn.Read(ring),
									comm_ring.ZeroIn.Read(ring),
									comm_ring.MulLeftZeroOn.Read(ring),
									finite_sum.ModuleSumAbsorbing.Read(comm_ring.MulMonoidOn.Read(ring)).At(
										S,
										t,
										c.TermAs[A]("K.zero"),
										c.TermAs[Fun[Fun[Nat, Real], A]](
											"λs:num → real. COND(y(s) = a(s), K.one, K.zero)"))))
							c.Do(noWeight.Rw())
							zeroTerms := c.Have(
								"so every term of the sum is zero",
								"∀z:(num → real) → num → num. "+
									"    K.zero * COND(z = (λs:num → real. λk:num. 0), T.coeff(a), K.zero) = K.zero",
								By(aIntegral, zeroIntegral, comm_ring.MulLeftZeroOn.Read(ring)))
							c.Show(
								"and the sum is zero, which is T's coefficient off a",
								By(
									finiteChoices,
									other,
									offA.At(y),
									zeroTerms,
									finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(ring)).At(
										choices,
										c.TermAs[Fun[Fun2[Fun[Nat, Real], Nat, Nat], A]](
											"λz:((num → real) → num → num). "+
												"    K.zero * COND(z = (λs:num → real. λk:num. 0), T.coeff(a), K.zero)"))))
						})
				}))
			restriction := arg.Have(
				"so T comes from the scalar by integral maps at every site",
				"site_restriction(«integers», S, T, site_scalar(«integers», T.coeff(a)))",
				By(
					integralT,
					scalarOn,
					entries,
					formula,
					site_tensor.RestrictionByMatricesEverySite.Read(ring).At(
						S,
						T,
						scalar,
						arg.TermAs[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat], A]](
							"λs:num → real. λv u:num → num. COND(v = a(s), K.one, K.zero)"))))
			// A scalar's sites occur in none of its arguments, so the claim names their type.
			sameScalar := arg.Have(
				"the scalar reads only the zero, which the two rings share, and its coefficient is T(a)",
				"site_scalar⟨B:num → real⟩(«integers», T.coeff(a)) = site_scalar(field_ring(K), T.coeff(a)) ∧ "+
					"site_scalar⟨B:num → real⟩(field_ring(K), T.coeff(a)).coeff(λs:num → real. λk:num. 0) = T.coeff(a)",
				By(site_tensor.SiteScalarDef, site_tensor.SiteCoeffDef, module_record.RestrictRingDef))
			integral := arg.Have(
				"so T is an integral restriction of the scalar",
				"simultaneous_restriction(K, ν, S, {0}, λe:num. T, λe:num. site_scalar(field_ring(K), T.coeff(a)))",
				By(sameScalar, restriction, IntegralRestrictionSimultaneous))
			overK := arg.Have(
				"both are tensors on S over the field",
				"site_tensor_on(field_ring(K), S, T) ∧ "+
					"site_tensor_on(field_ring(K), S, site_scalar(field_ring(K), T.coeff(a)))",
				By(
					sameScalar,
					integralT,
					scalarOn,
					At(ctx.AtTypeVars(overField, TypeBinder.BindA[A]()), K, ν, S, T),
					At(ctx.AtTypeVars(overField, TypeBinder.BindA[A]()), K, ν, S, scalarK)))
			arg.Show(
				"p does not increase from the scalar to T, and is ν at the scalar",
				By(
					nonzeroAtA,
					sNonempty,
					TensorFunctionalScalar.Read(functional).AsFact().At(arg.TermAs[A]("T.coeff(a)")),
					TensorFunctionalRestriction.Read(functional).At(S, T, scalarK),
					plane,
					sameScalar,
					aIntegral,
					overK,
					integral,
					site_tensor.SiteNonzeroDef))
		})
		softMono := ctx.Lemma(Statement{
			Binders:    "∀w x y u v:real.",
			Hypotheses: []string{"&0 ≤ w", "x ≤ u", "y ≤ v"},
			Conclusion: "local_tensor_soft(w, x, y) ≤ local_tensor_soft(w, u, v)",
		}, func(a *Argument, w, x, y, u, v *Expr[Real], wide, belowX, belowY Fact) {
			a.Do(Unfold(tensor_local_price.LocalTensorSoftDef))
			a.Cases(a.Term("w = &0"))
			a.When(
				"at width zero the soft maximum is the maximum",
				func(b *Argument, zero Fact) {
					b.Show(
						"and the maximum does not decrease",
						By(zero, belowX, belowY, real_sup_inf.MaxLessEq, real_sup_inf.LessEqMax))
				})
			a.Otherwise(
				"at a positive width it is w log(exp(x / w) + exp(y / w)), and every step keeps the order",
				func(b *Argument, nonzero Fact) {
					positive := b.Have(
						"the width is positive",
						"&0 < w",
						ByArith(nonzero, wide))
					quotients := b.Have(
						"dividing by w keeps the order",
						"x / w ≤ u / w ∧ y / w ≤ v / w",
						ByArith(belowX, belowY, positive))
					exps := b.Have(
						"so does exp",
						"exp(x / w) ≤ exp(u / w) ∧ exp(y / w) ≤ exp(v / w)",
						By(quotients, real_exp_log.ExpLessIff, real_order_ring.NotLessEq))
					logs := b.Have(
						"and log",
						"log(exp(x / w) + exp(y / w)) ≤ log(exp(u / w) + exp(v / w))",
						ByArith(
							exps,
							real_exp_log.LogLessIff.At(
								b.TermAs[Real]("exp(u / w) + exp(v / w)"), b.TermAs[Real]("exp(x / w) + exp(y / w)")),
							real_exp_log.ExpPositive,
							real_order_ring.NotLessEq))
					b.Show(
						"and multiplying by w > 0",
						ByArith(nonzero, logs, positive))
				})
		})
		softLogSum := ctx.Lemma(Statement{
			Binders:    "∀w M a b:real.",
			Hypotheses: []string{"&0 < a", "&0 < b"},
			Conclusion: "local_tensor_soft(w, M + w * log(a), M + w * log(b)) = M + w * log(a + b)",
		}, func(arg *Argument, w, M, a, b *Expr[Real], h Fact) {
			positive := arg.Conjuncts(
				h,
				"a is positive",
				"b is positive")
			arg.Do(Unfold(tensor_local_price.LocalTensorSoftDef))
			arg.Cases(arg.Term("w = &0"))
			arg.When(
				"at width zero both sides are M",
				func(c *Argument, zero Fact) {
					c.Do(zero.Rw())
					c.Show(
						"the maximum of M and M is M",
						ByArith(real_sup_inf.RealMaxDef))
				})
			arg.Otherwise(
				"at a nonzero width exp(M / w) factors out of the sum",
				func(c *Argument, nonzero Fact) {
					quotients := c.Conjuncts(
						c.Have(
							"dividing by w",
							"(M + w * log(a)) / w = M / w + log(a) ∧ (M + w * log(b)) / w = M / w + log(b)",
							ByArith(nonzero)),
						"the first quotient",
						"the second quotient")
					c.Do(quotients[0].Rw(), quotients[1].Rw())
					logsBack := c.Conjuncts(
						c.Have(
							"exp undoes log at positive numbers",
							"exp(log(a)) = a ∧ exp(log(b)) = b",
							By(positive[0], positive[1], real_exp_log.ExpLog)),
						"at a",
						"at b")
					factored := c.Have(
						"so the sum of exponentials is exp(M / w) times a + b",
						"exp(M / w + log(a)) + exp(M / w + log(b)) = exp(M / w) * (a + b)",
						Simp(Fwd(real_exp_log.ExpAdd)),
						logsBack[0].Rw(),
						logsBack[1].Rw(),
						ByArith())
					logged := c.Have(
						"and its logarithm is M / w + log(a + b)",
						"log(exp(M / w) * (a + b)) = M / w + log(a + b)",
						ByArith(
							positive[0],
							positive[1],
							real_exp_log.LogMul.At(c.TermAs[Real]("exp(M / w)"), c.TermAs[Real]("a + b")),
							real_exp_log.LogExp,
							real_exp_log.ExpPositive))
					c.Show(
						"multiplying by w gives M + w log(a + b)",
						factored.Rw(),
						logged.Rw(),
						ByArith(nonzero))
				})
		})
		termForm := ctx.Lemma(Statement{
			Binders:    "∀w M v:real.",
			Hypotheses: []string{"v ≤ M"},
			Conclusion: "v ≤ M + w * log(exp((v - M) / w))",
		}, func(a *Argument, w, M, v *Expr[Real], below Fact) {
			a.Do(Simp(Fwd(real_exp_log.LogExp)))
			a.Cases(a.Term("w = &0"))
			a.When(
				"at width zero the right side is M",
				func(b *Argument, zero Fact) {
					b.Show(
						"which is at least v",
						ByArith(zero, below))
				})
			a.Otherwise(
				"at a nonzero width it is v itself",
				func(b *Argument, nonzero Fact) {
					b.Show(
						"as w (v − M) / w = v − M",
						ByArith(nonzero, below))
				})
		})
		supportInduction := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀S:set(num → real). " +
				"∀M:real. " +
				"∀Y:set((num → real) → num → num).",
			Hypotheses: []string{"tensor_functional(K, ν, p)", "S ⊆ vec_plane", "S ≠ ∅", "finite(Y)"},
			Conclusion: "∀T:site_tensor(A, num → real). " +
				"    site_tensor_on(«integers», S, T) ∧ " +
				"    {y:(num → real) → num → num | T.coeff(y) ≠ K.zero} = Y ∧ " +
				"    site_nonzero(field_ring(K), T) ∧ " +
				"    (∀y:((num → real) → num → num). T.coeff(y) ≠ K.zero ⇒ ν(T.coeff(y)) ≤ M) ⇒ " +
				"    p(T) ≤ M + plane_width(S) * log(Σ_{y∈Y} exp((ν(T.coeff(y)) - M) / plane_width(S)))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			S *Expr[Set[Fun[Nat, Real]]],
			M *Expr[Real],
			Y *Expr[Set[Fun2[Fun[Nat, Real], Nat, Nat]]],
			functional, plane, sNonempty, finiteY Fact,
		) {
			width := arg.TermAs[Real]("plane_width(S)")
			arg.Show(
				"by induction on the support, adding one choice of labels at a time",
				ByInduction(finite_set.FiniteInductFresh.Inst[Fun2[Fun[Nat, Real], Nat, Nat]](), finiteY,
					Case(
						"no nonzero tensor has an empty support",
						Derive(func(b *Argument) {
							b.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
							base := b.Conjuncts(
								b.Assume(),
								"T has integral coefficients",
								"its support is empty",
								"T is nonzero",
								"the coefficients have ν at most M")
							b.Show(
								"a nonzero tensor has a nonzero coefficient",
								BySets(base[1], b.Unfolded(base[2], site_tensor.SiteNonzeroDef)))
						})),
					Case(
						"a tensor whose support gains the choice x is the tensor without it plus its entry at x",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("x")
							b.FixAs[Set[Fun2[Fun[Nat, Real], Nat, Nat]]]("W")
							step := b.Conjuncts(
								b.Assume(),
								"the bound holds on W",
								"x is new",
								"W is finite")
							T := b.FixAs[SiteTensor[A, Fun[Nat, Real]]]("T")
							tensor := b.Conjuncts(
								b.Assume(),
								"T has integral coefficients",
								"its support is x with W",
								"T is nonzero",
								"the coefficients have ν at most M")
							ring := b.Have(
								"the integral elements form a ring",
								"comm_ring_on(«integers»)",
								By(TensorFunctionalValuation.Read(functional), ultrametric_log_abs.IntegralElementsRing))
							support := b.Have(
								"T is nonzero at x, and nonzero exactly at x and on W",
								"T.coeff(x) ≠ K.zero ∧ (∀y:(num → real) → num → num. T.coeff(y) ≠ K.zero ⇔ y = x ∨ y ∈ W)",
								BySets(tensor[1]))
							xValue := b.TermAs[Real]("ν(T.coeff(x))")
							b.Cases(b.Term("W = ∅"))
							b.When(
								"with W empty T has the one entry at x",
								func(c *Argument, empty Fact) {
									single := c.Have(
										"T vanishes off x",
										"∀y:(num → real) → num → num. y ≠ x ⇒ T.coeff(y) = K.zero",
										By(empty, support, set_basic.NotInEmpty))
									atEntry := c.Have(
										"so p(T) is at most ν(T(x))",
										"p(T) ≤ ν(T.coeff(x))",
										By(
											sNonempty,
											single,
											plane,
											support,
											tensor[0],
											functional,
											At(ctx.AtTypeVars(entryBound, TypeBinder.BindA[A]()), K, ν, p, S, T, x)))
									oneTerm := c.Have(
										"and the sum has the one term at x",
										"Σ_{y∈insert(x, W)} exp((ν(T.coeff(y)) - M) / plane_width(S)) = "+
											"exp((ν(T.coeff(x)) - M) / plane_width(S))",
										ByArith(empty, real_sum.Clauses, finite_set.FiniteRules, set_basic.NotInEmpty))
									c.Show(
										"which is the bound at the one term",
										ByArith(tensor[3].At(x), oneTerm, atEntry, support, At(termForm, width, M, xValue)))
								})
							b.Otherwise(
								"with W nonempty T is the rest plus the entry at x",
								func(c *Argument, nonempty Fact) {
									U, rest := c.LetAs[SiteTensor[A, Fun[Nat, Real]]](
										"U", "site_tensor_of(T.labels, λy:(num → real) → num → num. COND(y ≠ x, T.coeff(y), K.zero))")
									V, entry := c.LetAs[SiteTensor[A, Fun[Nat, Real]]](
										"V", "site_tensor_of(T.labels, λy:(num → real) → num → num. COND(y = x, T.coeff(y), K.zero))")
									integralParts := c.Conjuncts(
										c.Have(
											"both have integral coefficients",
											"site_tensor_on(«integers», S, U) ∧ site_tensor_on(«integers», S, V)",
											By(
												ring,
												rest,
												entry,
												tensor[0],
												At(
													ctx.AtTypeVars(zeroOut, TypeBinder.BindA[A]()),
													K,
													ν,
													S,
													T,
													c.TermAs[Set[Fun2[Fun[Nat, Real], Nat, Nat]]]("λy:(num → real) → num → num. y ≠ x")),
												At(
													ctx.AtTypeVars(zeroOut, TypeBinder.BindA[A]()),
													K,
													ν,
													S,
													T,
													c.TermAs[Set[Fun2[Fun[Nat, Real], Nat, Nat]]]("λy:(num → real) → num → num. y = x")))),
										"U has integral coefficients",
										"V has integral coefficients")
									parts := c.Conjuncts(
										c.Have(
											"both have T's labels, U keeps T's coefficients off x and V at x",
											"U.labels = T.labels ∧ "+
												"V.labels = T.labels ∧ "+
												"(∀y:(num → real) → num → num. U.coeff(y) = COND(y ≠ x, T.coeff(y), K.zero)) ∧ "+
												"(∀y:(num → real) → num → num. V.coeff(y) = COND(y = x, T.coeff(y), K.zero))",
											By(Normalized, rest, entry, site_tensor.SiteLabelsDef, site_tensor.SiteCoeffDef)),
										"U has T's labels",
										"V has T's labels",
										"U's coefficients",
										"V's coefficients")
									restSupport := c.Have(
										"U is nonzero exactly on W",
										"{y:(num → real) → num → num | U.coeff(y) ≠ K.zero} = W",
										Simp(Fwd(set_basic.Extension)),
										c.ForEach(func(y *Expr[Fun2[Fun[Nat, Real], Nat, Nat]]) Action {
											return BySets(step[1], parts[2].At(y), support)
										}))
									restBound := c.Have(
										"and its coefficients have ν at most M",
										"∀y:(num → real) → num → num. U.coeff(y) ≠ K.zero ⇒ ν(U.coeff(y)) ≤ M",
										By(parts[2], tensor[3]))
									restNonzero := c.Have(
										"U is nonzero, W being nonempty",
										"site_nonzero(field_ring(K), U)",
										Unfold(site_tensor.SiteNonzeroDef),
										BySets(nonempty, restSupport))
									induction := c.Have(
										"so the bound holds for U",
										"p(U) ≤ M + plane_width(S) * log(Σ_{y∈W} exp((ν(U.coeff(y)) - M) / plane_width(S)))",
										By(restNonzero, step[0].At(U), restSupport, restBound, integralParts[0]))
									sameTerms := c.Have(
										"on W, U's terms are T's",
										Statement{
											Binders: "∀y:(num → real) → num → num.",
											Hypotheses: []string{
												"y ∈ W",
											},
											Conclusion: "exp((ν(U.coeff(y)) - M) / plane_width(S)) = exp((ν(T.coeff(y)) - M) / plane_width(S))",
										},
										By(step[1], parts[2]))
									sameSum := c.Have(
										"so U's sum over W is T's",
										"Σ_{y∈W} exp((ν(U.coeff(y)) - M) / plane_width(S)) = "+
											"Σ_{y∈W} exp((ν(T.coeff(y)) - M) / plane_width(S))",
										By(sameTerms, real_sum.Congruence))
									entryParts := c.Have(
										"V is T(x) at x and zero elsewhere",
										"V.coeff(x) = T.coeff(x) ∧ "+
											"V.coeff(x) ≠ K.zero ∧ "+
											"(∀y:(num → real) → num → num. y ≠ x ⇒ V.coeff(y) = K.zero)",
										By(Normalized, parts[3], support))
									entryValue := c.Have(
										"so p(V) is at most ν(T(x))",
										"p(V) ≤ ν(T.coeff(x))",
										By(
											sNonempty,
											plane,
											entryParts,
											integralParts[1],
											functional,
											At(ctx.AtTypeVars(entryBound, TypeBinder.BindA[A]()), K, ν, p, S, V, x)))
									pointwise := c.Have(
										"U and V add up to T at every choice of labels",
										"∀y:(num → real) → num → num. U.coeff(y) + V.coeff(y) = T.coeff(y)",
										c.ForEach(func(y *Expr[Fun2[Fun[Nat, Real], Nat, Nat]]) Action {
											return By(
												parts[2].At(y),
												parts[3].At(y),
												tensor[0],
												site_tensor.OnCoeffIn.Read(ring).At(S, T, y),
												comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring)),
												comm_monoid.RightIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring)))
										}))
									decomposed := c.Have(
										"so T is the sum of U and V",
										"site_sum(field_ring(K), U, V) = T",
										By(
											pointwise,
											parts[0],
											site_tensor.SiteTensorData.Ext,
											site_tensor.SiteSumDef,
											site_tensor.SiteLabelsDef,
											site_tensor.SiteCoeffDef,
											function_module.FunAddDef))
									entryNonzero := c.Have(
										"V is nonzero at x",
										"site_nonzero(field_ring(K), V)",
										By(Normalized, entryParts, site_tensor.SiteNonzeroDef, field.FieldRingDef))
									sumNonzero := c.Have(
										"and their sum T is nonzero at x",
										"site_nonzero(field_ring(K), site_sum(field_ring(K), U, V))",
										By(decomposed, support, site_tensor.SiteNonzeroDef, field.FieldRingDef))
									sumValue := c.Have(
										"so p(T) is at most the soft maximum of p(U) and p(V)",
										"p(T) ≤ local_tensor_soft(plane_width(S), p(U), p(V))",
										By(
											sNonempty,
											parts[0],
											parts[1],
											decomposed,
											plane,
											restNonzero,
											entryNonzero,
											sumNonzero,
											integralParts[0],
											integralParts[1],
											functional,
											At(ctx.AtTypeVars(sumBound, TypeBinder.BindA[A]()), K, ν, p, S, U, V)))
									restSum := b.TermAs[Real]("Σ_{y∈W} exp((ν(T.coeff(y)) - M) / plane_width(S))")
									entryTerm := b.TermAs[Real]("exp((ν(T.coeff(x)) - M) / plane_width(S))")
									positive := c.Have(
										"the sum over W is positive",
										"&0 < Σ_{y∈W} exp((ν(T.coeff(y)) - M) / plane_width(S))",
										By(step[2], nonempty, real_sum.PositiveAll, real_exp_log.ExpPositive))
									peeled := c.Have(
										"the sum over x with W is the sum over W plus the term at x",
										"Σ_{y∈insert(x, W)} exp((ν(T.coeff(y)) - M) / plane_width(S)) = "+
											"Σ_{y∈W} exp((ν(T.coeff(y)) - M) / plane_width(S)) + exp((ν(T.coeff(x)) - M) / plane_width(S))",
										ByArith(step[2], step[1], real_sum.Clauses))
									entryForm := c.Have(
										"p(V) is at most M plus w times the log of the term at x",
										"p(V) ≤ M + plane_width(S) * log(exp((ν(T.coeff(x)) - M) / plane_width(S)))",
										ByArith(tensor[3].At(x), entryValue, support, At(termForm, width, M, xValue)))
									restForm := c.Have(
										"and p(U) at most M plus w times the log of the sum over W",
										"p(U) ≤ M + plane_width(S) * log(Σ_{y∈W} exp((ν(T.coeff(y)) - M) / plane_width(S)))",
										By(sameSum, induction))
									wide := c.Have(
										"the width of S is not negative",
										"&0 ≤ plane_width(S)",
										By(
											functional,
											plane,
											sNonempty,
											site_tensor.OnFinite.Read(tensor[0]),
											At(PlaneWidthNonneg, K, ν, p, S)))
									combined := c.Have(
										"the soft maximum of the two bounds is M plus w times the log of the sum of the two",
										"local_tensor_soft(plane_width(S), p(U), p(V)) ≤ "+
											"M + "+
											"plane_width(S) * "+
											"log(Σ_{y∈W} exp((ν(T.coeff(y)) - M) / plane_width(S)) + "+
											"    exp((ν(T.coeff(x)) - M) / plane_width(S)))",
										By(
											wide,
											restForm,
											entryForm,
											positive,
											real_exp_log.ExpPositive.At(c.TermAs[Real]("(ν(T.coeff(x)) - M) / plane_width(S)")),
											At(softMono,
												width,
												c.TermAs[Real]("p(U)"),
												c.TermAs[Real]("p(V)"),
												c.TermAs[Real]("M + plane_width(S) * log(Σ_{y∈W} exp((ν(T.coeff(y)) - M) / plane_width(S)))"),
												c.TermAs[Real]("M + plane_width(S) * log(exp((ν(T.coeff(x)) - M) / plane_width(S)))")),
											At(softLogSum, width, M, restSum, entryTerm)))
									c.Show(
										"which is the bound over x with W",
										peeled.Rw(),
										ByArith(sumValue, combined))
								})
						}))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			S *Expr[Set[Fun[Nat, Real]]],
			T *Expr[SiteTensor[A, Fun[Nat, Real]]],
			M *Expr[Real],
			functional, plane, sNonempty, integralT, nonzero, below Fact,
		) {
			supportSet := arg.TermAs[Set[Fun2[Fun[Nat, Real], Nat, Nat]]]("«support»")
			finiteSupport := arg.Have(
				"T has finitely many nonzero coefficients, being a nonzero tensor on S over the field",
				"finite(«support»)",
				By(
					integralT,
					nonzero,
					At(ctx.AtTypeVars(overField, TypeBinder.BindA[A]()), K, ν, S, T),
					At(site_tensor.SiteSupportFinite, arg.TermAs[RingOps[A]]("field_ring(K)"), S, T)))
			arg.Show(
				"the induction over the support, at T",
				By(
					functional,
					plane,
					sNonempty,
					integralT,
					below,
					nonzero,
					finiteSupport,
					At(ctx.AtTypeVars(supportInduction, TypeBinder.BindA[A]()), K, ν, p, S, M, supportSet)))
		})
	}),
})}

// FunctionalSoftBound — at a nonzero tensor over K on a nonempty set S of sites of the plane,
// a tensor functional is at most M plus the width w of S times the logarithm of the sum, over
// the nonzero coefficients, of exp((ν − M) / w) at each, for any M above every ν of a
// coefficient: the integral bound moved by a scalar. The inverse c of a nonzero coefficient
// where ν is largest makes every coefficient integral; ν adds on products, so the integral bound
// at c·T and M + ν(c) has T's terms, and p at c·T is ν(c) more than at T.
var FunctionalSoftBound = functionalSoftBoundThm{family.Add(registry.ProofEntry{
	Name: "FunctionalSoftBound",
	Key:  "prop_e9484f3163068e93",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(A, num → real). " +
			"∀M:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"∀y:((num → real) → num → num). T.coeff(y) ≠ K.zero ⇒ ν(T.coeff(y)) ≤ M",
		},
		Conclusion: "p(T) ≤ " +
			"M + plane_width(S) * log(Σ_{y∈«support»} exp((ν(T.coeff(y)) - M) / plane_width(S)))",
		Abbrev: Abbrev{
			{Name: "support", Text: "{y:(num → real) → num → num | T.coeff(y) ≠ K.zero}"},
			{Name: "values", Text: "image(λy:(num → real) → num → num. ν(T.coeff(y)), «support»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		S *Expr[Set[Fun[Nat, Real]]],
		T *Expr[SiteTensor[A, Fun[Nat, Real]]],
		M *Expr[Real],
		functional, plane, sNonempty, onK, nonzero, below Fact,
	) {
		valuation := TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		F := a.TermAs[RingOps[A]]("field_ring(K)")
		support := a.Have(
			"T has finitely many nonzero coefficients, and at least one, T being nonzero",
			"finite(«support») ∧ «support» ≠ ∅",
			By(onK, nonzero, At(site_tensor.SiteSupportFinite, F, S, T)))
		largest := a.Have(
			"the values of ν at the nonzero coefficients are "+
				"finitely many, and the largest of them is attained",
			"sup(«values») ∈ «values» ∧ (∀v:real. v ∈ «values» ⇒ v ≤ sup(«values»))",
			By(
				support,
				real_sup_inf.SupFiniteAttained,
				finite_set.FiniteImageNonempty.Inst(
					TypeBinder.BindA[Fun2[Fun[Nat, Real], Nat, Nat]](), TypeBinder.BindB[Real]())))
		w, top := a.ObtainAs[Fun2[Fun[Nat, Real], Nat, Nat]](
			"a choice of labels w where T's coefficient is nonzero and ν is largest",
			"∃w:(num → real) → num → num. "+
				"    T.coeff(w) ≠ K.zero ∧ "+
				"    (∀y:(num → real) → num → num. T.coeff(y) ≠ K.zero ⇒ ν(T.coeff(y)) ≤ ν(T.coeff(w)))",
			By(a.Simplified(largest, Fwd(set_basic.InImage))))
		c, cDef := a.LetAs[A]("c", "K.inv(T.coeff(w))")
		inverse := a.Have(
			"c is an element of K other than zero, and c times T's coefficient at w is one",
			"T.coeff(w) ∈ K.carrier ∧ c ∈ K.carrier ∧ c ≠ K.zero ∧ c * T.coeff(w) = K.one",
			By(
				Normalized,
				cDef,
				top,
				onK,
				At(site_tensor.OnCoeffIn.Read(ring), S, T, w),
				field.InvIn.Read(isField),
				field.InvEqZeroOn.Read(isField),
				field.MulLeftInverseOn.Read(isField)))
		shift := a.Have(
			"ν at an inverse is minus ν, so ν(c) is minus ν at T's coefficient at w",
			"ν(c) + ν(T.coeff(w)) = &0",
			ByArith(
				cDef,
				top,
				inverse,
				ultrametric_log_abs.LogAbsInverse.Read(valuation).AsFact().At(a.TermAs[A]("T.coeff(w)"))))
		nonzeroIntegral := a.Have(
			"c times a nonzero coefficient is integral: ν adds there, "+
				"and ν at the coefficient is at most ν at T's coefficient at w",
			"∀y:(num → real) → num → num. T.coeff(y) ≠ K.zero ⇒ c * T.coeff(y) ∈ «integral»",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
				coeffNonzero := b.Assume()
				b.Show(
					"so ν of the product is at most zero",
					ByArith(
						comm_ring.MulIn.Read(ring),
						coeffNonzero,
						ultrametric_log_abs.LogAbsProduct.Read(valuation).AsFact().At(c, b.TermAs[A]("T.coeff(y)")),
						shift,
						top,
						inverse,
						onK,
						site_tensor.OnCoeffIn.Read(ring).At(S, T, y)))
			}))
		scaled := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, T)")
		integralOn := a.Have(
			"so c·T is a tensor on S with integral coefficients",
			"site_tensor_on(«integers», S, site_scale(field_ring(K), c, T))",
			By(isField, onK, inverse, nonzeroIntegral, ScaledIntegralOn.At(K, ν, S, T, c)))
		scaledValue := a.Have(
			"p at c·T is ν(c) more than at T",
			"p(site_scale(field_ring(K), c, T)) = ν(c) + p(T)",
			By(
				functional,
				plane,
				sNonempty,
				onK,
				nonzero,
				inverse,
				integralOn,
				ScaledTensorValue.At(K, ν, p, S, T, c)))
		sameZeros := a.Have(
			"c·T vanishes exactly where T does, a field having no zero divisors",
			"∀y:(num → real) → num → num. c * T.coeff(y) ≠ K.zero ⇔ T.coeff(y) ≠ K.zero",
			By(field.MulEqZeroOn.Read(isField), inverse, onK, site_tensor.OnCoeffIn.Read(ring)))
		scaledNonzero := a.Have(
			"c·T is nonzero, c and T being nonzero over a field",
			"site_nonzero(field_ring(K), site_scale(field_ring(K), c, T))",
			By(
				onK,
				nonzero,
				inverse,
				site_tensor.SiteScaleNonzero.Read(field.FieldIntegralDomain.Read(isField)).AsFact().At(S, T, c)))
		products := a.Have(
			"ν adds on c times a nonzero coefficient",
			"∀y:(num → real) → num → num. T.coeff(y) ≠ K.zero ⇒ ν(c * T.coeff(y)) = ν(c) + ν(T.coeff(y))",
			By(
				ultrametric_log_abs.LogAbsProduct.Read(valuation),
				inverse,
				onK,
				site_tensor.OnCoeffIn.Read(ring)))
		scaledBelow := a.Have(
			"so the nonzero coefficients of c·T have ν at most M + ν(c)",
			"∀y:(num → real) → num → num. c * T.coeff(y) ≠ K.zero ⇒ ν(c * T.coeff(y)) ≤ M + ν(c)",
			ByArith(sameZeros, products, below))
		soft := a.Have(
			"the bound for integral coefficients holds at c·T and M + ν(c)",
			"p(site_scale(field_ring(K), c, T)) ≤ "+
				"M + "+
				"ν(c) + "+
				"plane_width(S) * "+
				"log( "+
				"    Σ_{y∈{y:(num → real) → num → num | c * T.coeff(y) ≠ K.zero}} exp((ν(c * T.coeff(y)) - (M + ν(c))) / plane_width(S)))",
			By(
				functional,
				plane,
				sNonempty,
				integralOn,
				scaledNonzero,
				scaledBelow,
				At(IntegralTensorSoftBound, K, ν, p, S, scaled, a.TermAs[Real]("M + ν(c)")),
				site_tensor.SiteScaleCoeff))
		sameSupport := a.Have(
			"c·T and T have one support",
			"{y:(num → real) → num → num | c * T.coeff(y) ≠ K.zero} = «support»",
			BySets(sameZeros))
		sameTerms := a.Have(
			"on it the terms of the two sums agree, ν(c) cancelling",
			Statement{
				Binders: "∀y:(num → real) → num → num.",
				Hypotheses: []string{
					"y ∈ «support»",
				},
				Conclusion: "exp((ν(c * T.coeff(y)) - (M + ν(c))) / plane_width(S)) = " +
					"exp((ν(T.coeff(y)) - M) / plane_width(S))",
			},
			ByArith(products))
		sameSum := a.Have(
			"so the two sums agree",
			"Σ_{y∈{y:(num → real) → num → num | c * T.coeff(y) ≠ K.zero}} exp((ν(c * T.coeff(y)) - (M + ν(c))) / plane_width(S)) = "+
				"Σ_{y∈«support»} exp((ν(T.coeff(y)) - M) / plane_width(S))",
			By(sameTerms, sameSupport, real_sum.Congruence))
		a.Show(
			"and the bound at c·T, shifted back by ν(c), is the bound at T",
			ByArith(scaledValue, sameSum, soft))
	}),
})}

// IntegralPlacedSoftBound — a nonzero tensor G with integral coefficients, its legs placed at
// sites of a finite nonempty set S of the plane, is priced by a tensor functional at most the
// width w of S times the logarithm of the sum, over the nonzero coefficients of G, of exp(ν/w).
// The grouped tensor H is a nonzero integral tensor on S, its nonzero coefficients have ν at
// most zero, so IntegralTensorSoftBound at M = 0 bounds p(H) by the same sum over H's nonzero
// coefficients; and packing the labels of the legs placed at each site is one to one from the
// choices of labels of G onto those of H, keeping the coefficient, so the two sums agree.
var IntegralPlacedSoftBound = integralPlacedSoftBoundThm{family.Add(registry.ProofEntry{
	Name: "IntegralPlacedSoftBound",
	Key:  "prop_e721f9f6a9fa7fdd",
	Reading: "The legs of G are indexed by J and sit at the points x(i), all in S. The " +
		"bound reads only the coefficients of G and the width of S, not where in S the legs sit.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀J:set(num). " +
			"∀G:site_tensor(A, num). " +
			"∀x:(num → num → real). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(«integers», J, G)",
			"site_nonzero(field_ring(K), G)",
			"finite(S)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"image(x, J) ⊆ S",
		},
		Conclusion: "p(site_group(field_ring(K), G, x)) ≤ " +
			"plane_width(S) * log(Σ_{t∈«support»} exp(ν(G.coeff(t)) / plane_width(S)))",
		Abbrev: Abbrev{
			{Name: "support", Text: "{t:num → num → num | G.coeff(t) ≠ K.zero}"},
			{Name: "words", Text: "indexed_functions(J, λi:num. λk:num. 0, G.labels)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		J *Expr[Set[Nat]],
		G *Expr[SiteTensor[A, Nat]],
		x *Arrow[Nat, Fun[Nat, Real]],
		S *Expr[Set[Fun[Nat, Real]]],
		functional, integralG, nonzeroG, finiteS, inPlane, nonempty, legsInS Fact,
	) {
		integers := a.Have(
			"the integral elements form a ring",
			"comm_ring_on(«integers»)",
			By(TensorFunctionalValuation.Read(functional), ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
		overField := a.Have(
			"G is a tensor on J over the field",
			"site_tensor_on(field_ring(K), J, G)",
			By(integralG, site_tensor.SiteTensorOnDef))
		H, HDef := a.LetAs[SiteTensor[A, Fun[Nat, Real]]]("H", "site_group(field_ring(K), G, x)")
		onS := a.Have(
			"H is a tensor on S with integral coefficients, grouping "+
				"over the integral elements being grouping over K",
			"site_tensor_on(«integers», S, H)",
			By(
				HDef,
				finiteS,
				legsInS,
				integralG,
				index_placement.SameZeroGroupNonzero.At[A, Nat, Fun[Nat, Real]](
					a.TermAs[RingOps[A]]("«integers»"),
					a.TermAs[RingOps[A]]("field_ring(K)")),
				module_record.RestrictRingDef,
				module_record.RingZeroDef,
				index_placement.GroupOn.Read(integers),
				site_tensor.OnMono))
		nonzero := a.Have(
			"and H is nonzero, G being nonzero",
			"site_nonzero(field_ring(K), H)",
			By(Normalized, HDef, overField, nonzeroG, index_placement.GroupSiteNonzero))
		below := a.Have(
			"an integral coefficient that is not zero has ν at most zero",
			"∀y:(num → real) → num → num. H.coeff(y) ≠ K.zero ⇒ ν(H.coeff(y)) ≤ &0",
			By(
				onS,
				site_tensor.OnCoeffIn.Read(integers),
				module_record.RestrictRingDef,
				module_record.RingCarrierDef))
		atZero := a.Have(
			"so the soft maximum bound holds at M = 0",
			"p(H) ≤ "+
				"&0 + "+
				"plane_width(S) * "+
				"log( "+
				"    Σ_{y∈{y:(num → real) → num → num | H.coeff(y) ≠ K.zero}} exp((ν(H.coeff(y)) - &0) / plane_width(S)))",
			By(
				functional,
				inPlane,
				nonempty,
				onS,
				nonzero,
				below,
				Where(IntegralTensorSoftBound, "M", a.TermAs[Real]("&0"))))
		soft := a.Simplified(atZero, Fwd(real_ring.SubRightZero), Fwd(real_construction.AddLeftId))
		π, πDef := a.LetAs[Fun2[Op[Nat], Fun[Nat, Real], Fun[Nat, Nat]]](
			"π", "λt:num → num → num. λs:num → real. label_pack(λi:num. COND(x(i) = s, t(i), λk:num. 0))")
		outside := a.Have(
			"off J the labels of G are trivial",
			"∀i:num. i ∉ J ⇒ G.labels(i) = {λk:num. 0}",
			By(overField, site_tensor.SiteTensorOnDef))
		packing := a.Conjuncts(
			a.Have(
				"π, packing the labels of the legs at each site, is one to one "+
					"from the choices of G onto those of H, keeping the coefficient",
				"injective_on(«words», π) ∧ "+
					"image(π, «words») = indexed_functions(S, λs:num → real. λk:num. 0, H.labels) ∧ "+
					"(∀t:num → num → num. t ∈ «words» ⇒ H.coeff(π(t)) = G.coeff(t))",
				πDef.Rw(),
				HDef.Rw(),
				By(
					outside,
					legsInS,
					At(
						index_placement.GroupChoices.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]()),
						a.TermAs[RingOps[A]]("field_ring(K)"),
						J,
						S,
						G,
						x))),
			"π is one to one on the choices of G",
			"onto the choices of H",
			"keeping the coefficient")
		among := a.Have(
			"G vanishes off its choices of labels",
			"«support» ⊆ «words»",
			BySets(
				overField,
				At(
					site_tensor.OnOffChoiceZero.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()),
					a.TermAs[RingOps[A]]("field_ring(K)"),
					J,
					G)))
		offH := a.Have(
			"and H off its",
			Statement{
				Binders:    "∀y:(num → real) → num → num.",
				Hypotheses: []string{"y ∉ indexed_functions(S, λs:num → real. λk:num. 0, H.labels)"},
				Conclusion: "H.coeff(y) = K.zero",
			},
			By(
				onS,
				At(
					site_tensor.OnOffChoiceZero.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]()),
					a.TermAs[RingOps[A]]("«integers»"),
					S,
					H),
				module_record.RestrictRingDef))
		supportImage := a.Have(
			"so the nonzero coefficients of H sit at the packs of the nonzero coefficients of G",
			"{y:(num → real) → num → num | H.coeff(y) ≠ K.zero} = image(π, «support»)",
			BySets(offH, among, packing[1], packing[2]))
		oneToOne := a.Have(
			"π is one to one on the nonzero coefficients of G",
			"injective_on(«support», π)",
			By(packing[0], among, functions.InjectiveOnSubset))
		sameTerms := a.Have(
			"and at each of them H's term is G's",
			Statement{
				Binders:    "∀t:num → num → num.",
				Hypotheses: []string{"t ∈ «support»"},
				Conclusion: "exp(ν(H.coeff(π(t))) / plane_width(S)) = exp(ν(G.coeff(t)) / plane_width(S))",
			},
			BySets(packing[2], among))
		support := a.TermAs[Set[Op[Nat]]]("«support»")
		term := a.TermAs[Fun[Fun2[Fun[Nat, Real], Nat, Nat], Real]](
			"λy:(num → real) → num → num. exp(ν(H.coeff(y)) / plane_width(S))")
		sameSum := a.Have(
			"so reindexing by π turns the sum over H's nonzero coefficients into the sum over G's",
			"Σ_{y∈{y:(num → real) → num → num | H.coeff(y) ≠ K.zero}} exp(ν(H.coeff(y)) / plane_width(S)) = "+
				"Σ_{t∈«support»} exp(ν(G.coeff(t)) / plane_width(S))",
			By(
				sameTerms,
				supportImage,
				oneToOne,
				At(
					real_sum.Image.Inst(
						TypeBinder.BindA[Op[Nat]](), TypeBinder.BindB[Fun2[Fun[Nat, Real], Nat, Nat]]()),
					support,
					π,
					term),
				At(
					real_sum.Congruence.Inst[Op[Nat]](),
					support,
					a.TermAs[Fun[Op[Nat], Real]](
						"(λy:(num → real) → num → num. exp(ν(H.coeff(y)) / plane_width(S))) ∘ π"),
					a.TermAs[Fun[Op[Nat], Real]]("λt:num → num → num. exp(ν(G.coeff(t)) / plane_width(S))")),
				functions.ComposeApply))
		a.Show(
			"which is the bound at H",
			By(HDef, sameSum, soft))
	}),
})}

// FunctionalSumBound — at the sum of two nonzero tensors of one format on a set S of sites of the
// plane, the sum nonzero, a tensor functional is at most the larger of its two values plus the
// width of S times log 2. For tensors with integral coefficients the sum is an integral
// restriction of the direct sum (site_tensor.SumBelowDirectSum), where the functional is the soft
// maximum at the width of S. Over the field, one scalar c makes both tensors integral: each has a
// coefficient of largest ν, whose inverse serves it, and of the two inverses the one of smaller ν
// serves both. Scaling by c shifts the three values by ν(c) (ScaledTensorValue), and the soft
// maximum is at most the maximum plus the width times log 2
// (tensor_local_price.LocalTensorSoftUpper).
var FunctionalSumBound = functionalSumBoundThm{family.Add(registry.ProofEntry{
	Name: "FunctionalSumBound",
	Key:  "prop_f647430311a6c112",
	Reading: "Over the field, with no integrality asked: at the sum of two " +
		"nonzero tensors of one format on S, itself nonzero, the functional is " +
		"at most the larger of its two values plus the width of S times log 2.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀T U:site_tensor(A, num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(field_ring(K), S, T)",
			"site_nonzero(field_ring(K), T)",
			"site_tensor_on(field_ring(K), S, U)",
			"site_nonzero(field_ring(K), U)",
			"T.labels = U.labels",
			"site_nonzero(field_ring(K), site_sum(field_ring(K), T, U))",
		},
		Conclusion: "p(site_sum(field_ring(K), T, U)) ≤ max(p(T), p(U)) + plane_width(S) * log(&2)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A nonzero tensor over the field has a scalar that makes its coefficients integral: the
		// inverse of a coefficient of largest ν.
		scale := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀S:set(num → real). ∀G:site_tensor(A, num → real).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"site_tensor_on(field_ring(K), S, G)",
				"site_nonzero(field_ring(K), G)",
			},
			Conclusion: "∃c:A. " +
				"    c ∈ K.carrier ∧ " +
				"    c ≠ K.zero ∧ " +
				"    (∀y:((num → real) → num → num). G.coeff(y) ≠ K.zero ⇒ ν(c) + ν(G.coeff(y)) ≤ &0)",
			Abbrev: Abbrev{
				{Name: "support", Text: "{y:(num → real) → num → num | G.coeff(y) ≠ K.zero}"},
				{Name: "values", Text: "image(λy:(num → real) → num → num. ν(G.coeff(y)), «support»)"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S *Expr[Set[Fun[Nat, Real]]],
			G *Expr[SiteTensor[A, Fun[Nat, Real]]],
			valuation, onK, nonzero Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			support := a.Have(
				"G has finitely many nonzero coefficients, and at least one",
				"finite(«support») ∧ «support» ≠ ∅",
				By(onK, nonzero, At(site_tensor.SiteSupportFinite, a.TermAs[RingOps[A]]("field_ring(K)"), S, G)))
			largest := a.Have(
				"the values of ν at the nonzero coefficients are "+
					"finitely many, and the largest of them is attained",
				"sup(«values») ∈ «values» ∧ (∀v:real. v ∈ «values» ⇒ v ≤ sup(«values»))",
				By(
					support,
					real_sup_inf.SupFiniteAttained,
					finite_set.FiniteImageNonempty.Inst(
						TypeBinder.BindA[Fun2[Fun[Nat, Real], Nat, Nat]](), TypeBinder.BindB[Real]())))
			w, top := a.ObtainAs[Fun2[Fun[Nat, Real], Nat, Nat]](
				"a choice of labels w where G's coefficient is nonzero and ν is largest",
				"∃w:(num → real) → num → num. "+
					"    G.coeff(w) ≠ K.zero ∧ "+
					"    (∀y:(num → real) → num → num. G.coeff(y) ≠ K.zero ⇒ ν(G.coeff(y)) ≤ ν(G.coeff(w)))",
				By(a.Simplified(largest, Fwd(set_basic.InImage))))
			tops := a.Conjuncts(
				top,
				"G's coefficient at w is nonzero",
				"and no nonzero coefficient has a larger ν")
			leading := a.TermAs[A]("G.coeff(w)")
			a.Take(a.TermAs[A]("K.inv(G.coeff(w))"))
			inverse := a.Have(
				"the inverse of that coefficient is an element of K other than zero",
				"G.coeff(w) ∈ K.carrier ∧ K.inv(G.coeff(w)) ∈ K.carrier ∧ K.inv(G.coeff(w)) ≠ K.zero",
				By(
					tops[0],
					onK,
					At(site_tensor.OnCoeffIn.Read(ring), S, G, w),
					At(field.InvIn.Read(isField), leading),
					At(field.InvEqZeroOn.Read(isField), leading)))
			below := a.Have(
				"ν at the inverse is minus the largest ν, so it brings every nonzero coefficient to ν at most zero",
				"∀y:((num → real) → num → num). G.coeff(y) ≠ K.zero ⇒ ν(K.inv(G.coeff(w))) + ν(G.coeff(y)) ≤ &0",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					coefficient := b.Assume()
					b.Show(
						"ν at y is at most ν at w",
						ByArith(
							coefficient,
							tops[0],
							tops[1].At(y),
							inverse,
							At(ultrametric_log_abs.LogAbsInverse.Read(valuation), leading)))
				}))
			a.Show(
				"the inverse is the scalar",
				By(inverse, below))
		})
		// For tensors with integral coefficients the sum is an integral restriction of the direct
		// sum, itself integral, and the functional there is at most the soft maximum.
		integralSum := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀S:set(num → real). " +
				"∀T U:site_tensor(A, num → real).",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"S ⊆ vec_plane",
				"S ≠ ∅",
				"site_tensor_on(«integers», S, T)",
				"site_tensor_on(«integers», S, U)",
				"T.labels = U.labels",
				"site_nonzero(field_ring(K), T)",
				"site_nonzero(field_ring(K), U)",
				"site_nonzero(field_ring(K), site_sum(field_ring(K), T, U))",
			},
			Conclusion: "site_tensor_on(«integers», S, site_sum(field_ring(K), T, U)) ∧ " +
				"p(site_sum(field_ring(K), T, U)) ≤ local_tensor_soft(plane_width(S), p(T), p(U))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			S *Expr[Set[Fun[Nat, Real]]],
			T, U *Expr[SiteTensor[A, Fun[Nat, Real]]],
			functional, plane, sNonempty, integralT, integralU, sameFormat, nonzeroT, nonzeroU, nonzeroSum Fact,
		) {
			ring := a.Have(
				"the integral elements form a ring",
				"comm_ring_on(«integers»)",
				By(ultrametric_log_abs.IntegralElementsRing.Read(TensorFunctionalValuation.Read(functional))))
			sumInt := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_sum(«integers», T, U)")
			directInt := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_direct_sum(«integers», S, T, U)")
			sum := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_sum(field_ring(K), T, U)")
			direct := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_direct_sum(field_ring(K), S, T, U)")
			restriction := a.Have(
				"over the integral elements the sum is a restriction of the direct sum",
				"site_restriction(«integers», S, site_sum(«integers», T, U), site_direct_sum(«integers», S, T, U))",
				By(
					sNonempty,
					sameFormat,
					integralT,
					integralU,
					At(site_tensor.SumBelowDirectSum.Read(ring), S, T, U)))
			sameOps := a.Have(
				"the sum and the direct sum read only the addition and the zero, which the two rings share",
				"site_sum(«integers», T, U) = site_sum(field_ring(K), T, U) ∧ "+
					"site_direct_sum(«integers», S, T, U) = site_direct_sum(field_ring(K), S, T, U)",
				By(
					site_tensor.RestrictRingOperations.At[A, Fun[Nat, Real]](
						a.TermAs[RingOps[A]]("field_ring(K)"),
						a.TermAs[Set[A]]("«integral»"))))
			integral := a.Have(
				"so the sum is an integral restriction of the direct sum",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    {0}, "+
					"    λe:num. site_sum(field_ring(K), T, U), "+
					"    λe:num. site_direct_sum(field_ring(K), S, T, U))",
				By(sameOps, restriction, IntegralRestrictionSimultaneous))
			integralOn := a.Have(
				"both are tensors on S with integral coefficients",
				"site_tensor_on(«integers», S, site_sum(field_ring(K), T, U)) ∧ "+
					"site_tensor_on(«integers», S, site_direct_sum(field_ring(K), S, T, U))",
				By(
					sameOps,
					restriction,
					integralT,
					integralU,
					At(site_tensor.RestrictionOn.Read(ring), S, sumInt, directInt),
					At(site_tensor.DirectSumOn.Read(ring), S, T, U)))
			overK := a.Have(
				"and all four are tensors on S over the field",
				"site_tensor_on(field_ring(K), S, T) ∧ "+
					"site_tensor_on(field_ring(K), S, U) ∧ "+
					"site_tensor_on(field_ring(K), S, site_sum(field_ring(K), T, U)) ∧ "+
					"site_tensor_on(field_ring(K), S, site_direct_sum(field_ring(K), S, T, U))",
				By(integralT, integralU, integralOn, IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν)))
			directNonzero := a.Have(
				"the direct sum is nonzero, being a source of the nonzero sum",
				"site_nonzero(field_ring(K), site_direct_sum(field_ring(K), S, T, U))",
				By(
					nonzeroSum,
					sameOps,
					restriction,
					At(site_tensor.RestrictionNonzero.Read(ring), S, sumInt, directInt),
					IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν)))
			soft := a.Have(
				"p does not increase from the direct sum to the sum, and is the soft maximum at the direct sum",
				"p(site_sum(field_ring(K), T, U)) ≤ local_tensor_soft(plane_width(S), p(T), p(U))",
				By(
					Normalized,
					plane,
					sNonempty,
					nonzeroT,
					nonzeroU,
					nonzeroSum,
					directNonzero,
					overK,
					integral,
					At(TensorFunctionalRestriction.Read(functional), S, sum, direct),
					At(TensorFunctionalDirectSum.Read(functional), S, T, U)))
			a.Show(
				"the sum is integral on S and bounded by the soft maximum",
				By(integralOn, soft))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			S *Expr[Set[Fun[Nat, Real]]],
			T, U *Expr[SiteTensor[A, Fun[Nat, Real]]],
			functional, plane, sNonempty, onT, nonzeroT, onU, nonzeroU, sameFormat, nonzeroSum Fact,
		) {
			valuation := TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			domain := field.FieldIntegralDomain.Read(isField)
			F := a.TermAs[RingOps[A]]("field_ring(K)")
			sum := a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_sum(field_ring(K), T, U)")
			first, forT := a.ObtainAs[A](
				"a scalar c₁ that brings the nonzero coefficients of T to ν at most zero",
				"∃c:A. "+
					"    c ∈ K.carrier ∧ "+
					"    c ≠ K.zero ∧ "+
					"    (∀y:((num → real) → num → num). T.coeff(y) ≠ K.zero ⇒ ν(c) + ν(T.coeff(y)) ≤ &0)",
				By(valuation, onT, nonzeroT, At(scale, K, ν, S, T)),
				Named("c₁"))
			second, forU := a.ObtainAs[A](
				"and a scalar c₂ that does so for U",
				"∃c:A. "+
					"    c ∈ K.carrier ∧ "+
					"    c ≠ K.zero ∧ "+
					"    (∀y:((num → real) → num → num). U.coeff(y) ≠ K.zero ⇒ ν(c) + ν(U.coeff(y)) ≤ &0)",
				By(valuation, onU, nonzeroU, At(scale, K, ν, S, U)),
				Named("c₂"))
			scalarT := a.Conjuncts(
				forT,
				"c₁ lies in K",
				"is not zero",
				"and makes T integral")
			scalarU := a.Conjuncts(
				forU,
				"c₂ lies in K",
				"is not zero",
				"and makes U integral")
			scalar, smaller := a.ObtainAs[A](
				"of the two scalars the one of smaller ν serves both tensors",
				"∃c:A. c ∈ K.carrier ∧ c ≠ K.zero ∧ ν(c) ≤ ν(c₁) ∧ ν(c) ≤ ν(c₂)",
				Derive(func(b *Argument) {
					b.Cases(b.Term("ν(c₁) ≤ ν(c₂)"))
					b.When(
						"c₁ where its ν is the smaller",
						func(d *Argument, below Fact) {
							d.Take(first)
							d.Show(
								"it is an element other than zero",
								ByArith(below, scalarT[0], scalarT[1]))
						})
					b.Otherwise(
						"c₂ where its ν is",
						func(d *Argument, above Fact) {
							d.Take(second)
							d.Show(
								"it is an element other than zero",
								ByArith(above, scalarU[0], scalarU[1]))
						})
				}))
			common := a.Conjuncts(
				smaller,
				"c lies in K",
				"is not zero",
				"its ν is at most that of c₁",
				"and at most that of c₂")
			integralT := a.Have(
				"c times a nonzero coefficient of T is integral, ν adding on products",
				"∀y:((num → real) → num → num). T.coeff(y) ≠ K.zero ⇒ c * T.coeff(y) ∈ «integral»",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					coefficient := b.Assume()
					entry := b.TermAs[A]("T.coeff(y)")
					b.Show(
						"ν of the product is at most ν(c₁) plus ν of the coefficient",
						ByArith(
							coefficient,
							common[0],
							common[1],
							common[2],
							scalarT[2].At(y),
							onT,
							At(site_tensor.OnCoeffIn.Read(ring), S, T, y),
							At(comm_ring.MulIn.Read(ring), scalar, entry),
							At(ultrametric_log_abs.LogAbsProduct.Read(valuation), scalar, entry)))
				}))
			integralU := a.Have(
				"and so is c times a nonzero coefficient of U",
				"∀y:((num → real) → num → num). U.coeff(y) ≠ K.zero ⇒ c * U.coeff(y) ∈ «integral»",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("y")
					coefficient := b.Assume()
					entry := b.TermAs[A]("U.coeff(y)")
					b.Show(
						"ν of the product is at most ν(c₂) plus ν of the coefficient",
						ByArith(
							coefficient,
							common[0],
							common[1],
							common[3],
							scalarU[2].At(y),
							onU,
							At(site_tensor.OnCoeffIn.Read(ring), S, U, y),
							At(comm_ring.MulIn.Read(ring), scalar, entry),
							At(ultrametric_log_abs.LogAbsProduct.Read(valuation), scalar, entry)))
				}))
			scaledOn := a.Have(
				"so c·T and c·U are tensors on S with integral coefficients",
				"site_tensor_on(«integers», S, site_scale(field_ring(K), c, T)) ∧ "+
					"site_tensor_on(«integers», S, site_scale(field_ring(K), c, U))",
				By(
					isField,
					onT,
					onU,
					common[0],
					integralT,
					integralU,
					ScaledIntegralOn.At(K, ν, S, T, scalar),
					ScaledIntegralOn.At(K, ν, S, U, scalar)))
			sumOn := a.Have(
				"the sum is a tensor on S, a restriction of the direct sum being one",
				"site_tensor_on(field_ring(K), S, site_sum(field_ring(K), T, U))",
				By(
					sNonempty,
					sameFormat,
					onT,
					onU,
					At(site_tensor.SumBelowDirectSum.Read(ring), S, T, U),
					At(
						site_tensor.RestrictionOn.Read(ring),
						S,
						sum,
						a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_direct_sum(field_ring(K), S, T, U)"))))
			scaledNonzero := a.Have(
				"scaling by c keeps the three tensors nonzero, a field having no zero divisors",
				"site_nonzero(field_ring(K), site_scale(field_ring(K), c, T)) ∧ "+
					"site_nonzero(field_ring(K), site_scale(field_ring(K), c, U)) ∧ "+
					"site_nonzero(field_ring(K), site_scale(field_ring(K), c, site_sum(field_ring(K), T, U)))",
				By(
					onT,
					onU,
					sumOn,
					nonzeroT,
					nonzeroU,
					nonzeroSum,
					common[0],
					common[1],
					At(site_tensor.SiteScaleNonzero.Read(domain), S, T, scalar),
					At(site_tensor.SiteScaleNonzero.Read(domain), S, U, scalar),
					At(site_tensor.SiteScaleNonzero.Read(domain), S, sum, scalar)))
			scaledSum := a.Have(
				"the sum of c·T and c·U is c times the sum, c distributing over the coefficients",
				"site_sum(field_ring(K), site_scale(field_ring(K), c, T), site_scale(field_ring(K), c, U)) = "+
					"site_scale(field_ring(K), c, site_sum(field_ring(K), T, U))",
				Simp(
					Fwd(site_tensor.SiteSumDef),
					Fwd(site_tensor.SiteScaleDef),
					Fwd(site_tensor.SiteTensorData.Ext),
					Fwd(site_tensor.SiteLabelsDef),
					Fwd(site_tensor.SiteCoeffDef),
					Fwd(function_module.FunAddDef)),
				By(common[0], onT, onU, site_tensor.OnCoeffIn.Read(ring), comm_ring.LeftDistribOn.Read(ring)))
			scaledFormat := a.Have(
				"c·T and c·U keep the common format",
				"site_scale(field_ring(K), c, T).labels = site_scale(field_ring(K), c, U).labels",
				By(
					sameFormat,
					site_tensor.SiteScaleLabels.At(F, scalar, T),
					site_tensor.SiteScaleLabels.At(F, scalar, U)))
			scaledBound := a.Have(
				"the bound for integral coefficients holds at c·T and c·U",
				"site_tensor_on(«integers», S, site_scale(field_ring(K), c, site_sum(field_ring(K), T, U))) ∧ "+
					"p(site_scale(field_ring(K), c, site_sum(field_ring(K), T, U))) ≤ "+
					"local_tensor_soft(plane_width(S), "+
					"    p(site_scale(field_ring(K), c, T)), "+
					"    p(site_scale(field_ring(K), c, U)))",
				By(
					functional,
					plane,
					sNonempty,
					scaledOn,
					scaledFormat,
					scaledNonzero,
					scaledSum,
					At(
						integralSum,
						K,
						ν,
						p,
						S,
						a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, T)"),
						a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_scale(field_ring(K), c, U)"))))
			shifted := a.Have(
				"p at c·T, at c·U and at c times the sum is ν(c) more than at T, at U and at the sum",
				"p(site_scale(field_ring(K), c, T)) = ν(c) + p(T) ∧ "+
					"p(site_scale(field_ring(K), c, U)) = ν(c) + p(U) ∧ "+
					"p(site_scale(field_ring(K), c, site_sum(field_ring(K), T, U))) = "+
					"ν(c) + p(site_sum(field_ring(K), T, U))",
				By(
					functional,
					plane,
					sNonempty,
					onT,
					onU,
					sumOn,
					nonzeroT,
					nonzeroU,
					nonzeroSum,
					common[0],
					common[1],
					scaledOn,
					scaledBound,
					ScaledTensorValue.At(K, ν, p, S, T, scalar),
					ScaledTensorValue.At(K, ν, p, S, U, scalar),
					ScaledTensorValue.At(K, ν, p, S, sum, scalar)))
			width := a.Have(
				"the width of S is not negative",
				"&0 ≤ plane_width(S)",
				By(functional, plane, sNonempty, onT, PlaneWidthNonneg.At(K, ν, p, S), site_tensor.SiteTensorOnDef))
			a.Show(
				"the soft maximum is at most the maximum plus the width times log 2, and ν(c) cancels",
				ByArith(
					shifted,
					width,
					scaledBound,
					At(
						tensor_local_price.LocalTensorSoftUpper,
						a.TermAs[Real]("plane_width(S)"),
						a.TermAs[Real]("p(site_scale(field_ring(K), c, T))"),
						a.TermAs[Real]("p(site_scale(field_ring(K), c, U))"))))
		})
	}),
})}
