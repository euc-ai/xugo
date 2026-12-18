package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// Laws of commutative rings, finite sums and free modules that the comparison of diagonals across a
// cut reads: the indicators of conditions multiply as the conditions conjoin, a sum of indicators of a
// condition holding at most once is the indicator that it holds somewhere, and the identity on a
// finite free basis factors through no smaller one.

// IndicatorProduct — in a commutative ring the product of the indicators of two conditions is the
// indicator of their conjunction: each indicator is one or zero as its condition holds or fails.
var IndicatorProduct = indicatorProductThm{family.Add(registry.ProofEntry{
	Name: "IndicatorProduct",
	Key:  "prop_be56f2a711ae751b",
	Build: family.Theorem("∀R:comm_ring_on(A). ∀p q:bool. "+
		"    COND(p, R.one, R.zero) * COND(q, R.one, R.zero) = COND(p ∧ q, R.one, R.zero)",
		func(a *Argument, R comm_ring.CommRingFact[on.R], p, q *Expr[Bool]) {
			a.Cases(p)
			a.When(
				"p holds, so the first indicator is one",
				func(b *Argument) {
					b.Cases(q)
					b.When(
						"q holds too: one times one is one",
						TrivialSimplify(),
						ByArith(Normalized, R))
					b.Otherwise(
						"q fails: one times zero is zero",
						TrivialSimplify(),
						ByArith(Normalized, R))
				})
			a.Otherwise(
				"p fails, so the first indicator is zero",
				func(b *Argument) {
					b.Cases(q)
					b.When(
						"zero times one is zero",
						TrivialSimplify(),
						ByArith(Normalized, R))
					b.Otherwise(
						"zero times zero is zero",
						TrivialSimplify(),
						ByArith(Normalized, R))
				})
		}),
})}

// IndicatorSumAtMostOne — in a commutative ring, summing the indicator of a condition over a finite
// set on which it holds at most once gives the indicator that it holds somewhere there: the one term
// where it holds is one, and every other term is zero.
var IndicatorSumAtMostOne = indicatorSumAtMostOneThm{family.Add(registry.ProofEntry{
	Name: "IndicatorSumAtMostOne",
	Key:  "prop_ab03a0a7f9ffa616",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀K:set(B). ∀P:(B → bool).",
		Hypotheses: []string{
			"finite(K)",
			"∀x y:B. x ∈ K ∧ y ∈ K ∧ P(x) ∧ P(y) ⇒ x = y",
		},
		Conclusion: "module_sum(R.add, R.zero, K, λk:B. COND(P(k), R.one, R.zero)) = " +
			"COND(∃k:B. k ∈ K ∧ P(k), R.one, R.zero)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		K *Expr[Set[B]],
		P *Expr[Set[B]],
		finiteK, atMostOnce Fact,
	) {
		additive := comm_ring.AddMonoidOn.Read(R)
		indicator := a.TermAs[Fun[B, A]]("λk:B. COND(P(k), R.one, R.zero)")
		a.Cases(a.TermAs[Bool]("∃k:B. k ∈ K ∧ P(k)"))
		a.When(
			"P holds at some k of K, and only there",
			func(b *Argument, somewhere Fact) {
				b.Do(TrivialSimplify())
				k, atK := b.UnpackAs[B](somewhere, "k")
				b.Show(
					"the sum is its one term at k, which is one",
					By(
						comm_ring.OneIn.Read(R),
						comm_ring.ZeroIn.Read(R),
						finiteK,
						atMostOnce,
						atK,
						finite_sum.ModuleSumAtOneIndex.Read(additive).AsFact().At(K, k, indicator)))
			})
		a.Otherwise(
			"P holds nowhere in K, so every term is zero",
			func(b *Argument, nowhere Fact) {
				never := b.Have(
					"the condition is false",
					"(∃k:B. k ∈ K ∧ P(k)) ⇔ ⊥",
					By(nowhere))
				b.Show(
					"a sum of zeros is zero",
					never.Rw(),
					By(finiteK, never, finite_sum.ModuleSumIdentity.Read(additive).AsFact().At(K, indicator)))
			})
	}),
})}

// InjectiveFreeModuleMapBound — over a field, an injective linear map from the free module on a
// finite set X to the free module on a finite set Y gives card(X) ≤ card(Y): its image has the
// dimension card(X) of its source and is a subspace of a space of dimension card(Y).
var InjectiveFreeModuleMapBound = injectiveFreeModuleMapBoundThm{family.Add(registry.ProofEntry{
	Name: "InjectiveFreeModuleMapBound",
	Key:  "prop_ece33bee2eba2886",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀inv:(A → A). ∀X:set(B). ∀Y:set(C). ∀f:((B → A) → C → A).",
		Hypotheses: []string{
			"ring_subfield(R, inv, R.carrier)",
			"finite(X)",
			"finite(Y)",
			"module_homomorphism(R, free_module_record(R, X), free_module_record(R, Y), f)",
			"injective_on(free_module_record(R, X).carrier, f)",
		},
		Conclusion: "card(X) ≤ card(Y)",
		Abbrev: Abbrev{
			{Name: "image", Text: "restrict_module(free_module_record(R, Y), " +
				"    image(f, free_module_record(R, X).carrier))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		inv *Arrow[A, A],
		X *Expr[Set[B]],
		Y *Expr[Set[C]],
		f *Arrow2[Fun[B, A], C, A],
		field, finiteX, finiteY, linear, injective Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		source := a.TermAs[module_record.ModuleOps[A, Fun[B, A]]]("free_module_record(R, X)")
		target := a.TermAs[module_record.ModuleOps[A, Fun[C, A]]]("free_module_record(R, Y)")
		sourceCarrier := a.TermAs[Set[Fun[B, A]]]("free_module_record(R, X).carrier")
		imageDimension := a.Have(
			"the image of the injective map has the dimension card(X) of its source",
			"finite_dimensional(R, «image») ∧ module_dim(R, «image») = card(X)",
			By(
				field,
				finiteX,
				linear,
				injective,
				module_dimension.FreeModuleFiniteDim.At(ops, inv, X),
				module_dimension.InjectiveImageDim.At(ops, inv, source, target, f)))
		targetOn := free_module.FreeModuleOn.At(ops, Y)
		imageBelow := a.Have(
			"as a subspace of the free module on Y its dimension is at most card(Y)",
			"module_dim(R, «image») ≤ card(Y)",
			By(
				R,
				field,
				finiteY,
				linear,
				targetOn,
				free_module.FreeModuleOn.At(ops, X),
				submodule.CarrierSubmodule.At(ops, source),
				module_homomorphism.HomImageSubmodule.At(ops, source, target, f, sourceCarrier),
				module_dimension.FreeModuleFiniteDim.At(ops, inv, Y),
				module_dimension.SubmoduleDim.At(
					ops,
					target,
					inv,
					a.TermAs[Set[Fun[C, A]]]("image(f, free_module_record(R, X).carrier)"))))
		a.Show(
			"so card(X) ≤ card(Y)",
			ByArith(imageDimension, imageBelow))
	}),
})}

// IdentityMatrixFactorBound — over a field, if a matrix with rows indexed by a finite set X and columns
// by a finite set Y, times one with rows indexed by Y and columns by X, is the identity on X, then
// card(X) ≤ card(Y): the two matrices give linear maps between the free modules on X and on Y whose
// composite is the identity, so the first is injective.
var IdentityMatrixFactorBound = identityMatrixFactorBoundThm{family.Add(registry.ProofEntry{
	Name: "IdentityMatrixFactorBound",
	Key:  "prop_6ef767b435bc7235",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀inv:(A → A). " +
			"∀X:set(B). " +
			"∀Y:set(C). " +
			"∀p:(B → C → A). " +
			"∀q:(C → B → A).",
		Hypotheses: []string{
			"ring_subfield(R, inv, R.carrier)",
			"finite(X)",
			"finite(Y)",
			"∀u:B. ∀v:C. p(u, v) ∈ R.carrier ∧ q(v, u) ∈ R.carrier",
			"∀u w:B. " +
				"    u ∈ X ∧ w ∈ X ⇒ " +
				"    module_sum(R.add, R.zero, Y, λv:C. p(u, v) * q(v, w)) = COND(w = u, R.one, R.zero)",
		},
		Conclusion: "card(X) ≤ card(Y)",
	}, proveIdentityMatrixFactorBound),
})}

func proveIdentityMatrixFactorBound(ctx *Script, headline string) *GoalStackNode {
	// The free-module form: vectors p(u) of the free module on Y and q(v) of the one on X, with the
	// q-combination of the p(u)'s returning each basis vector of X.
	vectorsReturnBasis := ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀inv:(A → A). " +
			"∀X:set(B). " +
			"∀Y:set(C). " +
			"∀p:(B → C → A). " +
			"∀q:(C → B → A).",
		Hypotheses: []string{
			"ring_subfield(R, inv, R.carrier)",
			"finite(X)",
			"finite(Y)",
			"∀u:B. u ∈ X ⇒ p(u) ∈ free_module_record(R, Y).carrier",
			"∀v:C. v ∈ Y ⇒ q(v) ∈ free_module_record(R, X).carrier",
			"∀u:B. " +
				"    u ∈ X ⇒ " +
				"    module_sum(free_module_record(R, X).add, " +
				"        free_module_record(R, X).zero, " +
				"        Y, " +
				"        λv:C. free_module_record(R, X).smul(p(u, v), q(v))) = " +
				"    delta_at(u)",
		},
		Conclusion: "card(X) ≤ card(Y)",
		Abbrev: Abbrev{
			{Name: "forwardMap", Text: "free_lift(R.zero, " +
				"    free_module_record(R, Y).add, " +
				"    free_module_record(R, Y).zero, " +
				"    free_module_record(R, Y).smul, " +
				"    p)"},
			{Name: "backwardMap", Text: "free_lift(R.zero, " +
				"    free_module_record(R, X).add, " +
				"    free_module_record(R, X).zero, " +
				"    free_module_record(R, X).smul, " +
				"    q)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		inv *Arrow[A, A],
		X *Expr[Set[B]],
		Y *Expr[Set[C]],
		p *Arrow2[B, C, A],
		q *Arrow2[C, B, A],
		field, finiteX, finiteY, columnsP, columnsQ, returnsBasis Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		source := a.TermAs[module_record.ModuleOps[A, Fun[B, A]]]("free_module_record(R, X)")
		target := a.TermAs[module_record.ModuleOps[A, Fun[C, A]]]("free_module_record(R, Y)")
		forward := a.TermAs[Fun2[Fun[B, A], C, A]]("«forwardMap»")
		backward := a.TermAs[Fun2[Fun[C, A], B, A]]("«backwardMap»")
		sourceOn := free_module.FreeModuleOn.At(ops, X)
		targetOn := free_module.FreeModuleOn.At(ops, Y)
		forwardLinear := a.Have(
			"p defines a linear map from the free module on X to the one on Y",
			"module_homomorphism(R, free_module_record(R, X), free_module_record(R, Y), «forwardMap»)",
			By(R, columnsP, targetOn, free_module.FreeLiftHom.At(ops, target, X, p)))
		backwardLinear := a.Have(
			"q defines a linear map back",
			"module_homomorphism(R, free_module_record(R, Y), free_module_record(R, X), «backwardMap»)",
			By(R, columnsQ, sourceOn, free_module.FreeLiftHom.At(ops, source, Y, q)))
		onBasis := a.Have(
			"the composite fixes each basis vector of X",
			Statement{
				Binders:    "∀u:B.",
				Hypotheses: []string{"u ∈ X"},
				Conclusion: "(«backwardMap» ∘ «forwardMap»)(delta_at(R.zero, R.one, u)) = " +
					"identity_map(delta_at(R.zero, R.one, u))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				inX := b.Assume()
				b.Do(Simp(Fwd(functions.ComposeApply), Fwd(functions.IdentityApply)))
				column := b.TermAs[Fun[C, A]]("p(u)")
				finiteColumn := b.Have(
					"the vector p(u) has finite support in Y",
					"p(u) ∈ finite_supp(R.zero, R.carrier, Y)",
					By(columnsP.At(u), inX, free_module.FreeModuleRecordDef.At(ops, Y)))
				b.Show(
					"the forward map sends the basis vector at u to p(u), which q combines back to it",
					By(
						R,
						finiteY,
						returnsBasis.At(u),
						columnsP,
						columnsQ,
						inX,
						finiteColumn,
						sourceOn,
						targetOn,
						free_module.FreeLiftDelta.At(ops, target, X, p, u),
						free_module.FreeLiftOver.At(ops, source, Y, q, column),
						function_module.FiniteSuppMember.At(
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[A]]("R.carrier"),
							Y,
							column)))
			}))
		onSource := a.Have(
			"two linear maps agreeing on the basis agree, so the composite is the identity on X's module",
			"∀x:(B → A). x ∈ free_module_record(R, X).carrier ⇒ «backwardMap»(«forwardMap»(x)) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[B, A]]("x")
				inSource := b.Assume()
				b.Show(
					"compare the composite with the identity map",
					By(
						R,
						onBasis,
						inSource,
						forwardLinear,
						backwardLinear,
						sourceOn,
						free_module.FreeModuleRecordDef.At(ops, X),
						module_homomorphism.HomIdentity.At(ops, source),
						module_homomorphism.HomCompose.At(ops, source, target, source, forward, backward),
						free_module.FreeLiftUnique.At(
							ops,
							source,
							X,
							b.TermAs[Fun2[Fun[B, A], B, A]]("«backwardMap» ∘ «forwardMap»"),
							b.TermAs[Fun2[Fun[B, A], B, A]]("identity_map"),
							x),
						At(
							functions.ComposeApply.Inst(
								TypeBinder.BindA[Fun[B, A]](), TypeBinder.BindB[Fun[C, A]](), TypeBinder.BindC[Fun[B, A]]()),
							backward,
							forward),
						functions.IdentityApply.Inst[Fun[B, A]]()))
			}))
		leftInverse := a.Have(
			"the backward map is a left inverse of the forward map on X's module",
			"∃r:((C → A) → B → A). ∀x:(B → A). x ∈ free_module_record(R, X).carrier ⇒ r(«forwardMap»(x)) = x",
			Witness(backward),
			By(onSource))
		a.Show(
			"so the forward map is injective, and its free modules compare",
			By(
				R,
				finiteX,
				finiteY,
				leftInverse,
				field,
				forwardLinear,
				functions.InjectiveOnLeftInverse.At(
					forward, a.TermAs[Set[Fun[B, A]]]("free_module_record(R, X).carrier")),
				InjectiveFreeModuleMapBound.At(ops, inv, X, Y, forward)))
	})
	return ctx.Theorem(headline, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		inv *Arrow[A, A],
		X *Expr[Set[B]],
		Y *Expr[Set[C]],
		p *Arrow2[B, C, A],
		q *Arrow2[C, B, A],
		field, finiteX, finiteY, entries, identityProduct Fact,
	) {
		ops := a.TermAs[RingOps[A]]("R")
		add := a.TermAs[Op[A]]("R.add")
		zero := a.TermAs[A]("R.zero")
		rows := a.Have(
			"each row of p, extended by zero off Y, is a vector of the free module on Y",
			"∀u:B. u ∈ X ⇒ (λv:C. COND(v ∈ Y, p(u, v), R.zero)) ∈ free_module_record(R, Y).carrier",
			Derive(func(b *Argument) {
				b.FixAs[B]("u")
				b.Assume()
				b.Show(
					"its entries lie in R and vanish off Y",
					By(
						Normalized,
						comm_ring.ZeroIn.Read(R),
						finiteY,
						entries,
						free_module.FiniteFreeModuleMember.At(
							ops,
							Y,
							b.TermAs[Fun[C, A]]("λv:C. COND(v ∈ Y, p(u, v), R.zero)"))))
			}))
		columns := a.Have(
			"each row of q, extended by zero off X, is a vector of the free module on X",
			"∀v:C. v ∈ Y ⇒ (λw:B. COND(w ∈ X, q(v, w), R.zero)) ∈ free_module_record(R, X).carrier",
			Derive(func(b *Argument) {
				b.FixAs[C]("v")
				b.Assume()
				b.Show(
					"its entries lie in R and vanish off X",
					By(
						comm_ring.ZeroIn.Read(R),
						finiteX,
						entries,
						free_module.FiniteFreeModuleMember.At(
							ops,
							X,
							b.TermAs[Fun[B, A]]("λw:B. COND(w ∈ X, q(v, w), R.zero)"))))
			}))
		basisReturns := a.Have(
			"the extended rows of q, weighted by an extended row of p, sum to a basis vector of X",
			Statement{
				Binders:    "∀u:B.",
				Hypotheses: []string{"u ∈ X"},
				Conclusion: "module_sum(free_module_record(R, X).add, " +
					"    free_module_record(R, X).zero, " +
					"    Y, " +
					"    λv:C. " +
					"        free_module_record(R, X).smul(COND(v ∈ Y, p(u, v), R.zero), " +
					"            λw:B. COND(w ∈ X, q(v, w), R.zero))) = " +
					"delta_at(R.zero, R.one, u)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[B]("u")
				inX := b.Assume()
				b.Do(Funext())
				z := b.FixAs[B]("z")
				b.Do(Simp(
					Fwd(free_module.FreeModuleRecordDef),
					Fwd(free_module.DeltaAtDef),
					Fwd(function_module.FunSmulDef)))
				atZ := b.Have(
					"a sum of vectors read at z is the sum of their entries at z",
					"module_sum(fun_add(R.add), "+
						"    fun_zero(R.zero), "+
						"    Y, "+
						"    λv:C. λw:B. COND(v ∈ Y, p(u, v), R.zero) * COND(w ∈ X, q(v, w), R.zero), "+
						"    z) = "+
						"module_sum(R.add, R.zero, Y, λv:C. COND(v ∈ Y, p(u, v), R.zero) * COND(z ∈ X, q(v, z), R.zero))",
					By(
						comm_ring.ZeroIn.Read(R),
						comm_ring.MulIn.Read(R),
						finiteY,
						entries,
						At(
							function_module.ModuleSumApply.Read(module.RegularModuleOn.Read(R)),
							Y,
							b.TermAs[Fun2[C, B, A]]("λv:C. λw:B. COND(v ∈ Y, p(u, v), R.zero) * COND(w ∈ X, q(v, w), R.zero)"),
							z)))
				extended := b.TermAs[Fun[C, A]]("λv:C. COND(v ∈ Y, p(u, v), R.zero) * COND(z ∈ X, q(v, z), R.zero)")
				b.Cases(b.TermAs[Bool]("z ∈ X"))
				b.When(
					"for z in X the entry at z is that of the product pq, the identity's",
					func(c *Argument, zInX Fact) {
						c.Show(
							"on Y the extensions are the entries themselves",
							By(
								Normalized,
								identityProduct.At(u, z),
								atZ,
								inX,
								zInX,
								finite_sum.ModuleSumCongruence.At(
									add,
									zero,
									Y,
									extended,
									c.TermAs[Fun[C, A]]("λv:C. p(u, v) * q(v, z)"))))
					})
				b.Otherwise(
					"off X every extended row of q vanishes at z",
					func(c *Argument, zOutside Fact) {
						c.Show(
							"every term is zero",
							By(
								comm_ring.MulRightZeroOn.Read(R),
								finiteY,
								zOutside,
								entries,
								atZ,
								inX,
								finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).AsFact().At(Y, extended)))
					})
			}))
		a.Show(
			"apply the free-module form to the extended matrices",
			By(
				R,
				finiteX,
				finiteY,
				basisReturns,
				rows,
				columns,
				field,
				At(
					vectorsReturnBasis,
					ops,
					inv,
					X,
					Y,
					a.TermAs[Fun2[B, C, A]]("λu:B. λv:C. COND(v ∈ Y, p(u, v), R.zero)"),
					a.TermAs[Fun2[C, B, A]]("λv:C. λw:B. COND(w ∈ X, q(v, w), R.zero)"))))
	})
}
