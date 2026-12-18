// fractional_exponents.go — the signed exponent calculus over a subring S of a
// field whose nonzero maximal ideals are invertible: the fractional product of
// an integer exponent vector is a finite product of signed powers, exponents add
// under products and change sign under inversion, and the product determines
// its exponents.

package ideal_factorization

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/signed_power"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

func unguardedFiniteProductSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(B). ∀op:(B → B → B). ∀e:B. ∀s:set(A). ∀f:(A → B).",
		Hypotheses: []string{
			"comm_monoid_on(U, op, e)",
			"finite(s)",
			"∀x:A. f(x) ∈ U",
		},
		Conclusion: "module_sum(op, e, s, f) = set_fold(λx:A. λy:B. op(f(x), y), s, e)",
	},
		func(
			a *Argument,
			U *Expr[Set[B]],
			op *Arrow2[B, B, B],
			e *Expr[B],
			s *Expr[Set[A]],
			f *Arrow[A, B],
			given Fact,
		) {
			identityInCarrier := a.Have(
				"The monoid unit belongs to its carrier",
				"e ∈ U",
				By(given, At(comm_monoid.IdentityIn.Inst[B](), U, op, e)),
			)
			factorsPreserveCarrier := a.Have(
				"Multiplication by any factor preserves the carrier",
				"∀x:A. ∀z:B. z ∈ U ⇒ op(f(x), z) ∈ U",
				By(given, At(comm_monoid.OpIn.Inst[B](), U, op, e)),
			)
			factorsCommute := a.Have(
				"Two factor multiplications commute on the carrier",
				"∀x y:A. ∀z:B. z ∈ U ⇒ op(f(x), op(f(y), z)) = op(f(y), op(f(x), z))",
				By(given, At(comm_monoid.LeftCommOn.Inst[B](), U, op, e)),
			)
			guardedAtMember := a.Have(
				"The guarded and ordinary factors agree on the index set",
				"∀x:A. x ∈ s ⇒ op(f(x)) = λz:B. COND(x ∈ s, op(f(x), z), z)",
				BySets(Normalized),
			)
			guardedClosure := a.Have(
				"The guarded factor preserves the monoid carrier",
				"∀x:A. ∀z:B. z ∈ U ⇒ COND(x ∈ s, op(f(x), z), z) ∈ U",
				Derive(func(a *Argument) {
					x := a.FixAs[A]("x")
					z := a.FixAs[B]("z")
					membership := a.Assume()
					a.Show(
						"either branch stays in U",
						By(membership, factorsPreserveCarrier.At(x, z)))
				}),
			)
			guardedCommutation := a.Have(
				"The guarded factors commute on the monoid carrier",
				Statement{
					Binders: "∀x y:A. ∀z:B.",
					Hypotheses: []string{
						"z ∈ U",
					},
					Conclusion: "COND(x ∈ s, op(f(x), COND(y ∈ s, op(f(y), z), z)), COND(y ∈ s, op(f(y), z), z)) = " +
						"COND(y ∈ s, op(f(y), COND(x ∈ s, op(f(x), z), z)), COND(x ∈ s, op(f(x), z), z))",
				},
				Derive(func(a *Argument) {
					x := a.FixAs[A]("x")
					y := a.FixAs[A]("y")
					z := a.FixAs[B]("z")
					member := a.Assume()
					a.Show(
						"each branch commutes, or is the identity",
						By(member, factorsCommute.At(x, y, z)))
				}),
			)
			equalFolds := a.Have(
				"The two finite folds agree on the index set",
				"set_fold(λx:A. λy:B. op(f(x), y), s, e) = set_fold(λx:A. λy:B. COND(x ∈ s, op(f(x), y), y), s, e)",
				By(
					factorsCommute,
					guardedCommutation,
					factorsPreserveCarrier,
					guardedClosure,
					guardedAtMember,
					identityInCarrier,
					given,
					At(
						cardinality.FoldOfAgreeingStepsWithin.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						s,
						a.TermAs[Fun2[A, B, B]]("λx:A. λy:B. op(f(x), y)"),
						a.TermAs[Fun2[A, B, B]]("λx:A. λy:B. COND(x ∈ s, op(f(x), y), y)"),
						e,
						U),
				),
			)
			a.Show(
				"the finite product is the fold with the ordinary steps",
				By(
					equalFolds,
					At(finite_sum.ModuleSumDef.Inst(TypeBinder.BindB[B](), TypeBinder.BindD[A]()), op, e, s, f),
				))
		})
}

func signedIdealPowerSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀R:ring_ops(A). ∀S I:set(A). ∀k:int. "+
		"    signed_ideal_power(R, S, I, k) = "+
		"    monoid_pow(fractional_mul(R, S), "+
		"        S, "+
		"        COND(0 ≤ k, I, fractional_inverse(R, S, I)), "+
		"        num_of_int(|k|))",
		func(a *Argument, R Term, S, I *Expr[Set[A]], k *Expr[Int]) {
			a.Show(
				"unfold the signed power and |k|",
				Simp(Fwd(signed_power.SignedIdealPowerDef), Fwd(int_construction.IntAbsDef)),
				ByCaseStep(a.TermAs[Bool]("0 ≤ k"),
					Case(
						"for k ≥ 0 it is the power of I",
						Given(func(a *Argument, exponentNonnegative Fact) {
							a.Show(
								"the nonnegative branch",
								By(exponentNonnegative))
						}),
					),
					Case(
						"for k < 0 it is the power of the inverse of I",
						Given(func(a *Argument, exponentNegative Fact) {
							a.Show(
								"the negative branch",
								By(exponentNegative))
						}),
					),
				))
		})
}

func zeroSignedPowerSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀R:ring_ops(A). ∀S I:set(A). signed_ideal_power(R, S, I, 0) = S",
		func(a *Argument, R Term, S, I *Expr[Set[A]]) {
			a.Show(
				"the power at exponent 0 is the unit S",
				Simp(
					Fwd(signed_power.SignedIdealPowerDef),
					Fwd(int_embed.EmbedNonneg),
					Fwd(int_embed.OfNumRetract),
					Fwd(comm_monoid.MonoidPowDef)),
				Basic())
		})
}

// ExponentVectorMembership — an integer exponent vector on the ideals of S is
// a maximal exponent vector exactly when it has finite support on nonzero
// maximal ideals.
var ExponentVectorMembership = exponentVectorMembershipThm{family.Add(registry.ProofEntry{
	Name: "ExponentVectorMembership",
	Key:  "prop_babc975a73f7e44",
	Build: family.Theorem("∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int). "+
		"    v ∈ maximal_exponent_vectors(«R») ⇔ "+
		"    finite(fun_support(int_of_num(0), v)) ∧ "+
		"    (∀m:set(A). v(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero})",
		func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], v *Arrow[Set[A], Int]) {
			a.Show(
				"the exponent vector has finite support on the nonzero maximal ideals",
				Unfold(MaximalExponentVectorsDef),
				BySets())
		}),
})}

// SignedFactorSubmodule — each signed power of an ideal at a maximal exponent
// vector is a fractional ideal of S: at exponent 0 it is S itself, and
// otherwise the ideal is a nonzero maximal ideal, invertible, and its signed
// powers are fractional ideals.
var SignedFactorSubmodule = signedFactorSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "SignedFactorSubmodule",
	Key:  "prop_5ad748fbf0f95866",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int). ∀I:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
		},
		Conclusion: "submodule(«R», " +
			"    regular_module(field_ring(L)), " +
			"    signed_ideal_power(field_ring(L), S, I, v(I)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		zeroSignedPower := zeroSignedPowerSection(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			S *Expr[Set[A]],
			v *Arrow[Set[A], Int],
			given Fact,
		) {
			p := a.Conjuncts(
				given,
				"S is a subring of L",
				"nonzero maximal ideals are invertible",
				"v is a maximal exponent vector")
			support := a.Have(
				"v is supported on nonzero maximal ideals",
				"∀I:set(A). v(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero}",
				By(p[2], ExponentVectorMembership.Read(L).At(S, v)),
			)
			I := a.FixAs[Set[A]]("I")
			a.Cases(a.TermAs[Bool]("v(I) = 0"))
			a.When(
				"at exponent 0 the power is S, a fractional ideal of itself",
				func(b *Argument, zero Fact) {
					unit := b.Have(
						"S is a fractional ideal of itself",
						"submodule(«R», regular_module(field_ring(L)), S)",
						By(p[0], fractional_ideal.SubringSubmodule.Read(L).At(S, S), set_order.SubsetRefl.At(S)))
					b.Show(
						"the power at exponent 0 is S",
						By(
							unit,
							zero,
							At(
								ctx.AtTypeVars(zeroSignedPower, TypeBinder.BindA[A]()),
								b.Term("field_ring(L)"),
								S,
								I),
						))
				})
			a.Otherwise(
				"at a nonzero exponent I is invertible, and its signed powers are fractional ideals",
				func(b *Argument, nonzero Fact) {
					invertible := b.Have(
						"I is a nonzero maximal ideal, so invertible",
						"invertible_fractional(field_ring(L), S, I)",
						By(nonzero, support.At(I), p[1].At(I)),
					)
					b.Show(
						"the signed powers of an invertible ideal are fractional ideals",
						By(p[0], invertible, signed_power.SignedIdealPowerLaws.Read(L).At(S, I)))
				})
		})
	}),
})}

// FractionalExponentProductOnSupport — the fractional product of a maximal
// exponent vector is the product of its signed powers over any finite set
// holding its support: by definition it is the fold over the support, the
// fold is the finite product there, and the indices added outside the support
// contribute the unit S.
var FractionalExponentProductOnSupport = fractionalExponentProductOnSupportThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentProductOnSupport",
	Key:  "prop_c44df69c42bfa5cc",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int). ∀U:set(set(A)).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
			"finite(U)",
			"fun_support(int_of_num(0), v) ⊆ U",
		},
		Conclusion: "fractional_exponent_product(field_ring(L), S, v) = " +
			"module_sum(fractional_mul(field_ring(L), S), " +
			"    S, " +
			"    U, " +
			"    λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		unguardedFiniteProduct := unguardedFiniteProductSection(ctx)
		signedIdealPower := signedIdealPowerSection(ctx)
		zeroSignedPower := zeroSignedPowerSection(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			S *Expr[Set[A]],
			v *Arrow[Set[A], Int],
			U *Expr[Set[Set[A]]],
			given Fact,
		) {
			p := a.Conjuncts(
				given,
				"S is a subring of L",
				"nonzero maximal ideals are invertible",
				"v is a maximal exponent vector",
				"U is finite",
				"U holds the support of v")
			submodules := a.TermAs[Set[Set[A]]]("{J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}")
			product := a.TermAs[Fun3[Set[A], Set[A], A, Bool]]("fractional_mul(field_ring(L), S)")
			support := a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v)")
			signedPowers := a.TermAs[Fun2[Set[A], A, Bool]](
				"λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I))")
			monoid := a.Have(
				"the fractional ideals form a commutative monoid under multiplication",
				"comm_monoid_on({J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}, "+
					"    fractional_mul(field_ring(L), S), "+
					"    S)",
				By(p[0], fractional_ideal.FractionalIdealsCommMonoid.Read(L).At(S)),
			)
			factorsInMonoid := a.Have(
				"every signed power is a fractional ideal",
				"∀I:set(A). "+
					"    signed_ideal_power(field_ring(L), S, I, v(I)) ∈ "+
					"    {J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}",
				BySets(p[0], p[1], p[2], At(Read(SignedFactorSubmodule, L), S, v)),
			)
			finiteSupport := a.Have(
				"the support of v is finite",
				"finite(fun_support(int_of_num(0), v))",
				By(p[2], ExponentVectorMembership.Read(L).At(S, v)),
			)
			productAsFold := a.Have(
				"by definition the exponent product is the fold of the signed powers over the support",
				"fractional_exponent_product(field_ring(L), S, v) = "+
					"set_fold(λI:set(A). λJ:set(A). "+
					"        fractional_mul(field_ring(L), S, signed_ideal_power(field_ring(L), S, I, v(I)), J), "+
					"    fun_support(int_of_num(0), v), "+
					"    S)",
				Derive(func(b *Argument) {
					b.Do(Unfold(FractionalExponentProductDef))
					signedPower := b.Have(
						"each signed power is the monoid power of I or of its inverse",
						"(λI:set(A). λJ:set(A). "+
							"    fractional_mul(field_ring(L), S, signed_ideal_power(field_ring(L), S, I, v(I)), J)) = "+
							"λI:set(A). λJ:set(A). "+
							"    fractional_mul(field_ring(L), "+
							"        S, "+
							"        monoid_pow(fractional_mul(field_ring(L), S), "+
							"            S, "+
							"            COND(0 ≤ v(I), I, fractional_inverse(field_ring(L), S, I)), "+
							"            num_of_int(|v(I)|)), "+
							"        J)",
						Funext(),
						b.ForEach(func(I *Expr[Set[A]]) Action {
							return By(At(
								ctx.AtTypeVars(signedIdealPower, TypeBinder.BindA[A]()),
								b.Term("field_ring(L)"),
								S,
								I,
								v.Apply(I)))
						}))
					b.Show(
						"the definition's fold is the fold of the signed powers",
						By(signedPower))
				}),
			)
			productOnSupport := a.Have(
				"the fold over the support is the finite product of the signed powers there",
				"fractional_exponent_product(field_ring(L), S, v) = "+
					"module_sum(fractional_mul(field_ring(L), S), "+
					"    S, "+
					"    fun_support(int_of_num(0), v), "+
					"    λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I)))",
				By(
					productAsFold,
					finiteSupport,
					monoid,
					factorsInMonoid,
					At(
						ctx.AtTypeVars(unguardedFiniteProduct, TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]()),
						submodules,
						product,
						S,
						support,
						signedPowers),
				),
			)
			unitOffSupport := a.Have(
				"an index of U outside the support contributes the unit S",
				Statement{
					Binders: "∀I:set(A).",
					Hypotheses: []string{
						"I ∈ U",
						"I ∉ fun_support(int_of_num(0), v)",
					},
					Conclusion: "signed_ideal_power(field_ring(L), S, I, v(I)) = S",
				},
				By(
					At(
						functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
						a.TermAs[Int]("0"),
						v),
					At(ctx.AtTypeVars(zeroSignedPower, TypeBinder.BindA[A]()), a.Term("field_ring(L)"), S),
				),
			)
			a.Show(
				"enlarging the support to U adds only unit factors",
				By(
					productOnSupport,
					monoid,
					unitOffSupport,
					factorsInMonoid,
					p[3],
					p[4],
					finite_sum.ModuleSumSupport.At(submodules, product, S, U, support, signedPowers),
				))
		})
	}),
})}

// ExponentVectorOnSupport — an integer exponent vector supported in a finite
// set of nonzero maximal ideals is a maximal exponent vector.
var ExponentVectorOnSupport = exponentVectorOnSupportThm{family.Add(registry.ProofEntry{
	Name: "ExponentVectorOnSupport",
	Key:  "prop_649b8532a8a2663e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int). ∀U:set(set(A)).",
		Hypotheses: []string{
			"finite(U)",
			"fun_support(int_of_num(0), v) ⊆ U",
			"∀I:set(A). I ∈ U ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero}",
		},
		Conclusion: "v ∈ maximal_exponent_vectors(«R»)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			S *Expr[Set[A]],
			v *Arrow[Set[A], Int],
			U *Expr[Set[Set[A]]],
			given Fact,
		) {
			finiteSupport := a.Have(
				"the support of v lies in the finite set U, so is finite",
				"finite(fun_support(int_of_num(0), v))",
				By(given, finite_set.FiniteSubset.At(a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v)"), U)),
			)
			supported := a.Have(
				"v is supported on nonzero maximal ideals",
				"∀I:set(A). v(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero}",
				BySets(Normalized, given),
			)
			a.Show(
				"so v is a maximal exponent vector",
				By(supported, finiteSupport, ExponentVectorMembership.Read(L).At(S, v)))
		}),
})}

// FractionalExponentProductMul — the sum of two maximal exponent vectors is one,
// and its fractional product is the product of theirs: over the union U of the
// two supports all three products are finite products, and there the signed
// powers of each invertible maximal ideal add their exponents.
var FractionalExponentProductMul = fractionalExponentProductMulThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentProductMul",
	Key:  "prop_66c3fac669822b3",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v w:(set(A) → int).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
			"w ∈ maximal_exponent_vectors(«R»)",
		},
		Conclusion: "(λm:set(A). v(m) + w(m)) ∈ maximal_exponent_vectors(«R») ∧ " +
			"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + w(m)) = " +
			"fractional_mul(field_ring(L), " +
			"    S, " +
			"    fractional_exponent_product(field_ring(L), S, v), " +
			"    fractional_exponent_product(field_ring(L), S, w))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		v, w *Arrow[Set[A], Int],
		given Fact,
	) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero maximal ideals are invertible",
			"v is a maximal exponent vector",
			"w is a maximal exponent vector")
		combinedSupport, combinedSupportDef := a.LetAs[Set[Set[A]]](
			"U", "fun_support(int_of_num(0), v) ∪ fun_support(int_of_num(0), w)")
		sum := a.TermAs[Fun[Set[A], Int]]("λm:set(A). v(m) + w(m)")
		vData := a.Conjuncts(
			a.Have(
				"v has finite support on nonzero maximal ideals",
				"finite(fun_support(int_of_num(0), v)) ∧ "+
					"(∀I:set(A). v(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero})",
				By(p[2], ExponentVectorMembership.Read(L).At(S, v))),
			"v has finite support",
			"v is supported on nonzero maximal ideals")
		wData := a.Conjuncts(
			a.Have(
				"w has finite support on nonzero maximal ideals",
				"finite(fun_support(int_of_num(0), w)) ∧ "+
					"(∀I:set(A). w(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero})",
				By(p[3], ExponentVectorMembership.Read(L).At(S, w))),
			"w has finite support",
			"w is supported on nonzero maximal ideals")
		finiteUnion := a.Have(
			"the union U of the supports is finite",
			"finite(U)",
			By(
				Normalized,
				combinedSupportDef,
				vData[0],
				wData[0],
				finite_set.FiniteUnion.At(
					a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v)"),
					a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), w)"))),
		)
		supportsInUnion := a.Have(
			"each support lies in U",
			"fun_support(int_of_num(0), v) ⊆ U ∧ fun_support(int_of_num(0), w) ⊆ U",
			BySets(combinedSupportDef),
		)
		sumSupportInUnion := a.Have(
			"the support of v + w lies in U",
			"fun_support(int_of_num(0), λm:set(A). v(m) + w(m)) ⊆ U",
			Derive(func(b *Argument) {
				inUnion := b.Have(
					"an ideal in the support of v + w lies in U",
					"∀I:set(A). I ∈ fun_support(int_of_num(0), λm:set(A). v(m) + w(m)) ⇒ I ∈ U",
					Derive(func(b *Argument) {
						I := b.FixAs[Set[A]]("I")
						inSupport := b.Assume()
						either := b.Have(
							"v(I) + w(I) ≠ 0 forces v(I) ≠ 0 or w(I) ≠ 0",
							"v(I) ≠ 0 ∨ w(I) ≠ 0",
							ByArith(
								inSupport,
								At(
									functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
									b.TermAs[Int]("0"),
									sum,
									I)))
						b.Show(
							"either way I lies in one of the supports",
							BySets(either, combinedSupportDef))
					}))
				b.Show(
					"so the support of v + w lies in U",
					BySets(inUnion))
			}),
		)
		unionIdeals := a.Have(
			"every ideal in U is a nonzero maximal ideal",
			"∀I:set(A). I ∈ U ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero}",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				membership := b.Assume()
				inSomeSupport := b.Have(
					"I is in the support of v or of w",
					"v(I) ≠ 0 ∨ w(I) ≠ 0",
					BySets(membership, combinedSupportDef),
				)
				b.Show(
					"either support gives a nonzero maximal ideal",
					By(inSomeSupport, vData[1].At(I), wData[1].At(I)))
			}),
		)
		sumAdmissible := a.Have(
			"v + w is a maximal exponent vector",
			"(λm:set(A). v(m) + w(m)) ∈ maximal_exponent_vectors(«R»)",
			By(
				finiteUnion,
				sumSupportInUnion,
				unionIdeals,
				ExponentVectorOnSupport.Read(L).At(S, sum, combinedSupport)),
		)
		submodules := a.TermAs[Set[Set[A]]]("{J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}")
		product := a.TermAs[Fun3[Set[A], Set[A], A, Bool]]("fractional_mul(field_ring(L), S)")
		vPowers := a.TermAs[Fun2[Set[A], A, Bool]](
			"λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I))")
		wPowers := a.TermAs[Fun2[Set[A], A, Bool]](
			"λI:set(A). signed_ideal_power(field_ring(L), S, I, w(I))")
		monoid := a.Have(
			"the fractional ideals form a commutative monoid under multiplication",
			"comm_monoid_on({J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}, "+
				"    fractional_mul(field_ring(L), S), "+
				"    S)",
			By(p[0], fractional_ideal.FractionalIdealsCommMonoid.Read(L).At(S)),
		)
		productVOnUnion := a.Have(
			"the product at v is the finite product over U",
			"fractional_exponent_product(field_ring(L), S, v) = "+
				"module_sum(fractional_mul(field_ring(L), S), "+
				"    S, "+
				"    U, "+
				"    λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I)))",
			By(
				p[0],
				p[1],
				p[2],
				finiteUnion,
				supportsInUnion,
				FractionalExponentProductOnSupport.Read(L).At(S, v, combinedSupport)),
		)
		productWOnUnion := a.Have(
			"the product at w is the finite product over U",
			"fractional_exponent_product(field_ring(L), S, w) = "+
				"module_sum(fractional_mul(field_ring(L), S), "+
				"    S, "+
				"    U, "+
				"    λI:set(A). signed_ideal_power(field_ring(L), S, I, w(I)))",
			By(
				p[0],
				p[1],
				p[3],
				finiteUnion,
				supportsInUnion,
				FractionalExponentProductOnSupport.Read(L).At(S, w, combinedSupport)),
		)
		sumProductOnUnion := a.Have(
			"the product at v + w is the finite product over U",
			"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + w(m)) = "+
				"module_sum(fractional_mul(field_ring(L), S), "+
				"    S, "+
				"    U, "+
				"    λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I) + w(I)))",
			By(
				p[0],
				p[1],
				finiteUnion,
				sumSupportInUnion,
				sumAdmissible,
				FractionalExponentProductOnSupport.Read(L).At(S, sum, combinedSupport)),
		)
		factorsInMonoid := a.Have(
			"the signed powers at v and at w are fractional ideals",
			Statement{
				Binders:    "∀I:set(A).",
				Hypotheses: []string{"I ∈ U"},
				Conclusion: "signed_ideal_power(field_ring(L), S, I, v(I)) ∈ " +
					"{J:set(A) | submodule(«R», regular_module(field_ring(L)), J)} ∧ " +
					"signed_ideal_power(field_ring(L), S, I, w(I)) ∈ " +
					"{J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}",
			},
			BySets(
				p[0],
				p[1],
				p[2],
				p[3],
				At(Read(SignedFactorSubmodule, L), S, v),
				At(Read(SignedFactorSubmodule, L), S, w)),
		)
		pointwiseProduct := a.Have(
			"at each I in U, the power at v(I) + w(I) is the product of the powers",
			Statement{
				Binders:    "∀I:set(A).",
				Hypotheses: []string{"I ∈ U"},
				Conclusion: "signed_ideal_power(field_ring(L), S, I, v(I) + w(I)) = " +
					"fractional_mul(field_ring(L), " +
					"    S, " +
					"    signed_ideal_power(field_ring(L), S, I, v(I)), " +
					"    signed_ideal_power(field_ring(L), S, I, w(I)))",
			},
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				inUnion := b.Assume()
				invertible := b.Have(
					"I is a nonzero maximal ideal, so invertible",
					"invertible_fractional(field_ring(L), S, I)",
					By(inUnion, unionIdeals.At(I), p[1].At(I)),
				)
				b.Show(
					"signed powers of an invertible ideal add their exponents",
					By(p[0], invertible, signed_power.SignedIdealPowerLaws.Read(L).At(S, I)))
			}),
		)
		regroup := a.Have(
			"the finite product of the powers at v + w is the finite product of the pointwise products",
			"module_sum(fractional_mul(field_ring(L), S), "+
				"    S, "+
				"    U, "+
				"    λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I) + w(I))) = "+
				"module_sum(fractional_mul(field_ring(L), S), "+
				"    S, "+
				"    U, "+
				"    λI:set(A). "+
				"        fractional_mul(field_ring(L), "+
				"            S, "+
				"            signed_ideal_power(field_ring(L), S, I, v(I)), "+
				"            signed_ideal_power(field_ring(L), S, I, w(I))))",
			By(
				pointwiseProduct,
				At(
					finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Set[A]](), TypeBinder.BindD[Set[A]]()),
					product,
					S,
					combinedSupport,
					a.TermAs[Fun2[Set[A], A, Bool]]("λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I) + w(I))"),
					a.TermAs[Fun2[Set[A], A, Bool]](
						"λI:set(A). "+
							"    fractional_mul(field_ring(L), "+
							"        S, "+
							"        signed_ideal_power(field_ring(L), S, I, v(I)), "+
							"        signed_ideal_power(field_ring(L), S, I, w(I)))"))),
		)
		split := a.Have(
			"a finite product of pointwise products is the product of the two finite products",
			"module_sum(fractional_mul(field_ring(L), S), "+
				"    S, "+
				"    U, "+
				"    λI:set(A). "+
				"        fractional_mul(field_ring(L), "+
				"            S, "+
				"            signed_ideal_power(field_ring(L), S, I, v(I)), "+
				"            signed_ideal_power(field_ring(L), S, I, w(I)))) = "+
				"fractional_mul(field_ring(L), "+
				"    S, "+
				"    module_sum(fractional_mul(field_ring(L), S), "+
				"        S, "+
				"        U, "+
				"        λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I))), "+
				"    module_sum(fractional_mul(field_ring(L), S), "+
				"        S, "+
				"        U, "+
				"        λI:set(A). signed_ideal_power(field_ring(L), S, I, w(I))))",
			By(
				finiteUnion,
				monoid,
				factorsInMonoid,
				finite_sum.ModuleSumAdd.At(submodules, product, S, combinedSupport, vPowers, wPowers)),
		)
		a.Show(
			"the product at v + w is the product of those at v and w",
			By(productVOnUnion, productWOnUnion, sumProductOnUnion, split, regroup, sumAdmissible))
	}),
})}

// FractionalExponentProductZero — the zero exponent vector is a maximal
// exponent vector and its fractional product is S, the empty product.
var FractionalExponentProductZero = fractionalExponentProductZeroThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentProductZero",
	Key:  "prop_258f6b3d83a6b93c",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
		},
		Conclusion: "(λm:set(A). int_of_num(0)) ∈ maximal_exponent_vectors(«R») ∧ " +
			"fractional_exponent_product(field_ring(L), S, λm:set(A). int_of_num(0)) = S",
	},
		func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], given Fact) {
			zero := a.TermAs[Fun[Set[A], Int]]("λm:set(A). int_of_num(0)")
			empty := a.TermAs[Set[Set[A]]]("∅")
			emptySupport := a.Have(
				"0 has empty support",
				"fun_support(int_of_num(0), λm:set(A). int_of_num(0)) = ∅",
				BySets(),
			)
			zeroAdmissible := a.Have(
				"so 0 is a maximal exponent vector",
				"(λm:set(A). int_of_num(0)) ∈ maximal_exponent_vectors(«R»)",
				By(emptySupport, finite_set.FiniteRules, ExponentVectorMembership.Read(L).At(S, zero)),
			)
			supportInEmpty := a.Have(
				"the support of 0 lies in ∅",
				"fun_support(int_of_num(0), λm:set(A). int_of_num(0)) ⊆ ∅",
				BySets(),
			)
			emptyFinite := a.Have(
				"∅ is finite",
				"finite(∅⟨A:set(A)⟩)",
				By(finite_set.FiniteRules),
			)
			emptyProduct := a.Have(
				"the product at 0 is the empty product",
				"fractional_exponent_product(field_ring(L), S, λm:set(A). int_of_num(0)) = "+
					"module_sum(fractional_mul(field_ring(L), S), "+
					"    S, "+
					"    ∅, "+
					"    λI:set(A). signed_ideal_power(field_ring(L), S, I, int_of_num(0)))",
				By(
					given,
					zeroAdmissible,
					supportInEmpty,
					emptyFinite,
					FractionalExponentProductOnSupport.Read(L).At(S, zero, empty)),
			)
			a.Show(
				"the empty product is S",
				By(
					Normalized,
					zeroAdmissible,
					emptyProduct,
					At(
						finite_sum.ModuleSumEmpty.Inst(TypeBinder.BindB[Set[A]](), TypeBinder.BindD[Set[A]]()),
						a.TermAs[Fun3[Set[A], Set[A], A, Bool]]("fractional_mul(field_ring(L), S)"),
						S,
						a.TermAs[Fun2[Set[A], A, Bool]](
							"λI:set(A). signed_ideal_power(field_ring(L), S, I, int_of_num(0))")),
				))
		}),
})}

// FractionalExponentProductOpposite — the opposite of a maximal exponent
// vector is one, and its fractional product inverts the vector's: −v has the
// support of v, and the product at v + (−v) = 0 is S.
var FractionalExponentProductOpposite = fractionalExponentProductOppositeThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentProductOpposite",
	Key:  "prop_81fb507ff109f7fc",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
		},
		Conclusion: "(λm:set(A). -v(m)) ∈ maximal_exponent_vectors(«R») ∧ " +
			"fractional_mul(field_ring(L), " +
			"    S, " +
			"    fractional_exponent_product(field_ring(L), S, v), " +
			"    fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m))) = " +
			"S",
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], v *Arrow[Set[A], Int], given Fact) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero maximal ideals are invertible",
			"v is a maximal exponent vector")
		opposite := a.TermAs[Fun[Set[A], Int]]("λm:set(A). -v(m)")
		support := a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v)")
		vData := a.Conjuncts(
			a.Have(
				"v has finite support on nonzero maximal ideals",
				"finite(fun_support(int_of_num(0), v)) ∧ "+
					"(∀I:set(A). v(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero})",
				By(p[2], ExponentVectorMembership.Read(L).At(S, v))),
			"v has finite support",
			"v is supported on nonzero maximal ideals")
		sameSupport := a.Have(
			"−v has the support of v",
			"∀I:set(A). I ∈ fun_support(int_of_num(0), λm:set(A). -v(m)) ⇔ I ∈ fun_support(int_of_num(0), v)",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				b.Show(
					"−v(I) ≠ 0 exactly when v(I) ≠ 0",
					ByArith(
						At(
							functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
							b.TermAs[Int]("0"),
							opposite,
							I),
						At(
							functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
							b.TermAs[Int]("0"),
							v,
							I)))
			}),
		)
		oppositeSupport := a.Have(
			"the support of −v lies in that of v",
			"fun_support(int_of_num(0), λm:set(A). -v(m)) ⊆ fun_support(int_of_num(0), v)",
			BySets(sameSupport),
		)
		supportIdeals := a.Have(
			"every ideal in the support of v is a nonzero maximal ideal",
			"∀I:set(A). I ∈ fun_support(int_of_num(0), v) ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero}",
			By(
				vData[1],
				At(
					functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
					a.TermAs[Int]("0"),
					v)),
		)
		oppositeAdmissible := a.Have(
			"−v is a maximal exponent vector",
			"(λm:set(A). -v(m)) ∈ maximal_exponent_vectors(«R»)",
			By(
				vData[0],
				supportIdeals,
				oppositeSupport,
				ExponentVectorOnSupport.Read(L).At(S, opposite, support)),
		)
		cancel := a.Have(
			"v + (−v) = 0",
			"(λm:set(A). v(m) + -v(m)) = λm:set(A). int_of_num(0)",
			Funext(),
			a.ForEach(func(I *Expr[Set[A]]) Action { return ByArith() }),
		)
		a.Show(
			"the product at v times the product at −v is the product at 0, which is S",
			By(
				p[0],
				p[1],
				p[2],
				oppositeAdmissible,
				cancel,
				FractionalExponentProductMul.Read(L).At(S, v, opposite),
				FractionalExponentProductZero.Read(L).At(S),
			))
	}),
})}

// FractionalExponentProductSubmodule — the fractional product of a maximal
// exponent vector is a fractional ideal of S: it is a finite product of signed
// powers, each a fractional ideal.
var FractionalExponentProductSubmodule = fractionalExponentProductSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentProductSubmodule",
	Key:  "prop_a6e43d3f4f0c80bb",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
		},
		Conclusion: "submodule(«R», " +
			"    regular_module(field_ring(L)), " +
			"    fractional_exponent_product(field_ring(L), S, v))",
	},
		func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], v *Arrow[Set[A], Int], given Fact) {
			submodules := a.TermAs[Set[Set[A]]]("{J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}")
			product := a.TermAs[Fun3[Set[A], Set[A], A, Bool]]("fractional_mul(field_ring(L), S)")
			support := a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v)")
			powers := a.TermAs[Fun2[Set[A], A, Bool]](
				"λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I))")
			monoid := a.Have(
				"the fractional ideals form a commutative monoid under multiplication",
				"comm_monoid_on({J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}, "+
					"    fractional_mul(field_ring(L), S), "+
					"    S)",
				By(given, fractional_ideal.FractionalIdealsCommMonoid.Read(L).At(S)),
			)
			finiteSupport := a.Have(
				"the support of v is finite",
				"finite(fun_support(int_of_num(0), v))",
				By(given, ExponentVectorMembership.Read(L).At(S, v)),
			)
			factorsInMonoid := a.Have(
				"every signed power is a fractional ideal",
				"∀I:set(A). "+
					"    signed_ideal_power(field_ring(L), S, I, v(I)) ∈ "+
					"    {J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}",
				BySets(given, At(Read(SignedFactorSubmodule, L), S, v)),
			)
			productOnSupport := a.Have(
				"the product at v is the finite product over its support",
				"fractional_exponent_product(field_ring(L), S, v) = "+
					"module_sum(fractional_mul(field_ring(L), S), "+
					"    S, "+
					"    fun_support(int_of_num(0), v), "+
					"    λI:set(A). signed_ideal_power(field_ring(L), S, I, v(I)))",
				By(
					given,
					finiteSupport,
					set_order.SubsetRefl.At(support),
					FractionalExponentProductOnSupport.Read(L).At(S, v, support)),
			)
			inMonoid := a.Have(
				"a finite product in the monoid stays in it",
				"fractional_exponent_product(field_ring(L), S, v) ∈ "+
					"{J:set(A) | submodule(«R», regular_module(field_ring(L)), J)}",
				By(
					productOnSupport,
					monoid,
					finiteSupport,
					factorsInMonoid,
					finite_sum.ModuleSumIn.At(submodules, product, S, support, powers)),
			)
			a.Show(
				"so the product at v is a fractional ideal",
				BySets(inMonoid))
		}),
})}

// NaturalExponentLift — a finite natural exponent vector on nonzero maximal
// ideals, read as integers, is a maximal exponent vector, and its fractional
// product is its ideal product: the reading keeps the support, and for
// nonnegative exponents the two products are one fold.
var NaturalExponentLift = naturalExponentLiftThm{family.Add(registry.ProofEntry{
	Name: "NaturalExponentLift",
	Key:  "prop_2fbde9a59ce1af50",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → num).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"finite(fun_support(0, v))",
			"∀m:set(A). v(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}",
		},
		Conclusion: "(λm:set(A). int_of_num(v(m))) ∈ maximal_exponent_vectors(«R») ∧ " +
			"fractional_exponent_product(field_ring(L), S, λm:set(A). int_of_num(v(m))) = " +
			"ideal_exponent_product(«R», v)",
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], v *Arrow[Set[A], Nat], given Fact) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"v has finite support",
			"v is supported on nonzero maximal ideals")
		r := a.TermAs[RingOps[A]]("«R»")
		lift := a.TermAs[Fun[Set[A], Int]]("λm:set(A). int_of_num(v(m))")
		support := a.TermAs[Set[Set[A]]]("fun_support(0, v)")
		sameSupport := a.Have(
			"v read in ℤ has the support of v",
			"∀I:set(A). I ∈ fun_support(int_of_num(0), λm:set(A). int_of_num(v(m))) ⇔ I ∈ fun_support(0, v)",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				b.Show(
					"v(I) read in ℤ is nonzero exactly when v(I) is",
					By(
						At(
							functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
							b.TermAs[Int]("0"),
							lift,
							I),
						At(
							functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Nat]()),
							b.TermAs[Nat]("0"),
							v,
							I),
						int_embed.OfNumEq.At(b.TermAs[Nat]("v(I)"), b.TermAs[Nat]("0"))))
			}),
		)
		liftSupport := a.Have(
			"the support of v read in ℤ lies in that of v",
			"fun_support(int_of_num(0), λm:set(A). int_of_num(v(m))) ⊆ fun_support(0, v)",
			BySets(sameSupport),
		)
		supportIdeals := a.Have(
			"every ideal in the support of v is a nonzero maximal ideal",
			"∀I:set(A). I ∈ fun_support(0, v) ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero}",
			By(
				p[2],
				At(
					functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Nat]()),
					a.TermAs[Nat]("0"),
					v)),
		)
		liftAdmissible := a.Have(
			"v read in ℤ is a maximal exponent vector",
			"(λm:set(A). int_of_num(v(m))) ∈ maximal_exponent_vectors(«R»)",
			By(p[1], supportIdeals, liftSupport, ExponentVectorOnSupport.Read(L).At(S, lift, support)),
		)
		factorsIdeals := a.Have(
			"the factors of v are ideals of S",
			"∀m:set(A). v(m) ≠ 0 ⇒ ring_ideal(«R», m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				nonzero := b.Assume()
				b.Show(
					"a maximal ideal is an ideal",
					By(nonzero, p[2].At(m), ring_ideal.MaximalIdealIdeal.At(r, m)))
			}),
		)
		a.Show(
			"for nonnegative exponents the ideal product is the fractional product",
			By(liftAdmissible, p[0], p[1], factorsIdeals, IdealExponentProductAsFractional.Read(L).At(S, v)))
	}),
})}

// NonnegativeExponentLift — a nonnegative maximal exponent vector is a natural
// exponent vector read in ℤ whose fractional product is its ideal product: take
// n(m) = num_of_int(v(m)), which has the support of v, and lift it back.
var NonnegativeExponentLift = nonnegativeExponentLiftThm{family.Add(registry.ProofEntry{
	Name: "NonnegativeExponentLift",
	Key:  "prop_9d2c4ad2722ed7ae",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"v ∈ maximal_exponent_vectors(«R»)",
			"∀m:set(A). 0 ≤ v(m)",
		},
		Conclusion: "∃n:(set(A) → num). " +
			"    v = (λm:set(A). int_of_num(n(m))) ∧ " +
			"    finite(fun_support(0, n)) ∧ " +
			"    (∀m:set(A). n(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}) ∧ " +
			"    fractional_exponent_product(field_ring(L), S, v) = ideal_exponent_product(«R», n)",
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], v *Arrow[Set[A], Int], given Fact) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"v is a maximal exponent vector",
			"v is nonnegative")
		natural := a.TermAs[Fun[Set[A], Nat]]("λm:set(A). num_of_int(v(m))")
		values := a.Have(
			"each exponent of v is a natural number read in ℤ",
			"∀m:set(A). int_of_num(num_of_int(v(m))) = v(m)",
			By(p[2], int_embed.NumOfIntSection),
		)
		recover := a.Have(
			"v is n read in ℤ, for n(m) = num_of_int(v(m))",
			"v = λm:set(A). int_of_num(num_of_int(v(m)))",
			By(values),
		)
		sameSupport := a.Have(
			"n has the support of v",
			"∀I:set(A). I ∈ fun_support(0, λm:set(A). num_of_int(v(m))) ⇔ I ∈ fun_support(int_of_num(0), v)",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				b.Show(
					"n(I) ≠ 0 exactly when v(I) ≠ 0",
					By(
						Normalized,
						values.At(I),
						At(
							functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Nat]()),
							b.TermAs[Nat]("0"),
							natural,
							I),
						At(
							functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
							b.TermAs[Int]("0"),
							v,
							I),
						int_embed.OfNumEq.At(b.TermAs[Nat]("num_of_int(v(I))"), b.TermAs[Nat]("0"))))
			}),
		)
		naturalSupportIn := a.Have(
			"the support of n lies in that of v",
			"fun_support(0, λm:set(A). num_of_int(v(m))) ⊆ fun_support(int_of_num(0), v)",
			BySets(sameSupport),
		)
		vData := a.Conjuncts(
			a.Have(
				"v has finite support on nonzero maximal ideals",
				"finite(fun_support(int_of_num(0), v)) ∧ "+
					"(∀I:set(A). v(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero})",
				By(p[1], ExponentVectorMembership.Read(L).At(S, v))),
			"v has finite support",
			"v is supported on nonzero maximal ideals")
		finiteNatural := a.Have(
			"so n has finite support",
			"finite(fun_support(0, λm:set(A). num_of_int(v(m))))",
			By(
				vData[0],
				naturalSupportIn,
				finite_set.FiniteSubset.At(
					a.TermAs[Set[Set[A]]]("fun_support(0, λm:set(A). num_of_int(v(m)))"),
					a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v)"))),
		)
		naturalSupportIdeals := a.Have(
			"n is supported on nonzero maximal ideals",
			"∀m:set(A). num_of_int(v(m)) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}",
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				nonzero := b.Assume()
				vNonzero := b.Have(
					"n(m) ≠ 0 gives v(m) ≠ 0",
					"v(m) ≠ 0",
					By(
						Normalized,
						nonzero,
						values.At(m),
						int_embed.OfNumEq.At(b.TermAs[Nat]("num_of_int(v(m))"), b.TermAs[Nat]("0"))))
				b.Show(
					"the support of v is on nonzero maximal ideals",
					By(vNonzero, vData[1].At(m)))
			}),
		)
		lifted := a.Have(
			"the fractional product at n read in ℤ is the ideal product at n",
			"fractional_exponent_product(field_ring(L), S, λm:set(A). int_of_num(num_of_int(v(m)))) = "+
				"ideal_exponent_product(«R», λm:set(A). num_of_int(v(m)))",
			By(p[0], finiteNatural, naturalSupportIdeals, NaturalExponentLift.Read(L).At(S, natural)),
		)
		a.Take(natural)
		a.Show(
			"n is the natural exponent vector of v",
			By(recover, finiteNatural, naturalSupportIdeals, lifted))
	}),
})}

// NonnegativeExponentsUnique — two nonnegative maximal exponent vectors with the
// same fractional product are equal: both are natural vectors read in ℤ, and
// factorization into invertible maximal ideals is unique.
var NonnegativeExponentsUnique = nonnegativeExponentsUniqueThm{family.Add(registry.ProofEntry{
	Name: "NonnegativeExponentsUnique",
	Key:  "prop_2bf7c12067de1449",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v w:(set(A) → int).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
			"w ∈ maximal_exponent_vectors(«R»)",
			"∀m:set(A). 0 ≤ v(m) ∧ 0 ≤ w(m)",
			"fractional_exponent_product(field_ring(L), S, v) = " +
				"fractional_exponent_product(field_ring(L), S, w)",
		},
		Conclusion: "v = w",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		v, w *Arrow[Set[A], Int],
		given Fact,
	) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero maximal ideals are invertible",
			"v is a maximal exponent vector",
			"w is a maximal exponent vector",
			"v and w are nonnegative",
			"v and w have the same product")
		k, naturalV := a.ObtainAs[Fun[Set[A], Nat]](
			"v is a natural vector k read in ℤ, with fractional product its ideal product",
			"∃k:(set(A) → num). "+
				"    v = (λm:set(A). int_of_num(k(m))) ∧ "+
				"    finite(fun_support(0, k)) ∧ "+
				"    (∀m:set(A). k(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}) ∧ "+
				"    fractional_exponent_product(field_ring(L), S, v) = ideal_exponent_product(«R», k)",
			By(p[0], p[2], p[4], NonnegativeExponentLift.Read(L).At(S, v)),
			Named("k"),
		)
		n, naturalW := a.ObtainAs[Fun[Set[A], Nat]](
			"w is a natural vector n read in ℤ, with fractional product its ideal product",
			"∃n:(set(A) → num). "+
				"    w = (λm:set(A). int_of_num(n(m))) ∧ "+
				"    finite(fun_support(0, n)) ∧ "+
				"    (∀m:set(A). n(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}) ∧ "+
				"    fractional_exponent_product(field_ring(L), S, w) = ideal_exponent_product(«R», n)",
			By(p[0], p[3], p[4], NonnegativeExponentLift.Read(L).At(S, w)),
			Named("n"),
		)
		kParts := a.Conjuncts(
			naturalV,
			"v is k read in ℤ",
			"k has finite support",
			"k is supported on nonzero maximal ideals",
			"the product at v is the ideal product at k")
		nParts := a.Conjuncts(
			naturalW,
			"w is n read in ℤ",
			"n has finite support",
			"n is supported on nonzero maximal ideals",
			"the product at w is the ideal product at n")
		kInvertible := a.Have(
			"k is supported on invertible maximal ideals",
			"∀m:set(A). k(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ invertible_fractional(field_ring(L), S, m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				supported := b.Assume()
				b.Show(
					"a nonzero maximal ideal is invertible",
					By(supported, kParts[2].At(m), p[1].At(m)))
			}),
		)
		nInvertible := a.Have(
			"n is supported on invertible maximal ideals",
			"∀m:set(A). n(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ invertible_fractional(field_ring(L), S, m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				supported := b.Assume()
				b.Show(
					"a nonzero maximal ideal is invertible",
					By(supported, nParts[2].At(m), p[1].At(m)))
			}),
		)
		equalProducts := a.Have(
			"the ideal products at k and n agree",
			"ideal_exponent_product(«R», k) = ideal_exponent_product(«R», n)",
			By(Normalized, kParts[3], nParts[3], p[5]),
		)
		same := a.Have(
			"factorization into invertible maximal ideals is unique, so k = n",
			"k = n",
			By(
				p[0],
				kParts[1],
				kInvertible,
				nParts[1],
				nInvertible,
				equalProducts,
				IdealFactorizationUnique.Read(L).At(S, k, n)),
		)
		a.Show(
			"so v = w",
			By(same, kParts[0], nParts[0]))
	}),
})}

// ExponentVectorAbs — the absolute value of a maximal exponent vector is one:
// |v| has the support of v.
var ExponentVectorAbs = exponentVectorAbsThm{family.Add(registry.ProofEntry{
	Name: "ExponentVectorAbs",
	Key:  "prop_468180ae150b516d",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int).",
		Hypotheses: []string{"v ∈ maximal_exponent_vectors(«R»)"},
		Conclusion: "(λm:set(A). |v(m)|) ∈ maximal_exponent_vectors(«R»)",
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], v *Arrow[Set[A], Int], given Fact) {
		absolute := a.TermAs[Fun[Set[A], Int]]("λm:set(A). |v(m)|")
		vData := a.Conjuncts(
			a.Have(
				"v has finite support on nonzero maximal ideals",
				"finite(fun_support(int_of_num(0), v)) ∧ "+
					"(∀I:set(A). v(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero})",
				By(given, ExponentVectorMembership.Read(L).At(S, v))),
			"v has finite support",
			"v is supported on nonzero maximal ideals")
		sameSupport := a.Have(
			"|v| has the support of v",
			"∀I:set(A). I ∈ fun_support(int_of_num(0), λm:set(A). |v(m)|) ⇔ I ∈ fun_support(int_of_num(0), v)",
			Derive(func(b *Argument) {
				I := b.FixAs[Set[A]]("I")
				b.Show(
					"|v(I)| ≠ 0 exactly when v(I) ≠ 0",
					By(
						At(
							functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
							b.TermAs[Int]("0"),
							absolute,
							I),
						At(
							functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
							b.TermAs[Int]("0"),
							v,
							I),
						int_ring.AbsVanishes.At(b.TermAs[Int]("v(I)"))))
			}),
		)
		absoluteSupport := a.Have(
			"the support of |v| lies in that of v",
			"fun_support(int_of_num(0), λm:set(A). |v(m)|) ⊆ fun_support(int_of_num(0), v)",
			BySets(sameSupport),
		)
		supportIdeals := a.Have(
			"every ideal in the support of v is a nonzero maximal ideal",
			"∀I:set(A). I ∈ fun_support(int_of_num(0), v) ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero}",
			By(
				vData[1],
				At(
					functions.InFunSupport.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Int]()),
					a.TermAs[Int]("0"),
					v)),
		)
		a.Show(
			"so |v| is a maximal exponent vector",
			By(
				vData[0],
				absoluteSupport,
				supportIdeals,
				At(
					Read(ExponentVectorOnSupport, L),
					S,
					absolute,
					a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v)"))))
	}),
})}

// ExponentVectorMin — the pointwise minimum of two maximal exponent vectors is
// one: its support lies in the union of the two supports.
var ExponentVectorMin = exponentVectorMinThm{family.Add(registry.ProofEntry{
	Name: "ExponentVectorMin",
	Key:  "prop_5ee72420e4ca522d",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v w:(set(A) → int).",
		Hypotheses: []string{
			"v ∈ maximal_exponent_vectors(«R»)",
			"w ∈ maximal_exponent_vectors(«R»)",
		},
		Conclusion: "(λm:set(A). COND(v(m) ≤ w(m), v(m), w(m))) ∈ maximal_exponent_vectors(«R»)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		v, w *Arrow[Set[A], Int],
		given Fact,
	) {
		p := a.Conjuncts(
			given,
			"v is a maximal exponent vector",
			"w is a maximal exponent vector")
		vData := a.Conjuncts(
			a.Have(
				"v has finite support on nonzero maximal ideals",
				"finite(fun_support(int_of_num(0), v)) ∧ "+
					"(∀I:set(A). v(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero})",
				By(p[0], ExponentVectorMembership.Read(L).At(S, v))),
			"v has finite support",
			"v is supported on nonzero maximal ideals")
		wData := a.Conjuncts(
			a.Have(
				"w has finite support on nonzero maximal ideals",
				"finite(fun_support(int_of_num(0), w)) ∧ "+
					"(∀I:set(A). w(I) ≠ 0 ⇒ maximal_ideal(«R», I) ∧ I ≠ {L.zero})",
				By(p[1], ExponentVectorMembership.Read(L).At(S, w))),
			"w has finite support",
			"w is supported on nonzero maximal ideals")
		vSupport := a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v)")
		wSupport := a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), w)")
		finiteMinimum := a.Have(
			"the support of min(v, w) lies in the finite union of the two supports",
			"finite(fun_support(int_of_num(0), λm:set(A). COND(v(m) ≤ w(m), v(m), w(m))))",
			BySets(
				vData[0],
				wData[0],
				finite_set.FiniteUnion.At(vSupport, wSupport),
				finite_set.FiniteSubset.At(
					a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), λm:set(A). COND(v(m) ≤ w(m), v(m), w(m)))"),
					a.TermAs[Set[Set[A]]]("fun_support(int_of_num(0), v) ∪ fun_support(int_of_num(0), w)"))),
		)
		minimumIdeals := a.Have(
			"min(v, w) is supported on nonzero maximal ideals",
			"∀m:set(A). COND(v(m) ≤ w(m), v(m), w(m)) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}",
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				nonzero := b.Assume()
				either := b.Have(
					"v(m) ≠ 0 or w(m) ≠ 0",
					"v(m) ≠ 0 ∨ w(m) ≠ 0",
					By(nonzero))
				b.Show(
					"either way m is a nonzero maximal ideal",
					By(either, vData[1].At(m), wData[1].At(m)))
			}),
		)
		a.Show(
			"so min(v, w) is a maximal exponent vector",
			By(
				minimumIdeals,
				finiteMinimum,
				At(
					Read(ExponentVectorMembership, L),
					S,
					a.TermAs[Fun[Set[A], Int]]("λm:set(A). COND(v(m) ≤ w(m), v(m), w(m))"))))
	}),
})}

// FractionalExponentProductInjective — two maximal exponent vectors with the
// same fractional product are equal: add t = |v| + |w| to both, compare the
// nonnegative vectors v + t and w + t, and cancel t.
var FractionalExponentProductInjective = fractionalExponentProductInjectiveThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentProductInjective",
	Key:  "prop_c9d109001845a3df",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v w:(set(A) → int).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
			"w ∈ maximal_exponent_vectors(«R»)",
			"fractional_exponent_product(field_ring(L), S, v) = " +
				"fractional_exponent_product(field_ring(L), S, w)",
		},
		Conclusion: "v = w",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		v, w *Arrow[Set[A], Int],
		given Fact,
	) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero maximal ideals are invertible",
			"v is a maximal exponent vector",
			"w is a maximal exponent vector",
			"v and w have the same product")
		shift, shiftDef := a.LetAs[Fun[Set[A], Int]]("t", "λm:set(A). |v(m)| + |w(m)|")
		absV := a.TermAs[Fun[Set[A], Int]]("λm:set(A). |v(m)|")
		absW := a.TermAs[Fun[Set[A], Int]]("λm:set(A). |w(m)|")
		absolute := a.Have(
			"|v| and |w| are maximal exponent vectors",
			"(λm:set(A). |v(m)|) ∈ maximal_exponent_vectors(«R») ∧ "+
				"(λm:set(A). |w(m)|) ∈ maximal_exponent_vectors(«R»)",
			By(p[2], p[3], ExponentVectorAbs.Read(L).At(S, v), ExponentVectorAbs.Read(L).At(S, w)),
		)
		shiftAdmissible := a.Have(
			"so is t",
			"t ∈ maximal_exponent_vectors(«R»)",
			By(p[0], p[1], absolute, shiftDef, FractionalExponentProductMul.Read(L).At(S, absV, absW)),
		)
		shiftedV := a.Have(
			"v + t is a maximal exponent vector, with product that at v times that at t",
			"(λm:set(A). v(m) + t(m)) ∈ maximal_exponent_vectors(«R») ∧ "+
				"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + t(m)) = "+
				"fractional_mul(field_ring(L), "+
				"    S, "+
				"    fractional_exponent_product(field_ring(L), S, v), "+
				"    fractional_exponent_product(field_ring(L), S, t))",
			By(p[0], p[1], p[2], shiftAdmissible, FractionalExponentProductMul.Read(L).At(S, v, shift)),
		)
		shiftedW := a.Have(
			"w + t is a maximal exponent vector, with product that at w times that at t",
			"(λm:set(A). w(m) + t(m)) ∈ maximal_exponent_vectors(«R») ∧ "+
				"fractional_exponent_product(field_ring(L), S, λm:set(A). w(m) + t(m)) = "+
				"fractional_mul(field_ring(L), "+
				"    S, "+
				"    fractional_exponent_product(field_ring(L), S, w), "+
				"    fractional_exponent_product(field_ring(L), S, t))",
			By(p[0], p[1], p[3], shiftAdmissible, FractionalExponentProductMul.Read(L).At(S, w, shift)),
		)
		shiftedNonnegative := a.Have(
			"v + t and w + t are nonnegative",
			"∀m:set(A). 0 ≤ v(m) + t(m) ∧ 0 ≤ w(m) + t(m)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("m")
				shiftAt := b.Have(
					"t(m) = |v(m)| + |w(m)|",
					"t(m) = |v(m)| + |w(m)|",
					By(Normalized, shiftDef))
				b.Show(
					"−|v(m)| ≤ v(m) and −|w(m)| ≤ w(m)",
					ByArith(
						shiftAt,
						int_ring.AbsNonneg.At(b.TermAs[Int]("v(m)")),
						int_ring.AbsNonneg.At(b.TermAs[Int]("w(m)")),
						int_ring.AbsBounds.At(b.TermAs[Int]("v(m)"), b.TermAs[Int]("|v(m)|")),
						int_ring.AbsBounds.At(b.TermAs[Int]("w(m)"), b.TermAs[Int]("|w(m)|"))))
			}),
		)
		equalShiftedProducts := a.Have(
			"the products at v + t and w + t agree",
			"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + t(m)) = "+
				"fractional_exponent_product(field_ring(L), S, λm:set(A). w(m) + t(m))",
			By(shiftedV, shiftedW, p[4]),
		)
		equalShifted := a.Have(
			"nonnegative exponents are unique, so v + t = w + t",
			"(λm:set(A). v(m) + t(m)) = λm:set(A). w(m) + t(m)",
			By(
				p[0],
				p[1],
				equalShiftedProducts,
				shiftedNonnegative,
				shiftedV,
				shiftedW,
				At(
					Read(NonnegativeExponentsUnique, L),
					S,
					a.TermAs[Fun[Set[A], Int]]("λm:set(A). v(m) + t(m)"),
					a.TermAs[Fun[Set[A], Int]]("λm:set(A). w(m) + t(m)"))),
		)
		a.Show(
			"cancel t at each ideal",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("m")
				atM := b.Have(
					"v(m) + t(m) = w(m) + t(m)",
					"v(m) + t(m) = w(m) + t(m)",
					By(Normalized, equalShifted))
				b.Show(
					"so v(m) = w(m)",
					ByArith(atM))
			}))
	}),
})}

// IntegralIdealExponents — a nonzero ideal of S is the fractional product of a
// nonnegative maximal exponent vector: it factors into invertible nonzero
// maximal ideals with natural exponents, which read in ℤ.
var IntegralIdealExponents = integralIdealExponentsThm{family.Add(registry.ProofEntry{
	Name: "IntegralIdealExponents",
	Key:  "prop_f15bdf2fcbba2324",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S I:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀H:set(A). ring_ideal(«R», H) ∧ H ≠ {L.zero} ⇒ finite_ideal_height(«R», H)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"ring_ideal(«R», I)",
			"I ≠ {L.zero}",
		},
		Conclusion: "∃v:(set(A) → int). " +
			"    v ∈ maximal_exponent_vectors(«R») ∧ " +
			"    (∀m:set(A). 0 ≤ v(m)) ∧ " +
			"    fractional_exponent_product(field_ring(L), S, v) = I",
	}, func(a *Argument, L field.FieldFact[on.L], S, I *Expr[Set[A]], given Fact) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero ideals have finite height",
			"nonzero maximal ideals are invertible",
			"I is an ideal of S",
			"I is not zero")
		r := a.TermAs[RingOps[A]]("«R»")
		zeroIn := a.Have(
			"the ideal I holds zero",
			"L.zero ∈ I",
			By(p[3], ring_ideal.IdealZero.At(r, I)))
		containing := a.Have(
			"a maximal ideal holding the nonzero I is nonzero, so invertible",
			"∀m:set(A). maximal_ideal(«R», m) ∧ I ⊆ m ⇒ invertible_fractional(field_ring(L), S, m)",
			Derive(func(b *Argument) {
				m := b.FixAs[Set[A]]("m")
				holds := b.Assume()
				nonzero := b.Have(
					"I ⊆ m and I ≠ {zero}, so m ≠ {zero}",
					"m ≠ {L.zero}",
					BySets(zeroIn, p[4], holds))
				b.Show(
					"a nonzero maximal ideal is invertible",
					By(holds, nonzero, p[2].At(m)))
			}))
		n, factorization := a.ObtainAs[Fun[Set[A], Nat]](
			"I factors into invertible nonzero maximal ideals with natural exponents n",
			"∃n:(set(A) → num). "+
				"    finite(fun_support(0, n)) ∧ "+
				"    (∀m:set(A). "+
				"        n(m) ≠ 0 ⇒ "+
				"        maximal_ideal(«R», m) ∧ m ≠ {L.zero} ∧ invertible_fractional(field_ring(L), S, m)) ∧ "+
				"    I = ideal_exponent_product(«R», n)",
			By(p[0], p[3], p[4], p[1].At(I), containing, IdealFactorizationExists.Read(L).At(S, I)),
			Named("n"),
		)
		lifted := a.Have(
			"n read in ℤ is a maximal exponent vector, with fractional product the ideal product of n",
			"(λm:set(A). int_of_num(n(m))) ∈ maximal_exponent_vectors(«R») ∧ "+
				"fractional_exponent_product(field_ring(L), S, λm:set(A). int_of_num(n(m))) = "+
				"ideal_exponent_product(«R», n)",
			By(p[0], factorization, NaturalExponentLift.Read(L).At(S, n)),
		)
		a.Take(a.TermAs[Fun[Set[A], Int]]("λm:set(A). int_of_num(n(m))"))
		a.Show(
			"n read in ℤ is a nonnegative exponent vector of I",
			By(lifted, factorization, int_embed.EmbedNonneg))
	}),
})}

// FractionalExponentsRead — a fractional ideal that is the product of a
// maximal exponent vector has that vector as its exponents: the chosen
// exponents realize I by the definition of the choice, and any maximal
// exponent vector realizing I equals them, the product being injective.
var FractionalExponentsRead = fractionalExponentsReadThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentsRead",
	Key:  "prop_1d8dbac8627ff961",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S I:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"∃v:(set(A) → int). " +
				"    v ∈ maximal_exponent_vectors(«R») ∧ fractional_exponent_product(field_ring(L), S, v) = I",
		},
		Conclusion: "fractional_exponents(field_ring(L), S, I) ∈ maximal_exponent_vectors(«R») ∧ " +
			"fractional_exponent_product(field_ring(L), S, fractional_exponents(field_ring(L), S, I)) = I ∧ " +
			"(∀v:(set(A) → int). " +
			"    v ∈ maximal_exponent_vectors(«R») ∧ fractional_exponent_product(field_ring(L), S, v) = I ⇒ " +
			"    v = fractional_exponents(field_ring(L), S, I))",
	}, func(a *Argument, L field.FieldFact[on.L], S, I *Expr[Set[A]], given Fact) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero maximal ideals are invertible",
			"I is the product at some maximal exponent vector")
		exponents := a.TermAs[Fun[Set[A], Int]]("fractional_exponents(field_ring(L), S, I)")
		chosen := a.Have(
			"the chosen exponents are a maximal exponent vector realizing I",
			"fractional_exponents(field_ring(L), S, I) ∈ maximal_exponent_vectors(«R») ∧ "+
				"fractional_exponent_product(field_ring(L), S, fractional_exponents(field_ring(L), S, I)) = I",
			Unfold(FractionalExponentsDef),
		)
		unique := a.Have(
			"any maximal exponent vector realizing I is the chosen one",
			Statement{
				Binders: "∀v:(set(A) → int).",
				Hypotheses: []string{
					"v ∈ maximal_exponent_vectors(«R»)",
					"fractional_exponent_product(field_ring(L), S, v) = I",
				},
				Conclusion: "v = fractional_exponents(field_ring(L), S, I)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Set[A], Int]]("v")
				realizes := b.Assume()
				b.Show(
					"the product is injective",
					By(p[0], p[1], chosen, realizes, FractionalExponentProductInjective.Read(L).At(S, v, exponents)))
			}),
		)
		a.Show(
			"the chosen exponents realize I, and only they do",
			By(chosen, unique))
	}),
})}

// FractionalExponentProductIntegral — the fractional product of a maximal
// exponent vector is an ideal of S exactly when every exponent is nonnegative:
// an integral product is a nonzero ideal, invertible with the product at −v,
// whose nonnegative exponents are those of v since the product is injective;
// nonnegative exponents make it a product of ideals.
var FractionalExponentProductIntegral = fractionalExponentProductIntegralThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentProductIntegral",
	Key:  "prop_7478a2cd8de2ca94",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v:(set(A) → int).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀H:set(A). ring_ideal(«R», H) ∧ H ≠ {L.zero} ⇒ finite_ideal_height(«R», H)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
		},
		Conclusion: "ring_ideal(«R», fractional_exponent_product(field_ring(L), S, v)) ⇔ " +
			"∀m:set(A). 0 ≤ v(m)",
	}, func(a *Argument, L field.FieldFact[on.L], S *Expr[Set[A]], v *Arrow[Set[A], Int], given Fact) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero ideals have finite height",
			"nonzero maximal ideals are invertible",
			"v is a maximal exponent vector")
		opposite := a.TermAs[Fun[Set[A], Int]]("λm:set(A). -v(m)")
		product := a.TermAs[Set[A]]("fractional_exponent_product(field_ring(L), S, v)")
		oppositeProduct := a.TermAs[Set[A]](
			"fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m))")
		a.Iff()
		a.Forward(
			"an integral product has nonnegative exponents",
			func(b *Argument, ideal Fact) {
				cancel := b.Have(
					"−v is a maximal exponent vector whose product times the product at v is S",
					"(λm:set(A). -v(m)) ∈ maximal_exponent_vectors(«R») ∧ "+
						"fractional_mul(field_ring(L), "+
						"    S, "+
						"    fractional_exponent_product(field_ring(L), S, v), "+
						"    fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m))) = "+
						"S",
					By(p[0], p[2], p[3], FractionalExponentProductOpposite.Read(L).At(S, v)))
				fractionals := b.Have(
					"the products at v and at −v are fractional ideals",
					"submodule(«R», "+
						"    regular_module(field_ring(L)), "+
						"    fractional_exponent_product(field_ring(L), S, v)) ∧ "+
						"submodule(«R», "+
						"    regular_module(field_ring(L)), "+
						"    fractional_exponent_product(field_ring(L), S, λm:set(A). -v(m)))",
					By(
						p[0],
						p[2],
						p[3],
						cancel,
						FractionalExponentProductSubmodule.Read(L).At(S, v),
						FractionalExponentProductSubmodule.Read(L).At(S, opposite)))
				invertible := b.Have(
					"so the product at v is invertible",
					"invertible_fractional(field_ring(L), S, fractional_exponent_product(field_ring(L), S, v))",
					By(
						p[0],
						cancel,
						fractionals,
						fractional_ideal.FractionalInverseUnique.Read(L).At(S, product, oppositeProduct)))
				nonzero := b.Have(
					"an invertible ideal is not zero",
					"fractional_exponent_product(field_ring(L), S, v) ≠ {L.zero}",
					BySets(p[0], invertible, fractional_ideal.InvertibleFractionalNonzero.Read(L).At(S, product)))
				u, factored := b.ObtainAs[Fun[Set[A], Int]](
					"the ideal is the product at a nonnegative maximal exponent vector u",
					"∃u:(set(A) → int). "+
						"    u ∈ maximal_exponent_vectors(«R») ∧ "+
						"    (∀m:set(A). 0 ≤ u(m)) ∧ "+
						"    fractional_exponent_product(field_ring(L), S, u) = "+
						"    fractional_exponent_product(field_ring(L), S, v)",
					By(p[0], p[1], p[2], ideal, nonzero, IntegralIdealExponents.Read(L).At(S, product)),
					Named("u"))
				same := b.Have(
					"the product is injective, so v = u",
					"v = u",
					By(p[0], p[2], p[3], factored, FractionalExponentProductInjective.Read(L).At(S, v, u)))
				b.Show(
					"so v is nonnegative",
					By(Normalized, same, factored))
			})
		a.Backward(
			"nonnegative exponents give an integral product",
			func(b *Argument, nonnegative Fact) {
				ringS := b.Have(
					"S is a ring under L's operations",
					"comm_ring_on(«R»)",
					By(p[0], comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(S)))
				r := b.TermAs[RingOps[A]]("«R»")
				n, natural := b.ObtainAs[Fun[Set[A], Nat]](
					"v is a natural vector n read in ℤ, with fractional product its ideal product",
					"∃n:(set(A) → num). "+
						"    v = (λm:set(A). int_of_num(n(m))) ∧ "+
						"    finite(fun_support(0, n)) ∧ "+
						"    (∀m:set(A). n(m) ≠ 0 ⇒ maximal_ideal(«R», m) ∧ m ≠ {L.zero}) ∧ "+
						"    fractional_exponent_product(field_ring(L), S, v) = ideal_exponent_product(«R», n)",
					By(p[0], p[3], nonnegative, NonnegativeExponentLift.Read(L).At(S, v)),
					Named("n"))
				factors := b.Have(
					"the factors at n are ideals of S",
					"∀m:set(A). n(m) ≠ 0 ⇒ ring_ideal(«R», m)",
					Derive(func(c *Argument) {
						m := c.FixAs[Set[A]]("m")
						supported := c.Assume()
						c.Show(
							"a maximal ideal is an ideal",
							By(supported, natural, ring_ideal.MaximalIdealIdeal.At(r, m)))
					}))
				b.Show(
					"a finite product of ideals is an ideal",
					By(natural, factors, IdealExponentProductIntegral.Read(ringS).At(n)))
			})
	}),
})}

// FractionalExponentProductContainment — one fractional exponent product lies
// in another exactly when its exponents are at least the other's at every
// maximal ideal: (v) ⊆ (w) holds exactly when (v)(w)⁻¹, the product at v − w,
// lies in S, which is v − w ≥ 0.
var FractionalExponentProductContainment = fractionalExponentProductContainmentThm{family.Add(registry.ProofEntry{
	Name: "FractionalExponentProductContainment",
	Key:  "prop_3257c9a66cd773e8",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀S:set(A). ∀v w:(set(A) → int).",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"∀H:set(A). ring_ideal(«R», H) ∧ H ≠ {L.zero} ⇒ finite_ideal_height(«R», H)",
			"∀m:set(A). maximal_ideal(«R», m) ∧ m ≠ {L.zero} ⇒ invertible_fractional(field_ring(L), S, m)",
			"v ∈ maximal_exponent_vectors(«R»)",
			"w ∈ maximal_exponent_vectors(«R»)",
		},
		Conclusion: "fractional_exponent_product(field_ring(L), S, v) ⊆ " +
			"fractional_exponent_product(field_ring(L), S, w) ⇔ " +
			"∀m:set(A). w(m) ≤ v(m)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		S *Expr[Set[A]],
		v, w *Arrow[Set[A], Int],
		given Fact,
	) {
		p := a.Conjuncts(
			given,
			"S is a subring of L",
			"nonzero ideals have finite height",
			"nonzero maximal ideals are invertible",
			"v is a maximal exponent vector",
			"w is a maximal exponent vector")
		productV := a.TermAs[Set[A]]("fractional_exponent_product(field_ring(L), S, v)")
		productW := a.TermAs[Set[A]]("fractional_exponent_product(field_ring(L), S, w)")
		oppositeW := a.TermAs[Fun[Set[A], Int]]("λm:set(A). -w(m)")
		productOppositeW := a.TermAs[Set[A]](
			"fractional_exponent_product(field_ring(L), S, λm:set(A). -w(m))")
		difference := a.TermAs[Fun[Set[A], Int]]("λm:set(A). v(m) + -w(m)")
		productDifference := a.TermAs[Set[A]](
			"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + -w(m))")
		inverseW := a.Have(
			"the product at −w inverts the product at w",
			"(λm:set(A). -w(m)) ∈ maximal_exponent_vectors(«R») ∧ "+
				"fractional_mul(field_ring(L), "+
				"    S, "+
				"    fractional_exponent_product(field_ring(L), S, w), "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). -w(m))) = "+
				"S",
			By(p[0], p[2], p[4], FractionalExponentProductOpposite.Read(L).At(S, w)))
		quotient := a.Have(
			"v − w is a maximal exponent vector, and its product is the product at v times that at −w",
			"(λm:set(A). v(m) + -w(m)) ∈ maximal_exponent_vectors(«R») ∧ "+
				"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + -w(m)) = "+
				"fractional_mul(field_ring(L), "+
				"    S, "+
				"    fractional_exponent_product(field_ring(L), S, v), "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). -w(m)))",
			By(p[0], p[2], p[3], inverseW, FractionalExponentProductMul.Read(L).At(S, v, oppositeW)))
		restoreV := a.Have(
			"(v − w) + w = v",
			"(λm:set(A). v(m) + -w(m) + w(m)) = v",
			Funext(),
			a.ForEach(func(m *Expr[Set[A]]) Action { return ByArith() }))
		multiplyBack := a.Have(
			"the product at v − w times the product at w is the product at v",
			"fractional_mul(field_ring(L), "+
				"    S, "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + -w(m)), "+
				"    fractional_exponent_product(field_ring(L), S, w)) = "+
				"fractional_exponent_product(field_ring(L), S, v)",
			By(p[0], p[2], p[4], quotient, restoreV, FractionalExponentProductMul.Read(L).At(S, difference, w)))
		differenceFractional := a.Have(
			"the products at w and at v − w are fractional ideals",
			"submodule(«R», "+
				"    regular_module(field_ring(L)), "+
				"    fractional_exponent_product(field_ring(L), S, w)) ∧ "+
				"submodule(«R», "+
				"    regular_module(field_ring(L)), "+
				"    fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + -w(m)))",
			By(
				p[0],
				p[2],
				p[4],
				quotient,
				FractionalExponentProductSubmodule.Read(L).At(S, w),
				FractionalExponentProductSubmodule.Read(L).At(S, difference)))
		unitTimesW := a.Have(
			"S times the product at w is the product at w",
			"fractional_mul(field_ring(L), S, S, fractional_exponent_product(field_ring(L), S, w)) = "+
				"fractional_exponent_product(field_ring(L), S, w)",
			By(p[0], differenceFractional, fractional_ideal.FractionalMulOne.Read(L).At(S, productW)))
		integralIff := a.Have(
			"the product at v − w lies in S exactly when v − w is nonnegative",
			"fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + -w(m)) ⊆ S ⇔ "+
				"∀m:set(A). 0 ≤ v(m) + -w(m)",
			By(
				p[0],
				p[1],
				p[2],
				quotient,
				differenceFractional,
				fractional_ideal.IntegralIdealFractional.Read(L).At(S, productDifference),
				FractionalExponentProductIntegral.Read(L).At(S, difference)))
		a.Iff()
		a.Forward(
			"containment forces w ≤ v",
			func(b *Argument, contained Fact) {
				timesInverse := b.Have(
					"multiplying by the product at −w keeps the containment",
					"fractional_mul(field_ring(L), "+
						"    S, "+
						"    fractional_exponent_product(field_ring(L), S, v), "+
						"    fractional_exponent_product(field_ring(L), S, λm:set(A). -w(m))) ⊆ "+
						"fractional_mul(field_ring(L), "+
						"    S, "+
						"    fractional_exponent_product(field_ring(L), S, w), "+
						"    fractional_exponent_product(field_ring(L), S, λm:set(A). -w(m)))",
					By(
						contained,
						fractional_ideal.FractionalMulMono.Read(L).At(
							S, productV, productW, productOppositeW, productOppositeW),
						set_order.SubsetRefl.At(productOppositeW)))
				differenceNonnegative := b.Have(
					"so the product at v − w lies in S, and v − w is nonnegative",
					"∀m:set(A). 0 ≤ v(m) + -w(m)",
					By(timesInverse, inverseW, quotient, integralIff))
				b.Show(
					"so w ≤ v at every maximal ideal",
					ByArith(differenceNonnegative))
			})
		a.Backward(
			"w ≤ v gives the containment",
			func(b *Argument, ordered Fact) {
				differenceNonnegative := b.Have(
					"v − w is nonnegative",
					"∀m:set(A). 0 ≤ v(m) + -w(m)",
					ByArith(ordered))
				timesW := b.Have(
					"the product at v − w lies in S, and multiplying by the product at w keeps the containment",
					"fractional_mul(field_ring(L), "+
						"    S, "+
						"    fractional_exponent_product(field_ring(L), S, λm:set(A). v(m) + -w(m)), "+
						"    fractional_exponent_product(field_ring(L), S, w)) ⊆ "+
						"fractional_mul(field_ring(L), S, S, fractional_exponent_product(field_ring(L), S, w))",
					By(
						differenceNonnegative,
						integralIff,
						fractional_ideal.FractionalMulMono.Read(L).At(S, productDifference, S, productW, productW),
						set_order.SubsetRefl.At(productW)))
				b.Show(
					"the product at v lies in the product at w",
					By(unitTimesW, multiplyBack, timesW))
			})
	}),
})}
