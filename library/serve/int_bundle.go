package serve

import (
	"fmt"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	registry "github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/euc-ai/xugo/prover/solver/omega"
)

// InstallIntBundle populates omega's IntLemmaBundle — the injection seam
// the integer (`int` type) decision layer reads its named theorems through.
// Sibling of InstallNatBundle / InstallRealBundle; once installed, the int
// `arith` path is sound (every leaf derives a real kernel proof; a non-test
// build panics at the placeholder seam if a field is nil).
//
// Every field binds a theorem over ℤ that a chapter of int_num proves or
// defines, from one of three sources:
//
// - direct fromEntry() — the ℤ laws the int chapters prove, whose normal form
// matches the leaf shape (up to the auto-orient in macroEq);
// - defNorm() — the operators defined in ℤ's own vocabulary (int_gt /
// int_ge / int_abs / int_max / int_min / int_sgn / int_divides) carry no
// proof; the defining equation IS the bundle leaf;
// - fromGeneral() — leaves whose entry normalizes to a CNF clause / curried-iff
// with a different binder order than the leaf wants; PromiseForGeneral's
// Normalize-key adapter canonicalizes.
//
// Nothing here reads a theorem over ℝ: the capability's foundation is ℤ's
// chapters and what they stand on.
//
// In a non-test build a degraded leaf panics at the placeholder seam (no
// fabricator). The corpus binding test (TestInstallIntBundleBindingBuilds,
// fabricator-free) is the soundness ground truth — it exercises every field
// and is the only place orientation/shape drift surfaces.
func InstallIntBundle() {
	defNorm := func(name string) *prop.PropWrapper {
		return prop.WrapProp(proof.NewScript(env()).ConstDefNormalized(name))
	}
	fromGeneral := func(general core.Term) *prop.PropWrapper {
		return prop.WrapProp(PromiseForGeneral(prop.MakeProp(general)))
	}
	// dividesDefOrdered: defNorm("int_divides") re-∀-closed in the DividesDef
	// field's contractual binder order — [divisor, dividend], i.e.
	// `∀d e. (∃z. e = d·z) ⇔ int_divides(d, e)` (see the field doc in
	// prover/solver/omega/int_lemmas.go), the order intDividesDefIff's instAll passes.
	// The raw normalized def does NOT bind in that order: Normalize's ∀-closure
	// follows first occurrence in the body, and the dividend occurs first in
	// `∃x. e = d·x`, so ConstDefNormalized yields ∀e d — instantiating it at
	// [d, e] would arg-swap the leaf's iff and every int_divides goal/hyp would
	// panic at the placeholder seam (regression-pinned in int_bundle_test.go
	// TestInstallIntLemmaBundleBindingLeafSeams). The correct order is located
	// from the int_divides application itself (not a hard-coded permutation),
	// so this is insensitive to Normalize's binder-order convention; the ⇔ is
	// oriented ∃-form-left to the same contract (EqSym if the def ever flips).
	// Pure re-generalization/orientation — kernel derivation, no new proof
	// obligations, no recorded-certificate impact.
	dividesDefOrdered := func() *prop.PropWrapper {
		body, vars := defNorm("int_divides").StripConclForAll()
		l, r, ok := prop.MatchesIFF(body.Conclusion())
		if !ok {
			panic("InstallIntLemmaBundle: normalized int_divides def is not an iff")
		}
		dArg, eArg, ok := omega.MatchesIntDivides(r)
		if !ok {
			// Convention drift: the const application ended up on the left.
			// Re-orient to the contract (∃-form ⇔ int_divides) with EqSym.
			if dArg, eArg, ok = omega.MatchesIntDivides(l); !ok {
				panic("InstallIntLemmaBundle: normalized int_divides def has no " +
					"top-level int_divides application on either side of the iff")
			}
			body = body.EqSym()
		}
		ordered := make([]core.VarTerm, 0, 2)
		for _, want := range []core.Term{dArg, eArg} {
			for _, v := range vars {
				if want.AlphaEquals(v) {
					ordered = append(ordered, v)
				}
			}
		}
		if len(ordered) != 2 {
			panic("InstallIntLemmaBundle: normalized int_divides def binders do " +
				"not match the int_divides application's two args")
		}
		return body.ConclForAllList(ordered...)
	}
	// ── Term vocabulary for fromGeneral shapes ───────────────────────────────
	intT := dsl.IntType
	intPlus := dsl.IntPlusMeta.Term()
	intStar := dsl.IntStarMeta.Term()
	intLt := dsl.IntLtMeta.Term()
	intLe := dsl.IntLeMeta.Term()
	intOfNum := dsl.IntOfNumMeta.Term()
	intNeg := dsl.IntNegMeta.Term()
	intSub := dsl.IntSubMeta.Term()
	intAbs := dsl.IntAbsMeta.Term()
	intDvd := dsl.IntDividesMeta.Term()
	intDiv := dsl.IntDivMeta.Term()
	intRem := dsl.IntRemMeta.Term()
	intPow := dsl.IntPowMeta.Term()
	nNum := ext.Var(ext.TermName("n"), dsl.NumType)

	iplus := func(a, b core.Term) core.Term { return ext.Apply(intPlus, a, b) }
	istar := func(a, b core.Term) core.Term { return ext.Apply(intStar, a, b) }
	ilt := func(a, b core.Term) core.Term { return ext.Apply(intLt, a, b) }
	ile := func(a, b core.Term) core.Term { return ext.Apply(intLe, a, b) }
	ineg := func(a core.Term) core.Term { return ext.Apply(intNeg, a) }
	isub := func(a, b core.Term) core.Term { return ext.Apply(intSub, a, b) }
	iabs := func(a core.Term) core.Term { return ext.Apply(intAbs, a) }
	idvd := func(a, b core.Term) core.Term { return ext.Apply(intDvd, a, b) }
	idiv := func(a, b core.Term) core.Term { return ext.Apply(intDiv, a, b) }
	irem := func(a, b core.Term) core.Term { return ext.Apply(intRem, a, b) }
	ilit := func(n uint64) core.Term { return ext.Apply(intOfNum, omega.Numeral(n)) }

	eqT := func(a, b core.Term) core.Term { return core.Eq(a, b) }
	implyT := func(a, b core.Term) core.Term { return ext.Apply(prop.IMPLY, a, b) }
	orT := func(a, b core.Term) core.Term { return ext.Apply(prop.OR, a, b) }
	notT := func(p core.Term) core.Term { return ext.Apply(prop.NOT, p) }
	iv := func(name string) *ext.TermWrapper { return ext.Var(ext.TermName(name), intT) }
	ForAll := ext.ForAll

	a, b, c, d, p, x, y, z := iv("a"), iv("b"), iv("c"), iv("d"), iv("p"), iv("x"), iv("y"), iv("z")
	m, n, q := iv("m"), iv("n"), iv("q")

	// ── General shapes (mirror InstallRealBundle's, instantiated for int) ────

	// add2General: ∀a b c d. (a ⋈₁ b) ⇒ (c ⋈₂ d) ⇒ (a+c ⋈₃ b+d)
	add2General := func(p1, p2, p3 func(core.Term, core.Term) core.Term) core.Term {
		return ForAll(a, b, c, d)(
			implyT(p1(a, b), implyT(p2(c, d), p3(iplus(a, c), iplus(b, d)))))
	}
	// addLcancelGeneral: ∀p x y. ((p+x) ⋈ (p+y)) ⇔ (x ⋈ y)
	addLcancelGeneral := func(rel func(core.Term, core.Term) core.Term) core.Term {
		return ForAll(p, x, y)(eqT(rel(iplus(p, x), iplus(p, y)), rel(x, y)))
	}
	// scaleGeneral: ∀c a b. (&0 ⋈ c) ⇒ (a ⋈ b) ⇒ (c·a ⋈ c·b)
	scaleGeneral := func(rel func(core.Term, core.Term) core.Term) core.Term {
		return ForAll(c, a, b)(
			implyT(rel(ilit(0), c), implyT(rel(a, b), rel(istar(c, a), istar(c, b)))))
	}
	// lessEqOfEqGeneral: ∀a b. (a=b) ⇒ (a≤b)
	lessEqOfEqGeneral := ForAll(a, b)(implyT(eqT(a, b), ile(a, b)))
	// mulPosGeneral: ∀x y. (&0 ⋈ x) ⇒ (&0 ⋈ y) ⇒ (&0 ⋈ x·y) [x, y]
	mulPosGeneral := func(rel func(core.Term, core.Term) core.Term) core.Term {
		return ForAll(x, y)(implyT(rel(ilit(0), x), implyT(rel(ilit(0), y), rel(ilit(0), istar(x, y)))))
	}
	// lessEqTransGeneral: ∀x y z. (x≤y) ⇒ (y≤z) ⇒ (x≤z)
	lessEqTransGeneral := ForAll(x, y, z)(implyT(ile(x, y), implyT(ile(y, z), ile(x, z))))
	// mulEqZeroGeneral: ∀x y. (x·y = &0) ⇔ (x=&0 ∨ y=&0) (MulEqZero shape).
	// Orientation chosen to match the omega leaf's wantL `(a·b = &0)` directly;
	// macroEq doesn't equate IFF sides that differ only by EQ orientation, so
	// the bundle field must carry the leaf-side LHS form (`x·y = &0`, not
	// `&0 = x·y`). Normalize handles the entry↔general orientation flip.
	mulEqZeroGeneral := ForAll(x, y)(eqT(eqT(istar(x, y), ilit(0)), orT(eqT(x, ilit(0)), eqT(y, ilit(0)))))
	// negFlipShape: ∀x. (&0 ⋈ −x) ⇔ (x ⋈ &0) (NegNonneg/NegPositiveIffNegative; leaf wants flipped form)
	negFlipShape := func(rel func(core.Term, core.Term) core.Term) core.Term {
		return ForAll(x)(eqT(rel(ilit(0), ineg(x)), rel(x, ilit(0))))
	}
	// lessThanTrichotomyShape: ∀a b. ((a<b) ∨ (b<a)) ∨ (a=b) (LessThanTrichotomy, leaf-wanted order)
	lessThanTrichotomyShape := ForAll(a, b)(orT(orT(ilt(a, b), ilt(b, a)), eqT(a, b)))

	// Move-across (leaf-wanted iff shapes, [x, y, z]):
	lessEqSubAddRightShape := ForAll(x, y, z)(eqT(ile(isub(x, y), z), ile(x, iplus(z, y))))
	lessEqSubAddLeftShape := ForAll(x, y, z)(eqT(ile(x, isub(y, z)), ile(iplus(x, z), y)))
	lessThanSubAddRightShape := ForAll(x, y, z)(eqT(ilt(isub(x, y), z), ilt(x, iplus(z, y))))
	lessThanSubAddLeftShape := ForAll(x, y, z)(eqT(ilt(x, isub(y, z)), ilt(iplus(x, z), y)))
	eqSubRightAddShape := ForAll(x, y, z)(eqT(eqT(isub(x, y), z), eqT(x, iplus(z, y))))
	eqSubLeftAddShape := ForAll(x, y, z)(eqT(eqT(x, isub(y, z)), eqT(iplus(x, z), y)))

	// ── Div/rem distribution + int_div/int_rem ↔ divides shapes ──────────────────────
	// The leaf contracts for DivMulAdd / RemMulAdd, binder order
	// [residual, divisor, multiple] (intDivMulAdd / intRemMulAdd's instAll).
	// The remainder law has no guard: at a zero divisor int_rem is the
	// identity and n·p is &0 — the corpus states it unconditionally.
	//   DivMulAdd: ∀m n p. ~(n=&0) ⇒ (int_div(m + n·p, n) = int_div(m,n) + p)
	divMulAddShape := ForAll(m, n, p)(
		implyT(notT(eqT(n, ilit(0))),
			eqT(idiv(iplus(m, istar(n, p)), n), iplus(idiv(m, n), p))))
	//   RemMulAdd: ∀m n p. int_rem(m + n·p, n) = int_rem(m, n)
	remMulAddShape := ForAll(m, n, p)(
		eqT(irem(iplus(m, istar(n, p)), n), irem(m, n)))
	// mulAddLaw reads a contract above off its corpus pack. The corpus
	// states each law as a four-way pack of ∀-clauses
	// over the four spellings of the dividend (int_div_rem.DivMulAddClauses
	// / RemMulAddClauses); the leaf's spelling is the pack's FOURTH
	// clause, `p + n·m`, read with the residual first and the multiple
	// last. A fromGeneral binding cannot reach it — the pack's normalized
	// key is the pack's own, and no entry states the one clause — so the
	// clause is projected (∧-elimination, kernel-faithful and
	// promise-transparent) and re-∀-closed in the leaf's binder order; the
	// result is α-checked against the contract here, at install.
	mulAddLaw := func(pack registry.EntryLike, contract core.Term) *prop.PropWrapper {
		w := fromEntryAsStated(pack)
		for i := 0; i < 3; i++ {
			l, r, ok := prop.MatchesAND(w.Conclusion())
			if !ok {
				panic(fmt.Sprintf("InstallIntLemmaBundle: %s is not a four-way conjunction (clause %d)",
					pack.Entry().Name, i+1))
			}
			w = w.DeriveTrans(prop.HypAND1(l, r))
		}
		// ∀m n p. φ(m, n, p), read at (multiple, divisor, residual) and
		// closed as ∀residual divisor multiple — the fourth clause's m is
		// the multiple and its p the residual.
		residual, divisor, multiple := core.Var("residual", intT), core.Var("divisor", intT), core.Var("multiple", intT)
		w = w.ConclForAllInsts(multiple, divisor, residual).ConclForAllList(residual, divisor, multiple)
		if !w.Conclusion().AlphaEquals(contract) {
			panic(fmt.Sprintf("InstallIntLemmaBundle: %s's fourth clause does not read as the leaf contract:\n got  %s\n want %s",
				pack.Entry().Name, ext.PrintTerm(w.Conclusion()), ext.PrintTerm(contract)))
		}
		return w
	}
	// DivisorBoundedByDividend leaf shape: ∀d e. divides(d,e) ⇒ e≠&0 ⇒ |d|≤|e|
	divisorBoundedByDividendShape := ForAll(d, c)(
		implyT(idvd(d, c),
			implyT(notT(eqT(c, ilit(0))), ile(iabs(d), iabs(c)))))
	// ── int Euclidean int_div/int_rem shapes ─────────────────────────────────────────
	// DivisionAlgorithm: ~(n=&0) ⇒ (m = int_div(m,n)·n + int_rem(m,n) ∧ &0≤int_rem(m,n) ∧ int_rem(m,n)<|n|)
	divisionAlgorithmShape := ForAll(m, n)(
		implyT(notT(eqT(n, ilit(0))),
			prop.And(eqT(m, iplus(istar(idiv(m, n), n), irem(m, n))),
				prop.And(ile(ilit(0), irem(m, n)), ilt(irem(m, n), iabs(n))))))
	// RemUpperAbs (the general n≠0 upper bound of
	// int_div_rem.DivisionAlgorithm): ∀n m. (n=&0) ∨ (int_rem(m,n) < |n|).
	// Binder order [n, m] mirrors the omega leaf's instAll order ([n, m]).
	// Leaf is implyLeaf-wrapped.
	//
	// NOT fromGeneral: the single-clause form is no entry's statement, so
	// PromiseForGeneral's key-exact lookup would panic "no corpus theorem
	// registered" the first time a replayed Arith() step forces the leaf. It
	// is a weakening of DivisionAlgorithm — derived at bind time via
	// omega.DivisionRemUpperAbs (see the field wiring below), the same
	// adapter class as CurryIffConj / MulCancelToScale.
	// DivModUnique: ((m=q·n+r ∧ &0≤r) ∧ r<|n|) ⇒ (q=int_div(m,n) ∧ r=int_rem(m,n)).
	// Conjunction association `((A∧B)∧C)` mirrors the omega leaf's wantL exactly
	// (omega's intDivModUniqWitness builds it left-associated).
	// The entry normalizes to the 4-CNF; fromGeneral on this curried form adapts.
	divModUniqueShape := ForAll(m, q, n, c)(
		implyT(prop.And(prop.And(eqT(m, iplus(istar(q, n), c)), ile(ilit(0), c)),
			ilt(c, iabs(n))),
			prop.And(eqT(q, idiv(m, n)), eqT(c, irem(m, n)))))

	// RemBelowDivisor leaf shape: ∀n m. &0<n ⇒ int_rem(m,n) < n (binder order [n, m] mirrors
	// the omega leaf's instAll order; its normal form is the CNF clause
	// `(¬(&0<n)) ∨ (int_rem(m,n)<n)`; fromGeneral adapts by Normalize key).
	remBelowDivisorShape := ForAll(n, m)(
		implyT(ilt(ilit(0), n), ilt(irem(m, n), n)))

	// RemNonneg leaf shape: ∀n m. (n=&0) ∨ (&0 ≤ int_rem(m,n)) [binder order n, m
	// matches the omega leaf's instAll order [n, m]].
	remNonnegShape := ForAll(n, m)(
		orT(eqT(n, ilit(0)), ile(ilit(0), irem(m, n))))

	// DivByOne / RemByOne normal form: ∀n. (n = int_div(n,&1)). The leaf wants
	// (int_div(m,&1) = m) — alpha-equivalent up to orientation, macroEq
	// auto-orients. Direct fromEntry suffices; below.

	// ── int_pow recursion: PowClauses' two clauses, one apiece ─────────────
	// PowClauses states `∀x. x^0 = &1 ∧ ∀n. x^suc(n) = x · x^n`; each
	// clause is projected under the shared ∀x and closed again.
	powClauses, powX := fromEntryAsStated(int_pow.PowClauses).StripConclForAll()
	powZeroPart, powSucPart, okPow := prop.MatchesAND(powClauses.Conclusion())
	if !okPow {
		panic("InstallIntBundle: int_pow.PowClauses is not a conjunction under its ∀x")
	}
	intPowZero := powClauses.DeriveTrans(prop.HypAND0(powZeroPart, powSucPart)).ConclForAllList(powX...) // ⊢ ∀x. int_pow x 0 = int_of_num 1
	intPowSuc := powClauses.DeriveTrans(prop.HypAND1(powZeroPart, powSucPart)).ConclForAllList(powX...)  // ⊢ ∀x n. int_pow x (suc n) = x · int_pow x n

	// LessEqOfEq wired via fromGeneral first (the entry normalizes to a CNF
	// clause), then LessEqOfEqSwapped derived from it by the kernel composition the
	// num/real bundles use.
	lessEqOfEq := fromGeneral(lessEqOfEqGeneral)

	// QuotientExactOfDivides: the entry's normal form is `∀m n. ((m = n·int_div(m,n)) ⇔ divides(n,m)) ∧
	// ((m = int_div(m,n)·n) ⇔ divides(n,m))`.
	// The outer ∀'s wrap the conjunction (unlike real_pow, which has each
	// conjunct independently ∀-bound), so strip the ∀'s first, then project
	// the SECOND conjunct (the one with the leaf's div·n factor order), take
	// its right-to-left direction `divides ⊢ m = div·n`, EqSym to flip the
	// equality, re-discharge, re-generalize.
	mulDivConj := fromEntry(int_div_rem.DividesIffQuotientExact)
	mulDivStripped, mulDivVars := mulDivConj.StripConclForAll() // body: iff1 ∧ iff2
	aMD, bMD, okMD := prop.MatchesAND(mulDivStripped.Conclusion())
	if !okMD {
		panic("InstallIntLemmaBundle: int_div_rem.DividesIffQuotientExact's body is not a conjunction")
	}
	mulDivRightIff := mulDivStripped.DeriveTrans(prop.HypAND1(aMD, bMD)) // ⊢ (m = int_div(m,n)·n) ⇔ divides(n,m)
	// RightAssume: {divides} ⊢ (m = div·n); EqSym: {divides} ⊢ (div·n = m)
	_, dividesAtom, _ := prop.MatchesIFF(mulDivRightIff.Conclusion())
	mulDivDerived := mulDivRightIff.RightAssume().EqSym()
	// PromoteHyp to ⊢ divides ⇒ (div·n = m), then re-∀.
	mulDivImpl := mulDivDerived.PromoteHyp(dividesAtom).ConclForAllList(mulDivVars...)

	intBundle := &omega.IntLemmaBundle{
		// ── Ring AC + identity/distribution ──────────────────────────────────
		AddSym:           fromEntry(int_ring.AddSym),
		AddAssoc:         fromEntry(int_ring.AddAssoc),
		MulSym:           fromEntry(int_ring.MulSym),
		MulAssoc:         fromEntry(int_ring.MulAssoc),
		AddLeftIdentity:  fromEntry(int_ring.AddLeftIdentity),
		AddRightIdentity: fromEntry(int_ring.AddRightIdentity),
		MulLeftIdentity:  fromEntry(int_ring.MulLeftIdentity),
		MulLeftZero:      fromEntry(int_ring.MulLeftZero),
		LeftDistrib:      fromEntry(int_ring.LeftDistrib),
		RightDistrib:     fromEntry(int_ring.RightDistrib),

		// ── int_of_num homomorphism bridge ───────────────────────────────────
		// The ∀-closed shape the leaf's macroEq instantiates at concrete
		// numerals.
		OfNumAdd: fromEntry(int_embed.OfNumAdd),
		OfNumMul: fromEntry(int_embed.OfNumMul),
		OfNumLt:  fromEntry(int_embed.OfNumLt),
		OfNumLe:  fromEntry(int_embed.OfNumLe),
		OfNumEq:  fromEntry(int_embed.OfNumEq),

		// ── Order basics / duality ───────────────────────────────────────────
		NotLessThan:       fromEntry(int_ring.NotLessThan),
		NotLessEq:         fromEntry(int_ring.NotLessEq),
		LessEqAntisym:     omega.CurryIffConj(fromEntry(int_ring.LessEqAntisym)),
		LessEqOfEq:        lessEqOfEq,
		LessEqOfEqSwapped: omega.DeriveIntLessEqOfEqSwapped(lessEqOfEq),
		LessEqTrans:       fromGeneral(lessEqTransGeneral),

		// ── Pairwise inequality addition (CNF-clause normal forms, fromGeneral) ──
		LessEqAdd2:         fromGeneral(add2General(ile, ile, ile)),
		LessThanAdd2:       fromGeneral(add2General(ilt, ilt, ilt)),
		LessEqLessThanAdd2: fromGeneral(add2General(ile, ilt, ilt)),
		LessThanLessEqAdd2: fromGeneral(add2General(ilt, ile, ilt)),

		// ── Additive left cancellation (iffs flipped, fromGeneral) ───────────
		LessEqAddLeft:   fromGeneral(addLcancelGeneral(ile)),
		LessThanAddLeft: fromGeneral(addLcancelGeneral(ilt)),

		// ── Monotone scaling (CNF-clause normal forms, fromGeneral) ──────────
		// LessEqCancelMulLeft / LessThanCancelMulLeft: the leaf is the curried
		// implication, the entry states the premises conjoined; the two
		// normalize to the same clause. The sign premise is STRICT in
		// both — `&0 ≤ c` cancels nothing.
		LessEqCancelMulLeft: fromGeneral(ForAll(c, a, b)(
			implyT(ilt(ilit(0), c), implyT(ile(istar(c, a), istar(c, b)), ile(a, b))))),
		LessThanCancelMulLeft: fromGeneral(ForAll(c, a, b)(
			implyT(ilt(ilit(0), c), implyT(ilt(istar(c, a), istar(c, b)), ilt(a, b))))),

		LessEqMulLeft:   fromGeneral(scaleGeneral(ile)),
		LessThanMulLeft: fromGeneral(scaleGeneral(ilt)),

		// ── Sign-known nonlinear fragment + integral domain ─────────────────
		LessEqMul:              fromGeneral(mulPosGeneral(ile)),
		MulPos:                 fromGeneral(mulPosGeneral(ilt)),
		MulEqZero:              fromGeneral(mulEqZeroGeneral),
		NegNonneg:              fromGeneral(negFlipShape(ile)),
		NegPositiveIffNegative: fromGeneral(negFlipShape(ilt)),

		// ── `>`/`≥` and subtraction, negation ────────────────────────────────
		// The flipped orders are defined in ℤ's own vocabulary, so each
		// definition IS its leaf.
		GreaterIffLess:     defNorm("int_gt"),
		GreaterEqIffLessEq: defNorm("int_ge"),
		SubDef:             fromEntry(int_ring.SubAddNeg),
		NegAdd:             fromEntry(int_ring.NegAdd),
		NegNeg:             fromEntry(int_ring.NegNeg),
		NegZero:            fromEntry(int_ring.NegZero),
		MulRightNeg:        fromEntry(int_ring.MulRightNeg),

		// ── Relation move-across (iffs, fromGeneral by Normalize key) ────────
		LessEqSubAddRight:   fromGeneral(lessEqSubAddRightShape),
		LessEqSubAddLeft:    fromGeneral(lessEqSubAddLeftShape),
		LessThanSubAddRight: fromGeneral(lessThanSubAddRightShape),
		LessThanSubAddLeft:  fromGeneral(lessThanSubAddLeftShape), // the add/sub exchange law, up to alpha
		EqSubRightAdd:       fromGeneral(eqSubRightAddShape),
		EqSubLeftAdd:        fromGeneral(eqSubLeftAddShape),

		// ── ℤ discreteness — direct bind (normal form matches leaf shape) ───
		Discrete: fromEntry(int_embed.Discrete),

		// ── Piecewise operator definitions ───────────────────────────────────
		// The absolute value, max, min and sign are defined as the
		// conditionals the case-split engine wants, so each definition IS
		// its leaf.
		AbsBySign: defNorm("int_abs"),
		MaxDef:    defNorm("int_max"),
		MinDef:    defNorm("int_min"),
		SgnDef:    defNorm("int_sgn"),

		// ── int trichotomy (3-literal OR, different binder order) ────────────
		LessThanTrichotomy: fromGeneral(lessThanTrichotomyShape),

		// ── int_pow recursion (the definition's two equations) ───────────────
		PowZero: intPowZero,
		PowSuc:  intPowSuc,
		// The exponent laws a monomial's factors multiply by (omega's
		// monomial.go): a sum of exponents, and a power of a power.
		PowAdd: fromEntryAsStated(int_pow.PowAdd),
		PowPow: fromEntryAsStated(int_pow.PowPow),

		// ── int order/disjunction for bounded enum ──────────────────────────
		LessEqSplit: fromEntry(int_ring.LessEqSplit),

		// ── Image sign split ────────────────────────────────────────────
		Image: fromEntry(int_construction.Image),

		// ── int_divides definition (re-∀-closed to the field's [d, e] binder
		// contract — see dividesDefOrdered above) ─────────────────────────
		DividesDef: dividesDefOrdered(),

		// ── int Euclidean int_div/int_rem ───────────────────────────────────────────
		// Mix of direct fromEntry (matching shape) and fromGeneral (curried/iff
		// reshape). RemBelowDivisor / DivByOne / RemByOne are int-native (no real twin); RemBelowDivisor's
		// normal form is `(¬(&0<n)) ∨ (int_rem(x,n)<n)` — fromGeneral
		// canonicalizes against the leaf's curried implication shape.
		DivisionIdentity: fromEntry(int_div_rem.DivisionIdentity),
		RemNonneg:        fromGeneral(remNonnegShape),
		RemBelowDivisor:  fromGeneral(remBelowDivisorShape),
		RemUpperAbs:      omega.DivisionRemUpperAbs(fromEntry(int_div_rem.DivisionAlgorithm)),
		DivModUnique:     fromGeneral(divModUniqueShape),
		DivByZero:        fromEntry(int_div_rem.DivByZero),
		RemByZero:        fromEntry(int_div_rem.RemByZero),
		DivByOne:         fromEntry(int_div_rem.DivByOne),
		RemByOne:         fromEntry(int_div_rem.RemByOne),

		// ── Square / pow-sign / abs ordering ───────────────────────────────
		// PowNonneg / PowPos: the entries normalize to the CNF clause
		// `¬(0⋈x) ∨ (0⋈x^n)`; the leaf wants the curried implication
		// `(0⋈x) ⇒ (0⋈x^n)`, which fromGeneral reconstructs.
		SquareNonneg:             fromEntry(int_ring.SquareNonneg),
		SquareOfAbs:              fromEntry(int_pow.SquareOfAbs),
		NegEqZero:                fromEntry(int_ring.NegEqZero),
		AbsLessEqIffPowTwoLessEq: fromEntry(int_pow.AbsLessEqIffPowTwoLessEq),
		AbsTriangle:              fromEntry(int_ring.AbsTriangle),
		PowNonneg: fromGeneral(ForAll(x, nNum)(
			implyT(ile(ilit(0), x), ile(ilit(0), ext.Apply(intPow, x, nNum))))),
		PowPos: fromGeneral(ForAll(x, nNum)(
			implyT(ilt(ilit(0), x), ilt(ilit(0), ext.Apply(intPow, x, nNum))))),
		PowTwoNonneg: fromEntry(int_pow.PowTwoNonneg),

		// ── int_div/int_rem ↔ divides bridges (mostly direct; DivisorBoundedByDividend and
		// QuotientExactOfDivides need shape adapters) ──────────────────────────────────
		DividesIffRemZero:        fromEntry(int_div_rem.DividesIffRemZero),
		DivisorBoundedByDividend: fromGeneral(divisorBoundedByDividendShape),
		QuotientExactOfDivides:   mulDivImpl,
		OfNumDiv:                 fromEntry(int_div_rem.OfNumDiv),
		OfNumRem:                 fromEntry(int_div_rem.OfNumRem),

		// ── int_div/int_rem distribution + agent-invoked + quantifier ───────────────
		// DivMulAdd / RemMulAdd: the fourth clause of each pack, re-closed in
		// the leaf's binder order (mulAddLaw above). The four clauses are
		// not α-variants of one another — they differ by the commutativity
		// of + and ·, which Normalize does not apply — so the pack's key is
		// the pack's and a fromGeneral binding would resolve to no entry.
		DivMulAdd:         mulAddLaw(int_div_rem.DivMulAddClauses, divMulAddShape),
		RemMulAdd:         mulAddLaw(int_div_rem.RemMulAddClauses, remMulAddShape),
		DivisionAlgorithm: fromGeneral(divisionAlgorithmShape),
		OfNumPow:          fromEntry(int_pow.OfNumPow),
		ForallNonneg:      fromEntry(int_embed.ForallNonneg),
		ExistsNonneg:      fromEntry(int_embed.ExistsNonneg),

		// ── abs/sgn algebraic laws ──────────────────────────────────────────
		AbsMul:        fromEntry(int_ring.AbsMul),
		AbsEven:       fromEntryAsStated(int_ring.AbsEven),
		AbsIdempotent: fromEntryAsStated(int_ring.AbsIdempotent),
		OfNumAbs:      fromEntry(int_embed.OfNumAbs),
		SgnMul:        fromEntry(int_ring.SgnMul),
		SgnOdd:        fromEntryAsStated(int_ring.SgnOdd),
	}
	omega.SetIntLemmaBundle(intBundle)
	// A derived field names the entries it is derived from: a field bound
	// by identity resolves itself, and an unknown identity fails closed.
	roots, foundation := computeBundleCapability(intBundle, map[string][]core.PropKey{
		"GreaterIffLess":         {},
		"GreaterEqIffLessEq":     {},
		"AbsBySign":              {},
		"MaxDef":                 {},
		"MinDef":                 {},
		"SgnDef":                 {},
		"LessEqAntisym":          entryKeys(int_ring.LessEqAntisym),
		"LessEqOfEqSwapped":      entryKeys(int_ring.LessEqOfEq),
		"PowZero":                entryKeys(int_pow.PowClauses),
		"PowSuc":                 entryKeys(int_pow.PowClauses),
		"DividesDef":             {},
		"RemUpperAbs":            entryKeys(int_div_rem.DivisionAlgorithm),
		"QuotientExactOfDivides": entryKeys(int_div_rem.DividesIffQuotientExact),
		"DivMulAdd":              entryKeys(int_div_rem.DivMulAddClauses),
		"RemMulAdd":              entryKeys(int_div_rem.RemMulAddClauses),
	})
	omega.SetIntBundleFoundation(foundation)
	installCapability(proof.CapabilityArithInt, roots, foundation)
}
