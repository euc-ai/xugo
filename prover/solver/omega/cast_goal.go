package omega

import (
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

// A num comparison decided at its image under a cast, and read back.
//
// liftNumHyp carries a num fact up to the casts, so an int or real atom
// is decided under the num facts beside it. The way back is the cast's
// injectivity and order, `(&a = &b) ⇔ (a = b)`, `(&a ≤ &b) ⇔ (a ≤ b)`,
// `(&a < &b) ⇔ (a < b)` (the bundle's OfNumEq, OfNumLe / OfNumLessEq,
// OfNumLt / OfNumLessThan): a num atom is asked of the cast's layer at
// its image `&a ⋈ &b`, the num facts lifted to the image as for any
// atom of that layer and the facts about the casts read as they stand,
// and the decision is read back through the bridge. So `&x = &0 ⊢ x = 0`
// and `&z = &x + &y, z ≤ x, z ≤ y ⊢ x = 0` close with no OfNumEq handed
// over.
//
// The image keeps num's order but not its discreteness where the cast
// lands in ℝ: `&1 < &m` there does not give `&2 ≤ &m`. So over ℝ an order
// atom the image leaves open is asked once more in the other spelling
// num's discreteness gives it — `a < b` as `a + 1 ≤ b`, `a ≤ b` as
// `¬(b + 1 ≤ a)` — the goal-side twin of the integrality row liftNumHyp
// writes for a strict hypothesis. Over ℤ the int layer is discrete
// itself, and the image alone is asked.
//
// The leaf stands after num's own decision, so an atom the num layer
// decides is never asked at its image, and it is asked only where a
// hypothesis spells a cast of a num term that is not a literal: without
// one every fact the image would be decided under is a num fact the num
// layer has read already. It reads the conclusion's atoms and not a
// hypothesis's (ArithPolicy.hypothesis): a num fact and its image would
// otherwise each be redundant beside the other, and the one dropped
// could be the num fact, which the num layer then holds as no row. A
// contradiction between the two is found from the image's side, where
// liftNumHyp carries the num facts. The image is the cast of each side
// as it stands; the cast basis reads `&(a + 1)` as `&a + &1`
// (cast_basis.go).

// castVocab is a cast's supply to the read-back: the cast, its relations,
// the three bridges with the leaf that instantiates them, and whether the
// image is discrete.
type castVocab struct {
	match               func(Term) (Term, bool)
	img                 func(Term) Term
	leT, ltT            func(a, b Term) Term
	eqThm, leThm, ltThm func() *prop.PropWrapper
	leaf                func(thm *prop.PropWrapper, args []Term, lhs, rhs Term) *prop.PropWrapper
	discrete            bool
}

var (
	intCast = castVocab{
		match: MatchesIntOfNum, img: intOfNumT, leT: intLeT, ltT: intLtT,
		eqThm: intOfNumEqThm, leThm: intOfNumLeThm, ltThm: intOfNumLtThm, leaf: intEqLeaf,
		discrete: true,
	}
	realCast = castVocab{
		match: MatchesRealOfNum, img: realOfNumT, leT: realLeT, ltT: realLtT,
		eqThm: realOfNumEqThm, leThm: realOfNumLessEqThm, ltThm: realOfNumLessThanThm, leaf: realEqLeaf,
	}
)

// spellsCast reports whether t has a subterm that is the cast of a num
// term other than a literal.
func (v castVocab) spellsCast(t Term) bool {
	if x, ok := v.match(t); ok && !isBitTree(x) {
		return true
	}
	if app, ok := t.AsAppliedTerm(); ok {
		return v.spellsCast(app.Fun()) || v.spellsCast(app.Arg())
	}
	if abs, ok := t.AsAbsTerm(); ok {
		return v.spellsCast(abs.Body())
	}
	return false
}

// castGoalLeaf is the read-back leaf of the cast v under hyps: for a num
// atom `a ⋈ b` it returns `⊢ (a ⋈ b) ⇔ V` where decide gives
// `⊢ (&a ⋈ &b) ⇔ V` (or, over ℝ, decides the other spelling), and nil
// where decide gives nothing or no hypothesis spells a cast. `>` and `≥`
// are read as the swapped `<` and `≤` first, as decideCmp reads them.
func castGoalLeaf(hyps []Term, v castVocab, decide prop.Rewrite) prop.Rewrite {
	gate := 0 // 0 unread, 1 a hypothesis spells a cast, -1 none does
	open := func() bool {
		if gate == 0 {
			gate = -1
			for _, h := range hyps {
				if v.spellsCast(h) {
					gate = 1
					break
				}
			}
		}
		return gate > 0
	}
	// image reads `a ⋈ b` for ⋈ one of `<`, `≤`, `=` at its image alone.
	image := func(t Term) *prop.PropWrapper {
		var img Term
		var thm *prop.PropWrapper
		a, b, ok := MatchesLt(t)
		switch {
		case ok && isNat(a):
			img, thm = v.ltT(v.img(a), v.img(b)), v.ltThm()
		case func() bool { a, b, ok = MatchesLe(t); return ok && isNat(a) }():
			img, thm = v.leT(v.img(a), v.img(b)), v.leThm()
		case func() bool { a, b, ok = ext.MatchesEQ(t); return ok && isNat(a) }():
			img, thm = eqT(v.img(a), v.img(b)), v.eqThm()
		default:
			return nil
		}
		if thm == nil || !open() {
			return nil
		}
		decided := decide(img) // ⊢ (&a ⋈ &b) ⇔ V
		if decided == nil {
			return nil
		}
		bridge := v.leaf(thm, []Term{a, b}, img, t) // ⊢ (&a ⋈ &b) ⇔ (a ⋈ b)
		return bridge.EqSym().EqTrans(decided)      // ⊢ (a ⋈ b) ⇔ V
	}
	var read func(t Term) *prop.PropWrapper
	read = func(t Term) *prop.PropWrapper {
		if a, b, ok := MatchesGt(t); ok && isNat(a) {
			if inner := read(lt(b, a)); inner != nil {
				return gtBridge(a, b).EqTrans(inner) // (a>b)⇔(b<a) ∘ (b<a)⇔V
			}
			return nil
		}
		if a, b, ok := MatchesGe(t); ok && isNat(a) {
			if inner := read(le(b, a)); inner != nil {
				return geBridge(a, b).EqTrans(inner)
			}
			return nil
		}
		if w := image(t); w != nil || v.discrete {
			return w
		}
		if a, b, ok := MatchesLt(t); ok && isNat(a) { // a < b as a + 1 ≤ b
			if w := image(le(plus(a, Numeral(1)), b)); w != nil {
				return strictAsSucLe(a, b).EqTrans(w)
			}
			return nil
		}
		if a, b, ok := MatchesLe(t); ok && isNat(a) { // a ≤ b as ¬(b + 1 ≤ a)
			w := image(le(plus(b, Numeral(1)), a))
			switch {
			case w == nil:
				return nil
			case prop.Rhs(w).Equals(prop.T): // b + 1 ≤ a, so b < a
				ba := strictAsSucLe(b, a).EqSym().EqMP(iffTrueElim(w)) // ⊢ b < a
				return eqfIntro(notLE(a, b).EqSym().EqMP(ba))          // ⊢ (a ≤ b) ⇔ ⊥
			default: // ¬(b + 1 ≤ a), so ¬(b < a)
				notSucLe := prop.BooleanThms["p ⇔ ⊥"](prop.Lhs(w)).EqMP(w)              // ⊢ ¬(b + 1 ≤ a)
				notBA := strictAsSucLe(b, a).LeftApply(prop.NOT).EqSym().EqMP(notSucLe) // ⊢ ¬(b < a)
				return eqtIntro(notLT(b, a).EqMP(notBA))                                // ⊢ (a ≤ b) ⇔ ⊤
			}
		}
		return nil
	}
	return read
}

// strictAsSucLe: ⊢ (a < b) ⇔ (a + 1 ≤ b)   (SucLessEqIffLessThan, then
// Add1 under the comparison).
func strictAsSucLe(a, b Term) *prop.PropWrapper {
	leHead, _ := ext.MatchesApply(le(a, b))
	return sucLessEqIffLessThan(a, b).EqTrans(sucAdd1(a).LeftApply(leHead).RightApply(b))
}
