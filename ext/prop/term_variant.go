// term_variant.go — two sequents that differ by a renaming of their free
// term variables.

package prop

import (
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext/skeleton"
)

// IsTermVariantOf finds a renaming of p's free term variables that makes
// its terms α-equal to q's: a bijection onto q's free variables, each
// variable taken to one of its own type, bound variables renamed as
// α-equality renames them. The result is the renaming as a substitution
// on p, applied by core.PropTermInst, without the variables it leaves as
// they are: an α-equal pair returns an empty list.
//
// The hypotheses are first paired in their stored order, one walk of the
// two sequents together. That order reads a free variable's name where
// everything before it agrees, so a renaming can move a hypothesis; a
// pair the walk does not match is read under canonical free names
// (CanonicalFreeRenaming), which no order of the hypotheses reaches. That
// reading labels both sequents, so it is asked only of two sequents of one
// skeleton, which a renaming of free variables keeps (skeleton.SkeletonKey).
func IsTermVariantOf(p, q Prop) ([]TermSubst, bool) {
	p, q = p.Core(), q.Core()
	if p.NumHyps() != q.NumHyps() {
		return nil, false
	}
	r := _FreeRenaming{to: map[core.TermKey]VarTerm{}, from: map[core.TermKey]VarTerm{}}
	matched := r.match(p.Conclusion(), q.Conclusion(), nil)
	for i := 0; matched && i < p.NumHyps(); i++ {
		matched = r.match(p.Hyp(i), q.Hyp(i), nil)
	}
	if matched {
		return r.substs(), true
	}
	return termVariantUnderCanonicalNames(p, q)
}

// _FreeRenaming is a bijection from the free variables of one term to
// those of another, grown as the two terms are walked together.
type _FreeRenaming struct {
	to, from map[core.TermKey]VarTerm
	// renamed lists the variables of to in the order the walk met them.
	renamed []VarTerm
}

// match reports whether t is s up to α and the renaming, which it extends
// by each free variable of t it meets first; env pairs the binders above
// the two terms, innermost last. A renaming keeps a term's size, so two
// terms of different sizes are refused where they stand, unwalked, as
// AlphaEquals refuses them.
func (r *_FreeRenaming) match(t, s Term, env []core.VarPair) bool {
	t, s = t.Core(), s.Core()
	if t.Size() != s.Size() {
		return false
	}
	switch t := t.(type) {
	case VarTerm:
		sv, ok := s.AsVar()
		if !ok || !t.Type().Equals(sv.Type()) {
			return false
		}
		for _, pair := range slices.Backward(env) {
			e0, e1 := pair.V0.Equals(t), pair.V1.Equals(sv)
			if e0 && e1 {
				return true
			} else if e0 || e1 {
				return false
			}
		}
		if t.DeBruijnIndex() != sv.DeBruijnIndex() {
			return false
		}
		if image, bound := r.to[t.AlphaKey()]; bound {
			return image.Equals(sv)
		}
		if _, taken := r.from[sv.AlphaKey()]; taken {
			return false
		}
		r.to[t.AlphaKey()], r.from[sv.AlphaKey()] = sv, t
		r.renamed = append(r.renamed, t)
		return true
	case ConstTerm:
		return t.Equals(s)
	case AppliedTerm:
		sa, ok := s.AsAppliedTerm()
		return ok && r.match(t.Fun(), sa.Fun(), env) && r.match(t.Arg(), sa.Arg(), env)
	case AbsTerm:
		sa, ok := s.AsAbsTerm()
		if !ok || !t.Var().Type().Equals(sa.Var().Type()) {
			return false
		}
		return r.match(t.Body(), sa.Body(), append(env, core.VarPair{V0: t.Var(), V1: sa.Var()}))
	default:
		panic("IsTermVariantOf: unsupported term")
	}
}

// substs is the renaming as a substitution, without its fixed points.
func (r *_FreeRenaming) substs() []TermSubst {
	var out []TermSubst
	for _, v := range r.renamed {
		if image := r.to[v.AlphaKey()]; !image.Equals(v) {
			out = append(out, core.MakeTermSubst(v, image))
		}
	}
	return out
}

// termVariantUnderCanonicalNames is IsTermVariantOf for a pair the walk
// in stored order did not match: the renaming that takes p's free
// variables to their canonical names and from there to q's, kept where p
// under it is q.
func termVariantUnderCanonicalNames(p, q Prop) ([]TermSubst, bool) {
	if skeleton.SkeletonKey(p) != skeleton.SkeletonKey(q) {
		return nil, false
	}
	to, _ := CanonicalFreeRenaming(p)
	_, back := CanonicalFreeRenaming(q)
	if len(to) != len(back) {
		return nil, false
	}
	var substs []TermSubst
	for i := range to {
		v := to[i].VarTerm
		image, ok := back[i].Term.AsVar()
		if !ok || !v.Type().Equals(image.Type()) {
			return nil, false
		}
		if !v.Equals(image) {
			substs = append(substs, core.MakeTermSubst(v, image))
		}
	}
	if !core.PropTermInst(core.MakeProp(p.Conclusion(), p.Hyps()...), substs...).AlphaEquals(q) {
		return nil, false
	}
	return substs, true
}
