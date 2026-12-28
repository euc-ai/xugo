package omega

import (
	"sync/atomic"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

// _BitClause is one clause of a numeral recursion — `bit0 a + bit0 b =
// bit0 (a + b)`, `(bit1 a < bit0 b) ⇔ (a < b)` — proved once at two
// variables and read at its operands by the kernel's term instantiation.
//
// The recursions of nat_norm.go take one step per bit, and each step reads
// a clause at the tails of the two numerals. Projecting the clause out of
// its bundle theorem at those tails (projectMatch) strips the theorem's
// binders, splits its conjunction and matches every conjunct against the
// target, and the target holds numerals as long as the number computed:
// a step then costs the length of the number, an addition its square and a
// multiplication its cube. Read from the clause held here a step costs
// the clause's own size, whatever the operands.
//
// The clause is proved again when the bundle it was read from is no
// longer the installed one, or when a placeholder fabricator has been
// installed or removed since.
type _BitClause struct {
	prove func(a, b Term) *prop.PropWrapper
	held  atomic.Pointer[_HeldClause]
}

type _HeldClause struct {
	clause     *prop.PropWrapper
	bundle     *NatLemmaBundle
	fabricated bool
}

// The variables a clause is proved at. The instantiation replaces both at
// once, so an operand that mentions either is read as written.
var bitClauseA, bitClauseB = core.Var("a", ext.NumType), core.Var("b", ext.NumType)

// bitClauses is every clause held, in declaration order.
var bitClauses []*_BitClause

// bitClause holds the two-operand clause prove proves.
func bitClause(prove func(a, b Term) *prop.PropWrapper) *_BitClause {
	c := &_BitClause{prove: prove}
	bitClauses = append(bitClauses, c)
	return c
}

// unaryBitClause holds the one-operand clause prove proves.
func unaryBitClause(prove func(a Term) *prop.PropWrapper) *_BitClause {
	return bitClause(func(a, _ Term) *prop.PropWrapper { return prove(a) })
}

// ProveBitClauses proves every clause the numeral recursions hold, under
// the installed bundle. A clause is read at variables, so a bundle theorem
// that states one only at a constructor's instances fails it here, as it
// would at the clause's first use inside a proof. For the test of a
// bundle's install.
func ProveBitClauses() {
	for _, c := range bitClauses {
		c.clause()
	}
}

// clause is the clause at the variables, under the bundle and fabricator
// now installed.
func (c *_BitClause) clause() *prop.PropWrapper {
	fabricated := fabricatePlaceholder != nil
	if h := c.held.Load(); h != nil && h.bundle == natLemmaBundle && h.fabricated == fabricated {
		return h.clause
	}
	h := &_HeldClause{clause: c.prove(bitClauseA, bitClauseB), bundle: natLemmaBundle, fabricated: fabricated}
	c.held.Store(h)
	return h.clause
}

// at is the clause at the operands x and y.
func (c *_BitClause) at(x, y Term) *prop.PropWrapper {
	return c.clause().TermInst(core.MakeTermSubst(bitClauseA, x), core.MakeTermSubst(bitClauseB, y))
}

// at1 is a one-operand clause at x.
func (c *_BitClause) at1(x Term) *prop.PropWrapper {
	return c.clause().TermInst(core.MakeTermSubst(bitClauseA, x))
}
