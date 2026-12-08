// Package emit — emit_forms.go: the forms of a statement the emitter
// reads by normalizing it, each computed once.

package emit

import (
	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/euc-ai/xugo/utils"
)

// _Forms holds the forms of the statements an emitter has normalized:
// the canonical form (proof.Normalize) and the install form
// (proof.InstallForm), each under the α-key of the statement it is of.
// Both are functions of the statement up to α, and every reader here
// compares them up to α. A rendering asks them of one statement many
// times: each pass that judges a `by` premise asks every section the
// reading section may cite whether the premise is a type instance of
// its statement (bySectionInstanceExpr), so a section's statement is
// asked once for every premise of the member, in every pass.
//
// Only a statement without a certificate is kept: a form carries its
// statement's certificate, and a kept one would answer for a statement
// that has none.
type _Forms struct {
	canonical prop.PreCNFCache
	install   utils.Map[core.PropKey, _InstallForm]
}

// _InstallForm is a statement's install form with that form's type
// variables in the order Script.AtTypes takes its arguments.
type _InstallForm struct {
	form     core.Prop
	typeVars []core.VarType
}

// normalize is proof.Normalize(p) without its reconstruction.
func (e *_Emitter) normalize(p core.Prop) core.Prop {
	normalized, _ := e.forms.canonical.Normalize(p)
	return normalized
}

// installForm is proof.InstallForm(p) and its type variables.
func (e *_Emitter) installForm(p core.Prop) _InstallForm {
	read := func() _InstallForm {
		form := proof.InstallForm(p)
		return _InstallForm{form: form, typeVars: proof.OrderedPropTypeVars(form)}
	}
	if p.Proved() {
		return read()
	}
	key := p.AlphaKey()
	if held, ok := e.forms.install.Load(key); ok {
		return held
	}
	form := read()
	e.forms.install.Store(key, form)
	return form
}
