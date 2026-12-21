package core

import (
	"os"
	"slices"
	"strconv"
	"strings"

	"github.com/euc-ai/xugo/utils"
)

// Recording covers package initialization too. Proofs may use lemmas that
// were built before the first test or command received control.
var recordDerivations = os.Getenv("XUGO_CERT_MODE") == "record" ||
	os.Getenv("XUGO_CERT_MODE") == "family-record" ||
	os.Getenv("XUGO_SOURCE_ONE") != "" || os.Getenv("XUGO_SOURCE_FAMILY") != "" ||
	os.Getenv("XUGO_RECORD_FAMILY") != "" || os.Getenv("XUGO_FAMILY_GC") != ""

// Derivation describes a proof for export. Only a recording process keeps
// these edges. No rule reads them to establish a theorem.
type Derivation struct{ *_Inference }
type _Inference struct {
	rule        InferenceRule
	left, right Derivation
	arg         any
}

// InferenceRule identifies the rule to replay. The values are wire IDs.
type InferenceRule int

const (
	RuleRefl InferenceRule = 1 + iota
	RuleAssume
	RuleBeta
	RuleEta
	RuleSelect
	RuleApply
	RuleLeftApply
	RuleRightApply
	RuleAbs
	RuleEqMP
	RuleDeduct
	RuleTypeInst
	RuleTermInst
	RuleDeriveTrans
	RuleEqTrans
	RuleEqSym
	RuleTypeAbs
	RuleTypeRep
	RuleDefinition
	RuleAxiom
	RuleBoundary
)

// Derivation returns the proof of a realized certificate. Its zero value
// means there is no recording, including for a theorem made by TestThm.
func (c ThmCert) Derivation() Derivation { return c.derivation }

func (d Derivation) IsZero() bool { return d._Inference == nil }

// resolve follows an input which was a builder promise when the rule ran.
// Only a settled proof can be exported. This never forces a promise.
func (d Derivation) resolve() Derivation {
	if !d.IsZero() && d.rule == 0 {
		return d.arg.(ThmPromise).result().Derivation()
	}
	return d
}

// Inspect returns the rule, its premises and its argument. An argument
// is a Term, []TypeSubst, []TermSubst, ConstTermMeta, Prop or nil.
func (d Derivation) Inspect() (InferenceRule, Derivation, Derivation, any) {
	arg := d.arg
	switch s := arg.(type) {
	case []TypeSubst:
		arg = slices.Clone(s)
	case []TermSubst:
		arg = slices.Clone(s)
	}
	return d.rule, d.left.resolve(), d.right.resolve(), arg
}

func premise(p Prop) Derivation {
	switch t := p.(type) {
	case ThmCert:
		return t.derivation
	case ThmPromise:
		if t.builder == nil {
			return t.derivation
		}
		if c := t.result(); !c.IsZero() {
			return c.derivation
		}
		return Derivation{&_Inference{arg: t}}
	}
	return Derivation{}
}

// record annotates only a fresh result, before any caller can observe it.
// The edges hold instructions instead of retaining intermediate theorems.
func record[P Prop](out P, rule InferenceRule, a, b Prop, arg any) P {
	if recordDerivations {
		switch v := any(out).(type) {
		case ThmCert:
			v.derivation = Derivation{&_Inference{rule, premise(a), premise(b), arg}}
		case ThmPromise:
			v.derivation = Derivation{&_Inference{rule, premise(a), premise(b), arg}}
		}
	}
	return out
}

// DerivationVar restores a variable by its kernel name. Var escapes a
// leading percent sign in user names, whereas a recorded %i is the
// distinguished variable assigned by DeBruijn at level i.
func DerivationVar(name string, ty HolType) VarTerm {
	digits, reserved := strings.CutPrefix(name, utils.PercentStr)
	if !reserved {
		return Var(name, ty)
	}
	index, err := strconv.Atoi(digits)
	if err != nil || index <= 0 || strconv.Itoa(index) != digits {
		panic("invalid de Bruijn variable name")
	}
	return deBruijnVar(index, ty.core())
}

// DefinedConstant looks up a symbol without introducing a new one.
func DefinedConstant(name TermName) (ConstTermMeta, bool) {
	definitions.mu.Lock()
	defer definitions.mu.Unlock()
	m, ok := definitions.consts[name]
	return m, ok
}
