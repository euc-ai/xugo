package derived_limit

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed derived_limit.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/module/derived_limit",
	familyCNF).WithAbbrev(Abbrev{{Name: "additiveLaws", Text: "λM:module_ops(A,B). " +
	"    M.zero∈M.carrier ∧ " +
	"    (∀x y:B. x∈M.carrier ∧ y∈M.carrier ⇒ M.add(x,y)∈M.carrier) ∧ " +
	"    (∀x:B. x∈M.carrier ⇒ M.neg(x)∈M.carrier) ∧ " +
	"    (∀x y z:B. " +
	"        x∈M.carrier ∧ y∈M.carrier ∧ z∈M.carrier ⇒ M.add(x,M.add(y,z))=M.add(M.add(x,y),z)) ∧ " +
	"    (∀x:B. x∈M.carrier ⇒ M.add(M.zero,x)=x) ∧ " +
	"    (∀x:B. x∈M.carrier ⇒ M.add(M.neg(x),x)=M.zero) ∧ " +
	"    (∀x y:B. x∈M.carrier ∧ y∈M.carrier ⇒ M.add(x,y)=M.add(y,x))"}})
