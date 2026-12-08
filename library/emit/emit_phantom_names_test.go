package emit

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
	"google.golang.org/protobuf/types/known/emptypb"
)

// phantomLetterRecord is a section that witnesses `∃g y. P(g, y)` at
// the variable named variable, of type A → A, and then at f(x): the
// first witness is the variable's Go local, the second the text
// `a.TermAs[A]("f(x)")`, which spells the statement letter A as a type.
func phantomLetterRecord(variable string) *proof.DetailedProofProto {
	a := core.TypeA()
	endo := core.MakeFun(a, a)
	g, y := ext.Var("g", endo), ext.Var("y", a)
	named, f, x := ext.Var(core.TermName(variable), endo), ext.Var("f", endo), ext.Var("x", a)
	p := ext.Var("P", core.MakeFun(endo, core.MakeFun(a, core.TypeBool())))
	point := f.Apply(x)

	goal := prop.MakeProp(ext.Exists(g, y)(p.Apply(g, y)).Core())
	atFunction := prop.MakeProp(ext.Exists(y)(p.Apply(named, y)).Core())
	atPoint := prop.MakeProp(p.Apply(named, point).Core())
	pb := ext.NewPoolBuilder()
	return detailed(pb,
		&proof.StepProto{
			Goal:     pb.PropRef(goal),
			SubGoals: []*ext.HolPropProto{pb.PropRef(atFunction)},
			Step:     &proof.StepProto_Witness{Witness: pb.TermRef(named.Core())},
		},
		&proof.StepProto{
			Goal:     pb.PropRef(atFunction),
			SubGoals: []*ext.HolPropProto{pb.PropRef(atPoint)},
			Step:     &proof.StepProto_Witness{Witness: pb.TermRef(point.Core())},
		},
		&proof.StepProto{Goal: pb.PropRef(atPoint), Step: &proof.StepProto_TrivialSimplify{TrivialSimplify: &emptypb.Empty{}}},
	)
}

// TestEmit_VariableNamedAsASpelledLetterTakesAnotherIdent: a HOL
// variable named A is declared under another Go name where the member
// spells the statement letter A as a type, so the local does not shadow
// the phantom and the member compiles.
func TestEmit_VariableNamedAsASpelledLetterTakesAnotherIdent(t *testing.T) {
	goBin, err := exec.LookPath("go")
	if err != nil {
		t.Skipf("go binary unavailable: %v", err)
	}
	env := makeTestEnv(t)
	const pkg = "phantomletteremit"
	src := emitMember(t, env, EmitOptions{Family: "tmp/" + pkg, FuncName: "Build_PhantomLetter"}, phantomLetterRecord("A")).Source
	if !strings.Contains(src, `a.TermAs[A]("f(x)")`) {
		t.Fatalf("fixture defeated: the member does not spell the letter A as a type\n--- source: ---\n%s", src)
	}
	if strings.Contains(src, "\tA := ") {
		t.Errorf("the variable named A is declared under the Go name the phantom A holds\n--- source: ---\n%s", src)
	}
	if !strings.Contains(src, `:= ctx.Var("A", `) {
		t.Errorf("the variable keeps its HOL name A under its Go name\n--- source: ---\n%s", src)
	}
	vetMember(t, goBin, pkg, src)
}

// TestEmit_VariableNamedAsAnUnspelledLetterKeepsItsName: where the
// member spells no letter B as a type, a variable named B is the Go
// local B: a letter is reserved only where the member spells it.
func TestEmit_VariableNamedAsAnUnspelledLetterKeepsItsName(t *testing.T) {
	goBin, err := exec.LookPath("go")
	if err != nil {
		t.Skipf("go binary unavailable: %v", err)
	}
	env := makeTestEnv(t)
	const pkg = "unspelledletteremit"
	src := emitMember(t, env, EmitOptions{Family: "tmp/" + pkg, FuncName: "Build_UnspelledLetter"}, phantomLetterRecord("B")).Source
	if !strings.Contains(src, `B := ctx.Var("B", `) {
		t.Errorf("the variable named B, a letter the member spells nowhere, lost its name\n--- source: ---\n%s", src)
	}
	vetMember(t, goBin, pkg, src)
}
