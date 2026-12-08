package proof

import (
	"fmt"
	"strings"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/prover/typematch"
)

// byBareInstall is a bare polymorphic premise as one attempt of a By
// installed it: the law, the leaf it was adapted to — the leaf as it
// stood before the install — and the one instance that became resident.
type byBareInstall struct {
	premise        string
	law, installed Prop
	leaf           Prop
}

// installReadingNote is the note a failed By carries for each bare
// polymorphic premise whose install misses a constant the leaf holds
// while another instance the leaf offers reads it (typematch.
// InstanceReadings). It names the instance installed, the constants it
// misses and each instance offered, spelled as the pin that selects it.
// Empty for a By with no such premise.
//
// The install adapts the law to the leaf as the premises listed before
// it have built it, so two leaves are read. The leaf once every premise
// is installed (installedLeaf), without the hypotheses the bare laws
// themselves made resident — the facts the argument supplies: where it
// offers an instance that reads every constant of the law it holds, and
// the leaf before the install offered none, the instance came with a
// premise listed after the law, and the note says to list the law after
// it or to pin it. Otherwise the leaf before the install is read: there
// the law's constants disagree about the instance, no instance reads
// them all, and the closer received one the step may not have meant.
func (step _ByStep) installReadingNote() string {
	var anchors Prop
	if step.installedLeaf != nil {
		anchors = withoutBareLaws(step.installedLeaf, step.bareInstalls)
	}
	var b strings.Builder
	for _, in := range step.bareInstalls {
		install, offered := typematch.InstanceReadings(in.law, in.leaf, in.installed)
		later := false
		if anchors != nil {
			if after, afterOffered := typematch.InstanceReadings(in.law, anchors, in.installed); readsAll(afterOffered) != nil && readsAll(offered) == nil {
				install, offered, later = after, readsAll(afterOffered), true
			}
		}
		if len(offered) == 0 {
			continue
		}
		at := "its own letters"
		if !in.installed.AlphaEquals(in.law) {
			at = typeInstanceText(in.law, in.installed)
		}
		fmt.Fprintf(&b, "\npremise %s is a polymorphic law installed at ONE type instance, %s, and the leaf holds its %s "+
			"at no type that instance gives them: as installed it says nothing of the leaf's terms in them. "+
			"The leaf offers the law at:", in.premise, at, constantNames(install.Misses))
		for _, o := range offered {
			fmt.Fprintf(&b, "\n  %s: reads %s", typeInstanceText(in.law, o.Instance), constantNames(o.Reads))
			if len(o.Misses) > 0 {
				fmt.Fprintf(&b, ", not %s", constantNames(o.Misses))
			}
		}
		if later {
			b.WriteString("\nThe install reads the leaf as the premises listed before the law have built it, and that " +
				"instance came with a premise listed after it. List the law after the premise that brings the instance, " +
				"or pin it: type_specialize on the premise in a session; in Go <Entry>.Inst[τ]() for one letter, " +
				"<Entry>.Inst(TypeBinder.BindA[τ](), …) for several, or a typed .At.")
			continue
		}
		b.WriteString("\nNo instance reads every constant of the law the leaf holds, so the install is where the law's " +
			"anchors first met the leaf, and the closer receives the install alone. Pin the instance this step " +
			"needs: type_specialize on the premise in a session; in Go <Entry>.Inst[τ]() for one letter, " +
			"<Entry>.Inst(TypeBinder.BindA[τ](), …) for several, or a typed .At.")
	}
	return b.String()
}

// readsAll is the readings among offered that miss no constant of the
// law the leaf holds; nil where there is none.
func readsAll(offered []typematch.InstanceReading) []typematch.InstanceReading {
	var out []typematch.InstanceReading
	for _, o := range offered {
		if len(o.Misses) == 0 {
			out = append(out, o)
		}
	}
	return out
}

// withoutBareLaws is leaf without the hypotheses the bare installs made
// resident, each its installed statement.
func withoutBareLaws(leaf Prop, installs []byBareInstall) Prop {
	hyps := make([]core.Term, 0, leaf.NumHyps())
	for i := range leaf.NumHyps() {
		h := leaf.Hyp(i)
		law := false
		for _, in := range installs {
			if h.AlphaEquals(in.installed.AsProp().Conclusion()) {
				law = true
				break
			}
		}
		if !law {
			hyps = append(hyps, h)
		}
	}
	return core.MakeProp(leaf.Conclusion(), hyps...)
}

func constantNames(names []core.TermName) string {
	out := make([]string, len(names))
	for i, n := range names {
		out[i] = string(n)
	}
	return strings.Join(out, ", ")
}
