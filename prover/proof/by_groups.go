package proof

import (
	"fmt"
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
)

// GroupedLaws marks inferred installs whose spelling is carried by
// ByProto.Arguments. It is never a standalone closer.
const GroupedLaws = "Laws"

// LawGroup requests a selection at the consuming By, ByArith or BySets
// goal. It has no statement and cannot be cited as evidence.
type LawGroup struct {
	kind   string
	inputs []any
}

func IndexLaws(premises ...any) LawGroup     { return LawGroup{"index", premises} }
func ModuleSumLaws(premises ...any) LawGroup { return LawGroup{"module_sum", premises} }
func StructureLaws(premises ...any) LawGroup { return LawGroup{"structure", premises} }

// LawGroupSpec addresses explicit premises before expanding Read. The
// session numbers by_hyps, then with_lemmas. Position defaults to the
// first input, with groups at the same position in request order.
type LawGroupSpec struct {
	Kind           string `json:"kind"`
	PremiseIndices []int  `json:"premise_indices"`
	Position       *int   `json:"position,omitempty"`
}

var lawConstructors = map[string]string{
	"index": "IndexLaws", "module_sum": "ModuleSumLaws",
	"structure": "StructureLaws",
}

// LawArguments builds the source layout on both surfaces. References
// are to author slots until the executor maps them to installed premises.
func LawArguments(groups []LawGroupSpec, n int) ([]*ByArgumentProto, error) {
	if len(groups) == 0 {
		return nil, nil
	}
	at := make([][]*ByArgumentProto, n+1)
	used := make([]bool, n)
	for k, g := range groups {
		name := lawConstructors[g.Kind]
		if name == "" {
			return nil, fmt.Errorf("by: law_groups[%d]: unknown kind %q", k, g.Kind)
		}
		arg := &ByArgumentProto{Constructor: name}
		pos := n
		for _, i := range g.PremiseIndices {
			if i < 0 || i >= n {
				return nil, fmt.Errorf("by: law_groups[%d]: premise %d outside [0,%d)", k, i, n)
			}
			used[i] = true
			pos = min(pos, i)
			arg.Inputs = append(arg.Inputs, uint32(i))
		}
		if g.Position != nil {
			pos = *g.Position
		}
		if pos < 0 || pos > n {
			return nil, fmt.Errorf("by: law_groups[%d]: position %d outside [0,%d]", k, pos, n)
		}
		at[pos] = append(at[pos], arg)
	}
	var args []*ByArgumentProto
	for i, groups := range at {
		args = append(args, groups...)
		if i < n && !used[i] {
			args = append(args, &ByArgumentProto{Inputs: []uint32{uint32(i)}})
		}
	}
	return args, nil
}

// Each selector sees only its slots. A selected law remains an ordinary
// witnessed premise. No predicted conclusion is inserted as evidence.
func InferLawGroups(args []*ByArgumentProto, goal core.Term, inputs []core.Term, load ext.LoadConstMeta) ([]InferredLaw, error) {
	var plan byLawPlan
	for _, arg := range args {
		if arg.Constructor == "" {
			continue
		}
		var facts []core.Term
		for _, i := range arg.Inputs {
			facts = append(facts, ext.DecomposesAND(inputs[i])...)
		}
		var laws []InferredLaw
		var err error
		switch arg.Constructor {
		case "IndexLaws":
			laws, err = indexLaws(goal, facts)
		case "StructureLaws":
			laws, err = groupStructure(arg.Constructor, goal, facts)
		case "ModuleSumLaws":
			laws, err = groupFold(goal, facts, load)
		default:
			return nil, fmt.Errorf("by: unknown law group %q", arg.Constructor)
		}
		if err != nil {
			return nil, fmt.Errorf("%s: %w", arg.Constructor, err)
		}
		if len(laws) == 0 {
			return nil, fmt.Errorf("%s: no matching law for %s", arg.Constructor, ext.PrintTerm(goal))
		}
		plan.merge(laws)
	}
	return plan, nil
}

func (p *byLawPlan) merge(laws []InferredLaw) {
	for _, law := range laws {
		p.add(law.Name, law.Witnesses...)
	}
}

func groupFold(goal core.Term, facts []core.Term, load ext.LoadConstMeta) ([]InferredLaw, error) {
	var plan byLawPlan
	for _, part := range ext.DecomposesAND(goal) {
		laws, err := foldLaws(part, facts, load)
		if err == nil {
			plan.merge(laws)
			continue
		}
		// The outer goal may already contain the value at the support
		// point. Recover f(x) from the index evidence, before using evalX.
		term := ext.FindTopSubTerm(part, func(t core.Term) bool { return asFold(t) != nil })
		if term == nil {
			continue
		}
		// A fold found under a binder comes back closed over the bound
		// variables. It has no support point among the listed facts.
		s := asFold(term)
		if s == nil {
			return nil, err
		}
		var points []core.Term
		for _, h := range facts {
			if a := lawArgs(h, "set_member", 2); a != nil && a[1].AlphaEquals(s.set) && !slices.ContainsFunc(points, a[0].AlphaEquals) {
				points = append(points, a[0])
			}
		}
		if len(points) > 1 {
			return nil, fmt.Errorf("ambiguous support point for %s", ext.PrintTerm(term))
		}
		if len(points) == 0 {
			return nil, err
		}
		r := foldReader{facts: facts, load: load}
		if err := r.evaluate(s, indexApp(s.f, points[0])); err != nil {
			return nil, err
		}
		plan.merge(r.plan)
	}
	return plan, nil
}

// The order in which arguments first mention their inputs also fixes
// installation order. A loose reading and its companion move together.
func OrderLawInputs(args []*ByArgumentProto, ps []ByPremiseSpec) []ByPremiseSpec {
	bySlot := make(map[int][]ByPremiseSpec)
	slot := -1
	for _, p := range ps {
		if p.Slot != 0 {
			slot = p.Slot - 1
		}
		bySlot[slot] = append(bySlot[slot], p)
	}
	var out []ByPremiseSpec
	for _, arg := range args {
		for _, i := range arg.Inputs {
			out = append(out, bySlot[int(i)]...)
			delete(bySlot, int(i))
		}
	}
	return out
}

// Go repeats a shared premise in each group. Compare resolved statements
// and witnesses, keeping distinct type instances, readings and pins apart.
// Repeated references stay in the layout even though the install is shared.
func shareLawInputs(args []*ByArgumentProto, ps []byPremise) []byPremise {
	var out []byPremise
	aliases := map[int]int{}
	for _, p := range ps {
		if p.slot != 0 && p.coefficient == nil && len(p.named) == 0 {
			match := slices.IndexFunc(out, func(q byPremise) bool {
				return q.slot != 0 && q.coefficient == nil && len(q.named) == 0 && p.exact == q.exact && p.resident == q.resident &&
					p.readingUnder == q.readingUnder && p.install.AlphaEquals(q.install) && sameByTerms(p.witnesses, q.witnesses) &&
					((p.derivedCert == nil && q.derivedCert == nil) || (p.derivedCert != nil && q.derivedCert != nil && p.derivedCert.AlphaEquals(q.derivedCert)))
			})
			if match >= 0 {
				aliases[p.slot] = out[match].slot
				continue
			}
		}
		out = append(out, p)
	}
	for _, arg := range args {
		for k, i := range arg.Inputs {
			if slot := aliases[int(i)+1]; slot > 0 {
				arg.Inputs[k] = uint32(slot - 1)
			}
		}
	}
	return out
}

// A slot survives insertion of the implicit hypotheses and moving
// readings to the front. Zero denotes a non-authored premise.
func installedArguments(args []*ByArgumentProto, ps []byPremise) []*ByArgumentProto {
	if len(args) == 0 {
		return nil
	}
	indices := make(map[int]uint32)
	for i, p := range ps {
		if p.slot != 0 {
			indices[p.slot-1] = uint32(i)
		}
	}
	var out []*ByArgumentProto
	for _, arg := range args {
		a := &ByArgumentProto{Constructor: arg.Constructor}
		for _, i := range arg.Inputs {
			j, ok := indices[int(i)]
			if !ok {
				panic("By: lost an explicit law argument")
			}
			a.Inputs = append(a.Inputs, j)
		}
		out = append(out, a)
	}
	return out
}
