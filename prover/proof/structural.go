package proof

import (
	"fmt"
	"slices"
	"strings"
	"sync"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
)

// A structural law judges a term from judgments of its parts:
//
//	∀R J T U. site_tensor_on(R,J,T) ∧ site_tensor_on(R,J,U) ⇒ site_tensor_on(R,J,site_product(R,T,U))
//
// A chapter declares one on its entry (registry.ProofEntry.Structural).
// The rule is read from the statement. The conclusion is the pattern a
// goal is matched against. An antecedent with the conclusion's predicate
// is an obligation on a part. A binder the conclusion does not hold is
// anchored: an antecedent that has it as an argument is an obligation
// too, and the binder takes its value from the facts at hand. In
//
//	∀R J T U. site_tensor_on(R,J,T) ∧ site_tensor_on(R,J,U) ∧ site_nonzero(R,T) ∧ site_nonzero(R,U)
//	    ⇒ site_nonzero(R,site_product(R,T,U))
//
// the sites J are anchored by the formats of the factors. Every other
// antecedent is a side condition the closer proves. A law whose
// conclusion judges a variable is a transport: it carries the judgment
// along listed facts, here from the source of a listed restriction:
//
//	∀R J T U. site_restriction(R,J,T,U) ∧ site_nonzero(R,T) ⇒ site_nonzero(R,U)
//
// Two shapes of transport make a relation a preorder the closer can
// compare in. A conclusion that repeats a variable and has no
// obligation holds on the diagonal, and a law that composes its own
// judgment through one anchored term is followed along a chain of
// listed facts:
//
//	∀R J T. site_tensor_on(R,J,T) ⇒ site_restriction(R,J,T,T)
//	∀R J T U V. site_restriction(R,J,T,U) ∧ site_restriction(R,J,U,V) ⇒ site_restriction(R,J,T,V)
//
// A law of the first kind for both arguments of a relation is the
// relation's compatibility with a constructor:
//
//	∀R J T U V K. site_restriction(R,J,T,U) ∧ site_restriction(R,J,V,K)
//	    ⇒ site_restriction(R,J,site_product(R,T,V),site_product(R,U,K))

// structAtom is a predicate constant applied to its arguments.
type structAtom struct {
	pred string
	args []core.Term
}

type atomKey string

func (a structAtom) key() atomKey {
	var b strings.Builder
	b.WriteString(a.pred)
	for _, arg := range a.args {
		b.WriteByte(0)
		b.WriteString(string(arg.AlphaKey()))
	}
	return atomKey(b.String())
}

func (a structAtom) String() string {
	parts := make([]string, len(a.args))
	for i, arg := range a.args {
		parts[i] = ext.PrintTerm(arg)
	}
	return a.pred + "(" + strings.Join(parts, ", ") + ")"
}

// asStructAtom reads a constant applied to at least one argument.
func asStructAtom(t core.Term) (structAtom, bool) {
	h, args := ext.MatchesApply(t)
	c, ok := h.AsConst()
	if !ok || len(args) == 0 {
		return structAtom{}, false
	}
	return structAtom{string(c.Name()), args}, true
}

// structuralRule is a declared law read as a rule. binders are the
// statement's ∀ variables in stated order, which is the order of the
// witnesses of an instance. anchored marks the binders the conclusion
// does not hold. obligations are the antecedents the closer derives,
// part by part in the order the parts stand in the conclusion and in
// stated order for one part. transport marks a conclusion that judges
// a variable, and chain a transport that composes its own judgment.
type structuralRule struct {
	name        string
	binders     []core.VarTerm
	concl       structAtom
	anchored    []bool
	obligations []obligation
	transport   bool
	chain       *chainShape
}

// chainShape reads a transport P(…x…z…) from P(…x…m…) and P(…m…z…):
// from and to are the argument places of x and z, last the binder z
// and mid the anchored binder m.
type chainShape struct {
	from, to, last, mid int
}

// obligation is an antecedent read against the conclusion: its
// predicate and where an instance finds each argument. subject places
// the part it is about in the conclusion and is nil when it is about none.
type obligation struct {
	pred    string
	args    []partRef
	subject []int
}

// partRef locates one argument of an obligation. A binder of the rule
// gives its value. Any other argument is the subterm at path of the
// conclusion's argument arg: an instance takes it out of the goal, at
// the goal's types, where the statement holds type variables. whole is
// the conclusion's argument the part stands strictly inside, and -1
// for an anchored binder or an argument that is one of the conclusion's own.
type partRef struct {
	binder int
	anchor bool
	arg    int
	path   termPath
	whole  int
}

// at is the instance of the obligation at goal with the witnesses ws.
// An argument is nil where an anchored binder has no value yet.
func (o obligation) at(goal structAtom, ws []core.Term) structAtom {
	out := structAtom{pred: o.pred, args: make([]core.Term, len(o.args))}
	for i, p := range o.args {
		if p.binder >= 0 {
			out.args[i] = ws[p.binder]
		} else {
			out.args[i] = p.path.follow(goal.args[p.arg])
		}
	}
	return out
}

// names reports whether the obligation has the binder as an argument.
func (o obligation) names(binder int) bool {
	return slices.ContainsFunc(o.args, func(p partRef) bool { return p.binder == binder })
}

// termPath walks from an application to a subterm: false takes the
// function, true the argument. The empty path is the term itself.
type termPath []bool

func (p termPath) follow(t core.Term) core.Term {
	for _, arg := range p {
		app, ok := t.AsAppliedTerm()
		if !ok {
			panic("structural law: a goal matched the conclusion but lacks one of its parts")
		}
		if arg {
			t = app.Arg()
		} else {
			t = app.Fun()
		}
	}
	return t
}

// pathTo finds the first occurrence of part in t, the function side
// before the argument side.
func pathTo(t, part core.Term) (termPath, bool) {
	if t.AlphaEquals(part) {
		return termPath{}, true
	}
	app, ok := t.AsAppliedTerm()
	if !ok {
		return nil, false
	}
	if p, ok := pathTo(app.Fun(), part); ok {
		return append(termPath{false}, p...), true
	}
	if p, ok := pathTo(app.Arg(), part); ok {
		return append(termPath{true}, p...), true
	}
	return nil, false
}

// position is the place of the first occurrence of part in t, the
// function side before the argument side and a λ by its body.
func position(t, part core.Term) ([]int, bool) {
	if t.AlphaEquals(part) {
		return []int{}, true
	}
	if app, ok := t.AsAppliedTerm(); ok {
		if p, ok := position(app.Fun(), part); ok {
			return append([]int{0}, p...), true
		}
		if p, ok := position(app.Arg(), part); ok {
			return append([]int{1}, p...), true
		}
	}
	if abs, ok := t.AsAbsTerm(); ok {
		if p, ok := position(abs.Body(), part); ok {
			return append([]int{2}, p...), true
		}
	}
	return nil, false
}

type structuralLaw struct {
	name   string
	stated func() core.Term
	once   sync.Once
	rule   *structuralRule
	err    error
}

var structuralLaws struct {
	sync.Mutex
	laws   []*structuralLaw
	names  map[string]bool
	byPred map[string][]*structuralRule
	read   int
}

// DeclareStructuralLaw registers a library theorem as a structural law
// under its library name. stated returns the theorem's statement and is
// called on the first selection that consults the table, never through
// a proof's environment: a law is a dependency of a member only once a
// step of the member selects it.
func DeclareStructuralLaw(name string, stated func() core.Term) {
	structuralLaws.Lock()
	defer structuralLaws.Unlock()
	if structuralLaws.names == nil {
		structuralLaws.names = map[string]bool{}
	}
	if structuralLaws.names[name] {
		panic(fmt.Sprintf("structural law %s is declared twice", name))
	}
	structuralLaws.names[name] = true
	structuralLaws.laws = append(structuralLaws.laws, &structuralLaw{name: name, stated: stated})
}

// StructuralLawFault reports why a declared law does not read as a
// rule, or nil. ok is false for a name that was not declared.
func StructuralLawFault(name string) (fault error, ok bool) {
	structuralLaws.Lock()
	laws := structuralLaws.laws
	structuralLaws.Unlock()
	for _, law := range laws {
		if law.name == name {
			law.read()
			return law.err, true
		}
	}
	return nil, false
}

func (law *structuralLaw) read() {
	law.once.Do(func() { law.rule, law.err = readStructuralRule(law.name, law.stated()) })
}

// structuralRulesFor lists the declared rules that conclude pred. A
// declaration that is no rule panics here, as an unparsable statement
// does at its member.
func structuralRulesFor(pred string) []*structuralRule {
	structuralLaws.Lock()
	defer structuralLaws.Unlock()
	if structuralLaws.byPred == nil {
		structuralLaws.byPred = map[string][]*structuralRule{}
	}
	for ; structuralLaws.read < len(structuralLaws.laws); structuralLaws.read++ {
		law := structuralLaws.laws[structuralLaws.read]
		law.read()
		if law.err != nil {
			panic(fmt.Sprintf("structural law %s: %v", law.name, law.err))
		}
		p := law.rule.concl.pred
		structuralLaws.byPred[p] = append(structuralLaws.byPred[p], law.rule)
	}
	return structuralLaws.byPred[pred]
}

func readStructuralRule(name string, stated core.Term) (*structuralRule, error) {
	rule := &structuralRule{name: name}
	var antecedents []core.Term
	t := stated
	for {
		if q := ext.MatchesFORALL(t); !q.IsZero() {
			for _, v := range rule.binders {
				if v.Equals(q.Var()) {
					return nil, fmt.Errorf("the statement binds %s twice", ext.PrintTerm(v))
				}
			}
			rule.binders = append(rule.binders, q.Var())
			t = q.Body()
			continue
		}
		if h, c, ok := ext.MatchesIMPLY(t); ok {
			antecedents = append(antecedents, ext.DecomposesAND(h)...)
			t = c
			continue
		}
		break
	}
	concl, ok := asStructAtom(t)
	if !ok {
		return nil, fmt.Errorf("the conclusion %s is no predicate applied to arguments", ext.PrintTerm(t))
	}
	rule.concl = concl
	rule.transport = !slices.ContainsFunc(concl.args, func(arg core.Term) bool {
		_, isVar := arg.AsVar()
		return !isVar
	})
	rule.anchored = make([]bool, len(rule.binders))
	for i, v := range rule.binders {
		rule.anchored[i] = !t.HasFree(v)
	}
	for _, h := range antecedents {
		a, ok := asStructAtom(h)
		if !ok {
			continue
		}
		o, located := rule.locate(a)
		anchors := slices.ContainsFunc(o.args, func(p partRef) bool { return p.anchor })
		if a.pred != concl.pred || len(a.args) != len(concl.args) {
			// Another predicate is an obligation only as an anchor.
			if located && anchors {
				rule.obligations = append(rule.obligations, o)
			}
			continue
		}
		if !located {
			return nil, fmt.Errorf("the premise %s is not about a part of the conclusion's term", ext.PrintTerm(h))
		}
		if !anchors && o.subject == nil {
			return nil, fmt.Errorf("the premise %s repeats the conclusion", ext.PrintTerm(h))
		}
		rule.obligations = append(rule.obligations, o)
	}
	for i, v := range rule.binders {
		if rule.anchored[i] && !slices.ContainsFunc(rule.obligations, func(o obligation) bool { return o.names(i) }) {
			return nil, fmt.Errorf("the conclusion does not determine %s and no antecedent has it as an argument", ext.PrintTerm(v))
		}
	}
	if rule.transport && len(rule.obligations) == 0 && !repeatsAnArgument(concl) {
		return nil, fmt.Errorf("the conclusion %s judges no constructed term", ext.PrintTerm(t))
	}
	slices.SortStableFunc(rule.obligations, func(a, b obligation) int { return slices.Compare(a.subject, b.subject) })
	rule.chain = rule.readChain()
	return rule, nil
}

func repeatsAnArgument(a structAtom) bool {
	for i, x := range a.args {
		if slices.ContainsFunc(a.args[:i], x.AlphaEquals) {
			return true
		}
	}
	return false
}

// readChain recognizes a transport with one anchored binder m and two
// obligations with the conclusion's predicate, the conclusion with m at
// one argument place and the conclusion with m at another. The earlier
// place is the chain's start. An obligation of another predicate about
// m is the closer's to prove: the chain determines m.
func (r *structuralRule) readChain() *chainShape {
	if !r.transport || len(slices.DeleteFunc(slices.Clone(r.anchored), func(a bool) bool { return !a })) != 1 {
		return nil
	}
	own := make([]int, len(r.concl.args))
	for p, arg := range r.concl.args {
		v, _ := arg.AsVar()
		own[p] = slices.IndexFunc(r.binders, func(b core.VarTerm) bool { return b.Equals(v) })
	}
	var places []int
	for _, o := range r.obligations {
		if o.pred != r.concl.pred || len(o.args) != len(own) {
			continue
		}
		at := -1
		for p, arg := range o.args {
			if arg.binder == own[p] {
				continue
			}
			if !arg.anchor || at >= 0 {
				return nil
			}
			at = p
		}
		if at < 0 {
			return nil
		}
		places = append(places, at)
	}
	if len(places) != 2 || places[0] == places[1] {
		return nil
	}
	from, to := min(places[0], places[1]), max(places[0], places[1])
	return &chainShape{from: from, to: to, last: own[to], mid: slices.Index(r.anchored, true)}
}

// locate reads an antecedent's arguments against the conclusion. It
// fails on an argument that is neither a binder nor a part of the
// conclusion.
func (r *structuralRule) locate(a structAtom) (obligation, bool) {
	o := obligation{pred: a.pred, args: make([]partRef, len(a.args))}
	for i, arg := range a.args {
		p, ok := r.part(arg)
		if !ok {
			return o, false
		}
		o.args[i] = p
		if p.whole < 0 {
			continue
		}
		at, _ := position(r.concl.args[p.whole], arg)
		if subject := append([]int{p.whole}, at...); o.subject == nil || slices.Compare(subject, o.subject) < 0 {
			o.subject = subject
		}
	}
	return o, true
}

func (r *structuralRule) part(arg core.Term) (partRef, bool) {
	p := partRef{binder: -1, whole: -1}
	if v, ok := arg.AsVar(); ok {
		p.binder = slices.IndexFunc(r.binders, func(b core.VarTerm) bool { return b.Equals(v) })
	}
	if p.binder >= 0 && r.anchored[p.binder] {
		p.anchor = true
		return p, true
	}
	if own := slices.IndexFunc(r.concl.args, arg.AlphaEquals); own >= 0 {
		p.arg = own
		return p, true
	}
	for i, c := range r.concl.args {
		if p.binder >= 0 {
			if c.HasFree(r.binders[p.binder]) {
				p.whole = i
				return p, true
			}
		} else if path, ok := pathTo(c, arg); ok {
			p.arg, p.path, p.whole = i, path, i
			return p, true
		}
	}
	return p, false
}

// match binds the rule's variables so that the conclusion reads as
// goal. Constants agree by name and a λ by its body: a statement is
// polymorphic and the goal is one of its type instances, which the
// closer checks when it installs the law. A variable of the rule is
// never bound to a term that holds a variable a λ of the goal binds.
func (r *structuralRule) match(goal structAtom) []core.Term {
	if goal.pred != r.concl.pred || len(goal.args) != len(r.concl.args) {
		return nil
	}
	bound := make([]core.Term, len(r.binders))
	// under pairs each λ variable of the pattern with the goal's, innermost last.
	var under [][2]core.VarTerm
	var walk func(pat, t core.Term) bool
	walk = func(pat, t core.Term) bool {
		if v, ok := pat.AsVar(); ok {
			for i := len(under) - 1; i >= 0; i-- {
				if under[i][0].Equals(v) {
					u, ok := t.AsVar()
					return ok && under[i][1].Equals(u)
				}
			}
			for i, b := range r.binders {
				if !b.Equals(v) {
					continue
				}
				for _, pair := range under {
					if t.HasFree(pair[1]) {
						return false
					}
				}
				if bound[i] == nil {
					bound[i] = t
					return true
				}
				return bound[i].AlphaEquals(t)
			}
			return pat.AlphaEquals(t)
		}
		if c, ok := pat.AsConst(); ok {
			d, ok := t.AsConst()
			return ok && c.Name() == d.Name()
		}
		if app, ok := pat.AsAppliedTerm(); ok {
			tapp, ok := t.AsAppliedTerm()
			return ok && walk(app.Fun(), tapp.Fun()) && walk(app.Arg(), tapp.Arg())
		}
		if abs, ok := pat.AsAbsTerm(); ok {
			tabs, ok := t.AsAbsTerm()
			if !ok {
				return false
			}
			under = append(under, [2]core.VarTerm{abs.Var(), tabs.Var()})
			matched := walk(abs.Body(), tabs.Body())
			under = under[:len(under)-1]
			return matched
		}
		return false
	}
	for i, pat := range r.concl.args {
		if !walk(pat, goal.args[i]) {
			return nil
		}
	}
	return bound
}

// structuralStep selects the one declared rule whose conclusion is
// built as goal is, with the witnesses the conclusion binds. A nil rule
// with a nil error means no declared rule applies.
func structuralStep(goal structAtom) (*structuralRule, []core.Term, error) {
	var rule *structuralRule
	var ws []core.Term
	for _, r := range structuralRulesFor(goal.pred) {
		if r.transport {
			continue
		}
		bound := r.match(goal)
		if bound == nil {
			continue
		}
		if rule != nil {
			return nil, nil, fmt.Errorf("the structural laws %s and %s both conclude %s, cite one", rule.name, r.name, goal)
		}
		rule, ws = r, bound
	}
	return rule, ws, nil
}

// slot is an argument place of a predicate. An anchored binder's value
// is kept under the slot it fills while the obligations of its instance
// are derived, and an instance below takes the value from there.
type slot struct {
	pred string
	at   int
}

// structDeriver derives judgments by the declared rules, parts first.
// name is the closer's, for its messages. facts holds the listed atoms
// by predicate in listed order and targets the goal's own conjuncts.
// seen holds the judgments already derived. bound holds the variables
// the goal binds above the conjunct being derived.
type structDeriver struct {
	name    string
	facts   map[string][]structAtom
	listed  map[atomKey]bool
	targets []structAtom
	seen    map[atomKey]bool
	slots   map[slot]core.Term
	bound   []core.VarTerm
	laws    byLawPlan
}

func newStructDeriver(name string, facts []core.Term) *structDeriver {
	d := &structDeriver{
		name: name, facts: map[string][]structAtom{}, listed: map[atomKey]bool{},
		seen: map[atomKey]bool{}, slots: map[slot]core.Term{},
	}
	for _, h := range facts {
		if a, ok := asStructAtom(h); ok {
			d.facts[a.pred] = append(d.facts[a.pred], a)
			d.listed[a.key()] = true
		}
	}
	return d
}

// has reports a judgment that is listed or already derived. A judgment
// that holds a variable the goal binds is neither: no fact is about it.
func (d *structDeriver) has(a structAtom) bool {
	k := a.key()
	return !d.binds(a.args) && (d.listed[k] || d.seen[k])
}

func (d *structDeriver) binds(ts []core.Term) bool {
	return slices.ContainsFunc(d.bound, func(v core.VarTerm) bool {
		return slices.ContainsFunc(ts, func(t core.Term) bool { return t.HasFree(v) })
	})
}

// derive selects the law that concludes the judgment after deriving
// its obligations. A listed judgment is a leaf, even of a compound
// term. An obligation that holds a variable the goal binds is left to
// the closer.
func (d *structDeriver) derive(a structAtom) error {
	if d.has(a) {
		return nil
	}
	d.seen[a.key()] = true
	if d.carry(a) {
		return nil
	}
	rule, ws, err := structuralStep(a)
	if err != nil {
		return fmt.Errorf("%s: %w", d.name, err)
	}
	if rule == nil {
		return fmt.Errorf("%s: %s is not listed and no structural law concludes it", d.name, a)
	}
	if err := d.anchor(rule, a, ws); err != nil {
		return err
	}
	defer d.hold(rule, ws)()
	for _, o := range rule.obligations {
		if part := o.at(a, ws); !d.binds(part.args) {
			if err := d.derive(part); err != nil {
				return err
			}
		}
	}
	d.add(rule, ws)
	return nil
}

// add selects the law at its witnesses. An instance that would name a
// variable the goal binds is selected uninstantiated, for the closer to
// instantiate under the binder.
func (d *structDeriver) add(r *structuralRule, ws []core.Term) {
	if d.binds(ws) {
		d.laws.add(r.name)
		return
	}
	d.laws.add(r.name, ws...)
}

// hold keeps the instance's anchored values under their slots and
// returns the call that puts the earlier values back.
func (d *structDeriver) hold(r *structuralRule, ws []core.Term) func() {
	before := map[slot]core.Term{}
	for _, o := range r.obligations {
		for i, p := range o.args {
			if s := (slot{o.pred, i}); p.anchor {
				if _, kept := before[s]; !kept {
					before[s] = d.slots[s]
				}
				d.slots[s] = ws[p.binder]
			}
		}
	}
	return func() {
		for s, v := range before {
			if v == nil {
				delete(d.slots, s)
			} else {
				d.slots[s] = v
			}
		}
	}
}

// carry selects a transport all of whose obligations are listed, the
// first in declared order and, for one law, in the order of the facts.
// A transport without obligations goes before the others, and one that
// composes its judgment follows a chain of listed facts.
func (d *structDeriver) carry(goal structAtom) bool {
	rules := structuralRulesFor(goal.pred)
	for _, bare := range []bool{true, false} {
		for _, r := range rules {
			if !r.transport || (len(r.obligations) == 0) != bare {
				continue
			}
			ws := r.match(goal)
			switch {
			case ws == nil:
			case r.chain != nil:
				if d.compose(r, goal, ws) {
					return true
				}
			case d.join(r, goal, ws, 0):
				d.add(r, ws)
				return true
			}
		}
	}
	return false
}

// compose follows the shortest chain of listed facts from the goal's
// earlier argument to its later one and selects the law once for each
// fact after the first, at the chain's start, the term reached and the
// next. Facts are tried in listed order, and a chain of one fact is the
// goal itself.
func (d *structDeriver) compose(r *structuralRule, goal structAtom, ws []core.Term) bool {
	c := r.chain
	steps := map[core.TermKey][]core.Term{}
facts:
	for _, f := range d.facts[goal.pred] {
		if len(f.args) != len(goal.args) {
			continue
		}
		for p, arg := range f.args {
			if p != c.from && p != c.to && !arg.AlphaEquals(goal.args[p]) {
				continue facts
			}
		}
		k := f.args[c.from].AlphaKey()
		steps[k] = append(steps[k], f.args[c.to])
	}
	type vertex struct {
		term core.Term
		prev int
	}
	start, end := goal.args[c.from], goal.args[c.to]
	queue := []vertex{{start, -1}}
	reached := map[core.TermKey]bool{start.AlphaKey(): true}
	for i := 0; i < len(queue); i++ {
		for _, next := range steps[queue[i].term.AlphaKey()] {
			if next.AlphaEquals(end) {
				var chain []core.Term
				for j := i; j > 0; j = queue[j].prev {
					chain = append(chain, queue[j].term)
				}
				slices.Reverse(chain)
				chain = append(chain, end)
				for k := 1; k < len(chain); k++ {
					step := slices.Clone(ws)
					step[c.mid], step[c.last] = chain[k-1], chain[k]
					d.add(r, step)
				}
				return true
			}
			if key := next.AlphaKey(); !reached[key] {
				reached[key] = true
				queue = append(queue, vertex{next, i})
			}
		}
	}
	return false
}

func (d *structDeriver) join(r *structuralRule, goal structAtom, ws []core.Term, k int) bool {
	if k == len(r.obligations) {
		return true
	}
	o := r.obligations[k]
	for _, f := range d.facts[o.pred] {
		next := slices.Clone(ws)
		if o.reads(goal, next, f, nil) && d.join(r, goal, next, k+1) {
			copy(ws, next)
			return true
		}
	}
	return false
}

// reads fills the anchored binders of ws that fact gives when it reads
// as the obligation. Where within is set, an argument that is a part of
// the conclusion may also be a term that occurs in the conclusion's
// argument the part stands in.
func (o obligation) reads(goal structAtom, ws []core.Term, fact structAtom, within func(whole, t core.Term) bool) bool {
	if len(fact.args) != len(o.args) {
		return false
	}
	for i, p := range o.args {
		if p.anchor && ws[p.binder] == nil {
			ws[p.binder] = fact.args[i]
			continue
		}
		var want core.Term
		if p.binder >= 0 {
			want = ws[p.binder]
		} else {
			want = p.path.follow(goal.args[p.arg])
		}
		if want.AlphaEquals(fact.args[i]) {
			continue
		}
		if within == nil || p.whole < 0 || !within(goal.args[p.whole], fact.args[i]) {
			return false
		}
	}
	return true
}

// anchor gives each anchored binder of the instance its value: the
// value held under its slot, else the one a fact gives. A fact of
// another predicate that judges the conclusion's whole term where the
// obligation judges a part is read first, among the goal's conjuncts
// and then the listed facts.
// Otherwise a listed fact about the part, or about a term inside the
// whole, proposes a value, and the proposals under which every
// obligation that has the binder is derivable must agree.
func (d *structDeriver) anchor(r *structuralRule, goal structAtom, ws []core.Term) error {
	for _, o := range r.obligations {
		for i, p := range o.args {
			if v := d.slots[slot{o.pred, i}]; p.anchor && ws[p.binder] == nil && v != nil {
				ws[p.binder] = v
			}
		}
	}
	open := func(o obligation) bool {
		return slices.ContainsFunc(o.args, func(p partRef) bool { return p.anchor && ws[p.binder] == nil })
	}
	for _, o := range r.obligations {
		if !open(o) {
			continue
		}
		found, err := d.wholeTerm(r, goal, ws, o)
		if err != nil {
			return err
		}
		if found == nil {
			var proposed [][]core.Term
			for _, f := range d.facts[o.pred] {
				next := slices.Clone(ws)
				if o.reads(goal, next, f, standsIn) && d.fits(r, goal, ws, next) {
					proposed = append(proposed, next)
				}
			}
			if found, err = d.agreed(r, goal, proposed); err != nil {
				return err
			}
		}
		if found != nil {
			copy(ws, found)
		}
	}
	for i, v := range ws {
		if v == nil {
			o := r.obligations[slices.IndexFunc(r.obligations, func(o obligation) bool { return o.names(i) })]
			return fmt.Errorf("%s: %s reads %s from a listed %s fact and none fits %s", d.name, r.name, ext.PrintTerm(r.binders[i]), o.pred, goal)
		}
	}
	return nil
}

func standsIn(whole, t core.Term) bool {
	return ext.FindTopSubTerm(whole, t.AlphaEquals) != nil
}

// wholeTerm reads the obligation at the conclusion's whole term in
// place of its part. An obligation with the conclusion's own predicate
// has no such reading: lifted to the whole term it is the goal.
func (d *structDeriver) wholeTerm(r *structuralRule, goal structAtom, ws []core.Term, o obligation) ([]core.Term, error) {
	if o.subject == nil || o.pred == r.concl.pred {
		return nil, nil
	}
	lifted := o.at(goal, ws)
	for i, p := range o.args {
		if p.whole >= 0 {
			lifted.args[i] = goal.args[p.whole]
		}
	}
	for _, pool := range [][]structAtom{d.targets, d.facts[o.pred]} {
		var proposed [][]core.Term
	facts:
		for _, f := range pool {
			if f.pred != o.pred || len(f.args) != len(o.args) {
				continue
			}
			next := slices.Clone(ws)
			for i, p := range o.args {
				switch {
				case lifted.args[i] == nil:
					next[p.binder] = f.args[i]
				case !lifted.args[i].AlphaEquals(f.args[i]):
					continue facts
				}
			}
			proposed = append(proposed, next)
		}
		if found, err := d.agreed(r, goal, proposed); found != nil || err != nil {
			return found, err
		}
	}
	return nil, nil
}

// agreed is the one assignment the proposals make, or nil for none.
func (d *structDeriver) agreed(r *structuralRule, goal structAtom, proposed [][]core.Term) ([]core.Term, error) {
	if len(proposed) == 0 {
		return nil, nil
	}
	first := proposed[0]
	for _, other := range proposed[1:] {
		for i, v := range other {
			if v != nil && !v.AlphaEquals(first[i]) {
				return nil, fmt.Errorf("%s: %s reads %s from the listed facts, which give both %s and %s at %s; list the one meant",
					d.name, r.name, ext.PrintTerm(r.binders[i]), ext.PrintTerm(first[i]), ext.PrintTerm(v), goal)
			}
		}
	}
	return first, nil
}

// fits reports whether every obligation that has a binder next fills
// and before leaves open is derivable from the listed facts.
func (d *structDeriver) fits(r *structuralRule, goal structAtom, before, next []core.Term) bool {
	trial := *d
	trial.seen, trial.laws, trial.slots = map[atomKey]bool{}, nil, map[slot]core.Term{}
	for s, v := range d.slots {
		trial.slots[s] = v
	}
	defer trial.hold(r, next)()
	for _, o := range r.obligations {
		filled := false
		for _, p := range o.args {
			if p.binder >= 0 && next[p.binder] == nil {
				filled = false
				break
			}
			filled = filled || p.anchor && before[p.binder] == nil
		}
		if filled && trial.derive(o.at(goal, next)) != nil {
			return false
		}
	}
	return true
}

// structureClaim is one conjunct of a goal: the judgment it states,
// when it is one, and the variables the goal binds above it.
type structureClaim struct {
	stated core.Term
	atom   structAtom
	isAtom bool
	bound  []core.VarTerm
}

func structureClaims(goal core.Term, bound []core.VarTerm) []structureClaim {
	var claims []structureClaim
	for _, part := range ext.DecomposesAND(goal) {
		if all := ext.MatchesFORALL(part); !all.IsZero() {
			claims = append(claims, structureClaims(all.Body(), append(slices.Clone(bound), all.Var()))...)
			continue
		}
		a, ok := asStructAtom(part)
		claims = append(claims, structureClaim{part, a, ok, bound})
	}
	return claims
}

// structureLaws supplies a ground instance of the declared law of each
// distinct judgment the goal's conjuncts need, parts first. This keeps
// the apply rung from searching over bracketings or exponents. A
// conjunct may stand under ∀. A conjunct that binds no variable fixes
// the anchors of the other conjuncts about its term.
func structureLaws(closer string, goal core.Term, inputs []core.Term) ([]InferredLaw, error) {
	d := newStructDeriver(closer, inputs)
	claims := structureClaims(goal, nil)
	for _, c := range claims {
		if !c.isAtom {
			return nil, fmt.Errorf("%s: %s is no predicate applied to arguments", closer, ext.PrintTerm(c.stated))
		}
	}
	if err := d.deriveClaims(claims); err != nil {
		return nil, err
	}
	if len(d.laws) == 0 {
		return nil, fmt.Errorf("%s: the listed facts state the goal, cite them directly", closer)
	}
	return d.laws, nil
}

// groupStructure derives the conjuncts it can from the group's own
// facts and leaves every other conjunct to the outer closer or to
// another group. A group that derives none reports why the first
// conjunct failed.
func groupStructure(group string, goal core.Term, facts []core.Term) ([]InferredLaw, error) {
	d := newStructDeriver(group, facts)
	var claims []structureClaim
	for _, c := range structureClaims(goal, nil) {
		if c.isAtom {
			claims = append(claims, c)
			if len(c.bound) == 0 {
				d.targets = append(d.targets, c.atom)
			}
		}
	}
	var plan byLawPlan
	var first error
	for _, c := range claims {
		trial := *d
		trial.bound, trial.seen, trial.slots, trial.laws = c.bound, map[atomKey]bool{}, map[slot]core.Term{}, nil
		if err := trial.derive(c.atom); err != nil {
			if first == nil {
				first = err
			}
			continue
		}
		plan.merge(trial.laws)
	}
	if len(plan) == 0 {
		return nil, first
	}
	return plan, nil
}

func (d *structDeriver) deriveClaims(claims []structureClaim) error {
	for _, c := range claims {
		if len(c.bound) == 0 {
			d.targets = append(d.targets, c.atom)
		}
	}
	for _, c := range claims {
		d.bound = c.bound
		if err := d.derive(c.atom); err != nil {
			return err
		}
	}
	return nil
}
