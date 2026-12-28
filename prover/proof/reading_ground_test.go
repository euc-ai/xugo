package proof

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/on"
	"github.com/euc-ai/xugo/ext/prop"
)

// A law read at a GROUND instance — a fact taken at witnesses: a
// resident ∀-fact, an instance entry with binders of its own, a reading
// — is the law at the components that instance states, its structure
// hypothesis discharged by it.

// groundReadingEnv is the in-hand structure `handUnit(op, e, c)` and its
// laws with, beside them, a family of operations `handFam : num → A → A →
// A` whose entry states the structure at every index, a projection that
// states a family of structures, and one that states a dual:
//
//	zz_hand_family   ∀n. handUnit(handFam(n), handE, handC)
//	zz_hand_powers   handUnit(op, e, c) ⇒ ∀n. handUnit(handIter(op, n), e, c)
//	zz_hand_dual     handUnit(op, e, c) ⇒ handUnit(handDual(op), e, c)
func groundReadingEnv() *inHandReadingEnv {
	e := makeInHandReadingEnv()
	opA := MakeFun(core.TypeA(), MakeFun(core.TypeA(), core.TypeA()))
	setA := MakeFun(core.TypeA(), TypeBool)
	consts := e.ctx.Env.ProofService
	consts.LoadOrStoreConstMeta(core.MakeConstMeta("handFam", MakeFun(ext.NumType, opA)))
	consts.LoadOrStoreConstMeta(core.MakeConstMeta("handE", core.TypeA()))
	consts.LoadOrStoreConstMeta(core.MakeConstMeta("handC", setA))
	consts.LoadOrStoreConstMeta(core.MakeConstMeta("handIter", MakeFun(opA, MakeFun(ext.NumType, opA))))
	consts.LoadOrStoreConstMeta(core.MakeConstMeta("handDual", MakeFun(opA, opA)))
	serve := func(name, text string) {
		serveThm(e.ctx, name, core.TestThm(e.ctx.MakePropText(text).Conclusion()))
	}
	serve("zz_hand_family", "∀n:num. handUnit(handFam⟨A:num⟩(n), handE⟨A:num⟩, handC⟨A:num⟩)")
	serve("zz_hand_powers", "∀op:A → A → A. ∀e:A. ∀c:(A → bool). handUnit(op, e, c) ⇒ ∀n:num. handUnit(handIter(op, n), e, c)")
	serve("zz_hand_dual", "∀op:A → A → A. ∀e:A. ∀c:(A → bool). handUnit(op, e, c) ⇒ handUnit(handDual(op), e, c)")
	return e
}

// treeWithGoals is the recorded proof tree, each node its step and the
// goal it stands at: two spellings that leave the same tree record the
// same proof.
func treeWithGoals(n *GoalStackNode) string {
	var b strings.Builder
	var walk func(node *GoalStackNode, depth int)
	walk = func(node *GoalStackNode, depth int) {
		b.WriteString(strings.Repeat(" ", depth))
		b.WriteString(node.StepDescription())
		b.WriteString(" @ ")
		b.WriteString(prop.PrintProp(node.Goal))
		b.WriteString("\n")
		for _, c := range node.Children() {
			walk(c, depth+1)
		}
	}
	walk(n, 0)
	return b.String()
}

const rightUnitInFamily = "∀F:num → num → num → num. ∀u:num. ∀c:(num → bool). ∀k x:num. " +
	"(∀n. handUnit(F(n), u, c)) ⇒ x ∈ c ⇒ F(k, x, u) = x ∧ F(k, u, x) = x"

type familyBody func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet],
	k, x *ext.Expr[ext.Nat], units, xIn Fact) Action

func rightUnitInFamilyTheorem(e *inHandReadingEnv, body familyBody) *GoalStackNode {
	return e.ctx.Theorem(rightUnitInFamily,
		func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet],
			k, x *ext.Expr[ext.Nat], units, xIn Fact) {
			a.Show("the unit of the k-th operation is two-sided at x", body(a, F, u, c, k, x, units, xIn))
		})
}

// A law read at the ground instance of a resident ∀-fact closes as the
// two premises it stands for — the ground instance and the law at its
// components — and leaves the tree those two premises leave.
func TestRead_AtAGroundInstanceOfAResidentFact(t *testing.T) {
	e := groundReadingEnv()
	read := provesInHand(t, func() *GoalStackNode {
		return rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			return By(xIn, Read(depName("zz_hand_two_sided"), units.At(k)).At(x))
		})
	})
	require.True(t, read != nil && read.Proved())
	cited := provesInHand(t, func() *GoalStackNode {
		return rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			return By(xIn, units.At(k), At(depName("zz_hand_two_sided"), a.Term("F(k)"), u, c, x))
		})
	})
	require.True(t, cited != nil && cited.Proved())
	require.Equal(t, treeWithGoals(cited), treeWithGoals(read), "the reading records as the two premises it stands for")
}

// The reading itself: under the ∀-fact, the law's body at the components
// the ground instance states.
func TestRead_AtAGroundInstanceIsTheLawUnderTheFact(t *testing.T) {
	e := groundReadingEnv()
	var got Prop
	var want, under core.Term
	sec := provesInHand(t, func() *GoalStackNode {
		return rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			reading := Read(depName("zz_hand_two_sided"), units.At(k))
			got = reading.target.(readingInst).resolve(e.ctx, a.cur.unsolvedLeaf(0))
			want = a.Term("∀x:num. x ∈ c ⇒ F(k, x, u) = x ∧ F(k, u, x) = x").Core()
			under, _ = units.BoundContent()
			return By(xIn, reading.At(x))
		})
	})
	require.True(t, sec != nil && sec.Proved())
	require.True(t, got.Conclusion().AlphaEquals(want), "the reading reads %s", prop.PrintProp(got))
	require.Equal(t, 1, got.NumHyps(), "under the ∀-fact alone: %s", prop.PrintProp(got))
	require.True(t, got.Hyp(0).AlphaEquals(under))
}

// The verbs that take the derived reading: a Simp rule, and a fact in
// hand whose instance's guard is listed with it.
func TestRead_AtAGroundInstanceServesSimpAndTheFactVerbs(t *testing.T) {
	e := groundReadingEnv()
	sec := provesInHand(t, func() *GoalStackNode {
		return rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			sides := a.Conjuncts(GroupPremises(xIn, Read(depName("zz_hand_two_sided"), units.At(k)).At(x)),
				"the unit on the right", "the unit on the left")
			return By(sides[0], sides[1])
		})
	})
	require.True(t, sec != nil && sec.Proved(), "Conjuncts of the reading at a point")
	e.ctx.Env.ProofService.LoadOrStoreConstMeta(core.MakeConstMeta("handQ", MakeFun(ext.NumType, TypeBool)))
	serveThm(e.ctx, "zz_hand_right_unit_all", core.TestThm(e.ctx.MakePropText(
		"∀op:A → A → A. ∀e:A. ∀c:(A → bool). handUnit(op, e, c) ⇒ ∀x. op(x, e) = x").Conclusion()))
	sec = provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem("∀F:num → num → num → num. ∀u:num. ∀c:(num → bool). ∀k x:num. ∀P:num → bool. "+
			"(∀n. handUnit(F(n), u, c)) ⇒ P(x) ⇒ P(F(k, x, u))",
			func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet],
				k, x *ext.Expr[ext.Nat], P *ext.Expr[natSet], units, holds Fact) {
				a.Show("P at x, the unit on the right rewritten away",
					Simp(Fwd(Read(depName("zz_hand_right_unit_all"), units.At(k)))), By(holds))
			})
	})
	require.True(t, sec != nil && sec.Proved(), "the reading as a Simp rule")
}

// An instance entry with a binder of its own, taken at a term: the
// reading is a closed theorem at the components the ground instance
// states, and the By records the two premises it stands for.
func TestRead_AtAGroundInstanceOfAnEntry(t *testing.T) {
	e := groundReadingEnv()
	const statement = "∀k x:num. x ∈ handC⟨A:num⟩ ⇒ handFam⟨A:num⟩(k, x, handE⟨A:num⟩) = x ∧ handFam⟨A:num⟩(k, handE⟨A:num⟩, x) = x"
	var got Prop
	var want core.Term
	read := provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem(statement, func(a *Argument, k, x *ext.Expr[ext.Nat], xIn Fact) {
			reading := Read(depName("zz_hand_two_sided"), At(depName("zz_hand_family"), k))
			got = reading.target.(readingInst).resolve(e.ctx, a.cur.unsolvedLeaf(0))
			want = a.Term("∀x:num. x ∈ handC⟨A:num⟩ ⇒ handFam⟨A:num⟩(k, x, handE⟨A:num⟩) = x ∧ handFam⟨A:num⟩(k, handE⟨A:num⟩, x) = x").Core()
			a.Show("the unit of the k-th operation is two-sided at x", By(xIn, reading.At(x)))
		})
	})
	require.True(t, read != nil && read.Proved())
	require.Zero(t, got.NumHyps(), "a reading at an entry is closed: %s", prop.PrintProp(got))
	require.True(t, got.Conclusion().AlphaEquals(want), "the reading reads %s", prop.PrintProp(got))
	cited := provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem(statement, func(a *Argument, k, x *ext.Expr[ext.Nat], xIn Fact) {
			a.Show("the unit of the k-th operation is two-sided at x",
				By(xIn, At(depName("zz_hand_family"), k),
					At(depName("zz_hand_two_sided"), a.Term("handFam⟨A:num⟩(k)"), a.Term("handE⟨A:num⟩"), a.Term("handC⟨A:num⟩"), x)))
		})
	})
	require.True(t, cited != nil && cited.Proved())
	require.Equal(t, treeWithGoals(cited), treeWithGoals(read), "the reading records as the two premises it stands for")
}

// A reading taken at witnesses is an instance: the law is read at the
// structure the inner reading states there, under the inner reading's
// hypothesis. Bare, a reading of a projection of a ground instance is
// read through the chain.
func TestRead_AtAGroundReading(t *testing.T) {
	e := groundReadingEnv()
	sec := provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem("∀op:num → num → num. ∀u:num. ∀c:(num → bool). ∀k x:num. "+
			"handUnit(op, u, c) ⇒ x ∈ c ⇒ handIter(op, k, x, u) = x ∧ handIter(op, k, u, x) = x",
			func(a *Argument, op *ext.Expr[ext.Op[ext.Nat]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat],
				unit, xIn Fact) {
				powers := Read(depName("zz_hand_powers"), unit)
				a.Show("the unit of the k-th power is two-sided at x",
					By(xIn, Read(depName("zz_hand_two_sided"), powers.At(k)).At(x)))
			})
	})
	require.True(t, sec != nil && sec.Proved(), "a law read at a reading taken at a term")
	sec = provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem("∀F:num → num → num → num. ∀u:num. ∀c:(num → bool). ∀k x:num. "+
			"(∀n. handUnit(F(n), u, c)) ⇒ x ∈ c ⇒ handDual(F(k), x, u) = x ∧ handDual(F(k), u, x) = x",
			func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet],
				k, x *ext.Expr[ext.Nat], units, xIn Fact) {
				dual := Read(depName("zz_hand_dual"), units.At(k))
				a.Show("the unit of the dual of the k-th operation is two-sided at x",
					By(xIn, Read(depName("zz_hand_two_sided"), dual).At(x)))
			})
	})
	require.True(t, sec != nil && sec.Proved(), "a law read at a projection of a ground instance")
}

const guardedFamily = "∀F:num → num → num → num. ∀u:num. ∀c s:(num → bool). ∀k x:num. " +
	"(∀n. n ∈ s ⇒ handUnit(F(n), u, c)) ⇒ k ∈ s ⇒ x ∈ c ⇒ F(k, x, u) = x ∧ F(k, u, x) = x"

type guardedBody func(a *Argument, k, x *ext.Expr[ext.Nat], units, kIn, xIn Fact)

func guardedFamilyTheorem(e *inHandReadingEnv, body guardedBody) *GoalStackNode {
	return e.ctx.Theorem(guardedFamily,
		func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat], c, s *ext.Expr[natSet],
			k, x *ext.Expr[ext.Nat], units, kIn, xIn Fact) {
			body(a, k, x, units, kIn, xIn)
		})
}

// A ground instance behind a guard gives the reading behind that guard:
// a By discharges it from its list, a verb on the fact in hand from the
// facts listed with the reading, and a guard no listed fact states is
// refused by name.
func TestRead_AtAGuardedGroundInstance(t *testing.T) {
	e := groundReadingEnv()
	var got Prop
	sec := provesInHand(t, func() *GoalStackNode {
		return guardedFamilyTheorem(e, func(a *Argument, k, x *ext.Expr[ext.Nat], units, kIn, xIn Fact) {
			reading := Read(depName("zz_hand_two_sided"), units.At(k))
			got = reading.target.(readingInst).resolve(e.ctx, a.cur.unsolvedLeaf(0))
			a.Show("the unit of the k-th operation is two-sided at x", By(kIn, xIn, reading.At(x)))
		})
	})
	require.True(t, sec != nil && sec.Proved(), "the guard discharged from the By's list")
	guard, body, guarded := ext.MatchesIMPLY(got.Conclusion())
	require.True(t, guarded, "the reading stands behind the instance's guard: %s", prop.PrintProp(got))
	require.Equal(t, "k₀ ∈ s₀", ext.PrintTerm(guard))
	require.False(t, ext.MatchesFORALL(body).IsZero(), "the law's body behind it: %s", ext.PrintTerm(body))

	sec = provesInHand(t, func() *GoalStackNode {
		return guardedFamilyTheorem(e, func(a *Argument, k, x *ext.Expr[ext.Nat], units, kIn, xIn Fact) {
			sides := a.Conjuncts(GroupPremises(kIn, xIn, Read(depName("zz_hand_two_sided"), units.At(k)).At(x)),
				"the unit on the right", "the unit on the left")
			a.Show("both sides", By(sides[0], sides[1]))
		})
	})
	require.True(t, sec != nil && sec.Proved(), "the guard discharged from the facts listed with the reading")

	requirePanicContains(t, "is guarded by k₀ ∈ s₀, which the context supplies and the fact in hand does not list", func() {
		guardedFamilyTheorem(e, func(a *Argument, k, x *ext.Expr[ext.Nat], units, kIn, xIn Fact) {
			a.Conjuncts(GroupPremises(xIn, Read(depName("zz_hand_two_sided"), units.At(k)).At(x)),
				"the unit on the right", "the unit on the left")
		})
	})
}

// Two readings at one ground instance in one By list name that instance
// once, and a list that names it beside the reading keeps the one it
// names.
func TestRead_AtAGroundInstanceIsListedOnce(t *testing.T) {
	e := groundReadingEnv()
	once := func(facts []Fact, want int, what string) {
		t.Helper()
		ground := 0
		for _, f := range facts {
			if f.handle != nil && len(f.witnesses) == 1 {
				ground++
			}
		}
		require.Equal(t, want, ground, what)
	}
	sec := provesInHand(t, func() *GoalStackNode {
		return rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			twoSided := Read(depName("zz_hand_two_sided"), units.At(k)).At(x)
			inverse := Read(depName("zz_hand_inverse"), units.At(k)).At(x)
			leaf := a.cur.unsolvedLeaf(0)
			facts, _ := expandCitedReadings(e.ctx, leaf, []Fact{twoSided, inverse}, []string{"two-sided", "inverse"}, nil)
			require.Len(t, facts, 3, "the ground instance, then the two laws")
			once(facts, 1, "two readings at one ground instance")
			facts, _ = expandCitedReadings(e.ctx, leaf, []Fact{twoSided, units.At(k)}, []string{"two-sided", "the instance"}, nil)
			require.Len(t, facts, 2, "the law, and the instance where the author listed it")
			once(facts, 1, "a reading beside the ground instance it is read at")
			return By(xIn, twoSided)
		})
	})
	require.True(t, sec != nil && sec.Proved())
}

// What a reading at a ground instance says is known before the proof
// runs where the fact's statement is: an entry's, a resident fact's
// bound content.
func TestRead_ContentAtAGroundInstance(t *testing.T) {
	e := groundReadingEnv()
	law := statedDep{name: "zz_hand_unit_in", stated: e.ctx.MakePropText(
		"∀op:A → A → A. ∀e:A. ∀c:(A → bool). handUnit(op, e, c) ⇒ e ∈ c")}
	family := statedDep{name: "zz_hand_family", stated: e.ctx.MakePropText(
		"∀n:num. handUnit(handFam⟨A:num⟩(n), handE⟨A:num⟩, handC⟨A:num⟩)")}
	seven := ext.WrapTerm(Var("k", ext.NumType))
	reading := Read(law, Fact{target: family}.At(seven)).target.(readingInst)
	content, known := reading.content()
	require.True(t, known)
	require.True(t, content.AlphaEquals(e.ctx.MakePropText("handE⟨A:num⟩ ∈ handC⟨A:num⟩").Conclusion()),
		"the law's body at the family's components: %s", ext.PrintTerm(content))
	instance, known := instanceContent(Fact{target: family}.At(seven))
	require.True(t, known)
	head, args := ext.MatchesApply(instance)
	require.Equal(t, "handUnit", ext.PrintTerm(head)[:len("handUnit")])
	require.Len(t, args, 3, "the structure at the ground instance's components: %s", ext.PrintTerm(instance))
	require.Contains(t, ext.PrintTerm(args[0]), "(k)", "the operation at the witness: %s", ext.PrintTerm(args[0]))
}

// A fact that does not state the law's structure at its witnesses is
// refused naming both statements; so is a tuple the fact's binders do
// not take, a fact pinned by name, and a ground instance among
// successive instances.
func TestRead_AtAGroundInstanceRefusals(t *testing.T) {
	e := groundReadingEnv()
	serveThm(e.ctx, "zz_hand_other_family", core.TestThm(e.ctx.MakePropText(
		"∀n:num. handE⟨A:num⟩ ∈ handC⟨A:num⟩").Conclusion()))
	serveThm(e.ctx, "zz_hand_two_families", core.TestThm(e.ctx.MakePropText(
		"∀n m:num. handUnit(handFam⟨A:num⟩(n + m), handE⟨A:num⟩, handC⟨A:num⟩)").Conclusion()))
	const statement = "∀k x:num. x ∈ handC⟨A:num⟩ ⇒ handFam⟨A:num⟩(k, x, handE⟨A:num⟩) = x ∧ handFam⟨A:num⟩(k, handE⟨A:num⟩, x) = x"
	refused := func(instance func(k *ext.Expr[ext.Nat]) Fact, want ...string) {
		t.Helper()
		var message string
		func() {
			defer func() { message = sprintAny(recover()) }()
			e.ctx.Theorem(statement, func(a *Argument, k, x *ext.Expr[ext.Nat], xIn Fact) {
				a.Show("refused", By(xIn, Read(depName("zz_hand_two_sided"), instance(k)).At(x)))
			})
		}()
		for _, fragment := range want {
			require.Contains(t, message, fragment)
		}
	}
	refused(func(k *ext.Expr[ext.Nat]) Fact { return At(depName("zz_hand_other_family"), k) },
		"read at dep \"zz_hand_other_family\" at (k₀)", "the instance states handE", "∈ handC", "the law's hypothesis is handUnit(op, e, c)")
	refused(func(k *ext.Expr[ext.Nat]) Fact { return At(depName("zz_hand_two_families"), k) },
		"the instance states ∀m.handUnit", "(k₀ + m)", "the law's hypothesis is handUnit(op, e, c)")
	refused(func(k *ext.Expr[ext.Nat]) Fact { return At(depName("zz_hand_family"), k, k) },
		"dep \"zz_hand_family\" at (k₀, k₀) does not state an instance at its witnesses")
	requirePanicContains(t, "pins a binder by name (Where), which seeds the apply rung and states no instance", func() {
		Read(depName("zz_hand_two_sided"), Where(depName("zz_hand_family"), "n", ext.WrapTerm(Var("k", ext.NumType))))
	})
	requirePanicContains(t, "is read at a ground instance, among successive instances", func() {
		Read(depName("zz_hand_two_sided"), depName("zz_hand_unit_in"), At(depName("zz_hand_family"), ext.WrapTerm(Var("k", ext.NumType))))
	})
}

// A cite verb installs no reading at a ground instance — its statement
// holds the witnesses free, and an install states a lemma at every
// instance — and names the consumers that take one. A By refuses a
// binder pinned by name on one.
func TestRead_AtAGroundInstanceIsNoCite(t *testing.T) {
	e := groundReadingEnv()
	requirePanicContains(t, "is read at a ground instance, which a cite verb does not install — a By takes it as a premise", func() {
		rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			return Cite(Read(depName("zz_hand_two_sided"), units.At(k)))
		})
	})
	requirePanicContains(t, "pins a binder by name (Where), and a law read at a ground instance is cited as the law at the "+
		"instance's components", func() {
		rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			return By(xIn, Read(depName("zz_hand_two_sided"), units.At(k)).Where("x", x))
		})
	})
}

// The verbs on a fact in hand materialize the ground instance in the
// leaf and read the law at it: the reading installed states the law at
// that instance — its witness stays the witness — and the instance
// stands beside it, the ∀-fact kept.
func TestRead_AtAGroundInstanceInHandIsAtThatInstance(t *testing.T) {
	e := groundReadingEnv()
	var installed, leafGoal string
	sec := provesInHand(t, func() *GoalStackNode {
		return rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			whole := a.Simplified(Read(depName("zz_hand_two_sided"), units.At(k)))
			content, _ := whole.BoundContent()
			installed, leafGoal = ext.PrintTerm(content), prop.PrintProp(a.cur.unsolvedLeaf(0).Goal)
			return By(xIn, whole.At(x))
		})
	})
	require.True(t, sec != nil && sec.Proved())
	require.Equal(t, "∀x.((x ∈ c₀) ⇒ ((F₀(k₀, x, u₀) = x) ∧ (F₀(k₀, u₀, x) = x)))", installed)
	require.Contains(t, leafGoal, "handUnit(F₀(k₀), u₀, c₀)", "the ground instance is resident")
	require.Contains(t, leafGoal, "∀n₀.handUnit(F₀(n₀), u₀, c₀)", "and the ∀-fact is kept")

	sec = provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem("∀k x:num. x ∈ handC⟨A:num⟩ ⇒ ∃y:num. handFam⟨A:num⟩(k, x, y) = handE⟨A:num⟩",
			func(a *Argument, k, x *ext.Expr[ext.Nat], xIn Fact) {
				y, inverse := a.UnpackAs[ext.Nat](
					GroupPremises(xIn, Read(depName("zz_hand_inverse"), At(depName("zz_hand_family"), k)).At(x)), "y")
				a.Take(y)
				a.Show("the inverse in the k-th operation", By(inverse))
			})
	})
	require.True(t, sec != nil && sec.Proved(), "Unpack of a law read at a ground instance of an entry")
}

// A closure law read at a ground instance names the member it concludes
// from what the instance states at its witnesses, and the member's
// evidence — the point's, then the reading at the point — closes a By
// and materializes as a fact in hand.
func TestRead_ClosureMemberAtAGroundInstance(t *testing.T) {
	e := groundReadingEnv()
	_, law := squareClosedEnv()
	serveThm(e.ctx, law.name, core.TestThm(law.stated.Conclusion()))
	sec := provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem("∀F:num → num → num → num. ∀u:num. ∀c:(num → bool). ∀k x:num. ∀R:num → bool. "+
			"(∀n. handUnit(F(n), u, c)) ⇒ x ∈ c ⇒ (∀y. y ∈ c ⇒ R(y)) ⇒ R(F(k, x, x))",
			func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet],
				k, x *ext.Expr[ext.Nat], R *ext.Expr[natSet], units, xIn, holds Fact) {
				square := ReadMember[ext.Nat, on.Any](law.stated, Read(law, units.At(k)), units.At(k), MemberOf(x, xIn))
				require.Equal(t, "F₀(k₀, x₀, x₀)", ext.PrintTerm(square), "the member the law concludes at the ground instance")
				held := a.MemberOf[on.Any](&square.Expr, square)
				a.Show("R at the square in the k-th operation", By(holds, held))
			})
	})
	require.True(t, sec != nil && sec.Proved())

	// Behind a guard of the instance, the member is named the same way,
	// and the fact that states the guard is listed where the member's
	// evidence is consumed.
	sec = provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem("∀F:num → num → num → num. ∀u:num. ∀c s:(num → bool). ∀k x:num. ∀R:num → bool. "+
			"(∀n. n ∈ s ⇒ handUnit(F(n), u, c)) ⇒ k ∈ s ⇒ x ∈ c ⇒ (∀y. y ∈ c ⇒ R(y)) ⇒ R(F(k, x, x))",
			func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat], c, s *ext.Expr[natSet],
				k, x *ext.Expr[ext.Nat], R *ext.Expr[natSet], units, kIn, xIn, holds Fact) {
				square := ReadMember[ext.Nat, on.Any](law.stated, Read(law, units.At(k)), units.At(k), MemberOf(x, xIn))
				require.Equal(t, "F₀(k₀, x₀, x₀)", ext.PrintTerm(square))
				a.Show("R at the square in the k-th operation", By(kIn, holds, square))
			})
	})
	require.True(t, sec != nil && sec.Proved(), "a closure member at a guarded ground instance")
}

// An instance that states the structure under binders of its own, read
// bare, and one that holds it among the conjuncts of a conjunction, are
// refused naming both statements and the fact to read the law at.
func TestRead_RefusalNamesTheInstanceToReadAt(t *testing.T) {
	e := groundReadingEnv()
	requirePanicContains(t, "the instance states the structure under its own binders (n₀): read the law at the fact taken at "+
		"witnesses, the ground instance (inst.At(w…)", func() {
		rightUnitInFamilyTheorem(e, func(a *Argument, F *ext.Expr[ext.Fun[ext.Nat, ext.Op[ext.Nat]]], u *ext.Expr[ext.Nat],
			c *ext.Expr[natSet], k, x *ext.Expr[ext.Nat], units, xIn Fact) Action {
			return By(xIn, Read(depName("zz_hand_two_sided"), units).At(x))
		})
	})
	requirePanicContains(t, "the instance is a conjunction, and a law is read at the fact that states its structure: split the "+
		"conjunction (a.Conjuncts; the session's split_conj) and read the law at the conjunct handUnit(op₀, u₀, c₀)", func() {
		e.ctx.Theorem("∀op:num → num → num. ∀u:num. ∀c:(num → bool). ∀x:num. "+
			"handUnit(op, u, c) ∧ x ∈ c ⇒ op(x, u) = x ∧ op(u, x) = x",
			func(a *Argument, op *ext.Expr[ext.Op[ext.Nat]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet], x *ext.Expr[ext.Nat], given Fact) {
				a.Show("refused", By(given, Read(depName("zz_hand_two_sided"), given).At(x)))
			})
	})
	sec := provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem("∀op:num → num → num. ∀u:num. ∀c:(num → bool). ∀x:num. "+
			"handUnit(op, u, c) ∧ x ∈ c ⇒ op(x, u) = x ∧ op(u, x) = x",
			func(a *Argument, op *ext.Expr[ext.Op[ext.Nat]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet], x *ext.Expr[ext.Nat], given Fact) {
				parts := a.Conjuncts(given, "the structure", "x lies in c")
				a.Show("the law read at the conjunct", By(parts[1], Read(depName("zz_hand_two_sided"), parts[0]).At(x)))
			})
	})
	require.True(t, sec != nil && sec.Proved(), "the route the refusal names")
}

// The facts an instance travels with travel with the reading: a group
// handed as the instance is the reading with the group's facts listed,
// and the evidence of the member a reading was grounded at rides with a
// law read at the ground reading.
func TestRead_AtAGroundInstanceKeepsTheFactsItTravelsWith(t *testing.T) {
	e := groundReadingEnv()
	sec := provesInHand(t, func() *GoalStackNode {
		return guardedFamilyTheorem(e, func(a *Argument, k, x *ext.Expr[ext.Nat], units, kIn, xIn Fact) {
			reading := Read(depName("zz_hand_two_sided"), GroupPremises(kIn, units.At(k)))
			require.Len(t, reading.listed, 1, "the group's fact is listed with the reading")
			sides := a.Conjuncts(GroupPremises(xIn, reading.At(x)), "the unit on the right", "the unit on the left")
			a.Show("both sides", By(sides[0], sides[1]))
		})
	})
	require.True(t, sec != nil && sec.Proved(), "a group as the instance")

	serveThm(e.ctx, "zz_hand_dual_at", core.TestThm(e.ctx.MakePropText(
		"∀op:A → A → A. ∀e:A. ∀c:(A → bool). handUnit(op, e, c) ⇒ ∀t:A. t ∈ c ⇒ handUnit(handDual(op), t, c)").Conclusion()))
	sec = provesInHand(t, func() *GoalStackNode {
		return e.ctx.Theorem("∀op:num → num → num. ∀u:num. ∀c:(num → bool). ∀p x:num. "+
			"handUnit(op, u, c) ⇒ p ∈ c ⇒ x ∈ c ⇒ handDual(op, x, p) = x ∧ handDual(op, p, x) = x",
			func(a *Argument, op *ext.Expr[ext.Op[ext.Nat]], u *ext.Expr[ext.Nat], c *ext.Expr[natSet], p, x *ext.Expr[ext.Nat],
				unit, pIn, xIn Fact) {
				point := MemberOf(p, pIn)
				dualAt := WithMembers(Read(depName("zz_hand_dual_at"), unit).At(point), point)
				a.Show("p is a two-sided unit of the dual operation at x",
					By(xIn, Read(depName("zz_hand_two_sided"), dualAt).At(x)))
			})
	})
	require.True(t, sec != nil && sec.Proved(), "a reading grounded at a member as the instance")
}
