package engine

import (
	"context"
	"testing"
)

// Exercise the laws through the same request as a session author, with
// no tensor-specific hypotheses or tacit use of unlisted premises.
func TestByModuleSum(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	const mon = "C:set(A), op:(A → A → A), z:A, comm_monoid_on(C,op,z), "
	const base = mon + "S:set(B), f:(B → A), "
	const finite = base + "finite(S), (∀i:B. i ∈ S ⇒ f(i) ∈ C), "
	const sum = "module_sum(op,z,S,f)"
	const supp = finite + "U:set(B), U ⊆ S, "
	const off = "(∀i:B. i ∈ S ∧ i ∉ U ⇒ f(i)=z)"
	const support = sum + "=module_sum(op,z,U,f)"
	const maps = finite + "T:set(D), g:(D → B), finite(T), "
	const inj = "injective_on(T,g)"
	const subset = "image(g,T) ⊆ S"
	const away = "(∀b:B. b ∈ S ∧ b ∉ image(g,T) ⇒ f(b)=z)"
	const image = "module_sum(op,z,image(g,T),f)"
	const compose = "module_sum(op,z,T,λj:D. f(g(j)))"
	const single = base + "x:B, S ⊆ {x}, f(x) ∈ C"
	const two = mon + "S:set(B), T:set(D), F:(B → D → A), finite(S), finite(T), (∀i:B. ∀j:D. i ∈ S ∧ j ∈ T ⇒ F(i,j) ∈ C)"
	const nested = "module_sum(op,z,S,λi:B. module_sum(op,z,T,λj:D. F(i,j)))"
	const swap = "module_sum(op,z,T,λy:D. module_sum(op,z,S,λx:B. F(x,y)))"
	const cross = "module_sum(op,z,set_cross(S,T),λp:prod(B,D). F(fst(p),snd(p)))"
	const ring = "R:ring_ops(A), S:set(B), c:A, f:(B → A), finite(S), c ∈ R.carrier, (∀x:B. x ∈ S ⇒ f(x) ∈ R.carrier), "
	const add = "module_sum(R.add,R.zero,S,f)"
	const left = "module_sum(R.add,R.zero,S,λi:B. c * f(i))"
	const right = "module_sum(R.add,R.zero,S,λj:B. f(j) * c)"
	const splitFacts = "g:(B → A), h:(B → A), (∀i:B. i ∈ S ⇒ g(i) ∈ R.carrier), (∀j:B. j ∈ S ⇒ h(j)=f(j)+c*g(j))"
	const split = ring + "ring_on(R), " + splitFacts
	const scaled = "module_sum(R.add,R.zero,S,h)=" + add + "+c*module_sum(R.add,R.zero,S,g)"
	const hom = finite + "mul:(D → D → D), w:D, k:(A → D), (∀x y:A. x ∈ C ∧ y ∈ C ⇒ k(op(x,y))=mul(k(x),k(y)))"
	const mapped = "k(" + sum + ")=module_sum(mul,w,S,λj:B. k(f(j)))"
	for _, tc := range []struct {
		name, inputs, goal string
		reject             bool
	}{
		{"support", supp + off, support, false},
		{"supportReverse", supp + off, "module_sum(op,z,U,f)=" + sum, false},
		{"noSupport", supp + "finite(U)", support, true},
		{"wrongIdentity", supp + "w:A, (∀i:B. i ∈ S ∧ i ∉ U ⇒ f(i)=w)", support, true},
		{"productWrongUnit", "R:ring_ops(A), S:set(B), U:set(B), f:(B → A), comm_monoid_on(R.carrier,R.mul,R.one), finite(S), U ⊆ S, (∀i:B. i ∈ S ⇒ f(i) ∈ R.carrier), (∀i:B. i ∈ S ∧ i ∉ U ⇒ f(i)=R.zero)", "module_sum(R.mul,R.one,S,f)=module_sum(R.mul,R.one,U,f)", true},
		{"wrongCarrier", base + "finite(S), U:set(B), U ⊆ S, " + off + ", V:set(A), (∀i:B. i ∈ S ⇒ f(i) ∈ V)", support, true},
		{"image", maps + inj + ", (∀x:D. x ∈ T ⇒ f(g(x)) ∈ C)", compose + "=" + image, false},
		{"supportedImage", maps + inj + ", " + subset + ", " + away, sum + "=" + compose, false},
		{"supportedReverse", maps + inj + ", " + subset + ", " + away, compose + "=" + sum, false},
		{"ambiguousMaps", maps + inj + ", " + subset + ", g2:(D → B), injective_on(T,g2), image(g2,T) ⊆ S, c:A, c ∈ C",
			"module_sum(op,z,S,λi:B. c)=module_sum(op,z,T,λj:D. c)", true},
		{"noInjection", maps + subset + ", " + away, sum + "=" + compose, true},
		{"noSubset", maps + inj + ", " + away, sum + "=" + compose, true},
		{"noOffImage", maps + inj + ", " + subset, sum + "=" + compose, true},
		{"insert", finite + "x:B, x ∉ S, f(x) ∈ C", "module_sum(op,z,insert(x,S),f)=op(f(x)," + sum + ")", false},
		{"notFresh", finite + "x:B, x ∈ S", "module_sum(op,z,insert(x,S),f)=op(f(x)," + sum + ")", true},
		{"delete", finite + "x:B, x ∈ S", "op(f(x),module_sum(op,z,delete(S,x),f))=" + sum, false},
		{"notIn", finite + "x:B, x ∉ S", sum + "=op(f(x),module_sum(op,z,delete(S,x),f))", true},
		{"subsingleton", single + ", (x ∉ S ⇒ f(x)=z)", sum + "=f(x)", false},
		{"subsingletonEmpty", single + ", S=∅, f(x)=z", "f(x)=" + sum, false},
		{"absent", single, sum + "=f(x)", true},
		{"swap", two, nested + "=" + swap, false},
		{"swapReverse", two, swap + "=" + nested, false},
		{"cross", two, cross + "=" + nested, false},
		{"wrongBody", two + ", G:(B → D → A)", nested + "=module_sum(op,z,T,λj:D. module_sum(op,z,S,λi:B. G(i,j)))", true},
		{"innerUnit", two + ", w:A", nested + "=module_sum(op,z,T,λj:D. module_sum(op,w,S,λi:B. F(i,j)))", true},
		{"dependent", two + ", U:(B → set(D))", "module_sum(op,z,S,λi:B. module_sum(op,z,U(i),λj:D. F(i,j)))=" + swap, true},
		{"left", ring + "ring_on(R)", left + "=c*" + add, false},
		{"right", ring + "ring_on(R)", add + "*c=" + right, false},
		{"leftReverse", ring + "comm_ring_on(R)", "c*" + add + "=" + left, false},
		{"emptyRange", "R:ring_ops(A), c:A, f:(B → A), ring_on(R), c ∈ R.carrier, finite(∅⟨A:B⟩), (∀x:B. x ∈ ∅ ⇒ f(x) ∈ R.carrier)",
			"module_sum(R.add,R.zero,∅,λj:B. f(j) * c)=module_sum(R.add,R.zero,∅,f)*c", false},
		{"wrongRing", ring + "P:ring_ops(A), ring_on(P)", "module_sum(R.add,R.zero,S,λi:B. R.mul(c,f(i)))=R.mul(c," + add + ")", true},
		{"wrongSide", ring + "ring_on(R)", left + "=" + add + "*c", true},
		{"varying", ring + "ring_on(R), d:(B → A)", "module_sum(R.add,R.zero,S,λx:B. d(x)*f(x))=c*" + add, true},
		{"noRing", ring + "comm_monoid_on(R.carrier,R.add,R.zero)", left + "=R.mul(c," + add + ")", true},
		{"split", split + ", comm_monoid_on(R.carrier,R.add,R.zero)", scaled, false},
		{"fromRing", split, scaled, false},
		{"fromCommRing", ring + "comm_ring_on(R), " + splitFacts, scaled, false},
		{"splitRight", ring + "ring_on(R), g:(B → A), h:(B → A), (∀i:B. i ∈ S ⇒ g(i) ∈ R.carrier), (∀j:B. j ∈ S ⇒ h(j)=g(j)*c+f(j))", "module_sum(R.add,R.zero,S,g)*c+" + add + "=module_sum(R.add,R.zero,S,h)", false},
		{"hom", hom + ", k(z)=w", mapped, false},
		{"homReverse", hom + ", k(z)=w", "module_sum(mul,w,S,λi:B. k(f(i)))=k(" + sum + ")", false},
		{"noMapOp", finite + "mul:(D → D → D), w:D, k:(A → D), k(z)=w", mapped, true},
		{"noMapUnit", hom, mapped, true},
		{"nestedHom", two + ", mul:(E → E → E), w:E, k:(A → E), k(z)=w, (∀x y:A. x ∈ C ∧ y ∈ C ⇒ k(op(x,y))=mul(k(x),k(y)))",
			"k(" + nested + ")=module_sum(mul,w,S,λx:B. module_sum(mul,w,T,λy:D. k(F(x,y))))", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			e, s := boundSession(t, "vector/tensor/finite_spectral_geometry")
			addStatement(t, s, tc.inputs+" ⊢ "+tc.goal)
			g := soleGoal(t, e, s.ID)
			req := TacticReq{Type: "by", ModuleSum: true, ByHyps: everyHyp(g)}
			out, err := e.Probe(context.Background(), s.ID, &ProbeRequest{GoalID: g.ID, Tactic: req, BudgetMs: 5000})
			if err != nil {
				t.Fatal(err)
			}
			if out.Reason == ProbeReasonTimeout || out.EngineFault != nil || (out.Outcome == ProbeSuccess) == tc.reject {
				t.Fatalf("%+v", out)
			}
		})
	}
}
