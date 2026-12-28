package engine

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/prover/proof"
	"github.com/stretchr/testify/require"
)

func TestByTensorExtensions(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	const (
		format     = "ByStructure"
		mono       = "ByStructure at a comparison"
		tensors    = "R:ring_ops(A), J:set(B), T:site_tensor(A,B), U:site_tensor(A,B), n:num, "
		ring       = "comm_ring_on(R), "
		domain     = "integral_domain_on(R), "
		onT        = "site_tensor_on(R,J,T)"
		nzT        = "site_nonzero(R,T)"
		base       = tensors + domain + onT + ", " + nzT
		pair       = onT + ", site_tensor_on(R,J,U), " + nzT + ", site_nonzero(R,U)"
		prod       = "site_product(R,T,U)"
		power      = "site_power(R,T,n)"
		nontrivial = "R.one ≠ R.zero"
		diag       = "site_diagonal(R,J,L)"
		ind        = "site_indicator(R,E,W)"
		choices    = tensors + "E:set(D), W:(D → B → num → num), " + ring + "finite(J), finite(E), E ≠ ∅"
		lifts      = "R:ring_ops(A), S:ring_ops(C), J:set(B), i:(A → C), T:site_tensor(A,B), "
		lifted     = "site_tensor_of(T.labels,λx:(B → num → num). i(T.coeff(x)))"
		order      = "S:strassen_ops(A), a:A, b:A, c:A, n:num, strassen_order_on(S), a ∈ S.carrier, b ∈ S.carrier, "
		ab         = "strassen_le(S,a,b)"
		chain      = order + "c ∈ S.carrier, " + ab + ", strassen_le(S,b,c)"
		pa         = "monoid_pow(S.mul,S.one,a,n)"
		pb         = "monoid_pow(S.mul,S.one,b,n)"
		pc         = "monoid_pow(S.mul,S.one,c,n)"
	)
	joint := func(t string) string { return "site_tensor_on(R,J," + t + ") ∧ site_nonzero(R," + t + ")" }
	nz := func(t string) string { return "site_nonzero(R," + t + ")" }
	for _, tt := range []struct {
		mode, name, inputs, goal string
		reject                   bool
	}{
		{format, "jointProduct", tensors + domain + ring + pair, joint(prod), false},
		{format, "named", base, nz(power), false},
		{format, "nested", base + ", comm_ring_on(R)", joint("site_product(R," + power + "," + power + ")"), false},
		{format, "jointReverse", base + ", comm_ring_on(R)", nz(power) + " ∧ site_tensor_on(R,J," + power + ")", false},
		{format, "sharedPower", base + ", comm_ring_on(R), K:set(B), site_tensor_on(R,K,T)", "site_tensor_on(R,J," + power + ") ∧ site_tensor_on(R,K," + power + ")", false},
		{format, "productIntersection", tensors + domain + pair + ", K:set(B), site_tensor_on(R,K,T)", nz(prod), false},
		{format, "distinctSites", base + ", K:set(B), site_tensor_on(R,K,U), site_nonzero(R,U)", nz(prod), true},
		{format, "unit", tensors + nontrivial, nz("site_unit⟨A:A, B:B⟩(R)"), false},
		{format, "diagonal", tensors + "L:set(num → num), " + nontrivial + ", L ≠ ∅", nz(diag), false},
		{format, "emptyLabels", tensors + nontrivial, nz("site_diagonal(R,J,∅)"), true},
		{format, "scale", base + ", comm_ring_on(R), c:A, c ∈ R.carrier, c ≠ R.zero", joint("site_scale(R,c,T)"), false},
		{format, "zeroScale", base + ", R.zero ∈ R.carrier", nz("site_scale(R,R.zero,T)"), true},
		{format, "missingCarrier", base + ", c:A, c ≠ R.zero", nz("site_scale(R,c,T)"), true},
		{format, "indicator", choices + ", " + nontrivial + ", (∀d:D. ∀s:B. d ∈ E ∧ s ∉ J ⇒ W(d,s) = λk:num. 0)", joint(ind), false},
		{format, "outside", choices + ", " + nontrivial, joint(ind), true},
		{format, "family", tensors + "E:set(D), F:(D → site_tensor(A,B)), " + ring + "finite(E), E ≠ ∅, (∀i:D. i ∈ E ⇒ site_tensor_on(R,J,F(i)))", "site_tensor_on(R,J,site_family_sum(R,E,F))", false},
		{format, "cancel", tensors + "E:set(D), F:(D → site_tensor(A,B)), " + ring + "finite(E), E ≠ ∅, (∀i:D. i ∈ E ⇒ site_nonzero(R,F(i)))", nz("site_family_sum(R,E,F)"), true},
		{format, "restriction", tensors + ring + nzT + ", site_restriction(R,J,T,U)", nz("U"), false},
		{format, "backwards", tensors + ring + nzT + ", site_restriction(R,J,U,T)", nz("U"), true},
		{format, "noDomain", tensors + ring + pair, nz(prod), true},
		{format, "noNonzero", tensors + domain + onT, nz(power), true},
		{format, "ambiguous", base + ", K:set(B), site_tensor_on(R,K,T)", nz(power), true},
		{format, "explicitSites", base + ", comm_ring_on(R), K:set(B), site_tensor_on(R,K,T)", joint(power), false},
		{format, "otherRing", base + ", Q:ring_ops(A), integral_domain_on(Q)", "site_nonzero(Q,site_power(Q,T,n))", true},
		{format, "scalarLift", lifts + "ring_homomorphism(R,S,i), " + onT, "site_tensor_on(S,J," + lifted + ")", false},
		{format, "liftedProduct", lifts + "comm_ring_on(S), ring_homomorphism(R,S,i), " + onT, "site_tensor_on(S,J,site_product(S," + lifted + "," + lifted + "))", false},
		{format, "liftWithoutMap", lifts + onT, "site_tensor_on(S,J," + lifted + ")", true},
		{format, "liftFromOtherRing", lifts + "Q:ring_ops(A), ring_homomorphism(Q,S,i), " + onT, "site_tensor_on(S,J," + lifted + ")", true},
		{mono, "strassenRefl", order + ab, "strassen_le(S,a,a)", false},
		{mono, "strassenTrans", chain, "strassen_le(S,a,c)", false},
		{mono, "strassenPow", order + ab, "strassen_le(S," + pa + "," + pb + ")", false},
		{mono, "strassenChain", chain, "strassen_le(S," + pa + "," + pc + ")", false},
		{mono, "missingOrder", "S:strassen_ops(A), a:A, b:A, n:num, a ∈ S.carrier, b ∈ S.carrier, " + ab, "strassen_le(S," + pa + "," + pb + ")", true},
		{mono, "missingTransCarrier", order + ab + ", strassen_le(S,b,c)", "strassen_le(S,a,c)", true},
		{mono, "reverse", order + ab, "strassen_le(S," + pb + "," + pa + ")", true},
		{mono, "otherExponent", order + ab, "strassen_le(S," + pa + ",monoid_pow(S.mul,S.one,b,n+1))", true},
		{mono, "otherOrder", order + ab + ", Q:strassen_ops(A), strassen_order_on(Q), strassen_le(Q,b,c), c ∈ S.carrier", "strassen_le(S,a,c)", true},
		{mono, "otherUnit", order + ab + ", Q:strassen_ops(A)", "strassen_le(S," + pa + ",monoid_pow(S.mul,Q.one,b,n))", true},
	} {
		t.Run(tt.name, func(t *testing.T) {
			e, s := boundSession(t, "vector/tensor/finite_spectral_geometry")
			addStatement(t, s, tt.inputs+" ⊢ "+tt.goal)
			g := soleGoal(t, e, s.ID)
			req := TacticReq{Type: "by", ByHyps: everyHyp(g), Structure: true}
			out, err := e.Probe(context.Background(), s.ID, &ProbeRequest{GoalID: g.ID, Tactic: req, BudgetMs: 5000})
			require.NoError(t, err)
			if out.EngineFault != nil || out.Reason == ProbeReasonTimeout || (out.Outcome == ProbeSuccess) == tt.reject {
				t.Fatalf("%+v", out)
			}
		})
	}
}

// A listed format can be a premise of the more elementary facts. It
// must not introduce a dependency on the theorem being proved.
func TestByIndexExplicitBounds(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	const format = "R:ring_ops(A), J:set(B), T:site_tensor(A,B), site_tensor_on(R,J,T)"
	const words = "indexed_functions(J,λs:B. λk:num. 0,T.labels)"
	for _, c := range []struct{ extra, goal, want string }{
		{", finite(J), (∀i:B. site_tensor_on(R,J,T) ⇒ finite(T.labels(i)))", "finite(" + words + ")", "indexed_functions.IndexedFunctionsFinite"},
		{", finite(J), (∀i:B. finite(T.labels(i)))", "finite(" + words + ")", "indexed_functions.IndexedFunctionsFinite"},
		{", U:site_tensor(A,B), site_tensor_on(R,J,site_product(R,T,U)), finite(J), " +
			"(∀i:B. finite({label_pair(u,v) | u,v | u ∈ T.labels(i) ∧ v ∈ U.labels(i)}))",
			"finite(indexed_functions(J,λs:B. λk:num. 0,site_product(R,T,U).labels))", "indexed_functions.IndexedFunctionsFinite"},
		{", i:B, y:(B → num → num), y ∈ " + words + ", i ∈ J", "y(i) ∈ T.labels(i)", "indexed_functions.IndexedFunctionsCoordinate"},
	} {
		t.Run(c.want, func(t *testing.T) {
			e, s := boundSession(t, "vector/tensor/site_tensor")
			addStatement(t, s, format+c.extra+" ⊢ "+c.goal)
			g := soleGoal(t, e, s.ID)
			laws, err := proof.InferByLaws("ByIndex", g.Statement.Conclusion(), g.Hypotheses, s.env.ProofService.LoadConstMeta)
			require.NoError(t, err)
			require.Len(t, laws, 1)
			require.Equal(t, c.want, laws[0].Name)
		})
	}
}
