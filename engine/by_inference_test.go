package engine

import (
	"context"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/stretchr/testify/require"
)

func TestByInference(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	const vars = "C:set(A), f:(B → A), g:(B → A), h:(B → A), S:set(B), op:(A → A → A), z:A, "
	const mon = "comm_monoid_on(C,op,z), "
	const fin = "finite(S), "
	const fg = "(∀i:B. i ∈ S ⇒ f(i) ∈ C ∧ g(i) ∈ C)"
	const split = fg + ", (∀i:B. i ∈ S ⇒ h(i) = op(f(i),g(i)))"
	const sum = "module_sum(op,z,S,h)"
	const pair = "op(module_sum(op,z,S,f),module_sum(op,z,S,g))"
	const sites = "R:ring_ops(A), J:set(B), T:site_tensor(A,B), U:site_tensor(A,B), V:site_tensor(A,B), n:num, y:(B → num → num), comm_ring_on(R), site_tensor_on(R,J,T), site_tensor_on(R,J,U)"
	const prod = "site_product(R,T,U)"
	for _, tc := range []struct {
		name, inputs, goal string
		tensor, reject     bool
	}{
		{"empty", "f:(B → A), op:(A → A → A), z:A", "module_sum(op,z,∅,f)=z", false, false},
		{"unlistedMonoid", vars + mon + fin + split, sum + "=" + pair, false, true},
		{"unlistedFormat", sites, "site_tensor_on(R,J," + prod + ")", true, true},
		{"mixed", vars + mon + fin + split, sum + "=" + pair, false, true},
		{"split", vars + mon + fin + split, sum + "=" + pair, false, false},
		{"reverse", vars + mon + fin + split, pair + "=" + sum, false, false},
		{"direct", vars + mon + fin + fg, "module_sum(op,z,S,λi:B. op(f(i),g(i)))=" + pair, false, false},
		{"congr", vars + "(∀i:B. i ∈ S ⇒ h(i)=f(i))", sum + "=module_sum(op,z,S,f)", false, false},
		{"identity", vars + mon + fin + "(∀i:B. i ∈ S ⇒ h(i)=z)", sum + "=z", false, false},
		{"member", vars + mon + fin + "(∀i:B. i ∈ S ⇒ h(i) ∈ C)", sum + " ∈ C", false, false},
		{"single", vars + mon + fin + "x:B, x ∈ S, (∀i:B. i ∈ S ⇒ h(i) ∈ C), (∀i:B. i ∈ S ∧ i ≠ x ⇒ h(i)=z)", sum + "=h(x)", false, false},
		{"lambdaSingle", vars + mon + fin + "x:B, x ∈ S, (∀i:B. i ∈ S ⇒ h(i) ∈ C), (∀i:B. i ∈ S ∧ i ≠ x ⇒ h(i)=z)", "module_sum(op,z,S,λi:B. h(i))=h(x)", false, false},
		{"wrongSet", vars + mon + fin + split + ", Q:set(B)", sum + "=op(module_sum(op,z,S,f),module_sum(op,z,Q,g))", false, true},
		{"wrongUnit", vars + mon + fin + split + ", w:A", sum + "=op(module_sum(op,w,S,f),module_sum(op,z,S,g))", false, true},
		{"noFinite", vars + mon + split, sum + "=" + pair, false, true},
		{"noMonoid", vars + fin + split, sum + "=" + pair, false, true},
		{"ambiguous", vars + mon + fin + split + ", D:set(A), comm_monoid_on(D,op,z)", sum + "=" + pair, false, true},
		{"rawPower", sites, "site_tensor_on(R,J,monoid_pow(site_product(R),site_unit(R),T,n))", true, false},
		{"rawCustomUnit", sites, "site_tensor_on(R,J,monoid_pow(site_product(R),U,T,n))", true, true},
		{"rawRenamed", "K:ring_ops(A), S:set(B), X:site_tensor(A,B), k:num, comm_ring_on(K), site_tensor_on(K,S,X)", "site_tensor_on(K,S,monoid_pow(site_product(K),site_unit(K),X,k))", true, false},
		{"rawOtherUnit", sites + ", Q:ring_ops(A)", "site_tensor_on(R,J,monoid_pow(site_product(R),site_unit(Q),T,n))", true, true},
		{"rawOtherProduct", sites + ", Q:ring_ops(A)", "site_tensor_on(R,J,monoid_pow(site_product(Q),site_unit(R),T,n))", true, true},
		{"rawOtherRing", sites + ", Q:ring_ops(A)", "site_tensor_on(R,J,monoid_pow(site_product(Q),site_unit(Q),T,n))", true, true},
		{"namedMissingBase", sites, "site_tensor_on(R,J,site_power(R,V,n))", true, true},
		{"unit", sites + ", finite(J)", "site_tensor_on(R,J,site_unit(R))", true, false},
		{"diagonal", sites + ", S:set(B), L:set(num → num), finite(J), S ⊆ J, finite(L)", "site_tensor_on(R,J,site_diagonal(R,S,L))", true, false},
		{"sites", sites, "finite(J)", true, false},
		{"joint", sites, "site_tensor_on(R,J," + prod + ") ∧ site_tensor_on(R,J,site_product(R," + prod + ",U))", true, false},
		{"jointPowers", sites, "site_tensor_on(R,J,site_power(R,T,n)) ∧ site_tensor_on(R,J,site_power(R,U,n))", true, false},
		{"mixedConjunction", sites, "site_tensor_on(R,J," + prod + ") ∧ finite(J)", true, false},
		{"format", sites, "site_tensor_on(R,J,site_direct_sum(R,J,site_product(R," + prod + ",T),site_power(R,U,n)))", true, false},
		{"coefficient", sites, prod + ".coeff(y) ∈ R.carrier", true, false},
		{"labels", sites, "∀s:B. finite(" + prod + ".labels(s))", true, false},
		{"missing", sites, "site_tensor_on(R,J,site_product(R,V,U))", true, true},
		{"wrongSites", sites + ", K:set(B)", "site_tensor_on(R,K," + prod + ")", true, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			e, s := boundSession(t, "vector/tensor/finite_spectral_geometry")
			addStatement(t, s, tc.inputs+" ⊢ "+tc.goal)
			g := soleGoal(t, e, s.ID)
			req := TacticReq{Type: "by", ModuleSum: !tc.tensor, Structure: tc.tensor, ByHyps: everyHyp(g)}
			switch tc.name {
			case "mixed":
				req.Structure = true
			case "unlistedMonoid", "unlistedFormat":
				req.ByHyps = nil
				for i, h := range g.Hypotheses {
					term := ext.PrintTerm(h)
					if strings.HasPrefix(term, "comm_monoid_on(") || strings.HasPrefix(term, "site_tensor_on(") {
						continue
					}
					req.ByHyps = append(req.ByHyps, hyp(i))
				}
			}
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

func TestByInferenceEmit(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	for _, tc := range []struct{ macro, statement, law string }{
		{"ByStructure", "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A,B). ∀n:num. integral_domain_on(R) ∧ comm_ring_on(R) ∧ site_tensor_on(R,J,T) ∧ site_nonzero(R,T) ⇒ site_tensor_on(R,J,site_power(R,T,n)) ∧ site_nonzero(R,site_power(R,T,n))", "site_tensor.SitePowerNonzero"},
		{"ByStructure", "∀S:strassen_ops(A). ∀x y z:A. ∀n:num. strassen_order_on(S) ∧ x ∈ S.carrier ∧ y ∈ S.carrier ∧ z ∈ S.carrier ∧ strassen_le(S,x,y) ∧ strassen_le(S,y,z) ⇒ strassen_le(S,monoid_pow(S.mul,S.one,x,n),monoid_pow(S.mul,S.one,z,n))", "strassen_preorder.PowerMonotone"},
		{"ByIndex", "∀J:set(B). ∀z:(B → A). ∀X:(B → set(A)). ∀f:(B → A). ∀i j:B. f ∈ indexed_functions(J,z,X) ∧ i ∈ J ∧ j ∈ J ⇒ f(i) ∈ X(i) ∧ f(j) ∈ X(j)", "indexed_functions.IndexedFunctionsCoordinate"},
		{"ByStructure", "∀R:ring_ops(A). ∀J:set(B). ∀T U V W:site_tensor(A,B). site_restriction(R,J,T,U) ∧ site_restriction(R,J,U,V) ∧ site_restriction(R,J,V,W) ⇒ site_restriction(R,J,T,W)", "site_tensor.RestrictionTrans"},
		{"ByModuleSum", "∀C:set(A). ∀op:(A → A → A). ∀z:A. ∀S:set(B). ∀f g h:(B → A). comm_monoid_on(C,op,z) ∧ finite(S) ∧ (∀i:B. i ∈ S ⇒ f(i) ∈ C ∧ g(i) ∈ C) ∧ (∀i:B. i ∈ S ⇒ h(i) = op(f(i),g(i))) ⇒ module_sum(op,z,S,h)=op(module_sum(op,z,S,f),module_sum(op,z,S,g))", "finite_sum.ModuleSumAdd"},
		{"ByModuleSum", "∀C:set(A). ∀op:(A → A → A). ∀z:A. ∀S:set(B). ∀T:set(D). ∀g:(B → D). ∀f:(D → A). comm_monoid_on(C,op,z) ∧ finite(T) ∧ finite(S) ∧ image(g,S) ⊆ T ∧ injective_on(S,g) ∧ (∀j:D. j ∈ T ⇒ f(j) ∈ C) ∧ (∀j:D. j ∈ T ∧ j ∉ image(g,S) ⇒ f(j)=z) ⇒ module_sum(op,z,T,f)=module_sum(op,z,S,λi:B. f(g(i)))", "finite_sum.ModuleSumSupportedImage"},
		{"ByModuleSum", "∀R:ring_ops(A). ∀S:set(B). ∀c:A. ∀f g h:(B → A). ring_on(R) ∧ finite(S) ∧ c ∈ R.carrier ∧ (∀i:B. i ∈ S ⇒ f(i) ∈ R.carrier ∧ g(i) ∈ R.carrier) ∧ (∀j:B. j ∈ S ⇒ h(j)=f(j)+c*g(j)) ⇒ module_sum(R.add,R.zero,S,h)=module_sum(R.add,R.zero,S,f)+c*module_sum(R.add,R.zero,S,g)", "ring.LeftDistribSumOn"},
		{"ByModuleSum", "∀C:set(A). ∀op:(A → A → A). ∀z:A. ∀S:set(B). ∀T:set(D). ∀F:(B → D → A). ∀k:(A → E). ∀mul:(E → E → E). ∀w:E. comm_monoid_on(C,op,z) ∧ finite(S) ∧ finite(T) ∧ (∀i:B. ∀j:D. i ∈ S ∧ j ∈ T ⇒ F(i,j) ∈ C) ∧ k(z)=w ∧ (∀x y:A. x ∈ C ∧ y ∈ C ⇒ k(op(x,y))=mul(k(x),k(y))) ⇒ k(module_sum(op,z,S,λi:B. module_sum(op,z,T,λj:D. F(i,j))))=module_sum(mul,w,S,λx:B. module_sum(mul,w,T,λy:D. k(F(x,y))))", "finite_sum.ModuleSumMapRows"},
		{"ByStructure", "∀R:ring_ops(A). ∀J:set(B). ∀T U:site_tensor(A,B). comm_ring_on(R) ∧ site_tensor_on(R,J,T) ∧ site_tensor_on(R,J,U) ⇒ site_tensor_on(R,J,site_product(R,site_product(R,T,U),T))", "site_tensor.ProductOn"},
		{"ByStructure", "∀R:ring_ops(A). ∀J:set(B). ∀T:site_tensor(A,B). ∀n m:num. comm_ring_on(R) ∧ site_tensor_on(R,J,T) ⇒ site_tensor_on(R,J,site_power(R,site_power(R,T,n),m))", "site_tensor.SitePowerOn"},
	} {
		t.Run(tc.macro, func(t *testing.T) {
			family := "vector/tensor/finite_spectral_geometry"
			if tc.law == "strassen_preorder.PowerMonotone" {
				// The overlay adds only a member, so its binder's StrassenOps
				// phantom must already be in scope without regenerating wrappers.
				family = "vector/tensor/strassen_preorder"
			}
			e, s := boundSession(t, family)
			addStatement(t, s, tc.statement)
			steps := []string{"strip_quant", "strip_imp"}
			if tc.law == "index_placement.LabelUnpackPair" {
				steps = steps[:1]
			}
			for _, typ := range steps {
				res := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: typ})
				require.True(t, res.Success, "%v", res.Diagnostics)
			}
			g := soleGoal(t, e, s.ID)
			req := TacticReq{Type: "by", ByHyps: everyHyp(g), ModuleSum: tc.macro == "ByModuleSum", Structure: tc.macro == "ByStructure", Index: tc.macro == "ByIndex"}
			res := applyOnSoleGoal(t, e, s.ID, req)
			require.True(t, res.Success, "%v", res.Diagnostics)
			name := "Zz" + tc.macro + strings.Split(tc.law, ".")[1]
			out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 0, FuncName: "Build_" + name, Family: family})
			require.NoError(t, err)
			require.Contains(t, out.Go, tc.macro+"(")
			require.NotContains(t, out.Go, tc.law)
			require.NotContains(t, out.Go, "/"+strings.Split(tc.law, ".")[0]+`"`)
			require.Contains(t, out.DepNames, tc.law)
			switch tc.law {
			case "strassen_preorder.PowerMonotone":
				require.Contains(t, out.DepNames, "strassen_preorder.OrderTrans")
			case "site_tensor.SitePowerNonzero":
				require.Contains(t, out.DepNames, "site_tensor.SitePowerOn")
			case "site_tensor.SitePowerOn":
				require.NotContains(t, out.DepNames, "site_tensor.SitePowerDef")
			case "site_tensor.SitePowerDef":
				require.Contains(t, out.DepNames, "tensor_restriction.PowerPreservesRestriction")
			}
			if tc.law == "ring.LeftDistribSumOn" {
				require.Contains(t, out.DepNames, "module_record.AdditiveGroupDef")
				require.NotContains(t, out.Go, "module_record")
			} else {
				require.NotContains(t, out.DepNames, "module_record.AdditiveGroupDef")
			}
			replayEmittedInFamily(t, family, name, out)
		})
	}
}

func TestByInferenceIndexMono(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	const vars = "J:set(B), X:(B → set(A)), z:(B → A), f:(B → A), g:(B → A), i:B, "
	const choice = "f ∈ indexed_functions(J,z,X)"
	const same = ", g ∈ indexed_functions(J,z,X), (∀k:B. k ∈ J ⇒ f(k)=g(k))"
	const pre = "R:ring_ops(A), J:set(B), T:site_tensor(A,B), U:site_tensor(A,B), V:site_tensor(A,B), W:site_tensor(A,B), n:num, "
	const ring = pre + "comm_ring_on(R), "
	const r = "site_restriction(R,J,T,U)"
	const vw = "site_restriction(R,J,V,W)"
	const both = r + ", " + vw
	const prod = "site_restriction(R,J,site_product(R,T,V),site_product(R,U,W))"
	const sum = "site_restriction(R,J,site_direct_sum(R,J,T,V),site_direct_sum(R,J,U,W))"
	const pow = "site_restriction(R,J,site_power(R,T,n),site_power(R,U,n))"
	const chain = both + ", site_restriction(R,J,U,V)"
	const deep = "site_restriction(R,J,site_direct_sum(R,J,site_power(R,site_product(R,T,V),n),T),site_direct_sum(R,J,site_power(R,site_product(R,U,W),n),U))"
	const sets = "X:set(set(A)), Y:set(set(A)), Z:set(set(A)), X ⊆ Y, Y ⊆ Z"
	const idx = "ByIndex"
	const mono = "ByStructure"
	for _, c := range []struct {
		mode, name, h, g string
		reject           bool
	}{
		{idx, "active", vars + choice + ", i ∈ J", "f(i) ∈ X(i)", false},
		{idx, "inactiveRev", vars + choice + ", i ∉ J", "z(i)=f(i)", false},
		{idx, "alias", vars + "f ∈ indexed_functions(J,λk:B. z(i),X), i ∉ J", "f(i)=z(i)", false},
		{idx, "bound", vars + choice, "∀k:B. k ∈ J ⇒ f(k) ∈ X(k)", false},
		{idx, "boundInactive", vars + choice, "∀k:B. k ∉ J ⇒ f(k) = z(k)", false},
		{idx, "placedActive", vars + "b:(B → A), a:A, f ∈ indexed_functions({j:B | b(j)=a},z,X)", "∀k:B. b(k)=a ⇒ f(k) ∈ X(k)", false},
		{idx, "placedInactive", vars + "b:(B → A), a:A, f ∈ indexed_functions({j:B | b(j)=a},z,X)", "∀k:B. b(k)≠a ⇒ f(k) = z(k)", false},
		{idx, "distinct", vars + choice + ", g ∈ indexed_functions(J,z,X), f ≠ g", "∃k:B. k ∈ J ∧ f(k) ≠ g(k)", false},
		{idx, "distinctRev", vars + choice + ", g ∈ indexed_functions(J,z,X), f ≠ g", "∃k:B. k ∈ J ∧ g(k) ≠ f(k)", false},
		{idx, "ambiguous", vars + choice + ", g ∈ indexed_functions(J,z,X), f ∈ indexed_functions(J,g,X), i ∈ J", "f(i) ∈ X(i)", true},
		{idx, "wrongBoundGuard", vars + choice + ", K:set(B)", "∀k:B. k ∈ K ⇒ f(k) ∈ X(k)", true},
		{idx, "ext", vars + choice + same, "f=g", false},
		{idx, "finite", vars + "finite(J), (∀i:B. i ∈ J ⇒ finite(X(i)))", "finite(indexed_functions(J,z,X))", false},
		{idx, "normIn", vars + "i ∈ J", "normalize_on(J,z(i),f,i)=f(i)", false},
		{idx, "normOut", vars + "i ∉ J", "normalize_on(J,z(i),f,i)=z(i)", false},
		{idx, "normRead", vars + choice + ", K:set(B), i ∈ K, i ∈ J", "normalize_on(K,z(i),f,i) ∈ X(i)", false},
		{idx, "at", vars + "W:(num → B → A), k:num, i ∈ J, (∀n:num. W(n) ∈ indexed_functions(J,z,X))", "W(k,i) ∈ X(i)", false},
		{idx, "guardedAt", vars + "W:(num → B → A), k:num, i ∈ J, k≠0, (∀n:num. n≠0 ⇒ W(n) ∈ indexed_functions(J,z,X))", "W(k,i) ∈ X(i)", false},
		{idx, "missingGuardAt", vars + "W:(num → B → A), k:num, i ∈ J, (∀n:num. n≠0 ⇒ W(n) ∈ indexed_functions(J,z,X))", "W(k,i) ∈ X(i)", true},
		{idx, "padded", vars + choice + ", (λk:B. COND(k ∈ J,g(k),z(k))) ∈ indexed_functions(J,z,X), f ≠ (λk:B. COND(k ∈ J,g(k),z(k)))", "∃k:B. k ∈ J ∧ f(k) ≠ g(k)", false},
		{idx, "normNamed", vars + "i ∈ J, normalize_on(J,z(i),f)=g", "f(i)=g(i)", false},
		{idx, "beta", vars + "i ∈ J", "(λj:B. normalize_on(J,z(j),f,j))(i)=f(i)", false},
		{idx, "viaEquation", vars + choice + ", i ∈ J, a:A, a=f(i)", "a ∈ X(i)", false},
		{idx, "restored", vars + choice + ", g ∈ indexed_functions(J,z,X)", "COND(i ∈ J, f(i), g(i)) = f(i)", false},
		{idx, "restoredLabels", "J:set(B), X:(B → set(num → num)), z:(B → num → num), f:(B → num → num), g:(B → num → num), f ∈ indexed_functions(J,z,X), g ∈ indexed_functions(J,z,X)", "∀i:B. ∀k:num. COND(i ∈ J,f(i),g(i),k)=f(i,k)", false},
		{idx, "noGuard", vars + choice, "f(i) ∈ X(i)", true},
		{idx, "mixedIndex", vars + choice + ", i ∈ J", "f(i) ∈ X(i)", true},
		{idx, "ambient", vars + choice + ", i ∈ J", "f(i) ∈ X(i)", true},
		{idx, "missingFinite", vars + "(∀i:B. i ∈ J ⇒ finite(X(i)))", "finite(indexed_functions(J,z,X))", true},
		{idx, "both", vars + choice + ", i ∈ J, j:B, j ∉ J", "f(i) ∈ X(i) ∧ f(j)=z(j)", false},
		{idx, "shadow", vars + "f ∈ indexed_functions(J,λk:B. z(i),X)", "∀k:B. k ∉ J ⇒ f(k)=z(i)", false},
		{idx, "unlisted", vars + choice + ", i ∈ J", "f(i) ∈ X(i)", true},
		{idx, "otherDefault", vars + choice + strings.Replace(same, "J,z,X", "J,f,X", 1), "f=g", true},
		{idx, "wrongCoord", vars + choice + ", i ∈ J, j:B", "f(i) ∈ X(j)", true},
		{mono, "refl", pre + "site_tensor_on(R,J,T)", "site_restriction(R,J,T,T)", false},
		{mono, "three", pre + chain, "site_restriction(R,J,T,W)", false},
		{mono, "mixedMono", ring + both, prod, true},
		{mono, "joint", ring + both + ", J ≠ ∅", prod + " ∧ " + sum, false},
		{mono, "repeated", ring + r, "site_restriction(R,J,site_product(R,T,T),site_product(R,U,U))", false},
		{mono, "prod", ring + both, prod, false},
		{mono, "sum", ring + "J ≠ ∅, " + both, sum, false},
		{mono, "shared", ring + r + ", site_tensor_on(R,J,V)", strings.Replace(prod, "U,W", "U,V", 1), false},
		{mono, "pow", ring + "finite(J), " + r, pow, false},
		{mono, "sharedSum", ring + r + ", site_tensor_on(R,J,V), J ≠ ∅", "site_restriction(R,J,site_direct_sum(R,J,V,T),site_direct_sum(R,J,V,U))", false},
		{mono, "bundled", ring + "(" + r + " ∧ site_restriction(R,J,U,T)), (" + vw + " ∧ site_restriction(R,J,W,V))", prod, false},
		{mono, "deep", ring + "finite(J), J ≠ ∅, " + both, deep, false},
		{mono, "pathUnderProduct", ring + chain + ", site_tensor_on(R,J,V)", strings.Replace(prod, "U,W", "W,V", 1), false},
		{mono, "union", sets, "⋃X ⊆ ⋃Z", false},
		{mono, "inter", sets, "⋂Z ⊆ ⋂X", false},
		{mono, "wrongDirection", sets, "⋂X ⊆ ⋂Z", true},
		{mono, "wrongSites", pre + "K:set(B), " + r + ", site_restriction(R,K,U,V)", "site_restriction(R,J,T,V)", true},
		{mono, "wrongRing", pre + "Q:ring_ops(A), " + r + ", site_restriction(Q,J,U,V)", "site_restriction(R,J,T,V)", true},
		{mono, "wrongExponent", ring + "finite(J), " + r, strings.Replace(pow, "U,n", "U,n+1", 1), true},
		{mono, "noNonempty", ring + both, sum, true},
		{mono, "noFormat", pre + r, "site_restriction(R,J,V,V)", true},
		{mono, "noRing", pre + both, prod, true},
		{mono, "pathAt", pre + r + ", F:(num → site_tensor(A,B)), k:num, (∀n:num. site_restriction(R,J,U,F(n)))", "site_restriction(R,J,T,F(k))", false},
		{mono, "unlistedEdge", pre + chain, "site_restriction(R,J,T,W)", true},
		{mono, "cycle", pre + r + ", site_restriction(R,J,U,T)", "site_restriction(R,J,T,W)", true},
	} {
		t.Run(c.name, func(t *testing.T) {
			e, s := boundSession(t, "vector/tensor/finite_spectral_geometry")
			addStatement(t, s, c.h+" ⊢ "+c.g)
			g := soleGoal(t, e, s.ID)
			req := TacticReq{Type: "by", ByHyps: everyHyp(g), Index: c.mode == idx, Structure: c.mode == mono}
			switch c.name {
			case "at", "guardedAt", "missingGuardAt", "pathAt":
				for j := range req.ByHyps {
					if !ext.MatchesFORALL(g.Hypotheses[*req.ByHyps[j].HypIndex]).IsZero() {
						req.ByHyps[j].Terms = []string{"k"}
					}
				}
			case "unlistedEdge":
				req.ByHyps = req.ByHyps[1:]
			case "mixedIndex":
				req.Structure = true
			case "ambient":
				req.Broadcast = true
			case "mixedMono":
				req.Arith = true
			case "unlisted":
				req.ByHyps = nil
				for i, h := range g.Hypotheses {
					if !strings.Contains(ext.PrintTerm(h), "indexed_functions") {
						req.ByHyps = append(req.ByHyps, hyp(i))
					}
				}
			}
			out, err := e.Probe(context.Background(), s.ID, &ProbeRequest{GoalID: g.ID, Tactic: req, BudgetMs: 5000})
			if err != nil {
				t.Fatal(err)
			}
			if out.EngineFault != nil || out.Reason == ProbeReasonTimeout || (out.Outcome == ProbeSuccess) == c.reject {
				t.Errorf("%+v", out)
			}
		})
	}
}
