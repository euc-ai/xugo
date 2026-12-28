package engine

import (
	"context"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/stretchr/testify/require"
)

func TestLawGroups(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	installTestNatBundle()
	installTestRealBundle()
	const vars = "R:ring_ops(A), M:set(B), J:set(B), T:site_tensor(A,B), U:site_tensor(A,B), V:site_tensor(A,B), W:site_tensor(A,B), H:(site_tensor(A,B) → real), m:num, n:num, a:real, b:real, "
	const ring = "comm_ring_on(R), "
	const fmtTU = "site_tensor_on(R,J,T), site_tensor_on(R,J,U)"
	const p = "site_product(R,T,U)"
	const rel = "site_restriction(R,J,"
	const index = "J:set(B), z:(B → real), X:(B → set(real)), f:(B → real), i:B, Y:set(real), a:real, f ∈ indexed_functions(J,z,X), "
	for _, tc := range []struct {
		name, input, goal, kind string
		reject                  bool
	}{
		{"sets", index + "i ∈ J, X(i) ⊆ Y", "f(i) ∈ Y", "index", false},
		{"arith", index + "i ∉ J, z(i) ≤ a", "f(i) ≤ a", "index", false},
		{"fold", "C:set(A), f:(B → A), op:(A → A → A), z:A, S:set(B), x:B, v:A, comm_monoid_on(C,op,z), finite(S), (∀i:B. i ∈ S ⇒ f(i) ∈ C), (∀i:B. i ∈ S ∧ i ≠ x ⇒ f(i)=z), x ∈ S, f(x)=v", "module_sum(op,z,S,f)=v", "module_sum", false},
		{"boundFold", "C:set(A), f:(B → B → A), op:(A → A → A), z:A, S:set(B), T:set(B), x:B, comm_monoid_on(C,op,z), finite(S), (∀j i:B. i ∈ S ⇒ f(j,i) ∈ C), x ∈ S", "∀j:B. j ∈ T ⇒ module_sum(op,z,S,f(j)) ∈ C", "module_sum", true},
		{"mixed", vars + ring + fmtTU + ", " + rel + "T,V), " + rel + "U,W)", "site_tensor_on(R,J," + p + ") ∧ " + rel + p + ",site_product(R,V,W))", "structure", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			e, s := boundSession(t, "vector/tensor/tensor_spectrum/spectral_comparison")
			addStatement(t, s, tc.input+" ⊢ "+tc.goal)
			g := soleGoal(t, e, s.ID)
			req := TacticReq{Type: "by", ByHyps: everyHyp(g)}
			group := func(kind string, indices ...int) {
				req.LawGroups = append(req.LawGroups, proof.LawGroupSpec{Kind: kind, PremiseIndices: indices})
			}
			var ix, iy []int
			for i, h := range g.Hypotheses {
				txt := ext.PrintTerm(h)
				switch tc.name {
				case "sets":
					req.Settac = true
					if h.HasName("subset") {
						continue
					}
				case "arith":
					req.Arith = true
					if h.HasName("real_le") {
						continue
					}
				case "fold":
					if strings.Contains(txt, " = v") {
						continue
					}
				case "mixed":
					if !h.HasName("site_tensor_on") {
						iy = append(iy, i)
					}
					if h.HasName("site_restriction") {
						continue
					}
				}
				ix = append(ix, i)
			}
			group(tc.kind, ix...)
			if tc.name == "mixed" {
				group("structure", iy...)
			}
			out, err := e.Probe(context.Background(), s.ID, &ProbeRequest{GoalID: g.ID, Tactic: req, BudgetMs: 6000})
			require.NoError(t, err)
			if out.EngineFault != nil || out.Reason == ProbeReasonTimeout || (out.Outcome == ProbeSuccess) == tc.reject {
				t.Fatalf("%+v", out)
			}
		})
	}
}

func TestLawGroupEmit(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	installTestNatBundle()
	installTestRealBundle()
	const index = "∀J:set(B). ∀z:(B → real). ∀X:(B → set(real)). ∀f:(B → real). ∀i:B. "
	const tensor = "∀R:ring_ops(A). ∀J:set(B). ∀T U V W:site_tensor(A,B). "
	const on = "site_tensor_on(R,J,T) ∧ site_tensor_on(R,J,U)"
	for _, tc := range []struct{ name, stmt, outer, group, law string }{
		{"Polymorphic", index + "∀w:(B → num). ∀Y:(B → set(num)). ∀g:(B → num). f ∈ indexed_functions(J,z,X) ∧ g ∈ indexed_functions(J,w,Y) ∧ i ∈ J ⇒ f(i) ∈ X(i) ∧ g(i) ∈ Y(i)", "By", "IndexLaws", "indexed_functions.IndexedFunctionsCoordinate"},
		{"Read", tensor + "integral_domain_on(R) ⇒ " + on + " ⇒ site_tensor_on(R,J,site_product(R,T,U))", "By", "StructureLaws", "site_tensor.ProductOn"},
		{"At", index + "(∀k:B. k ∈ J) ⇒ f ∈ indexed_functions(J,z,X) ⇒ f(i) ∈ X(i)", "By", "IndexLaws", "indexed_functions.IndexedFunctionsCoordinate"},
		{"IndexSet", index + "∀Y:set(real). f ∈ indexed_functions(J,z,X) ∧ i ∈ J ⇒ X(i) ⊆ Y ⇒ f(i) ∈ Y", "BySets", "IndexLaws", "indexed_functions.IndexedFunctionsCoordinate"},
		{"IndexArith", index + "∀a:real. f ∈ indexed_functions(J,z,X) ∧ i ∉ J ⇒ z(i) ≤ a ⇒ f(i) ≤ a", "ByArith", "IndexLaws", "indexed_functions.IndexedFunctionsInactive"},
		{"Mixed", tensor + "comm_ring_on(R) ⇒ " + on + " ⇒ site_restriction(R,J,T,V) ∧ site_restriction(R,J,U,W) ⇒ site_tensor_on(R,J,site_product(R,T,U)) ∧ site_restriction(R,J,site_product(R,T,U),site_product(R,V,W))", "By", "StructureLaws", "site_tensor.ProductOn"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			family := "vector/tensor/finite_spectral_geometry"
			e, s := boundSession(t, family)
			addStatement(t, s, tc.stmt)
			steps := []string{"strip_quant"}
			for range strings.Count(tc.stmt, "⇒") {
				steps = append(steps, "strip_imp")
			}
			for _, typ := range steps {
				res := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: typ})
				require.True(t, res.Success, "%v", res.Diagnostics)
			}
			g := soleGoal(t, e, s.ID)
			req := TacticReq{Type: "by", ByHyps: everyHyp(g), Arith: tc.outer == "ByArith", Settac: tc.outer == "BySets"}
			var ix, iy []int
			for i, h := range g.Hypotheses {
				if tc.name == "Read" && h.HasName("integral_domain_on") {
					req.WithLemmas = []LemmaWithSpec{{Key: "integral_domain.Ring", ReadAt: &ReadAtSpec{HypIndex: &i}}}
					req.ByHyps = []ByHypSpec{hyp(1 - i)}
				}
				if tc.name == "At" && !ext.MatchesFORALL(h).IsZero() {
					req.ByHyps[i].Terms = []string{"i₀"}
				}
				if tc.name == "Mixed" {
					if !h.HasName("site_tensor_on") {
						iy = append(iy, i)
					}
					if h.HasName("site_restriction") {
						continue
					}
				}
				if h.HasName("subset") || h.HasName("real_le") {
					continue
				}
				ix = append(ix, i)
			}
			if tc.group != "" {
				kind := map[string]string{"IndexLaws": "index", "StructureLaws": "structure"}[tc.group]
				req.LawGroups = []proof.LawGroupSpec{{Kind: kind, PremiseIndices: ix}}
				if tc.name == "Mixed" {
					req.LawGroups = append(req.LawGroups, proof.LawGroupSpec{Kind: "structure", PremiseIndices: iy})
				}
			}
			res := applyOnSoleGoal(t, e, s.ID, req)
			require.True(t, res.Success, "%v", res.Diagnostics)
			name := "ZzLaw" + tc.name
			out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 0, FuncName: "Build_" + name, Family: family})
			require.NoError(t, err)
			require.Contains(t, out.Go, tc.outer+"(")
			if tc.name == "Read" {
				require.Contains(t, out.Go, ".Read(")
			}
			if tc.name == "At" {
				require.Contains(t, out.Go, "At(")
			}
			if tc.group != "" {
				require.Contains(t, out.Go, tc.group+"(")
			}
			if tc.name == "Mixed" {
				require.Equal(t, 2, strings.Count(out.Go, "comm_ring_on(R₀)"))
				require.Equal(t, 2, strings.Count(out.Go, "StructureLaws("))
				require.Contains(t, out.DepNames, "tensor_restriction.ProductPreservesBothRestrictions")
			}
			require.Contains(t, out.DepNames, tc.law)
			require.NotContains(t, out.Go, tc.law)
			replayEmittedInFamily(t, family, name, out)
		})
	}
}

func TestLawGroupScope(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	e, s := boundSession(t, "vector/tensor/finite_spectral_geometry")
	addStatement(t, s, "J:set(B), z:(B → A), X:(B → set(A)), f:(B → A), i:B, f ∈ indexed_functions(J,z,X), i ∈ J ⊢ f(i) ∈ X(i)")
	g := soleGoal(t, e, s.ID)
	var coordinate int
	for i, h := range g.Hypotheses {
		if !h.HasName("indexed_functions") {
			coordinate = i
		}
	}
	for _, tc := range []struct {
		kind    string
		indices []int
		msg     string
	}{
		{"index", []int{coordinate}, "no matching indexed product"},
		{"index", []int{2}, "outside"},
		{"index", []int{-1}, "outside"},
		{"nested", []int{0}, "unknown kind"},
	} {
		req := TacticReq{Type: "by", ByHyps: everyHyp(g), LawGroups: []proof.LawGroupSpec{{Kind: tc.kind, PremiseIndices: tc.indices}}}
		out, err := e.Probe(context.Background(), s.ID, &ProbeRequest{GoalID: g.ID, Tactic: req, BudgetMs: 5000})
		require.NoError(t, err)
		require.Nil(t, out.EngineFault)
		require.Contains(t, out.Diagnostic, tc.msg)
	}
}
