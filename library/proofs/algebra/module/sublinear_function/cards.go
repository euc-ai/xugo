package sublinear_function

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/registry"
)

var MoveBoundSubadditive = moveBoundSubadditiveThm{family.Add(registry.ProofEntry{
	Name: "MoveBoundSubadditive",
	Key:  "prop_a860e33bf8e94479",
	Reading: "On a real vector space a positively homogeneous function C is subadditive " +
		"as soon as some function V stays within a fixed distance L of it and has its " +
		"increments bounded by C: V at y + z is at most V at y plus C at z. The space is the " +
		"carrier of the module, and every hypothesis is asked on it alone; it holds the zero " +
		"vector, so a negative L makes the hypotheses contradictory. Homogeneity is asked for " +
		"positive factors only. The two-sided bound on C − V carries the weight: with the " +
		"bound on the increments it gives t · (C(y + z) − C(y) − C(z)) ≤ 2 · L for every t > 0.",
	Deps: []registry.EntryLike{
		module.ModuleOn,
		module.AddMonoidOn,
		module.SmulIn,
		module.SmulAddLeft,
		real_archimedean.Archimedean,
	},
	Build: family.Card(Statement{
		Binders: "∀M:module_ops(real, B). ∀C V:(B → real). ∀L:real. ∀y z:B.",
		Hypotheses: []string{
			"module_on(real_ring, M)",
			"∀t:real. ∀u:B. &0 < t ∧ u ∈ M.carrier ⇒ C(t • u) = t * C(u)",
			"∀u w:B. u ∈ M.carrier ∧ w ∈ M.carrier ⇒ V(u + w) ≤ V(u) + C(w)",
			"∀u:B. u ∈ M.carrier ⇒ |C(u) - V(u)| ≤ L",
			"y ∈ M.carrier",
			"z ∈ M.carrier",
		},
		Conclusion: "C(y + z) ≤ C(y) + C(z)",
	},
		"For t > 0 the vectors t • y, t • z and t • (y + z) = t • y + t • z lie in the space. "+
			"Homogeneity and the distance bound give t · C(y + z) ≤ V(t • y + t • z) + L, the bound "+
			"on the increments gives V(t • y + t • z) ≤ V(t • y) + C(t • z), and the distance bound "+
			"again gives V(t • y) ≤ C(t • y) + L. So t · (C(y + z) − C(y) − C(z)) ≤ 2 · L for every "+
			"t > 0, and a real number whose positive multiples are bounded above is at most zero. "+
			"It is the way a cost inherits convexity from a value it dominates up to a bounded loss."),
})}

var SublinearPlaceInequality = sublinearPlaceInequalityThm{family.Add(registry.ProofEntry{
	Name: "SublinearPlaceInequality",
	Key:  "prop_47c92f5a18638131",
	Reading: "For a subadditive, positively homogeneous C on a real vector space, places v of a " +
		"finite set with weights ω(v) ≥ 0 and functions V(v) whose increments C bounds, a budget F for " +
		"the weighted sum of C − V(v) at every common vector bounds C at the weighted sum of vectors " +
		"a(v), one for each place, less the weighted sum of the V(v, a(v)): the budget is paid once. " +
		"The same bound holds for the increment of C from any vector b to b plus the weighted sum. The " +
		"weights need not total one, a place of weight zero drops out, and with no place both parts " +
		"read 0 ≤ F, which the budget gives at the zero vector. The budget at every common vector is " +
		"the hypothesis that carries the weight: it is read at the translates of k² times the weighted " +
		"sum of the vectors by the sums of multiples i(v) of the a(v), 1 ≤ i(v) ≤ k, and not at the " +
		"vectors a(v) themselves. With every weight zero both parts read 0 ≤ F as well.",
	Deps: []registry.EntryLike{
		module.ModuleOn,
		module.AddMonoidOn,
		module.SmulIn,
		module.SmulAddLeft,
		module.SmulAddRight,
		module.SmulMul,
		module.ZeroSmul,
		module.ModuleSumIn,
		module.ModuleSumSmul,
		finite_sum.ModuleSumInsert,
		finite_sum.ModuleSumIndexedFunctionsInsert,
		real_sum.RealModuleSum,
		real_sum.Monotone,
		real_sum.Add,
		real_sum.Sub,
		real_sum.ScalarLeft,
		real_sum.TelescopeBelow,
		real_archimedean.Archimedean,
	},
	Build: family.Card(Statement{
		Binders: "∀M:module_ops(real, B). " +
			"∀C:(B → real). " +
			"∀S:set(D). " +
			"∀ω:(D → real). " +
			"∀V:(D → B → real). " +
			"∀F:real. " +
			"∀a:(D → B).",
		Hypotheses: []string{
			"module_on(real_ring, M)",
			"∀y z:B. y ∈ M.carrier ∧ z ∈ M.carrier ⇒ C(y + z) ≤ C(y) + C(z)",
			"∀t:real. ∀y:B. &0 < t ∧ y ∈ M.carrier ⇒ C(t • y) = t * C(y)",
			"finite(S)",
			"∀v:D. v ∈ S ⇒ &0 ≤ ω(v)",
			"∀v:D. ∀y z:B. v ∈ S ∧ y ∈ M.carrier ∧ z ∈ M.carrier ⇒ V(v, y + z) ≤ V(v, y) + C(z)",
			"∀y:B. y ∈ M.carrier ⇒ real_sum(S, λv:D. ω(v) * (C(y) - V(v, y))) ≤ F",
			"∀v:D. v ∈ S ⇒ a(v) ∈ M.carrier",
		},
		Conclusion: "C(«weighted sum») - «values» ≤ F ∧ " +
			"(∀b:B. b ∈ M.carrier ⇒ C(b + «weighted sum») - C(b) - «values» ≤ F)",
		Abbrev: Abbrev{
			{Name: "weighted sum", Text: "module_sum(M.add, M.zero, S, λv:D. ω(v) • a(v))"},
			{Name: "values", Text: "real_sum(S, λv:D. ω(v) * V(v, a(v)))"},
		},
	},
		"Write s for the weighted sum of the vectors and K for F plus the weighted sum of the V(v, "+
			"a(v)). The bound on the increments, from a(v) to y, gives V(v, y) ≤ V(v, a(v)) + C(y − "+
			"a(v)), so the budget at a common vector y gives Σ ω(v) · (C(y) − C(y − a(v))) ≤ K for "+
			"every y. For an integer k ≥ 1 average this over the points y = k² • s + h, h the sum of "+
			"the i(v) • a(v) with 1 ≤ i(v) ≤ k. Along the coordinate of v the differences C(y) − C(y − "+
			"a(v)) telescope, and so do the forward differences C(y + a(v)) − C(y); an increment of C "+
			"by a lies between −C(−a) and C(a), so the two averages differ by at most J(v) / k with "+
			"J(v) = C(a(v)) + C(−a(v)), and the average of Σ ω(v) · (C(y + a(v)) − C(y)) is at most K + "+
			"Σ ω(v) · J(v) / k. At each point subadditivity and homogeneity give Σ ω(v) · (C(y + a(v)) "+
			"− C(y)) ≥ C(W • y + s) − W · C(y), W the total weight; from (W · k² + 1) • y = k² • (W • y "+
			"+ s) + h this is at least (C(y) − C(h)) / k², and from k² • s = y − h at least C(s) − "+
			"(C(h) + C(−h)) / k² ≥ C(s) − Σ J(v) / k. So C(s) ≤ K + Σ (1 + ω(v)) · J(v) / k for every "+
			"k, which is the first part, and the second follows from C(b + s) ≤ C(b) + C(s). No "+
			"estimate place by place gives this: the argument uses the budget at every common translate."),
})}
