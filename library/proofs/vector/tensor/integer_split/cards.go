package integer_split

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/registry"
)

var ExactSplit = exactSplitThm{family.Add(registry.ProofEntry{
	Name: "ExactSplit",
	Key:  "prop_9270614a3b90337b",
	Reading: "Split an integral signal exactly on two enlarged holding " +
		"polygons with a common nominal price and an explicit overlap error",
	Deps: []registry.EntryLike{
		tensor_read.FiniteRead,
		tensor_read.FreshRead,
		number_field_places.Places,
		finite_polyhedra.PolygonPresentation,
		tensor_reveal.Reveal,
		tensor_read.ReadBaseline,
		tensor_mean_width.FlatLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀b:(num → complex). " +
			"∀a c:real. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀x:(num → complex). " +
			"∀U:set(num → real). " +
			"∀h:real. " +
			"∀A B:set(num → real). " +
			"∀g:real.",
		Hypotheses: []string{
			"split_basis(K, b, a, c)",
			"centered_labels(E, V)",
			"held_polygon(E, V, x, U)",
			"&0 ≤ h",
			"∀i:num. i ∈ E ⇒ integral_width(K, x(i), h)",
			"wall_polygon(A)",
			"wall_polygon(B)",
			"&1 ≤ g",
		},
		Conclusion: "∃L:set(num). " +
			"∃W:((num → real) → num → num → num). " +
			"∃p:(num → num). " +
			"∃y t:(num → complex). " +
			"∃N:num. " +
			"    exp(h + g) ≤ &N ∧ " +
			"    &N < exp(h + g) + &1 ∧ " +
			"    split_birth(E, " +
			"        V, " +
			"        L, " +
			"        W, " +
			"        p, " +
			"        &nf_degree(K) * log(&N) * plane_width(U ∪ A ∪ B), " +
			"        &nf_degree(K) * " +
			"        (h + g + &1) * " +
			"        half_arc(λu:(num → real). " +
			"                max(min(plane_support(A, u), plane_support(B, u)) - plane_support(U, u), &0)) + " +
			"        &2 * π * &nf_degree(K) * c * exp(-g) * sup({‖u‖_2:real | u:num → real | u ∈ B})) ∧ " +
			"    held_polygon(L, W, y, U ∪ A) ∧ " +
			"    held_polygon(L, W, t, U ∪ B) ∧ " +
			"    (∀i:num. " +
			"        i ∈ L ⇒ " +
			"        y(i) + t(i) = x(p(i)) ∧ " +
			"        integral_width(K, y(i), h + g + log(a * (&1 + c))) ∧ " +
			"        integral_width(K, t(i), h + g + log(a * (&1 + c)))) ∧ " +
			"    (∀e:num. ∀f:(num → num). " +
			"        e ∈ E ∧ (∀j:num. j < nf_degree(K) ⇒ f(j) < N) ⇒ " +
			"        ∃!i:num. " +
			"            i ∈ L ∧ " +
			"            p(i) = e ∧ " +
			"            (∀j:num. j < nf_degree(K) ⇒ nf_coordinates(K, b, y(i), j) = int_of_num(f(j)))) ∧ " +
			"    card(L) = card(E) * N ^ nf_degree(K)",
	},
		"D01 · Lemma 15.1 · Reflection/Fan/Splitting. Choose one fresh box coordinate in [0, "+
			"N) per basis element and subtract that vector from the old signal. Modulo N the "+
			"shares exhaust every decomposition, giving the read lower bound in each context. "+
			"Charge the first box as an independent diagonal and enlarge only the second alphabet. "+
			"Integrate the support overlap and bound the extra logarithmic width by 2c exp(−g)."),
})}

var FanSplit = fanSplitThm{family.Add(registry.ProofEntry{
	Name: "FanSplit",
	Key:  "prop_6428068d5cf5965d",
	Reading: "One set of walls splits every bounded signal " +
		"into angular packets with total price error at most ε",
	Deps: []registry.EntryLike{
		ExactSplit,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀b:(num → complex). " +
			"∀a c h:real. " +
			"∀k:num. " +
			"∀t:(num → real). " +
			"∀d ε Q:real.",
		Hypotheses: []string{
			"split_basis(K, b, a, c)",
			"&0 ≤ h",
			"angular_cuts(k, t)",
			"&1 ≤ d",
			"&0 < ε",
			"ε ≤ &1",
			"Q = max(&100 * &nf_degree(K) * (&1 + c) + a, (&2 + h) * &k * d / ε)",
		},
		Conclusion: "∃A:(num → set(num → real)). " +
			"    (∀i:num. " +
			"        i < k ⇒ " +
			"        wall_polygon(A(i)) ∧ " +
			"        &card(A(i)) ≤ &1 + &6 * log(&(k + 1)) ∧ " +
			"        (∀u:(num → real). u ∈ A(i) ⇒ ‖u‖_2 ≤ &2 * Q ^ 4) ∧ " +
			"        (∀r:real. " +
			"            t(i + 1) ≤ r ∧ r ≤ t(i) + &2 * π ⇒ d ≤ plane_support(A(i), polar_direction(r)))) ∧ " +
			"    (∀E:set(num). ∀V:((num → real) → num → num → num). ∀x:(num → complex). ∀U:set(num → real). " +
			"        centered_labels(E, V) ∧ " +
			"        held_polygon(E, V, x, U) ∧ " +
			"        (∀i:num. i ∈ E ⇒ integral_width(K, x(i), h)) ⇒ " +
			"        ∃L:set(num). " +
			"        ∃W:((num → real) → num → num → num). " +
			"        ∃p:(num → num). " +
			"        ∃y:(num → num → complex). " +
			"        ∃z:real. " +
			"            split_birth(E, V, L, W, p, z, ε) ∧ " +
			"            (∀i:num. " +
			"                i < k ⇒ " +
			"                held_polygon(L, W, y(i), U ∪ A(i)) ∧ " +
			"                (∀j:num. " +
			"                    j ∈ L ⇒ integral_width(K, y(i, j), h + &24 * log(&(k + 1)) * log(Q)))) ∧ " +
			"            (∀j:num. " +
			"                j ∈ L ⇒ " +
			"                x(p(j)) = " +
			"                module_sum(complex_add, complex_of_real(&0), {i:num | i < k}, λi:num. y(i, j))))",
	},
		"D02 · Corollary 15.2 · Reflection/Fan/Theorem. Cut first on the antipodal pair and then "+
			"bisect the sector counts within each semicircle. At each cut use opposite normal shifts "+
			"Q⁴ and tangent shifts ±2d. The overlap integral is at most 4d²/Q⁴. Sum the price errors "+
			"over k−1 cuts and the width increases along paths of length at most 3 log(k+1)."),
})}
