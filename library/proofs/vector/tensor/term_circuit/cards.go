package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

var GateShareFormula = gateShareFormulaThm{family.Add(registry.ProofEntry{
	Name: "GateShareFormula",
	Key:  "prop_7a26cfe83ecc4f24",
	Reading: "For a gate whose first input sector lies below the output sector and whose " +
		"second lies above it, the least share of each input is a quotient of distances " +
		"between ends of the three sectors, positive by the strict separation. The depth the " +
		"gate passes on is the lower of the two input depths plus the least share of the input " +
		"with the higher depth times the difference of the depths, and it does not depend on " +
		"the order of the inputs. At every equilibrium each share is at least the least share " +
		"of its input, and the combination of the depths at least the depth passed on.",
	Build: family.Card(Statement{
		Binders: "∀I₁ I₂ J:prod(real, real). ∀h₁ h₂:real.",
		Hypotheses: []string{
			"fst(I₁) ≤ snd(I₁)",
			"snd(I₁) < fst(J)",
			"fst(J) ≤ snd(J)",
			"snd(J) < fst(I₂)",
			"fst(I₂) ≤ snd(I₂)",
		},
		Conclusion: "gate_share(I₁, I₂, J) = (fst(I₂) - snd(J)) / (fst(I₂) - fst(I₁)) ∧ " +
			"gate_share(I₂, I₁, J) = (fst(J) - snd(I₁)) / (snd(I₂) - snd(I₁)) ∧ " +
			"gate_equilibrium_depth(I₁, I₂, J, h₁, h₂) = " +
			"COND(h₂ ≤ h₁, h₂ + gate_share(I₁, I₂, J) * (h₁ - h₂), h₁ + gate_share(I₂, I₁, J) * (h₂ - h₁)) ∧ " +
			"gate_equilibrium_depth(I₂, I₁, J, h₂, h₁) = gate_equilibrium_depth(I₁, I₂, J, h₁, h₂) ∧ " +
			"(∀s₁ s₂ s l₁ l₂:real. " +
			"    gate_equilibrium(I₁, I₂, J, s₁, s₂, s, l₁, l₂) ⇒ " +
			"    gate_share(I₁, I₂, J) ≤ l₁ ∧ " +
			"    gate_share(I₂, I₁, J) ≤ l₂ ∧ " +
			"    gate_equilibrium_depth(I₁, I₂, J, h₁, h₂) ≤ l₁ * h₁ + l₂ * h₂)",
	},
		"Between slopes s₁ < s < s₂ the two shares are determined, the first being (s₂ − s) "+
			"/ (s₂ − s₁). It decreases in s and increases in s₁ and in s₂, so its least value is "+
			"taken at the upper end of the output sector and the lower ends of the two input "+
			"sectors; the second share is treated in the same way. The depth is an affine "+
			"function of one share, so its infimum is taken at the least share of the input with "+
			"the higher depth, and the gate with its inputs exchanged has the same equilibria."),
})}

var ProbeLimitFragmentExists = probeLimitFragmentExistsThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitFragmentExists",
	Key:  "prop_dd58b9fd2c89f03e",
	Reading: "A tempered value has a fragment on every sector of positive length " +
		"within its type, got by attaching one reading that the contexts supply in " +
		"the limit: the fragment is a value of the contexts with that reading attached.",
	Deps: []registry.EntryLike{
		probe_limit.ProbeSpliceDecomposition,
		probe_limit.ProbeAngularAdditivity,
		probe_limit.ProbeLimitAngular,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitPointwiseSupplied,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeRestrictOn,
		cone_probe.ProbeAttachExtension,
		probe_lattice.ProbeOccurrenceSupplied,
		cone_probe.ProbeTapOn,
		probe_lattice.ProbeTapDefect,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I J:prod(real, real). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_tempered(U, K, ν, p, C, X, I, f)",
			"fst(J) < snd(J)",
			"sector_within(J, I)",
		},
		Conclusion: "∃P:(D → cone_probe(A)). ∃y:(D → (num → num) → num). " +
			"    probe_limit_on(U, K, ν, X, λi:D. I, P) ∧ " +
			"    probe_limit_supplied(U, K, ν, p, C, P, f) ∧ " +
			"    probe_limit_fragment(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. probe_attach(K(i), C(i), P(i), f(i)), " +
			"        X, " +
			"        I, " +
			"        J, " +
			"        probe_limit_carry(C, λi:D. λv:num. v, f), " +
			"        y)",
	},
		"Cut I into at most three pieces with J for one of them and take a real depth c at which "+
			"the value is tapped. At each index splice the taps at c on the pieces under an upper tap "+
			"whose height is at least c and tends to infinity along the ultrafilter: the splice is the "+
			"tap at c up to the order both ways, so its reading is supplied. The witness of the piece "+
			"J is tapped at c by an occurrence. The quotient of the value by the product of all the "+
			"witnesses is tapped at the upper height, hence at every real depth on a large set, and "+
			"the witness of another piece is transparent across J, the mask restricting to its floor "+
			"on that piece; the product of these is the quotient of the value by the witness of J."),
})}

var ProbeLimitFragmentTapped = probeLimitFragmentTappedThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitFragmentTapped",
	Key:  "prop_637ac1cb4773a9c7",
	Reading: "A fragment of a tempered value is tapped, on its " +
		"own sector, at every real point at which the value is tapped.",
	Deps: []registry.EntryLike{
		probe_limit.ProbeLimitAcrossExists,
		probe_limit.ProbeLimitAngular,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeRestrictOn,
		probe_lattice.ProbeTapDefect,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I J:prod(real, real). " +
			"∀f y:(D → (num → num) → num). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_tempered(U, K, ν, p, C, X, I, f)",
			"probe_limit_fragment(U, K, ν, p, C, X, I, J, f, y)",
			"a ∈ vec_plane",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I, a), f)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), J, a), y)",
	},
		"Read the tap at the point across the fragment's sector with a low real floor elsewhere. The "+
			"tap at the point supplies this mask on the value, the temperature of the point being bounded "+
			"on the fixed ambient sector. Agreement across the sector, at a height above that temperature, "+
			"supplies it on the quotient of the value by the fragment once the floor is lowered below the "+
			"floor of the agreement. The supplied arguments of a probe are closed under quotients, so the "+
			"mask is supplied on the fragment, where it has the attachment of its restriction to the "+
			"fragment's sector, which is the tap at the point up to the order both ways."),
})}

var ProbeLimitFragmentReading = probeLimitFragmentReadingThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitFragmentReading",
	Key:  "prop_c955b358b7665665",
	Reading: "Let a value tapped at a real point have a fragment on a sector, and read a " +
		"bounded probe on that sector across it, with the tap at the point elsewhere. The " +
		"reading across the sector on the value and the reading of the probe on the fragment " +
		"then supply each other once attached, and their costs in the contexts have one class.",
	Deps: []registry.EntryLike{
		ProbeLimitFragmentTapped,
		probe_limit.ProbeLimitAngular,
		probe_limit.ProbeLimitJoinSupply,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitSupplyExtension,
		probe_limit.ProbeRestrictOn,
		probe_lattice.ProbeReplaceBound,
		cone_probe.ProbeAttachExtension,
		probe_lattice.ProbeOccurrenceSupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I J:prod(real, real). " +
			"∀f y:(D → (num → num) → num). " +
			"∀a:(num → real). " +
			"∀F G:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_tempered(U, K, ν, p, C, X, I, f)",
			"probe_limit_fragment(U, K, ν, p, C, X, I, J, f, y)",
			"a ∈ vec_plane",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I, a), f)",
			"probe_limit_bounded(U, K, ν, p, X, J, F)",
			"probe_limit_across(U, K, ν, p, X, I, J, a, F, G)",
		},
		Conclusion: "probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    λi:D. probe_attach(K(i), C(i), G(i), f(i)), " +
			"    F, " +
			"    probe_limit_carry(C, λi:D. λv:num. v, y)) ∧ " +
			"probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    λi:D. probe_attach(K(i), C(i), F(i), y(i)), " +
			"    G, " +
			"    probe_limit_carry(C, λi:D. λv:num. v, f)) ∧ " +
			"ultra_equal(U, " +
			"    λi:D. probe_cost(K(i), p(i), C(i), G(i), f(i)), " +
			"    λi:D. probe_cost(K(i), p(i), C(i), F(i), y(i)))",
	},
		"The fragment is tapped at the point. Take a real height h whose tap is above F. On the quotient "+
			"of the value by the fragment the join of the tap at the point with the agreement mask at h is "+
			"supplied, and it is above G, the two being compared on the pieces of the ambient sector cut at "+
			"the ends of the fragment's sector. So G is supplied on the quotient, and the costs of G on the "+
			"value and on the fragment have one class in every sequence of extensions. On the fragment G has "+
			"the attachment of its restriction to the fragment's sector, which is F up to the order of the "+
			"limit, and replacing a probe by an equivalent one changes a cost by a defect that tends to "+
			"zero. After either attachment its reading is supplied by an occurrence, hence so is the other."),
})}

var GateTemperaturePropagation = gateTemperaturePropagationThm{family.Add(registry.ProofEntry{
	Name: "GateTemperaturePropagation",
	Key:  "prop_48573065334a98e4",
	Reading: "If the two inputs of a gate are tapped at real depths, every fragment " +
		"of their raw product on the output sector is tapped at the least value, over " +
		"the equilibria of the gate, of the combination of the two depths by the shares.",
	Deps: []registry.EntryLike{
		GateShareFormula,
		ProbeLimitFragmentTapped,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitCutRule,
		probe_limit.ProbeRestrictOn,
		probe_lattice.ProbeTapDefect,
		probe_lattice.ProbeTapCopySupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X₁ X₂ Y:(D → group_ops(num)). " +
			"∀β:(D → num → num → num). " +
			"∀I₁ I₂ J I:prod(real, real). " +
			"∀f₁ f₂ y:(D → (num → num) → num). " +
			"∀h₁ h₂:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_tempered(U, K, ν, p, C, X₁, I₁, f₁)",
			"probe_limit_tempered(U, K, ν, p, C, X₂, I₂, f₂)",
			"{i:D | gate_biadditive(X₁(i), X₂(i), Y(i), β(i))} ∈ U",
			"sector_between(I₁, J, I₂)",
			"sector_within(I₁, I)",
			"sector_within(I₂, I)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X₁(i), I₁, depth_site(h₁)), f₁)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X₂(i), I₂, depth_site(h₂)), f₂)",
			"probe_limit_fragment(U, K, ν, p, C, Y, I, J, λi:D. λx:(num → num). β(i, f₁(i, x), f₂(i, x)), y)",
		},
		Conclusion: "probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    λi:D. probe_tap(K(i), Y(i), J, depth_site(gate_equilibrium_depth(I₁, I₂, J, h₁, h₂))), " +
			"    y)",
	},
		"Name the inputs so that the first has the lower depth and take the affine function of "+
			"the slope that has the two depths at the ends of the two input sectors farthest in the "+
			"direction from the first to the second. It does not decrease in that direction, so it "+
			"is at most each depth on that input's sector, and at a slope of the output sector it "+
			"is the combination of the depths at an equilibrium, at least the least such value. It "+
			"is the temperature of a point: both inputs are tapped there, the raw product is "+
			"computed at that site and tapped there on the ambient sector, a fragment inherits the "+
			"tap, and on the output sector the tap at the point is above the tap at the least value."),
})}

var GateTransparentInput = gateTransparentInputThm{family.Add(registry.ProofEntry{
	Name: "GateTransparentInput",
	Key:  "prop_9be4f24f7fe89c5f",
	Reading: "If one input of a gate is tapped at every real depth and the other is tempered, " +
		"the raw product agrees with the identity across the output sector: it is transparent there.",
	Deps: []registry.EntryLike{
		GateShareFormula,
		probe_limit.ProbeLimitAcrossExists,
		probe_limit.ProbeLimitAngular,
		probe_limit.ProbeLimitOrderSupply,
		probe_lattice.ProbeTapDefect,
		probe_lattice.ProbeTapCopySupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X₁ X₂ Y:(D → group_ops(num)). " +
			"∀β:(D → num → num → num). " +
			"∀I₁ I₂ J I:prod(real, real). " +
			"∀f₁ f₂:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_tempered(U, K, ν, p, C, X₁, I₁, f₁)",
			"probe_limit_tempered(U, K, ν, p, C, X₂, I₂, f₂)",
			"{i:D | " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    gate_biadditive(X₁(i), X₂(i), Y(i), β(i))} ∈ " +
				"U",
			"sector_between(I₁, J, I₂)",
			"sector_within(I₁, I)",
			"sector_within(I₂, I)",
			"(∀h:real. " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X₁(i), I₁, depth_site(h)), f₁)) ∨ " +
				"(∀h:real. " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X₂(i), I₂, depth_site(h)), f₂))",
		},
		Conclusion: "probe_limit_agree_across(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    Y, " +
			"    I, " +
			"    J, " +
			"    λi:D. λx:(num → num). β(i, f₁(i, x), f₂(i, x)), " +
			"    λi:D. λx:(num → num). Y(i).one)",
	},
		"Fix a depth at which the other input is tapped. The least share of the transparent "+
			"input is positive, so the least value over the equilibria of the combination of the "+
			"two depths exceeds any prescribed height once the depth of the transparent input is "+
			"taken large. The point whose temperature interpolates the two depths is then at "+
			"least that height across the output sector and bounded below on the ambient sector, "+
			"both inputs are tapped at it, and the tap of the raw product at it is above the "+
			"mask of that height across the output sector with a low real floor elsewhere."),
})}

var TermRealizationsAgree = termRealizationsAgreeThm{family.Add(registry.ProofEntry{
	Name: "TermRealizationsAgree",
	Key:  "prop_9813348b2ec3c80d",
	Reading: "Two realizations of one formed term in the same contexts, on the " +
		"same inputs, give the term values that are congruent at every real depth.",
	Deps: []registry.EntryLike{
		GateTransparentInput,
		ProbeLimitFragmentTapped,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeRestrictOn,
		probe_lattice.ProbeConstantSupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:gate_term(D). " +
			"∀r₁ r₂:(gate_term(D) → D → (num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_formed(U, Z, S, N, t)",
			"term_realized(U, K, ν, p, C, Z, S, l, r₁, t)",
			"term_realized(U, K, ν, p, C, Z, S, l, r₂, t)",
		},
		Conclusion: "probe_limit_congruent(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    term_group(Z, t), " +
			"    term_sector(S, t), " +
			"    r₁(t), " +
			"    r₂(t), " +
			"    h)",
	},
		"Induct on the term. At an input the two values are the input. A homomorphism carries a "+
			"tap on a quotient to the tap on the quotient of the images, and a tap on a larger "+
			"sector has the same attachment at a value of the smaller type; a sum uses that the "+
			"tapped arguments are closed under products. At a gate write the quotient of the two raw "+
			"products as the product of the gate at the quotient of the first values and one second "+
			"value with the gate at the other first value and the quotient of the second values: "+
			"each factor has a transparent input, so the raw products agree across the output "+
			"sector, and each fragment agrees with its raw product there. The quotient of the two "+
			"fragments has the type of the output sector, where agreement across is agreement."),
})}

var TermRealizationTapped = termRealizationTappedThm{family.Add(registry.ProofEntry{
	Name: "TermRealizationTapped",
	Key:  "prop_1e1204213ae7ae34",
	Reading: "A realization of a formed term gives the term a tempered value of its " +
		"group and sector, tapped at every real depth at which all the inputs are tapped.",
	Deps: []registry.EntryLike{
		GateShareFormula,
		GateTemperaturePropagation,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeRestrictOn,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:gate_term(D). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_formed(U, Z, S, N, t)",
			"term_realized(U, K, ν, p, C, Z, S, l, r, t)",
			"∀m:num. " +
				"    m ∈ N ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), Z(m, i), S(m), depth_site(a)), " +
				"        l(m))",
		},
		Conclusion: "probe_limit_tempered(U, K, ν, p, C, term_group(Z, t), term_sector(S, t), r(t)) ∧ " +
			"probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    λi:D. probe_tap(K(i), term_group(Z, t, i), term_sector(S, t), depth_site(a)), " +
			"    r(t))",
	},
		"Induct on the term. An input is tapped at a by hypothesis. The image of a value under a "+
			"homomorphism is computed at the site of its tap, and a tap on a larger sector has the same "+
			"attachment at a value of the smaller type; the product of two values tapped at a is tapped "+
			"at a. At a gate both inputs are tapped at a, so every fragment of the raw product is "+
			"tapped at the least value, over the equilibria, of the combination of a with a, which is a."),
})}

var TermStandardEvaluation = termStandardEvaluationThm{family.Add(registry.ProofEntry{
	Name: "TermStandardEvaluation",
	Key:  "prop_989f350cde04895c",
	Reading: "Finitely many formed terms on tempered inputs are realized together after a chain " +
		"of attachments, each a reading that the contexts reached before it supply in the limit.",
	Deps: []registry.EntryLike{
		ProbeLimitFragmentExists,
		ProbeLimitFragmentTapped,
		GateTemperaturePropagation,
		probe_limit.ProbeLimitSupplyExtension,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitPullReading,
		cone_probe.ProbeAttachExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀m:num. m ∈ N ⇒ probe_limit_tempered(U, K, ν, p, C, Z(m), S(m), l(m))",
			"∀j:num. j < k ⇒ term_formed(U, Z, S, N, t(j))",
		},
		Conclusion: "∃P:(D → num → cone_probe(A)). " +
			"∃g:(D → num → (num → num) → num). " +
			"∃n:num. " +
			"∃r:(gate_term(D) → D → (num → num) → num). " +
			"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ " +
			"    (∀j:num. " +
			"        j < k ⇒ " +
			"        term_realized(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
			"            Z, " +
			"            S, " +
			"            λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
			"            r, " +
			"            t(j)))",
	},
		"The terms use finitely many inputs; take one real depth at which all of them are "+
			"tapped. Go through the gates of the terms, each once, inputs before outputs. The values "+
			"of maps and sums are computed from values already present, and are tapped at the same "+
			"depth. At a gate the raw product of two values tapped at that depth is tapped there, "+
			"and one supplied attachment gives a fragment of it on the output sector, again tapped "+
			"there. Supply and realizations persist in the extensions the later attachments make."),
})}

var TermSupplyPresent = termSupplyPresentThm{family.Add(registry.ProofEntry{
	Name: "TermSupplyPresent",
	Key:  "prop_33f173025a5b5a0b",
	Reading: "A reading of a formed term by a bounded probe is supplied as soon as the " +
		"ordinary reading is supplied on one realization of the term in the contexts themselves.",
	Deps: []registry.EntryLike{
		TermRealizationsAgree,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitSupplyExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:gate_term(D). " +
			"∀F:(D → cone_probe(A)). " +
			"∀r:(gate_term(D) → D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_formed(U, Z, S, N, t)",
			"probe_limit_bounded(U, K, ν, p, term_group(Z, t), term_sector(S, t), F)",
			"term_realized(U, K, ν, p, C, Z, S, l, r, t)",
			"probe_limit_supplied(U, K, ν, p, C, F, r(t))",
		},
		Conclusion: "term_supplied(U, K, ν, p, C, Z, S, l, t, F)",
	},
		"In a sequence of extensions with another realization, the given one read in the "+
			"extensions is a realization too, and the reading on it is still supplied. The two values "+
			"are congruent at a real depth whose tap is above the probe, so the probe is supplied on "+
			"their quotient, and the supplied arguments of a probe are closed under products."),
})}

var TermSupplyEvaluated = termSupplyEvaluatedThm{family.Add(registry.ProofEntry{
	Name: "TermSupplyEvaluated",
	Key:  "prop_912ec6aca70789b1",
	Reading: "A reading of a formed term by a bounded probe is supplied as soon as the " +
		"ordinary reading is supplied on one realization reached by a chain of supplied attachments.",
	Deps: []registry.EntryLike{
		TermSupplyPresent,
		probe_limit.ProbeLimitCutRule,
		probe_limit.ProbeLimitSupplyExtension,
		cone_probe.ProbeAttachExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:gate_term(D). " +
			"∀F:(D → cone_probe(A)). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_formed(U, Z, S, N, t)",
			"probe_limit_bounded(U, K, ν, p, term_group(Z, t), term_sector(S, t), F)",
			"probe_limit_evaluation(U, K, ν, p, C, P, g, n)",
			"term_realized(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
				"    Z, " +
				"    S, " +
				"    λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
				"    r, " +
				"    t)",
			"probe_limit_supplied(U, K, ν, p, λi:D. probe_chain(K(i), C(i), P(i), g(i), n), F, r(t))",
		},
		Conclusion: "term_supplied(U, K, ν, p, C, Z, S, l, t, F)",
	},
		"Start in a sequence of extensions holding an arbitrary realization and repeat the "+
			"chain there with fresh seeds. Each of its steps is still supplied, its contexts "+
			"extending those of the chain, and so is the reading on the realization the chain "+
			"reaches. That realization and the arbitrary one are both present, so the reading "+
			"on the arbitrary one is supplied after the chain; its value was present before "+
			"the chain, and the cut rule removes the steps of the chain one at a time."),
})}

var TermGateBiadditive = termGateBiadditiveThm{family.Add(registry.ProofEntry{
	Name: "TermGateBiadditive",
	Key:  "prop_f4432911d5a22a7a",
	Reading: "A gate is additive in each input on realized values, up to agreement: in one " +
		"realization, the value of the gate at a sum of two terms in one input is congruent at " +
		"every real depth to the product of the values of the gate at the two terms.",
	Deps: []registry.EntryLike{
		ProbeLimitFragmentTapped,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitAngular,
		probe_limit.ProbeRestrictOn,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t u₁ u₂:gate_term(D). " +
			"∀β:(D → num → num → num). " +
			"∀Y:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀r:(gate_term(D) → D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
		},
		Conclusion: "(term_formed(U, Z, S, N, term_gate(β, Y, J, t, term_sum(u₁, u₂))) ∧ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_gate(β, Y, J, t, term_sum(u₁, u₂))) ∧ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_gate(β, Y, J, t, u₁)) ∧ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_gate(β, Y, J, t, u₂)) ⇒ " +
			"    (∀h:real. " +
			"        probe_limit_congruent(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            C, " +
			"            Y, " +
			"            J, " +
			"            r(term_gate(β, Y, J, t, term_sum(u₁, u₂))), " +
			"            λi:D. λx:(num → num). " +
			"                Y(i).mul(r(term_gate(β, Y, J, t, u₁), i, x), " +
			"                    r(term_gate(β, Y, J, t, u₂), i, x)), " +
			"            h))) ∧ " +
			"(term_formed(U, Z, S, N, term_gate(β, Y, J, term_sum(u₁, u₂), t)) ∧ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_gate(β, Y, J, term_sum(u₁, u₂), t)) ∧ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_gate(β, Y, J, u₁, t)) ∧ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_gate(β, Y, J, u₂, t)) ⇒ " +
			"    (∀h:real. " +
			"        probe_limit_congruent(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            C, " +
			"            Y, " +
			"            J, " +
			"            r(term_gate(β, Y, J, term_sum(u₁, u₂), t)), " +
			"            λi:D. λx:(num → num). " +
			"                Y(i).mul(r(term_gate(β, Y, J, u₁, t), i, x), " +
			"                    r(term_gate(β, Y, J, u₂, t), i, x)), " +
			"            h)))",
	},
		"The realized value of the sum is the product of the two values, and the map is biadditive, "+
			"so the raw product at the sum is the product of the two raw products at every assignment. A "+
			"product of fragments is a fragment of the product: it is tempered of the type of the output "+
			"sector, and the quotients of the raw products by their fragments are transparent across "+
			"that sector, as is their product. Two fragments of one value on one sector have a quotient "+
			"that is transparent across it and has its type, so they are congruent at every real depth."),
})}

var TermAttachmentRule = termAttachmentRuleThm{family.Add(registry.ProofEntry{
	Name: "TermAttachmentRule",
	Key:  "prop_9cbc662afabeb118",
	Reading: "The joint cost of a list of term readings is at least zero as a class " +
		"and is zero when the contexts supply every reading of the list. After any chain " +
		"of supplied attachments that realizes the terms, the joint cost of the ordinary " +
		"readings on the realized values has the class of the joint cost of the list, " +
		"and the contexts with those readings attached supply every reading of the list.",
	Deps: []registry.EntryLike{
		TermStandardEvaluation,
		TermSupplyPresent,
		TermSupplyEvaluated,
		probe_limit.ProbeLimitSupplyExtension,
		probe_lattice.ProbeListCostOrder,
		probe_lattice.ProbeOccurrenceSupplied,
		cone_probe.ProbeAttachExtension,
		cone_reindex.ConeValueReindex,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, k)",
		},
		Conclusion: "ultra_below(U, λi:D. &0, term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k)) ∧ " +
			"((∀j:num. j < k ⇒ term_supplied(U, K, ν, p, C, Z, S, l, t(j), λi:D. F(i, j))) ⇒ " +
			"    ultra_equal(U, term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k), λi:D. &0)) ∧ " +
			"(∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ " +
			"    (∀j:num. " +
			"        j < k ⇒ " +
			"        term_realized(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
			"            Z, " +
			"            S, " +
			"            λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
			"            r, " +
			"            t(j))) ⇒ " +
			"    ultra_equal(U, " +
			"        λi:D. " +
			"            probe_list_cost(K(i), " +
			"                p(i), " +
			"                probe_chain(K(i), C(i), P(i), g(i), n), " +
			"                F(i), " +
			"                λq:num. r(t(q), i), " +
			"                k), " +
			"        term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k)) ∧ " +
			"    (∀j:num. " +
			"        j < k ⇒ " +
			"        term_supplied(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λi:D. " +
			"                probe_list_attach(K(i), " +
			"                    probe_chain(K(i), C(i), P(i), g(i), n), " +
			"                    F(i), " +
			"                    λq:num. r(t(q), i), " +
			"                    k), " +
			"            Z, " +
			"            S, " +
			"            λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
			"            t(j), " +
			"            λi:D. F(i, j))))",
	},
		"A chain realizing the terms exists. After it and the readings on its realized values, "+
			"each of those readings occurs, so each term reading is supplied on a realization that is "+
			"present. Given two such procedures, run one after the other with disjoint fresh seeds, in "+
			"both orders: the second one costs nothing, its supplied steps persisting and its readings "+
			"being supplied on realizations that are present, and the two orders reach one context up "+
			"to a renumbering of variables and legs with the same seed values subtracted. So the two "+
			"costs have one class, that of the cost chosen. Each ordinary cost is at least zero, and "+
			"where the list is supplied every reading on a realized value costs nothing in the limit."),
})}

var TermProcedureCost = termProcedureCostThm{family.Add(registry.ProofEntry{
	Name: "TermProcedureCost",
	Key:  "prop_1546fb34ad5992c0",
	Reading: "Attach the readings of a list of term readings in any order along a " +
		"chain, each on a realization of its term that is present when it is attached, " +
		"with readings that the contexts reached supply in the limit inserted at any " +
		"stage. The cost of the whole chain has the class of the joint cost of the list.",
	Deps: []registry.EntryLike{
		TermAttachmentRule,
		TermSupplyPresent,
		probe_limit.ProbeLimitSupplyExtension,
		cone_probe.ProbeAttachExtension,
		probe_lattice.ProbeOccurrenceSupplied,
		cone_reindex.ConeValueReindex,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀τ:(num → num). " +
			"∀r:(num → gate_term(D) → D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, k)",
			"probe_limit_chain(U, K, ν, C, P, g, n)",
			"injective_on({j:num | j < k}, τ)",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    τ(j) < n ∧ " +
				"    term_realized(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        λi:D. probe_chain(K(i), C(i), P(i), g(i), τ(j)), " +
				"        Z, " +
				"        S, " +
				"        λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
				"        r(j), " +
				"        t(j)) ∧ " +
				"    {i:D | P(i, τ(j)) = F(i, j) ∧ g(i, τ(j)) = r(j, t(j), i)} ∈ U",
			"∀s:num. " +
				"    s < n ∧ (∀j:num. j < k ⇒ s ≠ τ(j)) ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        λi:D. probe_chain(K(i), C(i), P(i), g(i), s), " +
				"        λi:D. P(i, s), " +
				"        λi:D. g(i, s))",
		},
		Conclusion: "ultra_equal(U, " +
			"    λi:D. probe_chain_cost(K(i), p(i), C(i), P(i), g(i), n), " +
			"    term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k))",
	},
		"The chain supplies the list: each reading is attached on a realization that is present, and "+
			"supply on one realization present is supply of the term reading. Compare with a chain that "+
			"first realizes all the terms by supplied attachments and then attaches the readings. Run "+
			"the two one after the other with disjoint fresh seeds, in both orders: the second procedure "+
			"costs nothing in either order, its supplied steps persisting in extensions and its readings "+
			"being supplied by the first. The two orders reach one context up to a renumbering of "+
			"variables and legs and subtract the same seed values, so the two costs have one class."),
})}

var TermPathContinuity = termPathContinuityThm{family.Add(registry.ProofEntry{
	Name: "TermPathContinuity",
	Key:  "prop_65a292bbfa9bc124",
	Reading: "Let two families of inputs be tapped at a real depth a and be " +
		"congruent, input by input, at the depth a + b with b at least zero. Realizations " +
		"of a formed term on the two families are then congruent at a plus the path " +
		"factor of the term times b, and the path factor is positive and at most one.",
	Deps: []registry.EntryLike{
		GateShareFormula,
		GateTemperaturePropagation,
		TermRealizationTapped,
		ProbeLimitFragmentTapped,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitPullReading,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l₁ l₂:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:gate_term(D). " +
			"∀r₁ r₂:(gate_term(D) → D → (num → num) → num). " +
			"∀a b:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_formed(U, Z, S, N, t)",
			"&0 ≤ b",
			"∀m:num. " +
				"    m ∈ N ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), Z(m, i), S(m), depth_site(a)), " +
				"        l₁(m)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        λi:D. probe_tap(K(i), Z(m, i), S(m), depth_site(a)), " +
				"        l₂(m)) ∧ " +
				"    probe_limit_congruent(U, K, ν, p, C, Z(m), S(m), l₁(m), l₂(m), a + b)",
			"term_realized(U, K, ν, p, C, Z, S, l₁, r₁, t)",
			"term_realized(U, K, ν, p, C, Z, S, l₂, r₂, t)",
		},
		Conclusion: "probe_limit_congruent(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    term_group(Z, t), " +
			"    term_sector(S, t), " +
			"    r₁(t), " +
			"    r₂(t), " +
			"    a + term_path_factor(S, t) * b) ∧ " +
			"&0 < term_path_factor(S, t) ∧ " +
			"term_path_factor(S, t) ≤ &1",
	},
		"Every value a realization assigns is tapped at a. Induct on the term: maps and sums "+
			"keep a common depth of congruence, a lower tap being below a higher one. At a gate "+
			"change the two inputs in turn. The gate at a quotient tapped at a plus a multiple "+
			"c·b and a value tapped at a has a raw product whose tap at the interpolating point "+
			"is above the mask, across the output sector, of height a plus the least share of "+
			"the changed input times c·b; so the raw products are congruent across the output "+
			"sector at the lesser of the two heights, and so are their fragments, which have the "+
			"type of that sector. The shares of a gate are positive and at most one."),
})}

var TermPerturbation = termPerturbationThm{family.Add(registry.ProofEntry{
	Name: "TermPerturbation",
	Key:  "prop_9e13906377c189c7",
	Reading: "Let a chain of attachments on the contexts cost, wherever it is " +
		"repeated over a sequence of extensions, an amount in one interval of width " +
		"δ of the ordered space. Then over every sequence of extensions, making the " +
		"chain changes the joint cost of any list of term readings there by at most δ.",
	Deps: []registry.EntryLike{
		TermAttachmentRule,
		TermProcedureCost,
		probe_limit.ProbeLimitSupplyExtension,
		cone_context.ConeExtensionCompose,
		cone_reindex.ConeValueReindex,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀lo:(D → real). " +
			"∀δ:real. " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_chain(U, K, ν, C, P, g, n)",
			"probe_limit_chain_within(U, K, ν, p, C, P, g, n, lo, δ)",
			"probe_limit_extension(U, K, ν, C, E, u)",
			"term_list_on(U, K, ν, p, E, Z, S, l, N, t, F, k)",
		},
		Conclusion: "ultra_below(U, " +
			"    λi:D. " +
			"        |term_list_cost(U, " +
			"                K, " +
			"                ν, " +
			"                p, " +
			"                λq:D. " +
			"                    probe_chain(K(q), " +
			"                        E(q), " +
			"                        P(q), " +
			"                        probe_chain_carry(K(q), C(q), E(q), u(q), P(q), g(q)), " +
			"                        n), " +
			"                Z, " +
			"                S, " +
			"                λm:num. probe_limit_carry(E, λq:D. λv:num. v, l(m)), " +
			"                t, " +
			"                F, " +
			"                k, " +
			"                i) - " +
			"            term_list_cost(U, K, ν, p, E, Z, S, l, t, F, k, i)|, " +
			"    λi:D. δ)",
	},
		"Fix a procedure attaching the list over the extensions and perform it and the chain "+
			"in the two orders. The contexts reached agree up to a renumbering of variables and "+
			"legs and the seed values subtracted agree. The procedure after the chain is a "+
			"procedure for the list over the contexts the chain reaches, and the chain after the "+
			"procedure is the chain repeated over an extension. So the difference of the two "+
			"joint costs is the difference of two costs of the chain, both in the interval."),
})}

var TermReindex = termReindexThm{family.Add(registry.ProofEntry{
	Name: "TermReindex",
	Key:  "prop_9527e4a09d06258c",
	Reading: "A triangular change of variables of the contexts, applied to " +
		"the inputs as well, keeps a list of term readings well formed, keeps " +
		"its joint cost as a class and keeps the supply of each of its readings.",
	Deps: []registry.EntryLike{
		TermAttachmentRule,
		cone_reindex.ConeValueReindex,
		probe_limit.ProbeLimitSupplyExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀σ:(D → (num → num) → num → num). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | " +
				"    (∀v:num. " +
				"        v < E(i).arity ⇒ " +
				"        finite(E(i).alphabet(v)) ∧ " +
				"        E(i).alphabet(v) ≠ ∅ ∧ " +
				"        fst(E(i).sector(v)) < snd(E(i).sector(v))) ∧ " +
				"    cone_triangular(C(i), E(i), σ(i)) ∧ " +
				"    E(i).legs = C(i).legs ∧ " +
				"    (∀j:num. j < C(i).legs ⇒ E(i).site(j) = C(i).site(j)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(E(i)) ⇒ E(i).body(x) = C(i).body(σ(i, x)))} ∈ " +
				"U",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, k)",
		},
		Conclusion: "term_list_on(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    E, " +
			"    Z, " +
			"    S, " +
			"    λm:num. λi:D. λx:(num → num). l(m, i, σ(i, x)), " +
			"    N, " +
			"    t, " +
			"    F, " +
			"    k) ∧ " +
			"ultra_equal(U, " +
			"    term_list_cost(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        E, " +
			"        Z, " +
			"        S, " +
			"        λm:num. λi:D. λx:(num → num). l(m, i, σ(i, x)), " +
			"        t, " +
			"        F, " +
			"        k), " +
			"    term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k)) ∧ " +
			"(∀j:num. " +
			"    j < k ⇒ " +
			"    (term_supplied(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            E, " +
			"            Z, " +
			"            S, " +
			"            λm:num. λi:D. λx:(num → num). l(m, i, σ(i, x)), " +
			"            t(j), " +
			"            λi:D. F(i, j)) ⇔ " +
			"        term_supplied(U, K, ν, p, C, Z, S, l, t(j), λi:D. F(i, j))))",
	},
		"A triangular change and its inverse extend by the identity on the further variables "+
			"of an extension, and reading the body along the change keeps the cone value; so the "+
			"cost of an ordinary reading in an extension of the new contexts is its cost in the "+
			"corresponding extension of the old ones, the values read along the change. Ordinary "+
			"supply, temperedness, fragments and realizations are therefore carried both ways, and "+
			"a procedure attaching the list is carried to one with the same costs at every index."),
})}

var TermTranslation = termTranslationThm{family.Add(registry.ProofEntry{
	Name: "TermTranslation",
	Key:  "prop_352996af2ad10457",
	Reading: "Translating the contexts and the probes of a list of term readings " +
		"by one real vector keeps the list well formed, keeps its joint cost as a " +
		"class and the supply of each reading. The value with readings changes by " +
		"the amount the translation adds to the cone value of the contexts alone.",
	Deps: []registry.EntryLike{
		TermAttachmentRule,
		cone_translation.ConeValueTranslation,
		probe_limit.ProbeTranslateDefect,
		probe_limit.ProbeLimitSupplyExtension,
		probe_lattice.ProbeLengthTranslation,
		cone_probe.ProbeTranslateOn,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀w:(num → real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"w ∈ vec_plane",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, k)",
		},
		Conclusion: "term_list_on(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    λi:D. cone_translate(C(i), w), " +
			"    Z, " +
			"    S, " +
			"    l, " +
			"    N, " +
			"    t, " +
			"    λi:D. λj:num. probe_translate(F(i, j), w), " +
			"    k) ∧ " +
			"ultra_equal(U, " +
			"    term_list_cost(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. cone_translate(C(i), w), " +
			"        Z, " +
			"        S, " +
			"        l, " +
			"        t, " +
			"        λi:D. λj:num. probe_translate(F(i, j), w), " +
			"        k), " +
			"    term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k)) ∧ " +
			"(∀j:num. " +
			"    j < k ⇒ " +
			"    (term_supplied(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λi:D. cone_translate(C(i), w), " +
			"            Z, " +
			"            S, " +
			"            l, " +
			"            t(j), " +
			"            λi:D. probe_translate(F(i, j), w)) ⇔ " +
			"        term_supplied(U, K, ν, p, C, Z, S, l, t(j), λi:D. F(i, j)))) ∧ " +
			"ultra_equal(U, " +
			"    term_list_value(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. cone_translate(C(i), w), " +
			"        Z, " +
			"        S, " +
			"        l, " +
			"        t, " +
			"        λi:D. λj:num. probe_translate(F(i, j), w), " +
			"        k), " +
			"    λi:D. " +
			"        term_list_value(U, K, ν, p, C, Z, S, l, t, F, k, i) + " +
			"        Σ_{v<C(i).arity} log(&card(C(i).alphabet(v))) * sector_width(C(i).sector(v), {w}))",
	},
		"A common translation of a context and a probe keeps the cost of a reading in every extension: "+
			"the fresh seeds add to the translated value exactly what the translation adds to the seed "+
			"value. The temperature of a fixed vector is bounded on each fixed sector, so a tap at a real "+
			"depth translated lies between two taps at real depths: tempered values stay tempered, bounded "+
			"probes stay bounded, and a mask of agreement translated is above the mask of a lower height and "+
			"floor. The translation by the opposite vector gives the converse. Carry a procedure attaching "+
			"the list; the value with readings then differs by the translation law of the base contexts."),
})}

var TermValueConvex = termValueConvexThm{family.Add(registry.ProofEntry{
	Name: "TermValueConvex",
	Key:  "prop_c89bdd95162b2eff",
	Reading: "The value with readings of a list of term readings is jointly convex in the " +
		"sites of the legs of the contexts and the vectors by which the probes of the readings " +
		"are translated, all other data fixed: the inequality holds between two configurations " +
		"and a point of the segment joining them, where the list is well formed at the three.",
	Deps: []registry.EntryLike{
		TermStandardEvaluation,
		TermAttachmentRule,
		cone_translation.ConeValueConvex,
		cone_translation.ConeValueTranslation,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀y z:(D → num → num → real). " +
			"∀v w:(D → num → num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"&0 ≤ a",
			"a ≤ &1",
			"probe_limit_context(U, K, ν, λi:D. cone_place(C(i), y(i)))",
			"term_list_on(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    λi:D. cone_place(C(i), y(i)), " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    N, " +
				"    t, " +
				"    λi:D. λj:num. probe_translate(F(i, j), v(i, j)), " +
				"    k)",
			"probe_limit_context(U, K, ν, λi:D. cone_place(C(i), z(i)))",
			"term_list_on(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    λi:D. cone_place(C(i), z(i)), " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    N, " +
				"    t, " +
				"    λi:D. λj:num. probe_translate(F(i, j), w(i, j)), " +
				"    k)",
			"probe_limit_context(U, " +
				"    K, " +
				"    ν, " +
				"    λi:D. cone_place(C(i), λj:num. λq:num. (&1 - a) * y(i, j, q) + a * z(i, j, q)))",
			"term_list_on(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    λi:D. cone_place(C(i), λj:num. λq:num. (&1 - a) * y(i, j, q) + a * z(i, j, q)), " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    N, " +
				"    t, " +
				"    λi:D. λj:num. probe_translate(F(i, j), λq:num. (&1 - a) * v(i, j, q) + a * w(i, j, q)), " +
				"    k)",
		},
		Conclusion: "ultra_below(U, " +
			"    term_list_value(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. cone_place(C(i), λj:num. λq:num. (&1 - a) * y(i, j, q) + a * z(i, j, q)), " +
			"        Z, " +
			"        S, " +
			"        l, " +
			"        t, " +
			"        λi:D. λj:num. probe_translate(F(i, j), λq:num. (&1 - a) * v(i, j, q) + a * w(i, j, q)), " +
			"        k), " +
			"    λi:D. " +
			"        (&1 - a) * " +
			"        term_list_value(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λq:D. cone_place(C(q), y(q)), " +
			"            Z, " +
			"            S, " +
			"            l, " +
			"            t, " +
			"            λq:D. λj:num. probe_translate(F(q, j), v(q, j)), " +
			"            k, " +
			"            i) + " +
			"        a * " +
			"        term_list_value(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λq:D. cone_place(C(q), z(q)), " +
			"            Z, " +
			"            S, " +
			"            l, " +
			"            t, " +
			"            λq:D. λj:num. probe_translate(F(q, j), w(q, j)), " +
			"            k, " +
			"            i))",
	},
		"Take one real depth at which every input is tapped at the three configurations and "+
			"make the same chain of supplied attachments at each of them, with the same cuts "+
			"and upper taps: the values it realizes do not depend on the configuration, and it "+
			"is supplied at each. Attach the readings. At each index the three contexts reached "+
			"are one context with its legs placed at three families of sites, the third the "+
			"convex combination of the other two, the legs of the chain held fixed, so the cone "+
			"values satisfy the convexity inequality. The seed values of the chain are the same "+
			"at the three, and the seed value of a translated probe is affine in the vector."),
})}

var LiteralAngularCut = literalAngularCutThm{family.Add(registry.ProofEntry{
	Name: "LiteralAngularCut",
	Key:  "prop_a07b3c4fdc6d37a2",
	Reading: "Let a literal value with k coordinates and log size at most G, tapped at a real " +
		"depth a, have a type that is cut into two sectors. A chain of attachments gives a literal " +
		"value of the type of one of the two, tapped at a and of log size at most G + L, whose image " +
		"under every additive map to a finite abelian group is congruent across that sector, at a " +
		"prescribed height H, to the image of the given value. Wherever it is made the chain costs " +
		"between zero and twice the angular mass of an ambient sector times k (H − a) L exp(−L).",
	Deps: []registry.EntryLike{
		ProbeLimitFragmentExists,
		ProbeLimitFragmentTapped,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitCutRule,
		probe_limit.ProbeMaskFormulas,
		probe_limit.ProbeMaskTapped,
		probe_lattice.ProbeCostNonneg,
		cone_tap_bound.ConeTapBound,
		cone_tap.ConeTapMonotone,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀k:num. " +
			"∀G a H L:real. " +
			"∀I B J Q:prod(real, real). " +
			"∀v:(D → (num → num) → num → int).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"0 < k",
			"&0 ≤ G",
			"sector_within(B, I)",
			"fst(J) < snd(J)",
			"fst(Q) < snd(Q)",
			"(fst(J) = fst(B) ∧ snd(J) = fst(Q) ∧ snd(Q) = snd(B)) ∨ " +
				"(fst(Q) = fst(B) ∧ snd(Q) = fst(J) ∧ snd(J) = snd(B))",
			"literal_sized(U, C, k, v, G)",
			"literal_tapped(U, K, ν, p, C, k, B, v, a)",
			"a ≤ H",
			"&2 ≤ L",
		},
		Conclusion: "∃P:(D → num → cone_probe(A)). " +
			"∃g:(D → num → (num → num) → num). " +
			"∃n:num. " +
			"∃y:(D → (num → num) → num → int). " +
			"    probe_limit_chain(U, K, ν, C, P, g, n) ∧ " +
			"    literal_sized(U, λi:D. probe_chain(K(i), C(i), P(i), g(i), n), k, y, G + L) ∧ " +
			"    literal_tapped(U, K, ν, p, λi:D. probe_chain(K(i), C(i), P(i), g(i), n), k, J, y, a) ∧ " +
			"    (∀X:(D → group_ops(num)). ∀φ:(D → (num → int) → num). " +
			"        {i:D | literal_additive(k, X(i), φ(i))} ∈ U ⇒ " +
			"        probe_limit_congruent_across(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
			"            X, " +
			"            B, " +
			"            J, " +
			"            literal_image(φ, literal_carry(C, λi:D. λq:num. q, v)), " +
			"            literal_image(φ, y), " +
			"            H)) ∧ " +
			"    probe_limit_chain_within(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        C, " +
			"        P, " +
			"        g, " +
			"        n, " +
			"        λi:D. &0, " +
			"        &2 * sector_width(I, {depth_site(&1)}) * &k * (H - a) * L * exp(-L))",
	},
		"Fix an odd integer M between exp(G + L) and twice that and reduce modulo M. Attach the "+
			"splice of floor taps that gives fragments of the residue on the two sectors, under an "+
			"upper tap tending to infinity, and let y be the centred lift of the fragment on J. Tap "+
			"the other fragment at a point whose temperature is H at the cut and has a slope across it "+
			"tending to infinity: its defect over the floor tends to zero, so the residue of the "+
			"difference is tapped at that point and its centred lift is computed there. The remaining "+
			"carry has coordinates in {−M, 0, M}, each nonzero with probability at most exp(−L) for "+
			"the uniform law on the fresh variables, so its entropy is at most 2 k L exp(−L) and "+
			"tapping it at H over the floor costs at most that times (H − a) times the angular mass. "+
			"An additive image of the lift is computed at the point and at the floor and of the carry "+
			"at H, which together are above the mask of height H across J; no attachment reads the map."),
})}

var LiteralShadows = literalShadowsThm{family.Add(registry.ProofEntry{
	Name: "LiteralShadows",
	Key:  "prop_3933437cb9221559",
	Reading: "For literal terms with all sectors in I, on literal inputs of given log sizes " +
		"tapped at a real depth a, a chain of attachments gives for each term a literal value " +
		"of its type, tapped at a and of log size at most the syntactic size of the term, that " +
		"is a shadow of the term at the precision h in every sequence of finite quotients of " +
		"the ring. Wherever it is made the chain costs between zero and four times the angular " +
		"mass of I times the rank times (h − a) over a lower bound of the path factors times " +
		"the sum, over the gates, of the slack times the exponential of its negative.",
	Deps: []registry.EntryLike{
		LiteralAngularCut,
		TermPathContinuity,
		TermSupplyEvaluated,
		GateTemperaturePropagation,
		ProbeLimitFragmentReading,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀γ:(num → num → num → int). " +
			"∀d:num. " +
			"∀c:real. " +
			"∀S:(num → prod(real, real)). " +
			"∀N:set(num). " +
			"∀v:(num → D → (num → num) → num → int). " +
			"∀G:(num → real). " +
			"∀I:prod(real, real). " +
			"∀a h σ:real. " +
			"∀T:(num → literal_term(D)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"&0 ≤ c",
			"∀b:num. b < d ⇒ Σ_{q<d} Σ_{m<d} |real_of_int(γ(q, m, b))| ≤ exp(c)",
			"∀m:num. " +
				"    m ∈ N ⇒ " +
				"    &0 ≤ G(m) ∧ " +
				"    literal_sized(U, C, d, v(m), G(m)) ∧ " +
				"    literal_tapped(U, K, ν, p, C, d, S(m), v(m), a)",
			"∀j:num. j < k ⇒ literal_formed(U, S, I, d, N, T(j)) ∧ σ ≤ literal_path_factor(S, T(j))",
			"&0 < σ",
			"σ ≤ &1",
			"a ≤ h",
		},
		Conclusion: "∃P:(D → num → cone_probe(A)). " +
			"∃g:(D → num → (num → num) → num). " +
			"∃n:num. " +
			"∃w:(num → D → (num → num) → num → int). " +
			"    probe_limit_chain(U, K, ν, C, P, g, n) ∧ " +
			"    (∀j:num. " +
			"        j < k ⇒ " +
			"        literal_sized(U, " +
			"            λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
			"            d, " +
			"            w(j), " +
			"            literal_size(c, G, T(j))) ∧ " +
			"        literal_tapped(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
			"            d, " +
			"            literal_sector(S, T(j)), " +
			"            w(j), " +
			"            a) ∧ " +
			"        literal_shadow(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
			"            γ, " +
			"            d, " +
			"            S, " +
			"            λm:num. literal_carry(C, λi:D. λq:num. q, v(m)), " +
			"            T(j), " +
			"            w(j), " +
			"            h)) ∧ " +
			"    probe_limit_chain_within(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        C, " +
			"        P, " +
			"        g, " +
			"        n, " +
			"        λi:D. &0, " +
			"        &4 * " +
			"        sector_width(I, {depth_site(&1)}) * " +
			"        &d * " +
			"        ((h - a) / σ) * " +
			"        real_sum(⋃{literal_gates(T(j)) | j | j < k}, " +
			"            λq:literal_term(D). literal_slack(q) * exp(-literal_slack(q))))",
	},
		"With no coordinate every value is zero and the empty chain serves. Otherwise put H = a + (h "+
			"− a) / σ. Compute scalars and sums literally at the floor. At each gate, once, take the "+
			"literal product of the two shadows, of the type of the hull of their sectors, and cut off "+
			"the two complementary intervals in turn at the height H with the gate's slack: this adds "+
			"twice the slack to the log size beyond the ring's constant and costs at most the two bounds "+
			"of a cut. In a sequence of quotients take the reduction for the additive map: the reduced "+
			"literal output of a gate is congruent across its sector at H to the raw product of the "+
			"reduced inputs, of which every realized output is a fragment. An error made at H keeps along "+
			"every remaining path at least the path factor of its excess over the floor, so each shadow "+
			"is congruent to its term at a plus the path factor times (H − a), which is at least h."),
})}

var ProbeListDecoupling = probeListDecouplingThm{family.Add(registry.ProofEntry{
	Name: "ProbeListDecoupling",
	Key:  "prop_1ee8938f2dd8b118",
	Reading: "On the product of two separate contexts, attach a list of readings on values of the " +
		"second context and then probes at products of a value of the first context with a value of the " +
		"second. The joint cost is at least the joint cost of the first list in the second context plus " +
		"the joint cost, in the first context alone, of the probes at the values of the first context.",
	Deps: []registry.EntryLike{
		probe_lattice.ProbeDecoupling,
		probe_lattice.ProbeListCostOrder,
		probe_lattice.ProbeSuppliedShift,
		probe_lattice.ProbeLowTapSupplied,
		probe_lattice.ProbeHighTapSupplies,
		cone_probe.ProbeAttachExtension,
		cone_translation.ConeValueConvex,
		cone_translation.ConeValueTranslation,
		cone_product.ConeValueProduct,
		cone_reindex.ConeValueReindex,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C E:cone_context(A). " +
			"∀X Y:(num → group_ops(num)). " +
			"∀I J:(num → prod(real, real)). " +
			"∀G R:(num → cone_probe(A)). " +
			"∀f h g:(num → (num → num) → num). " +
			"∀k n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, E)",
			"∀j:num. j < n ⇒ probe_on(K, ν, Y(j), J(j), R(j)) ∧ probe_argument(E, Y(j), J(j), g(j))",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    probe_on(K, ν, X(j), I(j), G(j)) ∧ " +
				"    probe_argument(C, X(j), I(j), f(j)) ∧ " +
				"    probe_argument(E, X(j), I(j), h(j))",
		},
		Conclusion: "probe_list_cost(K, p, E, R, g, n) + probe_list_cost(K, p, C, G, f, k) ≤ " +
			"probe_list_cost(K, " +
			"    p, " +
			"    cone_product(K, C, E), " +
			"    λj:num. COND(j < n, R(j), G(j - n)), " +
			"    λj:num. " +
			"        COND(j < n, " +
			"            λx:(num → num). g(j, λv:num. x(C.arity + v)), " +
			"            λx:(num → num). " +
			"                X(j - n).mul(f(j - n, λv:num. COND(v < C.arity, x(v), 0)), " +
			"                    h(j - n, λv:num. x(C.arity + v)))), " +
			"    n + k)",
	},
		"The first list attached to the product is the product of the first context with the "+
			"second context carrying the list, up to the order of the factors of a coefficient, and "+
			"cone values add on products: its cost is its cost in the second context. Translate that "+
			"second context with its list vertically by t, the first context and the remaining probes "+
			"fixed. The cost of the remaining readings is convex in t, the value subtracted being "+
			"affine. A low tap of each second value rises with t and for t large supplies its probe "+
			"at that value, so the second values drop out of the arguments one reading at a time, and "+
			"the cost is then that of the first context by additivity on products. A convex function "+
			"that is constant on a right half line is everywhere at least that constant."),
})}

var TermDecoupling = termDecouplingThm{family.Add(registry.ProofEntry{
	Name: "TermDecoupling",
	Key:  "prop_39a02861a1412da8",
	Reading: "On the product of two separate sequences of contexts, read a list of term " +
		"readings whose terms use only inputs of the second factor and then a list whose terms " +
		"use inputs of both. The joint cost is at least the cost of the first list over the " +
		"second factor plus the cost of the second list over the first factor with the inputs " +
		"of the second factor replaced by the identity. The second list alone costs at least " +
		"what it costs over either factor with the inputs of the other replaced by the identity.",
	Deps: []registry.EntryLike{
		TermValueConvex,
		TermTranslation,
		TermPathContinuity,
		TermProcedureCost,
		TermAttachmentRule,
		cone_product.ConeValueProduct,
		cone_translation.ConeValueTranslation,
		probe_limit.UltraClassOrder,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C₁ C₂:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N₁ N₂:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀b:(num → gate_term(D)). " +
			"∀B:(D → num → cone_probe(A)). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C₁)",
			"probe_limit_context(U, K, ν, C₂)",
			"∀m:num. ¬(m ∈ N₁ ∧ m ∈ N₂)",
			"term_list_on(U, K, ν, p, C₂, Z, S, l, N₂, b, B, n)",
			"term_list_on(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C₁, " +
				"    Z, " +
				"    S, " +
				"    λm:num. COND(m ∈ N₁, l(m), λi:D. λx:(num → num). Z(m, i).one), " +
				"    N₁ ∪ N₂, " +
				"    t, " +
				"    F, " +
				"    k)",
		},
		Conclusion: "ultra_below(U, " +
			"    λi:D. " +
			"        term_list_cost(U, K, ν, p, C₂, Z, S, l, b, B, n, i) + " +
			"        term_list_cost(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            C₁, " +
			"            Z, " +
			"            S, " +
			"            λm:num. COND(m ∈ N₁, l(m), λq:D. λx:(num → num). Z(m, q).one), " +
			"            t, " +
			"            F, " +
			"            k, " +
			"            i), " +
			"    term_list_cost(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. cone_product(K(i), C₁(i), C₂(i)), " +
			"        Z, " +
			"        S, " +
			"        λm:num. " +
			"            COND(m ∈ N₁, " +
			"                probe_limit_carry(C₁, λi:D. λv:num. v, l(m)), " +
			"                probe_limit_carry(C₂, λi:D. λv:num. C₁(i).arity + v, l(m))), " +
			"        λj:num. COND(j < n, b(j), t(j - n)), " +
			"        λi:D. λj:num. COND(j < n, B(i, j), F(i, j - n)), " +
			"        n + k)) ∧ " +
			"ultra_below(U, " +
			"    term_list_cost(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        C₂, " +
			"        Z, " +
			"        S, " +
			"        λm:num. COND(m ∈ N₁, λi:D. λx:(num → num). Z(m, i).one, l(m)), " +
			"        t, " +
			"        F, " +
			"        k), " +
			"    term_list_cost(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. cone_product(K(i), C₁(i), C₂(i)), " +
			"        Z, " +
			"        S, " +
			"        λm:num. " +
			"            COND(m ∈ N₁, " +
			"                probe_limit_carry(C₁, λi:D. λv:num. v, l(m)), " +
			"                probe_limit_carry(C₂, λi:D. λv:num. C₁(i).arity + v, l(m))), " +
			"        t, " +
			"        F, " +
			"        k))",
	},
		"Attach the first list by a procedure on the second factor: its cost over the product is its "+
			"cost over that factor, and what remains is the second list over the product of the first factor "+
			"with the second factor carrying the first list. For the second list translate the factor to be "+
			"dropped vertically by t ≥ 0, the other factor and the probes fixed. The cost is convex in t, "+
			"the value of the product being affine. The inputs of the translated factor, tapped at a real "+
			"depth a, are tapped at a + t, so they are congruent to the identity there, and the terms are "+
			"congruent to the terms with those inputs replaced by the identity at a plus the least path "+
			"factor times t. For t large this depth is above every probe of the list, the list may be "+
			"replaced by the readings of the terms without those inputs, which use one factor only, and the "+
			"cost is constant; twice the cost at t is at most the cost at zero plus the cost at 2t."),
})}

var TermListDeficit = termListDeficitThm{family.Add(registry.ProofEntry{
	Name: "TermListDeficit",
	Key:  "prop_120179e256a960fa",
	Reading: "For a list of term readings whose probes are above the taps " +
		"at real floors at which their terms are tapped, the deficit is at " +
		"least zero as a class and does not decrease when readings are adjoined.",
	Deps: []registry.EntryLike{
		TermAttachmentRule,
		TermProcedureCost,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitMeetLattice,
		probe_limit.ProbeLimitSupplyExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀a:(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, k)",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    probe_limit_below(U, " +
				"        K, " +
				"        p, " +
				"        λi:D. probe_tap(K(i), term_group(Z, t(j), i), term_sector(S, t(j)), depth_site(a(j))), " +
				"        λi:D. F(i, j)) ∧ " +
				"    term_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        C, " +
				"        Z, " +
				"        S, " +
				"        l, " +
				"        t(j), " +
				"        λi:D. probe_tap(K(i), term_group(Z, t(j), i), term_sector(S, t(j)), depth_site(a(j))))",
			"n ≤ k",
		},
		Conclusion: "ultra_below(U, λi:D. &0, term_list_deficit(U, K, ν, p, C, Z, S, l, t, F, a, n)) ∧ " +
			"ultra_below(U, " +
			"    term_list_deficit(U, K, ν, p, C, Z, S, l, t, F, a, n), " +
			"    term_list_deficit(U, K, ν, p, C, Z, S, l, t, F, a, k))",
	},
		"Realize the terms by supplied attachments and attach the readings in turn. Each realized "+
			"value is tapped at its floor in the contexts reached, so the cost of its reading is at most "+
			"the defect of the probe given the tap, as classes, and for a probe above the tap that "+
			"defect has the class of the capacity. The joint cost of the first n readings is the cost of "+
			"the first n steps, and the cost of the later steps is at most the sum of their capacities."),
})}

var TermConditionalDeficit = termConditionalDeficitThm{family.Add(registry.ProofEntry{
	Name: "TermConditionalDeficit",
	Key:  "prop_c2e4b64b3f0265cf",
	Reading: "The conditional deficit of a reading given the readings before " +
		"it is its deficit after they are attached, on realizations reached by any " +
		"chain of supplied attachments: it does not depend on how they are attached.",
	Deps: []registry.EntryLike{
		TermProcedureCost,
		TermAttachmentRule,
		TermStandardEvaluation,
		probe_limit.ProbeLimitSupplyExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀a:(num → real). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀r:(gate_term(D) → D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, suc(k))",
			"probe_limit_evaluation(U, K, ν, p, C, P, g, n)",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    term_realized(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
				"        Z, " +
				"        S, " +
				"        λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
				"        r, " +
				"        t(j))",
		},
		Conclusion: "ultra_equal(U, " +
			"    term_list_deficit(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. " +
			"            probe_list_attach(K(i), " +
			"                probe_chain(K(i), C(i), P(i), g(i), n), " +
			"                F(i), " +
			"                λq:num. r(t(q), i), " +
			"                k), " +
			"        Z, " +
			"        S, " +
			"        λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
			"        λj:num. t(k), " +
			"        λi:D. λj:num. F(i, k), " +
			"        λj:num. a(k), " +
			"        1), " +
			"    term_conditional_deficit(U, K, ν, p, C, Z, S, l, t, F, a, k))",
	},
		"The chain and the first k readings on its realized values cost, as a class, the joint cost of "+
			"the first k readings. Continue with a chain of supplied attachments that realizes the last term "+
			"over the contexts reached and with its reading: the whole is a procedure for the k + 1 "+
			"readings, so its cost has the class of their joint cost, and the last part costs the joint cost "+
			"of the one reading over the contexts reached. The capacities of the first k readings cancel."),
})}

var GateDeficitPropagation = gateDeficitPropagationThm{family.Add(registry.ProofEntry{
	Name: "GateDeficitPropagation",
	Key:  "prop_9109ee8060a6f26f",
	Reading: "Let a gate carry supply of a bounded probe G on its second input to " +
		"supply of a bounded probe H on its output, in every sequence of contexts and for " +
		"all inputs tapped at a real floor a below both probes. For terms of two separate " +
		"factors as inputs, tapped at a, the deficit of H on the output over the product is " +
		"at most the deficit of G on the second input over its own factor plus the deficit " +
		"of H on the output of the gate in which a term of a third factor, of the group and " +
		"sector of the second input and tapped at a, takes the place of the second input.",
	Deps: []registry.EntryLike{
		TermDecoupling,
		TermProcedureCost,
		TermAttachmentRule,
		TermSupplyEvaluated,
		TermRealizationsAgree,
		TermGateBiadditive,
		TermListDeficit,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitSuppliedShift,
		cone_product.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C₁ C₂ C₃:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N₁ N₂ N₃:set(num). " +
			"∀t₁ t₂ t₃:gate_term(D). " +
			"∀β:(D → num → num → num). " +
			"∀Y:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀G H:(D → cone_probe(A)). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C₁)",
			"probe_limit_context(U, K, ν, C₂)",
			"probe_limit_context(U, K, ν, C₃)",
			"∀m:num. ¬(m ∈ N₁ ∧ m ∈ N₂) ∧ ¬(m ∈ N₁ ∧ m ∈ N₃) ∧ ¬(m ∈ N₂ ∧ m ∈ N₃)",
			"∀m:num. " +
				"    (m ∈ N₁ ⇒ probe_limit_tempered(U, K, ν, p, C₁, Z(m), S(m), l(m))) ∧ " +
				"    (m ∈ N₂ ⇒ probe_limit_tempered(U, K, ν, p, C₂, Z(m), S(m), l(m))) ∧ " +
				"    (m ∈ N₃ ⇒ probe_limit_tempered(U, K, ν, p, C₃, Z(m), S(m), l(m)))",
			"term_formed(U, Z, S, N₁, t₁)",
			"term_formed(U, Z, S, N₂, t₂)",
			"term_formed(U, Z, S, N₃, t₃)",
			"term_sector(S, t₃) = term_sector(S, t₂)",
			"{i:D | term_group(Z, t₃, i) = term_group(Z, t₂, i)} ∈ U",
			"sector_between(term_sector(S, t₁), J, term_sector(S, t₂))",
			"{i:D | " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    gate_biadditive(term_group(Z, t₁, i), term_group(Z, t₂, i), Y(i), β(i))} ∈ " +
				"U",
			"probe_limit_bounded(U, K, ν, p, term_group(Z, t₂), term_sector(S, t₂), G)",
			"probe_limit_bounded(U, K, ν, p, Y, J, H)",
			"probe_limit_below(U, " +
				"    K, " +
				"    p, " +
				"    λi:D. probe_tap(K(i), term_group(Z, t₂, i), term_sector(S, t₂), depth_site(a)), " +
				"    G)",
			"probe_limit_below(U, K, p, λi:D. probe_tap(K(i), Y(i), J, depth_site(a)), H)",
			"term_supplied(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C₁, " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    t₁, " +
				"    λi:D. probe_tap(K(i), term_group(Z, t₁, i), term_sector(S, t₁), depth_site(a)))",
			"term_supplied(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C₂, " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    t₂, " +
				"    λi:D. probe_tap(K(i), term_group(Z, t₂, i), term_sector(S, t₂), depth_site(a)))",
			"term_supplied(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C₃, " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    t₃, " +
				"    λi:D. probe_tap(K(i), term_group(Z, t₂, i), term_sector(S, t₂), depth_site(a)))",
			"∀E:(D → cone_context(A)). ∀f₁ f₂:(D → (num → num) → num). " +
				"    probe_limit_context(U, K, ν, E) ∧ " +
				"    probe_limit_tempered(U, K, ν, p, E, term_group(Z, t₁), term_sector(S, t₁), f₁) ∧ " +
				"    probe_limit_tempered(U, K, ν, p, E, term_group(Z, t₂), term_sector(S, t₂), f₂) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        E, " +
				"        λi:D. probe_tap(K(i), term_group(Z, t₁, i), term_sector(S, t₁), depth_site(a)), " +
				"        f₁) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        E, " +
				"        λi:D. probe_tap(K(i), term_group(Z, t₂, i), term_sector(S, t₂), depth_site(a)), " +
				"        f₂) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, E, G, f₂) ⇒ " +
				"    term_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        E, " +
				"        λm:num. COND(m = 0, term_group(Z, t₁), term_group(Z, t₂)), " +
				"        λm:num. COND(m = 0, term_sector(S, t₁), term_sector(S, t₂)), " +
				"        λm:num. COND(m = 0, f₁, f₂), " +
				"        term_gate(β, Y, J, term_leaf(0), term_leaf(1)), " +
				"        H)",
		},
		Conclusion: "ultra_below(U, " +
			"    term_list_deficit(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. cone_product(K(i), C₁(i), C₂(i)), " +
			"        Z, " +
			"        S, " +
			"        λm:num. " +
			"            COND(m ∈ N₁, " +
			"                probe_limit_carry(C₁, λi:D. λv:num. v, l(m)), " +
			"                probe_limit_carry(C₂, λi:D. λv:num. C₁(i).arity + v, l(m))), " +
			"        λj:num. term_gate(β, Y, J, t₁, t₂), " +
			"        λi:D. λj:num. H(i), " +
			"        λj:num. a, " +
			"        1), " +
			"    λi:D. " +
			"        term_list_deficit(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            C₂, " +
			"            Z, " +
			"            S, " +
			"            l, " +
			"            λj:num. t₂, " +
			"            λq:D. λj:num. G(q), " +
			"            λj:num. a, " +
			"            1, " +
			"            i) + " +
			"        term_list_deficit(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λq:D. cone_product(K(q), C₁(q), C₃(q)), " +
			"            Z, " +
			"            S, " +
			"            λm:num. " +
			"                COND(m ∈ N₁, " +
			"                    probe_limit_carry(C₁, λq:D. λv:num. v, l(m)), " +
			"                    probe_limit_carry(C₃, λq:D. λv:num. C₁(q).arity + v, l(m))), " +
			"            λj:num. term_gate(β, Y, J, t₁, t₃), " +
			"            λq:D. λj:num. H(q), " +
			"            λj:num. a, " +
			"            1, " +
			"            i))",
	},
		"In the product of the three factors attach the reading of H on the output and then the "+
			"reading of G on the quotient of the second input by the reference input. The second "+
			"costs at most the capacity of G, the quotient being tapped at the floor, and the first "+
			"what it costs over the product of the first two factors. With the reading on the "+
			"quotient attached, the hypothesis, used on realized values, supplies H on the gate at "+
			"the first input and the quotient, which agrees with the quotient of the two outputs "+
			"because gates are biadditive on terms up to agreement; so the reading on the output may "+
			"be exchanged for the reading on the output with the reference input without changing "+
			"the joint cost. Attach that one first: it uses the first and third factors only. Then "+
			"decouple the reading on the quotient, keeping the factor of the second input: it costs "+
			"at least what G costs on the second input over its own factor. Compare the two totals."),
})}

var GateDeficitPropagationGiven = gateDeficitPropagationGivenThm{family.Add(registry.ProofEntry{
	Name: "GateDeficitPropagationGiven",
	Key:  "prop_c5ce2dff9ffecba2",
	Reading: "The propagation of a deficit bound through a gate holds given a list of " +
		"term readings on the factor of the second input: the conditional deficit of the " +
		"output reading given the list, over the product, is at most the conditional " +
		"deficit of the reading of the second input given the list plus the deficit of the " +
		"comparison with an independent reference input, which the list does not change. So " +
		"correlations between the second input and the inputs of the list cost nothing more.",
	Deps: []registry.EntryLike{
		GateDeficitPropagation,
		TermConditionalDeficit,
		TermStandardEvaluation,
		TermProcedureCost,
		probe_limit.ProbeLimitSupplyExtension,
		cone_product.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C₁ C₂ C₃:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N₁ N₂ N₃:set(num). " +
			"∀t₁ t₂ t₃:gate_term(D). " +
			"∀β:(D → num → num → num). " +
			"∀Y:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀G H:(D → cone_probe(A)). " +
			"∀a:real. " +
			"∀b:(num → gate_term(D)). " +
			"∀B:(D → num → cone_probe(A)). " +
			"∀c:(num → real). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C₁)",
			"probe_limit_context(U, K, ν, C₂)",
			"probe_limit_context(U, K, ν, C₃)",
			"∀m:num. ¬(m ∈ N₁ ∧ m ∈ N₂) ∧ ¬(m ∈ N₁ ∧ m ∈ N₃) ∧ ¬(m ∈ N₂ ∧ m ∈ N₃)",
			"∀m:num. " +
				"    (m ∈ N₁ ⇒ probe_limit_tempered(U, K, ν, p, C₁, Z(m), S(m), l(m))) ∧ " +
				"    (m ∈ N₂ ⇒ probe_limit_tempered(U, K, ν, p, C₂, Z(m), S(m), l(m))) ∧ " +
				"    (m ∈ N₃ ⇒ probe_limit_tempered(U, K, ν, p, C₃, Z(m), S(m), l(m)))",
			"term_formed(U, Z, S, N₁, t₁)",
			"term_formed(U, Z, S, N₂, t₂)",
			"term_formed(U, Z, S, N₃, t₃)",
			"term_sector(S, t₃) = term_sector(S, t₂)",
			"{i:D | term_group(Z, t₃, i) = term_group(Z, t₂, i)} ∈ U",
			"sector_between(term_sector(S, t₁), J, term_sector(S, t₂))",
			"{i:D | " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    gate_biadditive(term_group(Z, t₁, i), term_group(Z, t₂, i), Y(i), β(i))} ∈ " +
				"U",
			"probe_limit_bounded(U, K, ν, p, term_group(Z, t₂), term_sector(S, t₂), G)",
			"probe_limit_bounded(U, K, ν, p, Y, J, H)",
			"probe_limit_below(U, " +
				"    K, " +
				"    p, " +
				"    λi:D. probe_tap(K(i), term_group(Z, t₂, i), term_sector(S, t₂), depth_site(a)), " +
				"    G)",
			"probe_limit_below(U, K, p, λi:D. probe_tap(K(i), Y(i), J, depth_site(a)), H)",
			"term_supplied(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C₁, " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    t₁, " +
				"    λi:D. probe_tap(K(i), term_group(Z, t₁, i), term_sector(S, t₁), depth_site(a)))",
			"term_supplied(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C₂, " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    t₂, " +
				"    λi:D. probe_tap(K(i), term_group(Z, t₂, i), term_sector(S, t₂), depth_site(a)))",
			"term_supplied(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    C₃, " +
				"    Z, " +
				"    S, " +
				"    l, " +
				"    t₃, " +
				"    λi:D. probe_tap(K(i), term_group(Z, t₂, i), term_sector(S, t₂), depth_site(a)))",
			"∀E:(D → cone_context(A)). ∀f₁ f₂:(D → (num → num) → num). " +
				"    probe_limit_context(U, K, ν, E) ∧ " +
				"    probe_limit_tempered(U, K, ν, p, E, term_group(Z, t₁), term_sector(S, t₁), f₁) ∧ " +
				"    probe_limit_tempered(U, K, ν, p, E, term_group(Z, t₂), term_sector(S, t₂), f₂) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        E, " +
				"        λi:D. probe_tap(K(i), term_group(Z, t₁, i), term_sector(S, t₁), depth_site(a)), " +
				"        f₁) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        E, " +
				"        λi:D. probe_tap(K(i), term_group(Z, t₂, i), term_sector(S, t₂), depth_site(a)), " +
				"        f₂) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, E, G, f₂) ⇒ " +
				"    term_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        E, " +
				"        λm:num. COND(m = 0, term_group(Z, t₁), term_group(Z, t₂)), " +
				"        λm:num. COND(m = 0, term_sector(S, t₁), term_sector(S, t₂)), " +
				"        λm:num. COND(m = 0, f₁, f₂), " +
				"        term_gate(β, Y, J, term_leaf(0), term_leaf(1)), " +
				"        H)",
			"term_list_on(U, K, ν, p, C₂, Z, S, l, N₂, b, B, n)",
		},
		Conclusion: "ultra_below(U, " +
			"    term_conditional_deficit(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        λi:D. cone_product(K(i), C₁(i), C₂(i)), " +
			"        Z, " +
			"        S, " +
			"        λm:num. " +
			"            COND(m ∈ N₁, " +
			"                probe_limit_carry(C₁, λi:D. λv:num. v, l(m)), " +
			"                probe_limit_carry(C₂, λi:D. λv:num. C₁(i).arity + v, l(m))), " +
			"        λj:num. COND(j < n, b(j), term_gate(β, Y, J, t₁, t₂)), " +
			"        λi:D. λj:num. COND(j < n, B(i, j), H(i)), " +
			"        λj:num. COND(j < n, c(j), a), " +
			"        n), " +
			"    λi:D. " +
			"        term_conditional_deficit(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            C₂, " +
			"            Z, " +
			"            S, " +
			"            l, " +
			"            λj:num. COND(j < n, b(j), t₂), " +
			"            λq:D. λj:num. COND(j < n, B(q, j), G(q)), " +
			"            λj:num. COND(j < n, c(j), a), " +
			"            n, " +
			"            i) + " +
			"        term_list_deficit(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λq:D. cone_product(K(q), C₁(q), C₃(q)), " +
			"            Z, " +
			"            S, " +
			"            λm:num. " +
			"                COND(m ∈ N₁, " +
			"                    probe_limit_carry(C₁, λq:D. λv:num. v, l(m)), " +
			"                    probe_limit_carry(C₃, λq:D. λv:num. C₁(q).arity + v, l(m))), " +
			"            λj:num. term_gate(β, Y, J, t₁, t₃), " +
			"            λq:D. λj:num. H(q), " +
			"            λj:num. a, " +
			"            1, " +
			"            i))",
	},
		"Attach the list on the factor of the second input by a chain of supplied attachments "+
			"realizing its terms followed by its readings. Over that factor the conditional deficit of "+
			"the reading of the second input is its deficit over the contexts reached, and over the "+
			"product the same procedure reaches the product of the first factor with those contexts, "+
			"where the conditional deficit of the output reading is its deficit. The inputs stay tempered "+
			"and the second input stays tapped at the floor in the contexts reached, so the propagation "+
			"of a deficit bound applies there with the same comparison over the first and third factors."),
})}
