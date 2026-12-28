// definitions.go — the chapter's definitional layer: the record of a test, a
// body of taps with a list of masks and a list of windows read on values the
// body taps; the body as a context over a field, the input of a window, its
// rectangle and its profile, and the tests admissible over a number field
// with sector ends in a given set; the motion of a test in its positions and
// tops, its dilation and the raising of its window tops; the reading of a
// test in a rescaled system, its values at the indices and its value; the
// prime a system induces on a number field and a mean on the bounded
// functions on a set; the fees of a window at an embedding in its two modes;
// the context of a whole test over the rational functions in its formal
// variables, the masks spliced into the body and one sensor with a lid on
// each window, with the weights of its formal variables, its nominal
// deduction and the lids that read as the windows; the zero-scale cost and
// the comparison system of a number field; and a norm bound averaged over
// the assignments.

package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// recordRows are the recursive-type universe's rows a record's derivations
// read, and the pair rows its payload needs.
var recordRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	pairs.PairEq,
	pairs.Fst,
	pairs.Snd,
}

// WindowTestData — the record `window_test`. A test has the variables i <
// arity with the alphabets alphabet(i) and the sectors sector(i); a body of
// the taps j < legs, the tap j of the value tapped(j) at the site site(j);
// the masks j < masks, the mask j read on the value tapped on the leg
// mask_leg(j), in the group mask_group(j), of the type mask_type(j), across
// the sector mask_across(j) at the top mask_top(j); and the windows j <
// windows, the window j read on the value tapped on the leg window_leg(j),
// whose letter c carries the number number(j, c) over denominator(j), of the
// type window_type(j), across the sector window_across(j) on the radii from
// fst(band(j)) to snd(band(j)), with the top top(j), a function of the
// momentum. Under a binder T of the type the parts are `T.arity`,
// `T.alphabet(i)`, …, `T.top(j, ξ)`.
var WindowTestData = family.DefineData(registry.DataEntry{
	Name: "WindowTest",
	Type: "window_test",
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "window_test_of",
			Args: []string{
				"num",
				"num → set(num)",
				"num → prod(real, real)",
				"num",
				"num → (num → num) → num",
				"num → num → real",
				"num",
				"num → num",
				"num → group_ops(num)",
				"num → prod(real, real)",
				"num → prod(real, real)",
				"num → real",
				"num",
				"num → num",
				"num → num → complex",
				"num → complex",
				"num → prod(real, real)",
				"num → prod(real, real)",
				"num → prod(real, real)",
				"num → (num → real) → real",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "WindowTestArityDef", Const: "window_test_arity", Field: "arity"},
		{Name: "WindowTestAlphabetDef", Const: "window_test_alphabet", Field: "alphabet"},
		{Name: "WindowTestSectorDef", Const: "window_test_sector", Field: "sector"},
		{Name: "WindowTestLegsDef", Const: "window_test_legs", Field: "legs"},
		{Name: "WindowTestTappedDef", Const: "window_test_tapped", Field: "tapped"},
		{Name: "WindowTestSiteDef", Const: "window_test_site", Field: "site"},
		{Name: "WindowTestMasksDef", Const: "window_test_masks", Field: "masks"},
		{Name: "WindowTestMaskLegDef", Const: "window_test_mask_leg", Field: "mask_leg"},
		{Name: "WindowTestMaskGroupDef", Const: "window_test_mask_group", Field: "mask_group"},
		{Name: "WindowTestMaskTypeDef", Const: "window_test_mask_type", Field: "mask_type"},
		{Name: "WindowTestMaskAcrossDef", Const: "window_test_mask_across", Field: "mask_across"},
		{Name: "WindowTestMaskTopDef", Const: "window_test_mask_top", Field: "mask_top"},
		{Name: "WindowTestWindowsDef", Const: "window_test_windows", Field: "windows"},
		{Name: "WindowTestWindowLegDef", Const: "window_test_window_leg", Field: "window_leg"},
		{Name: "WindowTestNumberDef", Const: "window_test_number", Field: "number"},
		{Name: "WindowTestDenominatorDef", Const: "window_test_denominator", Field: "denominator"},
		{Name: "WindowTestWindowTypeDef", Const: "window_test_window_type", Field: "window_type"},
		{Name: "WindowTestWindowAcrossDef", Const: "window_test_window_across", Field: "window_across"},
		{Name: "WindowTestBandDef", Const: "window_test_band", Field: "band"},
		{Name: "WindowTestTopDef", Const: "window_test_top", Field: "top"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "WindowTestInduction",
		Recursion:      "WindowTestRecursion",
		Injective:      "WindowTestOfInjective",
		Extensionality: "WindowTestEq",
	},
	Deps: recordRows,
})

// WindowTestBodyDef — the body of a test as a context over the field K: the
// variables of the test with their alphabets and sectors, and at each
// assignment the basis tensor that carries, on the leg j at its site, the one
// label of the number the value tapped(j) takes.
var WindowTestBodyDef = windowTestBodyDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestBodyDef",
	Key:   "prop_b4f0e165dbb4c5c2",
	Const: "window_test_body",
	Type:  "field_ops(A) → window_test → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀T:window_test. " +
			"    window_test_body(K, T) = " +
			"    cone_context_of(T.arity, " +
			"        T.alphabet, " +
			"        T.sector, " +
			"        T.legs, " +
			"        T.site, " +
			"        λx:(num → num). " +
			"            site_word(field_ring(K), " +
			"                λj:num. " +
			"                    COND(j < T.legs, " +
			"                        {number_label(T.tapped(j, y)) | " +
			"                            y | " +
			"                            y ∈ " +
			"                            indexed_functions({i:num | i < T.arity}, λi:num. 0, T.alphabet)}, " +
			"                        {λk:num. 0}), " +
			"                λj:num. COND(j < T.legs, number_label(T.tapped(j, x)), λk:num. 0)))",
	},
	Reading: "The body holds taps and nothing else, so its entries are zero and one and it " +
		"is a context over every field: in a window system it is read over the field of scalars of " +
		"each index. Its assignments, cone_assignments(window_test_body(K, T)), do not depend on K.",
})}

// WindowTestTappedBodyDef — the body of a test U with the legs of a test T on
// the same variables tapped in groups: the body of U with, for each leg j of T,
// the tap of the group W(j) across the sector L(j) at the site of the leg
// attached, its value the tapped value of the leg read on the variables of T.
var WindowTestTappedBodyDef = windowTestTappedBodyDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestTappedBodyDef",
	Key:   "prop_7932e25801ae6246",
	Const: "window_test_tapped_body",
	Deps: []registry.EntryLike{
		WindowTestBodyDef,
	},
	Type: "field_ops(A) → " +
		"window_test → " +
		"window_test → " +
		"(num → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀T U:window_test. ∀W:(num → group_ops(num)). ∀L:(num → prod(real, real)). " +
			"    window_test_tapped_body(K, T, U, W, L) = " +
			"    probe_list_attach(K, " +
			"        window_test_body(K, U), " +
			"        λj:num. probe_tap(K, W(j), L(j), T.site(j)), " +
			"        λj:num. λx:(num → num). T.tapped(j, cone_assignment_pull(T.arity, λi:num. i, x)), " +
			"        T.legs)",
	},
	Reading: "The context a comparison of two tests on the same variables passes " +
		"through: the legs of T are recovered from the body of U once each value T taps is " +
		"tapped beside the legs of U in a finite abelian group that holds it. With T.legs " +
		"= 0 it is the body of U. The variables are those of U, which are those of T when " +
		"the arities agree; the values are read on them through the pull along the identity.",
})}

// WindowTestInputDef — the input of the window j of a test: the function of
// the assignment whose value is the number carried by the letter the tapped
// value takes, over the denominator of the window.
var WindowTestInputDef = windowTestInputDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestInputDef",
	Key:   "prop_37d5d72ede0a52d7",
	Const: "window_test_input",
	Type:  "window_test → num → (num → num) → complex",
	Equations: []string{
		"∀T:window_test. ∀j:num. " +
			"    window_test_input(T, j) = " +
			"    λy:(num → num). T.number(j, T.tapped(T.window_leg(j), y)) / T.denominator(j)",
	},
	Reading: "It is the function with values in the number field that the window is asked " +
		"on. The numerators are integers of the field, and the window is read on their residues.",
})}

// WindowTestRectangleDef — the rectangle of the window j of a test: the
// momenta of the cone of the sector the window is read across whose radius
// lies in the band of the window.
var WindowTestRectangleDef = windowTestRectangleDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestRectangleDef",
	Key:   "prop_95bd809cac4c1fd1",
	Const: "window_test_rectangle",
	Type:  "window_test → num → set(num → real)",
	Equations: []string{
		"∀T:window_test. ∀j:num. " +
			"    window_test_rectangle(T, j) = " +
			"    {ξ:num → real | " +
			"        ξ ∈ momentum_cone(T.window_across(j)) ∧ fst(T.band(j)) ≤ ξ(1) ∧ ξ(1) ≤ snd(T.band(j))}",
	},
	Reading: "The radius of a momentum is the frequency. " +
		"The top of the window is read on this set only.",
})}

// WindowTestOnDef — T is a test over the number field K with sector ends in
// Θ: the variables have finite nonempty alphabets and sectors of positive
// length; the legs stand in the plane and their taps tell the assignments
// apart; a mask is read on a value tapped on the vertical axis, of the type
// of the mask and in its finite abelian group, across a sector of positive
// length within the type; a window is read on a value of its type tapped on
// the vertical axis, across a sector of positive length within the type and
// on a band 0 < l < u, its numerators and its nonzero denominator integers of
// K and its top a bounded measurable function on its rectangle; and every
// end of a sector of the test lies in Θ.
var WindowTestOnDef = windowTestOnDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestOnDef",
	Key:   "prop_5e10a48137743a5a",
	Const: "window_test_on",
	Type:  "field_ops(complex) → set(real) → window_test → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀Θ:set(real). ∀T:window_test. " +
			"    window_test_on(K, Θ, T) ⇔ " +
			"    (∀i:num. " +
			"        i < T.arity ⇒ " +
			"        finite(T.alphabet(i)) ∧ " +
			"        T.alphabet(i) ≠ ∅ ∧ " +
			"        fst(T.sector(i)) < snd(T.sector(i)) ∧ " +
			"        fst(T.sector(i)) ∈ Θ ∧ " +
			"        snd(T.sector(i)) ∈ Θ) ∧ " +
			"    (∀j:num. j < T.legs ⇒ T.site(j) ∈ vec_plane) ∧ " +
			"    (∀x y:(num → num). " +
			"        x ∈ «assignments» ∧ " +
			"        y ∈ «assignments» ∧ " +
			"        (∀j:num. j < T.legs ⇒ T.tapped(j, x) = T.tapped(j, y)) ⇒ " +
			"        x = y) ∧ " +
			"    (∀j:num. " +
			"        j < T.masks ⇒ " +
			"        T.mask_leg(j) < T.legs ∧ " +
			"        T.site(T.mask_leg(j), 0) = &0 ∧ " +
			"        abelian_group_on(T.mask_group(j)) ∧ " +
			"        finite(T.mask_group(j).carrier) ∧ " +
			"        probe_argument(window_test_body(K, T), " +
			"            T.mask_group(j), " +
			"            T.mask_type(j), " +
			"            T.tapped(T.mask_leg(j))) ∧ " +
			"        fst(T.mask_across(j)) < snd(T.mask_across(j)) ∧ " +
			"        sector_within(T.mask_across(j), T.mask_type(j)) ∧ " +
			"        fst(T.mask_type(j)) ∈ Θ ∧ " +
			"        snd(T.mask_type(j)) ∈ Θ ∧ " +
			"        fst(T.mask_across(j)) ∈ Θ ∧ " +
			"        snd(T.mask_across(j)) ∈ Θ) ∧ " +
			"    (∀j:num. " +
			"        j < T.windows ⇒ " +
			"        T.window_leg(j) < T.legs ∧ " +
			"        T.site(T.window_leg(j), 0) = &0 ∧ " +
			"        cone_type(window_test_body(K, T), T.window_type(j), T.tapped(T.window_leg(j))) ∧ " +
			"        fst(T.window_across(j)) < snd(T.window_across(j)) ∧ " +
			"        sector_within(T.window_across(j), T.window_type(j)) ∧ " +
			"        fst(T.window_type(j)) ∈ Θ ∧ " +
			"        snd(T.window_type(j)) ∈ Θ ∧ " +
			"        fst(T.window_across(j)) ∈ Θ ∧ " +
			"        snd(T.window_across(j)) ∈ Θ ∧ " +
			"        &0 < fst(T.band(j)) ∧ " +
			"        fst(T.band(j)) < snd(T.band(j)) ∧ " +
			"        T.denominator(j) ∈ nf_integers(K).carrier ∧ " +
			"        T.denominator(j) ≠ &0 ∧ " +
			"        (∀y:(num → num). " +
			"            y ∈ «assignments» ⇒ " +
			"            T.number(j, T.tapped(T.window_leg(j), y)) ∈ nf_integers(K).carrier) ∧ " +
			"        real_measurable(vec_plane, " +
			"            borel_sets(euclidean_topology(2)), " +
			"            λξ:(num → real). COND(ξ ∈ window_test_rectangle(T, j), T.top(j, ξ), &0)) ∧ " +
			"        (∃B:real. ∀ξ:(num → real). ξ ∈ window_test_rectangle(T, j) ⇒ |T.top(j, ξ)| ≤ B))",
	},
	Abbrev: Abbrev{
		{Name: "assignments", Text: "cone_assignments(window_test_body(K, T))"},
	},
	Deps: []registry.EntryLike{WindowTestBodyDef, WindowTestRectangleDef},
	Reading: "A sector is a pair of slopes, and Θ is the set of slopes allowed for its ends: " +
		"the tests over K with ends in a countable Θ are the class one zero-scale cost and one family " +
		"of systems serve. The height of the leg a reading names is the floor of the reading: the " +
		"value read is tapped there by the body itself, at every position of the legs on the axis. A " +
		"tap of a value on a whole sector is a leg of the body; a mask is a tap across a part of it.",
})}

// WindowTestProfileDef — the profile the window j of a test is read by, with
// the correction k for its denominator: on the rectangle of the window the
// greater of the floor and the top raised by k over the radius, and the floor
// elsewhere, the floor being the height of the leg the window names.
var WindowTestProfileDef = windowTestProfileDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestProfileDef",
	Key:   "prop_248ece3e98cbd66e",
	Const: "window_test_profile",
	Type:  "window_test → num → real → (num → real) → real",
	Equations: []string{
		"∀T:window_test. ∀j:num. ∀k:real. " +
			"    window_test_profile(T, j, k) = " +
			"    λξ:(num → real). " +
			"        COND(ξ ∈ window_test_rectangle(T, j), " +
			"            max(T.site(T.window_leg(j), 1), T.top(j, ξ) + k / ξ(1)), " +
			"            T.site(T.window_leg(j), 1))",
	},
	Deps: []registry.EntryLike{WindowTestRectangleDef},
	Reading: "For a test over a number field it is a window at that floor on the sector of " +
		"the type. Reading it on the numerators is reading the top on the input: multiplying an " +
		"input by a scalar of rescaled valuation k lowers what is read of it by k over the radius.",
})}

// WindowTestMoveDef — a test moved to the sites z, the mask tops g and the
// window tops h: everything else kept.
var WindowTestMoveDef = windowTestMoveDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestMoveDef",
	Key:   "prop_84067bf46cc6ad6b",
	Const: "window_test_move",
	Type: "window_test → " +
		"(num → num → real) → " +
		"(num → real) → " +
		"(num → (num → real) → real) → " +
		"window_test",
	Equations: []string{
		"∀T:window_test. ∀z:(num → num → real). ∀g:(num → real). ∀h:(num → (num → real) → real). " +
			"    window_test_move(T, z, g, h) = " +
			"    window_test_of(T.arity, " +
			"        T.alphabet, " +
			"        T.sector, " +
			"        T.legs, " +
			"        T.tapped, " +
			"        z, " +
			"        T.masks, " +
			"        T.mask_leg, " +
			"        T.mask_group, " +
			"        T.mask_type, " +
			"        T.mask_across, " +
			"        g, " +
			"        T.windows, " +
			"        T.window_leg, " +
			"        T.number, " +
			"        T.denominator, " +
			"        T.window_type, " +
			"        T.window_across, " +
			"        T.band, " +
			"        h)",
	},
	Reading: "The positions of the legs and the tops are the parameters of a test; " +
		"the floors of the readings move with the legs they name. The frequencies are kept.",
})}

// WindowTestScaleDef — a test dilated by r: every site, every mask top and
// every window top multiplied by r, the bands kept.
var WindowTestScaleDef = windowTestScaleDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestScaleDef",
	Key:   "prop_453a63e9cabdde51",
	Const: "window_test_scale",
	Type:  "real → window_test → window_test",
	Equations: []string{
		"∀r:real. ∀T:window_test. " +
			"    window_test_scale(r, T) = " +
			"    window_test_move(T, " +
			"        λj:num. λk:num. r * T.site(j, k), " +
			"        λj:num. r * T.mask_top(j), " +
			"        λj:num. λξ:(num → real). r * T.top(j, ξ))",
	},
	Deps: []registry.EntryLike{WindowTestMoveDef},
})}

// WindowTestRaiseDef — a test with the top of each window j raised by s(j)
// over the radius.
var WindowTestRaiseDef = windowTestRaiseDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestRaiseDef",
	Key:   "prop_569880d3e59c4fa7",
	Const: "window_test_raise",
	Type:  "window_test → (num → real) → window_test",
	Equations: []string{
		"∀T:window_test. ∀s:(num → real). " +
			"    window_test_raise(T, s) = " +
			"    window_test_move(T, T.site, T.mask_top, λj:num. λξ:(num → real). T.top(j, ξ) + s(j) / ξ(1))",
	},
	Deps: []registry.EntryLike{WindowTestMoveDef},
	Reading: "A negative s(j) lowers the top. The raised top of a constant " +
		"top is no longer constant, which is why a top is a function of the momentum.",
})}

// RescaledValuationDef — the rescaled valuation of the number x in the
// rescaled system of the sequence Z along V: the limit along V of b times the
// valuation of x, read as a constant, in the system Z(b).
var RescaledValuationDef = rescaledValuationDefThm{family.Define(registry.DefEntry{
	Name:  "RescaledValuationDef",
	Key:   "prop_bc936f5f24a3c79c",
	Const: "rescaled_valuation",
	Type:  "set(set(num)) → (num → window_system(D)) → complex → real",
	Equations: []string{
		"∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀x:complex. " +
			"    rescaled_valuation(V, Z, x) = " +
			"    εk:real. " +
			"        rescaled_scalar(V, Z, λz:prod(num, D). window_constant(rescaled_system(V, Z), z, x), k)",
	},
	Reading: "It is read at the nonzero integers of a number field on which the " +
		"system induces one prime. In a system of the scale κ it is κ times the valuation " +
		"at that prime, normalized by log p at p, and in a system of scale zero it is zero.",
})}

// WindowTestMaskDef — the probe of the mask j of a test in the rescaled
// system of the sequence Z along V: a chosen probe on the group of the mask
// that reads, across the sector of the mask, the tap at the greater of the
// floor and the top, and is the tap at the floor on the rest of the type.
var WindowTestMaskDef = windowTestMaskDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestMaskDef",
	Key:   "prop_9659fd5b5dd66dc",
	Const: "window_test_mask",
	Type: "set(set(num)) → " +
		"(num → window_system(D)) → " +
		"window_test → " +
		"num → " +
		"prod(num, D) → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀T:window_test. ∀j:num. " +
			"    window_test_mask(V, Z, T, j) = " +
			"    εG:(prod(num, D) → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        probe_limit_across(rescaled_system(V, Z).filter, " +
			"            «field», " +
			"            window_valuation(rescaled_system(V, Z)), " +
			"            window_price(rescaled_system(V, Z)), " +
			"            λz:prod(num, D). T.mask_group(j), " +
			"            T.mask_type(j), " +
			"            T.mask_across(j), " +
			"            depth_site(T.site(T.mask_leg(j), 1)), " +
			"            λz:prod(num, D). " +
			"                probe_tap(«field»(z), " +
			"                    T.mask_group(j), " +
			"                    T.mask_across(j), " +
			"                    depth_site(max(T.site(T.mask_leg(j), 1), T.mask_top(j)))), " +
			"            G)",
	},
	Reading: "Such a probe exists in every limit system, and any two are equal in the order of " +
		"the limit on the values of the type, so the costs of the mask do not depend on the choice.",
})}

// WindowTestProbeDef — the probes of the readings of a test in the rescaled
// system of the sequence Z along V, the masks first and the windows after
// them: at each index the probe of each mask, and for each window the probe,
// on the sector of its type at its floor, of its profile corrected by the
// rescaled valuation of its denominator.
var WindowTestProbeDef = windowTestProbeDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestProbeDef",
	Key:   "prop_cf04ea1d3df991da",
	Const: "window_test_probe",
	Type: "set(set(num)) → " +
		"(num → window_system(D)) → " +
		"window_test → " +
		"prod(num, D) → " +
		"num → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀T:window_test. " +
			"    window_test_probe(V, Z, T) = " +
			"    λz:prod(num, D). λj:num. " +
			"        COND(j < T.masks, " +
			"            window_test_mask(V, Z, T, j, z), " +
			"            window_probe(Z, " +
			"                T.window_type(j - T.masks), " +
			"                T.site(T.window_leg(j - T.masks), 1), " +
			"                window_test_profile(T, " +
			"                    j - T.masks, " +
			"                    rescaled_valuation(V, Z, T.denominator(j - T.masks))), " +
			"                z))",
	},
	Deps: []registry.EntryLike{WindowTestMaskDef, WindowTestProfileDef, RescaledValuationDef},
})}

// WindowTestArgumentDef — the values the readings of a test are read on in
// the rescaled system of the sequence Z along V: for a mask the value tapped
// on its leg, and for a window, at each index, the residue in the ring of the
// index of the numerator the tapped value carries.
var WindowTestArgumentDef = windowTestArgumentDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestArgumentDef",
	Key:   "prop_33e7381bc8554965",
	Const: "window_test_argument",
	Type: "set(set(num)) → " +
		"(num → window_system(D)) → " +
		"window_test → " +
		"prod(num, D) → " +
		"num → " +
		"(num → num) → " +
		"num",
	Equations: []string{
		"∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀T:window_test. " +
			"    window_test_argument(V, Z, T) = " +
			"    λz:prod(num, D). λj:num. " +
			"        COND(j < T.masks, " +
			"            T.tapped(T.mask_leg(j)), " +
			"            λy:(num → num). " +
			"                window_residue(rescaled_system(V, Z), " +
			"                    z, " +
			"                    window_constant(rescaled_system(V, Z), " +
			"                        z, " +
			"                        T.number(j - T.masks, T.tapped(T.window_leg(j - T.masks), y)))))",
	},
})}

// WindowTestSameVariablesDef — the test U has the variables of the test T:
// the same arity and, at each variable, the same alphabet and the same
// sector.
var WindowTestSameVariablesDef = windowTestSameVariablesDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestSameVariablesDef",
	Key:   "prop_a637533d33152397",
	Const: "window_test_same_variables",
	Type:  "window_test → window_test → bool",
	Equations: []string{
		"∀T U:window_test. " +
			"    window_test_same_variables(T, U) ⇔ " +
			"    U.arity = T.arity ∧ " +
			"    (∀i:num. i < T.arity ⇒ U.alphabet(i) = T.alphabet(i) ∧ U.sector(i) = T.sector(i))",
	},
	Reading: "The bodies of two tests with the same variables are contexts with " +
		"the same variables over every field, so the tests have the same assignments " +
		"and a value is an argument of one body exactly when it is one of the other. " +
		"The legs, the sites and the windows of the two tests are free to differ.",
})}

// WindowTestReadBodyDef — the body of a test with all its readings attached,
// at each index of a rescaled limit system: over the field of scalars of the
// index, the body with the probes of the masks and of the windows attached
// in order, each at its argument.
var WindowTestReadBodyDef = windowTestReadBodyDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestReadBodyDef",
	Key:   "prop_3b5f3392b32a071f",
	Const: "window_test_read_body",
	Type: "set(set(num)) → " +
		"(num → window_system(D)) → " +
		"window_test → " +
		"prod(num, D) → " +
		"cone_context(set(prod((num → num) → complex, (num → num) → complex)))",
	Deps: []registry.EntryLike{
		WindowTestBodyDef,
		WindowTestProbeDef,
		WindowTestArgumentDef,
	},
	Equations: []string{
		"∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀T:window_test. " +
			"    window_test_read_body(V, Z, T) = " +
			"    λz:prod(num, D). " +
			"        probe_list_attach(window_field(rescaled_system(V, Z), z), " +
			"            window_test_body(window_field(rescaled_system(V, Z), z), T), " +
			"            window_test_probe(V, Z, T, z), " +
			"            window_test_argument(V, Z, T, z), " +
			"            T.masks + T.windows)",
	},
	Reading: "The context in which a test is read at an index: window_test_values is the value of " +
		"the body plus the joint cost of this list of readings. It keeps the variables of the body as " +
		"its first variables, the seeds of the readings coming after them, and extends the body along " +
		"the identity; each of its readings occurs in it, so it supplies the test's own legs and readings.",
})}

// WindowTestValuesDef — the values of a test at the indices of the rescaled
// system of the sequence Z along V: at each index the cone value of the body
// over the field of scalars of the index plus the joint cost of the readings
// attached to it.
var WindowTestValuesDef = windowTestValuesDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestValuesDef",
	Key:   "prop_750916e66cb26583",
	Const: "window_test_values",
	Type:  "set(set(num)) → (num → window_system(D)) → window_test → prod(num, D) → real",
	Equations: []string{
		"∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀T:window_test. " +
			"    window_test_values(V, Z, T) = " +
			"    λz:prod(num, D). " +
			"        cone_value(«field»(z), «price»(z), window_test_body(«field»(z), T)) + " +
			"        probe_list_cost(«field»(z), " +
			"            «price»(z), " +
			"            window_test_body(«field»(z), T), " +
			"            window_test_probe(V, Z, T, z), " +
			"            window_test_argument(V, Z, T, z), " +
			"            T.masks + T.windows)",
	},
	Deps: []registry.EntryLike{WindowTestBodyDef, WindowTestProbeDef, WindowTestArgumentDef},
	Reading: "The joint cost is the cone value with every reading attached, less the " +
		"cone value of the body and the seed values of the probes. The values are a sequence " +
		"on the pairs of a rescaling index and an inner index; its class along the ultrafilter " +
		"of the system does not depend on the choices of the masks and of the profile probes.",
})}

// WindowTestValueDef — the value of a test in the rescaled system of the
// sequence Z along V: the limit of its values at the indices along the
// ultrafilter of the system.
var WindowTestValueDef = windowTestValueDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestValueDef",
	Key:   "prop_5883390fbf60c363",
	Const: "window_test_value",
	Type:  "set(set(num)) → (num → window_system(D)) → window_test → real",
	Equations: []string{
		"∀V:set(set(num)). ∀Z:(num → window_system(D)). ∀T:window_test. " +
			"    window_test_value(V, Z, T) = " +
			"    εw:real. " +
			"        ultra_equal(rescaled_system(V, Z).filter, " +
			"            window_test_values(V, Z, T), " +
			"            λz:prod(num, D). w)",
	},
	Deps: []registry.EntryLike{WindowTestValuesDef},
	Reading: "It is read where the values at the indices " +
		"have a limit, as they have where they are bounded.",
})}

// WindowSystemInducesDef — the window system S induces the prime P on the
// number field K: on a large set of indices the place of the point of the
// index meets K in P.
var WindowSystemInducesDef = windowSystemInducesDefThm{family.Define(registry.DefEntry{
	Name:  "WindowSystemInducesDef",
	Key:   "prop_433407a4089db69e",
	Const: "window_system_induces",
	Type:  "field_ops(complex) → set(complex) → window_system(D) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀P:set(complex). ∀S:window_system(D). " +
			"    window_system_induces(K, P, S) ⇔ {i:D | S.point(i) ∈ price_place_event(K, P)} ∈ S.filter",
	},
	Reading: "A rescaled system at a rational prime may change its place with the rescaling " +
		"index; a system at a finite place of K is one that induces the prime of that place.",
})}

// BoundedMeanDef — E is a mean on the bounded real functions on the set Ω:
// linear on them, one at the constant one, and at least zero at a bounded
// function that is at least zero on Ω.
var BoundedMeanDef = boundedMeanDefThm{family.Define(registry.DefEntry{
	Name:  "BoundedMeanDef",
	Key:   "prop_b51f15771e0fd486",
	Const: "bounded_mean",
	Type:  "set(A) → ((A → real) → real) → bool",
	Equations: []string{
		"∀Ω:set(A). ∀E:((A → real) → real). " +
			"    bounded_mean(Ω, E) ⇔ " +
			"    test_linear({F:A → real | ∃B:real. ∀x:A. x ∈ Ω ⇒ |F(x)| ≤ B}, E) ∧ " +
			"    E(λx:A. &1) = &1 ∧ " +
			"    (∀F:(A → real). (∃B:real. ∀x:A. x ∈ Ω ⇒ |F(x)| ≤ B) ∧ (∀x:A. x ∈ Ω ⇒ &0 ≤ F(x)) ⇒ &0 ≤ E(F))",
	},
	Reading: "A function is bounded on Ω when its values there are. A mean reads a bounded " +
		"function through its values on Ω alone, lies between its infimum and its supremum there, " +
		"and is finitely additive on the indicators of subsets: no countable additivity is asked.",
})}

// WindowMomentKernelDef — the kernel of the second-moment bound at the ratio
// r of the ends of a band: (1 + log 2 / 2) / (1 − 1 / r).
var WindowMomentKernelDef = windowMomentKernelDefThm{family.Define(registry.DefEntry{
	Name:  "WindowMomentKernelDef",
	Key:   "prop_f64743473e5ea213",
	Const: "window_moment_kernel",
	Type:  "real → real",
	Equations: []string{
		"∀r:real. window_moment_kernel(r) = (&1 + log(&2) / &2) / (&1 - &1 / r)",
	},
	Reading: "It is read at r > 1, where it is positive and decreasing: bands whose " +
		"ratio of ends is at least a fixed ρ > 1 have a kernel at most the kernel at ρ.",
})}

// WindowMarkerFeeDef — the fee of the window j of a test as a marker at the
// embedding u, for one unit of scale: the angular mass of the sector of its
// type, times the difference of the reciprocals of the ends of its band,
// times the logarithm of the root of one plus the mean square of the input
// at u over the assignments, plus the kernel at the ratio of the ends.
var WindowMarkerFeeDef = windowMarkerFeeDefThm{family.Define(registry.DefEntry{
	Name:  "WindowMarkerFeeDef",
	Key:   "prop_54c6b2a64aba2851",
	Const: "window_marker_fee",
	Type:  "field_ops(complex) → window_test → num → (complex → complex) → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀T:window_test. ∀j:num. ∀u:(complex → complex). " +
			"    window_marker_fee(K, T, j, u) = " +
			"    sector_width(T.window_type(j), {depth_site(&1)}) * " +
			"    (&1 / fst(T.band(j)) - &1 / snd(T.band(j))) * " +
			"    (log(real_sqrt(&1 + " +
			"                real_sum(«assignments», λy:(num → num). |u(window_test_input(T, j, y))| ^ 2) / " +
			"                &card(«assignments»))) + " +
			"        window_moment_kernel(snd(T.band(j)) / fst(T.band(j))))",
	},
	Abbrev: Abbrev{
		{Name: "assignments", Text: "cone_assignments(window_test_body(K, T))"},
	},
	Deps: []registry.EntryLike{WindowTestBodyDef, WindowTestInputDef, WindowMomentKernelDef},
	Reading: "With ω the angular mass, l < u the ends of the band and Y the root of one plus " +
		"the mean square, the fee is ω (1/l − 1/u) (log Y + (1 + log 2 / 2) / (1 − l/u)), which is ω " +
		"(log(√2 · Y) / l − log Y / u + 1 / l): the coefficient of log Y is exactly ω (1/l − 1/u), " +
		"and the top of the window does not enter. The mean square is the same at conjugate embeddings.",
})}

// WindowRecalibrationFeeDef — the fee of the window j of a test under
// recalibration, for one unit of scale: the angular mass of the sector of its
// type times log 5 over the lower end of its band.
var WindowRecalibrationFeeDef = windowRecalibrationFeeDefThm{family.Define(registry.DefEntry{
	Name:  "WindowRecalibrationFeeDef",
	Key:   "prop_35c73772309ddc64",
	Const: "window_recalibration_fee",
	Type:  "window_test → num → real",
	Equations: []string{
		"∀T:window_test. ∀j:num. " +
			"    window_recalibration_fee(T, j) = " +
			"    sector_width(T.window_type(j), {depth_site(&1)}) * log(&5) / fst(T.band(j))",
	},
	Reading: "The mass is that of the whole sector of " +
		"the type, also for a window read across a part of it.",
})}

// WindowArchimedeanFeeDef — the fee of a test at the embedding u, for one
// unit of scale, when the windows of the set M are markers and the others are
// recalibrated: the sum over the windows of the fee of each in its mode.
var WindowArchimedeanFeeDef = windowArchimedeanFeeDefThm{family.Define(registry.DefEntry{
	Name:  "WindowArchimedeanFeeDef",
	Key:   "prop_3a1740acbdc6dc45",
	Const: "window_archimedean_fee",
	Type:  "field_ops(complex) → window_test → set(num) → (complex → complex) → real",
	Equations: []string{
		"∀K:field_ops(complex). ∀T:window_test. ∀M:set(num). ∀u:(complex → complex). " +
			"    window_archimedean_fee(K, T, M, u) = " +
			"    Σ_{j<T.windows} COND(j ∈ M, window_marker_fee(K, T, j, u), window_recalibration_fee(T, j))",
	},
	Deps:    []registry.EntryLike{WindowMarkerFeeDef, WindowRecalibrationFeeDef},
	Reading: "Masks have no fee. The same mode is used for a window at every embedding.",
})}

// WindowModesOnDef — the modes M with the bounds W are admissible for a test
// over K: a window of M is read across the whole sector of its type and its
// input takes integers of K for values; and for every other window j and
// every embedding u of K the input has absolute value at most exp(W(u, j))
// at u on every assignment.
var WindowModesOnDef = windowModesOnDefThm{family.Define(registry.DefEntry{
	Name:  "WindowModesOnDef",
	Key:   "prop_c5a1f6cdb0b9d024",
	Const: "window_modes_on",
	Type: "field_ops(complex) → " +
		"window_test → " +
		"set(num) → " +
		"((complex → complex) → num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀T:window_test. ∀M:set(num). ∀W:((complex → complex) → num → real). " +
			"    window_modes_on(K, T, M, W) ⇔ " +
			"    (∀j:num. ∀y:(num → num). " +
			"        j < T.windows ∧ j ∈ M ∧ y ∈ «assignments» ⇒ " +
			"        T.window_across(j) = T.window_type(j) ∧ " +
			"        window_test_input(T, j, y) ∈ nf_integers(K).carrier) ∧ " +
			"    (∀j:num. ∀u:(complex → complex). ∀y:(num → num). " +
			"        j < T.windows ∧ j ∉ M ∧ u ∈ nf_embeddings(K) ∧ y ∈ «assignments» ⇒ " +
			"        |u(window_test_input(T, j, y))| ≤ exp(W(u, j)))",
	},
	Abbrev: Abbrev{
		{Name: "assignments", Text: "cone_assignments(window_test_body(K, T))"},
	},
	Deps: []registry.EntryLike{WindowTestBodyDef, WindowTestInputDef},
	Reading: "A bound W(u, j) may be negative: an input small at an embedding " +
		"lowers the top of its window there. The bounds of the windows of M are not read.",
})}

// WindowTestIntegralDef — a test is integral over K: the input of every
// window takes integers of K for values on the assignments.
var WindowTestIntegralDef = windowTestIntegralDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestIntegralDef",
	Key:   "prop_444ad4e81821c1e7",
	Const: "window_test_integral",
	Type:  "field_ops(complex) → window_test → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀T:window_test. " +
			"    window_test_integral(K, T) ⇔ " +
			"    ∀j:num. ∀y:(num → num). " +
			"        j < T.windows ∧ y ∈ cone_assignments(window_test_body(K, T)) ⇒ " +
			"        window_test_input(T, j, y) ∈ nf_integers(K).carrier",
	},
	Deps: []registry.EntryLike{WindowTestBodyDef, WindowTestInputDef},
	Reading: "A test without windows is integral, " +
		"and so is a test all of whose denominators are one.",
})}

// WindowMarkerTestOnDef — T is a test over the number field K, with sector
// ends in Θ, all of whose windows can be priced as markers: it is admissible
// and integral, and every window is read across the whole sector of its type
// with a top that is constant on its rectangle.
var WindowMarkerTestOnDef = windowMarkerTestOnDefThm{family.Define(registry.DefEntry{
	Name:  "WindowMarkerTestOnDef",
	Key:   "prop_b2d5b1e55ae531b0",
	Const: "window_marker_test_on",
	Type:  "field_ops(complex) → set(real) → window_test → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀Θ:set(real). ∀T:window_test. " +
			"    window_marker_test_on(K, Θ, T) ⇔ " +
			"    window_test_on(K, Θ, T) ∧ " +
			"    window_test_integral(K, T) ∧ " +
			"    (∀j:num. " +
			"        j < T.windows ⇒ " +
			"        T.window_across(j) = T.window_type(j) ∧ " +
			"        (∃c:real. ∀ξ:(num → real). ξ ∈ window_test_rectangle(T, j) ⇒ T.top(j, ξ) = c))",
	},
	Deps: []registry.EntryLike{WindowTestOnDef, WindowTestIntegralDef, WindowTestRectangleDef},
	Reading: "These are the tests the marker cost of the product formula prices: in a comparison " +
		"system the losses of such a test at any finite set of primes, with their weights, are at most " +
		"the scale times the mean of its marker fees. Integrality and the whole sectors are properties " +
		"of the table of the test and are kept by every move of its positions and tops; a move keeps " +
		"the test in the class exactly when it keeps it admissible with constant window tops, so the " +
		"vectors at which one table is such a test form a real vector space. A top is asked to be " +
		"constant on its rectangle only, and an admissible test without windows is in the class.",
})}

// WindowTestSplicedDef — the body of a test with its masks spliced in, over
// the field K: each mask is attached to the value it reads as the splice of
// taps of the group of the mask on the pieces of the cut of its type at the
// ends of the sector it is read across, the piece of that sector tapped at the
// greater of the floor and the top and the other pieces at the floor, with
// the remainder tapped at the greater of the floor and the top.
var WindowTestSplicedDef = windowTestSplicedDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestSplicedDef",
	Key:   "prop_b6a1fbc484593338",
	Const: "window_test_spliced",
	Type:  "field_ops(A) → window_test → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀T:window_test. " +
			"    window_test_spliced(K, T) = " +
			"    probe_list_attach(K, " +
			"        window_test_body(K, T), " +
			"        λj:num. " +
			"            probe_mask(K, " +
			"                T.mask_group(j), " +
			"                T.mask_type(j), " +
			"                λi:num. " +
			"                    COND(i = 0, " +
			"                        fst(T.mask_type(j)), " +
			"                        COND(i = «inner»(j), " +
			"                            fst(T.mask_across(j)), " +
			"                            COND(i = «inner»(j) + 1, " +
			"                                snd(T.mask_across(j)), " +
			"                                snd(T.mask_type(j))))), " +
			"                λi:num. depth_site(COND(i = «inner»(j), «upper»(j), T.site(T.mask_leg(j), 1))), " +
			"                depth_site(«upper»(j)), " +
			"                «inner»(j) + COND(snd(T.mask_across(j)) < snd(T.mask_type(j)), 2, 1)), " +
			"        λj:num. T.tapped(T.mask_leg(j)), " +
			"        T.masks)",
	},
	Abbrev: Abbrev{
		{Name: "inner", Text: "λj:num. COND(fst(T.mask_type(j)) < fst(T.mask_across(j)), 1, 0)"},
		{Name: "upper", Text: "λj:num. max(T.site(T.mask_leg(j), 1), T.mask_top(j))"},
	},
	Deps: []registry.EntryLike{WindowTestBodyDef},
	Reading: "It is a context of taps alone, over every field, and the uniform law of " +
		"the variables of the body is unchanged under it. The piece read across is the first " +
		"or the second of at most three, so the cut has no empty piece. The seed value of the " +
		"splice of a mask is the length of its upper tap, the greater of the floor and the " +
		"top times the angular mass of the type times the logarithm of the order of the group.",
})}

// WindowSensorAttachDef — the context B, over the rational functions in the
// formal variables of a test, with the sensor of the window j attached: the
// sensor with a lid of the cut cut(j) of the type of the window into k(j)
// pieces at the heights h(j), the seed tapped at the depth −r and the leg at
// the depth t with n powers, the multipliers of its two sides the formal
// variables U = j(n + 3) and V = j(n + 3) + 1. A window of M reads its input
// with the lid multiplier one and multiplies its power i by the formal
// variable j(n + 3) + 3 + i; another window reads D(j) times its input with
// the lid multiplier the formal variable j(n + 3) + 2 times D(j).
var WindowSensorAttachDef = windowSensorAttachDefThm{family.Define(registry.DefEntry{
	Name:  "WindowSensorAttachDef",
	Key:   "prop_636135e131786b90",
	Const: "window_sensor_attach",
	Type: "field_ops(complex) → " +
		"window_test → " +
		"set(num) → " +
		"(num → complex) → " +
		"(num → num → real) → " +
		"(num → num → real) → " +
		"(num → num) → " +
		"real → " +
		"real → " +
		"set(num) → " +
		"(num → complex) → " +
		"num → " +
		"cone_context(set(prod((num → num) → complex, (num → num) → complex))) → " +
		"num → " +
		"cone_context(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀F:field_ops(complex). " +
			"∀T:window_test. " +
			"∀M:set(num). " +
			"∀D:(num → complex). " +
			"∀cut h:(num → num → real). " +
			"∀k:(num → num). " +
			"∀r t:real. " +
			"∀Q:set(num). " +
			"∀w:(num → complex). " +
			"∀n:num. " +
			"∀B:cone_context(set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀j:num. " +
			"    window_sensor_attach(F, T, M, D, cut, h, k, r, t, Q, w, n, B, j) = " +
			"    penalty_scale(«rational field», " +
			"        lid_context(«rational field», " +
			"            B, " +
			"            T.window_type(j), " +
			"            cut(j), " +
			"            h(j), " +
			"            k(j), " +
			"            r, " +
			"            t, " +
			"            Q, " +
			"            λe:num. «constant»(w(e)), " +
			"            «variable»(j * (n + 3)), " +
			"            «variable»(j * (n + 3) + 1), " +
			"            COND(j ∈ M, " +
			"                «rational field».one, " +
			"                «rational field».mul(«variable»(j * (n + 3) + 2), «constant»(D(j)))), " +
			"            λy:(num → num). «constant»(COND(j ∈ M, «input»(y), D(j) * «input»(y))), " +
			"            n), " +
			"        B.legs + k(j) + 1, " +
			"        λi:num. COND(j ∈ M ∧ i < n, «variable»(j * (n + 3) + 3 + i), «rational field».one))",
	},
	Abbrev: Abbrev{
		{Name: "rational field", Text: "multivariate_rational_field(F, T.windows * (n + 3))"},
		{Name: "constant", Text: "λa:complex. " +
			"    polynomial_fraction(F, T.windows * (n + 3), polynomial_algebra_const(field_ring(F), a))"},
		{Name: "variable", Text: "λi:num. " +
			"    polynomial_fraction(F, T.windows * (n + 3), polynomial_algebra_var(field_ring(F), i))"},
		{Name: "input", Text: "λy:(num → num). " +
			"    window_test_input(T, j, λq:num. COND(q < T.arity, y(q), 0))"},
	},
	Deps: []registry.EntryLike{WindowTestInputDef},
	Reading: "The leg of the sensor is the leg B.legs + k(j) + 1, after the legs of B, the taps " +
		"of the variables of the pieces and the tap of the seed. The input is read on the variables " +
		"of the body, the first T.arity variables of B. It is read at a number field that holds the " +
		"inputs and the numerical values of the alphabet, where its entries are polynomials with " +
		"coefficients in that field. A formal variable of weight zero on a power of a marker leaves " +
		"the geometric value as it is without it: it acts by an integral map with an integral inverse.",
})}

// WindowTestContextDef — the context of a test with the sensors of its first
// j windows attached in order to the body with the masks spliced in, over the
// rational functions in the T.windows · (n + 3) formal variables of the test.
var WindowTestContextDef = windowTestContextDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTestContextDef",
	Key:   "prop_a59544e2018fd7ac",
	Const: "window_test_context",
	Type: "field_ops(complex) → " +
		"window_test → " +
		"set(num) → " +
		"(num → complex) → " +
		"(num → num → real) → " +
		"(num → num → real) → " +
		"(num → num) → " +
		"real → " +
		"real → " +
		"set(num) → " +
		"(num → complex) → " +
		"num → " +
		"num → " +
		"cone_context(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀F:field_ops(complex). " +
			"∀T:window_test. " +
			"∀M:set(num). " +
			"∀D:(num → complex). " +
			"∀cut h:(num → num → real). " +
			"∀k:(num → num). " +
			"∀r t:real. " +
			"∀Q:set(num). " +
			"∀w:(num → complex). " +
			"∀n:num. " +
			"    window_test_context(F, T, M, D, cut, h, k, r, t, Q, w, n, 0) = " +
			"    window_test_spliced(multivariate_rational_field(F, T.windows * (n + 3)), T)",
		"∀F:field_ops(complex). " +
			"∀T:window_test. " +
			"∀M:set(num). " +
			"∀D:(num → complex). " +
			"∀cut h:(num → num → real). " +
			"∀k:(num → num). " +
			"∀r t:real. " +
			"∀Q:set(num). " +
			"∀w:(num → complex). " +
			"∀n j:num. " +
			"    window_test_context(F, T, M, D, cut, h, k, r, t, Q, w, n, suc(j)) = " +
			"    window_sensor_attach(F, " +
			"        T, " +
			"        M, " +
			"        D, " +
			"        cut, " +
			"        h, " +
			"        k, " +
			"        r, " +
			"        t, " +
			"        Q, " +
			"        w, " +
			"        n, " +
			"        window_test_context(F, T, M, D, cut, h, k, r, t, Q, w, n, j), " +
			"        j)",
	},
	Deps: []registry.EntryLike{WindowTestSplicedDef, WindowSensorAttachDef},
	Reading: "At j = T.windows it is the context of the whole test, with pairwise disjoint " +
		"seeds and slots of formal variables, b² + 3 slots for each window when n = b². Its " +
		"variables after those of the body are the witnesses of the splices and the variables of " +
		"the lids and seeds, each with its own uniform letter, so the law of the variables of " +
		"the body is that of the test, and so are the mean squares and the bounds of the inputs.",
})}

// WindowSensorWeightDef — the weights of the formal variables of a test with
// n powers on each leg: u(j), v(j) and e(j) on the two multipliers and the
// lid multiplier of the window j, and f(j, i) on the multiplier of its power i.
var WindowSensorWeightDef = windowSensorWeightDefThm{family.Define(registry.DefEntry{
	Name:  "WindowSensorWeightDef",
	Key:   "prop_5950b55d2f304c94",
	Const: "window_sensor_weight",
	Type:  "num → (num → real) → (num → real) → (num → real) → (num → num → real) → num → real",
	Equations: []string{
		"∀n:num. ∀u v e:(num → real). ∀f:(num → num → real). " +
			"    window_sensor_weight(n, u, v, e, f) = " +
			"    λi:num. " +
			"        COND(rem(i, n + 3) = 0, " +
			"            u(div(i, n + 3)), " +
			"            COND(rem(i, n + 3) = 1, " +
			"                v(div(i, n + 3)), " +
			"                COND(rem(i, n + 3) = 2, e(div(i, n + 3)), f(div(i, n + 3), rem(i, n + 3) - 3))))",
	},
	Reading: "The weight of a formal variable is the valuation that the Gauss extension " +
		"of the price gives it; a sensor read at the index b has weights of the order of 1 / b.",
})}

// WindowSensorAdjustmentDef — the nominal deduction of the context of a test
// with the lids cut, h, k, the seeds at the depth −r, the legs at the depth t,
// at the rescaling index b and with an alphabet of N letters: the seed values
// of the splices of the masks, plus for each window the baseline and the
// capacity above the lid of its sensor at the nominal scores t · l and r · u,
// l and u the ends of its band, and the shift zero.
var WindowSensorAdjustmentDef = windowSensorAdjustmentDefThm{family.Define(registry.DefEntry{
	Name:  "WindowSensorAdjustmentDef",
	Key:   "prop_be7c107fb5b832cb",
	Const: "window_sensor_adjustment",
	Type: "window_test → " +
		"(num → num → real) → " +
		"(num → num → real) → " +
		"(num → num) → " +
		"real → " +
		"real → " +
		"num → " +
		"num → " +
		"real",
	Equations: []string{
		"∀T:window_test. ∀cut h:(num → num → real). ∀k:(num → num). ∀r t:real. ∀b N:num. " +
			"    window_sensor_adjustment(T, cut, h, k, r, t, b, N) = " +
			"    (Σ_{j<T.masks} sector_width(T.mask_type(j), {depth_site(max(T.site(T.mask_leg(j), 1), T.mask_top(j)))}) * " +
			"        log(&card(T.mask_group(j).carrier))) + " +
			"    (Σ_{j<T.windows} (lid_baseline(T.window_type(j), cut(j), h(j), k(j), r, t, t * fst(T.band(j)) + r * snd(T.band(j)), b, N) + lid_excess(T.window_type(j), cut(j), h(j), k(j), r, t, t * fst(T.band(j)), r * snd(T.band(j)), &0)))",
	},
	Reading: "It depends on no system and on no weight, so one deduction serves every place " +
		"and every shift of the weights: it cancels in every difference of adjusted values. The " +
		"seed constant of the masks is homogeneous of degree one in the sites and the tops.",
})}

// WindowLidReadsDef — the lid of the cut cut of the type of the window j of a
// test into k ≤ 3 pieces at the heights h, shifted by c, reads as the window
// with its top raised by c over the radius: on the frequencies of the band,
// off the rays of the cut, the greater of the floor of the window and the
// shifted lid is the profile of the raised window.
var WindowLidReadsDef = windowLidReadsDefThm{family.Define(registry.DefEntry{
	Name:  "WindowLidReadsDef",
	Key:   "prop_2c52983d23268dc4",
	Const: "window_lid_reads",
	Type:  "window_test → num → (num → real) → (num → real) → num → real → bool",
	Equations: []string{
		"∀T:window_test. ∀j:num. ∀cut h:(num → real). ∀k:num. ∀c:real. " +
			"    window_lid_reads(T, j, cut, h, k, c) ⇔ " +
			"    sector_cut(T.window_type(j), cut, k) ∧ " +
			"    k ≤ 3 ∧ " +
			"    (∀ξ:(num → real). " +
			"        ξ ∈ momentum_cone(T.window_type(j)) ∧ " +
			"        fst(T.band(j)) ≤ ξ(1) ∧ " +
			"        ξ(1) ≤ snd(T.band(j)) ∧ " +
			"        (∀i:num. i ≤ k ⇒ ξ(0) ≠ cut(i) * ξ(1)) ⇒ " +
			"        max(T.site(T.window_leg(j), 1), lid_top(cut, h, k, c, ξ)) = " +
			"        window_test_profile(T, j, c, ξ))",
	},
	Deps: []registry.EntryLike{WindowTestProfileDef},
	Reading: "The cut points need not be ends of the sectors of the test. A window with " +
		"a constant top read across a part of its type is read by the cut at the ends of that " +
		"part, with its top there and heights low enough elsewhere that the shifted lid stays " +
		"below the floor on the band; a step of a top on a subrectangle is such a window.",
})}

// WindowZeroCostDef — C is a zero-scale cost of the tests over the number
// field K with sector ends in Θ, under the geometric price H and along the
// ultrafilter V of the rescaling index: H is a homogeneous price of the
// adelic comparison and K a number field; at every prime of K one rescaled
// limit system of scale zero that induces the prime gives every test the
// value C of it; dilating a test by r > 0 multiplies its cost by r; and for
// an integral test whose windows are read by lids, the cone value of the
// context of the whole test at the Gauss extension of H, less the nominal
// deduction, tends to C of the test, the rescaling index first along V and
// the depth of the sensors after.
var WindowZeroCostDef = windowZeroCostDefThm{family.Define(registry.DefEntry{
	Name:  "WindowZeroCostDef",
	Key:   "prop_2a2f60fd039efc52",
	Const: "window_zero_cost",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"set(set(num)) → " +
		"(window_test → real) → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"    window_zero_cost(H, K, Θ, V, C) ⇔ " +
			"    adelic_comparison(H) ∧ " +
			"    tensor_price_homogeneous(H) ∧ " +
			"    nf_host(K) ∧ " +
			"    (∀p:num. ∀P:set(complex). " +
			"        nat_prime(p) ∧ P ∈ nf_above(K, p) ⇒ " +
			"        ∃t:(num → real). ∃Z:(num → window_system(num)). " +
			"            rescaled_limit_system(H, p, t, V, Z) ∧ " +
			"            rescaled_scale(V, t, &0) ∧ " +
			"            window_system_induces(K, P, rescaled_system(V, Z)) ∧ " +
			"            (∀T:window_test. " +
			"                window_test_on(K, Θ, T) ⇒ " +
			"                ultra_equal(rescaled_system(V, Z).filter, " +
			"                    window_test_values(V, Z, T), " +
			"                    λz:prod(num, num). C(T)))) ∧ " +
			"    (∀T:window_test. ∀r:real. " +
			"        window_test_on(K, Θ, T) ∧ &0 < r ⇒ C(window_test_scale(r, T)) = r * C(T)) ∧ " +
			"    (∀T:window_test. " +
			"    ∀cut h:(num → num → real). " +
			"    ∀k:(num → num). " +
			"    ∀Λ:set(num). " +
			"    ∀m:(num → num → num). " +
			"    ∀Q:(num → set(num)). " +
			"    ∀γ:(num → num → num → num). " +
			"    ∀w:(num → num → complex). " +
			"    ∀F:(num → field_ops(complex)). " +
			"    ∀ε:real. " +
			"        window_test_on(K, Θ, T) ∧ " +
			"        window_test_integral(K, T) ∧ " +
			"        (∀j:num. j < T.windows ⇒ window_lid_reads(T, j, cut(j), h(j), k(j), &0)) ∧ " +
			"        (∀b:num. 0 < b ⇒ sensor_alphabet(Λ, b, m(b), Q(b), γ(b), w(b))) ∧ " +
			"        (∀b:num. " +
			"            0 < b ⇒ " +
			"            nf_host(F(b)) ∧ " +
			"            K.carrier ⊆ F(b).carrier ∧ " +
			"            (∀e:num. e ∈ Q(b) ⇒ w(b, e) ∈ F(b).carrier)) ∧ " +
			"        &0 < ε ⇒ " +
			"        ∃S₀:real. ∀S:real. " +
			"            S₀ ≤ S ⇒ " +
			"            {b:num | " +
			"                |cone_value(multivariate_rational_field(F(b), T.windows * (b ^ 2 + 3)), " +
			"                        gauss_extension(F(b), " +
			"                            T.windows * (b ^ 2 + 3), " +
			"                            H, " +
			"                            window_sensor_weight(b ^ 2, " +
			"                                λj:num. S ^ 2 * fst(T.band(j)) / &b, " +
			"                                λj:num. S * snd(T.band(j)) / &b, " +
			"                                λj:num. &0, " +
			"                                λj:num. λi:num. &0)), " +
			"                        window_test_context(F(b), " +
			"                            T, " +
			"                            {j:num | j < T.windows}, " +
			"                            λj:num. complex_of_real(&1), " +
			"                            cut, " +
			"                            h, " +
			"                            k, " +
			"                            S, " +
			"                            S ^ 2, " +
			"                            Q(b), " +
			"                            w(b), " +
			"                            b ^ 2, " +
			"                            T.windows)) - " +
			"                    window_sensor_adjustment(T, cut, h, k, S, S ^ 2, b, card(Q(b))) - " +
			"                    C(T)| < " +
			"                ε} ∈ " +
			"            V)",
	},
	Deps: []registry.EntryLike{
		WindowTestOnDef,
		WindowTestScaleDef,
		WindowTestValuesDef,
		WindowSystemInducesDef,
		WindowTestIntegralDef,
		WindowLidReadsDef,
		WindowSensorWeightDef,
		WindowTestContextDef,
		WindowSensorAdjustmentDef,
	},
	Reading: "The system of a prime serves all the tests at once, so a difference of two " +
		"costs is read in one system. The scales of a system of scale zero are positive and " +
		"tend to zero faster than the reciprocal of the rescaling index, and the correction for " +
		"a denominator vanishes there: a test and its cleared form have one cost. In the last " +
		"clause every window is read as a marker, with the lid multiplier one, the weights S² · " +
		"l / b and S · u / b on its two multipliers and the weight zero on its penalties, the " +
		"seeds tapped at −S and the legs at S². The clause ties the cost to the geometric price " +
		"and determines it on every admissible test: in a system of scale zero clearing a " +
		"denominator changes no value, and a bounded measurable top is a limit in the mean of " +
		"steps on subrectangles, each a window read by a lid of at most three pieces.",
})}

// WindowComparisonDef — the populations Ω with the means E are a comparison
// system at the scale κ for the zero-scale cost C of the tests over K with
// sector ends in Θ: at every prime P of K, Ω(P) is a nonempty set of rescaled
// limit systems of the scale κ that induce P, and E(P) is a mean on the
// bounded functions on it; every test has a value in every system of Ω(P),
// bounded on Ω(P); an integral test has in each of them a value at most its
// cost, a test without windows a value equal to its cost; moving a test by
// the positions and tops of another raises its value in each system by at
// most the cost of the other; and for a test with constant window tops,
// admissible modes and a finite set of primes that contains every prime at
// which an input is not integral, the weighted sum over the set of the cost
// less the mean value is at most the average over the embeddings of K of the
// cost of the test with the recalibrated tops raised by κ times their bounds,
// less the cost of the test, plus κ times the fee.
var WindowComparisonDef = windowComparisonDefThm{family.Define(registry.DefEntry{
	Name:  "WindowComparisonDef",
	Key:   "prop_585a3be9ca42c5d1",
	Const: "window_comparison",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"set(set(num)) → " +
		"(window_test → real) → " +
		"real → " +
		"(set(complex) → set(num → window_system(num))) → " +
		"(set(complex) → ((num → window_system(num)) → real) → real) → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀E:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"    window_comparison(H, K, Θ, V, C, κ, Ω, E) ⇔ " +
			"    (∀p:num. ∀P:set(complex). " +
			"        nat_prime(p) ∧ P ∈ nf_above(K, p) ⇒ " +
			"        Ω(P) ≠ ∅ ∧ " +
			"        bounded_mean(Ω(P), E(P)) ∧ " +
			"        (∀Z:(num → window_system(num)). " +
			"            Z ∈ Ω(P) ⇒ " +
			"            rescaled_limit_system(H, p, λb:num. κ / &b, V, Z) ∧ " +
			"            window_system_induces(K, P, rescaled_system(V, Z))) ∧ " +
			"        (∀T:window_test. " +
			"            window_test_on(K, Θ, T) ⇒ " +
			"            (∃B:real. ∀Z:(num → window_system(num)). " +
			"                Z ∈ Ω(P) ⇒ |window_test_value(V, Z, T)| ≤ B) ∧ " +
			"            (∀Z:(num → window_system(num)). " +
			"                Z ∈ Ω(P) ⇒ " +
			"                ultra_equal(rescaled_system(V, Z).filter, " +
			"                    window_test_values(V, Z, T), " +
			"                    λz:prod(num, num). window_test_value(V, Z, T)) ∧ " +
			"                (window_test_integral(K, T) ⇒ window_test_value(V, Z, T) ≤ C(T)) ∧ " +
			"                (T.windows = 0 ⇒ window_test_value(V, Z, T) = C(T)) ∧ " +
			"                (∀z:(num → num → real). ∀g:(num → real). ∀h:(num → (num → real) → real). " +
			"                    window_test_on(K, Θ, window_test_move(T, z, g, h)) ⇒ " +
			"                    window_test_value(V, " +
			"                        Z, " +
			"                        window_test_move(T, " +
			"                            λj:num. λk:num. T.site(j, k) + z(j, k), " +
			"                            λj:num. T.mask_top(j) + g(j), " +
			"                            λj:num. λξ:(num → real). T.top(j, ξ) + h(j, ξ))) ≤ " +
			"                    window_test_value(V, Z, T) + C(window_test_move(T, z, g, h)))))) ∧ " +
			"    (∀T:window_test. ∀M:set(num). ∀W:((complex → complex) → num → real). ∀Q:set(set(complex)). " +
			"        window_test_on(K, Θ, T) ∧ " +
			"        (∀j:num. " +
			"            j < T.windows ⇒ " +
			"            ∃c:real. ∀ξ:(num → real). ξ ∈ window_test_rectangle(T, j) ⇒ T.top(j, ξ) = c) ∧ " +
			"        window_modes_on(K, T, M, W) ∧ " +
			"        finite(Q) ∧ " +
			"        (∀P:set(complex). P ∈ Q ⇒ nf_prime(K, P)) ∧ " +
			"        (∀P:set(complex). ∀j:num. ∀y:(num → num). " +
			"            nf_prime(K, P) ∧ " +
			"            j < T.windows ∧ " +
			"            y ∈ cone_assignments(window_test_body(K, T)) ∧ " +
			"            window_test_input(T, j, y) ∉ tensor_valuation_ring(K, P).carrier ⇒ " +
			"            P ∈ Q) ⇒ " +
			"        real_sum(Q, " +
			"            λP:set(complex). " +
			"                nf_weight(K, P) * " +
			"                (C(T) - E(P, λZ:(num → window_system(num)). window_test_value(V, Z, T)))) ≤ " +
			"        real_sum(nf_embeddings(K), " +
			"            λu:(complex → complex). " +
			"                C(window_test_raise(T, λj:num. COND(j ∈ M, &0, κ * W(u, j)))) - " +
			"                C(T) + " +
			"                κ * window_archimedean_fee(K, T, M, u)) / " +
			"        &nf_degree(K))",
	},
	Deps: []registry.EntryLike{
		WindowTestBodyDef,
		WindowTestInputDef,
		WindowTestRectangleDef,
		WindowTestOnDef,
		WindowTestMoveDef,
		WindowTestRaiseDef,
		WindowTestValuesDef,
		WindowTestValueDef,
		WindowSystemInducesDef,
		BoundedMeanDef,
		WindowArchimedeanFeeDef,
		WindowModesOnDef,
		WindowTestIntegralDef,
	},
	Reading: "The scale of the system Z(b) is κ / b, so every denominator has the rescaled " +
		"valuation κ times its valuation at the prime. A prime is given by its ideal in the integers " +
		"of K, and its weight is its local degree over the degree of K. The populations and the means " +
		"do not depend on the test, the modes or the set of primes: the two terms of a difference of " +
		"mean values are read in the same systems. The average over the embeddings is the sum over the " +
		"infinite places with their weights, a pair of conjugate embeddings making one complex place. " +
		"The zero-scale cost comes first and serves every scale. The place of a system lies above P at " +
		"the indices of a large set and may change with the index; a nonempty population forces the " +
		"scale to be positive, the inner systems being local limit systems of the positive scales κ / b.",
})}

// EmpiricalNormBoundDef — M is a norm bound, averaged over the assignments,
// of the context C with polynomial entries in d variables over the number
// field K, at the embedding σ and on the torus of the log radii ρ: some
// function β of an assignment and a point of the torus bounds the logarithm
// of the norm of the term of the assignment, read through σ at the point, is
// bounded on the torus, and has at every point of the torus a mean over the
// assignments that is, with half the logarithm of their number, at most M.
var EmpiricalNormBoundDef = empiricalNormBoundDefThm{family.Define(registry.DefEntry{
	Name:  "EmpiricalNormBoundDef",
	Key:   "prop_576d30c92db24bd",
	Const: "empirical_norm_bound",
	Type: "field_ops(complex) → " +
		"num → " +
		"cone_context((num → num) → complex) → " +
		"(complex → complex) → " +
		"(num → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀d:num. " +
			"∀C:cone_context((num → num) → complex). " +
			"∀σ:(complex → complex). " +
			"∀ρ:(num → real). " +
			"∀M:real. " +
			"    empirical_norm_bound(K, d, C, σ, ρ, M) ⇔ " +
			"    ∃β:((num → num) → (num → complex) → real). " +
			"        (∀y:(num → num). ∀x:(num → complex). " +
			"            y ∈ cone_assignments(C) ∧ (∀i:num. i < d ⇒ |x(i)| = exp(ρ(i))) ⇒ " +
			"            tensor_arch_norm({C.site(i) | i | i < C.legs}, " +
			"                site_entry_map(polynomial_algebra_eval(field_ring(K), complex_ring, σ, x), " +
			"                    site_group(polynomial_algebra_ring(field_ring(K), {i:num | i < d}), " +
			"                        C.body(y), " +
			"                        C.site)), " +
			"                λa:complex. a) ≤ " +
			"            exp(β(y, x))) ∧ " +
			"        (∃B:real. ∀y:(num → num). ∀x:(num → complex). " +
			"            y ∈ cone_assignments(C) ∧ (∀i:num. i < d ⇒ |x(i)| = exp(ρ(i))) ⇒ |β(y, x)| ≤ B) ∧ " +
			"        (∀x:(num → complex). " +
			"            (∀i:num. i < d ⇒ |x(i)| = exp(ρ(i))) ⇒ " +
			"            log(&card(cone_assignments(C))) / &2 + " +
			"            real_sum(cone_assignments(C), λy:(num → num). β(y, x)) / " +
			"            &card(cone_assignments(C)) ≤ " +
			"            M)",
	},
	Reading: "These are the hypotheses the empirical height bound asks at one " +
		"embedding, with ρ the sum of the weight shifts of the embedding, each times its " +
		"mass, over the slope. The mean over the assignments is taken first and the supremum " +
		"over the torus second, so one assignment with a large term raises M by its share only.",
})}
