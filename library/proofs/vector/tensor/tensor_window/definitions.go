// definitions.go — the chapter's definitional layer: the record of a window
// system, a limit system whose indices carry a number field with a point of a
// price system, formal variables with real weights and a finite ring of
// residues on letters; its fields, valuations, functionals and groups, the
// reduction of scalars to letters, and the well-formedness of a system, of a
// local limit system and of a rescaled one; multipliers and scalars; the
// probes, readings and numerical sequences of a system and the query as one of
// its probes; momenta, the capacity measure and the measure of windows with
// their integrals, profiles, windows and their energy; the probes of profiles
// and of windows; residue labels, bands and rectangles; descent to a quotient,
// Teichmüller lifts, the probe on a finite field and the periodic maximum; the
// tent, the alphabet, the context and the baseline of a sensor.

package tensor_window

import (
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

// WindowSystemData — the record `window_system(D)`: `window_system_of(U, E,
// z, d, w, R, τ, η)` is the system on the index type D with the ultrafilter U
// on the indices and, at the index i, the number field E(i), the point z(i) of
// a price system, a prime of the algebraic integers with a local functional,
// the number d(i) of formal variables and their weights w(i), the finite ring
// R(i) on letters, the lift τ(i, y) of the letter y to the field of rational
// functions in the formal variables, and the scalar η(i) whose valuation is
// the precision of the ring. Under a binder S of the type, `S.filter`,
// `S.base(i)`, `S.point(i)`, `S.variables(i)`, `S.weight(i)`, `S.ring(i)`,
// `S.lift(i, y)` and `S.modulus(i)`.
var WindowSystemData = family.DefineData(registry.DataEntry{
	Name:   "WindowSystem",
	Type:   "window_system",
	Params: []string{"D"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "window_system_of",
			Args: []string{
				"set(set(D))",
				"D → field_ops(complex)",
				"D → prod(set(complex), site_tensor(complex, num → real) → real)",
				"D → num",
				"D → num → real",
				"D → ring_ops(num)",
				"D → num → set(prod((num → num) → complex, (num → num) → complex))",
				"D → set(prod((num → num) → complex, (num → num) → complex))",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "WindowFilterDef", Const: "window_filter", Field: "filter"},
		{Name: "WindowBaseDef", Const: "window_base", Field: "base"},
		{Name: "WindowPointDef", Const: "window_point", Field: "point"},
		{Name: "WindowVariablesDef", Const: "window_variables", Field: "variables"},
		{Name: "WindowWeightDef", Const: "window_weight", Field: "weight"},
		{Name: "WindowRingDef", Const: "window_ring", Field: "ring"},
		{Name: "WindowLiftDef", Const: "window_lift", Field: "lift"},
		{Name: "WindowModulusDef", Const: "window_modulus", Field: "modulus"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "WindowSystemInduction",
		Recursion:      "WindowSystemRecursion",
		Injective:      "WindowSystemOfInjective",
		Extensionality: "WindowSystemEq",
	},
	Deps: recordRows,
})

// WindowFieldDef — the field of scalars of a window system at the index i:
// the rational functions in the formal variables of the index over its number
// field.
var WindowFieldDef = windowFieldDefThm{family.Define(registry.DefEntry{
	Name:  "WindowFieldDef",
	Key:   "prop_1cbddc96327ff41a",
	Const: "window_field",
	Type: "window_system(D) → " +
		"D → " +
		"field_ops(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. " +
			"    window_field(S, i) = multivariate_rational_field(S.base(i), S.variables(i))",
	},
	Reading: "With no formal variable it is the number field itself, its elements " +
		"read as constants. The contexts and probes of the system at the index i have their " +
		"coefficients in this field, and `window_field(S)` is the sequence of the fields.",
})}

// WindowValuationDef — the negative of the valuation of the field of scalars
// at the index i: the Gauss value, with the weights of the index, over the
// value the local functional of the index gives the scalars of the number
// field.
var WindowValuationDef = windowValuationDefThm{family.Define(registry.DefEntry{
	Name:  "WindowValuationDef",
	Key:   "prop_2b49d065bc63078e",
	Const: "window_valuation",
	Type:  "window_system(D) → D → set(prod((num → num) → complex, (num → num) → complex)) → real",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. " +
			"    window_valuation(S, i) = " +
			"    gauss_valuation(S.base(i), S.variables(i), snd(S.point(i)), S.weight(i))",
	},
	Reading: "A scalar c of the field is integral when it is zero or window_valuation(S, " +
		"i, c) ≤ 0, and its valuation is the negative of that number: the formal variable j " +
		"has the valuation S.weight(i, j), and an algebraic number has the slope of the price " +
		"system times the negative of the logarithm of its absolute value at the place.",
})}

// WindowPriceDef — the tensor functional of a window system at the index i:
// the Gauss extension, with the weights of the index, of the local functional
// of the index to the field of scalars.
var WindowPriceDef = windowPriceDefThm{family.Define(registry.DefEntry{
	Name:  "WindowPriceDef",
	Key:   "prop_ef7242dc0a3c8dca",
	Const: "window_price",
	Type: "window_system(D) → " +
		"D → " +
		"site_tensor(set(prod((num → num) → complex, (num → num) → complex)), num → real) → " +
		"real",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. " +
			"    window_price(S, i) = gauss_extension(S.base(i), S.variables(i), snd(S.point(i)), S.weight(i))",
	},
})}

// WindowGroupDef — the group of the probes of a window system at the index i:
// the additive group of its ring of residues, on letters.
var WindowGroupDef = windowGroupDefThm{family.Define(registry.DefEntry{
	Name:  "WindowGroupDef",
	Key:   "prop_e414e5386164d1ee",
	Const: "window_group",
	Type:  "window_system(D) → D → group_ops(num)",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. window_group(S, i) = additive_group(S.ring(i))",
	},
	Reading: "It is written multiplicatively, as every group of the corpus is: the sum " +
		"of two residues y and z is window_group(S, i).mul(y, z), which is S.ring(i).add(y, z).",
})}

// WindowConstantDef — the number x as a scalar of the field of the index i:
// the constant polynomial x over one. It is read at the elements of the
// number field of the index.
var WindowConstantDef = windowConstantDefThm{family.Define(registry.DefEntry{
	Name:  "WindowConstantDef",
	Key:   "prop_34c2d1e6e09af0bf",
	Const: "window_constant",
	Type: "window_system(D) → " +
		"D → " +
		"complex → " +
		"set(prod((num → num) → complex, (num → num) → complex))",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. ∀x:complex. " +
			"    window_constant(S, i, x) = " +
			"    polynomial_fraction(S.base(i), " +
			"        S.variables(i), " +
			"        polynomial_algebra_const(field_ring(S.base(i)), x))",
	},
})}

// WindowCongruentDef — two scalars of the field of the index i are congruent
// at the precision of the index: their difference is zero or has valuation at
// least that of the modulus.
var WindowCongruentDef = windowCongruentDefThm{family.Define(registry.DefEntry{
	Name:  "WindowCongruentDef",
	Key:   "prop_2ee295a0e023901a",
	Const: "window_congruent",
	Type: "window_system(D) → " +
		"D → " +
		"set(prod((num → num) → complex, (num → num) → complex)) → " +
		"set(prod((num → num) → complex, (num → num) → complex)) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. ∀c d:set(prod((num → num) → complex, (num → num) → complex)). " +
			"    window_congruent(S, i, c, d) ⇔ " +
			"    window_field(S, i).sub(c, d) = window_field(S, i).zero ∨ " +
			"    window_valuation(S, i, window_field(S, i).sub(c, d)) ≤ window_valuation(S, i, S.modulus(i))",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowValuationDef},
	Reading: "With N the valuation of S.modulus(i), the scalars that are zero or of valuation " +
		"at least N are an ideal of the valuation ring, and this is congruence modulo that ideal.",
})}

// WindowResidueDef — the residue of the scalar c in the ring of the index i:
// the letter whose lift is congruent to c at the precision of the index.
var WindowResidueDef = windowResidueDefThm{family.Define(registry.DefEntry{
	Name:  "WindowResidueDef",
	Key:   "prop_b6bec1e744db7bb0",
	Const: "window_residue",
	Type:  "window_system(D) → D → set(prod((num → num) → complex, (num → num) → complex)) → num",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. ∀c:set(prod((num → num) → complex, (num → num) → complex)). " +
			"    window_residue(S, i, c) = " +
			"    εy:num. y ∈ S.ring(i).carrier ∧ window_congruent(S, i, c, S.lift(i, y))",
	},
	Deps: []registry.EntryLike{WindowCongruentDef},
	Reading: "It is read at the scalars that reduce into the ring, where the " +
		"letter is unique. The residue of the algebraic number x is window_residue(S, i, " +
		"window_constant(S, i, x)), and the reduction of a function g of the assignments " +
		"with values in the field is the value λy. window_residue(S, i, g(y)).",
})}

// WindowRingOnDef — the ring of the index i is a ring of residues of the
// valuation ring of the field of scalars: a finite commutative ring on
// letters whose lifts are integral scalars, add and multiply as the letters
// do up to congruence at the precision of the index, send one to a scalar
// congruent to one and distinct letters to incongruent scalars; the modulus
// is a nonzero scalar of positive valuation; and every integral element of
// the number field of the index is congruent to the lift of a letter.
var WindowRingOnDef = windowRingOnDefThm{family.Define(registry.DefEntry{
	Name:  "WindowRingOnDef",
	Key:   "prop_239485739d9dc2e3",
	Const: "window_ring_on",
	Type:  "window_system(D) → D → bool",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. " +
			"    window_ring_on(S, i) ⇔ " +
			"    comm_ring_on(S.ring(i)) ∧ " +
			"    finite(S.ring(i).carrier) ∧ " +
			"    S.modulus(i) ∈ window_field(S, i).carrier ∧ " +
			"    S.modulus(i) ≠ window_field(S, i).zero ∧ " +
			"    window_valuation(S, i, S.modulus(i)) < &0 ∧ " +
			"    (∀y:num. " +
			"        y ∈ S.ring(i).carrier ⇒ " +
			"        S.lift(i, y) ∈ window_field(S, i).carrier ∧ " +
			"        (S.lift(i, y) = window_field(S, i).zero ∨ window_valuation(S, i, S.lift(i, y)) ≤ &0)) ∧ " +
			"    (∀y z:num. " +
			"        y ∈ S.ring(i).carrier ∧ z ∈ S.ring(i).carrier ⇒ " +
			"        window_congruent(S, " +
			"            i, " +
			"            S.lift(i, S.ring(i).add(y, z)), " +
			"            window_field(S, i).add(S.lift(i, y), S.lift(i, z))) ∧ " +
			"        window_congruent(S, " +
			"            i, " +
			"            S.lift(i, S.ring(i).mul(y, z)), " +
			"            window_field(S, i).mul(S.lift(i, y), S.lift(i, z))) ∧ " +
			"        (window_congruent(S, i, S.lift(i, y), S.lift(i, z)) ⇒ y = z)) ∧ " +
			"    window_congruent(S, i, S.lift(i, S.ring(i).one), window_field(S, i).one) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ S.base(i).carrier ∧ " +
			"        (window_constant(S, i, x) = window_field(S, i).zero ∨ " +
			"            window_valuation(S, i, window_constant(S, i, x)) ≤ &0) ⇒ " +
			"        ∃y:num. " +
			"            y ∈ S.ring(i).carrier ∧ " +
			"            window_congruent(S, i, window_constant(S, i, x), S.lift(i, y)))",
	},
	Deps: []registry.EntryLike{
		WindowFieldDef,
		WindowValuationDef,
		WindowConstantDef,
		WindowCongruentDef,
	},
	Reading: "The lifts identify the ring with a finite subring, containing one, of " +
		"the valuation ring modulo the scalars of valuation at least N, N the valuation " +
		"of the modulus, and that subring contains the residues of the integral elements " +
		"of the number field. A lift may involve the formal variables. On the additive " +
		"group of the ring the lifts satisfy power_lift_on with the modulus for precision.",
})}

// WindowSystemOnDef — S is a window system at the prime p under the geometric
// price H of an adelic comparison: an ultrafilter on the indices; on a large
// set of indices a number field inside the complex numbers, a point of a
// price system of H above p at a positive slope, and a ring of residues; and
// a precision that tends to infinity along the ultrafilter.
var WindowSystemOnDef = windowSystemOnDefThm{family.Define(registry.DefEntry{
	Name:  "WindowSystemOnDef",
	Key:   "prop_7a7a879a332a172f",
	Const: "window_system_on",
	Type:  "(site_tensor(complex, num → real) → real) → num → window_system(D) → bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀S:window_system(D). " +
			"    window_system_on(H, p, S) ⇔ " +
			"    adelic_comparison(H) ∧ " +
			"    nat_prime(p) ∧ " +
			"    ultra_on(S.filter) ∧ " +
			"    {i:D | " +
			"        nf_host(S.base(i)) ∧ " +
			"        (∃t:real. &0 < t ∧ S.point(i) ∈ price_system(H, t, p)) ∧ " +
			"        window_ring_on(S, i)} ∈ " +
			"    S.filter ∧ " +
			"    (∀M:real. {i:D | window_valuation(S, i, S.modulus(i)) < -M} ∈ S.filter)",
	},
	Deps: []registry.EntryLike{WindowValuationDef, WindowRingOnDef},
	Reading: "A set of indices is large when it belongs to S.filter. This is what a local " +
		"limit system and a rescaled limit system have in common: at a large set of indices the " +
		"Gauss extension is a tensor functional of the field of scalars for its valuation, so " +
		"the system is a limit system for the calculus of probes, and its queries are probes.",
})}

// LocalLimitSystemDef — S is a local limit system at the prime p with the
// scale t under the geometric price H: a window system whose point is, on a
// large set of indices, one point of the price system of H above p at the
// slope t, and whose number fields exhaust the algebraic numbers along the
// ultrafilter.
var LocalLimitSystemDef = localLimitSystemDefThm{family.Define(registry.DefEntry{
	Name:  "LocalLimitSystemDef",
	Key:   "prop_177c0be35b641f31",
	Const: "local_limit_system",
	Type:  "(site_tensor(complex, num → real) → real) → num → real → window_system(D) → bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). ∀p:num. ∀t:real. ∀S:window_system(D). " +
			"    local_limit_system(H, p, t, S) ⇔ " +
			"    window_system_on(H, p, S) ∧ " +
			"    &0 < t ∧ " +
			"    (∃z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"        z ∈ price_system(H, t, p) ∧ {i:D | S.point(i) = z} ∈ S.filter) ∧ " +
			"    (∀E:field_ops(complex). nf_host(E) ⇒ {i:D | E.carrier ⊆ S.base(i).carrier} ∈ S.filter)",
	},
	Deps: []registry.EntryLike{WindowSystemOnDef},
	Reading: "The place and the local functional are fixed and the index is the " +
		"precision. Every number field lies in the field of the index on a large set of " +
		"indices, so every finite list of algebraic numbers integral at the place reduces into " +
		"the rings of a large set, and the number of distinct residues in the residue field " +
		"tends to infinity. The formal variables and their weights may change with the index: " +
		"a multiplier of a prescribed valuation is a sequence of scalars, one at each index.",
})}

// RescaledSystemDef — the window system of a sequence Z of window systems
// along the ultrafilter V on the rescaling index: its indices are the pairs
// of a rescaling index b and an index n of Z(b), its ultrafilter the iterated
// one, the inner limit taken first, and its data at (b, n) those of Z(b) at
// n.
var RescaledSystemDef = rescaledSystemDefThm{family.Define(registry.DefEntry{
	Name:  "RescaledSystemDef",
	Key:   "prop_fbf4835338316a01",
	Const: "rescaled_system",
	Type:  "set(set(num)) → (num → window_system(D)) → window_system(prod(num, D))",
	Equations: []string{
		"∀V:set(set(num)). ∀Z:(num → window_system(D)). " +
			"    rescaled_system(V, Z) = " +
			"    window_system_of(ultra_iterate(V, λb:num. Z(b).filter), " +
			"        λz:prod(num, D). Z(fst(z)).base(snd(z)), " +
			"        λz:prod(num, D). Z(fst(z)).point(snd(z)), " +
			"        λz:prod(num, D). Z(fst(z)).variables(snd(z)), " +
			"        λz:prod(num, D). Z(fst(z)).weight(snd(z)), " +
			"        λz:prod(num, D). Z(fst(z)).ring(snd(z)), " +
			"        λz:prod(num, D). Z(fst(z)).lift(snd(z)), " +
			"        λz:prod(num, D). Z(fst(z)).modulus(snd(z)))",
	},
})}

// RescaledLimitSystemDef — the systems Z(b) form a rescaled limit system at
// the prime p under the geometric price H, with the scales t(b): the
// rescaling index b tends to infinity along the ultrafilter V, Z(b) is a
// local limit system at p with the scale t(b) for a large set of b, and b ·
// t(b) is bounded.
var RescaledLimitSystemDef = rescaledLimitSystemDefThm{family.Define(registry.DefEntry{
	Name:  "RescaledLimitSystemDef",
	Key:   "prop_4b212fb8ce9baa4f",
	Const: "rescaled_limit_system",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"num → " +
		"(num → real) → " +
		"set(set(num)) → " +
		"(num → window_system(D)) → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"    rescaled_limit_system(H, p, t, V, Z) ⇔ " +
			"    ultra_on(V) ∧ " +
			"    (∀n:num. {b:num | n ≤ b} ∈ V) ∧ " +
			"    {b:num | local_limit_system(H, p, t(b), Z(b))} ∈ V ∧ " +
			"    (∃M:real. ∀b:num. &b * t(b) ≤ M)",
	},
	Deps: []registry.EntryLike{LocalLimitSystemDef},
	Reading: "The system itself is rescaled_system(V, Z), the precision limit taken " +
		"first and the limit in b second. The place, the functional, the number fields " +
		"and the formal variables may depend on b. A momentum ξ of the rescaled system is " +
		"the momentum ξ / b of Z(b), so an inner score or valuation is multiplied by b.",
})}

// RescaledScaleDef — κ is the scale of a rescaled limit system with the
// scales t(b): the limit of b · t(b) along the ultrafilter of the rescaling
// index.
var RescaledScaleDef = rescaledScaleDefThm{family.Define(registry.DefEntry{
	Name:  "RescaledScaleDef",
	Key:   "prop_27e5df14140321e1",
	Const: "rescaled_scale",
	Type:  "set(set(num)) → (num → real) → real → bool",
	Equations: []string{
		"∀V:set(set(num)). ∀t:(num → real). ∀κ:real. " +
			"    rescaled_scale(V, t, κ) ⇔ ultra_equal(V, λb:num. &b * t(b), λb:num. κ)",
	},
	Reading: "A system at a positive scale κ is usually taken with b · t(b) = κ at every " +
		"b, and a system at scale zero has b · t(b) tending to zero with every t(b) positive.",
})}

// WindowMultiplierDef — the sequence u is a multiplier of the system of
// valuation s: on a large set of indices u(i) is a nonzero scalar of the
// field of the index whose valuation is s.
var WindowMultiplierDef = windowMultiplierDefThm{family.Define(registry.DefEntry{
	Name:  "WindowMultiplierDef",
	Key:   "prop_53047367d1c6b83c",
	Const: "window_multiplier",
	Type: "window_system(D) → " +
		"(D → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). ∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). ∀s:real. " +
			"    window_multiplier(S, u, s) ⇔ " +
			"    {i:D | " +
			"        u(i) ∈ window_field(S, i).carrier ∧ " +
			"        u(i) ≠ window_field(S, i).zero ∧ " +
			"        window_valuation(S, i, u(i)) = -s} ∈ " +
			"    S.filter",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowValuationDef},
	Reading: "A multiplier does not depend on the assignment. With s > 0 " +
		"it is the multiplier of powers sent at the score s. It need not reduce " +
		"into the rings of the system: a formal variable of weight s is one.",
})}

// WindowScalarDef — the sequence c is a nonzero scalar of the system with the
// valuation k: on a large set of indices c(i) is a nonzero integral scalar of
// valuation k that reduces into the ring of the index.
var WindowScalarDef = windowScalarDefThm{family.Define(registry.DefEntry{
	Name:  "WindowScalarDef",
	Key:   "prop_3809bdb365864669",
	Const: "window_scalar",
	Type: "window_system(D) → " +
		"(D → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). ∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). ∀k:real. " +
			"    window_scalar(S, c, k) ⇔ " +
			"    &0 ≤ k ∧ " +
			"    window_multiplier(S, c, k) ∧ " +
			"    {i:D | ∃y:num. y ∈ S.ring(i).carrier ∧ window_congruent(S, i, c(i), S.lift(i, y))} ∈ S.filter",
	},
	Deps: []registry.EntryLike{WindowMultiplierDef, WindowCongruentDef},
	Reading: "A scalar acts on the rings by multiplication by its residue. In " +
		"a local limit system an algebraic number integral at the place, as the " +
		"sequence of its constants, is a scalar of the system, and so is the prime p.",
})}

// WindowScalarMapDef — multiplication by the scalar c on the residues of the
// index i: the letter y is sent to the product, in the ring of the index, of
// the residue of c(i) and y.
var WindowScalarMapDef = windowScalarMapDefThm{family.Define(registry.DefEntry{
	Name:  "WindowScalarMapDef",
	Key:   "prop_c7927f450c4ab9e6",
	Const: "window_scalar_map",
	Type: "window_system(D) → " +
		"(D → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"D → " +
		"num → " +
		"num",
	Equations: []string{
		"∀S:window_system(D). ∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). ∀i:D. " +
			"    window_scalar_map(S, c, i) = λy:num. S.ring(i).mul(window_residue(S, i, c(i)), y)",
	},
	Deps: []registry.EntryLike{WindowResidueDef},
})}

// RescaledScalarDef — c is a scalar of the rescaled system with the finite
// rescaled valuation k: for a large set of rescaling indices b the sequence
// c(b, ·) is a nonzero scalar of Z(b), of some valuation κ(b), and b · κ(b)
// tends to k along the outer ultrafilter.
var RescaledScalarDef = rescaledScalarDefThm{family.Define(registry.DefEntry{
	Name:  "RescaledScalarDef",
	Key:   "prop_ef97f2d19f043ad",
	Const: "rescaled_scalar",
	Type: "set(set(num)) → " +
		"(num → window_system(D)) → " +
		"(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀c:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀k:real. " +
			"    rescaled_scalar(V, Z, c, k) ⇔ " +
			"    ∃κ:(num → real). " +
			"        {b:num | window_scalar(Z(b), λn:D. c((b, n)), κ(b))} ∈ V ∧ " +
			"        ultra_equal(V, λb:num. &b * κ(b), λb:num. k)",
	},
	Deps: []registry.EntryLike{WindowScalarDef},
	Reading: "For an algebraic number c integral at a place kept fixed, in a system of " +
		"scale κ, the rescaled valuation is κ times the valuation of c normalized by log p at p.",
})}

// RescaledScalarInfiniteDef — c is a scalar of the rescaled system with
// infinite rescaled valuation: for a large set of rescaling indices b the
// sequence c(b, ·) is zero or a scalar of Z(b) of some valuation κ(b), and b
// · κ(b) exceeds every bound along the outer ultrafilter where c(b, ·) is not
// zero.
var RescaledScalarInfiniteDef = rescaledScalarInfiniteDefThm{family.Define(registry.DefEntry{
	Name:  "RescaledScalarInfiniteDef",
	Key:   "prop_ed30096a70e73906",
	Const: "rescaled_scalar_infinite",
	Type: "set(set(num)) → " +
		"(num → window_system(D)) → " +
		"(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"bool",
	Equations: []string{
		"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀c:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"    rescaled_scalar_infinite(V, Z, c) ⇔ " +
			"    ∃κ:(num → real). " +
			"        {b:num | " +
			"            {n:D | c((b, n)) = window_field(Z(b), n).zero} ∈ Z(b).filter ∨ " +
			"            window_scalar(Z(b), λn:D. c((b, n)), κ(b))} ∈ " +
			"        V ∧ " +
			"        (∀M:real. " +
			"            {b:num | " +
			"                {n:D | c((b, n)) = window_field(Z(b), n).zero} ∈ Z(b).filter ∨ M ≤ &b * κ(b)} ∈ " +
			"            V)",
	},
	Deps: []registry.EntryLike{WindowScalarDef, WindowFieldDef},
})}

// WindowContextDef — the sequence C is a context of the window system: C(i)
// is a context over the field and the valuation of the index on a large set
// of indices.
var WindowContextDef = windowContextDefThm{family.Define(registry.DefEntry{
	Name:  "WindowContextDef",
	Key:   "prop_764b9ac5941e69cf",
	Const: "window_context",
	Type: "window_system(D) → " +
		"(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_context(S, C) ⇔ probe_limit_context(S.filter, window_field(S), window_valuation(S), C)",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowValuationDef},
})}

// WindowValueDef — the sequence x is a value of type I of the contexts C with
// values in the rings of the system: on a large set of indices x(i) is a
// value of C(i) of the type I whose values are residues of the ring of the
// index.
var WindowValueDef = windowValueDefThm{family.Define(registry.DefEntry{
	Name:  "WindowValueDef",
	Key:   "prop_647377205b0c896b",
	Const: "window_value",
	Type: "window_system(D) → " +
		"(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"prod(real, real) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀x:(D → (num → num) → num). " +
			"    window_value(S, C, I, x) ⇔ probe_limit_argument(S.filter, C, window_group(S), λi:D. I, x)",
	},
	Deps: []registry.EntryLike{WindowGroupDef},
	Reading: "The product of two such values is λi. λy. S.ring(i).mul(x₁(i, " +
		"y), x₂(i, y)), and the reduction of a function g(i) of the assignments " +
		"with values in the field is λi. λy. window_residue(S, i, g(i, y)).",
})}

// WindowProbeOnDef — the sequence F is a probe of the window system on its
// rings with the port sector I: F(i) is a probe on the additive group of the
// ring of the index with the port sector I, on a large set of indices.
var WindowProbeOnDef = windowProbeOnDefThm{family.Define(registry.DefEntry{
	Name:  "WindowProbeOnDef",
	Key:   "prop_bd15eb76a9202219",
	Const: "window_probe_on",
	Type: "window_system(D) → " +
		"prod(real, real) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_probe_on(S, I, F) ⇔ " +
			"    probe_limit_on(S.filter, window_field(S), window_valuation(S), window_group(S), λi:D. I, F)",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowValuationDef, WindowGroupDef},
})}

// WindowSuppliedDef — the contexts C supply the reading F(x) in the window
// system: in every sequence of extensions of them the cost of the reading
// tends to zero along the ultrafilter.
var WindowSuppliedDef = windowSuppliedDefThm{family.Define(registry.DefEntry{
	Name:  "WindowSuppliedDef",
	Key:   "prop_a91277c54963923a",
	Const: "window_supplied",
	Type: "window_system(D) → " +
		"(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num). " +
			"    window_supplied(S, C, F, x) ⇔ " +
			"    probe_limit_supplied(S.filter, " +
			"        window_field(S), " +
			"        window_valuation(S), " +
			"        window_price(S), " +
			"        C, " +
			"        F, " +
			"        x)",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowValuationDef, WindowPriceDef},
	Reading: "Reading a profile f at the floor a on the value x is the reading F(x) with " +
		"F the probe of the profile, profile_probe(S, I, a, f), and supply of the profile is " +
		"supply of that reading; for a window of a rescaled system F is window_probe(Z, I, a, f).",
})}

// WindowCostDef — the increment of the reading F(x) in the contexts C, as the
// sequence of its costs at the indices.
var WindowCostDef = windowCostDefThm{family.Define(registry.DefEntry{
	Name:  "WindowCostDef",
	Key:   "prop_11204d215e491c10",
	Const: "window_cost",
	Type: "window_system(D) → " +
		"(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → (num → num) → num) → " +
		"D → " +
		"real",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num). " +
			"    window_cost(S, C, F, x) = " +
			"    λi:D. probe_cost(window_field(S, i), window_price(S, i), C(i), F(i), x(i))",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowPriceDef},
	Reading: "A numerical quantity of the system is a sequence of reals on the indices, " +
		"compared with another by ultra_equal and ultra_below along S.filter; a real number r is λi. r.",
})}

// WindowBelowDef — G is below F in the order of the window system: the
// directed defect of G(i) given F(i) tends to zero along the ultrafilter.
var WindowBelowDef = windowBelowDefThm{family.Define(registry.DefEntry{
	Name:  "WindowBelowDef",
	Key:   "prop_8e9dc7e52fcf792c",
	Const: "window_below",
	Type: "window_system(D) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀G F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_below(S, G, F) ⇔ probe_limit_below(S.filter, window_field(S), window_price(S), G, F)",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowPriceDef},
})}

// WindowEqualDef — F and G are one probe class of the window system: each is
// below the other in the order of the limit.
var WindowEqualDef = windowEqualDefThm{family.Define(registry.DefEntry{
	Name:  "WindowEqualDef",
	Key:   "prop_7319c36c2223a6aa",
	Const: "window_equal",
	Type: "window_system(D) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀F G:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_equal(S, F, G) ⇔ window_below(S, F, G) ∧ window_below(S, G, F)",
	},
	Deps: []registry.EntryLike{WindowBelowDef},
})}

// WindowTapDef — the tap at the site A on the rings of the system with the
// port sector I, as a sequence of probes. The tap at the scalar depth a is at
// the site depth_site(a).
var WindowTapDef = windowTapDefThm{family.Define(registry.DefEntry{
	Name:  "WindowTapDef",
	Key:   "prop_66dfbf18722f8cd2",
	Const: "window_tap",
	Type: "window_system(D) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"D → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). ∀I:prod(real, real). ∀A:(num → real). " +
			"    window_tap(S, I, A) = λi:D. probe_tap(window_field(S, i), window_group(S, i), I, A)",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowGroupDef},
})}

// WindowJoinDef — the join of two probes of the system, formed at each index.
var WindowJoinDef = windowJoinDefThm{family.Define(registry.DefEntry{
	Name:  "WindowJoinDef",
	Key:   "prop_e31e846ed8fd3737",
	Const: "window_join",
	Type: "window_system(D) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"D → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀F G:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_join(S, F, G) = λi:D. probe_join(window_field(S, i), F(i), G(i))",
	},
	Deps: []registry.EntryLike{WindowFieldDef},
})}

// WindowMeetDef — the meet of two probes of the system, formed at each index.
var WindowMeetDef = windowMeetDefThm{family.Define(registry.DefEntry{
	Name:  "WindowMeetDef",
	Key:   "prop_7321013bf4157721",
	Const: "window_meet",
	Type: "window_system(D) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"D → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀F G:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_meet(S, F, G) = λi:D. probe_meet(window_field(S, i), F(i), G(i))",
	},
	Deps: []registry.EntryLike{WindowFieldDef},
})}

// WindowPullDef — the pull of the probe F by multiplication by the scalar c,
// taken at the floor A: at each index the pull along multiplication by the
// residue of c.
var WindowPullDef = windowPullDefThm{family.Define(registry.DefEntry{
	Name:  "WindowPullDef",
	Key:   "prop_8cb8738a7b635da0",
	Const: "window_pull",
	Type: "window_system(D) → " +
		"(D → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"(num → real) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"D → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀A:(num → real). " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_pull(S, c, A, F) = " +
			"    λi:D. probe_pull(window_field(S, i), window_scalar_map(S, c, i), window_group(S, i), A, F(i))",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowGroupDef, WindowScalarMapDef},
})}

// WindowCapacityDef — the capacity of the probe F above the tap at the floor
// A, as the sequence of the capacities at the indices.
var WindowCapacityDef = windowCapacityDefThm{family.Define(registry.DefEntry{
	Name:  "WindowCapacityDef",
	Key:   "prop_aa5bf040846f431f",
	Const: "window_capacity",
	Type: "window_system(D) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(num → real) → " +
		"D → " +
		"real",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀A:(num → real). " +
			"    window_capacity(S, F, A) = " +
			"    λi:D. probe_capacity(window_field(S, i), window_price(S, i), F(i), A)",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowPriceDef},
})}

// WindowDefectDef — the directed defect of G given F, as the sequence of the
// defects at the indices.
var WindowDefectDef = windowDefectDefThm{family.Define(registry.DefEntry{
	Name:  "WindowDefectDef",
	Key:   "prop_347fbe302e03ca95",
	Const: "window_defect",
	Type: "window_system(D) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"D → " +
		"real",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀G F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_defect(S, G, F) = " +
			"    λi:D. probe_defect(window_field(S, i), window_price(S, i), G(i), F(i))",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowPriceDef},
})}

// WindowQueryDef — the query from the floor A to the point B with the
// multiplier u, on the rings of the system with the port sector I: at each
// index the corrected power query on the ring of the index, built on its
// lifts with the modulus for precision.
var WindowQueryDef = windowQueryDefThm{family.Define(registry.DefEntry{
	Name:  "WindowQueryDef",
	Key:   "prop_926ed24cc3fd4847",
	Const: "window_query",
	Type: "window_system(D) → " +
		"prod(real, real) → " +
		"(D → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"(num → real) → " +
		"(num → real) → " +
		"D → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀A B:(num → real). " +
			"    window_query(S, I, u, A, B) = " +
			"    λi:D. " +
			"        power_query(window_field(S, i), " +
			"            window_group(S, i), " +
			"            I, " +
			"            S.lift(i), " +
			"            u(i), " +
			"            S.modulus(i), " +
			"            A, " +
			"            B)",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowGroupDef},
	Reading: "Its score is the valuation of the multiplier: with window_multiplier(S, u, s) it " +
		"is the query of the source at the score s. In the rescaled system a query of profile score " +
		"s has the inner score s / b, so its multiplier has the valuation s / b at the pairs (b, n).",
})}

// WindowLiftsDef — the sequence g of functions of the assignments with values
// in the fields of the system lifts the value x of the contexts C: on a large
// set of indices g(i) is, at each assignment of C(i), a scalar congruent at
// the precision of the index to the lift of the residue x(i) takes there.
var WindowLiftsDef = windowLiftsDefThm{family.Define(registry.DefEntry{
	Name:  "WindowLiftsDef",
	Key:   "prop_f9170f178ff018a",
	Const: "window_lifts",
	Type: "window_system(D) → " +
		"(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀g:(D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀x:(D → (num → num) → num). " +
			"    window_lifts(S, C, g, x) ⇔ " +
			"    {i:D | " +
			"        ∀y:(num → num). " +
			"            y ∈ cone_assignments(C(i)) ⇒ " +
			"            g(i, y) ∈ window_field(S, i).carrier ∧ " +
			"            window_congruent(S, i, g(i, y), S.lift(i, x(i, y)))} ∈ " +
			"    S.filter",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowCongruentDef},
	Reading: "Such a scalar is integral and x(i, y) is its residue, so x is the " +
		"reduction of g. The lift the query is built on is λi. λy. S.lift(i, x(i, y)); " +
		"a lift may depend on the whole assignment, as the lift of a sum of values does.",
})}

// WindowSendDef — the contexts C with the powers of the lifted value g sent
// to the point B with the multiplier u: at each index the context with all
// the powers of u(i) · g(i) on a new leg at B.
var WindowSendDef = windowSendDefThm{family.Define(registry.DefEntry{
	Name:  "WindowSendDef",
	Key:   "prop_3748fa1b1d9ca753",
	Const: "window_send",
	Type: "window_system(D) → " +
		"(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"(D → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"(num → real) → " +
		"D → " +
		"cone_context(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀g:(D → (num → num) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀B:(num → real). " +
			"    window_send(S, C, g, u, B) = λi:D. power_send(window_field(S, i), C(i), g(i), u(i), B)",
	},
	Deps: []registry.EntryLike{WindowFieldDef},
	Reading: "With window_multiplier(S, u, s) the powers are sent at the score s. " +
		"Where the value that g lifts is tapped at a floor A, with the lift, the increase of " +
		"the cone value is, as a class, the increment of the query from A to B at that score.",
})}

// RescaledMultiplierDef — the sequence u is a multiplier of the rescaled
// system of rescaled valuation s: on a large set of pairs (b, n) the scalar
// u(b, n) is nonzero and its valuation is s / b.
var RescaledMultiplierDef = rescaledMultiplierDefThm{family.Define(registry.DefEntry{
	Name:  "RescaledMultiplierDef",
	Key:   "prop_d21cdb42820a65a8",
	Const: "rescaled_multiplier",
	Type: "window_system(prod(num, D)) → " +
		"(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀S:window_system(prod(num, D)). " +
			"∀u:(prod(num, D) → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀s:real. " +
			"    rescaled_multiplier(S, u, s) ⇔ " +
			"    {z:prod(num, D) | " +
			"        u(z) ∈ window_field(S, z).carrier ∧ " +
			"        u(z) ≠ window_field(S, z).zero ∧ " +
			"        &fst(z) * window_valuation(S, z, u(z)) = -s} ∈ " +
			"    S.filter",
	},
	Deps: []registry.EntryLike{WindowFieldDef, WindowValuationDef},
	Reading: "A query of the rescaled system with such a multiplier has, with s " +
		"> 0, the profile λξ. max(a, (ξ · B − s) / ξ(1)) in the rescaled coordinates.",
})}

// MomentumConeDef — the cone of momenta of the sector I: the points r · (s,
// 1) of the plane with the radius r ≥ 0 and the slope s in the sector.
var MomentumConeDef = momentumConeDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumConeDef",
	Key:   "prop_c2efaa2128346650",
	Const: "momentum_cone",
	Type:  "prod(real, real) → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). " +
			"    momentum_cone(I) = " +
			"    {ξ:num → real | ξ ∈ vec_plane ∧ &0 ≤ ξ(1) ∧ fst(I) * ξ(1) ≤ ξ(0) ∧ ξ(0) ≤ snd(I) * ξ(1)}",
	},
	Reading: "The radius of a momentum ξ is its vertical component ξ(1), and a " +
		"nonzero momentum of the cone has a positive radius and the direction of slope ξ(0) " +
		"/ ξ(1). The cone is closed under addition and contains the zero momentum. The " +
		"temperature of a site B at ξ is the inner product of ξ and B divided by the radius.",
})}

// CapacityMeasureDef — the capacity measure on the momenta of positive
// radius: the Bose measure of the punctured plane weighted by the radius.
var CapacityMeasureDef = capacityMeasureDefThm{family.Define(registry.DefEntry{
	Name:  "CapacityMeasureDef",
	Key:   "prop_573a42136fb3617d",
	Const: "capacity_measure",
	Type:  "set(num → real) → extended_nonneg_real",
	Equations: []string{
		"capacity_measure = " +
			"density_measure(vec_plane ∖ {λi:num. real_of_num(0)}, " +
			"    borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. real_of_num(0)})), " +
			"    bose_mass, " +
			"    λξ:(num → real). extended_of_real(ξ(1)))",
	},
	Reading: "The Bose measure is bose_mass, the measure on the nonzero momenta whose " +
		"integral of the positive part of ξ · v − s is the bound for sending powers over the " +
		"distance ‖v‖ at the score s. The weight is zero at the momenta of radius at most " +
		"zero. In the coordinates of slope and radius the capacity measure has a density " +
		"against dω · dr / r that is positive, continuous, one at the zero momentum and " +
		"decays exponentially; dω is the angular mass ds / (2 (1 + s²)^(3/2)) of sector_width.",
})}

// CapacityIntegralDef — the integral of the function h of the momentum
// against the capacity measure over the cone of the sector I.
var CapacityIntegralDef = capacityIntegralDefThm{family.Define(registry.DefEntry{
	Name:  "CapacityIntegralDef",
	Key:   "prop_92de1ab6e260c7e9",
	Const: "capacity_integral",
	Type:  "prod(real, real) → ((num → real) → real) → real",
	Equations: []string{
		"∀I:prod(real, real). ∀h:((num → real) → real). " +
			"    capacity_integral(I, h) = " +
			"    measure_integral(vec_plane ∖ {λi:num. real_of_num(0)}, " +
			"        borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. real_of_num(0)})), " +
			"        capacity_measure, " +
			"        λξ:(num → real). COND(ξ ∈ momentum_cone(I), h(ξ), &0))",
	},
	Deps: []registry.EntryLike{MomentumConeDef, CapacityMeasureDef},
	Reading: "At the rescaling index b the rescaled momentum ξ is b times the " +
		"inner one, so the integral of h against the capacity measure of the index " +
		"b in rescaled coordinates is capacity_integral(I, λξ. h(λk. &b * ξ(k))).",
})}

// WindowMeasureDef — the measure of windows on the momentum plane: the limit
// of the capacity measures of a rescaled system, with the density dω · dr / r
// in the coordinates of slope and radius.
var WindowMeasureDef = windowMeasureDefThm{family.Define(registry.DefEntry{
	Name:  "WindowMeasureDef",
	Key:   "prop_44d10be90926d0aa",
	Const: "window_measure",
	Type:  "set(num → real) → extended_nonneg_real",
	Equations: []string{
		"window_measure = " +
			"density_measure(vec_plane, " +
			"    borel_sets(euclidean_topology(2)), " +
			"    product_lebesgue(2), " +
			"    λξ:(num → real). extended_of_real(ξ(1) / (&2 * ‖ξ‖_2 ^ 3)))",
	},
	Reading: "Against the area of the plane the density is ξ(1) / (2 ‖ξ‖³) at the " +
		"momenta of positive radius and zero elsewhere. The measure is invariant under " +
		"dilations: the momenta of a sector I with radius between l and u have measure " +
		"ω(I) · log(u / l), ω(I) the angular mass sector_width(I, {depth_site(&1)}).",
})}

// WindowIntegralDef — the integral of the function h of the momentum against
// the measure of windows over the cone of the sector I.
var WindowIntegralDef = windowIntegralDefThm{family.Define(registry.DefEntry{
	Name:  "WindowIntegralDef",
	Key:   "prop_dbc4d97440c1b7d9",
	Const: "window_integral",
	Type:  "prod(real, real) → ((num → real) → real) → real",
	Equations: []string{
		"∀I:prod(real, real). ∀h:((num → real) → real). " +
			"    window_integral(I, h) = " +
			"    measure_integral(vec_plane, " +
			"        borel_sets(euclidean_topology(2)), " +
			"        window_measure, " +
			"        λξ:(num → real). COND(ξ ∈ momentum_cone(I), h(ξ), &0))",
	},
	Deps: []registry.EntryLike{MomentumConeDef, WindowMeasureDef},
})}

// MomentumProfileDef — f is a profile at the floor a on the sector I: on the
// momenta of positive radius of the cone of the sector it is a measurable
// function, bounded, at least a, and equal to a at all sufficiently small
// radii.
var MomentumProfileDef = momentumProfileDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumProfileDef",
	Key:   "prop_114c6ddd41ebaad3",
	Const: "momentum_profile",
	Type:  "prod(real, real) → real → ((num → real) → real) → bool",
	Equations: []string{
		"∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"    momentum_profile(I, a, f) ⇔ " +
			"    real_measurable(vec_plane, " +
			"        borel_sets(euclidean_topology(2)), " +
			"        λξ:(num → real). COND(ξ ∈ momentum_cone(I), f(ξ), a)) ∧ " +
			"    (∃M:real. ∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ a ≤ f(ξ) ∧ f(ξ) ≤ M) ∧ " +
			"    (∃δ:real. &0 < δ ∧ (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ ξ(1) < δ ⇒ f(ξ) = a))",
	},
	Deps: []registry.EntryLike{MomentumConeDef},
	Reading: "A profile is a function of the momentum, read on the cone of its sector only; " +
		"f(ξ) is the temperature at the momentum ξ. Two profiles equal almost everywhere have one " +
		"probe class. The profile of the query from the depth a to the point B at the score s is λξ. " +
		"max(a, (ξ · B − s) / ξ(1)), and a profile on a sector is a profile on each of its subsectors.",
})}

// MomentumWindowDef — f is a window at the floor a on the sector I: a profile
// equal to a outside a range l ≤ r ≤ u of radii with 0 < l < u.
var MomentumWindowDef = momentumWindowDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumWindowDef",
	Key:   "prop_3ac7f5c4182584f3",
	Const: "momentum_window",
	Type:  "prod(real, real) → real → ((num → real) → real) → bool",
	Equations: []string{
		"∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"    momentum_window(I, a, f) ⇔ " +
			"    momentum_profile(I, a, f) ∧ " +
			"    (∃l u:real. " +
			"        &0 < l ∧ " +
			"        l < u ∧ " +
			"        (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ (ξ(1) < l ∨ u < ξ(1)) ⇒ f(ξ) = a))",
	},
	Deps:    []registry.EntryLike{MomentumProfileDef},
	Reading: "In a rescaled system the radius of a window is the frequency.",
})}

// ProfileEnergyDef — the energy of the profile f at the momentum ξ: the
// radius times the temperature, zero at the zero momentum.
var ProfileEnergyDef = profileEnergyDefThm{family.Define(registry.DefEntry{
	Name:  "ProfileEnergyDef",
	Key:   "prop_cfb5b3603126fb9f",
	Const: "profile_energy",
	Type:  "((num → real) → real) → (num → real) → real",
	Equations: []string{
		"∀f:((num → real) → real). ∀ξ:(num → real). profile_energy(f, ξ) = ξ(1) * f(ξ)",
	},
	Reading: "The energy of a query at the point B and the score s is the greater of a " +
		"· r and ξ · B − s. The tests of energies read f at every momentum of the cone, so " +
		"they are stated for a function that is a profile pointwise, as momentum_profile asks.",
})}

// ProfileFamilyDef — W is a family of profile probes of the window system S:
// for every sector I, floor a and profile f at that floor on I, W(I, a, f) is
// a probe of the system on its rings with the port sector I, above the tap at
// a, whose capacity above that tap is the integral of f − a against the
// capacity measure; the directed defect of the probe of g given the probe of
// f is the integral of the positive part of g − f; maxima and minima of
// profiles give joins and meets; the join with the tap at a height h ≥ a is
// the probe at the floor h of the greater of f and h; restriction to a
// subsector gives the probe of the same profile there; vertical translation
// by t adds t to the floor and the profile; the pull by a scalar of valuation
// k is the probe of the greater of a and f − k / r; and the probe of the
// profile of a query is the query.
var ProfileFamilyDef = profileFamilyDefThm{family.Define(registry.DefEntry{
	Name:  "ProfileFamilyDef",
	Key:   "prop_e841a4049d735424",
	Const: "profile_family",
	Type: "window_system(D) → " +
		"(prod(real, real) → " +
		"    real → " +
		"    ((num → real) → real) → " +
		"    D → " +
		"    cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀W:(prod(real, real) → " +
			"        real → " +
			"        ((num → real) → real) → " +
			"        D → " +
			"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    profile_family(S, W) ⇔ " +
			"    (∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"        fst(I) < snd(I) ∧ momentum_profile(I, a, f) ⇒ " +
			"        window_probe_on(S, I, W(I, a, f)) ∧ " +
			"        window_below(S, window_tap(S, I, depth_site(a)), W(I, a, f)) ∧ " +
			"        ultra_equal(S.filter, " +
			"            window_capacity(S, W(I, a, f), depth_site(a)), " +
			"            λi:D. capacity_integral(I, λξ:(num → real). f(ξ) - a)) ∧ " +
			"        (∀g:((num → real) → real). " +
			"            momentum_profile(I, a, g) ⇒ " +
			"            ultra_equal(S.filter, " +
			"                window_defect(S, W(I, a, g), W(I, a, f)), " +
			"                λi:D. capacity_integral(I, λξ:(num → real). max(g(ξ) - f(ξ), &0))) ∧ " +
			"            window_equal(S, " +
			"                W(I, a, λξ:(num → real). max(f(ξ), g(ξ))), " +
			"                window_join(S, W(I, a, f), W(I, a, g))) ∧ " +
			"            window_equal(S, " +
			"                W(I, a, λξ:(num → real). min(f(ξ), g(ξ))), " +
			"                window_meet(S, W(I, a, f), W(I, a, g)))) ∧ " +
			"        (∀h:real. " +
			"            a ≤ h ⇒ " +
			"            window_equal(S, " +
			"                window_join(S, W(I, a, f), window_tap(S, I, depth_site(h))), " +
			"                W(I, h, λξ:(num → real). max(f(ξ), h)))) ∧ " +
			"        (∀J:prod(real, real). " +
			"            fst(J) < snd(J) ∧ sector_within(J, I) ⇒ " +
			"            window_equal(S, λi:D. probe_restrict(W(I, a, f, i), J), W(J, a, f))) ∧ " +
			"        (∀t:real. " +
			"            window_equal(S, " +
			"                λi:D. probe_translate(W(I, a, f, i), depth_site(t)), " +
			"                W(I, a + t, λξ:(num → real). f(ξ) + t))) ∧ " +
			"        (∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). ∀k:real. " +
			"            window_scalar(S, c, k) ⇒ " +
			"            window_equal(S, " +
			"                window_pull(S, c, depth_site(a), W(I, a, f)), " +
			"                W(I, a, λξ:(num → real). max(a, f(ξ) - k / ξ(1)))))) ∧ " +
			"    (∀I:prod(real, real). " +
			"    ∀a s:real. " +
			"    ∀B:(num → real). " +
			"    ∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"        fst(I) < snd(I) ∧ B ∈ vec_plane ∧ &0 < s ∧ window_multiplier(S, u, s) ⇒ " +
			"        window_equal(S, " +
			"            W(I, a, λξ:(num → real). max(a, (dot⟨2⟩(real_add, real_mul, ξ, B) - s) / ξ(1))), " +
			"            window_query(S, I, u, depth_site(a), B)))",
	},
	Deps: []registry.EntryLike{
		WindowProbeOnDef,
		WindowBelowDef,
		WindowEqualDef,
		WindowTapDef,
		WindowJoinDef,
		WindowMeetDef,
		WindowPullDef,
		WindowCapacityDef,
		WindowDefectDef,
		WindowQueryDef,
		WindowScalarDef,
		WindowMultiplierDef,
		CapacityIntegralDef,
		MomentumProfileDef,
	},
	Reading: "Equality is equality of probe classes, each below the other in the order of the " +
		"limit, and the numerical identities are identities of classes of sequences. These are the rules " +
		"of the profile theorem. They determine the family up to equality of classes: the queries fix it " +
		"on the profiles nonincreasing in 1 / r by joins, meets and limits in the distance of probes, " +
		"which the defect formula makes the distance of profiles in the mean; the scalar and floor rules " +
		"fix it on the radial profiles; and restriction to the pieces of a sector fixes the rest.",
})}

// ProfileProbeDef — the probes of the profiles of a window system: a chosen
// family of profile probes, so that profile_probe(S, I, a, f) is the probe of
// the profile f at the floor a on the sector I, a sequence of probes on the
// indices.
var ProfileProbeDef = profileProbeDefThm{family.Define(registry.DefEntry{
	Name:  "ProfileProbeDef",
	Key:   "prop_2855fbea81e51723",
	Const: "profile_probe",
	Type: "window_system(D) → " +
		"(prod(real, real) → " +
		"    real → " +
		"    ((num → real) → real) → " +
		"    D → " +
		"    cone_probe(set(prod((num → num) → complex, (num → num) → complex))))",
	Equations: []string{
		"∀S:window_system(D). " +
			"    profile_probe(S) = " +
			"    εW:(prod(real, real) → " +
			"            real → " +
			"            ((num → real) → real) → " +
			"            D → " +
			"            cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        profile_family(S, W)",
	},
	Deps: []registry.EntryLike{ProfileFamilyDef},
	Reading: "In a local limit system a family exists and any two have the same classes. " +
		"Reading the profile f at the floor a on a value x is attaching profile_probe(S, I, a, f) " +
		"at x, and supply of the profile is window_supplied(S, C, profile_probe(S, I, a, f), x).",
})}

// WindowProbeDef — the probe of the window f at the floor a on the sector I
// in the rescaled system of the sequence Z: at the pair (b, n) the probe, at
// the index n of Z(b), of the profile f read in the rescaled coordinates, in
// which the momentum ξ of Z(b) is the momentum b · ξ.
var WindowProbeDef = windowProbeDefThm{family.Define(registry.DefEntry{
	Name:  "WindowProbeDef",
	Key:   "prop_cfe97b7af627c5d5",
	Const: "window_probe",
	Type: "(num → window_system(D)) → " +
		"prod(real, real) → " +
		"real → " +
		"((num → real) → real) → " +
		"prod(num, D) → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀Z:(num → window_system(D)). ∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"    window_probe(Z, I, a, f) = " +
			"    λz:prod(num, D). " +
			"        profile_probe(Z(fst(z)), " +
			"            I, " +
			"            a, " +
			"            λξ:(num → real). f(λk:num. real_of_num(fst(z)) * ξ(k)), " +
			"            snd(z))",
	},
	Deps: []registry.EntryLike{ProfileProbeDef},
	Reading: "It is a sequence of probes on the indices of rescaled_system(V, Z), for every " +
		"outer ultrafilter V. Its capacities and defects are integrals against window_measure.",
})}

// VerticalQueryExpressionDef — F is a vertical query expression at the floor
// a with the function f: a finite expression, by joins and meets, in the
// queries from the depth a to the depths b at the scores s, f being the same
// expression, by maxima and minima, in the functions a ∨ (b − s / r).
var VerticalQueryExpressionDef = verticalQueryExpressionDefThm{family.Define(registry.DefEntry{
	Name:  "VerticalQueryExpressionDef",
	Key:   "prop_cec0b27c11da7c1b",
	Const: "vertical_query_expression",
	Type: "window_system(D) → " +
		"prod(real, real) → " +
		"real → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"((num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f:((num → real) → real). " +
			"    vertical_query_expression(S, I, a, F, f) ⇔ " +
			"    ∀P:((D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
			"            ((num → real) → real) → " +
			"            bool). " +
			"        (∀b s:real. ∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"            &0 < s ∧ window_multiplier(S, u, s) ⇒ " +
			"            P(window_query(S, I, u, depth_site(a), depth_site(b)), " +
			"                λξ:(num → real). max(a, b - s / ξ(1)))) ∧ " +
			"        (∀G₁ G₂:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        ∀g₁ g₂:((num → real) → real). " +
			"            P(G₁, g₁) ∧ P(G₂, g₂) ⇒ " +
			"            P(window_join(S, G₁, G₂), λξ:(num → real). max(g₁(ξ), g₂(ξ))) ∧ " +
			"            P(window_meet(S, G₁, G₂), λξ:(num → real). min(g₁(ξ), g₂(ξ)))) ⇒ " +
			"        P(F, f)",
	},
	Deps: []registry.EntryLike{WindowMultiplierDef, WindowQueryDef, WindowJoinDef, WindowMeetDef},
	Reading: "It is the least relation between sequences of probes and functions of the " +
		"momentum that holds of each vertical query with its clipped line and is closed under the " +
		"two operations. The function depends on the radius only and is nonincreasing in 1 / r.",
})}

// WindowPlaceDef — the place of a point z of a price system above p, as a
// valuation ring of the algebraic numbers: the one whose maximal ideal meets
// the integers of every number field in the prime the point has there.
var WindowPlaceDef = windowPlaceDefThm{family.Define(registry.DefEntry{
	Name:  "WindowPlaceDef",
	Key:   "prop_19ce37e62fabb0c5",
	Const: "window_place",
	Type:  "num → prod(set(complex), site_tensor(complex, num → real) → real) → set(complex)",
	Equations: []string{
		"∀p:num. ∀z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"    window_place(p, z) = " +
			"    εO:set(complex). " +
			"        algebraic_valuation_ring(p, O) ∧ " +
			"        (∀K:field_ops(complex). " +
			"            nf_host(K) ⇒ place_ideal(O) ∩ nf_integers(K).carrier = fst(z) ∩ K.carrier)",
	},
	Reading: "At the index i of a window system the place is window_place(p, " +
		"S.point(i)). An algebraic number is integral at the place when it lies in " +
		"this ring, and has positive valuation when it lies in its ideal place_ideal.",
})}

// ResidueLabelsDef — L is a set of residue labels for the field of m elements
// at the place O above p, m a positive power of p: m algebraic numbers
// integral at the place, with pairwise distinct residues in the residue
// field, each residue fixed by the m-th power.
var ResidueLabelsDef = residueLabelsDefThm{family.Define(registry.DefEntry{
	Name:  "ResidueLabelsDef",
	Key:   "prop_1fa62243fc4d4af",
	Const: "residue_labels",
	Type:  "num → set(complex) → num → set(complex) → bool",
	Equations: []string{
		"∀p:num. ∀O:set(complex). ∀m:num. ∀L:set(complex). " +
			"    residue_labels(p, O, m, L) ⇔ " +
			"    (∃v:num. 0 < v ∧ m = p ^ v) ∧ " +
			"    L ⊆ O ∧ " +
			"    finite(L) ∧ " +
			"    card(L) = m ∧ " +
			"    (∀x:complex. " +
			"        x ∈ L ⇒ monoid_pow(complex_mul, complex_of_real(&1), x, m) - x ∈ place_ideal(O)) ∧ " +
			"    (∀x y:complex. x ∈ L ∧ y ∈ L ∧ x ≠ y ⇒ x - y ∉ place_ideal(O))",
	},
	Reading: "The residues of the labels are then the m elements of the subfield of order m of " +
		"the residue field, one label for each. The labels need not be multiplicative representatives.",
})}

// TeichmullerLabelsDef — the Teichmüller lifts for the field of m elements:
// the roots of X^m − X in the complex numbers, zero and the roots of unity of
// order dividing m − 1.
var TeichmullerLabelsDef = teichmullerLabelsDefThm{family.Define(registry.DefEntry{
	Name:  "TeichmullerLabelsDef",
	Key:   "prop_493fae69d8c3f951",
	Const: "teichmuller_labels",
	Type:  "num → set(complex)",
	Equations: []string{
		"∀m:num. " +
			"    teichmuller_labels(m) = {x:complex | monoid_pow(complex_mul, complex_of_real(&1), x, m) = x}",
	},
	Reading: "The Teichmüller lift of a residue of the subfield of order m, at a place " +
		"above the prime of which m is a power, is the one of these roots with that residue.",
})}

// WindowLettersDef — the letters of a set L of algebraic numbers at the index
// i: the residues of its elements in the ring of the index.
var WindowLettersDef = windowLettersDefThm{family.Define(registry.DefEntry{
	Name:  "WindowLettersDef",
	Key:   "prop_8f784af4a5954f23",
	Const: "window_letters",
	Type:  "window_system(D) → D → set(complex) → set(num)",
	Equations: []string{
		"∀S:window_system(D). ∀i:D. ∀L:set(complex). " +
			"    window_letters(S, i, L) = {window_residue(S, i, window_constant(S, i, x)) | x | x ∈ L}",
	},
	Deps: []registry.EntryLike{WindowResidueDef, WindowConstantDef},
	Reading: "For a set of residue labels these are the residue labels as " +
		"elements of the ring, distinct on a large set of indices; a value takes " +
		"its values in the labels when its values at the index i lie in this set, " +
		"and a fresh variable ranging over the labels has this set for alphabet.",
})}

// MomentumBandDef — the band of the sector I from the radius l to m times l:
// the momenta of the cone whose radius r satisfies l ≤ r < m · l.
var MomentumBandDef = momentumBandDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumBandDef",
	Key:   "prop_ba5ea169370acf4b",
	Const: "momentum_band",
	Type:  "prod(real, real) → real → num → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). ∀l:real. ∀m:num. " +
			"    momentum_band(I, l, m) = {ξ:num → real | ξ ∈ momentum_cone(I) ∧ l ≤ ξ(1) ∧ ξ(1) < &m * l}",
	},
	Deps: []registry.EntryLike{MomentumConeDef},
	Reading: "It is one period of the dilation by m and " +
		"has the measure ω(I) · log m under window_measure.",
})}

// WindowRectangleDef — the rectangle of height h on the set E of momenta at
// the floor a: the function equal to h on E and to a elsewhere.
var WindowRectangleDef = windowRectangleDefThm{family.Define(registry.DefEntry{
	Name:  "WindowRectangleDef",
	Key:   "prop_421244a582168e00",
	Const: "window_rectangle",
	Type:  "real → real → set(num → real) → (num → real) → real",
	Equations: []string{
		"∀a h:real. ∀E:set(num → real). window_rectangle(a, h, E) = λξ:(num → real). COND(ξ ∈ E, h, a)",
	},
	Reading: "It is a window on a sector when h ≥ a and E meets the cone of the " +
		"sector in a measurable set whose radii lie in a compact range of positive numbers.",
})}

// WindowQuotientMapDef — the projection of the ring of the index i onto its
// quotient by the multiples of p^L, on letters: a residue is sent to a chosen
// residue of its class, the same for every residue of the class.
var WindowQuotientMapDef = windowQuotientMapDefThm{family.Define(registry.DefEntry{
	Name:  "WindowQuotientMapDef",
	Key:   "prop_f6027de2c30e810d",
	Const: "window_quotient_map",
	Type:  "window_system(D) → num → num → D → num → num",
	Equations: []string{
		"∀S:window_system(D). ∀p L:num. ∀i:D. " +
			"    window_quotient_map(S, p, L, i) = " +
			"    λx:num. εy:num. " +
			"        y ∈ S.ring(i).carrier ∧ " +
			"        (∃w:num. " +
			"            w ∈ S.ring(i).carrier ∧ " +
			"            S.ring(i).sub(y, x) = S.ring(i).mul(integer_map(S.ring(i), int_of_num(p ^ L)), w))",
	},
	Reading: "Two residues have one image exactly when their difference " +
		"is p^L times a residue, and the image of a residue lies in its class. " +
		"The image of the ring is a set of representatives of the quotient.",
})}

// WindowQuotientDef — the additive group of the quotient of the ring of the
// index i by the multiples of p^L, on letters: its elements are the chosen
// representatives of the classes, added as residues and projected.
var WindowQuotientDef = windowQuotientDefThm{family.Define(registry.DefEntry{
	Name:  "WindowQuotientDef",
	Key:   "prop_63c61b4e3b6d7b6c",
	Const: "window_quotient",
	Type:  "window_system(D) → num → num → D → group_ops(num)",
	Equations: []string{
		"∀S:window_system(D). ∀p L:num. ∀i:D. " +
			"    window_quotient(S, p, L, i) = " +
			"    mk_group(λx:num. λy:num. window_quotient_map(S, p, L, i, S.ring(i).add(x, y)), " +
			"        window_quotient_map(S, p, L, i, S.ring(i).zero), " +
			"        λx:num. window_quotient_map(S, p, L, i, S.ring(i).neg(x)), " +
			"        image(window_quotient_map(S, p, L, i), S.ring(i).carrier))",
	},
	Deps: []registry.EntryLike{WindowQuotientMapDef},
	Reading: "The projection window_quotient_map(S, p, L, i) is a homomorphism " +
		"of the additive group of the ring onto it, with kernel the multiples of p^L.",
})}

// WindowDescendedDef — the descent of the probe F of the system to the
// quotients of its rings by the multiples of p^L, at the floor a: a chosen
// probe on the quotients whose pull along the projections is F.
var WindowDescendedDef = windowDescendedDefThm{family.Define(registry.DefEntry{
	Name:  "WindowDescendedDef",
	Key:   "prop_58edb6f97a13e6ac",
	Const: "window_descended",
	Type: "window_system(D) → " +
		"num → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex))))",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀p L:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    window_descended(S, p, L, I, a, F) = " +
			"    εG:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        probe_limit_descent(S.filter, " +
			"            window_field(S), " +
			"            window_valuation(S), " +
			"            window_price(S), " +
			"            window_group(S), " +
			"            window_quotient(S, p, L), " +
			"            window_quotient_map(S, p, L), " +
			"            I, " +
			"            a, " +
			"            F, " +
			"            G)",
	},
	Deps: []registry.EntryLike{
		WindowQuotientDef,
		WindowFieldDef,
		WindowValuationDef,
		WindowPriceDef,
		WindowGroupDef,
	},
	Reading: "It is read where F descends. In a rescaled system at a positive " +
		"scale κ a window f at the floor a with r · (f − a) ≤ L · κ · log p descends.",
})}

// WindowResidueFieldDef — the additive group of the field of m elements
// inside the quotient of the ring of the index i by the multiples of p: the
// classes of the Teichmüller lifts.
var WindowResidueFieldDef = windowResidueFieldDefThm{family.Define(registry.DefEntry{
	Name:  "WindowResidueFieldDef",
	Key:   "prop_5e4b174afe0469f",
	Const: "window_residue_field",
	Type:  "window_system(D) → num → num → D → group_ops(num)",
	Equations: []string{
		"∀S:window_system(D). ∀p m:num. ∀i:D. " +
			"    window_residue_field(S, p, m, i) = " +
			"    mk_group(window_quotient(S, p, 1, i).mul, " +
			"        window_quotient(S, p, 1, i).one, " +
			"        window_quotient(S, p, 1, i).inv, " +
			"        {window_quotient_map(S, p, 1, i, window_residue(S, i, window_constant(S, i, x))) | " +
			"            x | " +
			"            x ∈ teichmuller_labels(m)})",
	},
	Deps: []registry.EntryLike{
		WindowQuotientDef,
		WindowQuotientMapDef,
		WindowResidueDef,
		WindowConstantDef,
		TeichmullerLabelsDef,
	},
	Reading: "For m a positive power of p, in a system of positive scale, the Teichmüller " +
		"lifts add modulo p as the residues do, so on a large set of indices this is a subgroup " +
		"of the quotient of order m, the image of the field under the embedding the lifts induce.",
})}

// TeichmullerLiftDef — the Teichmüller lift of the element y of the field of
// m elements at the index i: the root of X^m − X whose class in the quotient
// of the ring by the multiples of p is y.
var TeichmullerLiftDef = teichmullerLiftDefThm{family.Define(registry.DefEntry{
	Name:  "TeichmullerLiftDef",
	Key:   "prop_1c9ab271ba557a8d",
	Const: "teichmuller_lift",
	Type:  "window_system(D) → num → num → D → num → complex",
	Equations: []string{
		"∀S:window_system(D). ∀p m:num. ∀i:D. ∀y:num. " +
			"    teichmuller_lift(S, p, m, i, y) = " +
			"    εx:complex. " +
			"        x ∈ teichmuller_labels(m) ∧ " +
			"        window_quotient_map(S, p, 1, i, window_residue(S, i, window_constant(S, i, x))) = y",
	},
	Deps: []registry.EntryLike{
		WindowQuotientMapDef,
		WindowResidueDef,
		WindowConstantDef,
		TeichmullerLabelsDef,
	},
})}

// FieldProbeDef — the probe on the field of m elements of a probe F of the
// system that descends modulo p, at the floor a: the pull, along the
// inclusion of the field in the quotient of the ring by the multiples of p,
// of the descent of F.
var FieldProbeDef = fieldProbeDefThm{family.Define(registry.DefEntry{
	Name:  "FieldProbeDef",
	Key:   "prop_1820be56f124a866",
	Const: "field_probe",
	Type: "window_system(D) → " +
		"num → " +
		"num → " +
		"prod(real, real) → " +
		"real → " +
		"(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))) → " +
		"D → " +
		"cone_probe(set(prod((num → num) → complex, (num → num) → complex)))",
	Equations: []string{
		"∀S:window_system(D). " +
			"∀p m:num. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    field_probe(S, p, m, I, a, F) = " +
			"    λi:D. " +
			"        probe_pull(window_field(S, i), " +
			"            λx:num. x, " +
			"            window_residue_field(S, p, m, i), " +
			"            depth_site(a), " +
			"            window_descended(S, p, 1, I, a, F, i))",
	},
	Deps: []registry.EntryLike{WindowDescendedDef, WindowResidueFieldDef, WindowFieldDef},
	Reading: "For a window f of a rescaled system at the floor a with r · (f − a) ≤ κ · " +
		"log p it is field_probe(rescaled_system(V, Z), p, m, I, a, window_probe(Z, I, a, f)).",
})}

// PeriodicMaximumDef — the periodic maximum of the function f of the momentum
// for the dilation by m: at ξ the greatest of the values of f at the momenta
// m^j · ξ, j an integer.
var PeriodicMaximumDef = periodicMaximumDefThm{family.Define(registry.DefEntry{
	Name:  "PeriodicMaximumDef",
	Key:   "prop_5b20ae54f539f002",
	Const: "periodic_maximum",
	Type:  "num → ((num → real) → real) → (num → real) → real",
	Equations: []string{
		"∀m:num. ∀f:((num → real) → real). " +
			"    periodic_maximum(m, f) = " +
			"    λξ:(num → real). " +
			"        sup({y:real | ∃j:num. y = f(λk:num. &m ^ j * ξ(k)) ∨ y = f(λk:num. ξ(k) / &m ^ j)})",
	},
	Reading: "For a window only finitely many of these values exceed the floor on a " +
		"band, and the maximum is periodic in the logarithm of the radius with the period log m.",
})}

// TentWindowDef — the tent at the temperature T with the floor a and the
// scores A and B: the radial function equal, at the radius r, to the greatest
// of a and the least of T − A / r and −T + B / r.
var TentWindowDef = tentWindowDefThm{family.Define(registry.DefEntry{
	Name:  "TentWindowDef",
	Key:   "prop_4f617ef23e98e982",
	Const: "tent_window",
	Type:  "real → real → real → real → (num → real) → real",
	Equations: []string{
		"∀T a A B:real. " +
			"    tent_window(T, a, A, B) = λξ:(num → real). max(a, min(T - A / ξ(1), -T + B / ξ(1)))",
	},
	Reading: "It is read at T > 0, −T < a < T and positive scores, and " +
		"rises above its floor exactly where A / (T − a) < r < B / (T + a).",
})}

// SensorAlphabetDef — Q is a sensor alphabet for the finite nonempty set P of
// primes at the rescaling index b, with the slot sizes m(p), the slots e and
// the numerical value w: m(p) is a power of p, at least 2, between b² and p ·
// b²; the letters of Q are the tuples of one symbol e(c, p) < m(p) for each
// prime p of P; and each slot assigns to m(p) − 1 of its symbols the distinct
// roots of unity of order dividing m(p) − 1 and to the last a second copy of
// one, the value of a letter being the product of the values of its slots.
var SensorAlphabetDef = sensorAlphabetDefThm{family.Define(registry.DefEntry{
	Name:  "SensorAlphabetDef",
	Key:   "prop_4fe4dc39c6d9028a",
	Const: "sensor_alphabet",
	Type:  "set(num) → num → (num → num) → set(num) → (num → num → num) → (num → complex) → bool",
	Equations: []string{
		"∀P:set(num). ∀b:num. ∀m:(num → num). ∀Q:set(num). ∀e:(num → num → num). ∀w:(num → complex). " +
			"    sensor_alphabet(P, b, m, Q, e, w) ⇔ " +
			"    finite(P) ∧ " +
			"    P ≠ ∅ ∧ " +
			"    (∀p:num. " +
			"        p ∈ P ⇒ " +
			"        nat_prime(p) ∧ (∃v:num. m(p) = p ^ v) ∧ b ^ 2 ≤ m(p) ∧ m(p) ≤ p * b ^ 2 ∧ 2 ≤ m(p)) ∧ " +
			"    (∀c p:num. c ∈ Q ∧ p ∈ P ⇒ e(c, p) < m(p)) ∧ " +
			"    (∀g:(num → num). " +
			"        (∀p:num. p ∈ P ⇒ g(p) < m(p)) ⇒ ∃c:num. c ∈ Q ∧ (∀p:num. p ∈ P ⇒ e(c, p) = g(p))) ∧ " +
			"    (∀c d:num. c ∈ Q ∧ d ∈ Q ∧ (∀p:num. p ∈ P ⇒ e(c, p) = e(d, p)) ⇒ c = d) ∧ " +
			"    (∃σ:(num → num → complex). " +
			"        (∀p:num. " +
			"            p ∈ P ⇒ " +
			"            (∀j:num. " +
			"                j < m(p) - 1 ⇒ " +
			"                monoid_pow(complex_mul, complex_of_real(&1), σ(p, j), m(p) - 1) = " +
			"                complex_of_real(&1)) ∧ " +
			"            (∀j l:num. j < l ∧ l < m(p) - 1 ⇒ σ(p, j) ≠ σ(p, l)) ∧ " +
			"            σ(p, m(p) - 1) = complex_of_real(&1)) ∧ " +
			"        (∀c:num. " +
			"            c ∈ Q ⇒ " +
			"            w(c) = module_sum(complex_mul, complex_of_real(&1), P, λp:num. σ(p, e(c, p)))))",
	},
	Reading: "A tap of the letter records the whole tuple, the two " +
		"copies of one included. The alphabet has the product of the m(p) " +
		"for size, and every numerical value has modulus one at every place.",
})}

// SensorContextDef — the context C with a sensor on the input x: a fresh
// variable, the seed, of the sector I ranging over the alphabet Q and tapped
// at the depth −T, and one more leg at the depth T with the first k powers of
// u · (x + d · c · w), w the numerical value of the seed in the field.
var SensorContextDef = sensorContextDefThm{family.Define(registry.DefEntry{
	Name:  "SensorContextDef",
	Key:   "prop_e162dbc1ebc51fb",
	Const: "sensor_context",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"prod(real, real) → " +
		"real → " +
		"set(num) → " +
		"(num → A) → " +
		"A → " +
		"A → " +
		"((num → num) → A) → " +
		"((num → num) → A) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀I:prod(real, real). " +
			"∀T:real. " +
			"∀Q:set(num). " +
			"∀w:(num → A). " +
			"∀u d:A. " +
			"∀x c:((num → num) → A). " +
			"∀k:num. " +
			"    sensor_context(K, C, I, T, Q, w, u, d, x, c, k) = " +
			"    power_send_first(K, " +
			"        cone_product(K, C, cone_label(K, Q, I, 1, λj:num. depth_site(-T))), " +
			"        λy:(num → num). " +
			"            K.add(x(λi:num. COND(i < C.arity, y(i), 0)), " +
			"                K.mul(K.mul(d, c(λi:num. COND(i < C.arity, y(i), 0))), w(y(C.arity)))), " +
			"        u, " +
			"        depth_site(T), " +
			"        k)",
	},
	Reading: "The seed is the variable C.arity and x and c are functions of the " +
		"old variables. The source takes k = b², the multipliers u and d of the inner " +
		"valuations A / b and B / b, and c a unit, usually one. The change in cone " +
		"value due to the sensor is the cone value of this context less that of C.",
})}

// SensorSeedCapacityDef — the capacity, at the rescaling index b, of the
// query from the depth −T to the depth T at the rescaled score s on the
// sector I: the integral of the positive part of 2T − s / r against the
// capacity measure of the index b, written in the inner momentum.
var SensorSeedCapacityDef = sensorSeedCapacityDefThm{family.Define(registry.DefEntry{
	Name:  "SensorSeedCapacityDef",
	Key:   "prop_bd8c30b009b0090a",
	Const: "sensor_seed_capacity",
	Type:  "prod(real, real) → real → real → num → real",
	Equations: []string{
		"∀I:prod(real, real). ∀T s:real. ∀b:num. " +
			"    sensor_seed_capacity(I, T, s, b) = " +
			"    capacity_integral(I, λξ:(num → real). max(&2 * T - s / (&b * ξ(1)), &0))",
	},
	Deps: []registry.EntryLike{CapacityIntegralDef},
})}

// SensorBaselineDef — the baseline of a sensor at the rescaling index b with
// the total score s and an alphabet of n letters: the capacity of the query
// from −T to T, less T times the angular mass of the sector times log n, the
// negative of which is the cone value of the seed's tap at −T.
var SensorBaselineDef = sensorBaselineDefThm{family.Define(registry.DefEntry{
	Name:  "SensorBaselineDef",
	Key:   "prop_f12f61af5c980eac",
	Const: "sensor_baseline",
	Type:  "prod(real, real) → real → real → num → num → real",
	Equations: []string{
		"∀I:prod(real, real). ∀T s:real. ∀b n:num. " +
			"    sensor_baseline(I, T, s, b, n) = " +
			"    sensor_seed_capacity(I, T, s, b) - T * sector_width(I, {depth_site(&1)}) * log(&n)",
	},
	Deps: []registry.EntryLike{SensorSeedCapacityDef},
	Reading: "Both terms may grow with b; they are kept as " +
		"a sequence and differences are taken before the limit.",
})}

// SensorBoundDef — the bound for a sensor at full capacity: the baseline at
// the total score A + B plus the capacity of the tent with the floor a and
// the scores A and B.
var SensorBoundDef = sensorBoundDefThm{family.Define(registry.DefEntry{
	Name:  "SensorBoundDef",
	Key:   "prop_d8149644c1872a3d",
	Const: "sensor_bound",
	Type:  "prod(real, real) → real → real → real → real → num → num → real",
	Equations: []string{
		"∀I:prod(real, real). ∀T A B a:real. ∀b n:num. " +
			"    sensor_bound(I, T, A, B, a, b, n) = " +
			"    sensor_baseline(I, T, A + B, b, n) + " +
			"    window_integral(I, λξ:(num → real). tent_window(T, a, A, B, ξ) - a)",
	},
	Deps: []registry.EntryLike{SensorBaselineDef, WindowIntegralDef, TentWindowDef},
})}

// WindowQuotientRingDef — the quotient of the ring of the index i by the
// multiples of q^L, as a ring on letters: the chosen representatives of the
// classes, added and multiplied as residues and projected.
var WindowQuotientRingDef = windowQuotientRingDefThm{family.Define(registry.DefEntry{
	Name:  "WindowQuotientRingDef",
	Key:   "prop_6b3864fd99cbd4e2",
	Const: "window_quotient_ring",
	Type:  "window_system(D) → num → num → D → ring_ops(num)",
	Equations: []string{
		"∀S:window_system(D). ∀q L:num. ∀i:D. " +
			"    window_quotient_ring(S, q, L, i) = " +
			"    mk_ring(λx:num. λy:num. window_quotient_map(S, q, L, i, S.ring(i).add(x, y)), " +
			"        window_quotient_map(S, q, L, i, S.ring(i).zero), " +
			"        λx:num. window_quotient_map(S, q, L, i, S.ring(i).neg(x)), " +
			"        λx:num. λy:num. window_quotient_map(S, q, L, i, S.ring(i).mul(x, y)), " +
			"        window_quotient_map(S, q, L, i, S.ring(i).one), " +
			"        λx:num. λy:num. window_quotient_map(S, q, L, i, S.ring(i).sub(x, y)), " +
			"        image(window_quotient_map(S, q, L, i), S.ring(i).carrier))",
	},
	Reading: "Its additive group is window_quotient(S, q, L, i), and the projection " +
		"window_quotient_map(S, q, L, i) is a homomorphism of rings onto it. With q the " +
		"prime of the system and L = 1 it is the ring over which the frame is built.",
})}

// MomentumEnergySlabDef — the function of constant energy e above the floor a
// on the radii from l to u: a + e / r at the momenta of radius l ≤ r < u, and
// a elsewhere.
var MomentumEnergySlabDef = momentumEnergySlabDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumEnergySlabDef",
	Key:   "prop_5663da1135a35280",
	Const: "momentum_energy_slab",
	Type:  "real → real → real → real → (num → real) → real",
	Equations: []string{
		"∀a e l u:real. " +
			"    momentum_energy_slab(a, e, l, u) = " +
			"    λξ:(num → real). COND(l ≤ ξ(1) ∧ ξ(1) < u, a + e / ξ(1), a)",
	},
	Reading: "With 0 < l < u and e ≥ 0 it is a window on every sector. The integral of " +
		"momentum_energy_slab(&0, κ, l, u) against the measure of windows over a sector is the " +
		"angular mass of the sector times the integral of du / u² over the relative frequencies.",
})}

// MomentumOrbitSimpleDef — the function f rises above the floor a at most
// once on each orbit of the dilation by q in the cone of the sector I.
var MomentumOrbitSimpleDef = momentumOrbitSimpleDefThm{family.Define(registry.DefEntry{
	Name:  "MomentumOrbitSimpleDef",
	Key:   "prop_e9e7c90d13c3eab8",
	Const: "momentum_orbit_simple",
	Type:  "num → prod(real, real) → real → ((num → real) → real) → bool",
	Equations: []string{
		"∀q:num. ∀I:prod(real, real). ∀a:real. ∀f:((num → real) → real). " +
			"    momentum_orbit_simple(q, I, a, f) ⇔ " +
			"    ∀ξ:(num → real). ∀j:num. " +
			"        ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ 0 < j ∧ a < f(ξ) ⇒ f(λk:num. &q ^ j * ξ(k)) ≤ a",
	},
	Reading: "A window supported on the radii l ≤ r < q · l is simple for q.",
})}
