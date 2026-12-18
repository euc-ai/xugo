// definitions.go — the chapter's definitional layer: a map applied to every
// entry of a tensor, the coefficient of a polynomial tensor at a monomial,
// the Gauss valuation with real weights on polynomials and on rational
// functions, the normalized maximum over the coefficients of a tensor power,
// what an extension of a functional to the rational functions is, the
// extension the coefficients of tensor powers select, the functionals of the
// adelic comparison it is taken at, and a context with polynomial entries
// read over the rational functions.

package gauss_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteEntryMapDef — the tensor T with the map φ applied to every
// coefficient: the labels of T, and at a choice of labels the image under φ
// of T's coefficient.
var SiteEntryMapDef = siteEntryMapDefThm{family.Define(registry.DefEntry{
	Name:  "SiteEntryMapDef",
	Key:   "prop_d9da82c0c419e95d",
	Const: "site_entry_map",
	Type:  "(A → C) → site_tensor(A, B) → site_tensor(C, B)",
	Equations: []string{
		"∀φ:(A → C). ∀T:site_tensor(A, B). " +
			"    site_entry_map(φ, T) = site_tensor_of(T.labels, λy:(B → num → num). φ(T.coeff(y)))",
	},
	Reading: "A map that sends zero to zero and a ring's carrier into another's sends the " +
		"tensors over the first ring on a set of sites to tensors over the second on the same sites.",
})}

// GaussCoefficientDef — the coefficient of a tensor with polynomial entries
// at the monomial m: the tensor whose entries are the coefficients at m of
// the entries.
var GaussCoefficientDef = gaussCoefficientDefThm{family.Define(registry.DefEntry{
	Name:  "GaussCoefficientDef",
	Key:   "prop_4e3d2bbab67d199c",
	Const: "gauss_coefficient",
	Type:  "(num → num) → site_tensor((num → num) → A, B) → site_tensor(A, B)",
	Equations: []string{
		"∀m:(num → num). ∀T:site_tensor((num → num) → A, B). " +
			"    gauss_coefficient(m, T) = site_entry_map(λc:((num → num) → A). c(m), T)",
	},
	Deps: []registry.EntryLike{SiteEntryMapDef},
})}

// GaussPolynomialValueDef — the Gauss value, with the weights w on the
// first d variables, of the polynomial c over the field F: the greatest, over
// the monomials m with a nonzero coefficient, of the value of the coefficient
// less the weight of m, the sum of w(i) times the exponent of the variable i.
// The value of a scalar is the functional p at the scalar as a tensor.
var GaussPolynomialValueDef = gaussPolynomialValueDefThm{family.Define(registry.DefEntry{
	Name:  "GaussPolynomialValueDef",
	Key:   "prop_b30e286006918db5",
	Const: "gauss_polynomial_value",
	Type: "field_ops(A) → " +
		"num → " +
		"(site_tensor(A, num → real) → real) → " +
		"(num → real) → " +
		"((num → num) → A) → " +
		"real",
	Equations: []string{
		"∀F:field_ops(A). " +
			"∀d:num. " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀w:(num → real). " +
			"∀c:((num → num) → A). " +
			"    gauss_polynomial_value(F, d, p, w, c) = " +
			"    sup({p(site_scalar⟨A:A, B:num → real⟩(field_ring(F), c(m))) - Σ_{i<d} w(i) * &m(i) | " +
			"            m:(num → num) | " +
			"            c(m) ≠ F.zero})",
	},
	Reading: "The value is the negative of a valuation, as the value of a tensor functional " +
		"on scalars is: a variable of weight s has value −s. For a tensor functional p of F with " +
		"the valuation −ν the value of a nonzero scalar a is ν(a). The zero polynomial has no value.",
})}

// GaussValuationDef — the Gauss value of a rational function in d variables:
// the Gauss value of a numerator less that of a denominator.
var GaussValuationDef = gaussValuationDefThm{family.Define(registry.DefEntry{
	Name:  "GaussValuationDef",
	Key:   "prop_7bed7694f8b082d7",
	Const: "gauss_valuation",
	Type: "field_ops(A) → " +
		"num → " +
		"(site_tensor(A, num → real) → real) → " +
		"(num → real) → " +
		"set(prod((num → num) → A, (num → num) → A)) → " +
		"real",
	Equations: []string{
		"∀F:field_ops(A). " +
			"∀d:num. " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀w:(num → real). " +
			"∀x:set(prod((num → num) → A, (num → num) → A)). " +
			"    gauss_valuation(F, d, p, w, x) = " +
			"    εr:real. ∃f g:((num → num) → A). " +
			"        f ∈ «polys».carrier ∧ " +
			"        g ∈ «polys».carrier ∧ " +
			"        f ≠ «polys».zero ∧ " +
			"        g ≠ «polys».zero ∧ " +
			"        x = " +
			"        multivariate_rational_field(F, d).div(polynomial_fraction(F, d, f), " +
			"            polynomial_fraction(F, d, g)) ∧ " +
			"        r = gauss_polynomial_value(F, d, p, w, f) - gauss_polynomial_value(F, d, p, w, g)",
	},
	Abbrev: Abbrev{
		{Name: "polys", Text: "polynomial_algebra_ring(field_ring(F), {i:num | i < d})"},
	},
	Deps: []registry.EntryLike{GaussPolynomialValueDef},
	Reading: "The value does not depend on the fraction chosen when the " +
		"scalar values come from a valuation, since the Gauss value then adds " +
		"on products of polynomials (GaussValuationFraction). Zero has no value.",
})}

// GaussDegreeBoundDef — every entry of the polynomial tensor T has total
// degree at most D in the first d variables.
var GaussDegreeBoundDef = gaussDegreeBoundDefThm{family.Define(registry.DefEntry{
	Name:  "GaussDegreeBoundDef",
	Key:   "prop_fe72489975ebe573",
	Const: "gauss_degree_bound",
	Type:  "field_ops(A) → num → num → site_tensor((num → num) → A, B) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀d D:num. ∀T:site_tensor((num → num) → A, B). " +
			"    gauss_degree_bound(F, d, D, T) ⇔ " +
			"    ∀y:(B → num → num). ∀m:(num → num). T.coeff(y)(m) ≠ F.zero ⇒ nat_sum({i:num | i < d}, m) ≤ D",
	},
})}

// GaussPowerMeanDef — the normalized maximum over the coefficients of the
// n-th tensor power of the polynomial tensor T: the greatest, over the
// monomials m at which the coefficient of the power is a nonzero tensor, of
// the functional p at that coefficient less the weight of m, divided by n.
var GaussPowerMeanDef = gaussPowerMeanDefThm{family.Define(registry.DefEntry{
	Name:  "GaussPowerMeanDef",
	Key:   "prop_309dca3a8236b983",
	Const: "gauss_power_mean",
	Type: "field_ops(A) → " +
		"num → " +
		"(site_tensor(A, num → real) → real) → " +
		"(num → real) → " +
		"num → " +
		"site_tensor((num → num) → A, num → real) → " +
		"real",
	Equations: []string{
		"∀F:field_ops(A). " +
			"∀d:num. " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀w:(num → real). " +
			"∀n:num. " +
			"∀T:site_tensor((num → num) → A, num → real). " +
			"    gauss_power_mean(F, d, p, w, n, T) = " +
			"    sup({p(gauss_coefficient(m, site_power(«polys», T, n))) - Σ_{i<d} w(i) * &m(i) | " +
			"            m:(num → num) | " +
			"            site_nonzero(field_ring(F), gauss_coefficient(m, site_power(«polys», T, n)))}) / " +
			"    &n",
	},
	Abbrev: Abbrev{
		{Name: "polys", Text: "polynomial_algebra_ring(field_ring(F), {i:num | i < d})"},
	},
	Deps: []registry.EntryLike{GaussCoefficientDef},
	Reading: "Only the nonzero coefficients enter the maximum: the functional is not " +
		"read at a zero tensor. For a nonzero polynomial tensor over a field the power is " +
		"nonzero, so the maximum is over a finite nonempty set. It is read at n ≥ 1.",
})}

// GaussExtensionOnDef — q is a Gauss extension of the functional p with the
// weights w on d variables: a tensor functional of the field of rational
// functions in d variables over F, for the Gauss valuation, that agrees with
// p on the tensors over F read as constants.
var GaussExtensionOnDef = gaussExtensionOnDefThm{family.Define(registry.DefEntry{
	Name:  "GaussExtensionOnDef",
	Key:   "prop_9325314991637159",
	Const: "gauss_extension_on",
	Type: "field_ops(A) → " +
		"num → " +
		"(site_tensor(A, num → real) → real) → " +
		"(num → real) → " +
		"(site_tensor(set(prod((num → num) → A, (num → num) → A)), num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀F:field_ops(A). " +
			"∀d:num. " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀w:(num → real). " +
			"∀q:(site_tensor(set(prod((num → num) → A, (num → num) → A)), num → real) → real). " +
			"    gauss_extension_on(F, d, p, w, q) ⇔ " +
			"    tensor_functional(multivariate_rational_field(F, d), gauss_valuation(F, d, p, w), q) ∧ " +
			"    (∀S:set(num → real). ∀T:site_tensor(A, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(F), S, T) ∧ " +
			"        site_nonzero(field_ring(F), T) ⇒ " +
			"        q(site_entry_map( " +
			"                λa:A. polynomial_fraction(F, d, polynomial_algebra_const(field_ring(F), a)), " +
			"                T)) = " +
			"        p(T))",
	},
	Deps: []registry.EntryLike{SiteEntryMapDef, GaussValuationDef},
})}

// GaussExtensionDef — the Gauss extension of the functional p with the
// weights w on d variables: the extension whose value at a nonzero polynomial
// tensor of total degree at most D on a set S of sites lies, for every
// n ≥ 1, within the width of S times log binomial(nD + d, d) / n of the
// normalized maximum over the coefficients of the n-th tensor power.
var GaussExtensionDef = gaussExtensionDefThm{family.Define(registry.DefEntry{
	Name:  "GaussExtensionDef",
	Key:   "prop_2e179f90d5c645c7",
	Const: "gauss_extension",
	Type: "field_ops(A) → " +
		"num → " +
		"(site_tensor(A, num → real) → real) → " +
		"(num → real) → " +
		"site_tensor(set(prod((num → num) → A, (num → num) → A)), num → real) → " +
		"real",
	Equations: []string{
		"∀F:field_ops(A). ∀d:num. ∀p:(site_tensor(A, num → real) → real). ∀w:(num → real). " +
			"    gauss_extension(F, d, p, w) = " +
			"    εq:(site_tensor(set(prod((num → num) → A, (num → num) → A)), num → real) → real). " +
			"        gauss_extension_on(F, d, p, w, q) ∧ " +
			"        (∀S:set(num → real). ∀T:site_tensor((num → num) → A, num → real). ∀D n:num. " +
			"            S ⊆ vec_plane ∧ " +
			"            S ≠ ∅ ∧ " +
			"            site_tensor_on(«polys», S, T) ∧ " +
			"            site_nonzero(«polys», T) ∧ " +
			"            gauss_degree_bound(F, d, D, T) ∧ " +
			"            0 < n ⇒ " +
			"            |q(site_entry_map(polynomial_fraction(F, d), T)) - " +
			"                gauss_power_mean(F, d, p, w, n, T)| ≤ " +
			"            plane_width(S) * log(&binomial(n * D + d, d)) / &n)",
	},
	Abbrev: Abbrev{
		{Name: "polys", Text: "polynomial_algebra_ring(field_ring(F), {i:num | i < d})"},
	},
	Deps: []registry.EntryLike{
		SiteEntryMapDef,
		GaussDegreeBoundDef,
		GaussPowerMeanDef,
		GaussExtensionOnDef,
	},
	Reading: "The bound tends to zero with 1/n, so the value at a polynomial tensor is the " +
		"limit of the normalized maxima, and the laws of a tensor functional give the value at a " +
		"tensor of fractions from that of a multiple by a common denominator. The choice is therefore " +
		"one function on the nonzero tensors placed in the plane wherever an extension with the bound " +
		"exists, which GaussExtensionBound says of the functionals of the adelic comparison.",
})}

// PriceSystemFunctionalDef — p is a functional of the comparison under the
// geometric price H: H itself, or the functional of a price system of H above
// a rational prime at a positive slope.
var PriceSystemFunctionalDef = priceSystemFunctionalDefThm{family.Define(registry.DefEntry{
	Name:  "PriceSystemFunctionalDef",
	Key:   "prop_98cdd51da2a79488",
	Const: "price_system_functional",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀H p:(site_tensor(complex, num → real) → real). " +
			"    price_system_functional(H, p) ⇔ " +
			"    p = H ∨ " +
			"    (∃t:real. ∃q:num. ∃z:prod(set(complex), site_tensor(complex, num → real) → real). " +
			"        &0 < t ∧ nat_prime(q) ∧ z ∈ price_system(H, t, q) ∧ p = snd(z))",
	},
})}

// GaussContextDef — a context whose body has polynomial entries, read over
// the field of rational functions in d variables: the same variables,
// alphabets, sectors, legs and sites, and each entry of the body as the
// fraction with denominator one.
var GaussContextDef = gaussContextDefThm{family.Define(registry.DefEntry{
	Name:  "GaussContextDef",
	Key:   "prop_6448c3f9decfc103",
	Const: "gauss_context",
	Type: "field_ops(A) → " +
		"num → " +
		"cone_context((num → num) → A) → " +
		"cone_context(set(prod((num → num) → A, (num → num) → A)))",
	Equations: []string{
		"∀F:field_ops(A). ∀d:num. ∀C:cone_context((num → num) → A). " +
			"    gauss_context(F, d, C) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs, " +
			"        C.site, " +
			"        λx:(num → num). site_entry_map(polynomial_fraction(F, d), C.body(x)))",
	},
	Deps: []registry.EntryLike{SiteEntryMapDef},
	Reading: "The formal variables of the entries belong to the field of scalars. The variables " +
		"of the context range over finite alphabets and index the sum, and are another thing.",
})}
