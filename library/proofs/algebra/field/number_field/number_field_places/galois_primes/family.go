package galois_primes

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed galois_primes.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/number_field_places/galois_primes", familyCNF).WithOuterAbbrev(
	number_field_places.ChapterAbbrev).WithAbbrev(Abbrev{
	// The action of a permutation of ℂ on the subsets of ℂ by images.
	{Name: "primeAction", Text: "λh:permutation(complex). λW:set(complex). " +
		"    image(permutation_map(h), W)"},
	// The Galois group of E over F with the integers of E and the primes above P it acts on.
	{Name: "galoisSetting", Text: "λF E:field_ops(complex). λP:set(complex). " +
		"    group_on(nf_relative_group(F, E)) ∧ " +
		"    finite(nf_relative_group(F, E).carrier) ∧ " +
		"    card(nf_relative_group(F, E).carrier) = extension_degree(E, F.carrier, E.carrier) ∧ " +
		"    nf_relative_group(F, E).one = permutation_identity ∧ " +
		"    nf_relative_group(F, E).inv = permutation_inverse ∧ " +
		"    nf_relative_group(F, E).mul = permutation_compose ∧ " +
		"    fixed_field(E.carrier, nf_relative_group(F, E).carrier) = F.carrier ∧ " +
		"    integral_domain_on(nf_integers(E)) ∧ " +
		"    nf_integers(E).carrier ⊆ E.carrier ∧ " +
		"    nf_integers(E).one = &1 ∧ " +
		"    nf_integers(E).mul = complex_mul ∧ " +
		"    nf_integers(E).sub = complex_sub ∧ " +
		"    nf_integers(F).carrier = nf_integers(E).carrier ∩ F.carrier ∧ " +
		"    (∀g:permutation(complex). " +
		"        g ∈ nf_relative_group(F, E).carrier ⇒ " +
		"        ring_isomorphism(nf_integers(E), nf_integers(E), permutation_map(g)) ∧ " +
		"        (∀x:complex. x ∈ F.carrier ⇒ permutation_map(g, x) = x)) ∧ " +
		"    group_action(nf_relative_group(F, E), nf_integers(E).carrier, permutation_map) ∧ " +
		"    (∀x:complex. " +
		"        x ∈ nf_integers(E).carrier ⇒ " +
		"        module_sum(nf_integers(E).mul, " +
		"            nf_integers(E).one, " +
		"            nf_relative_group(F, E).carrier, " +
		"            λg:permutation(complex). permutation_map(g, x)) ∈ " +
		"        nf_integers(F).carrier) ∧ " +
		"    finite(nf_fibre(F, E, P)) ∧ " +
		"    (∀V:set(complex). " +
		"        V ∈ nf_fibre(F, E, P) ⇒ " +
		"        prime_ideal(nf_integers(E), V) ∧ " +
		"        maximal_ideal(nf_integers(E), V) ∧ " +
		"        nf_integers(F).carrier ∩ V = P) ∧ " +
		"    group_action(nf_relative_group(F, E), nf_fibre(F, E, P), «primeAction»)"},
})
