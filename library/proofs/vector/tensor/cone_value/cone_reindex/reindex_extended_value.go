// reindex_extended_value.go — the tensor with rear taps of a context read through a listing of the
// pairs of a variable with a rear point of a larger sector: the value it keeps and the letters the
// listing reads.
//
// The tensor with rear taps of a finite-legged context read through a given listing of its pairs
// and of further pairs between them: its value and the listing's lettered tensor.

package cone_reindex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeBackedExtendedValue — the tensor with rear taps of a finite-legged context X at a radius r > 0
// has the value of its placed lettered tensor with taps at the extended pairs: a variable with a
// rear point, at the radius one, of a sector of a finite set S that holds the sectors of X and that
// the variable's sector lies within. List them with the pairs of a variable with a rear point of
// its own sector first (ConeExtendedPairsListing). Every further tap is a variable at a point of
// the plane between two of the first ones of its variable, so the lettered tensor with all of them is
// not zero and carries the value (ConeBackedListedValue).
var ConeBackedExtendedValue = coneBackedExtendedValueThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedExtendedValue",
	Key:  "prop_1a1b66871a7710a9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:cone_context(A). " +
			"∀S:set(prod(real, real)). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, X)",
			"cone_finite_legs(X)",
			"finite(S)",
			"∀i:num. i < X.arity ⇒ X.sector(i) ∈ S",
			"&0 < r",
		},
		Conclusion: "∃δ:(num → prod(num, num → real)). ∃L:num. " +
			"    bijective_on({l:num | l < L}, «extended»(X, S), δ) ∧ " +
			"    site_nonzero(field_ring(K), cone_lettered(K, X, δ, L)) ∧ " +
			"    p(cone_backed(K, X, r)) = " +
			"    p(site_group(field_ring(K), " +
			"            cone_lettered(K, X, δ, L), " +
			"            cone_rear_placement(X, δ, L, X.site, r)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[ConeContext[A]],
		S *Expr[Set[Prod[Real, Real]]],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context, finiteLegs, finiteSectors, ownSectors, positive Fact,
	) {
		// List the pairs of a variable with a rear point of its own sector below N and the further
		// extended pairs below N + M.
		δ, N, M, listing := a.Unpack3As[Fun[Nat, Prod[Nat, Fun[Nat, Real]]], Nat, Nat](
			GroupPremises(finiteSectors, ownSectors, At(ConeExtendedPairsListing, X, S)),
			"δ",
			"N",
			"M")
		listed := a.Conjuncts(
			listing,
			"δ lists the pairs of a variable with a rear point of its sector below N",
			"and the extended pairs below N + M",
			"each further tap lies between two of the first ones of its variable")
		ownListed, extendedListed, between := listed[0], listed[1], listed[2]
		taps := a.Have(
			"every extended tap is a variable of X at a point of the plane",
			"∀l:num. l < N + M ⇒ fst(δ(l)) < X.arity ∧ snd(δ(l)) ∈ vec_plane",
			BySets(a.Unfolded(extendedListed, functions.BijectiveOnDef), plane_sector.SectorRearPointsInPlane))
		carried := a.Have(
			"the lettered tensor with all N + M taps is not zero "+
				"and, placed, has the value of the tensor with rear taps",
			"site_nonzero(field_ring(K), cone_lettered(K, X, δ, N + M)) ∧ "+
				"p(cone_backed(K, X, r)) = "+
				"p(site_group(field_ring(K), "+
				"        cone_lettered(K, X, δ, N + M), "+
				"        cone_rear_placement(X, δ, N + M, X.site, r)))",
			By(
				functional,
				context,
				finiteLegs,
				ownListed,
				taps,
				between,
				positive,
				At(ConeBackedListedValue, K, ν, p, X, δ, N, M, r)))
		a.Take(δ)
		a.Take(a.TermAs[Nat]("N + M"))
		a.Show(
			"so δ lists the extended pairs below N + M with the value of the tensor with rear taps",
			By(extendedListed, carried))
	}),
})}

// ExtendedListingLetters — at a point e, a listing δ below L of the extended pairs, every one of
// them listed, reads the variables whose sector lies within a sector of S having e as a rear point
// at the radius one: two maps agree at the variables of the pairs listed with the point e exactly
// when they agree at those variables. Such a variable with the point e is an extended pair, listed
// at some l below L; a pair listed with the point e is extended, so its variable is one of them.
var ExtendedListingLetters = extendedListingLettersThm{family.Add(registry.ProofEntry{
	Name: "ExtendedListingLetters",
	Key:  "prop_78ceda786c531d1a",
	Build: family.Theorem(Statement{
		Binders: "∀X:cone_context(A). " +
			"∀S:set(prod(real, real)). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀L:num. " +
			"∀e:(num → real). " +
			"∀f g:(num → num).",
		Hypotheses: []string{
			"image(δ, {l:num | l < L}) = «extended»(X, S)",
		},
		Conclusion: "(∀l:num. l < L ∧ snd(δ(l)) = e ⇒ f(fst(δ(l))) = g(fst(δ(l)))) ⇔ " +
			"∀i:num. " +
			"    i < X.arity ∧ " +
			"    (∃J:prod(real, real). " +
			"        J ∈ S ∧ sector_within(X.sector(i), J) ∧ e ∈ sector_rear_points(J, &1)) ⇒ " +
			"    f(i) = g(i)",
	}, func(
		a *Argument,
		X *Expr[ConeContext[A]],
		S *Expr[Set[Prod[Real, Real]]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		L *Expr[Nat],
		e *Expr[Fun[Nat, Real]],
		f, g *Arrow[Nat, Nat],
		listing Fact,
	) {
		a.Iff()
		a.Forward(
			"a variable whose sector lies within one with e as a rear point is that of its listed pair with e",
			func(b *Argument, agree Fact) {
				b.FixAs[Nat]("i")
				within := b.Assume()
				extendedPair := b.Have(
					"the pair of i and e is extended",
					"(i, e) ∈ «extended»(X, S)",
					BySets(within, pairs.Fst, pairs.Snd))
				l, place := b.ObtainAs[Nat](
					"so δ lists it at some l below L",
					"∃l:num. l < L ∧ δ(l) = (i, e)",
					BySets(extendedPair, listing),
					Named("l"))
				b.Show(
					"so f and g agree at i, the variable of the pair listed at l",
					By(place, agree.At(l), pairs.Fst, pairs.Snd))
			})
		a.Backward(
			"a pair listed with the point e is extended, its "+
				"variable's sector lying within one with e as a rear point",
			func(b *Argument, agree Fact) {
				b.Show(
					"so f and g agree at its variable",
					BySets(listing, agree))
			})
	}),
})}

// ConeBackedListedValue — let δ map the numbers below N one-to-one onto the pairs of a variable of a
// finite-legged context X with a rear point at the radius one of its sector, and list below N + M
// further pairs of a variable with a point of the plane, each between two of the first ones of its
// variable. Then the lettered tensor of X with the N + M pairs is not zero, and at a radius r > 0,
// placed at the sites of X, it has the value of the tensor with rear taps. Placing X at its own
// sites leaves it as it is, so the tensor with rear taps has the value of the placed lettered tensor
// with the first N pairs (cone_value.ConeBackedPlacedValue), which is not zero
// (cone_value.ConeLetteredNonzero); the further pairs are free (LetteredFreeTaps).
var ConeBackedListedValue = coneBackedListedValueThm{family.Add(registry.ProofEntry{
	Name: "ConeBackedListedValue",
	Key:  "prop_8921193b433235b8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N M:num. " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, X)",
			"cone_finite_legs(X)",
			"bijective_on({l:num | l < N}, «pairs»(X), δ)",
			"∀l:num. l < N + M ⇒ fst(δ(l)) < X.arity ∧ snd(δ(l)) ∈ vec_plane",
			"∀l:num. " +
				"    N ≤ l ∧ l < N + M ⇒ " +
				"    ∃l₁ l₂:num. ∃t:real. " +
				"        l₁ < N ∧ " +
				"        l₂ < N ∧ " +
				"        fst(δ(l₁)) = fst(δ(l)) ∧ " +
				"        fst(δ(l₂)) = fst(δ(l)) ∧ " +
				"        &0 ≤ t ∧ " +
				"        t ≤ &1 ∧ " +
				"        (∀k:num. snd(δ(l), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k))",
			"&0 < r",
		},
		Conclusion: "site_nonzero(field_ring(K), cone_lettered(K, X, δ, N + M)) ∧ " +
			"p(cone_backed(K, X, r)) = " +
			"p(site_group(field_ring(K), " +
			"        cone_lettered(K, X, δ, N + M), " +
			"        cone_rear_placement(X, δ, N + M, X.site, r)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N, M *Expr[Nat],
		r *Expr[Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context, finiteLegs, listing, further, between, positive Fact,
	) {
		ownSites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("X.site")
		atOwnSites := a.Have(
			"a context placed at its own sites is itself",
			"cone_place(X, X.site) = X",
			By(cone_context.ConePlaceDef, cone_context.ConeContextData.Ext))
		value := a.Have(
			"so the tensor with rear taps has the value of the placed lettered tensor with the first N pairs",
			"p(cone_backed(K, X, r)) = "+
				"p(site_group(field_ring(K), cone_lettered(K, X, δ, N), cone_rear_placement(X, δ, N, X.site, r)))",
			By(
				functional,
				context,
				finiteLegs,
				listing,
				positive,
				atOwnSites,
				cone_context.ConeLegsInPlane.Read(context),
				cone_value.ConeBackedPlacedValue.At(K, ν, p, X, δ, N, ownSites, r)))
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		onto := a.Have(
			"the pairs are those δ lists below N",
			"image(δ, {l:num | l < N}) = «pairs»(X)",
			By(listing, functions.BijectiveOnDef))
		nonzero := a.Have(
			"which is not zero",
			"site_nonzero(field_ring(K), cone_lettered(K, X, δ, N))",
			By(isField, context, finiteLegs, onto, cone_value.ConeLetteredNonzero.At(K, ν, X, δ, N)))
		free := a.Have(
			"the further pairs are free: adding them keeps the tensor nonzero and the value",
			"site_nonzero(field_ring(K), cone_lettered(K, X, δ, N + M)) ∧ "+
				"p(site_group(field_ring(K), "+
				"        cone_lettered(K, X, δ, N + M), "+
				"        cone_rear_placement(X, δ, N + M, X.site, r))) = "+
				"p(site_group(field_ring(K), cone_lettered(K, X, δ, N), cone_rear_placement(X, δ, N, X.site, r)))",
			By(
				functional,
				context,
				finiteLegs,
				further,
				nonzero,
				between,
				cone_context.ConeLegsInPlane.Read(context),
				At(LetteredFreeTaps, K, ν, p, X, δ, N, M, ownSites, r)))
		a.Show(
			"so the lettered tensor with all N + M pairs carries the value",
			By(free, value))
	}),
})}
