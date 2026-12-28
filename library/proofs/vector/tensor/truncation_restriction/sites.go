// sites.go — the sites of a restriction through truncations: they may be enlarged, are finite where
// the index set is not empty, can be renamed, and move with a translation of the plane.

package truncation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationRestrictionSites — a restriction through truncations on the sites S is one on every
// finite set T of sites holding S: at each target level the source level and the chain of maps stay,
// a simultaneous restriction on S being one on T (simultaneous_restriction.SimultaneousRestrictionSites).
var TruncationRestrictionSites = truncationRestrictionSitesThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionSites",
	Key:  "prop_566548d374825134",
	Reading: "A restriction through truncations on a set of " +
		"sites is one on every finite set of sites holding it.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S T:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v w:(num → B).",
		Hypotheses: []string{
			"S ⊆ T",
			"finite(T)",
			"truncation_restriction(K, ν, S, E, X, v, Y, w)",
		},
		Conclusion: "truncation_restriction(K, ν, T, E, X, v, Y, w)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S, T *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		v, w *Arrow[Nat, B],
		within, finiteT, given Fact,
	) {
		levels := a.Unfolded(given, TruncationRestrictionDef)
		a.Do(Unfold(TruncationRestrictionDef))
		n := a.FixAs[Nat]("n")
		m, atN := a.UnpackAs[Nat](levels.At(n), "m")
		a.Take(m)
		a.Show(
			"the truncations of Y at m restrict to those of X at n on S, hence on T",
			By(atN, within, finiteT, simultaneous_restriction.SimultaneousRestrictionSites))
	}),
})}

// TruncationRestrictionFiniteSites — a restriction through truncations over a nonempty index set is
// on finitely many sites: at the level zero some source level is restricted to the target, and the
// grouped source at a member of the index set is a tensor on the sites, of which there are finitely
// many.
var TruncationRestrictionFiniteSites = truncationRestrictionFiniteSitesThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionFiniteSites",
	Key:  "prop_f9667f35655aec0e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v w:(num → B).",
		Hypotheses: []string{
			"truncation_restriction(K, ν, S, E, X, v, Y, w)",
			"E ≠ ∅",
		},
		Conclusion: "finite(S)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		v, w *Arrow[Nat, B],
		restricted, nonempty Fact,
	) {
		_, member := a.ObtainAs[D](
			"an index e of E",
			"∃e:D. e ∈ E",
			BySets(nonempty),
			Named("e"))
		levels := a.Unfolded(restricted, TruncationRestrictionDef)
		_, atZero := a.UnpackAs[Nat](levels.At(a.TermAs[Nat]("0")), "m")
		a.Show(
			"the grouped source at e is a tensor on S, which has finitely many sites",
			By(atZero, member, simultaneous_restriction.SimultaneousRestrictionSourceOn, site_tensor.OnFinite))
	}),
})}

// TruncationRestrictionRenameSites — renaming every site b as τ(b), for a map τ with inverse ρ,
// keeps a restriction through truncations, on the image of the sites: the truncations placed by
// τ ∘ v and τ ∘ w are those placed by v and w with their sites renamed (GroupRenameSites), and for
// each target level the restriction at the level its source gives renames to one on the image
// (simultaneous_restriction.SimultaneousRestrictionRenameSites).
var TruncationRestrictionRenameSites = truncationRestrictionRenameSitesThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionRenameSites",
	Key:  "prop_f2919a782e9b74e5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v w:(num → B). " +
			"∀τ:(B → C). " +
			"∀ρ:(C → B).",
		Hypotheses: []string{
			"truncation_restriction(K, ν, S, E, X, v, Y, w)",
			"∀b:B. ρ(τ(b)) = b",
			"∀c:C. τ(ρ(c)) = c",
		},
		Conclusion: "truncation_restriction(K, ν, image(τ, S), E, X, λj:num. τ(v(j)), Y, λj:num. τ(w(j)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		v, w *Arrow[Nat, B],
		restricted Fact,
		τ *Arrow[B, C],
		ρ *Arrow[C, B],
		back, forth Fact,
	) {
		levels := a.Unfolded(restricted, TruncationRestrictionDef)
		a.Do(Unfold(TruncationRestrictionDef))
		n := a.FixAs[Nat]()
		m, atN := a.UnpackAs[Nat](levels.At(n))
		a.Take(m)
		R := a.Term("field_ring(K)")
		placed := a.Have(
			"placing by τ ∘ v and by τ ∘ w renames the sites of the placements by v and by w",
			"∀T:site_tensor(A, num). "+
				"    site_group(field_ring(K), T, λj:num. τ(v(j))) = "+
				"    «renamed»(site_group(field_ring(K), T, v)) ∧ "+
				"    site_group(field_ring(K), T, λj:num. τ(w(j))) = «renamed»(site_group(field_ring(K), T, w))",
			a.ForEach(func(T *Expr[SiteTensor[A, Nat]]) Action {
				return By(
					back,
					forth,
					At(index_placement.GroupRenameSites, R, T, v, τ, ρ),
					At(index_placement.GroupRenameSites, R, T, w, τ, ρ))
			}))
		truncatedX := a.TermAs[Fun[D, SiteTensor[A, B]]](
			"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, X(e)), v)")
		truncatedY := a.TermAs[Fun[D, SiteTensor[A, B]]](
			"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), m, Y(e)), w)")
		a.Show(
			"the truncations of X at n and of Y at m, placed "+
				"by v and w, restrict on S, and renamed on the image",
			Simp(Fwd(placed)),
			By(
				back,
				forth,
				atN,
				At(
					simultaneous_restriction.SimultaneousRestrictionRenameSites,
					K,
					ν,
					S,
					E,
					truncatedX,
					truncatedY,
					τ,
					ρ)))
	}),
})}

// TruncationRestrictionTranslateSites — a restriction through truncations between two families, on
// the sites S with the legs of the families at x and y, is one on S translated by a vector v with
// every leg moved by v: moving by v has moving back by v for inverse, and a restriction carries over
// to sites renamed by a bijection (TruncationRestrictionRenameSites).
var TruncationRestrictionTranslateSites = truncationRestrictionTranslateSitesThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionTranslateSites",
	Key:  "prop_5adb2a5e08cd1274",
	Reading: "A restriction through truncations between two families " +
		"carries over to the sites and legs translated by a vector.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(num → real). " +
			"∀E:set(D). " +
			"∀U V:(D → site_tensor(A, num)). " +
			"∀x y:(num → num → real). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"truncation_restriction(K, ν, S, E, U, x, V, y)",
		},
		Conclusion: "truncation_restriction(K, " +
			"    ν, " +
			"    image(λb:(num → real). λk:num. b(k) + v(k), S), " +
			"    E, " +
			"    U, " +
			"    λj:num. λk:num. x(j, k) + v(k), " +
			"    V, " +
			"    λj:num. λk:num. y(j, k) + v(k))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[Fun[Nat, Real]]],
		E *Expr[Set[D]],
		U, V *Arrow[D, SiteTensor[A, Nat]],
		x, y *Arrow[Nat, Fun[Nat, Real]],
		v *Arrow[Nat, Real],
		restricted Fact,
	) {
		move := a.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λb:(num → real). λk:num. b(k) + v(k)")
		moveBack := a.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λc:(num → real). λk:num. c(k) - v(k)")
		there := a.Have(
			"moving a point by v and back gives it back",
			"∀u:(num → real). (λk:num. u(k) + v(k) - v(k)) = u",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("u")
				b.Show(
					"v is added and taken away at each coordinate",
					Funext(),
					ByArith())
			}))
		back := a.Have(
			"moving a point back by v and then by v gives it back",
			"∀u:(num → real). (λk:num. u(k) - v(k) + v(k)) = u",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("u")
				b.Show(
					"v is taken away and added at each coordinate",
					Funext(),
					ByArith())
			}))
		a.Show(
			"the restriction renamed by the translation runs on the translate of S",
			By(
				there,
				back,
				restricted,
				At(TruncationRestrictionRenameSites, K, ν, S, E, U, V, x, y, move, moveBack)))
	}),
})}
