// sard_helpers.go — boundary dimensions and countable local covers for critical values.

package vec_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_null"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CriticalPointNotZeroTarget — a map with zero-dimensional target has
// no critical points. The Jacobian takes the zero vector to the only
// vector in the target.
var CriticalPointNotZeroTarget = criticalPointNotZeroTargetThm{family.Add(registry.ProofEntry{
	Name: "CriticalPointNotZeroTarget",
	Key:  "prop_f9c6cf9a2ab787dd",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀f:((num → real) → num → real). ∀x:(num → real).",
		Conclusion: "¬vec_critical_point⟨n, 0⟩(f, x)",
		Abbrev: Abbrev{
			{Name: "jacobian", Text: "vec_jacobian_matrix⟨n, 0⟩(f, x)"},
			{Name: "action", Text: "matrix_act⟨n⟩(«jacobian»)"},
		},
	},
		func(a *Argument, n *Expr[Nat], f *Arrow2[Fun[Nat, Real], Nat, Real], x *Arrow[Nat, Real]) {
			contrary := a.SupposeNot()
			y, missing := a.ObtainAs[Fun[Nat, Real]](
				"a critical point would give a target vector y missed by the Jacobian",
				"∃y:(num → real). vec⟨0⟩(y) ∧ (∀v:(num → real). vec⟨n⟩(v) ⇒ «action»(v) ≠ y)",
				By(contrary, At(CriticalPointDef, n, a.TermAs[Nat]("0"), f, x)))
			facts := a.Conjuncts(
				missing,
				"y is in the zero-dimensional target",
				"the Jacobian misses y")
			jacobian := a.TermAs[Fun2[Nat, Nat, Real]]("«jacobian»")
			action := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«action»")
			fixesZero := a.Have(
				"the Jacobian is linear and hence fixes zero",
				"«action»(vec_zero) = vec_zero",
				By(
					matrix.MatrixActLinear.Read(real_ring.CommRing).At(n, jacobian),
					vec_space.LinearVecZero.Read(real_ring.CommRing).At(action)))
			zero := a.TermAs[Real]("&0")
			a.Show(
				"the only possible y is zero, which the Jacobian reaches at zero",
				By(
					facts[1].At(a.TermAs[Fun[Nat, Real]]("vec_zero")),
					fixesZero,
					facts[0],
					vec_space.VecZero.At(zero, n),
					vec_space.VecDimZero.At(zero, y)))
		}),
})}

// LocalNullImage — if every point of a Euclidean subset lies in an open
// neighbourhood on which the subset has null image, then its full image
// is null. Take a countable subcover in the subspace topology and join
// the images of its members.
var LocalNullImage = localNullImageThm{family.Add(registry.ProofEntry{
	Name: "LocalNullImage",
	Key:  "prop_341cf0135f605551",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. ∀S:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"S ⊆ ⋃euclidean_topology(n)",
			"∀x:(num → real). " +
				"    x ∈ S ⇒ " +
				"    ∃V:set(num → real). V ∈ euclidean_topology(n) ∧ x ∈ V ∧ vec_null_set⟨m⟩(image(f, S ∩ V))",
		},
		Conclusion: "vec_null_set⟨m⟩(image(f, S))",
		Abbrev: Abbrev{
			{Name: "subspace", Text: "subtopology(euclidean_topology(n), S)"},
			{Name: "nullOpens", Text: "{v:set(num → real) | v ∈ «subspace» ∧ vec_null_set⟨m⟩(image(f, v))}"},
			{Name: "imageMap", Text: "λv:set(num → real). image(f, v)"},
			{Name: "images", Text: "image(«imageMap», d)"},
		},
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			S *Expr[Set[Fun[Nat, Real]]],
			f *Arrow2[Fun[Nat, Real], Nat, Real],
			h Fact,
		) {
			given := a.Conjuncts(
				h,
				"S lies in the Euclidean space",
				"every point has a neighbourhood with null image")
			inside, local := given[0], given[1]
			space := a.Have(
				"S is the carrier of its subspace topology",
				"⋃«subspace» = S",
				Simp(Fwd(topological_space.SubtopologySpace)),
				BySets(inside))
			covers := a.Have(
				"the relatively open sets with null image cover S",
				"S ⊆ ⋃«nullOpens»",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					inS := b.Assume()
					_, near := b.ObtainAs[Set[Fun[Nat, Real]]](
						"x has an ambient open neighbourhood V whose trace on S has null image",
						"∃V:set(num → real). V ∈ euclidean_topology(n) ∧ x ∈ V ∧ vec_null_set⟨m⟩(image(f, S ∩ V))",
						By(local.At(x), inS))
					relativelyOpen := b.Have(
						"the trace is open in the subspace",
						"S ∩ V ∈ «subspace»",
						Simp(Fwd(topological_space.OpenInSubtopology)),
						BySets(near))
					b.Show(
						"x lies in the trace, whose null image puts it in the cover",
						BySets(relativelyOpen, inS, near))
				}))
			relative := a.Have(
				"the cover consists of relatively open sets",
				"«nullOpens» ⊆ «subspace»",
				BySets())
			T := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			subspace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("«subspace»")
			lindelof := a.Have(
				"S is Lindelöf because it is a subspace of a second-countable space",
				"lindelof_space(«subspace»)",
				By(
					euclidean_topology.EuclideanSecondCountable.At(n),
					countability.SecondCountableSubtopology.At(T, S),
					countability.SecondCountableImpLindelof.At(subspace)))
			subcovers := a.Unfolded(lindelof, countability.LindelofSpaceDef)
			d, subcover := a.ObtainAs[Set[Set[Fun[Nat, Real]]]](
				"the open cover of the subspace has a countable subcover d",
				"∃d:set(set(num → real)). d ⊆ «nullOpens» ∧ countable(d) ∧ ⋃«subspace» ⊆ ⋃d",
				By(subcovers.At(a.TermAs[Set[Set[Fun[Nat, Real]]]]("«nullOpens»")), space, relative, covers))

			eachNull := a.Have(
				"the image of each selected open set is null",
				"∀Y:set(num → real). Y ∈ «images» ⇒ vec_null_set⟨m⟩(Y)",
				Derive(func(b *Argument) {
					b.FixAs[Set[Fun[Nat, Real]]]("Y")
					member := b.Assume()
					_, original := b.ObtainAs[Set[Fun[Nat, Real]]](
						"Y is the image of a member v of the countable subcover",
						"∃v:set(num → real). v ∈ d ∧ Y = image(f, v)",
						BySets(member))
					parts := b.Conjuncts(
						original,
						"v belongs to d",
						"Y is the image of v")
					b.Show(
						"Y is null because v was selected from the cover by sets with null images",
						parts[1].Rw(),
						BySets(parts[0], subcover))
				}))
			coversS := a.Have(
				"d covers S, the carrier of the subspace",
				"S ⊆ ⋃d",
				By(space, subcover))
			insideUnion := a.Have(
				"the union of the selected images contains the full image of S",
				"image(f, S) ⊆ ⋃«images»",
				BySets(coversS))
			imageMap := a.TermAs[Fun[Set[Fun[Nat, Real]], Set[Fun[Nat, Real]]]]("«imageMap»")
			images := a.TermAs[Set[Set[Fun[Nat, Real]]]]("«images»")
			a.Show(
				"the countable union of null images is null, as is the image it contains",
				By(
					eachNull,
					insideUnion,
					subcover,
					cardinal.CountableImage.At(imageMap, d),
					vec_null.NullCountableUnion.At(m, images),
					vec_null.NullSubset.At(m, a.TermAs[Set[Fun[Nat, Real]]]("image(f, S)"),
						a.TermAs[Set[Fun[Nat, Real]]]("⋃«images»"))))
		}),
})}
