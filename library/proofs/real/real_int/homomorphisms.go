// homomorphisms.go — `real_of_int` as a homomorphism: of additive
// groups and of rings, carried through powers, and through finite sums.

package real_int

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// The embedding into ℝ is a homomorphism
// ---------------------------------------------------------------------------

// RealOfIntHom — the embedding of ℤ into ℝ is a homomorphism of
// additive groups, so every law of the homomorphism chapter reads at
// ℤ → ℝ through this instance. The two groups are the abelian ones read
// as groups.
var RealOfIntHom = realOfIntHomThm{family.Add(registry.ProofEntry{
	Name: "RealOfIntHom",
	Key:  "prop_3d5e87d4f0840092",
	Build: family.Instance(group_homomorphism.GroupHomomorphism,
		"group_homomorphism(restrict_group(additive_group(int_ring), 𝕌), "+
			"    restrict_group(additive_group(real_ring), 𝕌), "+
			"    real_of_int)",
		Case(
			"the source: ℤ's additive group, on the whole type",
			Derive(func(a *Argument) {
				additive := a.Have(
					"ℤ is a group under addition",
					"group(additive_group(int_ring))",
					By(abelian_group.Group, int_ring.AddGroup))
				a.Show(
					"which is a group on 𝕌",
					By(additive, group.GroupOnUniverse))
			})),
		Case(
			"the target: ℝ's additive group, on the whole type",
			Derive(func(a *Argument) {
				additive := a.Have(
					"ℝ is a group under addition",
					"group(additive_group(real_ring))",
					By(abelian_group.Group, real_ring.AddGroup))
				a.Show(
					"which is a group on 𝕌",
					By(additive, group.GroupOnUniverse))
			})),
		Case(
			"the map carries the whole type into the whole type",
			BySets()),
		Case(
			"the map respects addition",
			Derive(func(a *Argument) {
				a.FixAs[Int]("x")
				a.FixAs[Int]("y")
				a.Assume()
				a.Show(
					"the embedding carries a sum to the sum of the images",
					By(AddBridge))
			}))),
})}

// RealOfIntRingHom — the embedding of ℤ into ℝ is a homomorphism of
// rings: it carries sums to sums, products to products and one to one.
var RealOfIntRingHom = realOfIntRingHomThm{family.Add(registry.ProofEntry{
	Name: "RealOfIntRingHom",
	Key:  "prop_4a9331b736d98bb5",
	Build: family.Theorem("ring_homomorphism(int_ring, real_ring, real_of_int)", func(a *Argument) {
		a.Show(
			"the integer embedding preserves the ring operations",
			Simp(Fwd(ring_homomorphism.RingHomomorphism)),
			BySets(
				int_ring.CommRingOn,
				real_ring.CommRingOn,
				AddBridge,
				MulBridge,
				At(OfNumBridge, a.TermAs[Nat]("1"))))
	}),
})}

// PowBridge — the image of a power is the power of the image, by
// induction on the exponent: both powers are the empty product &1 at 0,
// and one more factor of the base is one more factor of its image by
// MulBridge.
var PowBridge = powBridgeThm{family.Add(registry.ProofEntry{
	Name: "PowBridge",
	Key:  "prop_7048e408785b4063",
	Build: family.Theorem("∀x:int. ∀n:num. real_of_int(int_pow(x, n)) = real_pow(real_of_int(x), n)",
		func(a *Argument) {
			a.Induct("n")
			a.Base(
				"both powers at 0 are &1",
				Simp(Fwd(int_pow.PowClauses), Fwd(real_pow.Pow), Fwd(OfNumBridge)),
				TrivialNormalized())
			a.Step(
				"one more factor of x is one more factor of its image",
				func(a *Argument, ih Fact) {
					a.Show(
						"real_of_int(x · xⁿ) is real_of_int(x) · real_of_int(xⁿ), "+
							"and the hypothesis reads the second factor",
						Simp(Fwd(int_pow.PowClauses), Fwd(real_pow.Pow), Fwd(MulBridge), Fwd(ih)),
						TrivialNormalized())
				})
		}),
})}

// IntSumBridge — the transfer law `monoidal.Homomorphic` at
// `real_of_int`, from ℤ's addition to ℝ's.
//
// That the embedding fixes the neutral element is a claim about
// `neutral_elem(int_add)` and `neutral_elem(real_add)`, which are what the law
// speaks of; the two carriers say those are their zeros, and the
// numeral bridge at 0 identifies the zeros across the embedding.
var IntSumBridge = intSumBridgeThm{family.Add(registry.ProofEntry{
	Name: "IntSumBridge",
	Key:  "prop_954a5d29447d28df",
	Build: family.Theorem(
		Statement{
			Binders: "∀s:set(A). ∀f:(A → int).",
			Hypotheses: []string{
				"finite(s)",
			},
			Conclusion: "real_of_int(sum(s, f)) = sum(s, λi:A. real_of_int(f(i)))",
		},
		func(a *Argument, s *Expr[Set[A]], f *Arrow[A, Int], finite Fact) {
			// Each sum is the fold at its carrier's addition.
			a.Do(Unfold(int_sum.IntSumDef), Unfold(real_sum.RealSumDef))

			fixesNeutral := a.Have(
				"the embedding fixes the neutral element",
				"real_of_int(neutral_elem(int_add)) = neutral_elem(real_add)",
				Simp(Fwd(int_ring.NeutralAdd), Fwd(real_ring.NeutralAdd)),
				Cite(OfNumBridge, a.Ctx().Nat(0)))

			a.Show(
				"so the transfer law carries the fold across the embedding",
				By(
					finite,
					fixesNeutral,
					monoidal.Homomorphic,
					int_ring.MonoidalAdd,
					real_ring.MonoidalAdd,
					AddBridge))
		}),
})}
