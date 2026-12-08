// scalar_inclusions.go — inclusions between multiples of subsets of a field:
// a nonzero common factor cancels from both sides of an inclusion, and a pair
// of inclusions by one nonzero scalar clears to a pair of inclusions between
// multiples by given denominators.

package fractional_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ScaleInclusionCancel — a nonzero factor a cancels from an inclusion of
// multiples: (a·b)·I ⊆ a·J exactly when b·I ⊆ J, a⁻¹ undoing the scaling by a
// on both sides (ScaleCancel, ScaleScale).
var ScaleInclusionCancel = scaleInclusionCancelThm{family.Add(registry.ProofEntry{
	Name: "ScaleInclusionCancel",
	Key:  "prop_2173ceb4003b3f19",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀I J:set(A). ∀a b:A.",
		Hypotheses: []string{
			"I ⊆ L.carrier",
			"J ⊆ L.carrier",
			"a ∈ L.carrier",
			"a ≠ L.zero",
			"b ∈ L.carrier",
		},
		Conclusion: "image(L.mul(a * b), I) ⊆ image(L.mul(a), J) ⇔ image(L.mul(b), I) ⊆ J",
	},
		func(arg *Argument, L field.FieldFact[on.L], I, J *Expr[Set[A]], a, b *Expr[A], h Fact) {
			ring := arg.Have(
				"read the field as a commutative ring",
				"comm_ring_on(field_ring(L))",
				By(field.RingOn.Read(L)),
			)
			inField := arg.Have(
				"the first scalar image stays in the field",
				"image(L.mul(b), I) ⊆ L.carrier",
				BySets(
					h,
					At(comm_ring.MulIn.Read(ring), b),
					At(field.FieldRingDef.Inst[A](), arg.TermAs[FieldOps[A]]("L"))),
			)
			compose := arg.Have(
				"two successive scalings multiply their scalars",
				"image(L.mul(a), image(L.mul(b), I)) = image(L.mul(a * b), I)",
				By(h, At(ScaleScale.Read(L), I, b, a)),
			)
			cancel := arg.Have(
				"the inverse scalar cancels both scalings",
				"image(L.mul(L.inv(a)), image(L.mul(a), image(L.mul(b), I))) = image(L.mul(b), I) ∧ "+
					"image(L.mul(L.inv(a)), image(L.mul(a), J)) = J",
				By(
					h,
					inField,
					At(ScaleCancel.Read(L), arg.TermAs[Set[A]]("image(L.mul(b), I)"), a),
					At(ScaleCancel.Read(L), J, a)),
			)
			recover := arg.Have(
				"apply the inverse scalar to the inclusion",
				"image(L.mul(a), image(L.mul(b), I)) ⊆ image(L.mul(a), J) ⇒ image(L.mul(b), I) ⊆ J",
				By(
					cancel,
					At(
						set_image.ImageSubset.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						arg.TermAs[Fun[A, A]]("L.mul(L.inv(a))"),
						arg.TermAs[Set[A]]("image(L.mul(a), image(L.mul(b), I))"),
						arg.TermAs[Set[A]]("image(L.mul(a), J)"))),
			)
			arg.Show(
				"cancel the nonzero scalar from the inclusion",
				By(
					compose,
					recover,
					At(
						set_image.ImageSubset.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						arg.TermAs[Fun[A, A]]("L.mul(a)"),
						arg.TermAs[Set[A]]("image(L.mul(b), I)"),
						J)),
			)
		}),
})}

// ScaleInclusionsClear — two inclusions f·I₀ ⊆ J₀ and f·I₁ ⊆ J₁ by one nonzero
// scalar f are equivalent to inclusions u·I₀ ⊆ v·J₀ and (w·u)·I₁ ⊆ (w·v)·J₁ by
// a nonzero u with u ∈ S and w·u ∈ T, given v ∈ I₀ and w·v ∈ I₁ nonzero: u is
// v·f, and f is u/v (ScaleInclusionCancel).
var ScaleInclusionsClear = scaleInclusionsClearThm{family.Add(registry.ProofEntry{
	Name: "ScaleInclusionsClear",
	Key:  "prop_f43f6574898fec7b",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀I₀ I₁ J₀ J₁ S T:set(A). ∀v w:A.",
		Hypotheses: []string{
			"I₀ ⊆ L.carrier",
			"I₁ ⊆ L.carrier",
			"J₀ ⊆ L.carrier",
			"J₁ ⊆ L.carrier",
			"J₀ ⊆ S",
			"J₁ ⊆ T",
			"v ∈ L.carrier",
			"v ≠ L.zero",
			"w ∈ L.carrier",
			"w ≠ L.zero",
			"v ∈ I₀",
			"w * v ∈ I₁",
		},
		Conclusion: "(∃f:A. " +
			"    f ∈ L.carrier ∧ f ≠ L.zero ∧ image(L.mul(f), I₀) ⊆ J₀ ∧ image(L.mul(f), I₁) ⊆ J₁) ⇔ " +
			"∃u:A. " +
			"    u ∈ L.carrier ∧ " +
			"    u ≠ L.zero ∧ " +
			"    u ∈ S ∧ " +
			"    w * u ∈ T ∧ " +
			"    image(L.mul(u), I₀) ⊆ image(L.mul(v), J₀) ∧ " +
			"    image(L.mul(w * u), I₁) ⊆ image(L.mul(w * v), J₁)",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			I0, I1, J0, J1, S, T *Expr[Set[A]],
			v, w *Expr[A],
			h Fact,
		) {
			ring := a.Have(
				"read the field as a commutative ring",
				"comm_ring_on(field_ring(L))",
				By(field.RingOn.Read(L)),
			)
			monoid := a.Have(
				"multiplication is a commutative monoid",
				"comm_monoid_on(L.carrier, L.mul, L.one)",
				By(comm_ring.MulMonoidOn.Read(ring)),
			)
			denominator := a.Have(
				"the second denominator is nonzero",
				"w * v ∈ L.carrier ∧ w * v ≠ L.zero",
				By(h, At(comm_ring.MulIn.Read(ring), w, v), At(field.MulEqZeroOn.Read(L), w, v)),
			)
			nonzeroScale := a.Have(
				"a nonzero scaling preserves and reflects each chart inclusion",
				Statement{
					Binders: "∀f:A.",
					Hypotheses: []string{
						"f ∈ L.carrier",
					},
					Conclusion: "(image(L.mul(v * f), I₀) ⊆ image(L.mul(v), J₀) ⇔ image(L.mul(f), I₀) ⊆ J₀) ∧ " +
						"(image(L.mul(w * v * f), I₁) ⊆ image(L.mul(w * v), J₁) ⇔ image(L.mul(f), I₁) ⊆ J₁)",
				},
				Derive(func(c *Argument) {
					f := c.FixAs[A]("f")
					inField := c.Assume()
					c.Show(
						"cancel the denominators v and w·v, both nonzero",
						By(
							L,
							h,
							denominator,
							inField,
							At(
								ScaleInclusionCancel,
								a.TermAs[FieldOps[A]]("L"),
								I0,
								J0,
								v,
								f),
							At(
								ScaleInclusionCancel,
								a.TermAs[FieldOps[A]]("L"),
								I1,
								J1,
								a.TermAs[A]("w * v"),
								f)),
					)
				}),
			)
			regroup := a.Have(
				"reorder the scalar products in the two charts",
				"∀f:A. f ∈ L.carrier ⇒ w * (v * f) = w * v * f ∧ v * f = f * v ∧ w * v * f = f * (w * v)",
				Derive(func(c *Argument) {
					f := c.FixAs[A]("f")
					inField := c.Assume()
					c.Show(
						"associate and commute in the multiplicative monoid",
						By(
							h,
							denominator,
							inField,
							At(comm_monoid.AssocOn.Read(monoid), w, v, f),
							At(comm_monoid.CommOn.Read(monoid), v, f),
							At(comm_monoid.CommOn.Read(monoid), a.TermAs[A]("w * v"), f)),
					)
				}),
			)
			clearNumerator := a.Have(
				"multiply a scalar witness by the denominator",
				Statement{
					Hypotheses: []string{
						"∃f:A. f ∈ L.carrier ∧ f ≠ L.zero ∧ image(L.mul(f), I₀) ⊆ J₀ ∧ image(L.mul(f), I₁) ⊆ J₁",
					},
					Conclusion: "∃u:A. " +
						"    u ∈ L.carrier ∧ " +
						"    u ≠ L.zero ∧ " +
						"    u ∈ S ∧ " +
						"    w * u ∈ T ∧ " +
						"    image(L.mul(u), I₀) ⊆ image(L.mul(v), J₀) ∧ " +
						"    image(L.mul(w * u), I₁) ⊆ image(L.mul(w * v), J₁)",
				},
				Derive(func(c *Argument) {
					f, scalar := c.UnpackAs[A](c.Assume(), "f")
					c.Take(c.TermAs[A]("v * f"))
					numeratorNonzero := c.Have(
						"the cleared numerator is nonzero",
						"v * f ∈ L.carrier ∧ v * f ≠ L.zero",
						By(h, scalar, At(comm_ring.MulIn.Read(ring), v, f), At(field.MulEqZeroOn.Read(L), v, f)),
					)
					chartMembership := c.Have(
						"the two denominator multiples put the numerator in the charts",
						"f * v ∈ S ∧ f * (w * v) ∈ T",
						BySets(h, scalar),
					)
					c.Show(
						"use the cleared numerator on both charts",
						By(nonzeroScale, regroup, chartMembership, numeratorNonzero, scalar),
					)
				}),
			)
			recoverScalar := a.Have(
				"divide the numerator by its denominator",
				Statement{
					Hypotheses: []string{
						"∃u:A. " +
							"    u ∈ L.carrier ∧ " +
							"    u ≠ L.zero ∧ " +
							"    u ∈ S ∧ " +
							"    w * u ∈ T ∧ " +
							"    image(L.mul(u), I₀) ⊆ image(L.mul(v), J₀) ∧ " +
							"    image(L.mul(w * u), I₁) ⊆ image(L.mul(w * v), J₁)",
					},
					Conclusion: "∃f:A. " +
						"    f ∈ L.carrier ∧ f ≠ L.zero ∧ image(L.mul(f), I₀) ⊆ J₀ ∧ image(L.mul(f), I₁) ⊆ J₁",
				},
				Derive(func(c *Argument) {
					u, numerator := c.UnpackAs[A](c.Assume(), "u")
					c.Take(c.TermAs[A]("u / v"))
					quotientValue := c.Have(
						"the quotient is in the field and multiplying by the denominator restores the numerator",
						"u / v ∈ L.carrier ∧ v * (u / v) = u",
						By(numerator, h, At(field.DivIn.Read(L), u, v), At(field.DivLeftMulOn.Read(L), u, v)),
					)
					quotientNonzero := c.Have(
						"the quotient of the nonzero numerator is nonzero",
						"u / v ≠ L.zero",
						By(Normalized, numerator, h, quotientValue, At(field.MulEqZeroOn.Read(L), v, c.TermAs[A]("u / v"))),
					)
					c.Show(
						"use the nonzero quotient on both charts",
						By(quotientNonzero, nonzeroScale, regroup, quotientValue, numerator),
					)
				}),
			)
			a.Show(
				"clearing and division give the two implications",
				By(clearNumerator, recoverScalar),
			)
		}),
})}
