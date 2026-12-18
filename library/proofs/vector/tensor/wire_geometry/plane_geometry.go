package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CramerSolution — a 2 × 2 linear system with nonzero determinant has a solution, the one
// Cramer's rule writes down.
var CramerSolution = cramerSolutionThm{family.Add(registry.ProofEntry{
	Name: "CramerSolution",
	Key:  "prop_cda7a9b2244e8b3c",
	Build: family.Theorem(Statement{
		Binders: "∀a b c d p q:real.",
		Hypotheses: []string{
			"a * d - b * c ≠ &0",
		},
		Conclusion: "∃x y:real. a * x + b * y = p ∧ c * x + d * y = q",
	}, func(arg *Argument, a, b, c, d, p, q *Expr[Real], nonsingular Fact) {
		determinant := arg.TermAs[Real]("a * d - b * c")
		arg.Take(arg.TermAs[Real]("(p * d - b * q) / (a * d - b * c)"))
		arg.Take(arg.TermAs[Real]("(a * q - p * c) / (a * d - b * c)"))
		arg.Show(
			"multiplied out, the two quotients by the determinant solve the system",
			ByArith(
				nonsingular,
				At(field.DivRightMul.Read(real_field.Field), arg.TermAs[Real]("p * d - b * q"), determinant),
				At(field.DivRightMul.Read(real_field.Field), arg.TermAs[Real]("a * q - p * c"), determinant)),
		)
	}),
})}

// PlaneDistanceCoordinates — the Euclidean distance of two points of the plane in their
// coordinates: the norm of the difference is the square root of its dot product with
// itself, which the plane computes coordinatewise.
var PlaneDistanceCoordinates = planeDistanceCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "PlaneDistanceCoordinates",
	Key:  "prop_2acb54c550ce6545",
	Build: family.Theorem(
		"∀u v:(num → real). dist⟨2⟩(u, v) = real_sqrt((u(0) - v(0)) ^ 2 + (u(1) - v(1)) ^ 2)",
		func(a *Argument, u, v *Arrow[Nat, Real]) {
			difference := a.TermAs[Fun[Nat, Real]]("vec_sub(real_sub, u, v)")
			a.Show(
				"the distance is the norm of u − v, whose square is the sum of the squared coordinates",
				ByArith(
					At(euclidean.VecDistDef, a.TermAs[Nat]("2"), u, v),
					At(euclidean.VecNormDef, a.TermAs[Nat]("2"), difference),
					At(finite_polyhedra.PlaneDotCoordinates, difference, difference),
					At(vec_space.VecSubDef.Inst[Real](), a.TermAs[Op[Real]]("real_sub"), u, v, a.TermAs[Nat]("0")),
					At(vec_space.VecSubDef.Inst[Real](), a.TermAs[Op[Real]]("real_sub"), u, v, a.TermAs[Nat]("1"))),
			)
		}),
})}

// FarPointDistance — seen from far along the ray of a unit vector (u, v), a point (p, q) is
// at distance at most R − (u·p + v·q) + e: the squared distance is R² − 2R(u·p + v·q) +
// p² + q², and once R is large it is below the square of R − (u·p + v·q) + e.
var FarPointDistance = farPointDistanceThm{family.Add(registry.ProofEntry{
	Name: "FarPointDistance",
	Key:  "prop_e8db6f302d0b2216",
	Build: family.Sections(Statement{
		Binders: "∀u v p q e:real.",
		Hypotheses: []string{
			"u ^ 2 + v ^ 2 = &1",
			"&0 < e",
		},
		Conclusion: "∃M:real. ∀R:real. " +
			"    M ≤ R ⇒ real_sqrt((R * u - p) ^ 2 + (R * v - q) ^ 2) ≤ R - (u * p + v * q) + e",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A nonnegative d with d² = R² − 2Rq + k is at most R − q + e once R is large.
			largeRadius := ctx.Lemma(Statement{
				Binders: "∀q k e:real.",
				Hypotheses: []string{
					"&0 < e",
				},
				Conclusion: "∃N:real. ∀R d:real. N ≤ R ∧ &0 ≤ d ∧ d ^ 2 = R ^ 2 - &2 * R * q + k ⇒ d ≤ R - q + e",
			},
				func(a *Argument, q, k, e *Expr[Real], positive Fact) {
					a.Take(a.TermAs[Real]("max(q, k / (&2 * e))"))
					R := a.FixAs[Real]()
					d := a.FixAs[Real]()
					leg := a.Conjuncts(
						a.Assume(),
						"R is past max(q, k/(2e))",
						"d is nonnegative",
						"d² = R² − 2Rq + k")
					large := a.Have(
						"R is past q and past k/(2e)",
						"q ≤ R ∧ k / (&2 * e) ≤ R",
						ByArith(leg[0], real_sup_inf.RealMaxDef.At(q, a.TermAs[Real]("k / (&2 * e)"))),
					)
					cleared := a.Have(
						"so k ≤ 2eR",
						"k ≤ R * (&2 * e)",
						ByArith(large, positive, real_order_field.LessEqDivMulRight.At(k, R, a.TermAs[Real]("&2 * e"))),
					)
					squares := a.Have(
						"then d² = R² − 2Rq + k is at most (R − q + e)²",
						"d ^ 2 ≤ (R - q + e) ^ 2",
						ByArith(leg[2], cleared, real_pow.PowTwoNonneg.At(a.TermAs[Real]("q - e"))),
					)
					a.Show(
						"R − q + e is positive, so d is at most it",
						ByArith(
							large,
							positive,
							squares,
							real_pow.PowMonoBaseStrict.At(a.TermAs[Real]("R - q + e"), d, a.TermAs[Nat]("2"))),
					)
				})
			return ctx.Theorem(headline,
				func(a *Argument, u, v, p, q, e *Expr[Real], unit, positive Fact) {
					M, far := a.ObtainAs[Real](
						"past some M, every nonnegative d with d² = R² − 2R(u·p + v·q) + p² + q² is short",
						"∃M:real. ∀R d:real. "+
							"    M ≤ R ∧ &0 ≤ d ∧ d ^ 2 = R ^ 2 - &2 * R * (u * p + v * q) + (p ^ 2 + q ^ 2) ⇒ "+
							"    d ≤ R - (u * p + v * q) + e",
						By(positive, At(largeRadius, a.TermAs[Real]("u * p + v * q"), a.TermAs[Real]("p ^ 2 + q ^ 2"), e)),
					)
					a.Take(M)
					R := a.FixAs[Real]()
					beyond := a.Assume()
					distance := a.TermAs[Real]("(R * u - p) ^ 2 + (R * v - q) ^ 2")
					squaredSum := a.Have(
						"the squared distance is nonnegative",
						"&0 ≤ (R * u - p) ^ 2 + (R * v - q) ^ 2",
						ByArith(
							real_pow.PowTwoNonneg.At(a.TermAs[Real]("R * u - p")),
							real_pow.PowTwoNonneg.At(a.TermAs[Real]("R * v - q"))),
					)
					root := a.Have(
						"the distance is such a d, (u, v) being a unit vector",
						"&0 ≤ real_sqrt((R * u - p) ^ 2 + (R * v - q) ^ 2) ∧ "+
							"real_sqrt((R * u - p) ^ 2 + (R * v - q) ^ 2) ^ 2 = "+
							"R ^ 2 - &2 * R * (u * p + v * q) + (p ^ 2 + q ^ 2)",
						ByArith(
							Scaled(a.TermAs[Real]("R ^ 2"), unit),
							squaredSum,
							real_sqrt.SqrtNonneg.At(distance),
							real_sqrt.SqrtPowTwo.At(distance)),
					)
					a.Show(
						"so the distance is at most R − (u·p + v·q) + e",
						By(far.At(R, a.TermAs[Real]("real_sqrt((R * u - p) ^ 2 + (R * v - q) ^ 2)")), beyond, root),
					)
				})
		}),
})}
