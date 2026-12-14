// affine.go — the affine coordinates of the reduced simplex, the points x of
// ℝᵏ with nonnegative coordinates and Σ x ≤ 1. A point lies in it exactly
// when it is a k-vector whose affine coordinates lie in the standard simplex
// Δᵏ (SimplexReading); the affine coordinates of a k-vector y are 1 − Σ y
// followed by the coordinates of y (AffineCoordinatesPrepend). They are a
// smooth map of ℝᵏ into ℝᵏ⁺¹ whose Jacobian is the tangent frame
// e_(j + 1) − e₀ (AffineCoordinatesSmooth). The first coface after them is
// the affine coordinates of the reduced (k + 1)-simplex after them
// (AffineCoordinatesFirstFace), and for j ≤ k the coface inserting a zero at
// place j + 1 after them is the affine coordinates of the reduced
// (k + 1)-simplex after the coface inserting a zero at place j
// (AffineCoordinatesFace). Every coface is a smooth map of ℝᵏ into ℝᵏ⁺¹, the
// one inserting a zero at place j with Jacobian the identity frame with
// column j deleted (CofaceSmooth).

package euclidean_simplex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// pointMap is the Go type of a map of the spaces the standard simplices lie
// in.
type pointMap = Fun2[point, Nat, Real]

// SimplexReading — a point lies in the reduced simplex of size 1 exactly
// when it is an m-vector whose affine coordinates lie in the standard
// simplex. The affine coordinates are 1 − Σ x followed by the coordinates of
// x, so they always sum to 1, and they are nonnegative exactly when x's
// coordinates are and Σ x ≤ 1.
var SimplexReading = simplexReadingThm{family.Add(registry.ProofEntry{
	Name: "SimplexReading",
	Key:  "prop_95f173fd6adbbd62",
	Build: family.Theorem(Statement{
		Binders: "∀m:num. ∀x:(num → real).",
		Conclusion: "x ∈ {y:num → real | vec⟨m⟩(y) ∧ (∀i:num. i < m ⇒ &0 ≤ y(i)) ∧ Σ_{i<m} y(i) ≤ &1} ⇔ " +
			"vec⟨m⟩(x) ∧ simplex_affine_coordinates(m, x) ∈ euclidean_simplex(m)",
	}, func(a *Argument, m *Expr[Nat], x *Expr[Fun[Nat, Real]]) {
		zero := a.TermAs[Nat]("0")
		first := a.Have(
			"the first affine coordinate is 1 − Σ x",
			"simplex_affine_coordinates(m, x, 0) = &1 - Σ_{j<m} x(j)",
			ByArith(AffineCoordinatesDef.At(m, x, zero)))
		shifted := a.Have(
			"the others are the coordinates of x, moved up by one",
			"∀i:num. simplex_affine_coordinates(m, x, i + 1) = COND(i < m, x(i), &0)",
			Simp(Fwd(AffineCoordinatesDef)),
			ByArith())
		sumOne := a.Have(
			"so the affine coordinates sum to 1",
			"Σ_{i<m + 1} simplex_affine_coordinates(m, x, i) = &1",
			Derive(func(b *Argument) {
				rest := b.Have(
					"the shifted coordinates sum to Σ x",
					"Σ_{i<m} simplex_affine_coordinates(m, x, i + 1) = Σ_{i<m} x(i)",
					By(shifted, real_sum.Congruence))
				b.Show(
					"the first coordinate and the rest",
					ByArith(
						first,
						rest,
						At(real_sum.SumBelowPeelFirst, m, b.TermAs[Fun[Nat, Real]]("simplex_affine_coordinates(m, x)"))))
			}))
		a.Iff()
		a.Forward(
			"a point of the simplex of size 1 has its affine coordinates in the standard simplex",
			func(b *Argument, inside Fact) {
				parts := b.Conjuncts(
					inside,
					"x is an m-vector",
					"its coordinates are nonnegative",
					"they sum to at most 1")
				padded := b.Have(
					"the affine coordinates vanish from m + 1 on",
					"vec⟨m + 1⟩(simplex_affine_coordinates(m, x))",
					Simp(Fwd(vec_space.VecDef), Fwd(AffineCoordinatesDef)),
					ByArith())
				nonnegative := b.Have(
					"each affine coordinate is nonnegative",
					"∀i:num. i ≤ m ⇒ &0 ≤ simplex_affine_coordinates(m, x, i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						inRange := c.Assume()
						coordinate := AffineCoordinatesDef.At(m, x, i)
						c.Cases(c.Term("i = 0"))
						c.When(
							"the first is 1 − Σ x, and Σ x ≤ 1",
							func(d *Argument, isFirst Fact) {
								d.Show(
									"1 − Σ x is nonnegative",
									ByArith(isFirst, parts[2], coordinate))
							})
						c.Otherwise(
							"the others are coordinates of x",
							func(d *Argument, later Fact) {
								d.Show(
									"x(i − 1) is nonnegative",
									ByArith(later, inRange, parts[1].At(d.TermAs[Nat]("i - 1")), coordinate))
							})
					}))
				b.Show(
					"so they lie in the standard simplex",
					Simp(Fwd(EuclideanSimplexDef)),
					By(parts[0], padded, nonnegative, sumOne))
			})
		a.Backward(
			"an m-vector whose affine coordinates lie in the standard simplex lies in the simplex of size 1",
			func(b *Argument, given Fact) {
				parts := b.Conjuncts(
					given,
					"x is an m-vector",
					"its affine coordinates lie in the standard simplex")
				coordinates := b.Conjuncts(
					b.Unfolded(parts[1], EuclideanSimplexDef),
					"they vanish from m + 1 on",
					"they are nonnegative",
					"they sum to 1")
				nonnegative := b.Have(
					"the coordinates of x are nonnegative",
					"∀i:num. i < m ⇒ &0 ≤ x(i)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						below := c.Assume()
						next := c.TermAs[Nat]("i + 1")
						c.Show(
							"x(i) is the affine coordinate i + 1",
							ByArith(below, coordinates[1].At(next), AffineCoordinatesDef.At(m, x, next)))
					}))
				b.Show(
					"and Σ x ≤ 1, the first affine coordinate being nonnegative",
					ByArith(parts[0], nonnegative, coordinates[1].At(zero), first))
			})
	}),
})}

// AffineCoordinatesPrepend — the affine coordinates of a k-vector y are
// 1 − Σ y followed by the coordinates of y.
var AffineCoordinatesPrepend = affineCoordinatesPrependThm{family.Add(registry.ProofEntry{
	Name: "AffineCoordinatesPrepend",
	Key:  "prop_11440d37249204a1",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. ∀y:(num → real).",
		Hypotheses: []string{
			"vec⟨k⟩(y)",
		},
		Conclusion: "simplex_affine_coordinates(k, y) = «cons»(&1 - Σ_{i<k} y(i), y)",
		Abbrev: Abbrev{
			{Name: "cons", Text: "λs:real. λy:(num → real). λi:num. COND(i = 0, s, y(i - 1))"},
		},
	}, func(a *Argument, k *Expr[Nat], y *Expr[Fun[Nat, Real]], isVec Fact) {
		vanish := a.Unfolded(isVec, vec_space.VecDef)
		a.Show(
			"coordinatewise",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Do(Simp(Fwd(AffineCoordinatesDef)))
				b.Cases(b.Term("i ≤ k"))
				b.When(
					"up to place k both read 1 − Σ y and then the coordinates of y",
					func(c *Argument, upTo Fact) {
						c.Show(
							"by cases on the place",
							ByArith(upTo))
					})
				b.Otherwise(
					"past place k both vanish, y vanishing from k on",
					func(c *Argument, past Fact) {
						c.Show(
							"y(i − 1) is 0",
							ByArith(past, vanish.At(c.TermAs[Nat]("i - 1"))))
					})
			}))
	}),
})}

// AffineCoordinatesSmooth — the affine coordinates of the reduced m-simplex
// are a smooth map of ℝᵐ into ℝᵐ⁺¹ whose Jacobian is everywhere the matrix of
// the tangent columns e_(j + 1) − e₀: they are the vertex e₀ plus a linear map
// L, smooth with the partial derivatives its values on the basis vectors.
var AffineCoordinatesSmooth = affineCoordinatesSmoothThm{family.Add(registry.ProofEntry{
	Name: "AffineCoordinatesSmooth",
	Key:  "prop_2b9f741fbc1c3277",
	Build: family.Theorem(
		"∀m:num. "+
			"    vec_smooth_map_on⟨m, m + 1⟩({x:num → real | vec⟨m⟩(x)}, simplex_affine_coordinates(m)) ∧ "+
			"    (∀x:(num → real). "+
			"        vec_jacobian_matrix⟨m, m + 1⟩(simplex_affine_coordinates(m), x) = "+
			"        (λi:num. λj:num. COND(j < m, COND(i = 0, -&1, COND(i = j + 1, &1, &0)), &0)))",
		func(a *Argument, m *Expr[Nat]) {
			L, LDef := a.LetAs[pointMap](
				"L",
				"λx:(num → real). λi:num. COND(i = 0, -Σ_{l<m} x(l), COND(i ≤ m, x(i - 1), &0))")
			below := a.TermAs[Set[Nat]]("{l:num | l < m}")
			linear := a.Have(
				"L is linear",
				"vec_linear(L)",
				LDef.Rw(),
				Simp(Fwd(vec_space.VecLinearDef), Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
				SplitConjAll(
					Case(
						"it adds, the sum of a sum being the sum of the sums",
						Derive(func(b *Argument) {
							u := b.FixAs[point]("u")
							v := b.FixAs[point]("v")
							b.Show(
								"at each coordinate",
								Funext(),
								ByArith(real_sum.Add.At(u, v, below), num_segment.FiniteBelowStrict))
						})),
					Case(
						"it scales, the sum of a multiple being the multiple of the sum",
						Derive(func(b *Argument) {
							c := b.FixAs[Real]("c")
							u := b.FixAs[point]("u")
							b.Show(
								"at each coordinate",
								Funext(),
								ByArith(real_sum.ScalarLeft.At(c, u, below)))
						}))))
			coordinate := a.Have(
				"each affine coordinate is the vertex's plus L's",
				"∀i:num. "+
					"    (λy:(num → real). simplex_affine_coordinates(m, y, i)) = "+
					"    (λy:(num → real). COND(i = 0, &1, &0) + L(y, i))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Show(
						"at each point, by the definition of the affine coordinates",
						Funext(),
						ByArith(LDef, AffineCoordinatesDef))
				}))
			vectors := a.TermAs[Set[point]]("{x:num → real | vec⟨m⟩(x)}")
			lands := a.Have(
				"L carries ℝᵐ into ℝᵐ⁺¹",
				"∀u:(num → real). vec⟨m⟩(u) ⇒ vec⟨m + 1⟩(L(u))",
				LDef.Rw(),
				Simp(Fwd(vec_space.VecDef)),
				ByArith())
			smoothL := a.Have(
				"so L, linear, is smooth on ℝᵐ",
				"vec_smooth_map_on⟨m, m + 1⟩({x:num → real | vec⟨m⟩(x)}, L)",
				By(
					set_order.SubsetRefl.At(vectors),
					linear,
					lands,
					At(vec_smooth.LinearSmoothMap, m, a.TermAs[Nat]("m + 1"), vectors, L)))
			smooth := a.Have(
				"and so is each affine coordinate, a constant plus a coordinate of L",
				"vec_smooth_map_on⟨m, m + 1⟩({x:num → real | vec⟨m⟩(x)}, simplex_affine_coordinates(m))",
				Simp(Fwd(vec_smooth.SmoothMapOnDef)),
				SplitConjAll(
					Case(
						"its values lie in ℝᵐ⁺¹",
						Simp(Fwd(vec_space.VecDef)),
						ByArith(AffineCoordinatesDef)),
					Case(
						"its coordinates are smooth",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							inRange := b.Assume()
							coordinatesL := b.Conjuncts(
								b.Simplified(smoothL, Fwd(vec_smooth.SmoothMapOnDef)),
								"L's values lie in ℝᵐ⁺¹",
								"L's coordinates are smooth")[1]
							b.Do(coordinate.At(i).Rw())
							b.Show(
								"a constant plus a smooth coordinate of L",
								By(
									euclidean_topology.EuclideanSpaceOpen.At(m),
									GroupPremises(inRange, coordinatesL.At(i)),
									set_order.SubsetRefl.At(vectors),
									vec_smooth.SmoothConst,
									vec_smooth.SmoothAdd))
						}))))
			jacobian := a.Have(
				"the partial derivatives of each coordinate are L's values on the basis vectors",
				"∀x:(num → real). "+
					"    vec_jacobian_matrix⟨m, m + 1⟩(simplex_affine_coordinates(m), x) = "+
					"    (λi:num. λj:num. COND(j < m, COND(i = 0, -&1, COND(i = j + 1, &1, &0)), &0))",
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					b.Do(Funext())
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					b.Do(Simp(Fwd(vec_smooth.JacobianMatrixDef)))
					slope := b.Have(
						"the slope of the i-th coordinate along e_j is L's value at e_j",
						"partial_derivative_at(λy:(num → real). simplex_affine_coordinates(m, y, i), "+
							"    j, "+
							"    x, "+
							"    &0 + L(basis_vector(j), i))",
						coordinate.At(i).Rw(),
						By(
							linear,
							vec_smooth.PartialDerivativeAdd,
							vec_smooth.PartialDerivativeConst,
							vec_smooth.LinearCoordinatePartial))
					value := b.Have(
						"L at e_j is −1 at the vertex and 1 at place j + 1",
						"L(basis_vector(j), i) = "+
							"COND(i = 0, -COND(j < m, &1, &0), COND(i ≤ m, COND(i - 1 = j, &1, &0), &0))",
						LDef.Rw(),
						Simp(Fwd(vec_space.BasisVectorDef)),
						By(real_sum.Delta.At(b.TermAs[Real]("&1"), below, j)))
					derivative := vec_smooth.PartialDerivativeValue.At(
						b.TermAs[Fun[point, Real]]("λy:(num → real). simplex_affine_coordinates(m, y, i)"),
						j,
						x,
						b.TermAs[Real]("&0 + L(basis_vector(j), i)"))
					b.Cases(b.TermAs[Bool]("i = 0"))
					b.When(
						"at the vertex the slope is −1",
						func(c *Argument, vertex Fact) {
							c.Show(
								"the slope is −1",
								ByArith(vertex, value, slope, derivative))
						})
					b.Otherwise(
						"past the vertex",
						func(c *Argument, past Fact) {
							c.Cases(c.TermAs[Bool]("i ≤ m"))
							c.When(
								"the i-th coordinate is y's (i − 1)-th, with slope 1 along e_(i − 1)",
								func(d *Argument, inside Fact) {
									d.Show(
										"the slope is 1 at j = i − 1 and 0 elsewhere",
										ByArith(past, inside, value, slope, derivative))
								})
							c.Otherwise(
								"past the simplex the coordinate is zero",
								func(d *Argument, beyond Fact) {
									d.Show(
										"the slope is 0",
										ByArith(past, beyond, value, slope, derivative))
								})
						})
				}))
			a.Show(
				"the two parts",
				By(smooth, jacobian))
		}),
})}

// AffineCoordinatesFirstFace — the first coface after the affine coordinates
// of the reduced k-simplex is the affine coordinates of the reduced
// (k + 1)-simplex after them: both put a zero in front of the affine
// coordinates, since those sum to 1.
var AffineCoordinatesFirstFace = affineCoordinatesFirstFaceThm{family.Add(registry.ProofEntry{
	Name: "AffineCoordinatesFirstFace",
	Key:  "prop_82fec97167c58333",
	Build: family.Theorem(
		"∀k:num. "+
			"    euclidean_coface(0) ∘ simplex_affine_coordinates(k) = "+
			"    simplex_affine_coordinates(k + 1) ∘ simplex_affine_coordinates(k)",
		func(a *Argument, k *Expr[Nat]) {
			a.Show(
				"the two maps agree at every point y and coordinate i",
				Funext(),
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					b.FixAs[Nat]("i")
					coordinates := b.TermAs[point]("simplex_affine_coordinates(k, y)")
					shifted := b.Have(
						"the coordinates after the first are y's",
						"∀l:num. l < k ⇒ simplex_affine_coordinates(k, y, l + 1) = y(l)",
						ByArith(AffineCoordinatesDef))
					rest := b.Have(
						"so they sum as y's do",
						"Σ_{l<k} simplex_affine_coordinates(k, y, l + 1) = Σ_{l<k} y(l)",
						By(shifted, real_sum.Congruence))
					total := b.Have(
						"the affine coordinates of y sum to 1, the first being 1 less that sum",
						"Σ_{l<k + 1} simplex_affine_coordinates(k, y, l) = &1",
						ByArith(
							At(real_sum.SumBelowPeelFirst, k, coordinates),
							rest,
							AffineCoordinatesDef.At(k, y, b.TermAs[Nat]("0"))))
					b.Do(
						Simp(Fwd(functions.ComposeApply), Fwd(AffineCoordinatesDef), Fwd(EuclideanCofaceDef)))
					sum := b.Simplified(total, Fwd(AffineCoordinatesDef))
					b.Cases(b.TermAs[Bool]("i ≤ k + 1"))
					b.When(
						"within the (k + 1)-simplex each coordinate moves up one "+
							"place behind the zero, which is 1 less the coordinate sum",
						func(c *Argument, inside Fact) {
							c.Show(
								"both read the coordinates of A_k(y) one place up, behind 1 − 1 = 0",
								ByArith(sum, inside))
						})
					b.Otherwise(
						"beyond it both are zero",
						func(c *Argument, beyond Fact) {
							c.Show(
								"both are zero",
								ByArith(sum, beyond))
						})
				}))
		}),
})}

// AffineCoordinatesFace — for j ≤ k, the coface inserting a zero at place
// j + 1 after the affine coordinates of the reduced k-simplex is the affine
// coordinates of the reduced (k + 1)-simplex after the coface inserting a
// zero at place j: the inserted zero leaves the coordinate sum (CofaceSum),
// and so the vertex coordinate, unchanged.
var AffineCoordinatesFace = affineCoordinatesFaceThm{family.Add(registry.ProofEntry{
	Name: "AffineCoordinatesFace",
	Key:  "prop_4cbcf65782715d3c",
	Build: family.Theorem(Statement{
		Binders:    "∀k j:num.",
		Hypotheses: []string{"j ≤ k"},
		Conclusion: "euclidean_coface(j + 1) ∘ simplex_affine_coordinates(k) = " +
			"simplex_affine_coordinates(k + 1) ∘ euclidean_coface(j)",
	}, func(a *Argument, k, j *Expr[Nat], below Fact) {
		a.Show(
			"the two maps agree at every point y and coordinate i",
			Funext(),
			Derive(func(b *Argument) {
				y := b.FixAs[point]("y")
				b.FixAs[Nat]("i")
				sum := b.Have(
					"inserting the zero keeps the sum of the first coordinates",
					"Σ_{l<k + 1} euclidean_coface(j, y, l) = Σ_{l<k} y(l)",
					By(below, CofaceSum.At(j, y, k)))
				b.Do(Simp(Fwd(functions.ComposeApply), Fwd(AffineCoordinatesDef)), sum.Rw())
				b.Do(Simp(Fwd(EuclideanCofaceDef)))
				b.Cases(b.TermAs[Bool]("i ≤ j"))
				b.When(
					"up to place j",
					func(c *Argument, early Fact) {
						c.Cases(c.TermAs[Bool]("i = 0"))
						c.When(
							"the vertex coordinate is 1 less the sum of y's",
							func(d *Argument, vertex Fact) {
								d.Show(
									"both are 1 less the sum of y's coordinates",
									ByArith(below, early, vertex))
							})
						c.Otherwise(
							"before the inserted zero both read y one place down",
							func(d *Argument, other Fact) {
								d.Show(
									"both are y(i − 1)",
									ByArith(below, early, other))
							})
					})
				b.Otherwise(
					"past place j",
					func(c *Argument, late Fact) {
						c.Cases(c.TermAs[Bool]("i ≤ k + 1"))
						c.When(
							"within the (k + 1)-simplex",
							func(d *Argument, inside Fact) {
								d.Cases(d.TermAs[Bool]("i = j + 1"))
								d.When(
									"the inserted zero",
									func(e *Argument, zero Fact) {
										e.Show(
											"both are zero",
											ByArith(below, late, inside, zero))
									})
								d.Otherwise(
									"after the inserted zero both read y two places down",
									func(e *Argument, after Fact) {
										e.Show(
											"both are y(i − 2)",
											ByArith(below, late, inside, after))
									})
							})
						c.Otherwise(
							"beyond the (k + 1)-simplex both are zero",
							func(d *Argument, beyond Fact) {
								d.Show(
									"both are zero",
									ByArith(below, late, beyond))
							})
					})
			}))
	}),
})}

// CofaceSmooth — the coface inserting a zero at place j is a smooth map of ℝᵏ
// into ℝᵏ⁺¹ whose Jacobian on ℝᵏ is the identity frame of ℝᵏ⁺¹ with column j
// deleted, for every j (past place k it moves no coordinate of a k-vector):
// it is linear, and its matrix carries e_b to e_b before place j and to
// e_(b + 1) from place j on.
var CofaceSmooth = cofaceSmoothThm{family.Add(registry.ProofEntry{
	Name: "CofaceSmooth",
	Key:  "prop_f8b1c7d0fb9af8a2",
	Build: family.Theorem(Statement{
		Binders: "∀k j:num.",
		Conclusion: "vec_smooth_map_on⟨k, k + 1⟩({x:num → real | vec⟨k⟩(x)}, euclidean_coface(j)) ∧ " +
			"(∀y:(num → real). " +
			"    vec⟨k⟩(y) ⇒ " +
			"    vec_jacobian_matrix⟨k, k + 1⟩(euclidean_coface(j), y) = " +
			"    (λa:num. λb:num. COND(a < k + 1 ∧ b < k, COND(a = COND(b < j, b, b + 1), &1, &0), &0)))",
	}, func(a *Argument, k, j *Expr[Nat]) {
		vectors := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(x)}")
		lands := a.Have(
			"the coface carries ℝᵏ into ℝᵏ⁺¹",
			"∀u:(num → real). vec⟨k⟩(u) ⇒ vec⟨k + 1⟩(euclidean_coface(j, u))",
			Simp(Fwd(vec_space.VecDef), Fwd(EuclideanCofaceDef)),
			Derive(func(b *Argument) {
				b.FixAs[point]("u")
				vanishes := b.Assume()
				i := b.FixAs[Nat]("i")
				past := b.Assume()
				b.Show(
					"past place k + 1 each coordinate is 0 or a coordinate of u past place k",
					ByArith(past, vanishes.At(i), vanishes.At(b.TermAs[Nat]("i - 1"))))
			}))
		linearSmooth := a.Have(
			"so, linear, it is smooth on ℝᵏ with its matrix for Jacobian",
			"vec_smooth_map_on⟨k, k + 1⟩({x:num → real | vec⟨k⟩(x)}, euclidean_coface(j)) ∧ "+
				"(∀y:(num → real). "+
				"    y ∈ {x:num → real | vec⟨k⟩(x)} ⇒ "+
				"    vec_jacobian_matrix⟨k, k + 1⟩(euclidean_coface(j), y) = matrix_of(k, euclidean_coface(j)))",
			By(
				set_order.SubsetRefl.At(vectors),
				CofaceLinear.At(j),
				lands,
				At(
					vec_smooth.LinearSmoothMap,
					k,
					a.TermAs[Nat]("k + 1"),
					vectors,
					a.TermAs[pointMap]("euclidean_coface(j)"))))
		matrix := a.Have(
			"whose columns are the basis vectors, moved up one place from place j on",
			"matrix_of(k, euclidean_coface(j)) = "+
				"(λa:num. λb:num. COND(a < k + 1 ∧ b < k, COND(a = COND(b < j, b, b + 1), &1, &0), &0))",
			Funext(),
			Simp(Fwd(matrix.MatrixOfDef), Fwd(EuclideanCofaceDef), Fwd(vec_space.BasisVectorDef)),
			ByArith())
		a.Show(
			"smooth, with that Jacobian",
			By(linearSmooth, matrix))
	}),
})}
