// coordinates.go — a map into ℝⁿ read by its coordinates: each
// coordinate is a continuous real function on ℝⁿ, a map from a space into
// ℝⁿ is continuous exactly when its n coordinates are, and continuous at a
// point where they are, its values near the point being n-vectors; so a
// linear map carrying ℝᵐ into ℝⁿ is continuous, each of its coordinates
// a sum of constant multiples of coordinates, and appending a coordinate is
// continuous from ℝⁿ × ℝ to ℝⁿ⁺¹; the unit cube, cut out of ℝⁿ by its
// coordinates, is closed, and holds the zero vector.

package euclidean_topology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CoordinateContinuous — every coordinate is a continuous real function on
// ℝⁿ. Below n the gap between two coordinates is at most the distance
// between the vectors, so δ = ε serves at every point; from n on every
// point of ℝⁿ has the coordinate 0, and the map agrees there with the
// constant 0 (ConstantContinuous).
var CoordinateContinuous = coordinateContinuousThm{family.Add(registry.ProofEntry{
	Name: "CoordinateContinuous",
	Key:  "prop_75051f075a876a49",
	Build: family.Theorem(
		"∀n i:num. continuous_map(euclidean_topology(n), real_topology, λx:(num → real). x(i))",
		func(a *Argument, n, i *Expr[Nat]) {
			a.Cases(a.Term("i < n"))
			a.When(
				"a coordinate below n is at most the norm",
				func(b *Argument, below Fact) {
					gap := b.Have(
						"a coordinate gap is at most the distance",
						"∀x y:(num → real). dist(x(i), y(i)) ≤ dist⟨n⟩(x, y)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("x")
							c.FixAs[Fun[Nat, Real]]("y")
							c.Show(
								"the coordinate i of x - y is at most its norm",
								By(
									below,
									euclidean.ComponentLeNorm.At(i, c.VecAt[Real](n, "x - y")),
									vec_space.VecSubDef,
									euclidean.VecDistDef,
									real_sgn_abs.RealDistDef))
						}))
					near := b.Have(
						"within ε of x in ℝⁿ the coordinate is within ε of x(i)",
						Statement{
							Binders: "∀x:(num → real). ∀ε:real.",
							Hypotheses: []string{
								"vec⟨n⟩(x)",
								"&0 < ε",
							},
							Conclusion: "∃δ:real. " +
								"    &0 < δ ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < δ ⇒ dist(x(i), y(i)) < ε)",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Real]]("x")
							eps := c.FixAs[Real]("ε")
							given := c.Assume()
							c.Take(eps)
							c.Show(
								"δ = ε serves",
								ByArith(gap.At(x), given))
						}))
					b.Show(
						"which is continuity between the metric topologies of ℝⁿ and of the line",
						Simp(Fwd(EuclideanTopologyDef), Fwd(real_topology.RealTopologyMetric)),
						By(near, metric_space.ContinuousMapIff, real_topology.RealMetric, set_basic.InUniv))
				})
			a.Otherwise(
				"from n on the coordinate is the constant 0 on ℝⁿ",
				func(b *Argument, past Fact) {
					constant := b.Have(
						"the constant 0 is continuous on ℝⁿ",
						"continuous_map(euclidean_topology(n), real_topology, λx:(num → real). &0)",
						Cite(ConstantContinuous))
					agree := b.Have(
						"an n-vector is 0 from index n on, so at i",
						"∀x:(num → real). x ∈ ⋃euclidean_topology(n) ⇒ &0 = x(i)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("x")
							inSpace := c.Assume()
							vector := c.Have(
								"x is an n-vector, a point of ℝⁿ",
								"vec⟨n⟩(x)",
								BySets(inSpace, EuclideanSpace.At(n)))
							c.Show(
								"i is at least n, so x(i) is 0",
								ByArith(past, c.Unfolded(vector, vec_space.VecDef).At(i)))
						}))
					b.Show(
						"so the coordinate, agreeing with the constant 0 on ℝⁿ, is continuous",
						By(agree, continuous.Eq.Read(constant)))
				})
		}),
})}

// ContinuousIffCoordinates — a map from a space into ℝⁿ is continuous
// exactly when it takes its values in ℝⁿ and each of its n coordinates is
// a continuous real function. Forward, a coordinate of the map is the
// coordinate map after it (CoordinateContinuous). Backward, continuity is
// continuity at every point (continuous.ContinuousIffAt): at a point x of
// the space each coordinate is continuous, and the space itself is an open
// set about x that f sends to n-vectors, so f is continuous at x
// (ContinuousAtCoordinates).
var ContinuousIffCoordinates = continuousIffCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "ContinuousIffCoordinates",
	Key:  "prop_422066816a38dd61",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀f:(A → num → real).",
		Hypotheses: []string{
			"is_topology(T)",
		},
		Conclusion: "continuous_map(T, euclidean_topology(n), f) ⇔ " +
			"(∀x:A. x ∈ ⋃T ⇒ vec⟨n⟩(f(x))) ∧ (∀i:num. i < n ⇒ continuous_map(T, real_topology, λx:A. f(x)(i)))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		f *Arrow[A, Fun[Nat, Real]],
		topology Fact,
	) {
		type point = Fun[Nat, Real]
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		a.Iff()
		a.Forward(
			"a continuous map into ℝⁿ takes its values there, "+
				"and its coordinates are the coordinate maps after it",
			func(b *Argument, continuity Fact) {
				values := b.Have(
					"f carries the points of the space to n-vectors",
					"∀x:A. x ∈ ⋃T ⇒ vec⟨n⟩(f(x))",
					BySets(continuous.MapsInto.Read(continuity), EuclideanSpace.At(n)))
				coordinates := b.Have(
					"the coordinate i of f is the coordinate map at i after f",
					"∀i:num. continuous_map(T, real_topology, λx:A. f(x)(i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Show(
							"a composite of continuous maps is continuous",
							By(
								continuous.Compose.Read(continuity).At(line, c.TermAs[Fun[point, Real]]("λx:(num → real). x(i)")),
								CoordinateContinuous.At(n, i),
								functions.ComposeApply))
					}))
				b.Show(
					"both hold",
					By(values, coordinates))
			})
		a.Backward(
			"at every point of the space the coordinates are continuous, so f is",
			func(b *Argument, coordinatewise Fact) {
				parts := b.Conjuncts(
					coordinatewise,
					"f takes its values in ℝⁿ",
					"each coordinate below n is continuous")
				values, coordinates := parts[0], parts[1]
				pointwise := b.Have(
					"f is continuous at every point of the space",
					"∀x:A. x ∈ ⋃T ⇒ continuous_map_at(T, euclidean_topology(n), f, x)",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						inSpace := c.Assume()
						coordinatesAt := c.Have(
							"each coordinate below n is continuous at x",
							"∀i:num. i < n ⇒ continuous_map_at(T, real_topology, λy:A. f(y)(i), x)",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								below := d.Assume()
								d.Show(
									"a continuous map is continuous at every point",
									By(
										topology,
										inSpace,
										coordinates.At(i),
										below,
										continuous.ContinuousIffAt.At(T, line, d.TermAs[Fun[A, Real]]("λy:A. f(y)(i)"))))
							}))
						c.Show(
							"the space is an open set about x that f sends to n-vectors",
							By(
								topology,
								inSpace,
								values,
								coordinatesAt,
								topological_space.SpaceOpen.Read(topology),
								ContinuousAtCoordinates.At(n, T, f, c.TermAs[Set[A]]("⋃T"), x)))
					}))
				b.Show(
					"and a map continuous at every point is continuous",
					By(
						topology,
						pointwise,
						continuous.ContinuousIffAt.At(T, b.TermAs[Set[Set[point]]]("euclidean_topology(n)"), f)))
			})
	}),
})}

// ContinuousAtCoordinates — a map from a space into ℝⁿ is continuous at a
// point x when each of its n coordinates is continuous at x and it takes
// n-vector values on an open set s about x, which the coordinates cannot
// give: they do not control the values past n, and an open set of ℝⁿ holds
// only n-vectors. An open v about f(x) holds the ball of some radius r
// about it; each coordinate stays within r/(n + 1) of its value at x on
// some open set about x, and s met with those n sets is an open set about
// x, finitely many open sets meeting, on which f(y) is an n-vector within
// r of f(x) (euclidean.CoordinateDistBound), so in v.
var ContinuousAtCoordinates = continuousAtCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "ContinuousAtCoordinates",
	Key:  "prop_fe08bec44ed04d06",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀f:(A → num → real). ∀s:set(A). ∀x:A.",
		Hypotheses: []string{
			"is_topology(T)",
			"s ∈ T",
			"x ∈ s",
			"∀y:A. y ∈ s ⇒ vec⟨n⟩(f(y))",
			"∀i:num. i < n ⇒ continuous_map_at(T, real_topology, λy:A. f(y)(i), x)",
		},
		Conclusion: "continuous_map_at(T, euclidean_topology(n), f, x)",
		Abbrev: Abbrev{
			// r and c are the radius and the open sets the proof chooses below, not binders of the statement.
			{Name: "radius", Text: "r / (&n + &1)"},
			{Name: "neighbourhoods", Text: "insert(s, image(c, {i:num | i < n}))"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		topology topological_space.IsTopologyFact[on.T],
		f *Arrow[A, Fun[Nat, Real]],
		s *Expr[Set[A]],
		x *Expr[A],
		open, inS, values, coordinates Fact,
	) {
		type point = Fun[Nat, Real]
		local := a.Simplified(coordinates, Fwd(real_valued.ContinuousAtRealIff))
		receives := a.Have(
			"every open set v about f(x) receives an open set about x",
			Statement{
				Binders:    "∀v:set(num → real).",
				Hypotheses: []string{"v ∈ euclidean_topology(n)", "f(x) ∈ v"},
				Conclusion: "∃u:set(A). u ∈ T ∧ x ∈ u ∧ ∀y:A. y ∈ u ⇒ f(y) ∈ v",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Set[point]]("v")
				around := b.Assume()
				r, ball := b.ObtainAs[Real](
					"v holds the ball of some radius r about f(x)",
					"∃r:real. &0 < r ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(f(x), y) < r ⇒ y ∈ v)",
					By(around, OpenIff.At(n, v)))
				radius := b.Conjuncts(
					ball,
					"r is positive",
					"the ball of radius r about f(x) lies in v")
				near := b.Have(
					"each coordinate i < n stays within r/(n + 1) of its value at x on some open set about x",
					"∀i:num. i < n ⇒ ∃u:set(A). u ∈ T ∧ x ∈ u ∧ (∀y:A. y ∈ u ⇒ |f(y)(i) - f(x)(i)| < «radius»)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						atI := c.Conjuncts(
							GroupPremises(below, local.At(i)),
							"x is a point of the space",
							"for every ε > 0 some open set about x keeps the coordinate i within ε of f(x)(i)")
						c.Show(
							"the coordinate i is continuous at x, and the radius r/(n + 1) is positive",
							ByArith(atI[1].At(c.TermAs[Real]("«radius»")), radius[0]))
					}))
				_, chosen := b.ObtainAs[Fun[Nat, Set[A]]](
					"choose such an open set c(i) for each coordinate i < n",
					"∃c:(num → set(A)). ∀i:num. "+
						"    i < n ⇒ c(i) ∈ T ∧ x ∈ c(i) ∧ ∀y:A. y ∈ c(i) ⇒ |f(y)(i) - f(x)(i)| < «radius»",
					By(near))
				finitelyMany := b.Have(
					"s and the n chosen sets are finitely many sets, at least one",
					"finite(«neighbourhoods») ∧ ¬(«neighbourhoods» = ∅)",
					Simp(Fwd(finite_set.FiniteInsert), Fwd(set_algebra.InsertNotEmpty)),
					By(finite_set.FiniteImage, num_segment.FiniteBelowStrict.At(n)))
				allOpen := b.Have(
					"each of them is open",
					"«neighbourhoods» ⊆ T",
					Simp(Fwd(set_order.InsertSubset), Fwd(set_image.ImageSubsetIff)),
					By(open, chosen))
				meetOpen := b.Have(
					"so they meet in an open set",
					"⋂«neighbourhoods» ∈ T",
					By(finitelyMany, allOpen, topological_space.IntersOpen.Read(topology)))
				xIn := b.Have(
					"x lies in the meet, as it lies in s and in each c(i)",
					"x ∈ ⋂«neighbourhoods»",
					Simp(Fwd(set_algebra.IntersInsert), Fwd(set_image.IntersImage)),
					BySets(inS, chosen))
				estimate := b.Have(
					"a point of s whose n coordinates lie within r/(n + 1) of those of f(x) has its image in v",
					"∀y:A. y ∈ s ∧ (∀i:num. i < n ⇒ |f(y)(i) - f(x)(i)| < «radius») ⇒ f(y) ∈ v",
					Derive(func(c *Argument) {
						y := c.FixAs[A]("y")
						nearby := c.Conjuncts(
							c.Assume(),
							"y lies in s",
							"the n coordinates of f(y) lie within r/(n + 1) of those of f(x)")
						c.Show(
							"so f(y), an n-vector as y lies in s, lies within r of f(x), in the ball about f(x) inside v",
							By(
								values.At(y),
								nearby[0],
								radius[0],
								nearby[1],
								radius[1].At(f.Apply(y)),
								euclidean.CoordinateDistBound.At(c.VecAt[Real](n, "f(x)"), c.VecAt[Real](n, "f(y)"), r)))
					}))
				inside := b.Have(
					"f carries the meet into v",
					"∀y:A. y ∈ ⋂«neighbourhoods» ⇒ f(y) ∈ v",
					Simp(Fwd(set_algebra.IntersInsert), Fwd(set_image.IntersImage)),
					BySets(estimate, chosen))
				b.Take(b.TermAs[Set[A]]("⋂«neighbourhoods»"))
				b.Show(
					"the meet is an open set about x that f carries into v",
					By(meetOpen, xIn, inside))
			}))
		a.Show(
			"so f, an n-vector at the point x of s, is continuous at x",
			Simp(Fwd(continuous.ContinuousMapAtDef)),
			BySets(open, inS, values.At(x), EuclideanSpace.At(n), receives))
	}),
})}

// LinearContinuous — a linear map that carries ℝᵐ into ℝⁿ is continuous
// from ℝᵐ to ℝⁿ. On ℝᵐ the map acts as its matrix does
// (matrix.MatrixWorks), so its coordinate i at x is the sum over j < m of
// the matrix's entry (i, j) times x(j); each term is a constant times a
// coordinate of x, and a finite sum of continuous real functions is
// continuous. Each coordinate of f agrees with such a sum on ℝᵐ, so it is
// continuous, and f, taking its values in ℝⁿ, is continuous as its
// coordinates are.
var LinearContinuous = linearContinuousThm{family.Add(registry.ProofEntry{
	Name: "LinearContinuous",
	Key:  "prop_8e5b9657e23da8b7",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"vec_linear(f)",
			"∀x:(num → real). vec⟨m⟩(x) ⇒ vec⟨n⟩(f(x))",
		},
		Conclusion: "continuous_map(euclidean_topology(m), euclidean_topology(n), f)",
	}, func(a *Argument, m, n *Expr[Nat], f *VecFun[Real, DimM, DimN], linear, landing Fact) {
		type point = Fun[Nat, Real]
		space := a.TermAs[Set[Set[point]]]("euclidean_topology(m)")
		topology := EuclideanTopology.At(m)

		matrixForm := a.Have(
			"on ℝᵐ the coordinate i of f is the i-th row of its matrix against the point",
			"∀i:num. ∀x:(num → real). vec⟨m⟩(x) ⇒ f(x)(i) = Σ_{j<m} matrix_of(m, f, i, j) * x(j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[point]("x")
				b.Assume()
				b.Show(
					"f acts on x as its matrix does, whose action at i pairs the i-th row with x, a sum of products",
					Simp(
						Rev(matrix.MatrixWorks.Read(real_ring.CommRing)),
						Fwd(matrix.MatrixActDef),
						Fwd(euclidean.DotIsSum)),
					Refl())
			}))
		coordinates := a.Have(
			"so each coordinate of f is continuous on ℝᵐ",
			"∀i:num. continuous_map(euclidean_topology(m), real_topology, λx:(num → real). f(x)(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				terms := b.Have(
					"each term of the sum is a constant times a coordinate",
					"∀j:num. "+
						"    continuous_map(euclidean_topology(m), "+
						"        real_topology, "+
						"        λx:(num → real). matrix_of(m, f, i, j) * x(j))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.Show(
							"a product of continuous real functions is continuous",
							By(
								topology,
								real_valued.ContinuousRealConstant.At(space, c.TermAs[Real]("matrix_of(m, f, i, j)")),
								CoordinateContinuous.At(m, j),
								real_valued.ContinuousRealMul.At(
									space,
									c.TermAs[Fun[point, Real]]("λx:(num → real). matrix_of(m, f, i, j)"),
									c.TermAs[Fun[point, Real]]("λx:(num → real). x(j)"))))
					}))
				sum := b.Have(
					"so is their sum over j < m",
					"continuous_map(euclidean_topology(m), "+
						"    real_topology, "+
						"    λx:(num → real). Σ_{j<m} matrix_of(m, f, i, j) * x(j))",
					By(
						terms,
						topology,
						real_valued.ContinuousRealSum.At(
							space,
							b.TermAs[Fun2[Nat, point, Real]]("λj:num. λx:(num → real). matrix_of(m, f, i, j) * x(j)"),
							m)))
				agree := b.Have(
					"the coordinate i of f is that sum at every point of ℝᵐ",
					"∀x:(num → real). x ∈ ⋃euclidean_topology(m) ⇒ Σ_{j<m} matrix_of(m, f, i, j) * x(j) = f(x)(i)",
					BySets(matrixForm.At(i), EuclideanSpace.At(m)))
				b.Show(
					"and a map agreeing on the space with a continuous one is continuous",
					By(agree, continuous.Eq.Read(sum)))
			}))
		a.Show(
			"f takes ℝᵐ into ℝⁿ and its coordinates are continuous, so f is continuous",
			BySets(
				landing,
				coordinates,
				topology,
				EuclideanSpace.At(m),
				ContinuousIffCoordinates.At(n, space, f)))
	}),
})}

// AppendCoordinateVec — appending a coordinate at n to an n-vector gives an
// (n + 1)-vector: past n both are zero.
var AppendCoordinateVec = appendCoordinateVecThm{family.Add(registry.ProofEntry{
	Name: "AppendCoordinateVec",
	Key:  "prop_3bfe0aef2e766df1",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀a:(num → real). ∀t:real.",
		Hypotheses: []string{
			"vec⟨n⟩(a)",
		},
		Conclusion: "vec⟨n + 1⟩(«append»(a, t))",
	}, func(arg *Argument, n *Expr[Nat], a *Expr[Fun[Nat, Real]], t *Expr[Real], short Fact) {
		arg.Show(
			"past n both are zero",
			Unfold(vec_space.VecDef),
			arg.ForEach(func(i *Expr[Nat]) Action { return ByArith(short.At(i)) }))
	}),
})}

// AppendTruncation — truncating an (n + 1)-vector a to its first n
// coordinates gives an n-vector, and appending a(n) = t to it gives a back.
// Coordinate by coordinate: at n the value is t, below n the truncation keeps
// a(i), and past n both sides vanish.
var AppendTruncation = appendTruncationThm{family.Add(registry.ProofEntry{
	Name: "AppendTruncation",
	Key:  "prop_660301148b2de81c",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀a:(num → real). ∀t:real.",
		Hypotheses: []string{
			"vec⟨n + 1⟩(a)",
			"a(n) = t",
		},
		Conclusion: "vec⟨n⟩(λi:num. COND(i < n, a(i), &0)) ∧ " +
			"«append»(λi:num. COND(i < n, a(i), &0), t) = a",
	},
		func(arg *Argument, n *Expr[Nat], a *Arrow[Nat, Real], t *Expr[Real], isVector, last Fact) {
			beyond := arg.Unfolded(isVector, vec_space.VecDef)
			truncated := arg.Have(
				"the truncation vanishes from n on, so it is an n-vector",
				"vec⟨n⟩(λi:num. COND(i < n, a(i), &0))",
				Unfold(vec_space.VecDef),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					past := b.Assume()
					b.Show(
						"from n on the test i < n fails and the truncation is zero",
						ByArith(Normalized, past))
				}))
			restored := arg.Have(
				"appending t to the truncation gives back a",
				"«append»(λi:num. COND(i < n, a(i), &0), t) = a",
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.Term("i = n"))
					b.When(
						"at n the value is t, which is a(n)",
						func(c *Argument, atN Fact) {
							c.Show(
								"t = a(n)",
								ByArith(Normalized, atN, last))
						})
					b.Otherwise(
						"off n the value is the truncation's",
						func(c *Argument, offN Fact) {
							c.Cases(c.Term("i < n"))
							c.When(
								"below n the truncation keeps a(i)",
								func(d *Argument, below Fact) {
									d.Show(
										"both sides are a(i)",
										By(offN, below))
								})
							c.Otherwise(
								"past n both sides vanish, a being an (n + 1)-vector",
								func(d *Argument, notBelow Fact) {
									past := d.Have(
										"i is past n",
										"n + 1 ≤ i",
										ByArith(notBelow, offN))
									d.Show(
										"a(i) = 0",
										By(notBelow, offN, beyond.At(i), past))
								})
						})
				}))
			arg.Show(
				"the truncation is an n-vector, and appending t to it restores a",
				By(truncated, restored))
		}),
})}

// AppendCoordinateContinuous — appending a coordinate is continuous, from
// ℝⁿ × ℝ to ℝⁿ⁺¹: the map takes its values in ℝⁿ⁺¹, its coordinate n is
// the second projection and every other coordinate i is the coordinate i
// of the first, so each coordinate is continuous, and a map into ℝⁿ⁺¹
// with continuous coordinates is continuous (ContinuousIffCoordinates).
var AppendCoordinateContinuous = appendCoordinateContinuousThm{family.Add(registry.ProofEntry{
	Name: "AppendCoordinateContinuous",
	Key:  "prop_c496f674077117e4",
	Build: family.Theorem(
		"∀n:num. "+
			"    continuous_map(product_topology(euclidean_topology(n), real_topology), "+
			"        euclidean_topology(n + 1), "+
			"        λp:prod(num → real, real). «append»(fst(p), snd(p)))",
		func(a *Argument, n *Expr[Nat]) {
			type point = Fun[Nat, Real]
			type pair = Prod[point, Real]
			space := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			product := a.TermAs[Set[Set[pair]]]("product_topology(euclidean_topology(n), real_topology)")
			topology := a.Have(
				"the product of ℝⁿ and the line is a space",
				"is_topology(product_topology(euclidean_topology(n), real_topology))",
				By(
					product_topology.ProductTopology.At(space, line),
					EuclideanTopology.At(n),
					real_topology.RealTopology))
			values := a.Have(
				"the map carries the product's points to (n + 1)-vectors",
				Statement{
					Binders: "∀p:prod(num → real, real).",
					Hypotheses: []string{
						"p ∈ ⋃product_topology(euclidean_topology(n), real_topology)",
					},
					Conclusion: "vec⟨n + 1⟩(«append»(fst(p), snd(p)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[pair]("p")
					inProduct := b.Assume()
					inSpace := b.Have(
						"its first part is a point of ℝⁿ",
						"fst(p) ∈ ⋃euclidean_topology(n)",
						BySets(inProduct, product_topology.ProductSpace.At(space, line), set_product.InCrossProjections))
					first := b.Have(
						"so it is an n-vector",
						"vec⟨n⟩(fst(p))",
						BySets(inSpace, EuclideanSpace.At(n)))
					b.Show(
						"and appending keeps it a vector",
						By(
							first,
							AppendCoordinateVec.At(proof.Inhabit(b.VecAt[Real](n, "fst(p)"), first), b.TermAs[Real]("snd(p)"))))
				}))
			coordinates := a.Have(
				"each coordinate is continuous",
				"∀i:num. "+
					"    continuous_map(product_topology(euclidean_topology(n), real_topology), "+
					"        real_topology, "+
					"        λp:prod(num → real, real). COND(i = n, snd(p), fst(p)(i)))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.Term("i = n"))
					b.When(
						"the coordinate n is the second projection",
						func(c *Argument, last Fact) {
							c.Show(
								"which is continuous",
								last.Rw(),
								Cite(product_topology.SndContinuous))
						})
					b.Otherwise(
						"any other coordinate is that coordinate of the first projection",
						func(c *Argument, earlier Fact) {
							c.Show(
								"the coordinate map at i after the first projection",
								By(
									earlier,
									continuous.Compose.At(
										product,
										space,
										c.TermAs[Fun[pair, point]]("fst"),
										line,
										c.TermAs[Fun[point, Real]]("λx:(num → real). x(i)")),
									product_topology.FstContinuous.At(space, line),
									CoordinateContinuous.At(n, i),
									functions.ComposeApply))
						})
				}))
			a.Show(
				"so the map is continuous, coordinate by coordinate",
				By(
					topology,
					values,
					coordinates,
					ContinuousIffCoordinates.At(
						a.TermAs[Nat]("n + 1"),
						product,
						a.TermAs[Fun2[pair, Nat, Real]]("λp:prod(num → real, real). «append»(fst(p), snd(p))"))))
		}),
})}

// AppendContinuous — appending is continuous in each variable: x ↦ «append»(x, t)
// from ℝⁿ into ℝⁿ⁺¹ at each t, and t ↦ «append»(x, t) from the line into
// ℝⁿ⁺¹ at each n-vector x. Each is the joint map, continuous on ℝⁿ × ℝ
// (AppendCoordinateContinuous), after a map into ℝⁿ × ℝ: x ↦ (x, t), whose
// components are the identity and a constant, and t ↦ (x, t), the slice of
// the product at x.
var AppendContinuous = appendContinuousThm{family.Add(registry.ProofEntry{
	Name: "AppendContinuous",
	Key:  "prop_6fc706211da78279",
	Build: family.Theorem(Statement{
		Binders: "∀n:num.",
		Conclusion: "(∀t:real. " +
			"    continuous_map(euclidean_topology(n), " +
			"        euclidean_topology(n + 1), " +
			"        λx:(num → real). «append»(x, t))) ∧ " +
			"(∀x:(num → real). " +
			"    vec⟨n⟩(x) ⇒ " +
			"    continuous_map(real_topology, euclidean_topology(n + 1), λt:real. «append»(x, t)))",
	}, func(a *Argument, n *Expr[Nat]) {
		type point = Fun[Nat, Real]
		type pair = Prod[point, Real]
		space := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		next := a.TermAs[Set[Set[point]]]("euclidean_topology(n + 1)")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		product := a.TermAs[Set[Set[pair]]]("product_topology(euclidean_topology(n), real_topology)")
		appending := a.TermAs[Fun[pair, point]]("λp:prod(num → real, real). «append»(fst(p), snd(p))")
		a.Do(SplitConj(
			Case(
				"x ↦ «append»(x, t) is pairing with t followed by appending",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					pairing := b.Have(
						"x ↦ (x, t) is continuous into ℝⁿ × ℝ, its components the identity and the constant t",
						"continuous_map(euclidean_topology(n), "+
							"    product_topology(euclidean_topology(n), real_topology), "+
							"    λx:(num → real). (x, t))",
						Simp(
							Fwd(EuclideanTopology),
							Fwd(product_topology.PairedContinuousIff),
							Fwd(pairs.Fst),
							Fwd(pairs.Snd)),
						By(
							continuous.Identity.At(space),
							EuclideanTopology.At(n),
							ConstantContinuous.At(n, t),
							functions.IdentityApply))
					composite := b.Simplified(
						GroupPremises(
							pairing,
							continuous.Compose.At(
								space,
								product,
								b.TermAs[Fun[point, pair]]("λx:(num → real). (x, t)"),
								next,
								appending)),
						Fwd(functions.ComposeApply),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd))
					b.Show(
						"appending after it is continuous into ℝⁿ⁺¹",
						By(composite, AppendCoordinateContinuous.At(n)))
				})),
			Case(
				"t ↦ «append»(x, t) is the slice of ℝⁿ × ℝ at x followed by appending",
				Derive(func(b *Argument) {
					x := b.VecFixAs[Real, DimN]("x")
					isVec := b.Assume()
					inSpace := b.Have(
						"x is a point of ℝⁿ",
						"x ∈ ⋃euclidean_topology(n)",
						BySets(isVec, EuclideanSpace.At(n)))
					composite := b.Simplified(
						continuous.Compose.At(
							line,
							product,
							b.TermAs[Fun[Real, pair]]("λt:real. (x, t)"),
							next,
							appending),
						Fwd(functions.ComposeApply),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd))
					b.Show(
						"the slice at x is continuous into ℝⁿ × ℝ, and appending after it into ℝⁿ⁺¹",
						By(
							inSpace,
							composite,
							real_topology.RealTopology,
							product_topology.SliceRightContinuous.At(space, line, x),
							AppendCoordinateContinuous.At(n)))
				}))))
	}),
})}

// CubeClosed — the unit cube is closed in ℝⁿ: it is ℝⁿ met with the n
// slabs 0 ≤ x(i) ≤ 1, each the preimage of the closed interval ⟦0, 1⟧
// under a continuous coordinate, and an intersection of closed sets is
// closed.
var CubeClosed = cubeClosedThm{family.Add(registry.ProofEntry{
	Name: "CubeClosed",
	Key:  "prop_2ac5821335cec6e1",
	Build: family.Theorem(
		"∀n:num. closed_in(euclidean_topology(n), unit_cube(n))",
		func(a *Argument, n *Expr[Nat]) {
			type point = Fun[Nat, Real]
			space := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			coordinates := a.Have(
				"the points of ℝⁿ whose coordinate i lies in ⟦0, 1⟧ form a closed set",
				"∀i:num. "+
					"    closed_in(euclidean_topology(n), "+
					"        preimage_on(⋃euclidean_topology(n), λx:(num → real). x(i), ⟦&0, &1⟧))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Show(
						"a coordinate is continuous, and ⟦0, 1⟧ is closed",
						By(
							CoordinateContinuous,
							continuous.ClosedPreimage.At(space, line, b.TermAs[Fun[point, Real]]("λx:(num → real). x(i)")),
							real_topology.ClosedIntervalClosed.At(b.TermAs[Real]("&0"), b.TermAs[Real]("&1"))))
				}))
			closedSlabs := a.Have(
				"ℝⁿ and the n slabs 0 ≤ x(i) ≤ 1 are closed",
				Statement{
					Binders: "∀c:(num → real) → bool.",
					Hypotheses: []string{
						"c ∈ " +
							"insert(⋃euclidean_topology(n), " +
							"    image(λi:num. preimage_on(⋃euclidean_topology(n), λx:(num → real). x(i), ⟦&0, &1⟧), " +
							"        {i:num | i < n}))",
					},
					Conclusion: "closed_in(euclidean_topology(n), c)",
				},
				Simp(Fwd(set_basic.ForallInInsert), Fwd(set_image.ForallInImage)),
				By(coordinates, topological_space.SpaceClosed, EuclideanTopology.At(n)))
			cubeIsMeet := a.Have(
				"the unit cube is their intersection",
				"unit_cube(n) = "+
					"⋂insert(⋃euclidean_topology(n), "+
					"    image(λi:num. preimage_on(⋃euclidean_topology(n), λx:(num → real). x(i), ⟦&0, &1⟧), "+
					"        {i:num | i < n}))",
				Simp(
					Fwd(set_algebra.IntersInsert),
					Fwd(set_image.IntersImage),
					Fwd(real_topology.RealClosedIntervalDef)),
				BySets(UnitCubeDef.At(n), EuclideanSpace.At(n)))
			a.Show(
				"so the unit cube is closed in ℝⁿ",
				cubeIsMeet.Rw(),
				By(
					closedSlabs,
					set_algebra.InsertNotEmpty,
					topological_space.IntersClosed,
					EuclideanTopology.At(n)))
		}),
})}

// CubeNonempty — the unit cube is not empty: it holds the zero vector,
// whose coordinates 0 lie in ⟦0, 1⟧.
var CubeNonempty = cubeNonemptyThm{family.Add(registry.ProofEntry{
	Name: "CubeNonempty",
	Key:  "prop_8a9cbca40969449",
	Build: family.Theorem(
		"∀n:num. unit_cube(n) ≠ ∅",
		func(a *Argument, n *Expr[Nat]) {
			bounds := a.Have(
				"zero lies in ⟦0, 1⟧",
				"&0 ≤ &0 ∧ &0 ≤ &1",
				ByArith())
			origin := a.Have(
				"the zero tuple lies in the unit cube",
				"(λi:num. &0) ∈ unit_cube(n)",
				BySets(UnitCubeDef.At(n), vec_space.VecDef, bounds))
			a.Show(
				"so the unit cube is not empty",
				By(Normalized, origin, set_basic.MemberNotEmpty))
		}),
})}
