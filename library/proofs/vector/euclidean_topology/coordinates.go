// coordinates.go — a map into ℝⁿ read by its coordinates: each
// coordinate is a continuous real function on ℝⁿ, and so is a linear
// functional on the plane; a map from a space into ℝⁿ is continuous
// exactly when its n coordinates are, and continuous at a point where
// they are, its values near the point being n-vectors; so a linear map
// carrying ℝᵐ into ℝⁿ is continuous, each of its coordinates
// a sum of constant multiples of coordinates, and appending a coordinate is
// continuous from ℝⁿ × ℝ to ℝⁿ⁺¹, so a function continuous at the points
// of a set W of ℝⁿ⁺¹ is continuous along each slice t ↦ «append»(y, t)
// that W holds over an interval; appending one parameter to two points
// keeps their distance; the cylinder over a compact set is compact, and
// about a point of an open set U, W holding the cylinder over U, a closed
// ball lies in U and a compact set inside W holds the cylinder over it;
// ℝᵐ × ℝⁿ is homeomorphic to ℝᵐ⁺ⁿ, a pair of vectors joined block after
// block; the unit cube, cut out of ℝⁿ by its coordinates, is closed, and
// holds the zero vector.

package euclidean_topology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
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

// LinearFunctionalContinuous — a linear functional on the plane is
// continuous: it is the sum of the two coordinates, each scaled by a
// constant, and sums and products of continuous real functions are
// continuous.
var LinearFunctionalContinuous = linearFunctionalContinuousThm{family.Add(registry.ProofEntry{
	Name: "LinearFunctionalContinuous",
	Key:  "prop_bf1d526e531eca33",
	Build: family.Theorem(
		"∀a:(num → real). "+
			"    continuous_map(euclidean_topology(2), "+
			"        real_topology, "+
			"        λx:(num → real). a(0) * x(0) + a(1) * x(1))",
		func(arg *Argument, a *Arrow[Nat, Real]) {
			two := arg.TermAs[Nat]("2")
			plane := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)")
			topology := EuclideanTopology.At(two)
			scaled := arg.Have(
				"each coordinate scaled by its constant is continuous",
				"continuous_map(euclidean_topology(2), real_topology, λx:(num → real). a(0) * x(0)) ∧ "+
					"continuous_map(euclidean_topology(2), real_topology, λx:(num → real). a(1) * x(1))",
				By(
					topology,
					CoordinateContinuous.At(two, arg.TermAs[Nat]("0")),
					CoordinateContinuous.At(two, arg.TermAs[Nat]("1")),
					ConstantContinuous.At(two, arg.TermAs[Real]("a(0)")),
					ConstantContinuous.At(two, arg.TermAs[Real]("a(1)")),
					real_valued.ContinuousRealMul.At(
						plane,
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). a(0)"),
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(0)")),
					real_valued.ContinuousRealMul.At(
						plane,
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). a(1)"),
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(1)"))))
			arg.Show(
				"and so is their sum",
				By(
					scaled,
					topology,
					real_valued.ContinuousRealAdd.At(
						plane,
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). a(0) * x(0)"),
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). a(1) * x(1)"))))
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

// CombinationContinuous — a combination f(x)•u(x) + g(x)•v(x) of two
// continuous maps into ℝⁿ, its coefficients continuous real functions, is
// continuous: past n both vectors vanish, and so does the combination, and
// its coordinate i is f(x)·u(x)(i) + g(x)·v(x)(i), a sum of products of
// continuous real functions.
var CombinationContinuous = combinationContinuousThm{family.Add(registry.ProofEntry{
	Name: "CombinationContinuous",
	Key:  "prop_9bd660dc05c6428f",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀f g:(A → real). ∀u v:(A → num → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"continuous_map(T, real_topology, f)",
			"continuous_map(T, real_topology, g)",
			"continuous_map(T, euclidean_topology(n), u)",
			"continuous_map(T, euclidean_topology(n), v)",
		},
		Conclusion: "continuous_map(T, euclidean_topology(n), λx:A. f(x) • u(x) + g(x) • v(x))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		T *Expr[Set[Set[A]]],
		f, g *Arrow[A, Real],
		u, v *Arrow[A, Fun[Nat, Real]],
		topology, fContinuous, gContinuous, uContinuous, vContinuous Fact,
	) {
		uCoordinates := a.Conjuncts(
			a.Simplified(uContinuous, Fwd(ContinuousIffCoordinates)),
			"u takes its values in ℝⁿ",
			"each coordinate of u below n is continuous")
		vCoordinates := a.Conjuncts(
			a.Simplified(vContinuous, Fwd(ContinuousIffCoordinates)),
			"v takes its values in ℝⁿ",
			"each coordinate of v below n is continuous")
		uVanishes := a.Unfolded(uCoordinates[0], vec_space.VecDef)
		vVanishes := a.Unfolded(vCoordinates[0], vec_space.VecDef)
		a.Show(
			"the combination takes its values in ℝⁿ and its coordinates are continuous",
			Simp(Fwd(ContinuousIffCoordinates), Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
			SplitConj(
				Case(
					"past n both vectors vanish, and so does the combination",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						inSpace := b.Assume()
						b.Do(Unfold(vec_space.VecDef))
						i := b.FixAs[Nat]("i")
						past := b.Assume()
						b.Show(
							"f(x)·0 + g(x)·0 is 0",
							ByArith(past, inSpace, uVanishes.At(x, i), vVanishes.At(x, i)))
					})),
				Case(
					"each coordinate is a sum of products of continuous real functions",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						below := b.Assume()
						b.Show(
							"sums and products of continuous real functions are continuous",
							By(
								below,
								topology,
								fContinuous,
								gContinuous,
								uCoordinates[1],
								vCoordinates[1],
								real_valued.ContinuousRealAdd.At(
									T,
									b.TermAs[Fun[A, Real]]("λx:A. f(x) * u(x)(i)"),
									b.TermAs[Fun[A, Real]]("λx:A. g(x) * v(x)(i)")),
								real_valued.ContinuousRealMul.At(T, f, b.TermAs[Fun[A, Real]]("λx:A. u(x)(i)")),
								real_valued.ContinuousRealMul.At(T, g, b.TermAs[Fun[A, Real]]("λx:A. v(x)(i)"))))
					}))))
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

// AppendSliceContinuous — a function continuous at the points of W is
// continuous along each slice t ↦ «append»(y, t) that W holds over ⟦a, b⟧:
// t ↦ «append»(y, t) is continuous from the line into ℝⁿ⁺¹
// (AppendContinuous), G after it is continuous at each t of ⟦a, b⟧, so on
// the subspace ⟦a, b⟧, which is continuity on ⟦a, b⟧.
var AppendSliceContinuous = appendSliceContinuousThm{family.Add(registry.ProofEntry{
	Name: "AppendSliceContinuous",
	Key:  "prop_60414eb9f18c3543",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀W:set(num → real). ∀G:((num → real) → real). ∀y:(num → real). ∀a b:real.",
		Hypotheses: []string{
			"vec⟨n⟩(y)",
			"∀t:real. a ≤ t ∧ t ≤ b ⇒ «append»(y, t) ∈ W",
			"∀z:(num → real). z ∈ W ⇒ continuous_map_at(euclidean_topology(n + 1), real_topology, G, z)",
		},
		Conclusion: "real_continuous_on(⟦a, b⟧, λt:real. G(«append»(y, t)))",
	},
		func(
			arg *Argument,
			n *Expr[Nat],
			W *Expr[Set[Fun[Nat, Real]]],
			G *Arrow[Fun[Nat, Real], Real],
			y *Vec[Real, DimN],
			a, b *Expr[Real],
			yVec, slice, continuousG Fact,
		) {
			type point = Fun[Nat, Real]
			line := arg.TermAs[Set[Set[Real]]]("real_topology")
			space := arg.TermAs[Set[Set[point]]]("euclidean_topology(n + 1)")
			path := arg.TermAs[Fun[Real, point]]("λt:real. «append»(y, t)")
			composite := arg.TermAs[Fun[Real, Real]]("λt:real. G(«append»(y, t))")
			interval := arg.TermAs[Set[Real]]("⟦a, b⟧")
			appending := arg.Conjuncts(
				AppendContinuous.At(n),
				"appending is continuous in the point",
				"and in the parameter, at every n-vector")
			pathContinuous := arg.Have(
				"t ↦ «append»(y, t) is continuous from the line into ℝⁿ⁺¹",
				"continuous_map(real_topology, euclidean_topology(n + 1), λt:real. «append»(y, t))",
				By(appending[1].At(y), yVec))
			topology := arg.Have(
				"the line is a space",
				"is_topology(real_topology)",
				Cite(real_topology.RealTopology))
			pointwise := arg.Have(
				"G after it is continuous at each t of ⟦a, b⟧, G being continuous at «append»(y, t) ∈ W",
				Statement{
					Binders: "∀c:real.",
					Hypotheses: []string{
						"a ≤ c",
						"c ≤ b",
					},
					Conclusion: "continuous_map_at(real_topology, real_topology, λt:real. G(«append»(y, t)), c)",
				},
				Derive(func(d *Argument) {
					c := d.FixAs[Real]("c")
					inside := d.Assume()
					onLine := d.Have(
						"c is a point of the line",
						"c ∈ ⋃real_topology",
						By(real_topology.RealSpace, set_basic.InUniv))
					pathAt := d.Have(
						"t ↦ «append»(y, t) is continuous at c",
						"continuous_map_at(real_topology, euclidean_topology(n + 1), λt:real. «append»(y, t), c)",
						By(topology, onLine, pathContinuous, continuous.ContinuousIffAt.At(line, space, path)))
					d.Show(
						"and G is continuous at «append»(y, c), a point of W",
						By(
							continuousG.At(d.TermAs[point]("«append»(y, c)")),
							slice.At(c),
							inside,
							pathAt,
							continuous.ComposeAt.At(line, space, line, path, G, c),
							functions.ComposeApply))
				}))
			onInterval := arg.Have(
				"so it is a continuous map on the subspace ⟦a, b⟧",
				"continuous_map(subtopology(real_topology, ⟦a, b⟧), real_topology, λt:real. G(«append»(y, t)))",
				Derive(func(d *Argument) {
					subspace := d.Have(
						"⟦a, b⟧ is a space",
						"is_topology(subtopology(real_topology, ⟦a, b⟧))",
						By(topological_space.SubtopologyTopology.Read(real_topology.RealTopology)))
					at := d.Have(
						"continuous at each of its points",
						Statement{
							Binders: "∀x:real.",
							Hypotheses: []string{
								"x ∈ ⋃subtopology(real_topology, ⟦a, b⟧)",
							},
							Conclusion: "continuous_map_at(subtopology(real_topology, ⟦a, b⟧), " +
								"    real_topology, " +
								"    λt:real. G(«append»(y, t)), " +
								"    x)",
						},
						Derive(func(e *Argument) {
							x := e.FixAs[Real]("x")
							inSub := e.Assume()
							inside := e.Have(
								"x lies in ⟦a, b⟧",
								"x ∈ ⟦a, b⟧",
								BySets(inSub, topological_space.SubtopologySpace.At(line, interval)))
							e.Show(
								"continuity at x on the line passes to the subspace",
								By(
									pointwise.At(x),
									inside,
									continuous.FromSubtopologyAt.At(line, line, composite, interval, x),
									real_topology.ClosedIntervalMembership.At(x, a, b)))
						}))
					d.Show(
						"a map continuous at every point is continuous",
						By(
							subspace,
							at,
							continuous.ContinuousIffAt.At(
								d.TermAs[Set[Set[Real]]]("subtopology(real_topology, ⟦a, b⟧)"),
								line,
								composite)))
				}))
			arg.Show(
				"which is continuity on ⟦a, b⟧",
				By(onInterval, real_continuous.ContinuousOnIffMap))
		}),
})}

// AppendDistance — appending the same parameter t to two points keeps their
// distance: «append»(y, t) − «append»(x, t) is y − x below n and t − t = 0 at
// n, so its sum of squares below n + 1 is that of y − x below n.
var AppendDistance = appendDistanceThm{family.Add(registry.ProofEntry{
	Name: "AppendDistance",
	Key:  "prop_e0e7c49471311243",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀x y:(num → real). ∀t:real.",
		Conclusion: "‖«append»(y, t) - «append»(x, t)‖_(n + 1) = ‖y - x‖_n",
	},
		func(a *Argument, n *Expr[Nat], x, y *Expr[Fun[Nat, Real]], t *Expr[Real]) {
			squares := a.Have(
				"below n the coordinates of the difference are those of y − x, and so are their squares",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < n"},
					Conclusion: "(«append»(y, t, i) - «append»(x, t, i)) * («append»(y, t, i) - «append»(x, t, i)) = " +
						"(y(i) - x(i)) * (y(i) - x(i))",
				},
				ByArith())
			a.Show(
				"so the sum of squares below n + 1 is the one below n, "+
					"the difference vanishing at n, where both points carry t",
				Simp(Fwd(euclidean.VecNormDef), Fwd(euclidean.DotIsSum), Fwd(vec_space.VecSubDef)),
				Simp(Rev(nat_arith.Add1), Fwd(real_sum.BelowClauses)),
				ByArith(
					squares,
					real_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{i:num | i < n}"),
						a.TermAs[Fun[Nat, Real]](
							"λi:num. («append»(y, t, i) - «append»(x, t, i)) * («append»(y, t, i) - «append»(x, t, i))"),
						a.TermAs[Fun[Nat, Real]]("λi:num. (y(i) - x(i)) * (y(i) - x(i))"))))
		}),
})}

// AppendCylinderCompact — appending the parameters of ⟦a, b⟧ to the points
// of a compact set K of ℝⁿ gives a compact set of ℝⁿ⁺¹: K × ⟦a, b⟧ is
// compact in ℝⁿ × ℝ, and appending is continuous into ℝⁿ⁺¹.
var AppendCylinderCompact = appendCylinderCompactThm{family.Add(registry.ProofEntry{
	Name: "AppendCylinderCompact",
	Key:  "prop_54cb2f25ff4fe431",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀K:set(num → real). ∀a b:real.",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n), K)",
		},
		Conclusion: "compact_in(euclidean_topology(n + 1), " +
			"    image(λp:prod(num → real, real). «append»(fst(p), snd(p)), set_cross(K, ⟦a, b⟧)))",
	},
		func(arg *Argument, n *Expr[Nat], K *Expr[Set[Fun[Nat, Real]]], a, b *Expr[Real], compactK Fact) {
			type point = Fun[Nat, Real]
			interval := arg.TermAs[Set[Real]]("⟦a, b⟧")
			cylinder := arg.Have(
				"K × ⟦a, b⟧ is compact in ℝⁿ × ℝ, a product of compact sets",
				"compact_in(product_topology(euclidean_topology(n), real_topology), set_cross(K, ⟦a, b⟧))",
				By(
					compactK,
					product_topology.CompactProduct.At(
						arg.TermAs[Set[Set[point]]]("euclidean_topology(n)"),
						arg.TermAs[Set[Set[Real]]]("real_topology"),
						K,
						interval),
					EuclideanTopology.At(n),
					real_topology.RealTopology,
					real_topology.ClosedIntervalCompact.At(a, b)))
			appending := arg.Have(
				"appending is continuous from ℝⁿ × ℝ into ℝⁿ⁺¹",
				"continuous_map(product_topology(euclidean_topology(n), real_topology), "+
					"    euclidean_topology(n + 1), "+
					"    λp:prod(num → real, real). «append»(fst(p), snd(p)))",
				Cite(AppendCoordinateContinuous, n))
			arg.Show(
				"so it carries K × ⟦a, b⟧ to a compact set",
				By(
					cylinder,
					continuous.ImageCompact.Read(appending).At(
						arg.TermAs[Set[Prod[point, Real]]]("set_cross(K, ⟦a, b⟧)"))))
		}),
})}

// CompactCylinderAbout — about a point x of an open set U, where W holds
// every «append»(y, t) with y ∈ U and t ∈ ⟦0, 1⟧, a closed ball lies in U
// and a compact set T inside W holds the cylinder over it, the points
// «append»(y, t) with y in the ball and t ∈ ⟦0, 1⟧. U holds an open ball of
// radius r about x; the closed ball of radius ρ = r/2 lies in it and is
// compact (ClosedBallCompact), and the cylinder over it is compact
// (AppendCylinderCompact) and lies in W.
var CompactCylinderAbout = compactCylinderAboutThm{family.Add(registry.ProofEntry{
	Name: "CompactCylinderAbout",
	Key:  "prop_419fa20c9415b033",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U W:set(num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀y:(num → real). ∀t:real. y ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(y, t) ∈ W",
			"x ∈ U",
		},
		Conclusion: "∃ρ:real. ∃T:set(num → real). " +
			"    &0 < ρ ∧ " +
			"    (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ ⇒ y ∈ U) ∧ " +
			"    (∀y:(num → real). ∀t:real. " +
			"        vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(y, t) ∈ T) ∧ " +
			"    compact_in(euclidean_topology(n + 1), T) ∧ " +
			"    (∀z:(num → real). z ∈ T ⇒ z ∈ W)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U, W *Expr[Set[Fun[Nat, Real]]],
			x *Vec[Real, DimN],
			openU, slicesInW, inU Fact,
		) {
			type point = Fun[Nat, Real]
			zero := a.TermAs[Real]("&0")
			one := a.TermAs[Real]("&1")
			unit := a.TermAs[Set[Real]]("⟦&0, &1⟧")
			appending := a.TermAs[Fun[Prod[point, Real], point]](
				"λp:prod(num → real, real). «append»(fst(p), snd(p))")
			xVec := a.Have(
				"x is an n-vector, as every point of the open set U",
				"vec⟨n⟩(x)",
				BySets(openU, inU, OpenSubsetSpace.At(n, U)))
			_, open := a.ObtainAs[Real](
				"U holds an open ball about x",
				"∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ U",
				By(openU, inU, OpenIffNorm),
				Named("r"))
			radius := a.Conjuncts(
				open,
				"its radius is positive",
				"and it lies in U")
			ρ, half := a.LetAs[Real]("ρ", "r / &2")
			ball := a.TermAs[Set[point]]("{y:num → real | vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ}")
			cross := a.TermAs[Set[Prod[point, Real]]](
				"set_cross({y:num → real | vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ}, ⟦&0, &1⟧)")
			T, TDef := a.LetAs[Set[point]](
				"T",
				"image(λp:prod(num → real, real). «append»(fst(p), snd(p)), "+
					"    set_cross({y:num → real | vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ}, ⟦&0, &1⟧))")
			inside := a.Have(
				"the closed ball of radius ρ lies in U, ρ being below r",
				"∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ ⇒ y ∈ U",
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					near := b.Assume()
					b.Show(
						"so within r of x",
						ByArith(radius[1].At(y), half, radius[0], near))
				}))
			onCylinder := a.Have(
				"T holds «append»(y, t) for y in the closed ball and t ∈ ⟦0, 1⟧",
				"∀y:(num → real). ∀t:real. vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(y, t) ∈ T",
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					t := b.FixAs[Real]("t")
					bounds := b.Assume()
					b.Show(
						"the image of (y, t), a pair of the ball × ⟦0, 1⟧",
						By(
							TDef,
							bounds,
							set_image.FunInImage.At(appending, cross, b.TermAs[Prod[point, Real]]("(y, t)")),
							set_product.InCross.At(ball, unit, y, t),
							real_topology.ClosedIntervalMembership.At(t, zero, one),
							pairs.Fst,
							pairs.Snd))
				}))
			compactT := a.Have(
				"T is compact, the cylinder over a compact closed ball",
				"compact_in(euclidean_topology(n + 1), T)",
				TDef.Rw(),
				By(ClosedBallCompact.At(proof.Inhabit(x, xVec), ρ), AppendCylinderCompact.At(n, ball, zero, one)))
			inW := a.Have(
				"T lies in W, the ball lying in U",
				"∀z:(num → real). z ∈ T ⇒ z ∈ W",
				Derive(func(b *Argument) {
					pairsInW := b.Have(
						"each pair of the ball × ⟦0, 1⟧ appends to a point of W",
						Statement{
							Binders: "∀p:prod(num → real, real).",
							Hypotheses: []string{
								"p ∈ set_cross({y:num → real | vec⟨n⟩(y) ∧ ‖y - x‖_n ≤ ρ}, ⟦&0, &1⟧)",
							},
							Conclusion: "«append»(fst(p), snd(p)) ∈ W",
						},
						Derive(func(c *Argument) {
							p := c.FixAs[Prod[point, Real]]("p")
							inCross := c.Assume()
							first := c.TermAs[point]("fst(p)")
							second := c.TermAs[Real]("snd(p)")
							c.Show(
								"fst(p) lies in the ball, inside U, and snd(p) in ⟦0, 1⟧",
								By(
									slicesInW.At(first, second),
									inside.At(first),
									inCross,
									set_product.InCrossProjections.At(ball, unit, p),
									real_topology.ClosedIntervalMembership.At(second, zero, one)))
						}))
					b.Show(
						"T is the image of those pairs",
						TDef.Rw(),
						By(pairsInW, set_image.ImageSubsetIff.At(appending, cross, W), set_basic.SubsetDef))
				}))
			a.Take(ρ)
			a.Take(T)
			a.Show(
				"ρ and the cylinder T serve",
				ByArith(half, radius[0], inside, onCylinder, compactT, inW))
		}),
})}

// BlockHomeomorphism — ℝᵐ × ℝⁿ is homeomorphic to ℝᵐ⁺ⁿ by joining a pair of
// vectors block after block: the first m coordinates are those of the first
// vector, the next n those of the second, and the rest are 0. Each coordinate
// of the join is a coordinate of one factor, so the join is continuous. Its
// inverse takes the two blocks of a vector, each padded with 0: continuous by
// coordinates as well, they undo the join on pairs of vectors, the first
// vanishing from m on and the second from n on, and the join undoes them on
// ℝᵐ⁺ⁿ, whose vectors vanish from m + n on.
var BlockHomeomorphism = blockHomeomorphismThm{family.Add(registry.ProofEntry{
	Name: "BlockHomeomorphism",
	Key:  "prop_1b451e331aeed193",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num.",
		Conclusion: "homeomorphic_map(product_topology(euclidean_topology(m), euclidean_topology(n)), " +
			"    euclidean_topology(m + n), " +
			"    «join»)",
		Abbrev: Abbrev{
			{Name: "join", Text: "λp:prod(num → real, num → real). λi:num. " +
				"    COND(i < m, fst(p)(i), COND(i < m + n, snd(p)(i - m), &0))"},
			{Name: "first block", Text: "λy:num → real. λi:num. COND(i < m, y(i), &0)"},
			{Name: "second block", Text: "λy:num → real. λi:num. COND(i < n, y(m + i), &0)"},
			{Name: "blocks", Text: "λy:num → real. («first block»(y), «second block»(y))"},
		},
	},
		func(a *Argument, m, n *Expr[Nat]) {
			first := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m)")
			second := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			product := a.TermAs[Set[Set[Prod[Fun[Nat, Real], Fun[Nat, Real]]]]](
				"product_topology(euclidean_topology(m), euclidean_topology(n))")
			line := a.TermAs[Set[Set[Real]]]("real_topology")
			joinVector := a.Have(
				"the join of any pair vanishes from m + n on",
				"∀p:prod(num → real, num → real). vec⟨m + n⟩(«join»(p))",
				Unfold(vec_space.VecDef),
				ByArith())
			productSpace := a.Have(
				"ℝᵐ × ℝⁿ is a topological space",
				"is_topology(product_topology(euclidean_topology(m), euclidean_topology(n)))",
				By(EuclideanTopology, product_topology.ProductTopology))
			joinCoordinates := a.Have(
				"each coordinate of the join below m + n is a coordinate of one factor",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < m + n"},
					Conclusion: "continuous_map(product_topology(euclidean_topology(m), euclidean_topology(n)), " +
						"    real_topology, " +
						"    λp:prod(num → real, num → real). «join»(p)(i))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inRange := b.Assume()
					b.Cases(b.Term("i < m"))
					b.When(
						"below m it is the coordinate i of the first vector",
						func(c *Argument, below Fact) {
							c.Show(
								"the coordinate i after the first projection is continuous",
								Simp(Fwd(below)),
								By(
									product_topology.FstContinuous.At(first, second),
									CoordinateContinuous.At(m, i),
									continuous.Compose.At(
										product,
										first,
										c.TermAs[Fun[Prod[Fun[Nat, Real], Fun[Nat, Real]], Fun[Nat, Real]]]("fst"),
										line,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:num → real. x(i)")),
									functions.ComposeApply))
						})
					b.Otherwise(
						"from m on it is the coordinate i − m of the second vector",
						func(c *Argument, notBelow Fact) {
							c.Show(
								"the coordinate i − m after the second projection is continuous",
								Simp(Fwd(notBelow), Fwd(inRange)),
								By(
									product_topology.SndContinuous.At(first, second),
									CoordinateContinuous.At(n, c.TermAs[Nat]("i - m")),
									continuous.Compose.At(
										product,
										second,
										c.TermAs[Fun[Prod[Fun[Nat, Real], Fun[Nat, Real]], Fun[Nat, Real]]]("snd"),
										line,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:num → real. x(i - m)")),
									functions.ComposeApply))
						})
				}))
			joinContinuous := a.Have(
				"so the join is continuous, by coordinates",
				"continuous_map(product_topology(euclidean_topology(m), euclidean_topology(n)), "+
					"    euclidean_topology(m + n), "+
					"    «join»)",
				By(productSpace, joinCoordinates, joinVector, ContinuousIffCoordinates))
			firstBlock := a.Have(
				"the first block, padded with 0, is continuous from ℝᵐ⁺ⁿ to ℝᵐ",
				"continuous_map(euclidean_topology(m + n), euclidean_topology(m), «first block»)",
				Derive(func(b *Argument) {
					coordinates := b.Have(
						"below m its coordinate i is the coordinate i of ℝᵐ⁺ⁿ",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < m"},
							Conclusion: "continuous_map(euclidean_topology(m + n), " +
								"    real_topology, " +
								"    λy:num → real. «first block»(y)(i))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"a coordinate is continuous",
								Simp(Fwd(below)),
								By(CoordinateContinuous))
						}))
					padded := b.Have(
						"and from m on it vanishes",
						"∀y:num → real. vec⟨m⟩(«first block»(y))",
						Unfold(vec_space.VecDef),
						ByArith())
					b.Show(
						"so it is continuous by coordinates",
						By(padded, coordinates, EuclideanTopology, ContinuousIffCoordinates))
				}))
			secondBlock := a.Have(
				"the second block, padded with 0, is continuous from ℝᵐ⁺ⁿ to ℝⁿ",
				"continuous_map(euclidean_topology(m + n), euclidean_topology(n), «second block»)",
				Derive(func(b *Argument) {
					coordinates := b.Have(
						"below n its coordinate i is the coordinate m + i of ℝᵐ⁺ⁿ",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < n"},
							Conclusion: "continuous_map(euclidean_topology(m + n), " +
								"    real_topology, " +
								"    λy:num → real. «second block»(y)(i))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"a coordinate is continuous",
								Simp(Fwd(below)),
								By(CoordinateContinuous))
						}))
					padded := b.Have(
						"and from n on it vanishes",
						"∀y:num → real. vec⟨n⟩(«second block»(y))",
						Unfold(vec_space.VecDef),
						ByArith())
					b.Show(
						"so it is continuous by coordinates",
						By(padded, coordinates, EuclideanTopology, ContinuousIffCoordinates))
				}))
			blocksContinuous := a.Have(
				"so the two blocks make a continuous map into ℝᵐ × ℝⁿ",
				"continuous_map(euclidean_topology(m + n), "+
					"    product_topology(euclidean_topology(m), euclidean_topology(n)), "+
					"    «blocks»)",
				// A map into a product is continuous by its components when its
				// source is a topological space; EuclideanTopology says ℝᵐ⁺ⁿ is one.
				Simp(
					Fwd(EuclideanTopology),
					Fwd(product_topology.PairedContinuousIff),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd)),
				By(firstBlock, secondBlock))
			blocksOfJoin := a.Have(
				"the blocks of the join of a pair of vectors are the pair",
				Statement{
					Binders:    "∀p:prod(num → real, num → real).",
					Hypotheses: []string{"p ∈ ⋃product_topology(euclidean_topology(m), euclidean_topology(n))"},
					Conclusion: "«blocks»(«join»(p)) = p",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Fun[Nat, Real], Fun[Nat, Real]]]("p")
					inProduct := b.Assume()
					vectors := b.Have(
						"p is a pair of an m-vector and an n-vector",
						"vec⟨m⟩(fst(p)) ∧ vec⟨n⟩(snd(p))",
						By(b.Simplified(
							inProduct,
							Fwd(EuclideanSpace),
							Fwd(product_topology.ProductSpace),
							Fwd(set_product.InCrossProjections))))
					firstBack := b.Have(
						"below m the join reads the first vector, which vanishes from m on",
						"«first block»(«join»(p)) = fst(p)",
						Funext(),
						ByArith(vectors, vec_space.VecDef))
					secondBack := b.Have(
						"from m to m + n it reads the second vector, which vanishes from n on",
						"«second block»(«join»(p)) = snd(p)",
						Funext(),
						ByArith(vectors, vec_space.VecDef))
					b.Show(
						"so the blocks are (fst(p), snd(p)), which is p",
						By(firstBack, secondBack, pairs.PairEta))
				}))
			joinOfBlocks := a.Have(
				"the join of the blocks of a vector of ℝᵐ⁺ⁿ is the vector",
				"∀y:num → real. y ∈ ⋃euclidean_topology(m + n) ⇒ «join»(«blocks»(y)) = y",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					inSpace := b.Assume()
					vanishes := b.Unfolded(
						b.Have(
							"y is an (m + n)-vector",
							"vec⟨m + n⟩(y)",
							By(b.Simplified(inSpace, Fwd(EuclideanSpace)))),
						vec_space.VecDef)
					b.Show(
						"coordinate by coordinate",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						Funext(),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Cases(c.Term("i < m"))
							c.When(
								"below m both sides are y(i)",
								func(d *Argument, below Fact) {
									d.Show(
										"the first block reads y(i)",
										By(below))
								})
							c.Otherwise(
								"from m on the join reads the second block",
								func(d *Argument, notBelow Fact) {
									d.Cases(d.Term("i < m + n"))
									d.When(
										"below m + n, i − m is below n",
										func(e *Argument, inRange Fact) {
											e.Show(
												"so the second block reads y(m + (i − m)), which is y(i)",
												ByArith(notBelow, inRange))
										})
									d.Otherwise(
										"from m + n on both sides are 0",
										func(e *Argument, past Fact) {
											zero := e.Have(
												"y vanishes at i",
												"y(i) = &0",
												ByArith(past, vanishes.At(i)))
											e.Show(
												"the join is 0 there",
												ByArith(notBelow, past, zero))
										})
								})
						}))
				}))
			a.Show(
				"so the join is a homeomorphism, the blocks its inverse",
				continuous.HomeomorphicMap.Intro(
					Case(
						"the join is continuous",
						By(joinContinuous)),
					Case(
						"the blocks are a continuous inverse of it",
						Witness(a.TermAs[Fun[Fun[Nat, Real], Prod[Fun[Nat, Real], Fun[Nat, Real]]]]("«blocks»")),
						By(blocksContinuous, blocksOfJoin, joinOfBlocks))))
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
					Binders: "∀c:set(num → real).",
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
