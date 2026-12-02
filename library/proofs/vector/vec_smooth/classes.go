// classes.go — the classes Cᵏ: they decrease with k, pass to subsets, are
// decided near each point, and see a function only on an open set; class
// k + 1 of a function is class k of its partial derivatives, read as the
// derivatives at each point; the classes hold the constants and are closed
// under sums, finite sums, products and composition; a map whose
// coordinates are of class C¹ is locally Lipschitz.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	_ "github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ContinuouslyDifferentiableMono — a function of class Cᵏ is of every
// lower class: by induction on k for every lower class l and every
// function at once. Class 0 is the continuity that every class opens
// with; class i + 1, for i ≤ k, asks the continuity and the partial
// derivatives that class k + 1 gives, and each ∂ⱼg of class i, which
// the induction hypothesis gives from its class k.
var ContinuouslyDifferentiableMono = continuouslyDifferentiableMonoThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableMono",
	Key:  "prop_6d11ef561a35900d",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀l k:num. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"l ≤ k",
			"vec_continuously_differentiable_on⟨n⟩(U, k, g)",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, l, g)",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]]) {
			a.Induct("k")
			a.Base(
				"at k = 0, l ≤ 0 makes l = 0",
				ByArith())
			a.Step(
				"at class k + 1, class 0 is its continuity, and class i + 1 for i ≤ "+
					"k asks of each ∂ⱼg the class i that the induction gives from class k",
				func(b *Argument, ih Fact) {
					l := b.FixAs[Nat]("l")
					b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					given := b.Conjuncts(
						b.Assume(),
						"l is at most k + 1",
						"g is of class k + 1 on U")
					classG := b.Conjuncts(
						b.Simplified(given[1], Fwd(ContinuouslyDifferentiableOnDef)),
						"g is continuous at every point of U",
						"g has its partial derivatives at every point of U",
						"and each ∂ⱼg is of class k on U")
					b.Cases(b.Term("l = 0"))
					b.When(
						"class 0 is the continuity g has on U",
						func(c *Argument, zero Fact) {
							c.Show(
								"so g is of class 0 on U",
								By(zero, classG[0], ContinuouslyDifferentiableOnDef))
						})
					b.Otherwise(
						"a positive l is i + 1 with i ≤ k",
						func(c *Argument, positive Fact) {
							i, lSuc := c.ObtainAs[Nat](
								"l is the successor of some i",
								"∃i:num. l = suc(i)",
								By(Normalized, positive, peano.Cases.At(l)))
							lower := c.Have(
								"each ∂ⱼg is of class i on U, by induction from its class k, as i ≤ k",
								"∀j:num. j < n ⇒ vec_continuously_differentiable_on⟨n⟩(U, i, partial_derivative(g, j))",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									below := d.Assume()
									d.Show(
										"the induction hypothesis at i and ∂ⱼg, i + 1 = l being at most k + 1",
										ByArith(
											ih.At(i, d.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(g, j)")),
											classG[2].At(j),
											below,
											given[0],
											lSuc))
								}))
							c.Show(
								"so g, at l = i + 1, is of class i + 1 on U",
								Simp(Fwd(lSuc), Fwd(ContinuouslyDifferentiableOnDef)),
								By(classG[0], classG[1], lower))
						})
				})
		}),
})}

// ContinuouslyDifferentiableLocallyLipschitz — a C¹ map is Lipschitz on
// a sufficiently small open neighbourhood of each point of its open domain.
var ContinuouslyDifferentiableLocallyLipschitz = continuouslyDifferentiableLocallyLipschitzThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableLocallyLipschitz",
	Key:  "prop_6121a177aef693f",
	Deps: []registry.EntryLike{
		JacobianDerivative,
		vec_derivative.MeanValueInequality,
		euclidean_topology.OpenIff,
	},
	Build: family.Card(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → (num → real)). ∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀y:(num → real). y ∈ U ⇒ vec⟨m⟩(f(y))",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
			"x ∈ U",
		},
		Conclusion: "∃V:set(num → real). " +
			"    V ∈ euclidean_topology(n) ∧ " +
			"    x ∈ V ∧ " +
			"    V ⊆ U ∧ " +
			"    lipschitz_map(V, vec_dist⟨n⟩, {y:num → real | vec⟨m⟩(y)}, vec_dist⟨m⟩, f)",
	},
		"Choose a ball inside U (euclidean_topology.OpenIff). Continuity of the finitely "+
			"many first partials bounds every Jacobian entry on a smaller ball, hence bounds "+
			"its operator norm there; JacobianDerivative and vec_derivative.MeanValueInequality "+
			"along segments in this convex ball give the Lipschitz bound. For n = 0 the domain "+
			"has at most one point, and for m = 0 the carrier-valued map is constant."),
})}

// ContinuouslyDifferentiableSubset — a function of class Cᵏ on U is of
// class Cᵏ on every subset of U: by induction on k for every function at
// once, each clause of the definition being asked at the points of the
// set, and the partial derivatives, of class k on U, being of class k on
// the subset by induction.
var ContinuouslyDifferentiableSubset = continuouslyDifferentiableSubsetThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableSubset",
	Key:  "prop_bbc9f1b0c489e824",
	Reading: "No openness is asked: every clause of the definition " +
		"is asked point by point on the set, of functions on all of ℝⁿ.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U V:set(num → real). ∀k:num. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"V ⊆ U",
			"vec_continuously_differentiable_on⟨n⟩(U, k, g)",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(V, k, g)",
	},
		func(a *Argument, n *Expr[Nat], U, V *Expr[Set[Fun[Nat, Real]]], inside Fact) {
			a.Induct("k")
			a.Base(
				"class 0 is continuity at the points of the set, and every point of V is one of U",
				Simp(Fwd(ContinuouslyDifferentiableOnDef)),
				By(inside, set_basic.SubsetDef))
			a.Step(
				"at k + 1 continuity and partial derivatives are asked at "+
					"the points of V, and each ∂ⱼg is of class k on V by induction",
				func(b *Argument, ih Fact) {
					b.Show(
						"so g is of class k + 1 on V",
						Simp(Fwd(ContinuouslyDifferentiableOnDef)),
						By(ih, inside, set_basic.SubsetDef))
				})
		}),
})}

// ContinuouslyDifferentiableLocal — the class of a function on a set is
// decided near each of its points: a function of class Cᵏ on a set about
// each point of U is of class Cᵏ on U. By induction on k for every function
// at once: continuity and the partial derivatives at a point x of U are
// asked at x alone, which lies in a set where g has them, and each ∂ⱼg, of
// class k on the set about every point, is of class k on U by induction.
var ContinuouslyDifferentiableLocal = continuouslyDifferentiableLocalThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableLocal",
	Key:  "prop_3c806b9295068030",
	Reading: "No openness is asked, of U or of the sets about its points: every " +
		"clause of the definition is asked point by point, of functions on all of ℝⁿ.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀k:num. ∀g:((num → real) → real).",
		Hypotheses: []string{
			"∀x:(num → real). " +
				"    x ∈ U ⇒ ∃V:set(num → real). x ∈ V ∧ vec_continuously_differentiable_on⟨n⟩(V, k, g)",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, g)",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]]) {
			a.Induct("k")
			a.Base(
				"class 0 is continuity at each point of U, which g has on the set about the point",
				func(b *Argument) {
					b.Do(Simp(Fwd(ContinuouslyDifferentiableOnDef)))
					b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					local := b.Assume()
					b.Show(
						"each point of U lies in a set at whose points g is continuous",
						By(local))
				})
			a.Step(
				"at k + 1, continuity and the partial derivatives at a point of U are "+
					"those the set about it gives, and each ∂ⱼg is of class k by induction",
				func(b *Argument, ih Fact) {
					b.Do(Simp(Fwd(ContinuouslyDifferentiableOnDef)))
					b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					local := b.Assume()
					partialClass := b.Have(
						"each ∂ⱼg is of class k on the set about every point of U, so on U",
						"∀j:num. j < n ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, partial_derivative(g, j))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"the induction hypothesis at ∂ⱼg",
								By(local, ih.At(c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(g, j)")), below))
						}))
					b.Show(
						"so g is of class k + 1 on U",
						By(local, partialClass))
				})
		}),
})}

// ContinuouslyDifferentiableCongruence — on an open set the class of a
// function is read off its values there: U holds a ball about each of its
// points, so two functions agreeing on U are continuous at the same points
// of U and have the same partial derivatives there, and an induction on the
// class for all pairs of functions at once carries it from one to the
// other, their partial derivatives agreeing on U in turn.
var ContinuouslyDifferentiableCongruence = continuouslyDifferentiableCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableCongruence",
	Key:  "prop_5e0f3823211215b6",
	Reading: "U open is load-bearing: on U = {x | vec⟨1⟩(x) ∧ x(0) ≤ 0}, g = 0 and h(x) " +
		"= max(x(0), 0) agree, g is of class 1 there, and h has no partial derivative at 0.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀k:num. ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀x:(num → real). x ∈ U ⇒ g(x) = h(x)",
			"vec_continuously_differentiable_on⟨n⟩(U, k, g)",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, h)",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], openU Fact) {
			continuity := a.Have(
				"continuity at a point of U reads the function on U alone: an open set "+
					"about x that g carries into v, cut down to U, is one h carries into v",
				Statement{
					Binders: "∀g h:((num → real) → real). ∀x:(num → real).",
					Hypotheses: []string{
						"∀y:(num → real). y ∈ U ⇒ g(y) = h(y)",
						"x ∈ U",
						"continuous_map_at(euclidean_topology(n), real_topology, g, x)",
					},
					Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, h, x)",
				},
				Derive(func(b *Argument) {
					b.Fix("g")
					b.Fix("h")
					x := b.FixAs[Fun[Nat, Real]]("x")
					given := b.Conjuncts(
						b.Assume(),
						"g and h agree on U",
						"x is a point of U",
						"g is continuous at x")
					agree, inU := given[0], given[1]
					atX := b.Conjuncts(
						b.Unfolded(given[2], continuous.ContinuousMapAtDef),
						"x is a point of ℝⁿ",
						"g(x) is a point of ℝ",
						"every open set about g(x) receives an open set about x")
					receives := b.Have(
						"every open set v about h(x) receives the open set about x that g carries into v, cut down to U",
						Statement{
							Binders:    "∀v:set(real).",
							Hypotheses: []string{"v ∈ real_topology", "h(x) ∈ v"},
							Conclusion: "∃u:set(num → real). " +
								"    u ∈ euclidean_topology(n) ∧ x ∈ u ∧ ∀y:(num → real). y ∈ u ⇒ h(y) ∈ v",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[Set[Real]]("v")
							around := c.Assume()
							u, carried := c.ObtainAs[Set[Fun[Nat, Real]]](
								"v holds g(x) = h(x), so some open u about x is carried by g into v",
								"∃u:set(num → real). u ∈ euclidean_topology(n) ∧ x ∈ u ∧ ∀y:(num → real). y ∈ u ⇒ g(y) ∈ v",
								By(agree.At(x), inU, around, atX[2].At(v)))
							c.Take(c.TermAs[Set[Fun[Nat, Real]]]("u ∩ U"))
							c.Show(
								"u ∩ U is open, holds x, and on it h(y) = g(y) lies in v",
								By(
									agree,
									openU,
									inU,
									around,
									carried,
									euclidean_topology.EuclideanTopology.At(n),
									topological_space.InterOpen.At(c.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"), u, U),
									set_basic.InInter))
						}))
					b.Show(
						"so h, which takes g's value at x, is continuous at x",
						Simp(Fwd(continuous.ContinuousMapAtDef)),
						By(atX[0], atX[1], agree.At(x), inU, receives))
				}))
			partials := a.Have(
				"so do the partial derivatives: a ball about x inside U is one on which g and h agree",
				Statement{
					Binders:    "∀g h:((num → real) → real). ∀j:num. ∀x:(num → real).",
					Hypotheses: []string{"∀y:(num → real). y ∈ U ⇒ g(y) = h(y)", "j < n", "x ∈ U"},
					Conclusion: "(∀d:real. partial_derivative_at(g, j, x, d) ⇔ partial_derivative_at(h, j, x, d)) ∧ " +
						"partial_derivative(g, j, x) = partial_derivative(h, j, x)",
				},
				Derive(func(b *Argument) {
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					h := b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
					j := b.FixAs[Nat]("j")
					x := b.VecFixAs[Real, DimN]("x")
					given := b.Conjuncts(
						b.Assume(),
						"g and h agree on U",
						"j is below n",
						"x is a point of U")
					agree, below, inU := given[0], given[1], given[2]
					xVec := b.Have(
						"x is an n-vector, as every point of the open set U",
						"vec⟨n⟩(x)",
						BySets(openU, inU, euclidean_topology.OpenSubsetSpace.At(n, U)))
					r, ball := b.ObtainAs[Real](
						"and some ball about x lies in U",
						"∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ y ∈ U",
						By(openU, inU, euclidean_topology.OpenIffNorm))
					radius := b.Conjuncts(
						ball,
						"the radius is positive",
						"the ball lies in U")
					near := b.Have(
						"g and h agree on that ball",
						"∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < r ⇒ g(y) = h(y)",
						Derive(func(c *Argument) {
							y := c.VecFixAs[Real, DimN]("y")
							within := c.Assume()
							c.Show(
								"y lies in the ball, hence in U",
								By(within, radius[1].At(y), agree.At(y)))
						}))
					b.Show(
						"two functions agreeing on a ball about x have the same partial derivatives at x",
						By(below, radius[0], near, PartialDerivativeLocal.At(g, h, j, proof.Inhabit(x, xVec), r)))
				}))
			a.Induct("k")
			a.Base(
				"class 0 is continuity at the points of U, which h has where g has it",
				Simp(Fwd(ContinuouslyDifferentiableOnDef)),
				By(continuity))
			a.Step(
				"at class k + 1, h has g's continuity and partial derivatives on "+
					"U, and each ∂ⱼh, agreeing with ∂ⱼg on U, is of class k by induction",
				func(b *Argument, ih Fact) {
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					h := b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
					given := b.Conjuncts(
						b.Assume(),
						"g and h agree on U",
						"g is of class k + 1 on U")
					agree := given[0]
					classG := b.Conjuncts(
						b.Simplified(given[1], Fwd(ContinuouslyDifferentiableOnDef)),
						"g is continuous at every point of U",
						"g has its partial derivatives at every point of U",
						"and each ∂ⱼg is of class k on U")
					hContinuous := b.Have(
						"so h is continuous at every point of U",
						"∀x:(num → real). x ∈ U ⇒ continuous_map_at(euclidean_topology(n), real_topology, h, x)",
						By(continuity, agree, classG[0]))
					hPartials := b.Have(
						"and has g's partial derivatives there",
						"∀j:num. j < n ⇒ ∀x:(num → real). x ∈ U ⇒ ∃d:real. partial_derivative_at(h, j, x, d)",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							x := c.FixAs[Fun[Nat, Real]]("x")
							inU := c.Assume()
							c.Show(
								"a partial derivative of g at x along j is one of h",
								By(partials.At(g, h, j, x), agree, below, inU, classG[1].At(j, x)))
						}))
					hPartialClass := b.Have(
						"each ∂ⱼh is of class k on U, agreeing there with ∂ⱼg",
						"∀j:num. j < n ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, partial_derivative(h, j))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"the induction hypothesis at ∂ⱼg and ∂ⱼh, the two agreeing on U",
								By(
									ih.At(
										c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(g, j)"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(h, j)")),
									partials,
									agree,
									below,
									classG[2].At(j)))
						}))
					b.Show(
						"so h is of class k + 1 on U",
						Simp(Fwd(ContinuouslyDifferentiableOnDef)),
						By(hContinuous, hPartials, hPartialClass))
				})
		}),
})}

// ContinuouslyDifferentiablePartial — a function of class Cᵏ⁺¹ has, along
// each coordinate j < n, a partial derivative at every point of U, which is
// the value ∂ⱼg takes there, and ∂ⱼg is of class Cᵏ: the clauses of class
// k + 1, ∂ⱼg(x) being a chosen partial derivative where one exists
// (PartialDerivativeDef).
var ContinuouslyDifferentiablePartial = continuouslyDifferentiablePartialThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiablePartial",
	Key:  "prop_b0b1f2a0751d0fa3",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀k:num. ∀g:((num → real) → real). ∀j:num.",
		Hypotheses: []string{
			"vec_continuously_differentiable_on⟨n⟩(U, suc(k), g)",
			"j < n",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, partial_derivative(g, j)) ∧ " +
			"∀x:(num → real). x ∈ U ⇒ partial_derivative_at(g, j, x, partial_derivative(g, j, x))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			k *Expr[Nat],
			g *Arrow[Fun[Nat, Real], Real],
			j *Expr[Nat],
			class, below Fact,
		) {
			classG := a.Conjuncts(
				a.Simplified(class, Fwd(ContinuouslyDifferentiableOnDef)),
				"g is continuous at every point of U",
				"g has its partial derivatives at every point of U",
				"and each ∂ⱼg is of class k on U")
			values := a.Have(
				"at each point x of U, g has a partial derivative along j, which is the value ∂ⱼg takes there",
				"∀x:(num → real). x ∈ U ⇒ partial_derivative_at(g, j, x, partial_derivative(g, j, x))",
				By(below, classG[1], PartialDerivativeDef))
			a.Show(
				"and ∂ⱼg is of class k on U",
				By(below, classG[2], values))
		}),
})}

// ContinuouslyDifferentiableFromPartials — a function continuous on an
// open set U whose partial derivative along each j < n is, at the points
// of U, the value of a function D(j) of class Cᵏ is of class Cᵏ⁺¹: ∂ⱼg
// agrees with D(j) on U, and the open set carries the class across
// (ContinuouslyDifferentiableCongruence).
var ContinuouslyDifferentiableFromPartials = continuouslyDifferentiableFromPartialsThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableFromPartials",
	Key:  "prop_74efb8e41dde85dc",
	Reading: "U open is load-bearing: D(j) is ∂ⱼg on U alone, and on a " +
		"set that is not open the class of ∂ⱼg reads its values off the set.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀U:set(num → real). " +
			"∀k:num. " +
			"∀g:((num → real) → real). " +
			"∀D:(num → (num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀x:(num → real). x ∈ U ⇒ continuous_map_at(euclidean_topology(n), real_topology, g, x)",
			"∀j:num. j < n ⇒ ∀x:(num → real). x ∈ U ⇒ partial_derivative_at(g, j, x, D(j, x))",
			"∀j:num. j < n ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, D(j))",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, suc(k), g)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			k *Expr[Nat],
			g *Arrow[Fun[Nat, Real], Real],
			D *Arrow2[Nat, Fun[Nat, Real], Real],
			openU, continuity, partials, classes Fact,
		) {
			partialClass := a.Have(
				"each ∂ⱼg agrees with D(j) on the open set U, so it is of class k with it",
				"∀j:num. j < n ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, partial_derivative(g, j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					agree := b.Have(
						"D(j) agrees with ∂ⱼg on U",
						"∀x:(num → real). x ∈ U ⇒ D(j, x) = partial_derivative(g, j, x)",
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Real]]("x")
							inU := c.Assume()
							c.Show(
								"D(j, x) is g's partial derivative at x along j, so the value of ∂ⱼg there",
								By(below, inU, partials.At(j, x), PartialDerivativeValue.At(g, j, x, D.Apply(j, x))))
						}))
					b.Show(
						"the open set U carries the class of D(j) to ∂ⱼg",
						By(
							openU,
							agree,
							below,
							classes.At(j),
							ContinuouslyDifferentiableCongruence.At(
								n,
								U,
								k,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("D(j)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(g, j)"))))
				}))
			a.Show(
				"so g is of class k + 1 on U",
				Simp(Fwd(ContinuouslyDifferentiableOnDef)),
				By(continuity, partials, partialClass))
		}),
})}

// ContinuouslyDifferentiableConst — a constant is of every class on a set
// of n-vectors: it is continuous on ℝⁿ, and along every coordinate it has
// the partial derivative 0 at every point, so each ∂ⱼc is the constant 0.
// An induction on the class for every constant at once carries class k of
// the constant 0 to class k + 1 of each constant.
var ContinuouslyDifferentiableConst = continuouslyDifferentiableConstThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableConst",
	Key:  "prop_22e698b3948d0ee9",
	Reading: "U a set of n-vectors is load-bearing: " +
		"every class asks continuity at the points of U in ℝⁿ.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀k:num. ∀c:real.",
		Hypotheses: []string{
			"U ⊆ {u:num → real | vec⟨n⟩(u)}",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). c)",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], vectors Fact) {
			continuity := a.Have(
				"a constant is continuous at every point of U",
				Statement{
					Binders:    "∀c:real. ∀x:(num → real).",
					Hypotheses: []string{"x ∈ U"},
					Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). c, x)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Real]("c")
					b.FixAs[Fun[Nat, Real]]("x")
					inU := b.Assume()
					point := b.Have(
						"x is a point of ℝⁿ, U being a set of n-vectors",
						"x ∈ ⋃euclidean_topology(n)",
						BySets(inU, vectors, euclidean_topology.EuclideanSpace.At(n)))
					b.Show(
						"the constant map of ℝⁿ to the line is continuous, so continuous at x",
						By(
							point,
							euclidean_topology.ConstantContinuous.At(n, c),
							euclidean_topology.EuclideanTopology.At(n),
							continuous.ContinuousIffAt))
				}))
			derivative := a.Have(
				"along every coordinate a constant has the partial derivative 0 at every point",
				"∀c:real. ∀j:num. ∀x:(num → real). partial_derivative_at(λy:(num → real). c, j, x, &0)",
				By(vec_derivative.PartialDerivativeAtDef, real_derivative.DerivativeConst))
			zero := a.Have(
				"so each ∂ⱼc is the constant 0",
				"∀c:real. ∀j:num. partial_derivative(λy:(num → real). c, j) = (λy:(num → real). &0)",
				Funext(),
				By(derivative, PartialDerivativeValue))
			a.Induct("k")
			a.Base(
				"class 0 is the continuity every constant has on U",
				Simp(Fwd(ContinuouslyDifferentiableOnDef)),
				By(continuity))
			a.Step(
				"at k + 1, a constant is continuous with the partial derivatives "+
					"0, and each ∂ⱼc, the constant 0, is of class k by induction",
				func(b *Argument, ih Fact) {
					b.FixAs[Real]("c")
					b.Show(
						"so the constant c is of class k + 1 on U",
						Simp(Fwd(ContinuouslyDifferentiableOnDef)),
						Simp(Fwd(zero)),
						By(continuity, derivative, ih.At(b.TermAs[Real]("&0"))))
				})
		}),
})}

// ContinuouslyDifferentiableAdd — a sum of functions of class Cᵏ on an
// open set is of class Cᵏ: a sum is continuous where its summands are, and
// by the sum rule g + h has the partial derivatives ∂ⱼg + ∂ⱼh.
var ContinuouslyDifferentiableAdd = continuouslyDifferentiableAddThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableAdd",
	Key:  "prop_2af945b3a2baff15",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀k:num. ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_continuously_differentiable_on⟨n⟩(U, k, g)",
			"vec_continuously_differentiable_on⟨n⟩(U, k, h)",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). g(x) + h(x))",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], openU Fact) {
			a.Induct("k")
			a.Base(
				"class 0 is continuity at the points of U, which g + h has where g and h have it",
				Simp(Fwd(ContinuouslyDifferentiableOnDef)),
				By(real_valued.ContinuousAtRealAdd, euclidean_topology.EuclideanTopology.At(n)))
			a.Step(
				"at k + 1, g + h is continuous on U with the partial "+
					"derivatives ∂ⱼg + ∂ⱼh, of class k by induction",
				func(b *Argument, ih Fact) {
					k := b.TermAs[Nat]("k")
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					h := b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
					given := b.Conjuncts(
						b.Assume(),
						"g is of class k + 1 on U",
						"h is of class k + 1 on U")
					classG := b.Conjuncts(
						b.Simplified(given[0], Fwd(ContinuouslyDifferentiableOnDef)),
						"g is continuous at every point of U",
						"g has its partial derivatives at every point of U",
						"and each ∂ⱼg is of class k on U")
					classH := b.Conjuncts(
						b.Simplified(given[1], Fwd(ContinuouslyDifferentiableOnDef)),
						"h is continuous at every point of U",
						"h has its partial derivatives at every point of U",
						"and each ∂ⱼh is of class k on U")
					continuity := b.Have(
						"g + h is continuous at every point of U",
						Statement{
							Binders:    "∀x:(num → real).",
							Hypotheses: []string{"x ∈ U"},
							Conclusion: "continuous_map_at(euclidean_topology(n), " +
								"    real_topology, " +
								"    λy:(num → real). g(y) + h(y), " +
								"    x)",
						},
						By(
							real_valued.ContinuousAtRealAdd,
							euclidean_topology.EuclideanTopology.At(n),
							classG[0],
							classH[0]))
					derivative := b.Have(
						"at each point x of U, g + h has the partial derivative ∂ⱼg(x) + ∂ⱼh(x)",
						"∀j:num. "+
							"    j < n ⇒ "+
							"    ∀x:(num → real). "+
							"        x ∈ U ⇒ "+
							"        partial_derivative_at(λy:(num → real). g(y) + h(y), "+
							"            j, "+
							"            x, "+
							"            partial_derivative(g, j, x) + partial_derivative(h, j, x))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							x := c.FixAs[Fun[Nat, Real]]("x")
							inU := c.Assume()
							da, atG := c.UnpackAs[Real](GroupPremises(below, inU, classG[1].At(j, x)), "a")
							db, atH := c.UnpackAs[Real](GroupPremises(below, inU, classH[1].At(j, x)), "b")
							c.Show(
								"a and b are ∂ⱼg(x) and ∂ⱼh(x), and a + b is the partial derivative of g + h",
								By(
									Normalized,
									atG,
									atH,
									PartialDerivativeValue.At(g, j, x, da),
									PartialDerivativeValue.At(h, j, x, db),
									PartialDerivativeAdd.At(g, h, j, x, da, db)))
						}))
					partialClass := b.Have(
						"each ∂ⱼg + ∂ⱼh is of class k on U, by induction",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < n"},
							Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, " +
								"    k, " +
								"    λy:(num → real). partial_derivative(g, j, y) + partial_derivative(h, j, y))",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"the induction hypothesis at ∂ⱼg and ∂ⱼh",
								By(
									ih.At(
										c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(g, j)"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(h, j)")),
									classG[2].At(j),
									classH[2].At(j),
									below,
									openU))
						}))
					formula := b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
						"λj:num. λy:(num → real). partial_derivative(g, j, y) + partial_derivative(h, j, y)")
					b.Show(
						"so g + h is of class k + 1 on U",
						By(
							openU,
							continuity,
							derivative,
							partialClass,
							ContinuouslyDifferentiableFromPartials.At(
								n,
								U,
								k,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(y) + h(y)"),
								formula)))
				})
		}),
})}

// ContinuouslyDifferentiableSum — a finite sum of functions of class Cᵏ on
// an open set is of class Cᵏ: by induction on the number of terms for every
// family of functions at once. The sum of no terms is the constant 0, of
// every class on U, a set of n-vectors; the sum of N + 1 terms is the sum
// of the first N, of class k by induction, plus the last, and a sum of two
// functions of class k is of class k.
var ContinuouslyDifferentiableSum = continuouslyDifferentiableSumThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableSum",
	Key:  "prop_edd7847dc2ba22c",
	Reading: "U open is read at N = 0, where it makes U a set of n-vectors, on which the zero " +
		"function is of every class, and at N ≥ 1 through ContinuouslyDifferentiableAdd: ∂ⱼ of a " +
		"sum agrees with the sum of the ∂ⱼ on U alone, and ContinuouslyDifferentiableCongruence " +
		"carries the class across that agreement only on an open set.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀k N:num. ∀h:(num → (num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀i:num. i < N ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, h(i))",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). Σ_{i<N} h(i)(x))",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], openU Fact, k *Expr[Nat]) {
			a.Induct("N")
			a.Base(
				"the sum of no terms is the constant 0, of every class on U, a set of n-vectors",
				Simp(Fwd(real_sum.BelowClauses)),
				By(openU, euclidean_topology.OpenSubsetSpace.At(n, U), ContinuouslyDifferentiableConst))
			a.Step(
				"the sum of N + 1 terms is the sum of the first N, of class k by induction, plus the last",
				func(b *Argument, ih Fact) {
					N := b.TermAs[Nat]("N")
					h := b.FixAs[Fun2[Nat, Fun[Nat, Real], Real]]("h")
					terms := b.Assume()
					lower := b.Have(
						"the first N terms are of class k on U",
						"∀i:num. i < N ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, h(i))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"i, below N, is below N + 1",
								By(below, terms.At(i), nat_order.LessThanSucClause.At(i, N)))
						}))
					b.Show(
						"the sum of N + 1 terms is the sum of the first N plus h(N), two functions of class k",
						Simp(Fwd(real_sum.BelowClauses)),
						By(
							ih.At(h),
							lower,
							terms.At(N),
							nat_order.LessThanSucClause.At(N, N),
							openU,
							ContinuouslyDifferentiableAdd.At(
								n,
								U,
								k,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). Σ_{i<N} h(i, x)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("h(N)"))))
				})
		}),
})}

// ContinuouslyDifferentiableMul — a product of functions of class Cᵏ on an
// open set is of class Cᵏ: a product is continuous where its factors are,
// and by Leibniz's rule g·h has the partial derivatives ∂ⱼg·h + g·∂ⱼh, a
// sum of products whose factors are of class k.
var ContinuouslyDifferentiableMul = continuouslyDifferentiableMulThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableMul",
	Key:  "prop_ad1a26a60b603f8d",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀k:num. ∀g h:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_continuously_differentiable_on⟨n⟩(U, k, g)",
			"vec_continuously_differentiable_on⟨n⟩(U, k, h)",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). g(x) * h(x))",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], openU Fact) {
			a.Induct("k")
			a.Base(
				"class 0 is continuity at the points of U, which g·h has where g and h have it",
				Simp(Fwd(ContinuouslyDifferentiableOnDef)),
				By(real_valued.ContinuousAtRealMul, euclidean_topology.EuclideanTopology.At(n)))
			a.Step(
				"at k + 1, g·h is continuous on U with the partial "+
					"derivatives ∂ⱼg·h + g·∂ⱼh, of class k by induction",
				func(b *Argument, ih Fact) {
					k := b.TermAs[Nat]("k")
					successor := b.TermAs[Nat]("suc(k)")
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					h := b.FixAs[Fun[Fun[Nat, Real], Real]]("h")
					given := b.Conjuncts(
						b.Assume(),
						"g is of class k + 1 on U",
						"h is of class k + 1 on U")
					lower := b.Have(
						"g and h are of class k on U, k being at most k + 1",
						"vec_continuously_differentiable_on⟨n⟩(U, k, g) ∧ vec_continuously_differentiable_on⟨n⟩(U, k, h)",
						ByArith(
							given[0],
							given[1],
							ContinuouslyDifferentiableMono.At(n, U, k, successor, g),
							ContinuouslyDifferentiableMono.At(n, U, k, successor, h)))
					classG := b.Conjuncts(
						b.Simplified(given[0], Fwd(ContinuouslyDifferentiableOnDef)),
						"g is continuous at every point of U",
						"g has its partial derivatives at every point of U",
						"and each ∂ⱼg is of class k on U")
					classH := b.Conjuncts(
						b.Simplified(given[1], Fwd(ContinuouslyDifferentiableOnDef)),
						"h is continuous at every point of U",
						"h has its partial derivatives at every point of U",
						"and each ∂ⱼh is of class k on U")
					continuity := b.Have(
						"g·h is continuous at every point of U",
						Statement{
							Binders:    "∀x:(num → real).",
							Hypotheses: []string{"x ∈ U"},
							Conclusion: "continuous_map_at(euclidean_topology(n), " +
								"    real_topology, " +
								"    λy:(num → real). g(y) * h(y), " +
								"    x)",
						},
						By(
							real_valued.ContinuousAtRealMul,
							euclidean_topology.EuclideanTopology.At(n),
							classG[0],
							classH[0]))
					derivative := b.Have(
						"at each point x of U, g·h has the partial derivative ∂ⱼg(x)·h(x) + g(x)·∂ⱼh(x)",
						"∀j:num. "+
							"    j < n ⇒ "+
							"    ∀x:(num → real). "+
							"        x ∈ U ⇒ "+
							"        partial_derivative_at(λy:(num → real). g(y) * h(y), "+
							"            j, "+
							"            x, "+
							"            partial_derivative(g, j, x) * h(x) + g(x) * partial_derivative(h, j, x))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							x := c.FixAs[Fun[Nat, Real]]("x")
							inU := c.Assume()
							da, atG := c.UnpackAs[Real](GroupPremises(below, inU, classG[1].At(j, x)), "a")
							db, atH := c.UnpackAs[Real](GroupPremises(below, inU, classH[1].At(j, x)), "b")
							c.Show(
								"a and b are ∂ⱼg(x) and ∂ⱼh(x), and a·h(x) + g(x)·b is the partial derivative of g·h",
								By(
									Normalized,
									atG,
									atH,
									PartialDerivativeValue.At(g, j, x, da),
									PartialDerivativeValue.At(h, j, x, db),
									PartialDerivativeMul.At(g, h, j, x, da, db)))
						}))
					partialClass := b.Have(
						"each ∂ⱼg·h + g·∂ⱼh is of class k on U",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < n"},
							Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, " +
								"    k, " +
								"    λy:(num → real). partial_derivative(g, j, y) * h(y) + g(y) * partial_derivative(h, j, y))",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"∂ⱼg·h and g·∂ⱼh are of class k by induction, and so is their sum",
								By(
									ih.At(c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(g, j)"), h),
									ih.At(g, c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(h, j)")),
									classG[2].At(j),
									classH[2].At(j),
									below,
									openU,
									lower,
									ContinuouslyDifferentiableAdd.At(
										n,
										U,
										k,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). partial_derivative(g, j, y) * h(y)"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(y) * partial_derivative(h, j, y)"))))
						}))
					formula := b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
						"λj:num. λy:(num → real). partial_derivative(g, j, y) * h(y) + g(y) * partial_derivative(h, j, y)")
					b.Show(
						"so g·h is of class k + 1 on U",
						By(
							openU,
							continuity,
							derivative,
							partialClass,
							ContinuouslyDifferentiableFromPartials.At(
								n,
								U,
								k,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(y) * h(y)"),
								formula)))
				})
		}),
})}

// ContinuouslyDifferentiableCompose — a function of class Cᵏ of a map of
// class Cᵏ is of class Cᵏ. At a point x of U, f is
// continuous as a map into ℝᵐ, its coordinates being so and its values on
// the open set U lying in V, a set of m-vectors
// (euclidean_topology.ContinuousAtCoordinates), so g ∘ f is continuous at x
// (continuous.ComposeAt); by the chain rule g ∘ f has along j the partial
// derivative Σᵢ ∂ᵢg(f(x))·∂ⱼfᵢ(x), a sum of products of ∂ⱼfᵢ with ∂ᵢg ∘ f,
// a composite of functions of class k.
var ContinuouslyDifferentiableCompose = continuouslyDifferentiableComposeThm{family.Add(registry.ProofEntry{
	Name:    "ContinuouslyDifferentiableCompose",
	Key:     "prop_8f3babb1a6707ba7",
	Reading: "V open in ℝᵐ makes each f(x) an m-vector, where g is read.",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. " +
			"∀U V:set(num → real). " +
			"∀k:num. " +
			"∀f:((num → real) → num → real). " +
			"∀g:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"V ∈ euclidean_topology(m)",
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
			"vec_continuously_differentiable_map_on⟨n, m⟩(U, k, f)",
			"vec_continuously_differentiable_on⟨m⟩(V, k, g)",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). g(f(x)))",
		Abbrev: Abbrev{
			{Name: "chain", Text: "λj:num. λx:(num → real). " +
				"    Σ_{i<m} partial_derivative(g, i, f(x)) * partial_derivative(λy:(num → real). f(y)(i), j, x)"},
		},
	},
		func(a *Argument, n, m *Expr[Nat], U, V *Expr[Set[Fun[Nat, Real]]], openU, openV Fact) {
			continuity := a.Have(
				"g ∘ f is continuous at each point x of U where f's "+
					"coordinates are continuous and g is continuous at f(x)",
				Statement{
					Binders: "∀f:((num → real) → num → real). ∀g:((num → real) → real). ∀x:(num → real).",
					Hypotheses: []string{
						"∀y:(num → real). y ∈ U ⇒ f(y) ∈ V",
						"∀i:num. " +
							"    i < m ⇒ " +
							"    ∀y:(num → real). " +
							"        y ∈ U ⇒ " +
							"        continuous_map_at(euclidean_topology(n), real_topology, λz:(num → real). f(z)(i), y)",
						"∀y:(num → real). y ∈ V ⇒ continuous_map_at(euclidean_topology(m), real_topology, g, y)",
						"x ∈ U",
					},
					Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). g(f(y)), x)",
				},
				Derive(func(b *Argument) {
					f := b.FixAs[Fun2[Fun[Nat, Real], Nat, Real]]("f")
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					x := b.FixAs[Fun[Nat, Real]]("x")
					given := b.Conjuncts(
						b.Assume(),
						"f carries U into V",
						"f's coordinates are continuous at the points of U",
						"g is continuous at the points of V",
						"x is a point of U")
					maps, coordinates, gContinuous, inU := given[0], given[1], given[2], given[3]
					space := b.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
					target := b.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m)")
					reals := b.TermAs[Set[Set[Real]]]("real_topology")
					vectors := b.Have(
						"f carries U into m-vectors, the points of the open set V",
						"∀y:(num → real). y ∈ U ⇒ vec⟨m⟩(f(y))",
						BySets(maps, openV, euclidean_topology.OpenSubsetSpace.At(m, V)))
					fContinuous := b.Have(
						"so f is continuous at x as a map into ℝᵐ, its coordinates being so",
						"continuous_map_at(euclidean_topology(n), euclidean_topology(m), f, x)",
						By(
							vectors,
							coordinates,
							openU,
							inU,
							euclidean_topology.EuclideanTopology.At(n),
							euclidean_topology.ContinuousAtCoordinates.At(m, space, f, U, x)))
					b.Show(
						"and g is continuous at f(x), a point of V, so g ∘ f is continuous at x",
						By(
							inU,
							maps.At(x),
							gContinuous.At(b.TermAs[Fun[Nat, Real]]("f(x)")),
							fContinuous,
							continuous.ComposeAt.At(space, target, reals, f, g, x),
							functions.ComposeApply))
				}))
			a.Induct("k")
			a.Base(
				"class 0 is continuity at the points of U, which g ∘ f has where f's coordinates and g have it",
				Simp(Fwd(ContinuouslyDifferentiableMapOnDef), Fwd(ContinuouslyDifferentiableOnDef)),
				By(continuity))
			a.Step(
				"at k + 1, g ∘ f is continuous on U, and by the chain rule "+
					"each ∂ⱼ(g ∘ f) is Σᵢ ∂ᵢg(f(x))·∂ⱼfᵢ(x) there, of class k",
				func(b *Argument, ih Fact) {
					k := b.TermAs[Nat]("k")
					successor := b.TermAs[Nat]("suc(k)")
					one := b.TermAs[Nat]("1")
					f := b.FixAs[Fun2[Fun[Nat, Real], Nat, Real]]("f")
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					given := b.Conjuncts(
						b.Assume(),
						"f carries U into V",
						"f is a map of class k + 1 on U",
						"g is of class k + 1 on V")
					maps := given[0]
					coordinatesF := b.Unfolded(given[1], ContinuouslyDifferentiableMapOnDef)
					lower := b.Have(
						"f's coordinates are of class k and of class 1 on U, both at most k + 1",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < m"},
							Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). f(x)(i)) ∧ " +
								"vec_continuously_differentiable_on⟨n⟩(U, 1, λx:(num → real). f(x)(i))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							coordinate := c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). f(x)(i)")
							c.Show(
								"a function of class k + 1 is of every lower class",
								ByArith(
									coordinatesF.At(i),
									below,
									ContinuouslyDifferentiableMono.At(n, U, k, successor, coordinate),
									ContinuouslyDifferentiableMono.At(n, U, one, successor, coordinate)))
						}))
					fLower := b.Have(
						"so f is a map of class k and of class 1 on U",
						"vec_continuously_differentiable_map_on⟨n, m⟩(U, k, f) ∧ "+
							"vec_continuously_differentiable_map_on⟨n, m⟩(U, 1, f)",
						By(lower, ContinuouslyDifferentiableMapOnDef))
					gOne := b.Have(
						"g is of class 1 on V, 1 being at most k + 1",
						"vec_continuously_differentiable_on⟨m⟩(V, 1, g)",
						ByArith(given[2], ContinuouslyDifferentiableMono.At(m, V, one, successor, g)))
					classG := b.Conjuncts(
						b.Simplified(given[2], Fwd(ContinuouslyDifferentiableOnDef)),
						"g is continuous at every point of V",
						"g has its partial derivatives at every point of V",
						"and each ∂ᵢg is of class k on V")
					classF := b.Simplified(coordinatesF, Fwd(ContinuouslyDifferentiableOnDef))
					coordinates := b.Have(
						"f's coordinates are continuous at every point of U",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < m"},
							Conclusion: "∀x:(num → real). " +
								"    x ∈ U ⇒ continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). f(y)(i), x)",
						},
						By(classF))
					composite := b.Have(
						"so g ∘ f is continuous at every point of U",
						Statement{
							Binders:    "∀x:(num → real).",
							Hypotheses: []string{"x ∈ U"},
							Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). g(f(y)), x)",
						},
						By(continuity, maps, coordinates, classG[0]))
					derivative := b.Have(
						"by the chain rule, at each point x of U, g ∘ f has "+
							"along j the partial derivative Σᵢ ∂ᵢg(f(x))·∂ⱼfᵢ(x)",
						"∀j:num. "+
							"    j < n ⇒ "+
							"    ∀x:(num → real). x ∈ U ⇒ partial_derivative_at(λy:(num → real). g(f(y)), j, x, «chain»(j, x))",
						By(PartialDerivativeChain, openU, openV, maps, fLower, gOne))
					partialClass := b.Have(
						"each sum Σᵢ ∂ᵢg(f(x))·∂ⱼfᵢ(x) is of class k on U",
						"∀j:num. j < n ⇒ vec_continuously_differentiable_on⟨n⟩(U, k, «chain»(j))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							belowJ := c.Assume()
							terms := c.Have(
								"each term ∂ᵢg(f(x))·∂ⱼfᵢ(x) of the sum is of class k on U",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i < m"},
									Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, " +
										"    k, " +
										"    λx:(num → real). " +
										"        partial_derivative(g, i, f(x)) * partial_derivative(λy:(num → real). f(y)(i), j, x))",
								},
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									belowI := d.Assume()
									classFi := d.Conjuncts(
										GroupPremises(belowI, classF.At(i)),
										"fᵢ is continuous at every point of U",
										"fᵢ has its partial derivatives at every point of U",
										"and each ∂ₗfᵢ is of class k on U")
									d.Show(
										"∂ᵢg ∘ f is of class k by induction, f being a map of class k, and so is ∂ⱼfᵢ: so is their product",
										By(
											ih.At(f, d.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(g, i)")),
											maps,
											fLower,
											classG[2].At(i),
											belowI,
											classFi[2].At(j),
											belowJ,
											openU,
											ContinuouslyDifferentiableMul.At(
												n,
												U,
												k,
												d.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). partial_derivative(g, i, f(x))"),
												d.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(λy:(num → real). f(y)(i), j)"))))
								}))
							c.Show(
								"so is their sum over i < m",
								By(
									terms,
									openU,
									ContinuouslyDifferentiableSum.At(
										n,
										U,
										k,
										m,
										c.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
											"λi:num. λx:(num → real). "+
												"    partial_derivative(g, i, f(x)) * partial_derivative(λy:(num → real). f(y)(i), j, x)"))))
						}))
					formula := b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("«chain»")
					b.Show(
						"so g ∘ f is of class k + 1 on U",
						By(
							openU,
							composite,
							derivative,
							partialClass,
							ContinuouslyDifferentiableFromPartials.At(
								n,
								U,
								k,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(f(y))"),
								formula)))
				})
		}),
})}

// ContinuouslyDifferentiableComposeReal — a function of one variable with
// derivatives of every order, after a function of class Cᵏ, is of class Cᵏ:
// D is the function D(0) with its derivatives D(1), D(2), … on a set s
// holding g(U). D(0) has a derivative at g(x), so it is continuous there;
// the chain rule along each coordinate gives D(0) ∘ g the partial
// derivative D(1)(g(x))·∂ⱼg(x), and D(1) ∘ g is the same composite for the
// tower D(1), D(2), … and g of class k.
var ContinuouslyDifferentiableComposeReal = continuouslyDifferentiableComposeRealThm{family.Add(registry.ProofEntry{
	Name: "ContinuouslyDifferentiableComposeReal",
	Key:  "prop_d91f383ce79e3117",
	Reading: "s need not be open: the tower is read only at the points g(x), where a " +
		"derivative is asked of each D(i). U open is load-bearing through " +
		"ContinuouslyDifferentiableFromPartials, by which each step of the induction closes.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀U:set(num → real). " +
			"∀k:num. " +
			"∀s:set(real). " +
			"∀D:(num → real → real). " +
			"∀g:((num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀i:num. ∀t:real. t ∈ s ⇒ real_derivative_at(D(i), t, D(i + 1)(t))",
			"vec_continuously_differentiable_on⟨n⟩(U, k, g)",
			"∀x:(num → real). x ∈ U ⇒ g(x) ∈ s",
		},
		Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). D(0)(g(x)))",
	},
		func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], openU Fact) {
			space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			reals := a.TermAs[Set[Set[Real]]]("real_topology")
			continuity := a.Have(
				"a function of one variable with a derivative at g(x), after g continuous at x, is continuous at x",
				Statement{
					Binders: "∀F:(real → real). ∀g:((num → real) → real). ∀x:(num → real). ∀l:real.",
					Hypotheses: []string{
						"continuous_map_at(euclidean_topology(n), real_topology, g, x)",
						"real_derivative_at(F, g(x), l)",
					},
					Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). F(g(y)), x)",
				},
				Derive(func(b *Argument) {
					F := b.FixAs[Fun[Real, Real]]("F")
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					x := b.FixAs[Fun[Nat, Real]]("x")
					l := b.FixAs[Real]("l")
					given := b.Conjuncts(
						b.Assume(),
						"g is continuous at x",
						"F has the derivative l at g(x)")
					value := b.TermAs[Real]("g(x)")
					near := b.Have(
						"F, having a derivative at g(x), is continuous there: near g(x) it stays near F(g(x))",
						"∀ε:real. &0 < ε ⇒ ∃δ:real. &0 < δ ∧ ∀y:real. |y - g(x)| < δ ⇒ |F(y) - F(g(x))| < ε",
						By(
							given[1],
							real_derivative.DerivativeContinuous.At(F, value, l),
							real_continuous.RealContinuousAtDef))
					receives := b.Have(
						"so every open set v about F(g(x)) receives an open interval about g(x)",
						Statement{
							Binders: "∀v:set(real).",
							Hypotheses: []string{
								"v ∈ real_topology",
								"F(g(x)) ∈ v",
							},
							Conclusion: "∃u:set(real). u ∈ real_topology ∧ g(x) ∈ u ∧ ∀y:real. y ∈ u ⇒ F(y) ∈ v",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[Set[Real]]("v")
							around := c.Assume()
							eps, inside := c.ObtainAs[Real](
								"v holds the interval of some radius ε about F(g(x))",
								"∃ε:real. &0 < ε ∧ ∀y:real. |y - F(g(x))| < ε ⇒ y ∈ v",
								By(around, real_topology.OpenIff.At(v)))
							delta, within := c.ObtainAs[Real](
								"and F carries the interval of some radius δ about g(x) into it",
								"∃δ:real. &0 < δ ∧ ∀y:real. |y - g(x)| < δ ⇒ |F(y) - F(g(x))| < ε",
								By(near.At(eps), inside))
							c.Take(c.TermAs[Set[Real]]("{t:real | |t - g(x)| < δ}"))
							c.Show(
								"the interval of radius δ about g(x) is open, holds g(x), and F carries it into v",
								ByArith(within, inside, real_topology.BallOpen.At(value, delta)))
						}))
					atValue := b.Have(
						"so F is continuous at g(x) as a map of the real line",
						"continuous_map_at(real_topology, real_topology, F, g(x))",
						Simp(Fwd(continuous.ContinuousMapAtDef)),
						By(receives, real_topology.RealSpace, set_basic.InUniv))
					b.Show(
						"and g is continuous at x, so F ∘ g is",
						By(
							given[0],
							atValue,
							continuous.ComposeAt.At(space, reals, reals, g, F, x),
							functions.ComposeApply))
				}))
			a.Induct("k")
			a.Base(
				"class 0 is continuity at the points of U, which D(0) ∘ g has "+
					"where g has it, D(0) having a derivative at each point of s",
				Simp(Fwd(ContinuouslyDifferentiableOnDef)),
				By(continuity))
			a.Step(
				"at k + 1, D(0) ∘ g is continuous on U, and by the chain "+
					"rule each ∂ⱼ(D(0) ∘ g) is (D(1) ∘ g)·∂ⱼg there, of class k",
				func(b *Argument, ih Fact) {
					k := b.TermAs[Nat]("k")
					successor := b.TermAs[Nat]("suc(k)")
					s := b.FixAs[Set[Real]]("s")
					b.FixAs[Fun2[Nat, Real, Real]]("D")
					g := b.FixAs[Fun[Fun[Nat, Real], Real]]("g")
					given := b.Conjuncts(
						b.Assume(),
						"D(i + 1) is the derivative of D(i) on s",
						"g is of class k + 1 on U",
						"g carries U into s")
					tower, maps := given[0], given[2]
					lower := b.Have(
						"g is of class k on U, k being at most k + 1",
						"vec_continuously_differentiable_on⟨n⟩(U, k, g)",
						ByArith(given[1], ContinuouslyDifferentiableMono.At(n, U, k, successor, g)))
					shifted := b.Have(
						"the derivatives D(1), D(2), … are a tower of their "+
							"own on s, so D(1) ∘ g is of class k by induction",
						"vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). D(1)(g(x)))",
						By(ih.At(s, b.TermAs[Fun2[Nat, Real, Real]]("λi:num. D(i + 1)"), g), tower, lower, maps))
					classG := b.Conjuncts(
						b.Simplified(given[1], Fwd(ContinuouslyDifferentiableOnDef)),
						"g is continuous at every point of U",
						"g has its partial derivatives at every point of U",
						"and each ∂ⱼg is of class k on U")
					composite := b.Have(
						"D(0) ∘ g is continuous at every point of U",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"x ∈ U",
							},
							Conclusion: "continuous_map_at(euclidean_topology(n), " +
								"    real_topology, " +
								"    λy:(num → real). D(0)(g(y)), " +
								"    x)",
						},
						By(continuity, tower, maps, classG[0]))
					derivative := b.Have(
						"by the chain rule along each coordinate, at each point x "+
							"of U, D(0) ∘ g has the partial derivative D(1)(g(x))·∂ⱼg(x)",
						"∀j:num. "+
							"    j < n ⇒ "+
							"    ∀x:(num → real). "+
							"        x ∈ U ⇒ "+
							"        partial_derivative_at(λy:(num → real). D(0)(g(y)), "+
							"            j, "+
							"            x, "+
							"            D(1)(g(x)) * partial_derivative(g, j, x))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							x := c.FixAs[Fun[Nat, Real]]("x")
							inU := c.Assume()
							d, atG := c.UnpackAs[Real](GroupPremises(below, inU, classG[1].At(j, x)), "d")
							c.Show(
								"d is ∂ⱼg(x), and D(0) has the derivative D(1)(g(x)) at g(x), a point of s",
								By(
									Normalized,
									atG,
									maps.At(x),
									inU,
									tower.At(c.TermAs[Nat]("0"), c.TermAs[Real]("g(x)")),
									PartialDerivativeValue.At(g, j, x, d),
									PartialDerivativeComposeReal.At(
										c.TermAs[Fun[Real, Real]]("D(0)"),
										g,
										j,
										x,
										d,
										c.TermAs[Real]("D(1)(g(x))"))))
						}))
					partialClass := b.Have(
						"each (D(1) ∘ g)·∂ⱼg is of class k on U, a product of two functions of class k",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < n"},
							Conclusion: "vec_continuously_differentiable_on⟨n⟩(U, " +
								"    k, " +
								"    λy:(num → real). D(1)(g(y)) * partial_derivative(g, j, y))",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"D(1) ∘ g and ∂ⱼg are of class k on U",
								By(
									shifted,
									classG[2].At(j),
									below,
									openU,
									ContinuouslyDifferentiableMul.At(
										n,
										U,
										k,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). D(1)(g(y))"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(g, j)"))))
						}))
					formula := b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
						"λj:num. λy:(num → real). D(1)(g(y)) * partial_derivative(g, j, y)")
					b.Show(
						"so D(0) ∘ g is of class k + 1 on U",
						By(
							openU,
							composite,
							derivative,
							partialClass,
							ContinuouslyDifferentiableFromPartials.At(
								n,
								U,
								k,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). D(0)(g(y))"),
								formula)))
				})
		}),
})}
