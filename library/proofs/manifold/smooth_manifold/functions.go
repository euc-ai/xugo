// Smooth scalar functions on a manifold. A constant set to zero off the carrier
// is smooth, and so is the reciprocal of a function vanishing nowhere on the
// carrier; so are sums, products and finite sums of smooth functions, and the
// telescoping products of smooth weights with values in [0, 1]. A smooth
// function on a manifold is continuous.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// FunctionConstant — the constant r normalized to zero off the carrier is
// smooth: in each compatible chart it reads as the constant r on the chart
// image, the chart's inverse sending the image into the carrier, where the
// normalization changes nothing.
var FunctionConstant = functionConstantThm{family.Add(registry.ProofEntry{
	Name: "FunctionConstant",
	Key:  "prop_1f96e47d3355be6e",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀r:real.",
		Conclusion: "smooth_manifold_function(M, normalize_on(⋃M.topology, &0, λx:A. r))",
	}, func(a *Argument, manifold Fact, r *Expr[Real]) {
		M := a.TermAs[ManifoldOps[A]]("M")
		dim := a.TermAs[Nat]("M.dim")
		inCharts := a.Have(
			"in each compatible chart the function reads as the constant r on the chart image",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), " +
					"    normalize_on(⋃M.topology, &0, λx:A. r) ∘ «chart inverse»(c))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				compatible := b.Assume()
				image := b.Conjuncts(
					GroupPremises(compatible, CompatibleChartImage.At(M, c)),
					"the chart image is open",
					"the chart inverse sends it into the carrier")
				agree := b.Have(
					"at the chart inverse of a point of the image the function is r",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"y ∈ «chart image»(c)"},
						Conclusion: "r = (normalize_on(⋃M.topology, &0, λx:A. r) ∘ «chart inverse»(c))(y)",
					},
					Derive(func(d *Argument) {
						y := d.FixAs[Fun[Nat, Real]]("y")
						inImage := d.Assume()
						d.Show(
							"that point lies in the carrier, where the normalization changes nothing",
							Simp(Fwd(functions.ComposeApply)),
							By(
								inImage,
								image[1].At(y),
								functions.NormalizeOnIn.At(
									d.TermAs[Set[A]]("⋃M.topology"),
									d.TermAs[Real]("&0"),
									d.TermAs[Fun[A, Real]]("λx:A. r"),
									d.TermAs[A]("inverse_on(fst(c), snd(c), y)"))))
					}))
				chartImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
				b.Show(
					"the constant r is smooth on the open image, a set of coordinate vectors",
					By(
						image[0],
						agree,
						euclidean_topology.OpenSubsetSpace.At(dim, chartImage),
						vec_smooth.SmoothConst.At(dim, chartImage, r),
						vec_smooth.SmoothCongruence.At(
							dim,
							chartImage,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). r"),
							b.TermAs[Fun[Fun[Nat, Real], Real]](
								"normalize_on(⋃M.topology, &0, λx:A. r) ∘ «chart inverse»(c)"))))
			}))
		a.Show(
			"normalized, it is zero off the carrier, and it is smooth in every compatible chart",
			Simp(Fwd(SmoothFunctionDef)),
			By(manifold, inCharts, functions.NormalizeOnOut))
	}),
})}

// FunctionAdd — the pointwise sum of two smooth functions is smooth: off the
// carrier both vanish, and with them the sum; in each compatible chart the sum
// reads as the sum of the two coordinate expressions, smooth on the open chart
// image (vec_smooth.SmoothAdd).
var FunctionAdd = functionAddThm{family.Add(registry.ProofEntry{
	Name: "FunctionAdd",
	Key:  "prop_7f13f31ad53ceb7e",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀f g:(A → real).",
		Hypotheses: []string{
			"smooth_manifold_function(M, f)",
			"smooth_manifold_function(M, g)",
		},
		Conclusion: "smooth_manifold_function(M, λx:A. f(x) + g(x))",
	}, func(a *Argument, M *Expr[ManifoldOps[A]], f, g *Arrow[A, Real], smoothF, smoothG Fact) {
		dim := a.TermAs[Nat]("M.dim")
		ofF := a.Conjuncts(
			a.Unfolded(smoothF, SmoothFunctionDef),
			"M is a smooth manifold",
			"f vanishes off the carrier",
			"f is smooth in every compatible chart")
		ofG := a.Conjuncts(
			a.Unfolded(smoothG, SmoothFunctionDef),
			"M is a smooth manifold",
			"g vanishes off the carrier",
			"g is smooth in every compatible chart")
		offCarrier := a.Have(
			"off the carrier f and g vanish, and with them the sum",
			"∀x:A. x ∉ ⋃M.topology ⇒ f(x) + g(x) = &0",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				outside := b.Assume()
				b.Show(
					"a sum of two zeros",
					ByArith(outside, ofF[1].At(x), ofG[1].At(x)))
			}))
		inCharts := a.Have(
			"in each compatible chart the sum reads as the sum of the two coordinate expressions",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), (λx:A. f(x) + g(x)) ∘ «chart inverse»(c))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				compatible := b.Assume()
				chartImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
				b.Show(
					"a sum of two smooth functions on the open chart image",
					Simp(Fwd(functions.ComposeApply)),
					By(
						compatible,
						CompatibleChartImage.At(M, c),
						b.Simplified(GroupPremises(compatible, ofF[2].At(c)), Fwd(functions.ComposeApply)),
						b.Simplified(GroupPremises(compatible, ofG[2].At(c)), Fwd(functions.ComposeApply)),
						vec_smooth.SmoothAdd.At(
							dim,
							chartImage,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). f(inverse_on(fst(c), snd(c), y))"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(inverse_on(fst(c), snd(c), y))"))))
			}))
		a.Show(
			"it is zero off the carrier and smooth in every compatible chart",
			Simp(Fwd(SmoothFunctionDef)),
			By(ofF[0], offCarrier, inCharts))
	}),
})}

// FunctionMul — the pointwise product of two smooth functions is smooth: off
// the carrier f vanishes, and with it the product; in each compatible chart
// the product reads as the product of the two coordinate expressions,
// smooth on the open chart image (vec_smooth.SmoothMul).
var FunctionMul = functionMulThm{family.Add(registry.ProofEntry{
	Name: "FunctionMul",
	Key:  "prop_b6df8e1e35d829c6",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀f g:(A → real).",
		Hypotheses: []string{
			"smooth_manifold_function(M, f)",
			"smooth_manifold_function(M, g)",
		},
		Conclusion: "smooth_manifold_function(M, λx:A. f(x) * g(x))",
	}, func(a *Argument, M *Expr[ManifoldOps[A]], f, g *Arrow[A, Real], smoothF, smoothG Fact) {
		dim := a.TermAs[Nat]("M.dim")
		ofF := a.Conjuncts(
			a.Unfolded(smoothF, SmoothFunctionDef),
			"M is a smooth manifold",
			"f vanishes off the carrier",
			"f is smooth in every compatible chart")
		ofG := a.Conjuncts(
			a.Unfolded(smoothG, SmoothFunctionDef),
			"M is a smooth manifold",
			"g vanishes off the carrier",
			"g is smooth in every compatible chart")
		offCarrier := a.Have(
			"off the carrier f vanishes, and with it the product",
			"∀x:A. x ∉ ⋃M.topology ⇒ f(x) * g(x) = &0",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				outside := b.Assume()
				b.Show(
					"a product with a zero factor",
					ByArith(outside, ofF[1].At(x)))
			}))
		inCharts := a.Have(
			"in each compatible chart the product reads as the product of the two coordinate expressions",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), (λx:A. f(x) * g(x)) ∘ «chart inverse»(c))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				compatible := b.Assume()
				chartImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
				b.Show(
					"a product of two smooth functions on the open chart image",
					Simp(Fwd(functions.ComposeApply)),
					By(
						compatible,
						CompatibleChartImage.At(M, c),
						b.Simplified(GroupPremises(compatible, ofF[2].At(c)), Fwd(functions.ComposeApply)),
						b.Simplified(GroupPremises(compatible, ofG[2].At(c)), Fwd(functions.ComposeApply)),
						vec_smooth.SmoothMul.At(
							dim,
							chartImage,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). f(inverse_on(fst(c), snd(c), y))"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). g(inverse_on(fst(c), snd(c), y))"))))
			}))
		a.Show(
			"it is zero off the carrier and smooth in every compatible chart",
			Simp(Fwd(SmoothFunctionDef)),
			By(ofF[0], offCarrier, inCharts))
	}),
})}

// FunctionFiniteSum — a finite sum of smooth functions is smooth, the empty
// sum included: off the carrier every summand vanishes and so does the sum;
// in each compatible chart the sum reads as the sum of the coordinate
// expressions of the summands, smooth on the open chart image
// (vec_smooth.SmoothSum).
var FunctionFiniteSum = functionFiniteSumThm{family.Add(registry.ProofEntry{
	Name: "FunctionFiniteSum",
	Key:  "prop_28486d467e71baf3",
	Reading: "The separate manifold hypothesis is needed when N is " +
		"zero, since the smoothness assumptions on summands are then vacuous.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:num. ∀f:(num → A → real).",
		Hypotheses: []string{
			"∀i:num. i < N ⇒ smooth_manifold_function(M, f(i))",
		},
		Conclusion: "smooth_manifold_function(M, λx:A. Σ_{i<N} f(i, x))",
	}, func(a *Argument, manifold Fact, N *Expr[Nat], f *Arrow2[Nat, A, Real], smooth Fact) {
		M := a.TermAs[ManifoldOps[A]]("M")
		dim := a.TermAs[Nat]("M.dim")
		offCarrier := a.Have(
			"off the carrier every summand vanishes, and so does the sum",
			"∀x:A. x ∉ ⋃M.topology ⇒ Σ_{i<N} f(i, x) = &0",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				outside := b.Assume()
				summands := b.Have(
					"each f(i), i < N, is a smooth function, zero off the carrier",
					"∀i:num. i ∈ {i:num | i < N} ⇒ f(i, x) = &0",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						below := c.Assume()
						c.Show(
							"as its smoothness asks",
							By(outside, below, smooth.At(i), SmoothFunctionVanishesOff))
					}))
				b.Show(
					"a sum of zeros",
					By(
						summands,
						real_sum.EqZero.At(
							b.TermAs[Set[Nat]]("{i:num | i < N}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. f(i, x)"))))
			}))
		inCharts := a.Have(
			"in each compatible chart the sum reads as the sum of the coordinate expressions of the summands",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), (λx:A. Σ_{i<N} f(i, x)) ∘ «chart inverse»(c))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				compatible := b.Assume()
				summands := b.Have(
					"each summand f(i), i < N, is smooth read in c",
					"∀i:num. i < N ⇒ vec_smooth_on⟨M.dim⟩(«chart image»(c), f(i) ∘ «chart inverse»(c))",
					By(compatible, smooth, SmoothFunctionInCharts))
				chartImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
				b.Show(
					"a finite sum of smooth functions on the open chart image",
					Simp(Fwd(functions.ComposeApply)),
					By(
						compatible,
						CompatibleChartImage.At(M, c),
						b.Simplified(summands, Fwd(functions.ComposeApply)),
						vec_smooth.SmoothSum.At(
							dim,
							chartImage,
							N,
							b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
								"λi:num. λy:(num → real). f(i, inverse_on(fst(c), snd(c), y))"))))
			}))
		a.Show(
			"it is zero off the carrier and smooth in every compatible chart",
			Simp(Fwd(SmoothFunctionDef)),
			By(manifold, offCarrier, inCharts))
	}),
})}

// FunctionTelescopingProduct — for smooth weights f(0), …, f(N − 1) on a
// manifold with values in [0, 1], the products «P»(j) = Π_{k<j}(1 − f(k)),
// j ≤ N, normalized off the carrier, are smooth, and so are the f(j)·«P»(j),
// j < N; the «P»(j) lie in [0, 1], the f(j)·«P»(j) below N add up to
// 1 − «P»(N), and «P»(N) is 0 wherever some f(m), m < N, is 1. Smoothness is
// read in each compatible chart, where the products of the coordinate
// expressions are vec_smooth.SmoothTelescopingProduct's; the rest is pointwise:
// «P»(j) is one less a sum of nonnegative terms, the sum telescopes
// (real_product.OneSubProductTelescope), and a product with a factor 0 is 0.
var FunctionTelescopingProduct = functionTelescopingProductThm{family.Add(registry.ProofEntry{
	Name: "FunctionTelescopingProduct",
	Key:  "prop_2e9b2756b87ba5ba",
	Reading: "The manifold twin of vec_smooth.SmoothTelescopingProduct. «P»(j) is 1 off the " +
		"carrier, so its smooth form is the normalized one; each f(j)·«P»(j) is zero off the carrier " +
		"already. N = 0 asks only that the normalized constant 1 be smooth, which needs the manifold.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:num. ∀f:(num → A → real).",
		Hypotheses: []string{
			"∀j:num. j < N ⇒ smooth_manifold_function(M, f(j))",
			"∀j:num. ∀x:A. j < N ⇒ &0 ≤ f(j, x) ∧ f(j, x) ≤ &1",
		},
		Conclusion: "(∀j:num. " +
			"    j ≤ N ⇒ smooth_manifold_function(M, normalize_on(⋃M.topology, &0, λx:A. «P»(j, x)))) ∧ " +
			"(∀j:num. j < N ⇒ smooth_manifold_function(M, λx:A. f(j, x) * «P»(j, x))) ∧ " +
			"(∀j:num. ∀x:A. j ≤ N ⇒ &0 ≤ «P»(j, x) ∧ «P»(j, x) ≤ &1) ∧ " +
			"(∀x:A. Σ_{j<N} f(j, x) * «P»(j, x) = &1 - «P»(N, x)) ∧ " +
			"(∀m:num. ∀x:A. m < N ∧ f(m, x) = &1 ⇒ «P»(N, x) = &0)",
		Abbrev: Abbrev{
			{Name: "P", Text: "λj:num. λx:A. Π_{k<j} (&1 - f(k, x))"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		N *Expr[Nat],
		f *Arrow2[Nat, A, Real],
		smooth, bounded Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		dim := a.TermAs[Nat]("M.dim")
		weights := a.Have(
			"in a compatible chart each weight f(k), k < N, reads as a smooth function of the coordinates",
			Statement{
				Binders:    "∀k:num. ∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"k < N", "compatible_chart(M, c)"},
				Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), " +
					"    λy:(num → real). f(k, inverse_on(fst(c), snd(c), y)))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				given := b.Assume()
				composite := b.Have(
					"the smoothness of f(k) read in c",
					"vec_smooth_on⟨M.dim⟩(«chart image»(c), f(k) ∘ «chart inverse»(c))",
					By(given, smooth.At(k), SmoothFunctionInCharts))
				b.Show(
					"the composite applied at y is f(k) at the chart inverse of y",
					By(b.Simplified(composite, Fwd(functions.ComposeApply))))
			}))
		coordinates := a.Have(
			"in a compatible chart the products «P»(j), j ≤ N, read as smooth functions of the coordinates",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "∀j:num. " +
					"    j ≤ N ⇒ " +
					"    vec_smooth_on⟨M.dim⟩(«chart image»(c), " +
					"        λy:(num → real). «P»(j, inverse_on(fst(c), snd(c), y)))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				compatible := b.Assume()
				chartImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
				b.Show(
					"they are the telescoping products of the coordinate "+
						"weights, which are smooth with values in [0, 1]",
					By(
						compatible,
						CompatibleChartImage.At(M, c),
						weights,
						bounded,
						vec_smooth.SmoothTelescopingProduct.At(
							dim,
							chartImage,
							N,
							b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
								"λk:num. λy:(num → real). f(k, inverse_on(fst(c), snd(c), y))"))))
			}))

		smoothP := a.Have(
			"each normalized «P»(j), j ≤ N, is smooth",
			"∀j:num. j ≤ N ⇒ smooth_manifold_function(M, normalize_on(⋃M.topology, &0, λx:A. «P»(j, x)))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				upTo := b.Assume()
				inCharts := b.Have(
					"in each compatible chart it reads as «P»(j) at the chart inverse, which lands in the carrier",
					Statement{
						Binders:    "∀c:prod(set(A), A → num → real).",
						Hypotheses: []string{"compatible_chart(M, c)"},
						Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), " +
							"    normalize_on(⋃M.topology, &0, λx:A. «P»(j, x)) ∘ «chart inverse»(c))",
					},
					Derive(func(d *Argument) {
						chart := d.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						compatible := d.Assume()
						agree := d.Have(
							"on the chart image the normalization changes nothing",
							Statement{
								Binders:    "∀y:(num → real).",
								Hypotheses: []string{"y ∈ «chart image»(c)"},
								Conclusion: "«P»(j, inverse_on(fst(c), snd(c), y)) = " +
									"(normalize_on(⋃M.topology, &0, λx:A. «P»(j, x)) ∘ «chart inverse»(c))(y)",
							},
							Derive(func(e *Argument) {
								e.FixAs[Fun[Nat, Real]]("y")
								inImage := e.Assume()
								e.Show(
									"the chart inverse of y is a carrier point",
									Simp(Fwd(functions.ComposeApply)),
									By(
										compatible,
										inImage,
										CompatibleChartImage.At(M, chart),
										functions.NormalizeOnIn.At(
											e.TermAs[Set[A]]("⋃M.topology"),
											e.TermAs[Real]("&0"),
											e.TermAs[Fun[A, Real]]("λx:A. «P»(j, x)"),
											e.TermAs[A]("inverse_on(fst(c), snd(c), y)"))))
							}))
						chartImage := d.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
						d.Show(
							"so it is as smooth as «P»(j) read in c",
							By(
								agree,
								upTo,
								compatible,
								CompatibleChartImage.At(M, chart),
								coordinates.At(chart, j),
								vec_smooth.SmoothCongruence.At(
									dim,
									chartImage,
									d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). «P»(j, inverse_on(fst(c), snd(c), y))"),
									d.TermAs[Fun[Fun[Nat, Real], Real]](
										"normalize_on(⋃M.topology, &0, λx:A. «P»(j, x)) ∘ «chart inverse»(c)"))))
					}))
				b.Show(
					"normalized, it is zero off the carrier, and it is smooth in every compatible chart",
					Simp(Fwd(SmoothFunctionDef)),
					By(manifold, inCharts, functions.NormalizeOnOut))
			}))
		smoothFP := a.Have(
			"each f(j)·«P»(j), j < N, is smooth",
			"∀j:num. j < N ⇒ smooth_manifold_function(M, λx:A. f(j, x) * «P»(j, x))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				offCarrier := b.Have(
					"off the carrier f(j) vanishes, and with it f(j)·«P»(j)",
					"∀x:A. x ∉ ⋃M.topology ⇒ f(j, x) * «P»(j, x) = &0",
					Derive(func(d *Argument) {
						d.FixAs[A]("x")
						outside := d.Assume()
						vanishes := d.Have(
							"f(j) is a smooth function, zero off the carrier",
							"f(j, x) = &0",
							By(outside, below, smooth.At(j), SmoothFunctionVanishesOff))
						d.Show(
							"so the product is zero",
							ByArith(vanishes))
					}))
				inCharts := b.Have(
					"in each compatible chart it reads as the product of f(j) and «P»(j) read there",
					Statement{
						Binders:    "∀c:prod(set(A), A → num → real).",
						Hypotheses: []string{"compatible_chart(M, c)"},
						Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), " +
							"    (λx:A. f(j, x) * «P»(j, x)) ∘ «chart inverse»(c))",
					},
					Derive(func(d *Argument) {
						chart := d.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						compatible := d.Assume()
						chartImage := d.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
						d.Show(
							"a product of two smooth functions of the coordinates",
							Simp(Fwd(functions.ComposeApply)),
							By(
								below,
								compatible,
								CompatibleChartImage.At(M, chart),
								weights.At(j, chart),
								coordinates.At(chart, j),
								nat_order.LessEqOfLessThan.At(j, N),
								vec_smooth.SmoothMul.At(
									dim,
									chartImage,
									d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). f(j, inverse_on(fst(c), snd(c), y))"),
									d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). «P»(j, inverse_on(fst(c), snd(c), y))"))))
					}))
				b.Show(
					"it is zero off the carrier and smooth in every compatible chart",
					Simp(Fwd(SmoothFunctionDef)),
					By(manifold, offCarrier, inCharts))
			}))

		nonnegative := a.Have(
			"«P»(j), j ≤ N, is a product of nonnegative factors",
			"∀j:num. ∀x:A. j ≤ N ⇒ &0 ≤ «P»(j, x)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				x := b.FixAs[A]("x")
				upTo := b.Assume()
				factors := b.Have(
					"each factor 1 − f(k, x) is nonnegative, f(k, x) being at most 1",
					"∀k:num. k ∈ {k:num | k < j} ⇒ &0 ≤ &1 - f(k, x)",
					b.ForEach(func(k *Expr[Nat]) Action {
						return ByArith(upTo, bounded.At(k, x))
					}))
				b.Show(
					"so is their product",
					By(
						factors,
						real_product.Nonneg.At(
							b.TermAs[Set[Nat]]("{k:num | k < j}"),
							b.TermAs[Fun[Nat, Real]]("λk:num. &1 - f(k, x)"))))
			}))
		unitInterval := a.Have(
			"«P»(j), j ≤ N, lies in [0, 1]: it is one less a sum of nonnegative terms",
			"∀j:num. ∀x:A. j ≤ N ⇒ &0 ≤ «P»(j, x) ∧ «P»(j, x) ≤ &1",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				x := b.FixAs[A]("x")
				upTo := b.Assume()
				terms := b.Have(
					"each term f(i, x)·«P»(i, x), i < j, is a product of two nonnegative numbers",
					"∀i:num. i ∈ {i:num | i < j} ⇒ &0 ≤ f(i, x) * «P»(i, x)",
					b.ForEach(func(i *Expr[Nat]) Action {
						return ByArith(upTo, bounded.At(i, x), nonnegative.At(i, x))
					}))
				b.Show(
					"the terms below j telescope to 1 − «P»(j, x)",
					ByArith(
						upTo,
						terms,
						nonnegative.At(j, x),
						real_sum.Nonneg.At(
							b.TermAs[Set[Nat]]("{i:num | i < j}"),
							b.TermAs[Fun[Nat, Real]]("λi:num. f(i, x) * «P»(i, x)")),
						real_product.OneSubProductTelescope.At(b.TermAs[Fun[Nat, Real]]("λi:num. f(i, x)"), j)))
			}))
		telescope := a.Have(
			"the terms f(j)·«P»(j) below N telescope to 1 − «P»(N)",
			"∀x:A. Σ_{j<N} f(j, x) * «P»(j, x) = &1 - «P»(N, x)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Show(
					"the telescoping identity at the numbers f(j, x)",
					By(real_product.OneSubProductTelescope.At(b.TermAs[Fun[Nat, Real]]("λj:num. f(j, x)"), N)))
			}))
		vanishing := a.Have(
			"where some f(m), m < N, is 1, the factor at m of «P»(N) is 0, and so is «P»(N)",
			"∀m:num. ∀x:A. m < N ∧ f(m, x) = &1 ⇒ «P»(N, x) = &0",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.FixAs[A]("x")
				at := b.Assume()
				b.Show(
					"a finite product with a factor 0 is 0",
					ByArith(
						at,
						num_segment.FiniteBelowStrict.At(N),
						real_product.ProductZero.At(
							b.TermAs[Set[Nat]]("{k:num | k < N}"),
							b.TermAs[Fun[Nat, Real]]("λk:num. &1 - f(k, x)"),
							m)))
			}))
		a.Show(
			"these are the five claims",
			By(smoothP, smoothFP, unitInterval, telescope, vanishing))
	}),
})}

// FunctionReciprocal — the reciprocal of a smooth function that vanishes
// nowhere on the carrier is smooth: off the carrier f vanishes, and a division
// by zero is zero (real_construction.InvZero); in each compatible chart the
// chart inverse sends the image into the carrier, where f does not vanish, so
// the reciprocal reads as the reciprocal of f's coordinate expression, smooth
// on the open chart image (vec_smooth.SmoothReciprocal).
var FunctionReciprocal = functionReciprocalThm{family.Add(registry.ProofEntry{
	Name: "FunctionReciprocal",
	Key:  "prop_3ec15331b10ef40b",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀f:(A → real).",
		Hypotheses: []string{"smooth_manifold_function(M, f)", "∀x:A. x ∈ ⋃M.topology ⇒ f(x) ≠ &0"},
		Conclusion: "smooth_manifold_function(M, λx:A. &1 / f(x))",
	}, func(a *Argument, M *Expr[ManifoldOps[A]], f *Arrow[A, Real], smooth, nonzero Fact) {
		dim := a.TermAs[Nat]("M.dim")
		ofF := a.Conjuncts(
			a.Unfolded(smooth, SmoothFunctionDef),
			"M is a smooth manifold",
			"f vanishes off the carrier",
			"f is smooth in every compatible chart")
		offCarrier := a.Have(
			"off the carrier f vanishes, and a division by zero is zero",
			"∀x:A. x ∉ ⋃M.topology ⇒ &1 / f(x) = &0",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				outside := b.Assume()
				b.Show(
					"&1 / &0 = &1 · real_inv(&0) = &0",
					Simp(Fwd(real_field.RealDivDef)),
					ByArith(outside, ofF[1].At(x), real_construction.InvZero))
			}))
		inCharts := a.Have(
			"in each compatible chart the reciprocal reads as the reciprocal of f read in c",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real).",
				Hypotheses: []string{"compatible_chart(M, c)"},
				Conclusion: "vec_smooth_on⟨M.dim⟩(«chart image»(c), (λx:A. &1 / f(x)) ∘ «chart inverse»(c))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				compatible := b.Assume()
				image := b.Conjuncts(
					GroupPremises(compatible, CompatibleChartImage.At(M, c)),
					"the chart image is open",
					"the chart inverse sends it into the carrier")
				chartImage := b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
				b.Show(
					"the reciprocal of a smooth function on the open chart image that does not vanish there",
					Simp(Fwd(functions.ComposeApply)),
					By(
						image[0],
						image[1],
						nonzero,
						b.Simplified(GroupPremises(compatible, ofF[2].At(c)), Fwd(functions.ComposeApply)),
						vec_smooth.SmoothReciprocal.At(
							dim,
							chartImage,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). f(inverse_on(fst(c), snd(c), y))"))))
			}))
		a.Show(
			"it is zero off the carrier and smooth in every compatible chart",
			Simp(Fwd(SmoothFunctionDef)),
			By(ofF[0], offCarrier, inCharts))
	}),
})}

// FunctionContinuous — a smooth function on a manifold is continuous: on the
// domain of each atlas chart e it is f read in e, continuous on the open
// image as a smooth function there (vec_smooth.SmoothOnContinuous), composed
// with the chart map, continuous as a homeomorphism, the chart inverse
// undoing the chart; and the atlas domains are open sets covering the
// carrier, so the pieces paste (continuous.OpenPasting).
var FunctionContinuous = functionContinuousThm{family.Add(registry.ProofEntry{
	Name: "FunctionContinuous",
	Key:  "prop_a0ea4a21bdb5ef73",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀f:(A → real).",
		Hypotheses: []string{"smooth_manifold_function(M, f)"},
		Conclusion: "continuous_map(M.topology, real_topology, f)",
	}, func(a *Argument, M *Expr[ManifoldOps[A]], f *Arrow[A, Real], smooth Fact) {
		dim := a.TermAs[Nat]("M.dim")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		ofF := a.Conjuncts(
			a.Unfolded(smooth, SmoothFunctionDef),
			"M is a smooth manifold",
			"f vanishes off the carrier",
			"f is smooth in every compatible chart")
		smoothAtlas := a.Have(
			"the manifold's atlas is a smooth atlas",
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			By(ofF[0], SmoothManifoldAtlas))
		atlas := a.Conjuncts(
			a.Unfolded(smoothAtlas, AtlasDef),
			"the open sets form a topology",
			"the atlas members are charts",
			"the union of the atlas domains is the carrier",
			"the transitions are smooth")
		covered := a.Have(
			"so the atlas domains cover the carrier",
			"⋃M.topology ⊆ ⋃image(fst, M.atlas)",
			BySets(atlas[2]))
		domainsOpen := a.Have(
			"every atlas domain is open",
			"image(fst, M.atlas) ⊆ M.topology",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("u")
				domain := b.Assume()
				e, chartDomain := b.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
					"u is the domain of an atlas chart e",
					"∃e:prod(set(A), A → num → real). u = fst(e) ∧ e ∈ M.atlas",
					By(domain, set_basic.InImage))
				b.Show(
					"the domain of a chart is open",
					By(Normalized, chartDomain, atlas[1].At(e), ChartDomainOpen.At(dim, T, e)))
			}))
		onDomains := a.Have(
			"f is continuous on each atlas domain",
			"∀u:set(A). u ∈ image(fst, M.atlas) ⇒ continuous_map(subtopology(M.topology, u), real_topology, f)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("u")
				domain := b.Assume()
				e, chartDomain := b.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
					"u is the domain of an atlas chart e",
					"∃e:prod(set(A), A → num → real). u = fst(e) ∧ e ∈ M.atlas",
					By(domain, set_basic.InImage))
				given := b.Conjuncts(
					chartDomain,
					"u is the domain of e",
					"e is an atlas chart")
				chartMap := b.Have(
					"the chart map of e is continuous from its domain onto its image, a homeomorphism",
					"continuous_map(subtopology(M.topology, fst(e)), "+
						"    subtopology(euclidean_topology(M.dim), «chart image»(e)), "+
						"    snd(e))",
					By(given[1], atlas[1].At(e), ChartHomeomorphism, continuous.HomeomorphismContinuous))
				readInE := b.Have(
					"f read in e is continuous on the image, being smooth there",
					"continuous_map(subtopology(euclidean_topology(M.dim), «chart image»(e)), "+
						"    real_topology, "+
						"    f ∘ «chart inverse»(e))",
					By(
						given[1],
						smoothAtlas,
						AtlasMemberCompatible.At(M, e),
						ofF[2].At(e),
						vec_smooth.SmoothOnContinuous.At(
							dim,
							b.TermAs[Set[Fun[Nat, Real]]]("«chart image»(e)"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("f ∘ «chart inverse»(e)"))))
				composite := b.Have(
					"so is f read in e composed with the chart map",
					"continuous_map(subtopology(M.topology, fst(e)), real_topology, (f ∘ «chart inverse»(e)) ∘ snd(e))",
					By(chartMap, readInE, continuous.Compose))
				agree := b.Have(
					"on the domain of e that composite is f, the chart inverse undoing the chart",
					"∀x:A. x ∈ ⋃subtopology(M.topology, fst(e)) ⇒ ((f ∘ «chart inverse»(e)) ∘ snd(e))(x) = f(x)",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						point := c.Assume()
						domainOfE := c.TermAs[Set[A]]("fst(e)")
						inDomain := c.Have(
							"x is a point of the domain of e",
							"x ∈ fst(e)",
							BySets(point, topological_space.SubtopologySpace.At(T, domainOfE)))
						c.Show(
							"the chart inverse recovers x",
							Simp(Fwd(functions.ComposeApply)),
							By(
								Normalized,
								inDomain,
								given[1],
								atlas[1].At(e),
								ChartInjective.At(dim, T, e),
								functions.InverseOnLeft.At(domainOfE, c.TermAs[Fun[A, Fun[Nat, Real]]]("snd(e)"), x)))
					}))
				b.Show(
					"u is the domain of e, where f agrees with a continuous map",
					given[0].Rw(),
					By(composite, agree, continuous.Eq))
			}))
		a.Show(
			"continuity pastes along the open atlas domains, which cover the carrier",
			By(
				atlas[0],
				domainsOpen,
				covered,
				onDomains,
				continuous.OpenPasting.At(
					T,
					a.TermAs[Set[Set[Real]]]("real_topology"),
					a.TermAs[Set[Set[A]]]("image(fst, M.atlas)"),
					f)))
	}),
})}
