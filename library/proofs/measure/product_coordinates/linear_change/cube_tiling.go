package linear_change

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measurable_function"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_cardinality"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// LatticePointVector — an integer index vector of dimension n, read as a real
// sequence, is a vector of ℝⁿ: from the coordinate n on it takes the default 0,
// whose reading is 0.
var LatticePointVector = latticePointVectorThm{family.Add(registry.ProofEntry{
	Name: "LatticePointVector",
	Key:  "prop_157600e00d96955b",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀k:(num → int).",
		Hypotheses: []string{"k ∈ «lattice»"},
		Conclusion: "vec⟨n⟩(real_of_num(0), λj:num. real_of_int(k(j)))",
		Abbrev: Abbrev{
			{Name: "lattice", Text: "indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. 𝕌)"},
		},
	}, func(arg *Argument, n *Expr[Nat], k *Arrow[Nat, Int], index Fact) {
		arg.Do(Simp(Fwd(vec_space.VecDef)))
		i := arg.FixAs[Nat]("i")
		beyond := arg.Assume()
		arg.Show(
			"from the coordinate n on, k is 0 and so is its reading",
			By(
				beyond,
				index,
				nat_order.NotLessThan.At(i, n),
				At(
					indexed_functions.IndexedFunctionsInactive,
					arg.Term("{j:num | j < n}"),
					arg.Term("λj:num. int_of_num(0)"),
					arg.Term("λj:num. 𝕌⟨A:int⟩"),
					i,
					k),
				real_int.OfNumBridge.At(arg.TermAs[Nat]("0"))))
	}),
})}

// LatticeCountable — the integer index vectors of dimension n form a countable
// set: such a vector differs from the zero sequence at finitely many
// coordinates, below n, and the integers are countable, being the integer parts
// of the integral reals; such finite modifications of one sequence are
// countable.
var LatticeCountable = latticeCountableThm{family.Add(registry.ProofEntry{
	Name: "LatticeCountable",
	Key:  "prop_e5e6ca6bd761a160",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num.",
		Conclusion: "countable(«lattice»)",
		Abbrev: Abbrev{
			{Name: "lattice", Text: "indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. 𝕌)"},
			{Name: "modifications", Text: "{k:num → int | " +
				"    finite({i:num | k(i) ≠ int_of_num(0)}) ∧ " +
				"    (∀i:num. k(i) ≠ int_of_num(0) ⇒ i ∈ 𝕌⟨A:num⟩ ∧ k(i) ∈ 𝕌⟨A:int⟩)}"},
		},
	}, func(arg *Argument, n *Expr[Nat]) {
		lattice := arg.TermAs[Set[Fun[Nat, Int]]]("«lattice»")
		modifications := arg.TermAs[Set[Fun[Nat, Int]]]("«modifications»")
		inside := arg.Have(
			"every index vector is such a modification",
			"∀k:num → int. k ∈ «lattice» ⇒ k ∈ «modifications»",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Int]]("k")
				index := b.Assume()
				b.Show(
					"its support lies below n, so it is finite",
					BySets(
						b.Have(
							"k vanishes from the coordinate n on",
							"∀i:num. k(i) ≠ int_of_num(0) ⇒ i < n",
							By(index, indexed_functions.IndexedFunctionsInactive, nat_order.NotLessThan)),
						num_segment.FiniteBelowStrict.At(n),
						finite_set.FiniteSubset.At(
							b.TermAs[Set[Nat]]("{i:num | k(i) ≠ int_of_num(0)}"),
							b.TermAs[Set[Nat]]("{x:num | x < n}"))))
			}))
		rounding := arg.TermAs[Fun[Real, Int]]("λx:real. int_of_real(x)")
		integralReals := arg.TermAs[Set[Real]]("{x:real | integer(x)}")
		integers := arg.TermAs[Set[Int]]("𝕌⟨A:int⟩")
		rounded := arg.TermAs[Set[Int]]("image(λx:real. int_of_real(x), {x:real | integer(x)})")
		countableIntegers := arg.Have(
			"the integers are countable: each is the integer part of its reading, an integral real",
			"countable(𝕌⟨A:int⟩)",
			By(
				arg.Have(
					"every integer is the integer part of an integral real",
					"𝕌⟨A:int⟩ ⊆ image(λx:real. int_of_real(x), {x:real | integer(x)})",
					BySets(real_int.IntOfRealRetraction, real_int.RepresentativeIsInteger)),
				real_cardinality.CountableInteger,
				cardinal.CountableImage.At(rounding, integralReals),
				cardinal.CountableSubset.At(integers, rounded)))
		arg.Show(
			"a subset of a countable set is countable",
			By(
				inside,
				set_basic.SubsetDef.At(lattice, modifications),
				arg.Have(
					"the finite modifications of the zero sequence by integers are countable",
					"countable(«modifications»)",
					By(
						cardinal.NumCountable,
						countableIntegers,
						cardinal.CountableFiniteModifications.At(
							arg.TermAs[Set[Nat]]("𝕌⟨A:num⟩"),
							arg.TermAs[Fun[Nat, Int]]("λi:num. int_of_num(0)"),
							arg.TermAs[Fun2[Nat, Int, Bool]]("λi:num. 𝕌⟨A:int⟩")))),
				cardinal.CountableSubset.At(lattice, modifications)))
	}),
})}

// LatticeFloor — every point of ℝⁿ lies in the unit cell of an integer index
// vector: each coordinate below n lies in [u, u + 1) for an integer u, its
// integer part, and an index vector of dimension n picks one for each.
var LatticeFloor = latticeFloorThm{family.Add(registry.ProofEntry{
	Name: "LatticeFloor",
	Key:  "prop_53879a90bc600bf4",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀y:(num → real).",
		Hypotheses: []string{"vec⟨n⟩(real_of_num(0), y)"},
		Conclusion: "∃k:(num → int). k ∈ «lattice» ∧ y ∈ «cell»(k)",
		Abbrev: Abbrev{
			{Name: "lattice", Text: "indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. 𝕌)"},
			{Name: "cell", Text: "λc:num → int. " +
				"    euclidean_box⟨n⟩(λi:num. real_of_int(c(i)), λi:num. real_of_int(c(i)) + &1)"},
		},
	}, func(arg *Argument, n *Expr[Nat], y *Vec[Real, DimN], vector Fact) {
		floors := arg.Have(
			"each coordinate of y below n lies in [u, u + 1) for an integer u",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < n}"},
				Conclusion: "∃u:int. u ∈ 𝕌 ∧ (real_of_int(u) ≤ y(j) ∧ y(j) < real_of_int(u) + &1)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Assume()
				m, part := b.ObtainAs[Real](
					"y(j) has an integer part",
					"∃m:real. integer(m) ∧ m ≤ y(j) ∧ y(j) < m + &1",
					By(rational.IntegerPart.At(b.TermAs[Real]("y(j)"))))
				b.Take(b.Term("int_of_real(m)"))
				b.Show(
					"the integer part read back is m",
					By(Normalized, part, set_basic.InUniv, real_int.IntOfRealMembership.At(m)))
			}))
		k, chosen := arg.UnpackAs[Fun[Nat, Int]](
			GroupPremises(
				floors,
				At(
					indexed_functions.IndexedChoice,
					arg.Term("{j:num | j < n}"),
					arg.Term("λj:num. int_of_num(0)"),
					arg.Term("λj:num. 𝕌⟨A:int⟩"),
					arg.Term("λj:num. λu:int. real_of_int(u) ≤ y(j) ∧ y(j) < real_of_int(u) + &1"))),
			"k")
		arg.Take(k)
		arg.Show(
			"its cell holds y",
			BySets(
				chosen,
				vector,
				At(
					euclidean_topology.BoxDef,
					n,
					arg.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(k(i))"),
					arg.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(k(i)) + &1"))))
	}),
})}

// LatticeCellsDisjoint — the unit cells of two integer index vectors meet only
// when the vectors are equal: below n their readings are integers less than 1
// apart, and from n on both take the default 0.
var LatticeCellsDisjoint = latticeCellsDisjointThm{family.Add(registry.ProofEntry{
	Name: "LatticeCellsDisjoint",
	Key:  "prop_ee27ce25a7e32bfc",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀k p:(num → int). ∀y:(num → real).",
		Hypotheses: []string{
			"k ∈ «lattice»",
			"p ∈ «lattice»",
			"y ∈ «cell»(k)",
			"y ∈ «cell»(p)",
		},
		Conclusion: "k = p",
		Abbrev: Abbrev{
			{Name: "lattice", Text: "indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. 𝕌)"},
			{Name: "cell", Text: "λc:num → int. " +
				"    euclidean_box⟨n⟩(λi:num. real_of_int(c(i)), λi:num. real_of_int(c(i)) + &1)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		k, p *Arrow[Nat, Int],
		y *Expr[Fun[Nat, Real]],
		inK, inP, cellK, cellP Fact,
	) {
		nearK := arg.Conjuncts(
			arg.Unfolded(cellK, euclidean_topology.BoxDef),
			"y lies in ℝⁿ",
			"and in the unit cell at k")
		nearP := arg.Conjuncts(
			arg.Unfolded(cellP, euclidean_topology.BoxDef),
			"y lies in ℝⁿ",
			"and in the unit cell at p")
		arg.Show(
			"two index vectors agreeing below n are equal",
			By(
				inK,
				inP,
				arg.Have(
					"k(i) = p(i) below n",
					"∀i:num. i < n ⇒ k(i) = p(i)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						difference := b.TermAs[Real]("real_of_int(k(i)) - real_of_int(p(i))")
						equal := b.Have(
							"the readings, integers less than 1 apart, are equal",
							"real_of_int(k(i)) = real_of_int(p(i))",
							ByArith(
								below,
								nearK[1].At(i),
								nearP[1].At(i),
								b.Have(
									"their difference is an integer",
									"integer(real_of_int(k(i)) - real_of_int(p(i)))",
									By(
										Normalized,
										real_int.RepresentativeIsInteger.At(b.TermAs[Int]("int_sub(k(i), p(i))")),
										real_int.SubBridge.At(b.TermAs[Int]("k(i)"), b.TermAs[Int]("p(i)")))),
								real_int.IntegerAbsLessOne.At(difference)))
						b.Show(
							"the reading is one-to-one",
							By(equal, real_int.RepresentativeInjective.At(b.TermAs[Int]("k(i)"), b.TermAs[Int]("p(i)"))))
					})),
				At(
					indexed_functions.IndexedFunctionsExtensional,
					arg.Term("{j:num | j < n}"),
					arg.Term("λj:num. int_of_num(0)"),
					arg.Term("λj:num. 𝕌⟨A:int⟩"),
					k,
					p)))
	}),
})}

// ClosedCubeBorel — the closed unit cube [0, 1]ⁿ is a Borel set of ℝⁿ: it is
// closed, so it is the complement of an open set, and the Borel sets hold the
// open sets and are closed under complements.
var ClosedCubeBorel = closedCubeBorelThm{family.Add(registry.ProofEntry{
	Name: "ClosedCubeBorel",
	Key:  "prop_e1d20ba37e4c81f4",
	Build: family.Theorem("∀n:num. unit_cube(n) ∈ borel_sets(euclidean_topology(n))",
		func(arg *Argument, n *Expr[Nat]) {
			topology := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
			closed := arg.Conjuncts(
				arg.Have(
					"the cube is closed in ℝⁿ",
					"unit_cube(n) ⊆ ⋃euclidean_topology(n) ∧ "+
						"⋃euclidean_topology(n) ∖ unit_cube(n) ∈ euclidean_topology(n)",
					By(
						euclidean_topology.CubeClosed.At(n),
						topological_space.ClosedInDef.At(topology, arg.TermAs[Set[Fun[Nat, Real]]]("unit_cube(n)")))),
				"it lies in ℝⁿ",
				"and its complement is open")
			borel := arg.Conjuncts(
				borel_space.BorelSigmaAlgebra.At(topology),
				"the Borel sets form a σ-algebra on ℝⁿ",
				"and hold the open sets")
			complement := arg.Have(
				"so the complement of the cube is Borel",
				"⋃euclidean_topology(n) ∖ unit_cube(n) ∈ borel_sets(euclidean_topology(n))",
				BySets(closed[1], borel[1]))
			arg.Show(
				"the cube is the complement of its complement, and the Borel sets are closed under complements",
				By(
					borel[0],
					complement,
					sigma_algebra.SigmaAlgebraOnDef.At(
						arg.TermAs[Set[Fun[Nat, Real]]]("⋃euclidean_topology(n)"),
						arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")),
					arg.Have(
						"taking the complement twice inside ℝⁿ gives back the cube",
						"⋃euclidean_topology(n) ∖ (⋃euclidean_topology(n) ∖ unit_cube(n)) = unit_cube(n)",
						BySets(closed[0]))))
		}),
})}

// CubeFaceNull — the face of the closed unit cube where the coordinate j < n
// reaches 1 is a Borel null set: it lies in the box with side [1, 1 + d) at j
// and [0, 2) elsewhere, of volume d times a fixed product, for every d > 0.
var CubeFaceNull = cubeFaceNullThm{family.Add(registry.ProofEntry{
	Name: "CubeFaceNull",
	Key:  "prop_3cbce62a8bfdf738",
	Build: family.Theorem(Statement{
		Binders:    "∀n j:num.",
		Hypotheses: []string{"j < n"},
		Conclusion: "«face» ∈ borel_sets(euclidean_topology(n)) ∧ product_lebesgue(n, «face») = &0",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "face", Text: "unit_cube(n) ∩ {x:num → real | x ∈ «space» ∧ &1 ≤ x(j)}"},
			{Name: "others", Text: "real_product(delete({i:num | i < n}, j), λi:num. &2)"},
		},
	}, func(arg *Argument, n, j *Expr[Nat], below Fact) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
		lebesgue := arg.TermAs[Fun[Set[Fun[Nat, Real]], ExtendedNonnegReal]]("product_lebesgue(n)")
		indices := arg.TermAs[Set[Nat]]("{i:num | i < n}")
		rest := arg.TermAs[Set[Nat]]("delete({i:num | i < n}, j)")
		two := arg.TermAs[Fun[Nat, Real]]("λi:num. &2")
		volume := arg.TermAs[ExtendedNonnegReal]("product_lebesgue(n, «face»)")
		zero := arg.TermAs[ExtendedNonnegReal]("&0")
		measure := product_coordinates.ProductLebesgueMeasureOn.At(n)
		sigma := measure_space.MeasureSigmaAlgebra.At(space, borel, lebesgue)
		borelFace := arg.Have(
			"the face is the closed cube cut by the Borel half-space 1 ≤ x_j",
			"«face» ∈ borel_sets(euclidean_topology(n))",
			By(
				measure,
				sigma,
				At(ClosedCubeBorel, n),
				product_coordinates.CoordinateMeasurable.At(n, j),
				measurable_function.RealMeasurableAtLeast.At(
					space,
					borel,
					arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:num → real. x(j)"),
					arg.TermAs[Real]("&1")),
				sigma_algebra.SigmaFiniteOperations.At(space, borel)))
		thin := arg.Have(
			"the face lies in the box with side [1, 1 + d) at j and [0, 2) "+
				"elsewhere, whose volume is d times the product of the other sides",
			"∀d:real. &0 < d ⇒ product_lebesgue(n, «face») ≤ extended_of_real(d * «others»)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("d")
				positive := b.Assume()
				lower := b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = j, &1, &0)")
				upper := b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = j, &1 + d, &2)")
				sides := b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = j, &1 + d, &2) - COND(i = j, &1, &0)")
				offJ := b.Have(
					"off j every side has length 2",
					"∀i:num. i ∈ delete({i:num | i < n}, j) ⇒ COND(i = j, &1 + d, &2) - COND(i = j, &1, &0) = &2",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						in := c.Assume()
						c.Show(
							"i is not j",
							ByArith(in, set_basic.InDelete.At(indices, i, j)))
					}))
				b.Show(
					"the measure is monotone, and the box is measured by its sides",
					By(
						measure,
						borelFace,
						b.Have(
							"each lower side is below its upper side",
							"∀i:num. i < n ⇒ COND(i = j, &1, &0) ≤ COND(i = j, &1 + d, &2)",
							ByArith(positive)),
						b.Have(
							"the face lies in the box",
							"«face» ⊆ euclidean_box⟨n⟩(λi:num. COND(i = j, &1, &0), λi:num. COND(i = j, &1 + d, &2))",
							Unfold(euclidean_topology.UnitCubeDef),
							Unfold(euclidean_topology.BoxDef),
							BySets(b.Have(
								"a point of the face has x_j = 1 and its other coordinates in [0, 1]",
								Statement{
									Binders: "∀x:num → real. ∀i:num.",
									Hypotheses: []string{
										"∀k:num. k < n ⇒ &0 ≤ x(k) ∧ x(k) ≤ &1",
										"&1 ≤ x(j)",
										"i < n",
									},
									Conclusion: "COND(i = j, &1, &0) ≤ x(i) ∧ x(i) < COND(i = j, &1 + d, &2)",
								},
								Derive(func(c *Argument) {
									c.FixAs[Fun[Nat, Real]]("x")
									i := c.FixAs[Nat]("i")
									point := c.Conjuncts(
										c.Assume(),
										"its coordinates lie in [0, 1]",
										"its coordinate j is at least 1",
										"and i is a coordinate of ℝⁿ")
									c.Show(
										"read at the coordinates i and j",
										ByArith(point[0].At(i), point[0].At(j), point[1], point[2], below, positive))
								})))),
						b.Have(
							"the box has volume d times the product of the other sides",
							"real_product({i:num | i < n}, λi:num. COND(i = j, &1 + d, &2) - COND(i = j, &1, &0)) = "+
								"d * «others»",
							ByArith(
								below,
								num_segment.FiniteBelowStrict.At(n),
								real_product.Delete.At(indices, sides, j),
								b.Have(
									"the other sides are all 2",
									"real_product(delete({i:num | i < n}, j), "+
										"    λi:num. COND(i = j, &1 + d, &2) - COND(i = j, &1, &0)) = "+
										"«others»",
									By(offJ, real_product.Congruence.At(rest, sides, two))))),
						At(product_coordinates.BoxMeasure, n, lower, upper),
						measure_space.MeasureMono.At(
							space,
							borel,
							lebesgue,
							b.TermAs[Set[Fun[Nat, Real]]]("«face»"),
							b.TermAs[Set[Fun[Nat, Real]]](
								"euclidean_box⟨n⟩(λi:num. COND(i = j, &1, &0), λi:num. COND(i = j, &1 + d, &2))"))))
			}))
		nonneg := arg.Have(
			"the product of the other sides is not negative",
			"&0 ≤ «others»",
			By(real_product.Nonneg.At(rest, two)))
		small := arg.Have(
			"so the measure of the face is below every ε > 0",
			"∀e:real. &0 < e ⇒ product_lebesgue(n, «face») ≤ &0 + extended_of_real(e)",
			Derive(func(b *Argument) {
				e := b.FixAs[Real]("e")
				positive := b.Assume()
				d := b.TermAs[Real]("e / («others» + &1)")
				bound := b.TermAs[ExtendedNonnegReal]("extended_of_real(e)")
				b.Show(
					"take for d the quotient of ε by one more than the product of the other sides",
					By(
						thin.At(d),
						b.Have(
							"that d is positive, and d times the product of the other sides is at most ε",
							"&0 < e / («others» + &1) ∧ e / («others» + &1) * «others» ≤ e",
							ByArith(nonneg, positive)),
						extended_nonneg_real.OfRealMono.At(b.TermAs[Real]("e / («others» + &1) * «others»"), e),
						extended_nonneg_real.AddComm.At(zero, bound),
						extended_nonneg_real.AddZero.At(bound),
						extended_nonneg_real.LeTrans.At(
							volume,
							b.TermAs[ExtendedNonnegReal]("extended_of_real(e / («others» + &1) * «others»)"),
							bound)))
			}))
		arg.Show(
			"a measure below every ε > 0 is 0",
			By(
				small,
				borelFace,
				extended_nonneg_real.LeOfLeAddPositive.At(volume, zero),
				extended_nonneg_real.ZeroLe.At(volume),
				extended_nonneg_real.LeAntisym.At(volume, zero)))
	}),
})}

// CubeBoundaryNegligible — integrating over the closed unit cube [0, 1]ⁿ or over
// the half-open one [0, 1)ⁿ gives the same integral: the two cubes differ on
// the faces where a coordinate reaches 1, and each such face lies in boxes of
// arbitrarily small volume, so it is null and the two cut-down integrands
// agree almost everywhere.
var CubeBoundaryNegligible = cubeBoundaryNegligibleThm{family.Add(registry.ProofEntry{
	Name: "CubeBoundaryNegligible",
	Key:  "prop_b366954622834fc5",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀φ:((num → real) → complex).",
		Hypotheses: []string{
			"complex_integrable(«space», «borel», product_lebesgue(n), φ)",
		},
		Conclusion: "complex_measure_integral(«space», " +
			"    «borel», " +
			"    product_lebesgue(n), " +
			"    λx:num → real. COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), φ(x), complex_of_real(&0))) = " +
			"complex_measure_integral(«space», " +
			"    «borel», " +
			"    product_lebesgue(n), " +
			"    λx:num → real. COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) < &1), φ(x), complex_of_real(&0)))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "half", Text: "euclidean_box⟨n⟩(λi:num. &0, λi:num. &1)"},
			{Name: "faces", Text: "λj:num. unit_cube(n) ∩ {x:num → real | x ∈ «space» ∧ &1 ≤ x(j)}"},
			{Name: "closedCut", Text: "λx:num → real. COND(x ∈ unit_cube(n), φ(x), complex_of_real(&0))"},
			{Name: "halfCut", Text: "λx:num → real. COND(x ∈ «half», φ(x), complex_of_real(&0))"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		φ *Arrow[Fun[Nat, Real], Complex],
		integrable Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgue := arg.TermAs[Fun[Set[Fun[Nat, Real]], ExtendedNonnegReal]]("product_lebesgue(n)")
		cube := arg.TermAs[Set[Fun[Nat, Real]]]("unit_cube(n)")
		half := arg.TermAs[Set[Fun[Nat, Real]]]("«half»")
		closedCut := arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«closedCut»")
		halfCut := arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«halfCut»")
		measure := product_coordinates.ProductLebesgueMeasureOn.At(n)
		cuts := arg.Conjuncts(
			arg.Have(
				"φ cut down to either cube is integrable: both cubes are Borel",
				"complex_integrable(«space», «borel», product_lebesgue(n), «closedCut») ∧ "+
					"complex_integrable(«space», «borel», product_lebesgue(n), «halfCut»)",
				By(
					measure,
					integrable,
					measure_space.MeasureSigmaAlgebra.At(space, borel, lebesgue),
					At(ClosedCubeBorel, n),
					arg.Have(
						"the half-open cube is a box",
						"«half» ∈ «borel»",
						By(At(product_coordinates.BoxMeasure,
							n,
							arg.TermAs[Fun[Nat, Real]]("λi:num. &0"),
							arg.TermAs[Fun[Nat, Real]]("λi:num. &1")))),
					complex_measure_integral.ComplexIntegrableOnEvent.At(space, borel, lebesgue, cube, φ),
					complex_measure_integral.ComplexIntegrableOnEvent.At(space, borel, lebesgue, half, φ))),
			"φ on the closed cube is integrable",
			"and so is φ on the half-open cube")
		avoided := arg.Have(
			"almost every point of ℝⁿ lies on no face",
			"∀j:num. measure_ae(«space», «borel», product_lebesgue(n), λx:num → real. j < n ⇒ x ∉ «faces»(j))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				off := b.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. j < n ⇒ x ∉ «faces»(j)")
				b.Cases(b.Term("j < n"))
				b.When(
					"the face at a coordinate j < n is null",
					func(c *Argument, coordinate Fact) {
						face := c.TermAs[Set[Fun[Nat, Real]]]("«faces»(j)")
						c.Show(
							"almost every point lies off a null set",
							By(
								coordinate,
								At(CubeFaceNull, n, j),
								measure_space.AEOffNullSet.At(space, borel, lebesgue, face),
								measure_space.AEMono.At(
									space,
									borel,
									lebesgue,
									c.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. x ∉ «faces»(j)"),
									off)))
					})
				b.Otherwise(
					"past the dimension there is no face to avoid",
					func(c *Argument, beyond Fact) {
						c.Show(
							"the claim holds everywhere",
							By(beyond, measure, measure_space.AEOfEverywhere.At(space, borel, lebesgue, off)))
					})
			}))
		agree := arg.Have(
			"off the faces the two cut-down integrands agree",
			"∀x:num → real. x ∈ «space» ∧ (∀j:num. j < n ⇒ x ∉ «faces»(j)) ⇒ «closedCut»(x) = «halfCut»(x)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				point := b.Conjuncts(
					b.Assume(),
					"x lies in ℝⁿ",
					"and on no face")
				b.Show(
					"x lies in the closed cube exactly when it lies in the half-open one",
					By(b.Have(
						"a point of ℝⁿ on no face lies in the closed cube exactly when it lies in the half-open one",
						"x ∈ unit_cube(n) ⇔ x ∈ «half»",
						Unfold(euclidean_topology.UnitCubeDef),
						Unfold(euclidean_topology.BoxDef),
						BySets(
							b.Have(
								"in the closed cube, a point on no face has every coordinate below 1",
								"x ∈ unit_cube(n) ⇒ (∀j:num. j < n ⇒ x(j) < &1)",
								BySets(point[0], point[1], real_order_ring.NotLessEq)),
							real_order_ring.LessEqOfLessThan))))
			}))
		sameIntegral := arg.Have(
			"so the two cut-down integrands agree almost everywhere, and have one integral",
			"complex_measure_integral(«space», «borel», product_lebesgue(n), «closedCut») = "+
				"complex_measure_integral(«space», «borel», product_lebesgue(n), «halfCut»)",
			By(
				cuts[0],
				cuts[1],
				measure,
				arg.Have(
					"the faces are avoided at once almost everywhere, so the two agree almost everywhere",
					"measure_ae_eq(«space», «borel», product_lebesgue(n), «closedCut», «halfCut»)",
					By(
						agree,
						avoided,
						measure,
						measure_space.AECountable.At(
							space,
							borel,
							lebesgue,
							arg.TermAs[Fun2[Nat, Fun[Nat, Real], Bool]](
								"λj:num. λx:num → real. j < n ⇒ x ∉ «faces»(j)")),
						measure_space.AEMono.At(
							space,
							borel,
							lebesgue,
							arg.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. ∀j:num. j < n ⇒ x ∉ «faces»(j)"),
							arg.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. «closedCut»(x) = «halfCut»(x)")),
						measure_space.AEEqualDef.At(space, borel, lebesgue, closedCut, halfCut))),
				complex_measure_integral.ComplexIntegrableDef.At(space, borel, lebesgue, closedCut),
				complex_measure_integral.ComplexIntegrableDef.At(space, borel, lebesgue, halfCut),
				complex_measure_integral.ComplexIntegralAE.At(space, borel, lebesgue, closedCut, halfCut)))
		arg.Show(
			"on ℝⁿ the cut-down integrands are the two integrands of the claim",
			By(
				sameIntegral,
				cuts[0],
				cuts[1],
				measure,
				arg.Have(
					"on ℝⁿ, membership in a cube is its coordinate condition",
					Statement{
						Binders:    "∀x:num → real.",
						Hypotheses: []string{"x ∈ «space»"},
						Conclusion: "«closedCut»(x) = " +
							"COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), φ(x), complex_of_real(&0)) ∧ " +
							"«halfCut»(x) = COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) < &1), φ(x), complex_of_real(&0))",
					},
					Unfold(euclidean_topology.UnitCubeDef),
					Unfold(euclidean_topology.BoxDef),
					BySets()),
				complex_measure_integral.ComplexIntegrableEqOn.At(
					space,
					borel,
					lebesgue,
					closedCut,
					arg.TermAs[Fun[Fun[Nat, Real], Complex]](
						"λx:num → real. COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), φ(x), complex_of_real(&0))")),
				complex_measure_integral.ComplexIntegrableEqOn.At(
					space,
					borel,
					lebesgue,
					halfCut,
					arg.TermAs[Fun[Fun[Nat, Real], Complex]](
						"λx:num → real. COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) < &1), φ(x), complex_of_real(&0))"))))
	}),
})}

// HalfOpenCubeTranslatesTile — the translates of the half-open unit cube
// [0, 1)ⁿ by the integer vectors tile ℝⁿ for integrals: for h integrable on ℝⁿ,
// the integrals of h over the cells k + [0, 1)ⁿ, each moved back to the unit
// cube, sum over the integer index vectors k of dimension n to the integral of
// h. Cut h down to the cells: a point of ℝⁿ lies in exactly one cell, so the
// pieces are dominated by |h| and sum to h, their integrals sum to the integral
// of h, and each piece moved back by its index vector is h on the shifted
// half-open cube.
var HalfOpenCubeTranslatesTile = halfOpenCubeTranslatesTileThm{family.Add(registry.ProofEntry{
	Name: "HalfOpenCubeTranslatesTile",
	Key:  "prop_2e646fd6dd01501a",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀h:((num → real) → complex).",
		Hypotheses: []string{
			"complex_integrable(«space», «borel», product_lebesgue(n), h)",
		},
		Conclusion: "unordered_complex_sums(«lattice», " +
			"    λk:num → int. " +
			"        complex_measure_integral(«space», " +
			"            «borel», " +
			"            product_lebesgue(n), " +
			"            λx:num → real. " +
			"                COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) < &1), " +
			"                    h(vec_add(real_add, x, λj:num. real_of_int(k(j)))), " +
			"                    complex_of_real(&0))), " +
			"    complex_measure_integral(«space», «borel», product_lebesgue(n), h))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "lattice", Text: "indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. 𝕌)"},
			{Name: "cell", Text: "λc:num → int. " +
				"    euclidean_box⟨n⟩(λi:num. real_of_int(c(i)), λi:num. real_of_int(c(i)) + &1)"},
			{Name: "pieces", Text: "λc:num → int. λz:num → real. " +
				"    COND(z ∈ «cell»(c), h(z), complex_of_real(&0))"},
			{Name: "sum", Text: "λx:num → real. " +
				"    unordered_complex_sum(«lattice», λk:num → int. «pieces»(k, x))"},
			{Name: "shifted", Text: "λk:num → int. λx:num → real. " +
				"    COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) < &1), " +
				"        h(vec_add(real_add, x, λj:num. real_of_int(k(j)))), " +
				"        complex_of_real(&0))"},
		},
	}, func(arg *Argument, n *Expr[Nat], h *Arrow[Fun[Nat, Real], Complex], integrable Fact) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgue := arg.TermAs[Fun[Set[Fun[Nat, Real]], ExtendedNonnegReal]]("product_lebesgue(n)")
		lattice := arg.TermAs[Set[Fun[Nat, Int]]]("«lattice»")
		pieces := arg.TermAs[Fun2[Fun[Nat, Int], Fun[Nat, Real], Complex]]("«pieces»")
		measure := product_coordinates.ProductLebesgueMeasureOn.At(n)
		integrablePieces := arg.Have(
			"h cut down to a cell is integrable: the cell is a box, hence Borel",
			"∀k:num → int. complex_integrable(«space», «borel», product_lebesgue(n), «pieces»(k))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Int]]("k")
				b.Show(
					"the cut-down of an integrable function to a Borel set is integrable",
					By(
						measure,
						integrable,
						measure_space.MeasureSigmaAlgebra.At(space, borel, lebesgue),
						b.Have(
							"the cell of k is the box with sides [k(i), k(i) + 1)",
							"«cell»(k) ∈ «borel»",
							ByArith(At(product_coordinates.BoxMeasure,
								n,
								b.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(k(i))"),
								b.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(k(i)) + &1")))),
						complex_measure_integral.ComplexIntegrableOnEvent.At(
							space,
							borel,
							lebesgue,
							b.TermAs[Set[Fun[Nat, Real]]]("«cell»(k)"),
							h)))
			}))
		oneCell := arg.Have(
			"a point x of ℝⁿ lies in the cell of one index vector p, and only the piece at p is nonzero at x",
			Statement{
				Binders:    "∀x:num → real.",
				Hypotheses: []string{"x ∈ «space»"},
				Conclusion: "∃p:num → int. " +
					"    p ∈ «lattice» ∧ " +
					"    (∀k:num → int. k ∈ «lattice» ⇒ «pieces»(k, x) = COND(k = p, h(x), complex_of_real(&0)))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				inSpace := b.Assume()
				p, located := b.UnpackAs[Fun[Nat, Int]](GroupPremises(inSpace, At(LatticeFloor, n, x)), "p")
				cellP := b.Conjuncts(
					located,
					"p is an index vector",
					"and x lies in its cell")
				b.Take(p)
				b.Show(
					"the piece at k is h(x) exactly when k = p",
					By(
						cellP[0],
						b.Have(
							"among the index vectors, x lies in the cell of k exactly when k = p",
							"∀k:num → int. k ∈ «lattice» ⇒ «pieces»(k, x) = COND(k = p, h(x), complex_of_real(&0))",
							Derive(func(c *Argument) {
								k := c.FixAs[Fun[Nat, Int]]("k")
								inLattice := c.Assume()
								c.Cases(c.Term("x ∈ «cell»(k)"))
								c.When(
									"x lies in the cell of k, so k is p, the cells being disjoint, and the piece is h(x)",
									func(d *Argument, inCell Fact) {
										d.Show(
											"both sides are h(x)",
											By(inCell, inLattice, cellP[0], cellP[1], LatticeCellsDisjoint.At(n, k, p, x)))
									})
								c.Otherwise(
									"x lies outside the cell of k, so k is not p, and the piece is 0",
									func(d *Argument, outside Fact) {
										d.Show(
											"both sides are 0",
											By(outside, cellP[1]))
									})
							}))))
			}))
		bound := arg.Have(
			"so at a point of ℝⁿ the moduli of finitely many pieces add up to at most |h|",
			Statement{
				Binders:    "∀F:set(num → int). ∀x:num → real.",
				Hypotheses: []string{"finite(F)", "F ⊆ «lattice»", "x ∈ «space»"},
				Conclusion: "Σ_{k∈F} |«pieces»(k, x)| ≤ |h(x)|",
			},
			Derive(func(b *Argument) {
				F := b.FixAs[Set[Fun[Nat, Int]]]("F")
				x := b.FixAs[Fun[Nat, Real]]("x")
				facts := b.Conjuncts(
					b.Assume(),
					"F is finite",
					"F lies among the index vectors",
					"x lies in ℝⁿ")
				p, at := b.UnpackAs[Fun[Nat, Int]](GroupPremises(facts[2], oneCell.At(x)), "p")
				parts := b.Conjuncts(
					at,
					"p is an index vector",
					"and only the piece at p is nonzero at x")
				hx := b.TermAs[Real]("|h(x)|")
				moduli := b.Have(
					"the moduli of the pieces at x are |h(x)| at p and 0 elsewhere",
					"∀k:num → int. k ∈ F ⇒ |«pieces»(k, x)| = COND(k = p, |h(x)|, &0)",
					Derive(func(c *Argument) {
						k := c.FixAs[Fun[Nat, Int]]("k")
						inF := c.Assume()
						c.Show(
							"the modulus of 0 is 0",
							By(
								c.Have(
									"k is an index vector",
									"k ∈ «lattice»",
									BySets(inF, facts[1])),
								parts[1].At(k),
								complex_abs.AbsOfReal.At(c.TermAs[Real]("&0")),
								real_sgn_abs.AbsOfZero))
					}))
				b.Show(
					"their sum over F is |h(x)| when p lies in F, and 0 otherwise",
					ByArith(
						moduli,
						real_sum.Congruence.At(
							F,
							b.TermAs[Fun[Fun[Nat, Int], Real]]("λk:num → int. |«pieces»(k, x)|"),
							b.TermAs[Fun[Fun[Nat, Int], Real]]("λk:num → int. COND(k = p, |h(x)|, &0)")),
						real_sum.Delta.At(hx, F, p),
						complex_abs.AbsNonneg.At(h.Apply(x))))
			}))
		series := arg.Conjuncts(
			arg.Have(
				"the pieces are dominated by the integrable |h|, "+
					"so their integrals sum to the integral of their sum",
				"complex_integrable(«space», «borel», product_lebesgue(n), «sum») ∧ "+
					"unordered_complex_sums(«lattice», "+
					"    λk:num → int. complex_measure_integral(«space», «borel», product_lebesgue(n), «pieces»(k)), "+
					"    complex_measure_integral(«space», «borel», product_lebesgue(n), «sum»))",
				By(
					measure,
					integrable,
					integrablePieces,
					bound,
					At(LatticeCountable, n),
					complex_measure_integral.ComplexIntegrableDef.At(space, borel, lebesgue, h),
					complex_measure_integral.UnorderedSumIntegral.At(
						space,
						borel,
						lebesgue,
						lattice,
						pieces,
						arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:num → real. |h(x)|")))),
			"the sum of the pieces is integrable",
			"and the integrals of the pieces sum to its integral")
		sumIsH := arg.Have(
			"at each point of ℝⁿ the pieces sum to h",
			"∀x:num → real. x ∈ «space» ⇒ «sum»(x) = h(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				inSpace := b.Assume()
				p, at := b.UnpackAs[Fun[Nat, Int]](GroupPremises(inSpace, oneCell.At(x)), "p")
				parts := b.Conjuncts(
					at,
					"p is an index vector",
					"and only the piece at p is nonzero at x")
				family := b.TermAs[Fun[Fun[Nat, Int], Complex]]("λk:num → int. «pieces»(k, x)")
				b.Show(
					"only the piece at p, which is h(x), is nonzero",
					By(
						b.Have(
							"so the pieces at x sum to h(x)",
							"unordered_complex_sums(«lattice», λk:num → int. «pieces»(k, x), h(x))",
							By(
								parts[0],
								b.Have(
									"off p the pieces vanish, and at p the piece is h(x)",
									"(∀k:num → int. k ∈ «lattice» ∧ k ≠ p ⇒ «pieces»(k, x) = complex_of_real(&0)) ∧ "+
										"«pieces»(p, x) = h(x)",
									By(parts[0], parts[1])),
								At(unordered_sum.SumsSingle, lattice, family, p))),
						At(unordered_sum.SumIsLimit, lattice, family, h.Apply(x))))
			}))
		translated := arg.Have(
			"each piece, moved back by its index vector, is h on the shifted half-open unit cube",
			Statement{
				Binders:    "∀k:num → int.",
				Hypotheses: []string{"k ∈ «lattice»"},
				Conclusion: "complex_measure_integral(«space», «borel», product_lebesgue(n), «pieces»(k)) = " +
					"complex_measure_integral(«space», «borel», product_lebesgue(n), «shifted»(k))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Fun[Nat, Int]]("k")
				inLattice := b.Assume()
				m := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
				point := b.Have(
					"k read as a real sequence lies in ℝⁿ",
					"vec⟨n⟩(real_of_num(0), λj:num. real_of_int(k(j)))",
					By(inLattice, LatticePointVector.At(n, k)))
				moved := b.Have(
					"x + k lies in the cell of k exactly when x lies in [0, 1)ⁿ",
					Statement{
						Binders:    "∀x:num → real.",
						Hypotheses: []string{"x ∈ «space»"},
						Conclusion: "«pieces»(k, vec_add(real_add, x, λj:num. real_of_int(k(j)))) = «shifted»(k, x)",
					},
					Derive(func(c *Argument) {
						x := c.VecFixAs[Real, DimN]("x")
						inSpace := c.Assume()
						c.Show(
							"compare the coordinates of x + k with those of k",
							BySets(
								At(
									euclidean_topology.BoxDef,
									n,
									c.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(k(i))"),
									c.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(k(i)) + &1")),
								c.Have(
									"x + k lies in ℝⁿ",
									"vec⟨n⟩(real_of_num(0), vec_add(real_add, x, λj:num. real_of_int(k(j))))",
									BySets(inSpace, point, At(vec_space.VecAdd.Read(real_ring.CommRing).AsFact(), n, x, m))),
								c.Have(
									"the coordinate i of x + k lies in [k(i), k(i) + 1) exactly when x(i) lies in [0, 1)",
									"∀i:num. "+
										"    (real_of_int(k(i)) ≤ vec_add(real_add, x, λj:num. real_of_int(k(j)), i) ∧ "+
										"        vec_add(real_add, x, λj:num. real_of_int(k(j)), i) < real_of_int(k(i)) + &1) ⇔ "+
										"    (&0 ≤ x(i) ∧ x(i) < &1)",
									Derive(func(d *Argument) {
										i := d.FixAs[Nat]("i")
										d.Show(
											"the coordinate i of x + k is x(i) + k(i)",
											ByArith(vec_space.VecAddDef.At(d.TermAs[Op[Real]]("real_add"), x, m, i)))
									}))))
					}))
				b.Show(
					"translation by k preserves the integral",
					By(
						measure,
						moved,
						integrablePieces.At(k),
						point,
						At(ComplexTranslate, n, m, b.TermAs[Fun[Fun[Nat, Real], Complex]]("«pieces»(k)")),
						complex_measure_integral.ComplexIntegrableEqOn.At(
							space,
							borel,
							lebesgue,
							b.TermAs[Fun[Fun[Nat, Real], Complex]](
								"λx:num → real. «pieces»(k, vec_add(real_add, x, λj:num. real_of_int(k(j))))"),
							b.TermAs[Fun[Fun[Nat, Real], Complex]]("«shifted»(k)"))))
			}))
		arg.Show(
			"so the integrals over the shifted cubes sum to the integral of h",
			By(
				series[1],
				translated,
				arg.Have(
					"the sum of the pieces is h on ℝⁿ, so it has the integral of h",
					"complex_measure_integral(«space», «borel», product_lebesgue(n), h) = "+
						"complex_measure_integral(«space», «borel», product_lebesgue(n), «sum»)",
					By(
						series[0],
						sumIsH,
						measure,
						complex_measure_integral.ComplexIntegrableEqOn.At(
							space,
							borel,
							lebesgue,
							arg.TermAs[Fun[Fun[Nat, Real], Complex]]("«sum»"),
							h))),
				At(
					unordered_sum.SumsEqOn,
					lattice,
					arg.TermAs[Fun[Fun[Nat, Int], Complex]](
						"λk:num → int. complex_measure_integral(«space», «borel», product_lebesgue(n), «pieces»(k))"),
					arg.TermAs[Fun[Fun[Nat, Int], Complex]](
						"λk:num → int. complex_measure_integral(«space», «borel», product_lebesgue(n), «shifted»(k))"),
					arg.TermAs[Complex]("complex_measure_integral(«space», «borel», product_lebesgue(n), h)"))))
	}),
})}

// CubeTranslatesTile — the translates of the closed unit cube [0, 1]ⁿ by the
// integer vectors tile ℝⁿ for integrals: for h integrable on ℝⁿ, the integrals
// of h over the cubes k + [0, 1]ⁿ, each moved back to the unit cube, sum over
// the integer index vectors k of dimension n to the integral of h. The half-open cubes tile ℝⁿ exactly, and
// for each translate of h the closed cube adds only a null boundary.
var CubeTranslatesTile = cubeTranslatesTileThm{family.Add(registry.ProofEntry{
	Name: "CubeTranslatesTile",
	Key:  "prop_a99843326ac809c1",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀h:((num → real) → complex).",
		Hypotheses: []string{
			"complex_integrable(«space», «borel», product_lebesgue(n), h)",
		},
		Conclusion: "unordered_complex_sums(«lattice», " +
			"    λk:num → int. " +
			"        complex_measure_integral(«space», " +
			"            «borel», " +
			"            product_lebesgue(n), " +
			"            λx:num → real. " +
			"                COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), " +
			"                    h(vec_add(real_add, x, λj:num. real_of_int(k(j)))), " +
			"                    complex_of_real(&0))), " +
			"    complex_measure_integral(«space», «borel», product_lebesgue(n), h))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "lattice", Text: "indexed_functions({j:num | j < n}, λj:num. int_of_num(0), λj:num. 𝕌)"},
			{Name: "halfOpen", Text: "λk:num → int. λx:num → real. " +
				"    COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) < &1), " +
				"        h(vec_add(real_add, x, λj:num. real_of_int(k(j)))), " +
				"        complex_of_real(&0))"},
			{Name: "closed", Text: "λk:num → int. λx:num → real. " +
				"    COND((∀j:num. j < n ⇒ &0 ≤ x(j) ∧ x(j) ≤ &1), " +
				"        h(vec_add(real_add, x, λj:num. real_of_int(k(j)))), " +
				"        complex_of_real(&0))"},
		},
	}, func(arg *Argument, n *Expr[Nat], h *Arrow[Fun[Nat, Real], Complex], integrable Fact) {
		halfOpen := arg.TermAs[Fun[Fun[Nat, Int], Complex]](
			"λk:num → int. complex_measure_integral(«space», «borel», product_lebesgue(n), «halfOpen»(k))")
		closed := arg.TermAs[Fun[Fun[Nat, Int], Complex]](
			"λk:num → int. complex_measure_integral(«space», «borel», product_lebesgue(n), «closed»(k))")
		boundary := arg.Have(
			"for an index vector k, the half-open and the closed unit cube give h(· + k) one integral",
			Statement{
				Binders:    "∀k:num → int.",
				Hypotheses: []string{"k ∈ «lattice»"},
				Conclusion: "complex_measure_integral(«space», «borel», product_lebesgue(n), «halfOpen»(k)) = " +
					"complex_measure_integral(«space», «borel», product_lebesgue(n), «closed»(k))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Fun[Nat, Int]]("k")
				index := b.Assume()
				m := b.TermAs[Fun[Nat, Real]]("λj:num. real_of_int(k(j))")
				b.Show(
					"h translated by k is integrable, and the boundary of the cube is negligible for it",
					By(
						integrable,
						LatticePointVector.At(n, k),
						index,
						At(ComplexTranslate, n, m, h),
						At(
							CubeBoundaryNegligible,
							n,
							b.TermAs[Fun[Fun[Nat, Real], Complex]](
								"λx:num → real. h(vec_add(real_add, x, λj:num. real_of_int(k(j))))"))))
			}))
		arg.Show(
			"the half-open translates tile ℝⁿ, and each closed one has the same integral",
			By(
				integrable,
				boundary,
				At(HalfOpenCubeTranslatesTile, n, h),
				At(
					unordered_sum.SumsEqOn,
					arg.TermAs[Set[Fun[Nat, Int]]]("«lattice»"),
					halfOpen,
					closed,
					arg.TermAs[Complex]("complex_measure_integral(«space», «borel», product_lebesgue(n), h)"))))
	}),
})}

// ClosedUnitCubeMeasure — the closed unit cube [0, 1]ⁿ has measure 1: it is
// the half-open cube [0, 1)ⁿ, a box of measure 1, together with the points on
// its upper faces, and almost every point of ℝⁿ lies on no face.
var ClosedUnitCubeMeasure = closedUnitCubeMeasureThm{family.Add(registry.ProofEntry{
	Name: "ClosedUnitCubeMeasure",
	Key:  "prop_e8bf6dffdaf3dbae",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num.",
		Conclusion: "product_lebesgue(n, unit_cube(n)) = extended_of_real(&1)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(&0, x)}"},
			{Name: "half", Text: "euclidean_box⟨n⟩(λi:num. &0, λi:num. &1)"},
			{Name: "faces", Text: "λj:num. unit_cube(n) ∩ {x:num → real | x ∈ «space» ∧ &1 ≤ x(j)}"},
		},
	}, func(arg *Argument, n *Expr[Nat]) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
		lebesgue := arg.TermAs[Fun[Set[Fun[Nat, Real]], ExtendedNonnegReal]]("product_lebesgue(n)")
		cube := arg.TermAs[Set[Fun[Nat, Real]]]("unit_cube(n)")
		half := arg.TermAs[Set[Fun[Nat, Real]]]("«half»")
		measure := product_coordinates.ProductLebesgueMeasureOn.At(n)
		sigma := measure_space.MeasureSigmaAlgebra.At(space, borel, lebesgue)
		halfBox := arg.Have(
			"the half-open cube is a Borel box with sides 1",
			"«half» ∈ borel_sets(euclidean_topology(n)) ∧ product_lebesgue(n, «half») = extended_of_real(&1)",
			By(
				At(product_coordinates.BoxMeasure,
					n, arg.TermAs[Fun[Nat, Real]]("λi:num. &0"), arg.TermAs[Fun[Nat, Real]]("λi:num. &1")),
				real_product.EqOne.At(
					arg.TermAs[Set[Nat]]("{i:num | i < n}"), arg.TermAs[Fun[Nat, Real]]("λi:num. &1 - &0"))))
		avoided := arg.Have(
			"almost every point of ℝⁿ lies on no face",
			"∀j:num. "+
				"    measure_ae(«space», "+
				"        borel_sets(euclidean_topology(n)), "+
				"        product_lebesgue(n), "+
				"        λx:num → real. j < n ⇒ x ∉ «faces»(j))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				off := b.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. j < n ⇒ x ∉ «faces»(j)")
				b.Cases(b.Term("j < n"))
				b.When(
					"the face at a coordinate j < n is null",
					func(c *Argument, coordinate Fact) {
						face := c.TermAs[Set[Fun[Nat, Real]]]("«faces»(j)")
						c.Show(
							"almost every point lies off a null set",
							By(
								coordinate,
								At(CubeFaceNull, n, j),
								measure_space.AEOffNullSet.At(space, borel, lebesgue, face),
								measure_space.AEMono.At(
									space,
									borel,
									lebesgue,
									c.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. x ∉ «faces»(j)"),
									off)))
					})
				b.Otherwise(
					"past the dimension there is no face to avoid",
					func(c *Argument, beyond Fact) {
						c.Show(
							"the claim holds everywhere",
							By(beyond, measure, measure_space.AEOfEverywhere.At(space, borel, lebesgue, off)))
					})
			}))
		offFaces := arg.Have(
			"so almost every point lies on none of them",
			"measure_ae(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λx:num → real. ∀j:num. j < n ⇒ x ∉ «faces»(j))",
			By(
				avoided,
				measure,
				measure_space.AECountable.At(
					space,
					borel,
					lebesgue,
					arg.TermAs[Fun2[Nat, Fun[Nat, Real], Bool]]("λj:num. λx:num → real. j < n ⇒ x ∉ «faces»(j)"))))
		onFaces := arg.Have(
			"the points of ℝⁿ on some face form a null set",
			"measure_null(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    {x:num → real | x ∈ «space» ∧ ¬(∀j:num. j < n ⇒ x ∉ «faces»(j))})",
			By(
				offFaces,
				measure_space.AlmostEverywhereDef.At(
					space,
					borel,
					lebesgue,
					arg.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. ∀j:num. j < n ⇒ x ∉ «faces»(j)"))))
		N, null := arg.ObtainAs[Set[Fun[Nat, Real]]](
			"so they lie in a Borel set N of measure 0",
			"∃N:set(num → real). "+
				"    N ∈ borel_sets(euclidean_topology(n)) ∧ "+
				"    product_lebesgue(n, N) = &0 ∧ "+
				"    {x:num → real | x ∈ «space» ∧ ¬(∀j:num. j < n ⇒ x ∉ «faces»(j))} ⊆ N",
			By(
				onFaces,
				measure_space.NullSetDef.At(
					space,
					borel,
					lebesgue,
					arg.TermAs[Set[Fun[Nat, Real]]](
						"{x:num → real | x ∈ «space» ∧ ¬(∀j:num. j < n ⇒ x ∉ «faces»(j))}"))),
			Named("N"))
		nullParts := arg.Conjuncts(
			null,
			"N is Borel",
			"of measure 0",
			"and holds every point of ℝⁿ on a face")
		rim := arg.Have(
			"a point of the closed cube outside the half-open one has a coordinate 1, so lies on a face",
			"unit_cube(n) ∖ «half» ⊆ N",
			Unfold(euclidean_topology.UnitCubeDef),
			Unfold(euclidean_topology.BoxDef),
			BySets(nullParts[2], real_order_ring.NotLessThan))
		rimBorel := arg.Have(
			"the rim is Borel",
			"unit_cube(n) ∖ «half» ∈ borel_sets(euclidean_topology(n))",
			By(
				measure,
				sigma,
				halfBox,
				At(ClosedCubeBorel, n),
				sigma_algebra.SigmaFiniteOperations.At(space, borel)))
		rimNull := arg.Have(
			"inside N, the rim has measure 0",
			"product_lebesgue(n, unit_cube(n) ∖ «half») = &0",
			By(
				measure,
				rim,
				rimBorel,
				nullParts[0],
				nullParts[1],
				measure_space.MeasureAddDiff.At(
					space, borel, lebesgue, arg.TermAs[Set[Fun[Nat, Real]]]("unit_cube(n) ∖ «half»"), N),
				extended_nonneg_real.AddEqZero))
		arg.Show(
			"the closed cube is the half-open cube and its null rim",
			By(
				measure,
				halfBox,
				rimNull,
				At(ClosedCubeBorel, n),
				arg.Have(
					"the half-open cube lies in the closed one",
					"«half» ⊆ unit_cube(n)",
					Unfold(euclidean_topology.UnitCubeDef),
					Unfold(euclidean_topology.BoxDef),
					BySets(real_order_ring.LessEqOfLessThan)),
				measure_space.MeasureAddDiff.At(space, borel, lebesgue, half, cube),
				extended_nonneg_real.AddZero))
	}),
})}
