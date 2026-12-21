package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// BoxMeasureUnique — two box-volume measures on ℝⁿ agree on every Borel set.
// The boxes form a π-system generating the Borel sets (BorelBoxes), on which
// the two measures agree, a box whose upper corner is not above its lower one
// being the box cut there to empty sides; the cubes [−k, k)ⁿ have finite
// measure, increase with k and exhaust ℝⁿ (CubesExhaust).
var BoxMeasureUnique = boxMeasureUniqueThm{family.Add(registry.ProofEntry{
	Name:    "BoxMeasureUnique",
	Key:     "prop_ff851a2711d592ed",
	Reading: "Two box-volume measures agree on the Borel sets.",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀m μ:(set(num → real) → extended_nonneg_real). ∀E:set(num → real).",
		Hypotheses: []string{
			"box_volume_measure(n, m)",
			"box_volume_measure(n, μ)",
			"E ∈ borel_sets(euclidean_topology(n))",
		},
		Conclusion: "m(E) = μ(E)",
		Abbrev: Abbrev{
			{Name: "boxes", Text: "λn:num. " +
				"    {s:set(num → real) | ∃a b:(num → real). s = euclidean_box⟨n⟩(a, b)}"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		m *Arrow[Set[Fun[Nat, Real]], ExtendedNonnegReal],
		μ *Arrow[Set[Fun[Nat, Real]], ExtendedNonnegReal],
		E *Expr[Set[Fun[Nat, Real]]],
		first, second, borel Fact,
	) {
		mBoxes := arg.Conjuncts(
			arg.Unfolded(first, BoxVolumeMeasureDef),
			"m is a Borel measure",
			"giving each box the product of its sides")
		μBoxes := arg.Conjuncts(
			arg.Unfolded(second, BoxVolumeMeasureDef),
			"so is μ",
			"with the same box volumes")
		space := arg.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨n⟩(real_of_num(0), x)}")
		cut := arg.Have(
			"a box is the box whose upper corner is cut to lie above the lower one",
			"∀a b:(num → real). euclidean_box⟨n⟩(a, b) = euclidean_box⟨n⟩(a, λi:num. max(a(i), b(i)))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("a")
				c.FixAs[Fun[Nat, Real]]("b")
				c.Do(Simp(Fwd(set_basic.Extension), Fwd(euclidean_topology.BoxDef)))
				c.FixAs[Fun[Nat, Real]]("x")
				c.Iff()
				c.Forward(
					"x(i) < b(i) gives x(i) < max(a(i), b(i))",
					func(d *Argument, inside Fact) {
						d.Show(
							"each coordinate below b(i) is below max(a(i), b(i))",
							ByArith(inside))
					})
				c.Backward(
					"a(i) ≤ x(i) < max(a(i), b(i)) gives x(i) < b(i)",
					func(d *Argument, inside Fact) {
						d.Show(
							"a coordinate at least a(i) and below max(a(i), b(i)) is below b(i)",
							ByArith(inside))
					})
			}))
		agree := arg.Have(
			"the two measures agree on every box",
			"∀a b:(num → real). μ(euclidean_box⟨n⟩(a, b)) = m(euclidean_box⟨n⟩(a, b))",
			Derive(func(c *Argument) {
				a := c.FixAs[Fun[Nat, Real]]("a")
				b := c.FixAs[Fun[Nat, Real]]("b")
				top := c.TermAs[Fun[Nat, Real]]("λi:num. max(a(i), b(i))")
				above := c.Have(
					"the cut upper corner lies above the lower one",
					"∀i:num. i < n ⇒ a(i) ≤ max(a(i), b(i))",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						d.Assume()
						d.Show(
							"a number is at most a maximum it enters",
							ByArith())
					}))
				c.Show(
					"both give the cut box the product of its sides",
					By(cut.At(a, b), mBoxes[1].At(a, top), μBoxes[1].At(a, top), above))
			}))
		meet := arg.Have(
			"two boxes meet in the box of the larger lower and the smaller upper corners",
			"∀a b c d:(num → real). "+
				"    euclidean_box⟨n⟩(a, b) ∩ euclidean_box⟨n⟩(c, d) = "+
				"    euclidean_box⟨n⟩(λi:num. max(a(i), c(i)), λi:num. min(b(i), d(i)))",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Real]]("a")
				c.FixAs[Fun[Nat, Real]]("b")
				c.FixAs[Fun[Nat, Real]]("c")
				c.FixAs[Fun[Nat, Real]]("d")
				c.Do(Simp(Fwd(set_basic.Extension), Fwd(euclidean_topology.BoxDef)))
				c.FixAs[Fun[Nat, Real]]("x")
				c.Iff()
				c.Forward(
					"in both boxes, x is above both lower corners and below both upper ones",
					func(d *Argument, inside Fact) {
						d.Show(
							"each coordinate lies between max(a(i), c(i)) and min(b(i), d(i))",
							ByArith(inside, set_basic.InInter))
					})
				c.Backward(
					"above the larger lower corner and below the smaller upper one, x is in both",
					func(d *Argument, inside Fact) {
						d.Show(
							"each coordinate lies between a(i) and b(i), and between c(i) and d(i)",
							Simp(Fwd(set_basic.InInter)),
							ByArith(inside))
					})
			}))
		pi := arg.Have(
			"the boxes form a π-system",
			"pi_system_on({x:num → real | vec⟨n⟩(real_of_num(0), x)}, «boxes»(n))",
			Unfold(sigma_algebra.PiSystemDef),
			SplitConj(
				Case(
					"every box lies in ℝⁿ",
					Simp(Fwd(euclidean_topology.BoxDef)),
					SetTac()),
				Case(
					"two boxes meet in a box",
					Derive(func(c *Argument) {
						c.FixAs[Set[Fun[Nat, Real]]]("s")
						c.FixAs[Set[Fun[Nat, Real]]]("t")
						both := c.Conjuncts(
							c.Assume(),
							"s is a box",
							"so is t")
						a, b, sBox := c.Unpack2As[Fun[Nat, Real], Fun[Nat, Real]](
							c.Have(
								"s is some box",
								"∃a b:(num → real). s = euclidean_box⟨n⟩(a, b)",
								By(both[0])), "a", "b")
						p, q, tBox := c.Unpack2As[Fun[Nat, Real], Fun[Nat, Real]](
							c.Have(
								"t is some box",
								"∃c d:(num → real). t = euclidean_box⟨n⟩(c, d)",
								By(both[1])), "c", "d")
						c.Show(
							"their intersection is the box of the outer corners",
							By(meet.At(a, b, p, q), sBox, tBox, set_basic.ComprehensionSpecDef))
					}))))
		onGenerators := arg.Have(
			"so they agree on the π-system",
			"∀R:set(num → real). R ∈ «boxes»(n) ⇒ μ(R) = m(R)",
			Derive(func(c *Argument) {
				c.FixAs[Set[Fun[Nat, Real]]]("R")
				inBoxes := c.Assume()
				a, b, named := c.Unpack2As[Fun[Nat, Real], Fun[Nat, Real]](
					c.Have(
						"R is some box",
						"∃a b:(num → real). R = euclidean_box⟨n⟩(a, b)",
						By(inBoxes)), "a", "b")
				c.Show(
					"R is the box at a, b, where the measures agree",
					By(Normalized, agree.At(a, b), named))
			}))
		finite := arg.Have(
			"the cubes [−k, k)ⁿ have finite measure",
			"∀k:num. μ(euclidean_box⟨n⟩(λi:num. -&k, λi:num. &k)) ≠ extended_infinity",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("k")
				c.Show(
					"their measure is a product of real sides",
					ByArith(
						μBoxes[1].At(c.TermAs[Fun[Nat, Real]]("λi:num. -&k"), c.TermAs[Fun[Nat, Real]]("λi:num. &k")),
						extended_nonneg_real.OfRealNotInfinity))
			}))
		cubes := arg.Have(
			"the cubes are boxes",
			"∀k:num. euclidean_box⟨n⟩(λi:num. -&k, λi:num. &k) ∈ «boxes»(n)",
			arg.ForEach(func(k *Expr[Nat]) Action { return By(set_basic.ComprehensionSpecDef) }))
		arg.Show(
			"two σ-finite measures agreeing on a generating π-system agree",
			By(
				mBoxes[0],
				μBoxes[0],
				pi,
				At(BorelBoxes, n),
				onGenerators,
				cubes,
				finite,
				At(CubesExhaust, n),
				borel,
				measure_space.MeasureDeterminedByPiExhaustion.At(
					space,
					arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«boxes»(n)"),
					arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))"),
					μ,
					m,
					arg.TermAs[Fun2[Nat, Fun[Nat, Real], Bool]]("λk:num. euclidean_box⟨n⟩(λi:num. -&k, λi:num. &k)"),
					E)))
	}),
})}

// JoinedBox — joining a vector y of ℝⁿ and a vector z of ℝᵏ into one vector
// of ℝⁿ⁺ᵏ, the joined vector lies in a half-open box exactly when y lies in
// the box of its first n sides and z in the box of the remaining k: the
// bounds below n are read on y, those from n on on z.
var JoinedBox = joinedBoxThm{family.Add(registry.ProofEntry{
	Name: "JoinedBox",
	Key:  "prop_793008a2e856e841",
	Reading: "The coordinate join pulls a half-open box " +
		"back to the rectangle of its two coordinate blocks.",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀a b y z:(num → real).",
		Hypotheses: []string{
			"vec⟨n⟩(real_of_num(0), y)",
			"vec⟨k⟩(real_of_num(0), z)",
		},
		Conclusion: "«join»(n, y, z) ∈ euclidean_box⟨n + k⟩(a, b) ⇔ " +
			"y ∈ euclidean_box⟨n⟩(a, b) ∧ z ∈ euclidean_box⟨k⟩(λi:num. a(n + i), λi:num. b(n + i))",
		Abbrev: Abbrev{
			{Name: "join", Text: "λn:num. λy z:(num → real). λi:num. COND(i < n, y(i), z(i - n))"},
		},
	}, func(arg *Argument, n, k *Expr[Nat], a, b, y, z *Expr[Fun[Nat, Real]], yVec, zVec Fact) {
		zZero := arg.Unfolded(zVec, vec_space.VecDef)
		arg.Do(Unfold(euclidean_topology.BoxDef))
		arg.Iff()
		arg.Forward(
			"the bounds below n are read on y, those from n on on z",
			func(c *Argument, inBox Fact) {
				parts := c.Conjuncts(
					inBox,
					"the joined vector lies in ℝ^(n + k)",
					"within the bounds below n + k")
				yBounds := c.Have(
					"y within the bounds below n",
					"∀i:num. i < n ⇒ a(i) ≤ y(i) ∧ y(i) < b(i)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						d.Show(
							"the joined coordinate at i is y(i)",
							ByArith(parts[1].At(i), below))
					}))
				zBounds := c.Have(
					"z within the shifted bounds below k",
					"∀i:num. i < k ⇒ a(n + i) ≤ z(i) ∧ z(i) < b(n + i)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						below := d.Assume()
						d.Show(
							"the joined coordinate at n + i is z(i)",
							ByArith(parts[1].At(d.TermAs[Nat]("n + i")), below))
					}))
				c.Show(
					"y and z lie within their bounds",
					SplitConj(
						Case(
							"y lies in the first box",
							By(yVec, yBounds)),
						Case(
							"z lies in the shifted box",
							By(zVec, zBounds))))
			})
		arg.Backward(
			"y and z within their bounds put the joined vector within its own",
			func(c *Argument, both Fact) {
				halves := c.Conjuncts(
					both,
					"y lies in the first box",
					"z lies in the shifted box")
				yParts := c.Conjuncts(
					halves[0],
					"y is a vector of ℝⁿ",
					"within the bounds below n")
				zParts := c.Conjuncts(
					halves[1],
					"z is a vector of ℝᵏ",
					"within the shifted bounds below k")
				joinedVector := c.Have(
					"the joined vector lies in ℝ^(n + k)",
					"vec⟨n + k⟩(real_of_num(0), «join»(n, y, z))",
					Unfold(vec_space.VecDef),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						beyond := d.Assume()
						d.Show(
							"z vanishes from k on",
							ByArith(zZero.At(d.TermAs[Nat]("i - n")), beyond))
					}))
				joinedBounds := c.Have(
					"within the bounds below n + k",
					"∀i:num. i < n + k ⇒ a(i) ≤ «join»(n, y, z, i) ∧ «join»(n, y, z, i) < b(i)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						below := d.Assume()
						d.Cases(d.Term("i < n"))
						d.When(
							"below n the coordinate is y(i)",
							func(e *Argument, inside Fact) {
								e.Show(
									"y is within its bounds",
									ByArith(yParts[1].At(i), inside))
							})
						d.Otherwise(
							"from n on it is z(i − n)",
							func(e *Argument, outside Fact) {
								atLeast := e.Have(
									"an index not below n is at least n",
									"n ≤ i",
									ByArith(outside))
								j, shifted := e.ObtainAs[Nat](
									"i is n + j for some j",
									"∃j:num. i = n + j",
									By(atLeast, nat_order.LessEqExists.At(i, n)))
								e.Show(
									"z is within its shifted bounds",
									shifted.Rw(),
									ByArith(zParts[1].At(j), below, shifted))
							})
					}))
				c.Show(
					"the joined vector lies in the box",
					By(joinedVector, joinedBounds))
			})
	}),
})}

// BoxBorel — a half-open box of ℝⁿ is a Borel set: the Borel sets of ℝⁿ are
// the σ-algebra the half-open boxes generate, which contains every box.
var BoxBorel = boxBorelThm{family.Add(registry.ProofEntry{
	Name: "BoxBorel",
	Key:  "prop_4e2e18df5a8f43e0",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀a b:(num → real).",
		Conclusion: "euclidean_box⟨n⟩(a, b) ∈ borel_sets(euclidean_topology(n))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "boxes", Text: "{s:set(num → real) | ∃c d:(num → real). s = euclidean_box⟨n⟩(c, d)}"},
		},
	}, func(arg *Argument, n *Expr[Nat], a, b *Arrow[Nat, Real]) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		boxes := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«boxes»")
		generated := arg.Conjuncts(
			GroupPremises(
				arg.Have(
					"every box lies in ℝⁿ",
					"«boxes» ⊆ {s:set(num → real) | s ⊆ «space»}",
					Simp(Fwd(euclidean_topology.BoxDef)),
					SetTac()),
				sigma_algebra.GeneratedSigmaAlgebra.At(space, boxes)),
			"the boxes generate a σ-algebra on ℝⁿ",
			"which contains them")
		arg.Have(
			"so it lies in the σ-algebra the boxes generate",
			"euclidean_box⟨n⟩(a, b) ∈ generated_sigma(«space», «boxes»)",
			By(
				generated[1],
				arg.Have(
					"this box is one of the boxes",
					"euclidean_box⟨n⟩(a, b) ∈ «boxes»",
					By(set_basic.ComprehensionSpecDef)),
				set_basic.SubsetDef.At(
					boxes, arg.TermAs[Set[Set[Fun[Nat, Real]]]]("generated_sigma(«space», «boxes»)"))))
		arg.Show(
			"which is the σ-algebra of the Borel sets",
			Cite(BorelBoxes))
	}),
})}

// CubeTruncation — a measure of a Borel set of ℝⁿ that exceeds z is already
// exceeded by the part of the set in some cube [−N, N)ⁿ. The parts of E in
// the cubes are Borel, increase with N and exhaust E, so their measures
// increase to the measure of E, and a supremum above z has a member above z.
var CubeTruncation = cubeTruncationThm{family.Add(registry.ProofEntry{
	Name: "CubeTruncation",
	Key:  "prop_6c1cabe76e9b27a5",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀E:set(num → real). ∀z:extended_nonneg_real.",
		Hypotheses: []string{
			"E ∈ borel_sets(euclidean_topology(n))",
			"z < product_lebesgue(n, E)",
		},
		Conclusion: "∃N:num. z < product_lebesgue(n, E ∩ «cube»(N))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "cube", Text: "λN:num. euclidean_box⟨n⟩(λi:num. -&N, λi:num. &N)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		E *Expr[Set[Fun[Nat, Real]]],
		z *Expr[extended_nonneg_real.ExtendedNonnegReal],
		borelE, below Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgue := arg.Term("product_lebesgue(n)")
		measure := ProductLebesgueMeasureOn.At(n)
		sigma := At(measure_space.MeasureSigmaAlgebra.Inst[Fun[Nat, Real]](), space, borel, lebesgue)
		borelPieces := arg.Have(
			"the parts of E in the cubes are Borel",
			"∀N:num. E ∩ «cube»(N) ∈ «borel»",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("N")
				b.Show(
					"a cube is a box",
					By(
						borelE,
						measure,
						sigma,
						At(
							BoxBorel,
							n,
							b.TermAs[Fun[Nat, Real]]("λi:num. -&N"),
							b.TermAs[Fun[Nat, Real]]("λi:num. &N")),
						At(sigma_algebra.SigmaFiniteOperations.Inst[Fun[Nat, Real]](), space, borel)))
			}))
		growing := arg.Have(
			"and increase with the cubes",
			"∀N:num. E ∩ «cube»(N) ⊆ E ∩ «cube»(N + 1)",
			BySets(At(CubesExhaust, n)))
		exhaust := arg.Have(
			"they exhaust E, a subset of ℝⁿ that the cubes exhaust",
			"⋃image(λN:num. E ∩ «cube»(N), 𝕌) = E",
			BySets(
				arg.Have(
					"a Borel set lies in ℝⁿ",
					"E ⊆ «space»",
					BySets(
						borelE,
						measure,
						sigma,
						At(sigma_algebra.SigmaAlgebraOnDef.Inst[Fun[Nat, Real]](), space, borel))),
				At(CubesExhaust, n)))
		_, approach := arg.ObtainAs[extended_nonneg_real.ExtendedNonnegReal](
			"so their measures increase to the measure of E, and one of them exceeds z",
			"∃y:extended_nonneg_real. y ∈ image(λN:num. product_lebesgue(n, E ∩ «cube»(N)), 𝕌) ∧ z < y",
			By(
				borelPieces,
				growing,
				exhaust,
				below,
				measure,
				At(
					measure_space.MeasureContinuousIncreasing.Inst[Fun[Nat, Real]](),
					space,
					borel,
					lebesgue,
					arg.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("λN:num. E ∩ «cube»(N)")),
				extended_nonneg_real.SupApprox.At(
					arg.TermAs[Set[extended_nonneg_real.ExtendedNonnegReal]](
						"image(λN:num. product_lebesgue(n, E ∩ «cube»(N)), 𝕌)"),
					z)))
		arg.Show(
			"that measure is the measure of the part of E in some cube",
			By(approach, set_basic.InImage))
	}),
})}
