package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_copies"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/registry"
)

// BlockSites — the multidegree block of a window block is a cone
// context whose sites are conv_sites: the block of any choice of degrees is
// a context by MultidegreeBlockNearValue, a degree projection changes no
// site, positive powers have the sites of one copy, and the input list has
// exactly the sites conv_sites by SitesBase.
var BlockSites = blockSitesThm{family.Add(registry.ProofEntry{
	Name: "BlockSites",
	Key:  "prop_f15e7d748425840a",
	Reading: "The block takes n copies of the input list of the window block and projects " +
		"the n power legs of the query of the input a on the line j to the total degree d(a, j); " +
		"its sites are the origin, the s + 1 depths and the rear points of the two sectors at " +
		"the radius r, whatever the degrees. The input multipliers are read only for their signs.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s n:num. " +
			"∀d:(num → num → num). " +
			"∀g r:real.",
		Hypotheses: []string{
			"window_block_on(S, z)",
			"∀x j:num. " +
				"    x < 2 * k ∧ j < s + 1 ⇒ " +
				"    U(j, z) ∈ window_field(S, z).carrier ∧ " +
				"    U(j, z) ≠ window_field(S, z).zero ∧ " +
				"    window_valuation(S, z)(U(j, z)) < &0",
			"fst(I₁) < snd(I₁)",
			"fst(I₂) < snd(I₂)",
			"0 < n",
			"&0 < r",
			"0 < k",
		},
		Conclusion: "cone_context_on(window_field(S, z), window_valuation(S, z), «block») ∧ " +
			"cone_sites(«block», r) = conv_sites(k, s, g, r, I₁, I₂)",
		Abbrev: Abbrev{
			{Name: "block", Text: "multidegree_block(window_field(S, z), " +
				"    cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"    λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"    λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"    conv_query_count(k, s))"},
		},
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s, n *Expr[Nat],
		d *Arrow[Nat, Fun[Nat, Nat]],
		g, r *Expr[Real],
		window, inputs, left, right, nPos, rPos, kPos Fact,
	) {
		local := arg.Conjuncts(
			arg.Unfolded(window, WindowBlockOnDef),
			"The price of the block is a tensor functional",
			"The ring of the block is a window ring",
			"The group of the block is finite",
			"The group of the block is abelian",
			"The lifts of the block lift its letters at the valuation")
		functional, finite, group, lift := local[0], local[2], local[3], local[4]
		widths := arg.Have(
			"Each input uses one of the two nonempty sectors",
			"∀x:num. x < 2 * k ⇒ fst(conv_sector(k, I₁, I₂, x)) < snd(conv_sector(k, I₁, I₂, x))",
			Simp(Fwd(ConvSectorDef)),
			Derive(func(arg *Argument) {
				arg.Fix("x")
				arg.Assume()
				arg.Show(
					"Both choices have positive width",
					By(left, right))
			}))
		near := arg.Conjuncts(
			arg.Simplified(
				GroupPremises(
					functional,
					group,
					finite,
					widths,
					inputs,
					lift,
					rPos,
					At(
						MultidegreeBlockNearValue,
						arg.Term("window_field(S, z)"),
						arg.Term("window_valuation(S, z)"),
						arg.Term("window_price(S, z)"),
						arg.Term("window_group(S, z)"),
						arg.Term("conv_sector(k, I₁, I₂)"),
						arg.Term("S.lift(z)"),
						arg.Term("λx:num. λj:num. U(j, z)"),
						arg.Term("S.modulus(z)"),
						arg.Term("λj:num. &(j + 1) * g"),
						arg.Term("2 * k"),
						arg.Term("s + 1"),
						r,
						arg.Term("&1"))),
				Rev(ConvInputsDef),
				Rev(ConvLegCountDef),
				Rev(ConvQueryCountDef)),
			"All positive blocks are contexts with a rear bound",
			"Large blocks approach the rear value")
		projection := arg.Have(
			"Successive degree projections preserve all sites",
			"∀C:cone_context(rational_function(complex)). ∀J:(num → set(num)). ∀D₀:(num → num). ∀q:num. "+
				"    cone_sites(multidegree_block(window_field(S, z), C, J, D₀, q), r) = cone_sites(C, r)",
			Derive(func(arg *Argument) {
				single := arg.Have(
					"One projection changes neither the leg sites nor the rear sectors",
					"∀C:cone_context(rational_function(complex)). ∀J:set(num). ∀D₀:num. "+
						"    cone_sites(degree_block(window_field(S, z), C, J, D₀), r) = cone_sites(C, r)",
					Simp(
						Fwd(window_penalty.DegreeBlockDef),
						Fwd(cone_value.ConeSitesDef),
						Fwd(cone_value.ConeRearSitesDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeSectorDef),
						Fwd(cone_context.ConeLegsDef),
						Fwd(cone_context.ConeSiteDef)),
					Basic())
				arg.Fix("C")
				arg.Fix("J")
				arg.Fix("D₀")
				q := arg.Fix("q")
				arg.Induct(q)
				arg.Base(
					"The empty list leaves the context unchanged",
					Simp(Fwd(window_penalty.MultidegreeBlockDef)),
					Basic())
				arg.Step(
					"Project one further degree",
					func(arg *Argument, before Fact) {
						arg.Show(
							"Apply the single projection identity",
							Simp(Fwd(window_penalty.MultidegreeBlockDef)),
							By(single, before))
					})
			}))
		copies := arg.Have(
			"Positive tensor powers have the sites of one copy",
			"∀C:cone_context(rational_function(complex)). "+
				"    cone_sites(cone_copies(window_field(S, z), C, n), r) = cone_sites(C, r)",
			Derive(func(arg *Argument) {
				C := arg.Fix("C")
				fields := arg.Conjuncts(
					At(cone_copies.ConeCopiesFields, arg.Term("window_field(S, z)"), C, n),
					"The number of sectors scales with the number of copies",
					"The number of legs scales with the number of copies",
					"Each copy retains its sectors",
					"Each copy retains its leg sites")
				contains := arg.Have(
					"The first copy alone contains every original site",
					"cone_sites(C, r) ⊆ cone_sites(cone_copies(window_field(S, z), C, n), r)",
					Simp(Fwd(cone_value.ConeSitesDef), Fwd(cone_value.ConeRearSitesDef)),
					Derive(func(arg *Argument) {
						sectors := arg.Have(
							"The first copy retains every sector",
							Statement{
								Binders:    "∀l:num.",
								Hypotheses: []string{"l < C.arity"},
								Conclusion: "l < cone_copies(window_field(S, z), C, n).arity ∧ " +
									"cone_copies(window_field(S, z), C, n).sector(l) = C.sector(l)",
							},
							Derive(func(arg *Argument) {
								l := arg.Fix("l")
								sector := arg.Assume()
								arg.Show(
									"Read the sector in copy zero",
									ByArith(At(fields[2], arg.Term("0"), l), sector, nPos))
							}))
						legs := arg.Have(
							"The first copy retains every leg",
							Statement{
								Binders:    "∀l:num.",
								Hypotheses: []string{"l < C.legs"},
								Conclusion: "l < cone_copies(window_field(S, z), C, n).legs ∧ " +
									"cone_copies(window_field(S, z), C, n).site(l) = C.site(l)",
							},
							Derive(func(arg *Argument) {
								l := arg.Fix("l")
								leg := arg.Assume()
								arg.Show(
									"Read the leg in copy zero",
									ByArith(At(fields[3], arg.Term("0"), l), leg, nPos))
							}))
						arg.Show(
							"Include both rear and leg sites",
							BySets(sectors, legs))
					}))
				arg.Show(
					"Taking copies creates no other site",
					BySets(contains, At(cone_copies.ConeCopiesSitesWithin, arg.Term("window_field(S, z)"), C, n, r)))
			}))
		base := arg.Simplified(GroupPremises(kPos, At(SitesBase, S, z, U, I1, I2, k, s, g, r)))
		arg.Show(
			"The block is a context, and its sites are those of the input list",
			SplitConj(
				Case(
					"The multidegree block is a cone context",
					By(nPos, At(near[0], n, d))),
				Case(
					"Copying and projecting keep the sites of the input list",
					By(
						At(
							projection,
							arg.Term("cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n)"),
							arg.Term("λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}"),
							arg.Term("λq:num. d(div(q, s + 1), rem(q, s + 1))"),
							arg.Term("conv_query_count(k, s)")),
						At(copies, arg.Term("conv_inputs(S, z, U, I₁, I₂, k, s, g)")),
						base))))
	}),
})}

// BlockLevels — the multidegree block of a window block has an
// index of its active lines and a threshold of levels: the depth of the line
// j has the index j, and at every level at least the threshold the depths
// lie within the radius, every degree lies below the level, the block is at
// a level, and the backed tensor of its truncation is a nonzero tensor on
// conv_sites. The index is a left inverse of the depth map, injective on the
// active lines since the spacing is positive; the threshold exceeds the sum
// of all degrees and the level at which the block, a cone context by
// BlockSites, is eventually truncated.
var BlockLevels = blockLevelsThm{family.Add(registry.ProofEntry{
	Name: "BlockLevels",
	Key:  "prop_37ca78bb336c0c9",
	Reading: "The radius r is taken beyond the last depth, by the margin R + (s + 1) " +
		"· g + |R| + 1 the citer fixes for every radius it compares; only the bound (j + " +
		"1) · g < r is read of it. The input multipliers are read for their signs alone.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s n:num. " +
			"∀d:(num → num → num). " +
			"∀g r R:real.",
		Hypotheses: []string{
			"window_block_on(S, z)",
			"∀x j:num. " +
				"    x < 2 * k ∧ j < s + 1 ⇒ " +
				"    U(j, z) ∈ window_field(S, z).carrier ∧ " +
				"    U(j, z) ≠ window_field(S, z).zero ∧ " +
				"    window_valuation(S, z)(U(j, z)) < &0",
			"fst(I₁) < snd(I₁)",
			"fst(I₂) < snd(I₂)",
			"&0 < g",
			"0 < n",
			"&0 < r",
			"0 < k",
			"R + &(s + 1) * g + |R| + &1 ≤ r",
		},
		Conclusion: "∃N:num. ∃ι:((num → real) → num). " +
			"    (∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j) ∧ " +
			"    (∀l:num. " +
			"        N ≤ l ⇒ " +
			"        (∀j:num. j < s + 1 ⇒ &(j + 1) * g < r) ∧ " +
			"        (∀u j:num. u < 2 * k ∧ j < s + 1 ⇒ d(u, j) < l) ∧ " +
			"        cone_level(window_field(S, z), «block», l) ∧ " +
			"        site_tensor_on(field_ring(window_field(S, z)), " +
			"            conv_sites(k, s, g, r, I₁, I₂), " +
			"            «backed»(l)) ∧ " +
			"        site_nonzero(field_ring(window_field(S, z)), «backed»(l)))",
		Abbrev: Abbrev{
			{Name: "block", Text: "multidegree_block(window_field(S, z), " +
				"    cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"    λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"    λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"    conv_query_count(k, s))"},
			{Name: "backed", Text: "λl:num. " +
				"    cone_backed(window_field(S, z), cone_truncate(window_field(S, z), l, «block»), r)"},
			{Name: "total", Text: "Σ_{u<2 * k} Σ_{j<s + 1} d(u, j)"},
		},
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s, n *Expr[Nat],
		d *Arrow[Nat, Fun[Nat, Nat]],
		g, r, R *Expr[Real],
		window, inputs, left, right, growth, nPos, rPos, kPos, large Fact,
	) {
		local := arg.Conjuncts(
			arg.Unfolded(window, WindowBlockOnDef),
			"The price of the block is a tensor functional",
			"The ring of the block is a window ring",
			"The group of the block is finite",
			"The group of the block is abelian",
			"The lifts of the block lift its letters at the valuation")
		fieldLaw := Read(
			ultrametric_log_abs.LogAbsField, Read(tensor_functional.TensorFunctionalValuation, local[0]))
		sites := arg.Conjuncts(
			GroupPremises(
				window,
				inputs,
				left,
				right,
				nPos,
				rPos,
				kPos,
				At(BlockSites, S, z, U, I1, I2, k, s, n, d, g, r)),
			"The block is a cone context",
			"Its sites are conv_sites")
		context, blockSites := sites[0], sites[1]
		_, levels := arg.Obtain(
			"Choose a threshold for its levels",
			"∃N:num. ∀l:num. N ≤ l ⇒ cone_level(window_field(S, z), «block», l)",
			Named("N₀"),
			By(context, cone_context.ConeEventualLevel))
		depth := arg.Have(
			"The depth is the second coordinate of the site",
			"∀j:num. conv_depth(g, j, 1) = &(j + 1) * g",
			Simp(Fwd(ConvDepthDef), Fwd(plane_sector.DepthSiteDef)),
			ByArith())
		oneToOne := arg.Have(
			"Two active lines cannot have the same site",
			"∀v w:num. v < s ∧ w < s ∧ conv_depth(g, v) = conv_depth(g, w) ⇒ v = w",
			Derive(func(arg *Argument) {
				v := arg.Fix("v")
				w := arg.Fix("w")
				same := arg.Assume()
				equal := arg.Have(
					"Read off the two depths",
					"&(v + 1) * g = &(w + 1) * g",
					By(Normalized, same, At(depth, v), At(depth, w)))
				arg.Show(
					"Cancel the positive spacing",
					ByArith(equal, growth))
			}))
		injective := arg.Have(
			"The depth map is injective on the active indices",
			"injective_on({j:num | j < s}, conv_depth(g))",
			BySets(
				oneToOne,
				At(functions.InjectiveOnDef, arg.Term("{j:num | j < s}"), arg.Term("conv_depth(g)"))))
		ι, inverse := arg.Obtain(
			"Choose its left inverse on those indices",
			"∃ι:((num → real) → num). ∀j:num. j < s ⇒ ι(conv_depth(g, j)) = j",
			BySets(
				injective,
				At(functions.InjectiveOnLeftInverse, arg.Term("conv_depth(g)"), arg.Term("{j:num | j < s}"))))
		inside := arg.Have(
			"The radius includes even the guard line",
			"∀j:num. j < s + 1 ⇒ &(j + 1) * g < r",
			Derive(func(arg *Argument) {
				arg.Fix("j")
				active := arg.Assume()
				arg.Show(
					"Compare with the last depth",
					ByArith(large, growth, active))
			}))
		bound := arg.Have(
			"The sum of all degrees bounds each entry",
			"∀u j:num. u < 2 * k ∧ j < s + 1 ⇒ d(u, j) ≤ «total»",
			Derive(func(arg *Argument) {
				u := arg.Fix("u")
				j := arg.Fix("j")
				index := arg.Assume()
				entry := arg.Have(
					"Bound the entry by its row",
					"d(u, j) ≤ Σ_{x<s + 1} d(u, x)",
					BySets(
						index,
						At(num_segment.FiniteBelowStrict, arg.Term("s + 1")),
						At(nat_sum.TermLeSum, arg.Term("λx:num. d(u, x)"), arg.Term("{x:num | x < s + 1}"), j)))
				row := arg.Have(
					"Bound this row by the total",
					"Σ_{x<s + 1} d(u, x) ≤ «total»",
					BySets(
						index,
						At(num_segment.FiniteBelowStrict, arg.Term("2 * k")),
						At(
							nat_sum.TermLeSum,
							arg.Term("λy:num. Σ_{x<s + 1} d(y, x)"),
							arg.Term("{y:num | y < 2 * k}"),
							u)))
				arg.Show(
					"Combine the two estimates",
					ByArith(entry, row))
			}))
		arg.Take(arg.Term("N₀ + «total» + 1"))
		arg.Take(ι)
		arg.Show(
			"The index inverts the depth map, and every later level backs the block on conv_sites",
			SplitConj(
				Case(
					"The depth map is inverted on every active line",
					By(inverse)),
				Case(
					"The same threshold works for all higher truncations",
					Derive(func(arg *Argument) {
						l := arg.Fix("l")
						late := arg.Assume()
						above := arg.Have(
							"The level exceeds the original threshold",
							"N₀ ≤ l",
							ByArith(late))
						level := arg.Have(
							"This is an admissible truncation",
							"cone_level(window_field(S, z), «block», l)",
							By(above, At(levels, l)))
						degrees := arg.Have(
							"Every entry lies below the level",
							"∀u j:num. u < 2 * k ∧ j < s + 1 ⇒ d(u, j) < l",
							Derive(func(arg *Argument) {
								u := arg.Fix("u")
								j := arg.Fix("j")
								index := arg.Assume()
								arg.Show(
									"The level exceeds the sum of all entries",
									ByArith(late, index, At(bound, u, j)))
							}))
						arg.Show(
							"Read the nonzero backed tensor on the prescribed sites",
							By(
								inside,
								degrees,
								fieldLaw,
								context,
								blockSites,
								level,
								At(
									cone_value.ConeBackedOnSites,
									arg.Term("window_field(S, z)"),
									arg.Term("window_valuation(S, z)"),
									arg.Term("«block»"),
									l,
									r)))
					}))))
	}),
})}

// DensityBlock — at a radius beyond the last depth, some
// multidegree block of a window block is a cone context whose rear value is
// within a / 4 per copy of that of the input list and whose truncations, at
// every level from some threshold on, fall short of the copies of the
// attached list by at least the gain less a / 2 per copy: with the smaller
// of the density tolerance δ and a / 4, MultidegreeBlockNearValue gives a
// block of enough copies within the tolerance, the density estimate then
// puts each of its degrees per copy within one of its capacity, and the
// level estimate at these degrees supplies the threshold.
var DensityBlock = densityBlockThm{family.Add(registry.ProofEntry{
	Name: "DensityBlock",
	Key:  "prop_83280f16c622c173",
	Reading: "The density estimate and the level estimate are what the citer holds at " +
		"an index of the window system for blocks near the rear value of the input list: " +
		"the first, from the degree density of the lines, the second, from the block " +
		"restriction at degrees within one of the capacities. «capacity»(u, j) is the " +
		"capacity of the sector of the input u over the momenta at which the line j is " +
		"the highest and positive. The input multipliers are read for their signs alone.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s m b:num. " +
			"∀h g ρ a δ R:real. " +
			"∀r:real.",
		Hypotheses: []string{
			"window_block_on(S, z)",
			"&0 < a",
			"&0 < δ",
			"&0 < g",
			"fst(I₁) < snd(I₁)",
			"fst(I₂) < snd(I₂)",
			"∀x j:num. " +
				"    x < 2 * k ∧ j < s + 1 ⇒ " +
				"    U(j, z) ∈ window_field(S, z).carrier ∧ " +
				"    U(j, z) ≠ window_field(S, z).zero ∧ " +
				"    window_valuation(S, z)(U(j, z)) < &0",
			"∀r₂:real. ∀n:num. ∀d:(num → num → num). " +
				"    R ≤ r₂ ∧ " +
				"    0 < n ∧ " +
				"    &n * " +
				"    (cone_rear_value(window_field(S, z), " +
				"            window_price(S, z), " +
				"            conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
				"            r₂) - " +
				"        δ) ≤ " +
				"    cone_rear_value(window_field(S, z), window_price(S, z), «block»(n, d), r₂) ⇒ " +
				"    ∀u j:num. " +
				"        u < 2 * k ∧ j < s + 1 ⇒ " +
				"        «capacity»(u, j) - &1 ≤ &d(u, j) / &n ∧ &d(u, j) / &n ≤ «capacity»(u, j) + &1",
			"∃P:num. ∀r₂:real. ∀n:num. ∀d:(num → num → num). " +
				"    R + &(s + 1) * g + |R| + &1 ≤ r₂ ∧ " +
				"    &0 < r₂ ∧ " +
				"    0 < n ∧ " +
				"    P ≤ n ∧ " +
				"    (∀u j:num. " +
				"        u < 2 * k ∧ j < s + 1 ⇒ " +
				"        «capacity»(u, j) - &1 ≤ &d(u, j) / &n ∧ &d(u, j) / &n ≤ «capacity»(u, j) + &1) ⇒ " +
				"    ∃N:num. ∀l:num. " +
				"        N ≤ l ⇒ " +
				"        ∃L:num. " +
				"            cone_level(window_field(S, z), «copies»(n), L) ∧ " +
				"            &n * («gain» - a / &2) ≤ " +
				"            cone_backed_value(window_field(S, z), " +
				"                window_price(S, z), " +
				"                cone_truncate(window_field(S, z), L, «copies»(n)), " +
				"                r₂) - " +
				"            cone_backed_value(window_field(S, z), " +
				"                window_price(S, z), " +
				"                cone_truncate(window_field(S, z), l, «block»(n, d)), " +
				"                r₂)",
			"R + &(s + 1) * g + |R| + &1 ≤ r",
			"&0 < r",
		},
		Conclusion: "∃n:num. ∃C:cone_context(rational_function(complex)). ∃N:num. " +
			"    0 < n ∧ " +
			"    cone_context_on(window_field(S, z), window_valuation(S, z), C) ∧ " +
			"    &n * " +
			"    (cone_rear_value(window_field(S, z), " +
			"            window_price(S, z), " +
			"            conv_inputs(S, z, U, I₁, I₂, k, s, g), " +
			"            r) - " +
			"        a / &4) ≤ " +
			"    cone_rear_value(window_field(S, z), window_price(S, z), C, r) ∧ " +
			"    (∀l:num. " +
			"        N ≤ l ⇒ " +
			"        ∃L:num. " +
			"            cone_level(window_field(S, z), «copies»(n), L) ∧ " +
			"            &n * («gain» - a / &2) ≤ " +
			"            cone_backed_value(window_field(S, z), " +
			"                window_price(S, z), " +
			"                cone_truncate(window_field(S, z), L, «copies»(n)), " +
			"                r) - " +
			"            cone_backed_value(window_field(S, z), " +
			"                window_price(S, z), " +
			"                cone_truncate(window_field(S, z), l, C), " +
			"                r))",
		Abbrev: Abbrev{
			{Name: "block", Text: "λn:num. λd:(num → num → num). " +
				"    multidegree_block(window_field(S, z), " +
				"        cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"        λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"        λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"        conv_query_count(k, s))"},
			{Name: "copies", Text: "λn:num. " +
				"    cone_copies(window_field(S, z), conv_attached(S, z, U, W, I₁, I₂, k, s, g), n)"},
			{Name: "capacity", Text: "λu:num. λj:num. " +
				"    capacity_integral(conv_sector(k, I₁, I₂, u), " +
				"        λξ:(num → real). " +
				"            COND(conv_scores(g, ρ, m, j) / (&2 * &b) < &(j + 1) * g * ξ(1) ∧ " +
				"                (∀q:num. " +
				"                    q < s + 1 ∧ q ≠ j ⇒ " +
				"                    &(q + 1) * g * ξ(1) - conv_scores(g, ρ, m, q) / (&2 * &b) < " +
				"                    &(j + 1) * g * ξ(1) - conv_scores(g, ρ, m, j) / (&2 * &b)), " +
				"                &1 / ξ(1), " +
				"                &0))"},
			{Name: "mean", Text: "&k * (&1 - &binomial(2 * k, k) / &4 ^ k)"},
			{Name: "gain", Text: "&2 * " +
				"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
				"h * " +
				"«mean» * " +
				"Σ_{j<s} &(m + j) * " +
				"ρ * " +
				"(&1 / (&(m + j) * ρ) - &1 / (&(m + (j + 1)) * ρ))"},
		},
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s, m, b *Expr[Nat],
		h, g, ρ, a, δ, R, r *Expr[Real],
		window, positive, allowance, growth, left, right, inputs, density, blocks, radius, rPos Fact,
	) {
		local := arg.Conjuncts(
			arg.Unfolded(window, WindowBlockOnDef),
			"The price of the block is a tensor functional",
			"The ring of the block is a window ring",
			"The group of the block is finite",
			"The group of the block is abelian",
			"The lifts of the block lift its letters at the valuation")
		functional, finite, group, lift := local[0], local[2], local[3], local[4]
		_, uniform := arg.Unpack(blocks, "P₀")
		tolerance := arg.Have(
			"Use one positive tolerance for both estimates",
			"&0 < min(δ, a / &4) ∧ min(δ, a / &4) ≤ δ ∧ min(δ, a / &4) ≤ a / &4",
			ByArith(positive, allowance))
		widths := arg.Have(
			"Each input uses one of the two nonempty sectors",
			"∀x:num. x < 2 * k ⇒ fst(conv_sector(k, I₁, I₂, x)) < snd(conv_sector(k, I₁, I₂, x))",
			Simp(Fwd(ConvSectorDef)),
			Derive(func(arg *Argument) {
				arg.Fix("x")
				arg.Assume()
				arg.Show(
					"Both choices have positive width",
					By(left, right))
			}))
		available := arg.Conjuncts(
			arg.Simplified(
				GroupPremises(
					functional,
					group,
					finite,
					widths,
					inputs,
					lift,
					rPos,
					tolerance,
					At(
						MultidegreeBlockNearValue,
						arg.Term("window_field(S, z)"),
						arg.Term("window_valuation(S, z)"),
						arg.Term("window_price(S, z)"),
						arg.Term("window_group(S, z)"),
						arg.Term("conv_sector(k, I₁, I₂)"),
						arg.Term("S.lift(z)"),
						arg.Term("λx:num. λj:num. U(j, z)"),
						arg.Term("S.modulus(z)"),
						arg.Term("λj:num. &(j + 1) * g"),
						arg.Term("2 * k"),
						arg.Term("s + 1"),
						r,
						arg.Term("min(δ, a / &4)"))),
				Rev(ConvInputsDef),
				Rev(ConvLegCountDef),
				Rev(ConvQueryCountDef)),
			"Each block is a context with a rear bound",
			"Large multiplicities attain the chosen tolerance")
		_, near := arg.Unpack(available[1], "n₀")
		size := arg.Have(
			"The sum of the thresholds plus one exceeds both",
			"R ≤ r ∧ 0 < P₀ + n₀ + 1 ∧ P₀ ≤ P₀ + n₀ + 1 ∧ n₀ ≤ P₀ + n₀ + 1",
			ByArith(radius, growth))
		d, chosen := arg.Obtain(
			"Choose the degrees of a block approaching the maximum at this size",
			"∃d:(num → num → num). "+
				"    &(P₀ + n₀ + 1) * "+
				"    (cone_rear_value(window_field(S, z), "+
				"            window_price(S, z), "+
				"            conv_inputs(S, z, U, I₁, I₂, k, s, g), "+
				"            r) - "+
				"        min(δ, a / &4)) ≤ "+
				"    cone_rear_value(window_field(S, z), window_price(S, z), «block»(P₀ + n₀ + 1, d), r)",
			By(size, At(near, arg.Term("P₀ + n₀ + 1"))))
		values := arg.Have(
			"The chosen block satisfies both rear estimates",
			"&(P₀ + n₀ + 1) * "+
				"(cone_rear_value(window_field(S, z), "+
				"        window_price(S, z), "+
				"        conv_inputs(S, z, U, I₁, I₂, k, s, g), "+
				"        r) - "+
				"    δ) ≤ "+
				"cone_rear_value(window_field(S, z), window_price(S, z), «block»(P₀ + n₀ + 1, d), r) ∧ "+
				"&(P₀ + n₀ + 1) * "+
				"(cone_rear_value(window_field(S, z), "+
				"        window_price(S, z), "+
				"        conv_inputs(S, z, U, I₁, I₂, k, s, g), "+
				"        r) - "+
				"    a / &4) ≤ "+
				"cone_rear_value(window_field(S, z), window_price(S, z), «block»(P₀ + n₀ + 1, d), r)",
			ByArith(tolerance, chosen, size))
		degrees := arg.Have(
			"The density estimate puts every degree in its interval",
			Statement{
				Binders:    "∀u j:num.",
				Hypotheses: []string{"u < 2 * k", "j < s + 1"},
				Conclusion: "«capacity»(u, j) - &1 ≤ &d(u, j) / &(P₀ + n₀ + 1) ∧ " +
					"&d(u, j) / &(P₀ + n₀ + 1) ≤ «capacity»(u, j) + &1",
			},
			By(size, values, At(density, r, arg.Term("P₀ + n₀ + 1"), d)))
		N, allLevels := arg.Obtain(
			"Take the level threshold for this same block",
			"∃N:num. ∀l:num. "+
				"    N ≤ l ⇒ "+
				"    ∃L:num. "+
				"        cone_level(window_field(S, z), «copies»(P₀ + n₀ + 1), L) ∧ "+
				"        &(P₀ + n₀ + 1) * («gain» - a / &2) ≤ "+
				"        cone_backed_value(window_field(S, z), "+
				"            window_price(S, z), "+
				"            cone_truncate(window_field(S, z), L, «copies»(P₀ + n₀ + 1)), "+
				"            r) - "+
				"        cone_backed_value(window_field(S, z), "+
				"            window_price(S, z), "+
				"            cone_truncate(window_field(S, z), l, «block»(P₀ + n₀ + 1, d)), "+
				"            r)",
			By(radius, rPos, size, degrees, At(uniform, r, arg.Term("P₀ + n₀ + 1"), d)))
		arg.Take(arg.Term("P₀ + n₀ + 1"))
		arg.Take(arg.Term("«block»(P₀ + n₀ + 1, d)"))
		arg.Take(N)
		arg.Show(
			"Combine the rear estimate and the gain on every later level",
			By(size, values, allLevels, At(available[0], arg.Term("P₀ + n₀ + 1"), d)))
	}),
})}

// RestrictionPrice — at the level of a block restriction, the
// copies of the attached list exceed the multidegree block in backed value
// by the gain of the block less a / 2 per copy: the diagonal action by the
// powers of the correction ratios is priced above the block by the sum of
// the corrected site gains, through BlockGain at the price data of
// BlockPrices, and the restriction prices the copies above the
// action.
var RestrictionPrice = restrictionPriceThm{family.Add(registry.ProofEntry{
	Name: "RestrictionPrice",
	Key:  "prop_a621092b1122a21a",
	Reading: "The hypotheses up to the score estimate are the conclusion of BlockPrices " +
		"read at the active sites, with the local data of the block the citer holds; the last " +
		"is the block restriction of BlockRestriction: the scaled block «action» restricts to " +
		"the backed tensor of the copies at a level L, with the rear reference of the block. " +
		"The backed values are the prices of the backed tensors less the common reference.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀z:D. " +
			"∀U W:(num → D → rational_function(complex)). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀k s m b:num. " +
			"∀h g ρ r:real. " +
			"∀B n l:num. " +
			"∀d:(num → num → num). " +
			"∀Q:((num → real) → set(num → num)). " +
			"∀ψ:((num → real) → (num → num) → num → num → num). " +
			"∀ι:((num → real) → num). " +
			"∀p:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀a κ C:real. " +
			"∀M:(num → num).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"price_system_functional(H, snd(S.point(z)))",
			"nf_host(S.base(z))",
			"conv_sites(k, s, g, r, I₁, I₂) ⊆ vec_plane",
			"conv_sites(k, s, g, r, I₁, I₂) ≠ ∅",
			"site_tensor_on(field_ring(window_field(S, z)), conv_sites(k, s, g, r, I₁, I₂), «backed»)",
			"site_nonzero(field_ring(window_field(S, z)), «backed»)",
			"conv_active(s, g) ⊆ conv_sites(k, s, g, r, I₁, I₂)",
			"∀v:(num → real). v ∈ conv_active(s, g) ⇒ Q(v) ⊆ «backed».labels(v)",
			"∀y:((num → real) → num → num). ∀v:(num → real). " +
				"    «backed».coeff(y) ≠ window_field(S, z).zero ∧ v ∈ conv_active(s, g) ⇒ y(v) ∈ Q(v)",
			"∀Z:((num → real) → (num → num) → (num → num) → rational_function(complex)). " +
				"    Z ∈ «family» ⇒ " +
				"    (∀v:(num → real). " +
				"        v ∈ conv_active(s, g) ⇒ " +
				"        valued_isometry(window_field(S, z), window_valuation(S, z), Q(v), Z(v))) ∧ " +
				"    site_compensated(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        conv_sites(k, s, g, r, I₁, I₂) ∖ conv_active(s, g), " +
				"        site_act(field_ring(window_field(S, z)), conv_active(s, g), Q, Z, «backed»), " +
				"        «backed») ∧ " +
				"    site_compensated(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        conv_sites(k, s, g, r, I₁, I₂) ∖ conv_active(s, g), " +
				"        «backed», " +
				"        site_act(field_ring(window_field(S, z)), conv_active(s, g), Q, Z, «backed»))",
			"∀v:(num → real). " +
				"    v ∈ conv_active(s, g) ⇒ " +
				"    matrix_unit_span(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        Q(v), " +
				"        {Z(v) | " +
				"            Z:(num → real) → (num → num) → (num → num) → rational_function(complex) | " +
				"            Z ∈ «family»}, " +
				"        «spanCost»(v))",
			"finite(conv_active(s, g))",
			"0 < n",
			"0 < k",
			"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
			"∀v:(num → real). " +
				"    v ∈ conv_active(s, g) ⇒ " +
				"    conv_ratio(S, z, U, W, ι, v) ∈ window_field(S, z).carrier ∧ " +
				"    conv_ratio(S, z, U, W, ι, v) ≠ window_field(S, z).zero ∧ " +
				"    &0 ≤ window_valuation(S, z)(conv_ratio(S, z, U, W, ι, v)) ∧ " +
				"    (∀x:num. x < 2 * k ⇒ M(ι(v)) ≤ d(x, ι(v))) ∧ " +
				"    finite(Q(v)) ∧ " +
				"    injective_on(Q(v), ψ(v)) ∧ " +
				"    image(ψ(v), Q(v)) = " +
				"    indexed_functions({x:num | x < 2 * k}, " +
				"        λx:num. λc:num. 0, " +
				"        λx:num. weak_compositions(n, d(x, ι(v))))",
			"&n * («gain» - a / &2) ≤ Σ_{v∈conv_active(s, g)} «siteScore»(v)",
			"∃L:num. " +
				"    cone_level(window_field(S, z), «copies», L) ∧ " +
				"    site_nonzero(field_ring(window_field(S, z)), «action») ∧ " +
				"    simultaneous_restriction(window_field(S, z), " +
				"        window_valuation(S, z), " +
				"        conv_sites(k, s, g, r, I₁, I₂), " +
				"        {0}, " +
				"        λi:num. «action», " +
				"        λi:num. " +
				"            cone_backed(window_field(S, z), " +
				"                cone_truncate(window_field(S, z), L, «copies»), " +
				"                r)) ∧ " +
				"    cone_rear_reference(cone_truncate(window_field(S, z), L, «copies»), r) = " +
				"    cone_rear_reference(cone_truncate(window_field(S, z), l, «block»), r)",
		},
		Conclusion: "∃L:num. " +
			"    cone_level(window_field(S, z), «copies», L) ∧ " +
			"    &n * («gain» - a / &2) ≤ " +
			"    cone_backed_value(window_field(S, z), " +
			"        window_price(S, z), " +
			"        cone_truncate(window_field(S, z), L, «copies»), " +
			"        r) - " +
			"    cone_backed_value(window_field(S, z), " +
			"        window_price(S, z), " +
			"        cone_truncate(window_field(S, z), l, «block»), " +
			"        r)",
		Abbrev: Abbrev{
			// The multidegree block of the window block at the degrees d, backed
			// at the level l and the radius r, and the copies of its attached list.
			{Name: "block", Text: "multidegree_block(window_field(S, z), " +
				"    cone_copies(window_field(S, z), conv_inputs(S, z, U, I₁, I₂, k, s, g), n), " +
				"    λq:num. {c * conv_leg_count(k, s) + 2 * k + 3 * q + 1 | c:num | c < n}, " +
				"    λq:num. d(div(q, s + 1), rem(q, s + 1)), " +
				"    conv_query_count(k, s))"},
			{Name: "backed", Text: "cone_backed(window_field(S, z), " +
				"    cone_truncate(window_field(S, z), l, «block»), " +
				"    r)"},
			{Name: "copies", Text: "cone_copies(window_field(S, z), " +
				"    conv_attached(S, z, U, W, I₁, I₂, k, s, g), " +
				"    n)"},
			// The integral changes of the n variables of an input, the action of a
			// family f of them on the labels of a site, and the family of these actions.
			{Name: "changes", Text: "integral_changes(S.base(z), " +
				"    tensor_valuation_ring(S.base(z), fst(S.point(z)) ∩ S.base(z).carrier).carrier, " +
				"    S.variables(z), " +
				"    n)"},
			{Name: "actions", Text: "λf:(num → num → num → rational_function(complex)). " +
				"λv:(num → real). " +
				"λα:(num → num). " +
				"λγ:(num → num). " +
				"    module_sum(window_field(S, z).mul, " +
				"        window_field(S, z).one, " +
				"        {u:num | u < 2 * k}, " +
				"        λu:num. monomial_action(window_field(S, z), n, f(u), ψ(v, α, u), ψ(v, γ, u)))"},
			{Name: "family", Text: "{λv:(num → real). λα:(num → num). λγ:(num → num). " +
				"    «actions»(f, v, α, γ) | " +
				"f:num → num → num → rational_function(complex) | " +
				"∀x:num. x < 2 * k ⇒ f(x) ∈ «changes»}"},
			// The gain of the block, the span cost of a site and the corrected gain
			// of a site.
			{Name: "mean", Text: "&k * (&1 - &binomial(2 * k, k) / &4 ^ k)"},
			{Name: "gain", Text: "&2 * " +
				"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
				"h * " +
				"«mean» * " +
				"Σ_{j<s} &(m + j) * " +
				"ρ * " +
				"(&1 / (&(m + j) * ρ) - &1 / (&(m + (j + 1)) * ρ))"},
			{Name: "spanCost", Text: "λv:(num → real). " +
				"    C * " +
				"    (κ / &b * log(&p)) * " +
				"    Σ_{x<2 * k} (&n * (&1 + log(&1 + &d(x, ι(v)) / &n)) + &d(x, ι(v)) / &b)"},
			{Name: "siteScore", Text: "λv:(num → real). " +
				"    &n * " +
				"    window_valuation(S, z)(conv_ratio(S, z, U, W, ι, v)) * " +
				"    (&M(ι(v)) * «mean» / (&n + &k) - &k - &B) - " +
				"    «spanCost»(v)"},
			// The backed tensor scaled on its diagonal at each active site by the
			// correction ratio to the sum of the gains of the columns of the label.
			{Name: "action", Text: "site_act(field_ring(window_field(S, z)), " +
				"    conv_active(s, g), " +
				"    Q, " +
				"    λv:(num → real). λα:(num → num). λβ:(num → num). " +
				"        COND(α = β, " +
				"            monoid_pow(window_field(S, z).mul, " +
				"                window_field(S, z).one, " +
				"                conv_ratio(S, z, U, W, ι, v), " +
				"                Σ_{c<n} conv_gain(k, B, λi:num. ψ(v, α, i, c))), " +
				"            window_field(S, z).zero), " +
				"    «backed»)"},
		},
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		z *Expr[D],
		U, W *Arrow2[Nat, D, blockScalar],
		I1, I2 *Expr[Prod[Real, Real]],
		k, s, m, b *Expr[Nat],
		h, g, ρ, r *Expr[Real],
		B, n, l *Expr[Nat],
		d *Arrow[Nat, Fun[Nat, Nat]],
		Q *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
		ψ *Arrow[Fun[Nat, Real], Fun[Fun[Nat, Nat], Fun[Nat, Fun[Nat, Nat]]]],
		ι *Arrow[Fun[Nat, Real], Nat],
		p *Expr[Nat],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		a, κ, C *Expr[Real],
		M *Arrow[Nat, Nat],
		adelic, price, host, planar, inhabited, tensor, nonzero, subset, labels, support Fact,
		compensated, span, finite, nPos, kPos, functional, ratios, estimate, restriction Fact,
	) {
		L, cut := arg.Unpack(restriction, "L")
		arg.Take(L)
		parts := arg.Conjuncts(
			cut,
			"The copies are at the level L",
			"The scaled block is nonzero",
			"The scaled block restricts to the backed copies",
			"Both truncations have the same rear reference")
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		tables := arg.Have(
			"At each active site the ratio is integral valued and the labels are indexed by the tables",
			Statement{
				Binders:    "∀v:(num → real).",
				Hypotheses: []string{"v ∈ conv_active(s, g)"},
				Conclusion: "integral_valued(window_field(S, z), " +
					"    window_valuation(S, z), " +
					"    conv_ratio(S, z, U, W, ι, v)) ∧ " +
					"(∀x:num. x < 2 * k ⇒ M(ι(v)) ≤ d(x, ι(v))) ∧ " +
					"finite(Q(v)) ∧ " +
					"injective_on(Q(v), ψ(v)) ∧ " +
					"image(ψ(v), Q(v)) = " +
					"indexed_functions({x:num | x < 2 * k}, " +
					"    λx:num. λc:num. 0, " +
					"    λx:num. weak_compositions(n, d(x, ι(v))))",
			},
			Simp(Fwd(IntegralValuedDef)),
			By(valuation, ratios))
		gain := arg.Simplified(
			At(
				BlockGain,
				H,
				arg.Term("snd(S.point(z))"),
				arg.Term("S.base(z)"),
				arg.Term("S.variables(z)"),
				arg.Term("S.weight(z)"),
				arg.Term("conv_sites(k, s, g, r, I₁, I₂)"),
				arg.Term("conv_active(s, g)"),
				Q,
				arg.Term("«backed»"),
				arg.Term("«family»"),
				arg.Term("«spanCost»"),
				arg.Term("cone_backed(window_field(S, z), cone_truncate(window_field(S, z), L, «copies»), r)"),
				n,
				k,
				B,
				arg.Term("λv:(num → real). λx:num. d(x, ι(v))"),
				arg.Term("λv:(num → real). M(ι(v))"),
				ψ,
				arg.Term("conv_ratio(S, z, U, W, ι)")),
			Rev(tensor_window.WindowFieldDef),
			Rev(tensor_window.WindowPriceDef),
			Rev(tensor_window.WindowValuationDef))
		score := arg.Have(
			"The corrected site gains bound the price difference of the scaled block and the backed copies",
			"Σ_{v∈conv_active(s, g)} «siteScore»(v) ≤ "+
				"window_price(S, z)( "+
				"    cone_backed(window_field(S, z), cone_truncate(window_field(S, z), L, «copies»), r)) - "+
				"window_price(S, z)(«backed»)",
			By(
				adelic,
				price,
				host,
				planar,
				inhabited,
				tensor,
				nonzero,
				subset,
				labels,
				support,
				compensated,
				span,
				finite,
				nPos,
				kPos,
				functional,
				tables,
				parts[1],
				parts[2],
				gain))
		arg.Show(
			"Insert the lower estimate for the sum of the site gains at this level",
			ByArith(
				parts[0],
				parts[3],
				score,
				estimate,
				At(
					cone_value.ConeBackedValueDef,
					arg.Term("window_field(S, z)"),
					arg.Term("window_price(S, z)"),
					arg.Term("cone_truncate(window_field(S, z), L, «copies»)"),
					r),
				At(
					cone_value.ConeBackedValueDef,
					arg.Term("window_field(S, z)"),
					arg.Term("window_price(S, z)"),
					arg.Term("cone_truncate(window_field(S, z), l, «block»)"),
					r)))
	}),
})}
