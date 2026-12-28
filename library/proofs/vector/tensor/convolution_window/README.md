# convolution_window — the convolution window of the double window: fresh inputs with their queries on several lines, the blocks of a multidegree, and the price of reading the convolution of two coded vectors across a gate

The convolution window reads one multiplication gate of the double window through the power indices of queries on its inputs: fresh inputs with their queries from the origin on several lines (`fresh_queries`), copies of them with a total degree kept for each input and line (the blocks of a multidegree), and the restriction that recovers a scaled column of a query from the convolution coefficients of the outputs. The chapter ends in `WindowIncrement`, the price of reading the convolution of two coded vectors across a gate on separated sectors of equal slope width; `marked_system` reads it for the saturation of a gate and of the tree.

**The diagonal weight.** The counting argument of `nat_num/weak_compositions` gives `CompositionMinGain`: for two blocks of $k$ rows with totals at least $M$, the positive part of the smaller column sum minus $B$, averaged over all tables and columns, is at least $\frac{Mk}{n+k}(1-\binom{2k}{k}/4^k)-k-B$. If a table has total gain $d$, its diagonal weight is $γ^d$. The logarithm of this weight is $dν(γ)$, so averaging these logarithms gives the mean logarithm bound in `DiagonalMean`.

**The correction indices.** At zero lift the query entry is diagonal. With multiplier $uγ$ its $q$th diagonal entry is $(uγη)^q$. The entry at powers $p,q$ with multiplier $u$ and lift $c$, multiplied by $γ^q$, is this diagonal entry times $\binom{p}{q}(uc)^{p-q}$ (`SeedEntry`). Multiplication down the column leaves one residual monomial with exponents $p_i-q_i$ (`SeedColumn`). Write $D(a,b)=(\min(a,b)-B)_+$. For residual degrees $a,b$ and correction degrees $x,y$, the excess $D(a,b)+x+y-D(a+x,b+y)$ is nonnegative. The inverse power cancelling this excess is integral when $γ\ne 0$ and $ν(γ)\ge 0$ (`CorrectionFactor`). Applying the integer table to the residual powers then gives one integral row for every choice of lifts and multipliers: `ExtractionRow` states that a degree B depending on k alone satisfies `power_correction(k, B)`, the one hypothesis the restriction chain carries. If the discrepancy between the two lifts is divisible by the modulus with integral quotient, one correction at the origin evaluates the output query at the product of the lifts for every retained power (`OriginEvaluation`).

**From a restriction to a price bound.** Given a simultaneous restriction on the scaled terms, `BackedRestriction` pairs each term with its rear word. The even coordinates of the resulting label recover the original one, so every term at that label has the same weight. Given this restriction, compensated actions and matrix-unit bounds, `BlockGain` applies the determinant bound and subtracts the span cost once per selected site.

**The radial mesh.** The mesh and its two geometric lemmas are stated where they belong: `real_exp_log.LogMeshSum` (a uniform subdivision of a positive band, one step clear of each end, whose weighted reciprocal differences sum to within any error of the logarithmic length), `real_order_field.AffineFanActiveLine` (in the fan of lines $L_j(x) = (j+1)g x - (j+1)(2m+j)g\rho/2$, line $j$ strictly dominates zero and every rival exactly on the mesh interval $((m+j)\rho, (m+j+1)\rho)$) and `tensor_window.MomentumConeInteriorSeparation` / `MomentumConeLineEnergy` (two trimmed sectors whose equal-radius sums miss the output cone force a gap between their radii; a raised line lies below the tilted envelope, with the doubled radii and the edge strips covering the rest). Here `MeshLimit` chooses the mesh before applying the lower estimate on the inner filters, with the same query cost for the comparison with the window on the iterated filter; `GridMultipliers` realizes `window_levels` at `conv_scores`; and `DensityGain`, on `two_sectors` and a `conv_grid`, bounds the diagonal contribution below by the two input densities.

The convolution-window chapter (the `convolution_*.go` files) names its objects once and states its members over the names. `conv_sector`, `conv_hull`, `conv_diag`, `conv_coeff`, `conv_gain`, `conv_bigrade` and `conv_words` are the two sectors, the diagonals and words of the convolution coefficients; `conv_leg_count`, `conv_output_count`, `conv_query_count` and `conv_leg` address the legs of the query lists; `conv_depth`, `conv_sites` and `conv_active` are the sites of a block; `conv_inputs`, `conv_query` and `conv_attached` the lists; the predicates `local_scale`, `window_levels`, `two_sectors`, `hull_sector`, `conv_grid`, `conv_range`, `window_block_on`, `block_levels`, `ultra_window` and `integral_valued` the hypothesis blocks the members share; and `power_correction(k, B)` is the body of `ExtractionRow` at its threshold, the one hypothesis the restriction chain carries. The profile layer names its data too (`convolution_profile_data.go`): `conv_envelope`, `conv_density_profile`, `conv_output_envelope`, `conv_rectangle`, `conv_residual`, `conv_strip`, `conv_ramp`, `conv_slot_sector`, `conv_profile_probe`, `conv_sample_ramp` and `conv_adjusted_envelope` are the envelope, the density and output profiles, the rectangle, the strips and the ray of profiles that the profile members used to define in every statement. The type `rational_function(A)`, declared by `multivariate_rational_function`, is the carrier of the rational-function field at the coefficient type A.

## Definitions

| Member | Statement |
|---|---|
| `ConvSectorDef` | `conv_sector(k, I₁, I₂)`: the sector of the input a among 2k inputs — I₁ below k, I₂ from k on — as the function a ↦ COND(a < k, I₁, I₂) |
| `ConvHullDef` | `conv_hull(I₁, I₂)`: the hull (fst(I₁), snd(I₂)) of the two sectors, the sector of the output queries |
| `ConvDiagDef` | `conv_diag(k, m)`: the diagonal of the convolution coefficient m of two blocks of k variables, the i < k with i ≤ m and m − i < k |
| `ConvCoeffDef` | `conv_coeff(R, k, m, y)`: the convolution coefficient m of the word y over the ring R, the sum over the diagonal of y(i) · y(k + m − i) |
| `ConvGainDef` | `conv_gain(k, B, p)`: the gain of the exponents p at the correction B, the smaller block degree less B |
| `ConvBigradeDef` | `conv_bigrade(k, a, b)`: the monomials in the 2k variables whose first block has total degree a and whose second has total degree b |
| `ConvWordsDef` | `conv_words(k, B, p, q)`: the words of the row p over q — a weak composition of the gain of p − q into the 2k − 1 output degrees paired with a monomial of the residual bidegree |
| `ConvLegCountDef` | `conv_leg_count(k, s)`: the number 2k + 3 · 2k(s + 1) of legs of the input list, the first leg of the output queries |
| `ConvOutputCountDef` | `conv_output_count(k, s)`: the number (2k − 1) · s of output queries, one per coefficient and active line |
| `ConvQueryCountDef` | `conv_query_count(k, s)`: the number 2k · (s + 1) of input queries, one per input and line |
| `ConvLegDef` | `conv_leg(k, s, i, j)`: the first leg 2k + 3(i(s + 1) + j) of the query of the input i on the line j |
| `ConvDepthDef` | `conv_depth(g, j)`: the depth site of the line j at the spacing g, the height (j + 1) · g on the axis |
| `ConvSitesDef` | `conv_sites(k, s, g, r, I₁, I₂)`: the sites of a block — the origin, the depth sites of the s + 1 lines and the rear points at the radius r of each input's sector |
| `ConvActiveDef` | `conv_active(s, g)`: the active sites of a block, the depth sites of the lines below s |
| `ConvInputsDef` | `conv_inputs(S, z, U, I₁, I₂, k, s, g)`: the input list of the block z — the fresh queries of the 2k inputs on s + 1 lines with the multipliers U(j, z) to the depths (j + 1) · g |
| `ConvQueryDef` | `conv_query(S, z, W, I₁, I₂, s, g, r)`: the output query r of the block z — the window query on the hull with the multiplier W of the line rem(r, s) from the origin to its depth |
| `ConvAttachedDef` | `conv_attached(S, z, U, W, I₁, I₂, k, s, g)`: the input list with the (2k − 1)s output queries attached, reading the convolution coefficients of the word, then the 2ks power queries of the ratios W/U reading zero |
| `ConvRatioDef` | `conv_ratio(S, z, U, W, ι)`: the ratio weight of a site v of the block z — W at the line ι(v) over the square of U at that line, in the field of z |
| `LocalScaleDef` | `local_scale(H, p, κ, b, N, S)`: S is the local limit system of H at p with the scale κ / b, at a positive scale index b ≥ N and κ > 0 |
| `ConvScoresDef` | `conv_scores(g, ρ, m)`: the scores of the lines, j ↦ (j + 1)(2m + j) · g · ρ / 2, the σ of the multipliers |
| `WindowLevelsDef` | `window_levels(S, U, W, σ, b, h, m, ρ, s)`: U(j) is a multiplier of valuation σ(j) / (2b) on the s + 1 lines and W(j) one of valuation (σ(j) − h(m + j)ρ) / b on the s active lines |
| `TwoSectorsDef` | `two_sectors(I₁, I₂)`: I₁ is nondegenerate, I₂ lies above it, and the two have the same width |
| `HullSectorDef` | `hull_sector(I₁, I₂, J)`: J lies within the hull of I₁ and I₂ and the cone of J holds the sum of a momentum of each cone at a common radius |
| `ConvGridDef` | `conv_grid(h, g, ρ, m, s)`: the spacing exceeds twice the height, the step is positive, and the first index and the line count are positive |
| `ConvRangeDef` | `conv_range(l, u, d, m, s, ρ, h, g)`: the step is below the mesh d, the lines (m + j)ρ clear l and u by a step, and 2hu ≤ gρ |
| `WindowBlockOnDef` | `window_block_on(S, z)`: the block z carries a tensor functional, a window ring, a finite abelian group and lifts at its valuation with its modulus |
| `BlockLevelsDef` | `block_levels(S, z, U, W, k, s, m, g, ρ, h, b)`: at the block z the input multipliers are nonzero of negative valuation −σ(j)/(2b) and the output multipliers nonzero of valuation −(σ(j) − h(m + j)ρ)/b, σ the scores |
| `UltraWindowDef` | `ultra_window(S)`: the filter of S is an ultrafilter and, with its fields, valuations and prices, a probe limit system |
| `IntegralValuedDef` | `integral_valued(K, ν, γ)`: ν is an ultrametric log-absolute value on K and γ a nonzero element of K with ν(γ) ≥ 0 |
| `PowerCorrectionDef` | `power_correction(k, B)`: B corrects every row of exponents p ≥ q on 2k inputs over a field of rational functions — an integral table on the words of the row writes γ^gain times the column of power-query entries as the sum over the words (the body of `ExtractionRow` at its B) |
| `ConvEnvelopeDef` | `conv_envelope(g, s, σ)`: the envelope of the s + 1 input lines at the spacing g with the scores σ — at the scaled radius x, the positive part of the largest (j + 1) · g · x − σ(j) |
| `ConvDensityProfileDef` | `conv_density_profile(b, E)`: the density profile of the envelope E at the scale index b, E(2bξ(1)) / (2bξ(1)) |
| `ConvOutputEnvelopeDef` | `conv_output_envelope(b, g, s, m, ρ, h, σ)`: the output envelope of the s active lines — the positive part of the largest (j + 1) · g · bξ(1) − σ(j) + h(m + j)ρ, divided by bξ(1) |
| `ConvRectangleDef` | `conv_rectangle(b, h, J, l, u)`: the window rectangle of height h over the cone of J between the radii l and u, read at b times the momentum |
| `ConvResidualDef` | `conv_residual(Q, V)`: the positive part of Q − V, the output depth left after paying for the rectangle |
| `ConvStripDef` | `conv_strip(k, I₁, I₂, b, h, l, u, η)`: the strip of the input i — the charge 4h on the momenta whose scaled radius lies between l / 4 and u and whose scaled momentum leaves the input's sector narrowed by η |
| `ConvRampDef` | `conv_ramp(k, Dp, B, V, P)`: the ray of profiles — at the parameter t the input slots carry t · (Dp + B(i)) and the output slots V + t · P |
| `ConvSlotSectorDef` | `conv_slot_sector(k, I₁, I₂)`: the sector of the slot i of the ray, the input's sector below 2k and the hull from 2k on |
| `ConvProfileProbeDef` | `conv_profile_probe(S, I, G)`: the probes of the ramp G on the sectors I — at the parameter t and the index z, the profile probe of G(t, i) on I(i) |
| `ConvSampleRampDef` | `conv_sample_ramp(a, G, τ)`: the sample r of the slot i, the profile at the parameter 0 raised by r · τ and truncated at the profile at 1 / a |
| `ConvAdjustedEnvelopeDef` | `conv_adjusted_envelope(a, G, τ, n, i)`: the positive part of the largest of the n samples of the slot i, the sample r lowered by (1 − a) · r · τ |
| `FreshContextDef` | `fresh_context`: field_ops(A) → num → (num → set(num)) → (num → prod(real, real)) → cone_context(A) |
| `FreshQueriesDef` | `fresh_queries`: field_ops(A) → group_ops(num) → (num → prod(real, real)) → (num → A) → (num → num → A) → A → (num → real) → num → num → cone_context(A) |
| `ConvFreshDef` | `conv_fresh`: the fresh context of the block z of the window system S with k inputs on each of the sectors I₁ and I₂: the 2k fresh variables over the field of the block, each with the residue ring of the block as its alphabet and the sector of its input as its sector, tapped at the origin and nowhere else |
| `ConvReadingsDef` | `conv_readings`: the readings of the slots of the block z of the window system S with k inputs on each sector: the input slot i below 2k reads the letter i of a word, and the output slot 2k + m reads the convolution coefficient m of the word over the ring of the block |

## Members

The [open statements](cards.go) are marked in the table.

| Member | Statement |
|---|---|
| `MultidegreeBlockActionCompensated` | In a window system fix the input sectors and query lines. On one large set of indices, take any positive number of copies, any block of total degrees, a cut above all the degrees and a rear radius above all the depths. At each depth a finite set Q contains every label supporting a nonzero coefficient. Unpacking the power legs in copy order identifies Q bijectively with the tuples of weak compositions of the input degrees. Integral changes of the copies of each input act by isometries on every line. Using the same changes on all lines, integral maps at the remaining sites compensate the action at any selection of lines in both directions. — card |
| `MonomialActionProductSpan` | At a price system above p, over a number field that contains a root of p of order e, index the labels of a finite set by the tuples, over N inputs, of weak compositions into n parts of a degree for each input. The integral changes of the n variables of each input, chosen independently, act on these labels by the product of their actions on monomials, and every matrix unit is a linear combination of these actions with coefficients of scalar value at most the sum over the inputs of the bound for one input on the monomials of its degree. — card |
| `MultidegreeBlockNearValue` | Take n copies of N fresh inputs with their queries from the origin on s lines, and keep a total degree for each input and line on its n power legs. The block of every choice of degrees is a context whose value at a radius is at most n times that of one copy, and at a fixed radius, for every large n, the block of some choice of degrees keeps n times the value of one copy up to an error that is small for each copy. — card |
| `MultidegreeBlockDensity` | In a local limit system take n copies of N fresh inputs with their queries from the origin on s lines of distinct positive depths, each at a positive score. The blocks that keep nearly n times the value of one copy have, for every input and line, a total degree per copy near the degree density of that line for that input: the negative of the derivative, in the score of the line, of the capacity of the join of the queries of the input, the integral of the inverse radius over the momenta of its sector at which that line is the highest and positive. The closeness holds at all large radii on a large set of indices, for every number of copies. — card |
| `ConvexIncrementNoRise` | If the increases along a ray are uniformly bounded above in the ultrafilter order, its chords at one force the cost there to be at most the initial cost. |
| `MeshLimit` | Two comparisons through a common query cost on each sufficiently fine mesh imply the logarithmic bound along the iterated ultrafilter. |
| `DiagonalMean` | For an integral valued γ and any bijective labelling of the composition tables, the diagonal weights, γ to the sum of the column gains, are nonzero and their mean logarithm is at least $nν(γ)$ times the column gain bound of `CompositionMinGain`. |
| `BackedRestriction` | A simultaneous restriction on scaled terms passes to the sum with common rear words. The diagonal on the sum reads the even coordinates of the paired labels. |
| `BlockGain` | Given a restriction onto the block scaled on its diagonal by integral valued ratios, and compensated actions spanning the matrix units at the active sites, the difference of Gauss prices bounds the sum of the diagonal gains less the span costs. |
| `BlockLimit` | If the block loses at most $a$ per copy against the input and the source gains at least $d$ per copy over that block at every high truncation, the cone value increases by at least $d-a$. The block and copy count may depend on the radius. |
| `CorrectionFactor` | For an integral valued scale, correcting the two degrees raises the extracted power by at most the sum of the corrections, and an integral inverse power of the scale cancels the excess. |
| `SeedEntry` | The zero lift gives a diagonal seed. The query entry weighted by $γ^q$ factors into this seed, a binomial coefficient and a residual power. |
| `SeedColumn` | Multiplying the entry identities over a column separates the zero-lift factors from the binomial coefficients and the residual monomial. |
| `ExtractionRow` | There is a degree B, depending on k alone, at which the power correction holds: for every pair of exponents and every integral valued scale, one integral row over the words of the row recovers the scaled query column from the output monomials, the residual input monomials and the diagonal seed, uniformly over the lifts and query parameters. |
| `OriginEvaluation` | A single integral correction evaluates the error leg at the corrected lift, uniformly in the truncation and the retained power. |
| `QueryCost` | Adjoining the output queries and the ratio queries to the input list of a block raises its cone value by the cost of the output queries plus the seed values of both. |
| `JointQueryCost` | The joint cost of the input and output queries on the fresh context is the input cost plus the cost of the output queries on the input list; a convolution coefficient reads only the original inputs. |
| `GridMultipliers` | On a rational grid the input and output multipliers realize the scores `conv_scores(g, ρ, m)`: the levels `window_levels` of the local limit system. |
| `ProfileComparison` | For a fine enough grid and a large enough scale index, the output queries of a convolution window cost, in the limit, at most the rectangle readings on the hull plus any prescribed error; the input charge is paid for by the grid queries and the boundary strips cost at most that error. |
| `InputArguments` | The two blocks of fresh letters are admissible readings on their respective input sectors. |
| `JointArguments` | Every convolution coefficient is an admissible reading on the hull of the two sectors. |
| `LineProfile` | The positive part of a line of positive slope and positive intercept cost, divided by the radius, is a profile. |
| `DepthProfiles` | The density profile of the input lines is a momentum profile on each input sector, and so is each nonnegative multiple; no window system is involved. |
| `StripCapacity` | The capacity of the extra input profile is bounded by the angular widths of the two boundary strips times the radial charge. |
| `InputProfiles` | The scaled sum of the density profile and an input's strip is a momentum profile on that input's sector. |
| `ResidualProfile` | The residual of the output envelope over the rectangle, scaled by a ray parameter at least one, is a momentum profile on the hull. |
| `RayProfiles` | Every slot of the ray has a sector of positive width and, at every nonnegative ray parameter, a nonnegative momentum profile on it. |
| `SampleProfiles` | The profiles obtained by truncating the increase above the initial profile at each sampling height are admissible. |
| `RampReadings` | At either endpoint the translated probes read the corresponding sampled profiles. |
| `AverageProfiles` | The adjusted envelope of a slot is a momentum profile on its sector. |
| `RampSupply` | The adjusted envelope's probe at a slot is supplied by the list of all translated sample probes. |
| `RampApproximation` | The total capacity error of the finite approximation can be made arbitrarily small. |
| `InterpolationReadings` | The endpoint profiles, samples and adjusted profiles admit simultaneous readings. |
| `ReducedReadings` | The slots of the ray are read on one large set of blocks, for the full list, the input slots, and the reduced list whose output slots carry a profile on the hull. |
| `CoefficientSupply` | The input profiles supply the reduced output reading on each sum of products along a convolution diagonal. |
| `FreshCapacity` | The cost of reading independent fresh input coordinates is the sum of the separate capacities. |
| `InputDefects` | The defect of an input slot at the ray parameter t against its probe at 0 is at most t times the capacity of the density profile plus t times the capacity of its strip. |
| `OutputDefects` | The defect of a slot at t against the reduced list is zero on an input slot and the capacity of the rectangle on the hull on an output slot. |
| `UnitSupply` | At the ray parameter 1 the attached list of profile probes supplies every input query and every active output query of a block. |
| `GridSupply` | The joined input lines, including the guard, supply the radial input profile. |
| `RectangleSupply` | At the ray parameter 0 the 2k − 1 rectangle probes on the hull, read at the convolution coefficients, supply every probe of the ray. |
| `QueryGain` | At a fixed grid, beyond a threshold on the scale index, on every local limit system with the levels of the scores the output queries of a block cost at least the window gain up to an arbitrarily small error, along the filter. |
| `BlockSites` | The multidegree block of a window block is a cone context whose sites are `conv_sites`. |
| `BlockLevels` | The multidegree block has an index of its active lines inverse to `conv_depth`, and from a threshold on every level keeps the degrees below it and backs the block on `conv_sites` by a nonzero tensor. |
| `DensityBlock` | At a radius beyond the last depth, one multidegree block keeps the rear value of the input list up to $a/4$ per copy and, from a level on, falls short of the copies of the attached list by the gain less $a/2$ per copy. |
| `MultiplierRatio` | At a site of an active line, `conv_ratio`, the output multiplier over the square of the input multiplier, is a nonzero scalar of valuation $h(m+ι(v))ρ/b$. |
| `DensityGain` | The diagonal contribution on the block is bounded below in terms of the two input densities. |
| `RestrictionPrice` | At the level of a block restriction, the copies of the attached list exceed the multidegree block in backed value by the gain less $a/2$ per copy, through the determinant estimate at the price data of the active sites. |
| `BlockPrices` | The price data of a multidegree block at its active sites: the price functional, the sites in the plane, the label tables, the compensated isometric actions, the span bound, and the sum of the corrected site gains above the gain less $a/2$ per copy. |
| `QueryEvent` | Along the filter of a local limit system with the multipliers of the levels, the gain of the convolution window is below the cost of its output queries plus the loss: the window data, levels, contexts and seed budget of a block hold on one large set, met with the density and action events. |
| `BlockRestriction` | The backed tensor of a cut block of n copies restricts, at some level of the copies of the attached list, to the diagonal action by the ratios to the summed gains of the decoded exponents: the single-copy restrictions are multiplied, projected to the multidegree and passed through the sum against the rear words. |
| `QueryVariables` | The attached list of a block has the variables of its input list, as do the copies of the two lists and the copies of the input list cut to a multidegree block and a level. |
| `TruncatedLabels` | Valid assignments of the same variables give truncated tensors with identical sets of labels. |
| `CopyProduct` | The truncated terms of the next power of the augmented list restrict simultaneously to the products of the truncated terms of the earlier copies and of the last copy. |
| `ProductLabels` | The regrouped truncated terms of a product context restrict simultaneously to the products of the regrouped truncated terms of its two factors, for any compatible change of the two bodies. |
| `WeightProduct` | A diagonal weight whose exponent adds over copies factors through the product of the two tensors. |
| `InputLegs` | The input list of a block has `conv_leg_count` legs, and the power index of its query i sits at the depth of the line rem(i, s + 1). |
| `PowerSite` | Attaching a power query from the origin to a depth adds that depth, and no other site, to the sites of a context. |
| `DegreeProjection` | The weighted terms of the degree-projected block of copies restrict simultaneously to the weighted terms of the truncated copies, one degree test at a time. |
| `MaskRestriction` | The weighted terms of the truncated copies are tensors on `conv_sites` with common labels, so the degree projection restricts them simultaneously. |
| `SitesBase` | The sites of the input list of a block are `conv_sites`: the origin, the depths of the s + 1 lines and the rear points of the sectors. |
| `SitesAttach` | The additional queries introduce no sites beyond the prescribed set. |
| `QuerySites` | The sites of the attached list of a block, and those of its input list, lie in `conv_sites`. |
| `SingleRestriction` | On one copy of a block, the input term weighted at each active line by the ratio of the line to the gain of the row is a simultaneous integral restriction of the attached term, composed from the origin substitution, the power correction at each active line and the unscaled guard line. |
| `OriginTapLabel` | Each packed label at the origin decodes to a residue letter at every fresh input position. |
| `IntegralErrors` | For every input label one can choose integral corrections from the lifted residue convolutions to the convolutions of the lifts. |
| `AttachedLegs` | The legs, sites and label sets of the input list and of the attached list before truncation: three legs per query, the tap and coefficient leg at the origin with the residue and number labels, the power leg at the depth of the query's line. |
| `QueryLegs` | Truncation keeps the legs and sites of both lists and cuts the number labels of the power and coefficient legs to the labels below the level. |
| `QueryLabels` | The site labels of a truncated cone term pack tuples of body labels over the legs at each site, given the site map and the truncated label sets. |
| `QueryTensor` | Each truncated term is a tensor on the ambient sites with a common format for all assignments. |
| `PackedBasis` | The augmented source and the input basis at the origin are the specified sets of packed labels. |
| `OriginLabels` | At the origin each input triple records a residue and a bounded error index, with zero in the power position. |
| `OutputResidue` | Every output coefficient computed from residue letters lies in the residue ring. |
| `PackedRow` | The column formed by assigning input errors to the auxiliary queries and choosing the output errors is a valid source label. |
| `OriginRows` | Each row of the origin matrix has finite support, integral entries and columns in the augmented basis. |
| `MaskedTensor` | A coefficient array extended by zero outside the allowed labels has the specified format and entries. |
| `OriginTensor` | The integral row operation gives a tensor with the input basis at the origin and the augmented bases elsewhere. |
| `Assignments` | The attached list of a block has the assignments of its input list. |
| `SiteBasis` | On an assignment of the input list the truncated input term has the origin basis the chosen assignment fixes, and the truncated attached term is a tensor on the sites of the block. |
| `InitialEquality` | The initial stage equals the transformed tensor when their coefficients agree on the allowed labels. |
| `PositiveSites` | At a positive spacing the depth site of every line lies apart from the origin. |
| `GroupedCoefficients` | Grouping a truncated tensor evaluates its coefficient at the labels unpacked from each site. |
| `NumberCoefficients` | A truncated term whose leg labels are number labels can be evaluated using their first coordinates. |
| `NumberLabel` | A number label is determined by its first coordinate. |
| `SourceLabels` | The coefficient of the truncated attached term at labels whose origin column is a packed column is the attached list's coefficient at the number labels of its legs, and every output exponent read from the labels lies below the level. |
| `ColumnSlots` | The entries of a packed column by leg: the taps keep the source letters, the active coefficient legs are cleared, the output queries carry the convolution coefficients and the exponents, the auxiliary queries zero and the input entries. |
| `TapAgreement` | A column whose tap letters are the input word has the convolution coefficients of the word, in the residue ring and lifted to the field. |
| `EntryField` | Each entry of an admissible power query belongs to the field. |
| `ProbeProduct` | The coefficient of a list of power queries factors into the initial coefficient and the product of the query entries. |
| `InputBody` | The coefficient of the input list at the number labels of a family of site labels is the tap factor at the origin column times the product over the lines of the input factors. |
| `InputArity` | The input list of a block has the 2k inputs as its variables. |
| `AttachedSites` | The sites of the attached list by triples: the input legs keep their sites, and each output or auxiliary query has its tap and coefficient leg at the origin and its power leg at the depth of its line. |
| `ListProduct` | If a nonzero initial coefficient forces the tap letters, the attached list contributes the product of the specified query factors. |
| `AugmentedBody` | The augmented coefficient separates into the input coefficient and the two products for output and auxiliary entries. |
| `AugmentedEntry` | The selected source entry is the product of the three blocks of query factors. |
| `InputFactors` | The input, output and auxiliary factors lie in the field and give the prescribed initial line factors. |
| `ActiveEntries` | On a column whose tap letters are the input, the output power of an output query is the corrected sum of its entries over the exponents below the level. |
| `RowSum` | Before any active line is processed, the tap factor times the product of the line factors of a word is the sum over the row of its origin label of the weight of each choice times the coefficient of the attached term at its column. |
| `StagesStart` | Before any active line is processed the stage tensor of a block at an assignment is the transformed tensor: the origin basis at the origin, the labels of the attached term elsewhere, and on each word the row sum of its origin label. |
| `MultiplierUnits` | The modulus of a block and the lifts of the letters of an assignment of its input list are scalars of the window field. |
| `DistinctDepths` | Different line indices give different positive depths for positive spacing. |
| `SlotIndex` | The position of a power in a query triple lies in the corresponding group of legs. |
| `StageTensors` | At the depth of a line the labels of the truncated input and attached terms are the packed words on the legs at that depth, each leg with the alphabet of its level. |
| `LineData` | At an active line the correction ratio is integral valued, the input multiplier and the modulus lie in the field, the depth is a site of the block, and the label table and the residual exponents are finite and supported on the inputs. |
| `StageLabels` | The packing of a residual exponent and a word of the row of a label of an active line is a label of the stage tensor at the depth of the line. |
| `StageFormat` | The stage tensor is a tensor on the sites of the block: corrected labels at the origin and the first t active depths, attached labels elsewhere, and the origin part times the line factors, all in the field, as its coefficient. |
| `PowerFormat` | Two consecutive stage tensors are tensors on the sites and differ only at the depth of the line switched on, where the later one carries the label table of that line. |
| `ActiveRows` | At the depth of an active line a word of the stage tensor after the line carries the row data of the power restriction: the exponent read off the origin label, the lifted inputs, a common scalar, and the coefficients of the two stages. |
| `PowerRestriction` | Two tensors over a field that agree away from one site, whose coefficients at the site carry the power of an integral valued factor at the gain of a row and the columns of power query entries, restrict simultaneously through the table of the power correction. |
| `GuardStep` | The stage tensors before and after the guard line form a simultaneous restriction: only the guard depth changes labels, to a subset, and the coefficients agree on retained words. |
| `StagesEnd` | After every active line is processed the stage tensor of a block at an assignment is the weighted input tensor: the labels of the truncated input term at every site, and on each word the product over the active sites of the weights of the word times the coefficient of the input term. |
| `WindowIncrement` | In a rescaled limit system of a positive scale take 2k independent fresh ring inputs with only their taps at zero, k in each of two separated sectors of equal slope width. Let J be a hull sector of the two: within their hull, containing the directions of all sums at equal radii. Read on each coefficient of the product the window of height h on J between radii l and u, with floor zero elsewhere. The joint cost of the 2k − 1 readings is at least twice the smaller input mass times h · log(u / l) times the mean of the lesser of two independent sums of k exponentials of mean one, which is k · (1 − binomial(2k, k) / 4ᵏ). |
| `FreshPlacedValue` | Placing one leg per independent letter at prescribed sites gives the sum of the individual sector widths weighted by the logarithms of the alphabet sizes. |
