# marked_system — packets on the tree of multiplication gates of the double window, their markers, alphabets and shadows, and the saturation of their outputs

A row of a test can be read indirectly: build an auxiliary value as the output of a tree of multiplication gates, tap its difference with the row, and supply jets on it by marking the leaves of the tree. How much less does it then cost to tap the outputs? The chapter sets up the objects in which that question is asked for the tree of the double window, and answers it at equal depths: before any marker a tap of an output costs its whole capacity, markers added by completing periods are paid for by digits added to the leaf alphabets, and after any number of levels the cost of tapping every output through one depth, together with its prefix, is the capacity up to a negligible error. Everything is at a calibration integer G that tends to infinity with the fields, the width and the height fixed; a negligible error is one below every fixed power of 1/G, and a card states it as such a power for G large.

**Scales.** `calibration_batch(G)` is the batch size, the reciprocal of the slack rounded up; `calibration_pitch(G)` the pitch of the sectors; `calibration_depth`, `calibration_prefix_top` and `calibration_marker_top` the powers 6, 250 and 300 of G; `calibration_prefix_levels(G)` the number G⁴⁰ of prefix levels; `calibration_error(G)` the tolerance that a definition fixes. `prefix_modulus(F, L)` is the modulus of a prefix tap at the level L for a finite set F of primes and `prefix_average(G, ·)` the mean over the prefix levels. `CalibrationScalesOrdered` puts them in order.

**The tree.** The tree of the double window at a height x has the near leaf 0 on one side of its root and M far leaves under a complete binary tree on the other. `root_sector`, `gate_child`, `far_sector` and `leaf_sector` give every node its sector, the children of a gate at the slopes plus and minus the pitch from the middle of the gate; `tree_term` is the tree as a term of literal gates and `far_gate` its far side as a term of gates in finite groups. `TreeSectorShares` says that every least share is one half up to a multiple of the pitch and that every node has the mass of the root up to a multiple of its square.

**The batch ring and the digits.** An output is a vector of a batch of integers of the coefficient field E (`batch_vectors`), an element of the ring of polynomials modulo the power, of the batch size, of the variable less a shift; `batch_coordinates` and `batch_structure` write that ring in integer coordinates and `batch_apply` applies the matrix of a leaf. `batch_ring_on` packs the hypotheses on the shift, the matrices and the set of slopes allowed for sector ends. A digit frame (`digit_frame`, `AuxiliaryPrimeFrame`) chooses an auxiliary completely split prime, a nonzero shift of order one at the active primes and the numbers of digits; `raw_modulus`, `raw_width` and `raw_digits` are the modulus of the low digits, the residual width and the number of digits of an output at each prime, `digit_lattice` the vectors with given numbers of zero digits (`OutputDigitLattice`), and `raw_alphabet` what the alphabet of a leaf must be before any marker: in bijection with the digit strings of the leaf through its matrix, with its size, its bound and its root mean square (`alphabet_rms`). `LeafAlphabetsExist` gives the matrices and the alphabets.

**Packets.** A value of the record `tree_packet` holds the letters of the leaves with the vectors they carry and a list of markers, each a leaf, a label of the Galois group and a nominal output band (`tree_packet_on`). Its frame is a test without readings in which the leaves are tapped at the origin and fresh variables with ordinary taps at fixed sites make a literal output: `packet_shadow` lists what such a frame must satisfy, in every rescaled limit system and wherever the leaves are at hand (`cone_adjoin`), `PacketShadowExists` gives one, and `packet_frame`, `packet_output` are chosen ones. `packet_test` adds the markers as windows on the leaves, and `MarkedLeavesSupply` says that markers on several leaves supply on the output the jet whose order is their number, at a top a fixed factor below theirs. Its field E is fixed before the calibration integer and its rescaled system after it, so it spells the frame of jets out, `jet_frame_of(Z, V, κ, p, O, E, σ)`, a value of the record `jet_frame(D)` of the family `arithmetic_jet`. A rescaled limit system of positive scale that induces W on a Galois number field E unramified at p is read in such a frame, from a reference place that cuts the integers of E in W and whose Frobenius element in E is any element of the Galois group that acts on the integers as the p-th power modulo W (`JetFrameAtPrime`).

**Collections, output tests and the net cost.** `window_test_join`, `window_test_pile` and `window_test_taps` put tests side by side and add taps; `packet_pile` is a collection of independent packets, `pile_output` the output of one of them and `packet_reading` the collection with an output test, a list of taps of letters of the outputs at given depths. `output_test_on` is the admissible class: literal taps of linear forms of the outputs and taps of their images in finite modules over a given set of primes, the maps being allowed to mix the packets. `packet_capacity` is the capacity of the markers of a packet and `packet_net_cost` the net cost of an output test under a zero-scale cost: the background and the marker capacities subtracted, per packet, in units of the batch size and the mass of the root sector.

**Saturation before marking.** The joint reading of one gate is bounded through the power indices of queries on its inputs. `fresh_queries` is the context of fresh inputs with their queries from the origin on several lines, `cone_copies` puts copies of a context side by side and `multidegree_block` keeps a total degree for each input and line. `MultidegreeBlockActionCompensated` says that the integral changes of the copies of each input act on the power indices of every line by isometries, and that the action at selected lines is undone by integral maps at the other sites: the compensation the determinant bound of the family `window_penalty` asks for, for several inputs read on several lines at once. `MonomialActionProductSpan` gives its other hypothesis, the matrix units of a grouped leg as combinations of the product actions with a bound summed over the inputs; `MultidegreeBlockNearValue` and `MultidegreeBlockDensity` choose the degrees, a block that keeps nearly the value of the copies, whose degree per copy for each input and line is near the degree density of that line in the join of the queries of the input. `WindowIncrement` estimates the joint reading on separated sectors of equal slope width. Their angular masses may differ, so the estimate uses the smaller mass. In the field descent card `GateConvolutionSaturation`, the two vector codings may also differ. The test keeps the original sectors and only the comparison inside the limit system uses the narrower sectors. Thus the new endpoints need not belong to Θ. `TreeDeficitRecursion` carries a deficit from a gate to its children on a context of fresh leaves (`fresh_context`), and `TreeConvolutionSaturation` is the resulting bound for the fixed tree. `RawPacketSaturation` is the saturation of a raw packet (`packet_raw`): a tap of its output through any depth up to the marker top costs the degree times the width times the depth up to a negligible error.

**One gate in the common frame.** The two inputs live on $C_1,C_2$ and the gate takes the fragment on $J$. The test in `FreshGateTest` uses the coordinates and their raw product as three legs at the origin. Its mask reads the product across $J$ with type the hull of $C_1,C_2$. All the endpoints come from those three sectors. The extra leg records only values attained by the product. `FreshProductMask` uses the two coordinate taps to supply this leg even in the presence of the mask. Both steps work for any map of the two input carriers into the output carrier. Biadditivity enters when forming the circuit gate.

For the comparison with the circuit, take a supplied reading that realizes the fragment. Exchange this reading with the mask. The mask on the original pair costs at most the mask after the reading, where the latter cost agrees in the limit with that of the fragment tap (`GateMaskCost`). This is the direction needed for a deficit upper bound. At zero height the test with a constant zero mask top is its own move to zero.

**The angular estimate.** `TreeGateSectors` first bounds the angular change per edge. For fixed depth all slopes are then bounded in absolute value by $s=8(n+2)\eta$. The arctangent estimates give room in the parent for the interval of width $(1-16s)\eta^2$ about its central slope. Apply `GateChildSubsectors` and integrate the vertical support on the two resulting intervals. Their slope widths agree and their masses are each at least $(1-152(n+2)\eta)$ times the root mass for $0<\eta\le 1/(512(n+2))$.

**From one gate to the root.** Write $w$ for the root mass, $Q$ for the size of the field, and $m=2N\le k$ for the output length of a gate. The divisibility of $k$ gives both inputs length $N$ (`TreeVectorGates`). Take the constant $c\ge 1$ from `TreeGatePitch`, which uses the card `TreeSectorShares`, and put $\delta=c\eta\le 1/8$. The mass of the gate is at most $w$, the selected input masses are at least $(1-\delta)w$, and both least shares are at least $1/2-\delta$. Thus the loss in logarithmic length is at most $8\delta$. The remaining length is nonnegative because the ratio $(1/2+\delta)/(1/2-\delta)$ is at most $2\le Q$.

Subtract the lower bound of `GateConvolutionCost` from the capacity at height $v$. Since $\sqrt m\le k/\sqrt k$ and $\log Q\ge\log 2$, `GateConvolutionDeficit` bounds the deficit by

$$
v(1+8/\log 2)c w k\log Q (1/\sqrt k+\eta).
$$

Each fresh leaf has zero deficit. The card `TreeDeficitRecursion` passes three times the height to each child, so the far subtree contributes a geometric sum with ratio six. The root contributes once, giving the factor $1+3(6^n-1)/5$ in `TreeDeficitBound`. When $n=0$ the two root inputs are already leaves. Apply the single gate estimate directly to those leaf tables. Only the entries at 0 and 1 are prescribed.

**Steps and levels.** `packet_step` is one step: new markers, and on each leaf the old vectors times a multiplier plus digits. `PacketStepComparison` says that a step with a completely split prime whose added bands complete the periods does not lower the net cost of any output test. A level of a schedule of the family `phase_schedule` is the sequence of steps `packet_level`, with the markers `filler_markers` and `symbol_markers` and the multiplier `level_multiplier`; `packet_built` iterates levels from a packet. `packet_level`, `symbol_markers` and `packet_built` take the double window as one value 𝒲 of the record `double_window`; a statement that binds it reads its base field, host field, width, Frobenius class and offset as `𝒲.base`, `𝒲.host`, `𝒲.width`, `𝒲.frobenius` and `𝒲.offset`. `PacketLevelExists` takes a packet through a level, `LevelMultiplierLength` gives the multiplier of a level as a rational integer with its rounding kept, `LevelAlphabetWidths` the size, the bound and the root mean square of the alphabets after whole levels in terms of the residual width and the lengths of the markers (`packet_length`), `PacketLevelComparison` the comparison with the collection truncated by a level, and `PacketOutputCalibration` the cost of all outputs at one depth with their prefixes, uniformly in the prefix level.

**Costs of collections.** Two tests side by side cost the sum of their costs (`WindowTestJoinCost`), and a pile the sum of the costs of its tests (`WindowTestPileCost`): neither the background of a collection nor the collection with its markers reads the order of its packets. A collection with an output test whose taps each read the packets of one of two parts, interleaved in any way, costs the sum of the costs of the two parts (`PacketReadingSplitCost`). `literal_vector` is the vector a letter of the literal encoding stands for, the inverse of `literal_code` on the letters of vectors: the encoding gives different vectors of a batch of integers of a number field different letters (`LiteralCodeInjective`), so the vector of the letter of a batch vector is the vector itself (`LiteralVectorOfCode`).

**The shape of taps and piles.** The tables of taps of one test at two families of depths are one move apart (`WindowTestTapsMoved`), and a table of taps has the fields of its test but for the legs the taps add (`WindowTestTapsFields`). A pile of tests without masks has no mask (`WindowTestPileMasks`), so a pile of packets has none (`PacketPileMasks`), and the windows of a pile of packets of the tree with shadow frames read legs of the pile (`PacketPileWindowLegs`).

## The comparison for raw packets

The proof of `RawPacketSaturation` uses `TreeConvolutionSaturation` on the residue fields. The realization and continuity arguments use the cards `TermStandardEvaluation` and `TermPathContinuity`. In the limit system realizing the zero-scale costs, `RawPacketCurves` constructs two convex costs for the packet. The quotient bound at zero comes from `RawPacketZeroComparison`. The other cost at zero has a lower bound from the independent residue fields. Combine these estimates with `RawPacketUpperBound` for the literal reading and apply `RawPacketGradientComparison`. The proof includes height zero, where both comparison points coincide. The two readings to compare are a truncation of a product and a coefficient of a polynomial product. A carry can change a high digit of the former. We isolate all the terms that can cause this change and show that the inputs already supply them at the depth at which the digit is requested.

The head of the comparison is stated in the chapter's vocabulary. Past one threshold `RawPacketZeroComparison` produces a `zero_scale_realization` of the label's literal quotient with the budget $S(C_f+\eta)$, together with the absence of markers and the positivity of the root mass. `RawPacketCurves` reads a `raw_prime_frame`, a `zero_scale_realization` and `tree_shares` at the pitch and gives the two convex curves: the quotient tree of the realization and the convolution trees of the active primes are numbered on one fresh context (`RawPrimeWindows`), the residue data at each prime is the slot data (`digit_quotient`, `digit_grades`, `digit_truncations`, `residue_codes`), which `RawPrimeSlotData` supplies in that form and `RawPrimeReadings` and `RawSlotLabeledBounds` read. `RawPacketGradientComparison` takes the curves as `RawPacketCurves` gives them and carries their agreement far along the gradient back to the two net costs at gradient zero. `RawPacketSaturation` assembles the realization, the curves, the uniform scale of the constants and the gate shares (`tree_shares`, from `TreeSectorShares` at a small pitch) and cites it; `PacketLeafSectorsOrdered` states the strict order of the leaf sectors once.

Write $d_E$ for the degree, $r$ for the number of gates above a far leaf, $q=2^r$, $N$ for the batch size, $\eta$ for the pitch, $\omega$ for the width of the root sector at unit depth and $w$ for the raw width at the given index. Set $S=N\omega$ and $W=d_E w$. Use `WindowZeroCostRealization` to choose a single system over two realizing the zero-scale cost of all admissible tests. Compare costs in its ultrafilter order. Every construction below is finite for the fixed calibration integer. Its size may depend on that integer. Apply `CalibrationPitchSmall` with a threshold small enough for both `TreeSectorShares` and the leaf capacity bound. Take the calibration integer large enough also for the field estimate at the fixed tree depth. The batch is nonempty and the root width is at least $\eta^2/4$, so $S>0$.

### The filtered batch ring

In $R=\mathcal{O}_E[T]/(T^N-\delta)$ let $m_P$ be the number of output digits at $P$ and retain the primes with $m_P>0$. By `RawDigitsSupport` each retained prime lies over the auxiliary prime or a prime of the fixed set. `RawActivePrimes` gives the finiteness of this set and the order one of the nonzero shift at each of its primes. Use `batch_product` for multiplication in $R$. For a retained prime write $I_j$ for `batch_digit_ideal(E, P, N, j)`, the set of vectors whose nonzero entries satisfy $N\operatorname{ord}_P(v_i)+i\ge j$. By `BatchDigitIdealZero` we have $I_0=R$. Every integral nonzero coordinate has nonnegative order, since its principal ideal has natural exponents. The valuation inequality gives closure under addition and subtraction in `BatchDigitIdealAdditive`. Each coefficient product contributes at index $i+k$ or at $i+k-N$ with an extra factor of $\delta$. Since $\delta\ne0$ and $\operatorname{ord}_P(\delta)=1$, both contributions have weight equal to the sum of the input weights. In particular $I_a I_b\subseteq I_{a+b}$ by `BatchDigitFiltration`. Taking one input from $I_0$ gives absorption on both sides in `BatchDigitIdealMul`. By `BatchProductAdditive`,
$$
vw-v'w'=(v-v')w+v'(w-w').
$$
Each summand belongs to $I_j$ if both differences do. Thus multiplication descends to every truncation by `BatchProductCongruence`.

Write $j=tN+s$ with $0\le s<N$. By `number_field_places.OrderThresholdPrimePower` the entry at coordinate $i$ must lie in $P^{t+1}$ for $i<s$ and in $P^t$ for $i\ge s$. Only the condition at $s$ changes on passing to $I_{j+1}$. Since $\delta$ has order one, $c\delta^t$ at coordinate $s$ reaches weight $j+1$ exactly when $c\in P$ by `number_field_places.UniformizerPowerLevel`. Thus the map $c\mapsto c\delta^t$ from $\mathcal{O}_E$ to $P^t/P^{t+1}$ has kernel $P$. It induces an injection of the additive group of $k_P$ into this layer. To see surjectivity take the ideal $J=P^{t+1}+(\delta^t)$. Its exponent at $P$ is at most $t$ since it contains $\delta^t$, and at every other prime it is at most zero since $P^{t+1}\subseteq J$. Hence $P^t\subseteq J$. This is `number_field_places.PrimePowerLayerRepresentatives`. At level $j$ subtract the corresponding lift at coordinate $s$, as in `BatchDigitLayerRepresentatives`. Every other coordinate of weight at least $j$ has weight at least $j+1$, since its index differs from $s$ modulo $N$. Thus an integral lift of $c$ times $T^j$ identifies $c\in k_P$ with a class in $I_j/I_{j+1}$. On monomial lifts `BatchDigitLiftProduct` handles the carry at degree $N$ and `BatchDigitLiftAdd` gives the exact multiplication law at indices $a,b$. By `BatchProductFilteredCongruence` with $k=1$, the first input error times the second factor and the first lift times the second error lie in $I_{a+b+1}$. Thus the same formula holds on classes for every choice of representatives by `BatchDigitGradedProduct`.

By `number_field_places.ResidueFieldCoding` we can number the elements of $k_P$ by natural numbers and transport the field operations along this numbering. The reduction map $\rho$ to the numbered field still preserves addition and multiplication and has kernel $P$. Restrict the residue map to a finite subset on which it is injective with the same image. This gives a complete set of integral representatives of cardinality $N(P)$ by `number_field_places.ResidueRepresentatives`. By `BatchDigitUniqueLayer`, exactly one representative at level $j$ gives a difference in $I_{j+1}$. `BatchDigitExpansion` iterates this choice. For uniqueness, add the last lift back to a longer remainder and apply `BatchDigitIdealAntitone` to restrict it by one digit. Conversely `BatchDigitSynthesis` forms an integral vector from any string of representatives. Its remainder after removing the prescribed terms is zero. This gives a bijection of sets between $R/I_L$ and $k_P^L$ for $L\le m_P$. Only the map on a single layer needs to preserve addition.

Number the padded digit strings using `BatchDigitClassifier`. For two vectors with the same string, subtract the two remainders to see that their difference lies in $I_L$. Conversely if the difference belongs to $I_L$, subtract it from the remainder of the first vector. This gives an expansion of the second with the same string, hence the same code by uniqueness. The resulting code has finite image. For this single ideal, `BatchAdditiveQuotient` and `BatchQuotientProductGate` at the digit ideal give the two operations of `BatchDigitQuotient`. The quotient map is additive even though our numbering used a choice of digits. By `BatchDigitSubgroup`, the image of $I_j$ is a finite abelian subgroup of this quotient and its inclusion is a homomorphism. Indeed the image of zero is idempotent, so it is the identity, and subtracting a representative from zero realizes the inverse.

Use the given label $f$ as the class map for all primes at once. Put $J=\bigcap_P I_{m_P}$. A tuple of local codes determines $f$ since a difference in every local kernel belongs to $J$. Outside the finite support every integral difference already lies at level zero. Thus the image of $f$ is finite by `BatchDigitLatticeFiniteImage`. To check closure under addition and congruence of products, include a level-zero test at a prime above $p$. This checks integrality even for empty support. The other tests are the individual digit bounds, as in `BatchDigitLatticeCongruence`.

Choose one representative for each label. Adding or multiplying the representatives and applying $f$ gives operations on the labels independent of the choices, by `BatchAdditiveQuotient` and `BatchQuotientProductGate`. The distributive laws descend from the batch ring. By `RawPacketLiteralQuotient` the resulting literal quotient satisfies $\varphi(\operatorname{coords}(E,v))=f(v)$ for every integral batch $v$. This identity fixes the leaf labels as well as the output label.

Use the simultaneous quotient $Q=R/J$ at every prime. Fix $P$ and put $A_j=f(I_j)$. These subgroups still contain information from the other primes. For $j<m_P$ the inclusions $J\subseteq I_{m_P}\subseteq I_{j+1}$ let us factor the shorter class map at $P$ through $Q$. The resulting surjective homomorphism $\tau_{j+1}:Q\to R/I_{j+1}$ is `BatchDigitTruncation`. Two lifts of coefficients at level $j$ have the same image under the shorter class map exactly when the coefficients are congruent modulo $P$. Thus the lift induces an injection $\iota_j:k_P\to R/I_{j+1}$, additive by the coordinate formula. This is `BatchDigitLayerEmbedding`.

For $x\in A_j$, subtracting a suitable lift from a representative of $x$ gives an element of $I_{j+1}$. Hence $\tau_{j+1}(x)$ belongs to the image of $\iota_j$. Define $\pi_j(x)$ as its unique preimage. To check additivity apply $\iota_j$ and use the additivity of $\tau_{j+1}$ on $Q$. This gives `BatchDigitLeadingMap`. The single digit is read only on $A_j$. The full quotient has the truncation map at every level. `BatchDigitLayerMaps` gives the three maps together with $\tau_{j+1}(x)=\iota_j(\pi_j(x))$ on $A_j$.

Take $x\in A_a$ and $y\in A_b$ with $a+b<m_P$. Choose integral lifts of their leading coefficients. The product of the representatives is congruent modulo $I_{a+b+1}$ to the lift of the product, by `BatchDigitGradedProduct`. The inclusion $xy\in A_{a+b}$ follows from `BatchDigitFiltration`. Reducing the coefficients by $\rho$ then gives $\pi_{a+b}(xy)=\pi_a(x)\pi_b(y)$ by `BatchDigitLeadingProduct`. In `RawPrimeSlotData` choose these maps for all levels of $P$ together with a coding for each vector length. When $a+b=m_P$ only the inclusion is needed. For $l>j$, the inclusion $I_l\subseteq I_{j+1}$ gives $\tau_{j+1}(A_l)=\lbrace 0\rbrace$.

The prime powers at each coordinate are pairwise coprime across primes by `PrimePowersComaximal`, so `ideal_factorization.ChineseRemainder` at each coordinate gives the joint bijection. `BatchDigitCRT` gives a solution for arbitrary prescribed vectors at the active primes. By `BatchDigitClasses` the solutions form a single coset of the digit lattice. At leaf $l$ apply it to the **transformed** vector $v_l$ obtained by applying the matrix to the decoded letter. Every such vector is integral by `RawLeafIntegral`. Indeed, the embedding count equals the positive degree, so choosing one embedding in `BatchRingOnDef` shows that all the matrix entries in the batch are integral. By `TreePacketOnDef` so are the decoded entries, and `BatchApplyIntegral` sums products of these integers along each row, padding with zeros outside the batch. By `RawAlphabetDef` and injectivity of decoding the transformed vectors run once through the classes at lengths $L_{l,P}=m_P/q_l$, with $q_l=2$ at the near leaf and $q_l=q$ elsewhere. By `RawDigitsDivisible` these lengths are integers, including at ramified primes over the fixed set. Indeed the raw modulus is a $q$th power. Its order is a multiple of $q$, and the extra $d$ digits at the auxiliary prime are also a multiple of $q$ by the frame condition. By `RawLeafRepresentatives` the synthesized local vectors determine exactly one letter. Conversely apply `BatchDigitExpansion` to each transformed letter, choosing its expansion separately at each active prime. This is `RawLeafDigitBijection`. Uniqueness is asserted only at the active slots. Counting the tuples over all leaves and using `RawLeafLogSize` gives

$$
\sum_P m_P\log(\operatorname{card}(k_P))=NW.
$$

Here the shares add to one. The same coordinate description gives the cardinality of the full output quotient.

### Transport of fragments

Let $g$ be a valid argument on $I$, $y$ a fragment on $J$ and $\psi$ a homomorphism to a finite abelian group. Since $y$ is tempered, the same tap depth works for its image. Fix a height $u$ and take an across witness $M$ for $g-y$ with floor $a$. Put $c=\min(a,u)$. The discrepancy has type $I$ and its image equals the discrepancy of the images by `ProbeLimitQuotientImage`.

Take a target across probe with floor $c$ and height $u$. Pull it back by $\psi$ with floor $c$. Restriction commutes with the pull since it changes only the port sector. On $J$ the pull lies below the source tap at $u$, which supplies the floor and determines the image at $u$. On either nonempty exterior interval it lies below the tap at $c$, hence below the tap at $a$. The comparisons hold in arbitrary extensions. Cutting at the interior endpoints of $J$, `ProbeLimitAngular` puts the entire pull below $M$. Apply `ProbeLimitOrderSupply` to obtain the pull on the source discrepancy. The floor tap at $c$ lies below this pull and is thus supplied too. Now `ProbeLimitPullReading` supplies the target probe on the image discrepancy for every $u$.

To compare two lists with different tables of inputs, first realize one list. Carry the other inputs to the endpoint and realize the second list there. The first realization carries along this second chain. Since both inclusions preserve the old variable numbers, restricting to the intermediate prefix and then to the original prefix just restricts to the original prefix. Thus `TermJointEvaluation` gives two realizations at a common endpoint.

Compare the trees one gate at a time. Project the source fragment by `ProbeLimitGateProjection`. At a gate of the target use the two children as the leaves of a single binary term with leaf indices zero and one. Suppose corresponding inputs are congruent at every real depth. Choose a common tap depth $a$ below the requested depth $H$. Applying `TermPathContinuity` with increment zero gives a positive path factor $s$. Use the same term at increment $(H-a)/s$. Its output fragments are congruent at $H$ by `GateFragmentsCongruent`. This argument uses the chosen realizations even if a syntactic subterm occurs more than once.

### The vocabulary of the raw prime and slot data

The estimates at the active primes of a raw packet (`RawPrimeTreeCost`, `RawPrimeWindows`) are stated over five predicates rather than a list of thirty conjuncts: the raw prime frame fixes the packet, its digit frame, the modulus of its low digits and its active primes; the calibrated window system fixes the rescaled limit along which the costs are read and the geometry of the tree's sectors; the dense sector angles say where the angles Θ meet the tree; and at each active prime either a convolution tree coding of the prime's digits (the groups and codes of the leaves and the gates of the tree) or, in the windows, the residue field of the prime with its convolution codes of every length. The term of the tree of gates these codings label is `tree_gate(η, n, γ, Y, β, X)`, read at the pitch of the calibration integer and the depth of the window. Two of the predicates have a generic core: `tree_sector_angles(Θ, η, n)` and `convolution_tree_codes(n, k, B, Y, X, γ, β, F, υ, χ, ψ)` state the sector-angle and the coding conjuncts for any pitch and depth, and `TreeConvolutionSaturation` is stated over them; the dense sector angles and the convolution tree coding are these cores at the pitch of G and the depth of the window of x, with the density of Θ and the group laws of the coding.

| Member | Statement |
|---|---|
| `TreeGateDef` | `tree_gate(η, n, γ, Y, β, X)`: the term of the tree of gates of depth n at the pitch η — the root gate γ into Y over the leaf 0 and the far side, whose node (a, i) carries the gate β(a, i) into X(a, i); one gate and group at every index |
| `RawPrimeFrameDef` | `raw_prime_frame(K, Θ, x, G, δ, μ, Q, p, d, T, a₁, a₂, j, M, S)`: the common frame of the estimates at the active primes — K a number-field host, (δ, μ) a batch ring on Θ, Q a raw tree packet for (p, d, M), a nonzero batch, (T, p, d, a₁, a₂, δ) a digit frame, M the raw modulus at the width index j, S the primes with a digit |
| `CalibratedWindowSystemDef` | `calibrated_window_system(H, K, Θ, V, C, p, t, Z, G, x)`: (V, Z) a rescaled limit system of H at scale zero whose window tests converge to C and whose field, valuation and price form a probe limit system, with the sectors of the tree at (G, x) of positive width and ordered at every gate |
| `TreeSectorAnglesDef` | `tree_sector_angles(Θ, η, n)`: Θ holds the ends of the root sector, of its lower child and of every far sector of the tree of depth n at the pitch η |
| `DenseSectorAnglesDef` | `dense_sector_angles(Θ, G, x)`: Θ is dense and holds the ends of the sectors of the tree (`tree_sector_angles`) at the pitch of G and the depth of the window of x |
| `ConvolutionTreeCodesDef` | `convolution_tree_codes(n, k, B, Y, X, γ, β, F, υ, χ, ψ)`: a finite field F whose vectors of k, k/2 and k/2^(a+1) coefficients Y, B and X(a, i) code by υ, χ, ψ(a, i), the gates γ and β(a, i) of the tree of depth n read as field convolution |
| `ConvolutionTreeCodingDef` | `convolution_tree_coding(x, n, B, Y, X, γ, β, F, υ, χ, ψ)`: finite abelian groups B, X(a, i) with biadditive gates γ, β(a, i) into Y, X(a, i) down the tree of the window of x, and their codes (`convolution_tree_codes`) of n digits of F at the depth of the window |
| `ResidueConvolutionCodesDef` | `residue_convolution_codes(K, q, F, W, ψ, γ)`: F is the residue field of the prime q of K, W(l) codes its vectors of length l by ψ(l), and γ(l) is a biadditive gate W(l) × W(l) → W(2l) that ψ(2l) reads as convolution |
| `ZeroScaleRealizationDef` | `zero_scale_realization(H, K, Θ, V, C, x, G, δ, μ, B, t, Z, L, X, φ, β, f, h, Y)`: the rescaled system (t, Z) of H, at scale zero with its test values and probe system, realizes the literal quotient (X, φ, β) of the label f with the leaf test L of the packet's frame, the reduced tree formed with the quotient at its root and its cost on the leaf test at the depth h below Y |
| `TreeSharesDef` | `tree_shares(η, ε, n)`: in the tree of depth n at the pitch η the two children of the root and of every far gate are ordered, bracket their parent and each takes a share within ε of one half |

The data of the raw slot tree at a prime is named in pieces. `digit_quotient(E, P, N, δ, Q, f)` is the finite additive quotient of the batch vectors in which the digits at P are read; `digit_grades` and `digit_truncations` are its filtration by the digit ideals through a degree h — the levels with the product β and the leading coefficients π into the residue field F, and the truncations τ that read one digit and kill the levels above it — while `digit_layers` is the part of this a single leaf of L digits reads. `residue_codes(F, V, ψ, γ)` codes the vectors over F at every length with convolution gates, and `slot_codes(l, …)` the same through the lengths a tree of near length l uses; `slot_grades(l, Q, β, A₁, F, π)` is the abstract grading of a quotient the tree is built over. The tree itself is `slot_tree(η, ε, n, L)` (halving positive lengths, nondegenerate leaf sectors, gate shares within ε of a half); a leaf's group is a `slot_group` whose projections sit at `slot_positions(L)`, the lift slots (i, 0), i < L, and the remainder slots (i, 1), i ≤ L. On the input side, `fresh_inputs(m, R, I, t, M)` are the fresh variables with their groups, sectors and rates, `leaf_letters` says how a leaf reads its letters and field labels off them, and `letter_digits` what batch vector and digits a letter carries. The constants of the slot data are listed with their types in the definitions table below.

### Two lists at each node

Fix $P$ and suppress it from the notation. For the two lists at length $L$ consider the finite abelian group
$$
\left(\prod_{i<L} A_i\right)\times\left(\prod_{i\le L} A_i\right).
$$
At a leaf use `raw_slot_coding(L, A, X, u, r)` to encode this group by natural numbers. The two maps at a letter $a$ have coordinates $U_i=u(a,i)$ and $R_i=r(a,i)$. For `RawSlotCodingExists` use `group_homomorphism.FiniteProductGroup`. Tag each index by its list and number the functions on this finite set taking values in the corresponding groups. Transport pointwise addition through the numbering. Each active coordinate projection is a group homomorphism. Every pair of lists on the indicated indices is represented by exactly one letter. The decoder values outside those indices are irrelevant. At a leaf take $U_i$ to be the chosen lift of digit $i$ times $T^i$, put $R_L=v_l-\sum_{i<L}U_i$ in $Q$, and set all other $R_i$ to zero. The construction puts $R_L$ in $A_L$. The choice of letter allows this remainder to depend on every prime at that leaf.

Two children of length $L$ produce a parent of length $2L$. Route $U_i U'_k$ to the first list at $i+k$ and each of $U_i R'_k,R_i U'_k,R_i R'_k$ to the second list at $i+k$. Each product belongs to $A_{i+k}$ by `BatchDigitFiltration`. Compose each input projection with the inclusion of its subgroup in $Q$. The ambient product is additive in both variables. The inclusion of the target subgroup preserves the sum of two products, so the same two distributive laws hold there.

In `RawSlotPairGate` take the output group $Z$ from `FiniteSlotProductGate`. Each input pair $p$ has its own projection $d_p$ on $Z$. The coordinate of a parent slot $w$ is the sum of the $d_p$ for the pairs routed to $w$. All have target $A_i$ for the same degree $i$, and that group uses the operations of $Q$. Thus the slot is itself a homomorphism by `FiniteSumHom`. The empty sum reads the identity. The next gate uses these homomorphisms on $Z$ as its inputs.

In `RawSlotLeaf` combine the two lists into one family of projections indexed by tagged degrees. Each projection followed by the inclusion of its subgroup is a homomorphism to $Q$. Their sum is a homomorphism by `FiniteSumHom`. For the second homomorphism compose each first-list projection with $\pi_j$ at its index. By `VectorCodingMap` these maps give a single homomorphism to the code group of padded vectors. The coordinates below the cutoff determine a code uniquely since the rest are zero.

To check multiplication in $Q$, expand the product of the two sums by additivity in each variable. Each term has one index from each child. The indices of a lift are strictly below $L$, and those of a remainder are at most $L$. Thus two lifts have total index below $2L$, while any other pair has index at most $2L$. By `RawSlotRouting` every pair has a parent slot. Apply `GateSumFibres` to group the expanded sum by that slot. The inclusion of $A_m$ into $Q$ preserves its finite sums, so the contribution of a slot is its value in the parent code.

For the field product, the pairs reaching lift slot $m$ are exactly
$$
((i,0),(m-i,0)),\qquad i<L,\quad i\le m,\quad m-i<L.
$$
The first coordinate recovers $i$. This is the fibre calculation in `RawSlotRouting`. The leading map $\pi_m$ takes each product to the product of the two leading coefficients by `BatchDigitLeadingProduct`. Reindex the sum by $i$ and apply $\pi_m$ term by term. This step uses only a commutative monoid and preservation of its sum and identity. By `RawSlotLeadingSum` this gives the coefficient of degree $m$ in the field convolution, including zero for an empty interval. A product involving a remainder never enters this sum, even at an index below $2L$.

Thus `RawSlotFieldProjection` sends the tuple of products to the encoded convolution. The code is determined by its coordinates below $2L$, since its tail vanishes.

In `RawSlotStep` keep both homomorphisms on the same group $Z$. The sum of its slots takes a product to the product of the two child totals. The leading coefficients of its lift slots take that same product to the field gate applied to the two child codes. This gives the same data for the parent as for each child, so a further gate can read either projection without changing the inputs.

In `RawSlotLevels` let $L(d)$ be the length on the far side at depth $d$ from its top. The tree has a common vector code at each length. Choose the groups of slots and the two projections once per level. Begin with free slots at depth $n$. Given the choices from $d+1$ to $n$, apply the gate construction to two copies of the group at $d+1$. Extend the tables at $d$ with the resulting group, slot maps, two projections and gate. Doubling gives the new parent length $L(d)=2L(d+1)$. The update changes only index $d$. Every existing edge reads indices strictly greater than $d$, so all its equations remain true. Now use a separate free leaf of length $L(0)$ on the near side. One last application of the construction combines it with the far top. This also treats $n=0$, when both inputs to the last gate are free leaves.

For `GateTreeReadings` take the reading at depth $d$ and position $j$ to be the realized value at the far subtree of height $n-d$ rooted there. Realization at the parent entails realization at both children. For $j<2^{d+1}$ the parent is at $\lfloor j/2\rfloor<2^d$, so this covers every position. At depth $n$ the term is the leaf $j+1$. The leaf clause supplies a tempered input and equality on assignments on a large set. By `ProbeLimitTemperedCongruence` the realized reading is tempered there too.

In `GateTreeProjection` take two realizations in the same context. At a leaf the projection of the first reading agrees with the second on assignments on a large set. The quotient is the identity there, so the two readings are congruent at every depth. At a gate use `ProbeLimitGateProjection` to obtain a fragment of the target gate on the projected inputs. The two inputs to this gate are already congruent at every depth to the corresponding readings of the target tree. Apply `GateFragmentsCongruent` to the projected and target fragments. Induct up the far side, then use the same comparison at the root. This compares the actual projections of one realization with a separate realization of the target tree.

Use `RawSlotRefinement` to choose a single tree with all three conclusions. The gate applied to its inputs records the individual products. Its realized value $v$ is a fragment of this tuple on the output sector. Write $a(v)=(r(w,v))_w$ for the two lists of sums over the fibres of the routing map. For the comparisons at zero project $v$ by the total or the vector of leading coefficients of $a(v)$, and compare the two fragments as above. For the depth estimates project $v$ onto a single pair before summing. This gives a fragment of just that product by `ProbeLimitGateProjection`. Apply the card `GateTemperaturePropagation` with the two input depths. In `RawSlotTemperature` take a common lower bound for the depths of the pairs in one slot. Use `RawCorrectionArgument` and `RawCorrectionSupply` with the identity on $Q$ to sum the projected fragments. This sum and the slot projection of $v$ agree on assignments on a large set. Hence `probe_limit.ProbeLimitSuppliedCongruence`, read at the constant sector, transfers supply at the common depth to that slot.

Here the slot is tapped in $Q$. A lift slot $U_j$ lies in $A_j$ by its projection law. On assignments its value determines $\pi_j(U_j)$, so `ProbeLimitTapImageSupplied` supplies that field element at the same depth. This step requires no extension of $\pi_j$ to a homomorphism on $Q$.

### Two convex costs

Use one common context for both costs. It has one variable and one leg per digit, with digit $i$ of a leaf of length $L$ read at depth $-iz/L$ on the sector of the leaf. There is no additional leg for the letter. The digits at that leaf, taken across all primes, determine the entire refined input. They are all supplied at $-\lvert z\rvert$, so each input is tempered for every real $z$. At the root request a reading for every $P$ and $0\le j<m_P$ at depth
$$
u_{P,j}(z)=h-jz/m_P.
$$

Use `term_list_cost` with an outer `term_map` on the refined root at each position. For $F(z)$ sum the slots and apply $\tau_{j+1}$. For $D(z)$ take $\pi_j$ of the lift slot $U_j$. In both cases apply an ordinary tap to the image. Only the zero-gradient comparison with the separate field trees uses coordinate pulls.

The last remainder at a leaf depends on digits at the other primes. Thus the refined trees need a joint context. The leading projections remove that dependence before the independent estimate at zero.

The input sites and the translations of the requested taps are affine in $z$. By `ProbeDepthTapTranslate` the translation adds the specified depth to a tap. The support of a single depth site at depth $t$ is $t$ in every slope direction, including for negative $t$. Its width in each sector is $t$ times the width at unit depth. By `FreshPlacedValue` the base value is the sum of these widths times the logarithms of the individual alphabet sizes. To obtain this formula, append the final label to the product on the shorter prefix. Moving the sites leaves the variables and body unchanged, so the triangular comparison of `ConeReferenceSuccessor` still applies. Check the sites separately on the prefix and the last leg. Then `ConeValueReindex` transports the sum from `ConeLabelValue` and `ConeValueProduct`. In particular the base value is linear in $z$. In `FreshGradientConvex`, apply `TermCostConvex` to subtract this linear value from the chord of `TermValueConvex`. At zero the placed context is exactly the fresh context of the independent digits. The comparison with the encoded windows below removes the vector legs at this point.

Write $\varepsilon=c_1\eta$ for the error in the shares. By `GateDepthAverage` the equilibrium depth for inputs at $a,b$ is at least
$$
(a+b)/2-\varepsilon\lvert a-b\rvert.
$$
Take $K\ge1$ to bound all the lengths $m_P$. At a node of length $L$ and height $s$ above the far leaves put $e_s=2s\varepsilon$ and $\Delta_s=1/(2^s K)$. Use the following depths for the two slots of degree $i$.
$$
H_U=-iz/L-e_s\lvert z\rvert,\qquad
H_R=H_U+\Delta_s\max(z,0)+\min(z,0).
$$
In `FreshPlacedFunctionTap` list all digit legs on the requested sector whose sites are at or above the requested depth. Lower the coordinate taps to that depth. A function determined by those coordinates is supplied there. When the list is empty the function is constant on assignments at each fixed index. Its value can vary with the index. In `RawSlotDigitInput` each selected lift at a leaf uses a fixed representative of one digit. The representative map matters here because residue equality alone need not imply equality of lifts. For $z\ge0$ a common bound $K$ on the digit counts leaves room for one more digit, so every digit rate is bounded (a step of `RawPacketCurves`). With these bounds `FreshPlacedFunctionTap` supplies all digits at the leaf at $-z+z/K$. For $z<0$ every digit is supplied at zero. These are the two bounds on the last remainder slot, which can depend on all those digits. The other remainder slots are constants.

In `RawSlotDepthStep` the degree fraction at the output is the mean of the two input fractions. When $z\ge0$, a product containing a remainder has mean gain at least $\Delta_s z/2$. When $z<0$, a product of a lift and a remainder has mean gain $z/2\ge z$, and two remainders give $z$. Two lifts always have mean gain zero. The common error cancels in the difference of the depths. The degree fractions and the gain factors each differ by at most one, so the difference of the two depths has magnitude at most $2\lvert z\rvert$. Thus the new loss is bounded by $2\varepsilon\lvert z\rvert$.

In `RawSlotRootDepths` apply `RawSlotTreeTemperature` with the displayed depths at $s=n-d$ for the far profile $H(d)$ of length $L(d)$. Use $s=r=n+1$ at length $2L(0)=m_P$ for the output profile $T$. Weaken the near leaf's bounds to $H(0)$ first. This is permitted by $e_n\ge0$, $\Delta_n\le\Delta_0$ and the fixed remainder gain on the negative ray. Apply `RawSlotDepthStep` to verify the pair bounds. The tree theorem then sums each fibre by `RawSlotTemperature` and propagates the resulting supplies up the tree. The lift slots at the root are supplied in $Q$ at $-jz/m_P-e_r\lvert z\rvert$. Apply `ProbeLimitTapImageSupplied` to read their leading coefficients at those same depths. The rise to $u_{P,j}(z)$ is $h+2r\varepsilon\lvert z\rvert$, independent of $P,j$. Apply `TermTapRiseBound` to the whole list. The card `TermListDeficit` gives a nonnegative deficit in the limit. By `ProbeDepthDistance` each capacity is its depth increase times $\omega\log(\operatorname{card}(k_P))$. Summing gives
$$
0\le D(z)\le SWh+B\lvert z\rvert,\qquad B=2SWr\varepsilon.
$$
Use $2r$ as the height bound in `RawPacketGradientComparison`. Its smallness condition then implies $2e_r qK\le1$.

### Agreement at the two comparison points

Put $d=1/(qK)$ and $b=2qKh$. Take $G$ large enough that $2e_r\le d$. To read degree $j$ in a root of length $L=m_P$, label the lifts by $(i,0)$ and the remainders by $(i,1)$. Truncate at $j+1$. The homomorphism $\tau_{j+1}$ kills the entries above degree $j$. From the surviving slots delete just $(j,0)$, leaving the set $\mathcal{C}_j$. The slot $(j,1)$ stays in $\mathcal{C}_j$, even at $j=0$. By `RawSlotTruncation` the reading is the sum of the image of the marked lift and the correction
$$
\tau_{j+1}(f_{(j,0)})+W_{P,j},\qquad
W_{P,j}=\sum_{v\in \mathcal{C}_j}\tau_{j+1}(f_v).
$$
Here $f_v$ denotes the entry of the indicated slot. The lift identity $\tau_{j+1}(f_{(j,0)})=\iota_j(c_{P,j})$ identifies the first summand. If two assignments have equal corrections, cancel that common summand. Injectivity of $\iota_j$ then gives equivalence between equality of the two truncations and equality of the two coefficients (`RawSlotReadback`).

For $z\ge b$ each slot in $\mathcal{C}_j$ reaches $u_{P,j}(z)$. Indeed `RawCorrectionDepth` establishes the root digit depth within its own proof, with a strict inequality on lift indices and a weak inequality on remainder indices. To see that the sum is a valid argument, intersect the finitely many large sets where its inputs have the root sector type. Agreement in that sector implies agreement of each summand. The homomorphism takes each summand into the target group (`RawCorrectionArgument`). Enumerate $\mathcal{C}_j$ by `FiniteListing`. For every entry the displacement to the requested depth lies in the rear cone. Hence `ProbeLimitTapFunctionSupplied` supplies the sum at that depth (`RawCorrectionSupply`). This last step uses only that the values determine the sum.

At each requested position `RawCorrectionTap` gives the supply and the sector type of the correction. On a large set of indices `RawSlotFibers` gives the equality test on each fiber of that correction. By `ProbeListAttachOccurs` each reading remains present after both its own attachment and all subsequent ones. Thus `ProbeLimitListSelfSupply` supplies every reading of a list after attaching it. The supplied corrections persist in this extension, where `ProbeLimitTapReadbackExtension` supplies the other list one tap at a time. The inverse on the image is only used as a function. Suppose both lists are admissible arguments on the same evaluated context and the slot identities hold on a large set for each requested position. Then `RawPositiveListCost` applies `ProbeLimitListTapReadback` to obtain equality in the ultrafilter order for the two evaluated lists. Both lists have the same length $n$ and sector $I$. The root length $L(k)$ and the degree $j(k)$ may vary by entry $k$. The corrections need no independence.

In `RawSlotReadingCosts` fix a real gradient and concatenate the two lists of mapped terms on the common input table. Apply `TermStandardEvaluation` once. Both occurrences of the same refined root have the same realized value. For each map, `TermRealizedDef` gives a large set where the realized value equals the prescribed function of the root on every assignment. For each position intersect the two large sets with the large set on which the realized root belongs to its group. The slot identities then apply to both readings of the same root at each assignment. The lift slot $(j,0)$ determines the field coordinate for either sign of the gradient. At and above $b$, two applications of `TermAttachmentRule` compare the term costs with the evaluated lists in `RawPositiveListCost`.

In `RawSlotCurveBounds` use `FreshGradientConvex` for each list of maps on the refined roots. At zero, compare the truncations with the single quotient tap and the field coordinates with the list of pulls at floor zero. These two applications of `TermProjectionComparison` give the required directions of the inequalities even if the chosen realizations of the two trees agree only up to congruence at depth $h$.

With these identifications the two inequalities required by `RawConvexComparison` are $D(b)\le F(b)$ and $F(2b)\le D(2b)$. Its growth hypothesis follows since $D(b)\ge0$. Equivalently, the adjusted costs $D(b+tv)-tBb$ on the two rays $v=\pm b$ are convex with bounded increase for $t\ge1$, so their values at one are at most their values at zero. The midpoint inequality for $F$ gives
$$
F(0)\ge 2F(b)-F(2b)\ge 2D(b)-D(2b)\ge D(0)-2Bb.
$$
This also holds when $h=0$. No passage to separate limits for unbounded base values is needed.

### The cost at zero gradient

**One residue field.** At a prime $P$ write $k_P$ for the residue field and $m_P$ for the output length. Use `VectorCodingExists` at each of the prescribed lengths. The denominator $q$ divides $m_P$, so each parent length is twice each child length. The convolution vanishes beyond the parent length because the index set of the sum is empty. By `VectorConvolutionGate` its code gives a biadditive gate.

Each leaf carries a single variable with values in its code group. In `FreshContextWindow` the label set of a coordinate leg is the image of that group's carrier under the number label. Every letter occurs because the other alphabets are inhabited. This identifies the fresh context with the body of a window test. By `FreshLimitContext` it is a limit context, and by `FreshInputTaps` its input variables are tempered and supplied at depth zero.

The coordinates of a vector code are homomorphisms into the additive group of $k_P$. The coordinates below $m_P$ determine the entire code because the tail vanishes (`VectorCodingProjections`). Let $d$ bound the deficit of a single tap on the encoded vector. Its capacity above zero is $h\omega m_P\log(\operatorname{card}(k_P))$ by `finite_field.CodedGroupSize` and `ProbeDepthCapacity`. Apply `VectorTapCostLower` and transfer the estimate by `TermProjectedTaps` and `UltraBelowRightOfEqual`. The result is `VectorProjectedCostLower`. For any common floor $c\le\min(0,h)$ the coefficient list has cost at least
$$
h\omega m_P\log(\operatorname{card}(k_P))-d.
$$
`FreshVectorCostLower` gives the estimate for formed terms on fresh inputs. The groups may vary from node to node. The far subtree at depth $a$ and position $i$ has output group $X(a,i)$, which need not equal either child's group. In `GateTreeFormed` first induct on the height of the far subtree and then join the near leaf to its root. `GateTreeCostLower` identifies the input alphabets with the group carriers and applies the fresh vector estimate. Its deficit premise is the one-entry estimate of `TreeConvolutionSaturation`.

**Counting the weights.** Write $\mathcal{P}$ for the active primes and $L_P$ for the number of digits at a given leaf over $P$. Only the entries with $P\in\mathcal{P}$ and $i<L_P$ participate in synthesis. Pad all the other entries by zero. In `indexed_functions.PaddedWordEncoding` the two uniqueness statements of `RawLeafDigitBijection` then give a bijection between letters and tuples of words. Padding preserves the finite sum at every active prime. Distinct prefixes remain distinct, and two padded arrays agreeing on their prefixes are equal everywhere.

For each $P$ choose a residue alphabet by `number_field_places.ResidueRepresentatives`. There are $\lvert k_P\rvert^{L_P}$ words at this prime. Take the product over $P$ and then the logarithm (`LogWordCount` of real_exp_log, `RawLeafDigitSize`). At the near leaf, `RawLeafShareSize` computes the same logarithm from the width. Thus
$$
\sum_{P\in\mathcal{P}}\lfloor m_P/2\rfloor\log \lvert k_P\rvert=NW/2.
$$
Every $m_P$ is divisible by $q=2^{D+1}$ for tree depth $D$. In particular it is even. The residue field has cardinality equal to the ideal norm. Substitute this equality and double the sum by `real_sum.HalvedEvenWeightedSum` to obtain the identity in `RawPrimeMass`.
$$
\sum_{P\in\mathcal{P}}m_P\log \lvert k_P\rvert=NW.
$$

**Combining the primes.** Let $D_{\mathrm{fresh}}$ be the sum of the costs of the separate lists of coefficient readings on the fresh trees, all in the same limit system. The root coefficient probes are pulled back at any common floor $a_0\le 0$. The single vector deficit is measured from zero. Fix the constant $c$ from `TreeConvolutionSaturation` at the common tree depth before choosing the prime or the field. By `RawPrimeScales` the number $R=8d_E$ satisfies $R\ge1$ and $N\le Rm_P$ at each active prime. Comparing squares inside `RawFieldCostSum` gives
$$
1/\sqrt{m_P}+\eta\le R(1/\sqrt N+\eta).
$$
Multiply by the nonnegative coefficient $c h\omega m_P\log \lvert k_P\rvert$ and subtract the resulting upper bound for the loss. The local inequalities hold together along the ultrafilter. Indeed, for tolerance $t>0$ use $t/(1+\lvert\mathcal{P}\rvert)$ at each prime and intersect the finitely many large sets (`UltraBelowFiniteSum`). The sum of the tolerances is strictly less than $t$, also for the empty set. Summing with the weights just computed, `RawFieldCostSum` and `GateTreeCostSum` give
$$
D_{\mathrm{fresh}}\ge SWh\bigl(1-cR(1/\sqrt N+\eta)\bigr).
$$

**The zero-gradient reading.** In `RawPrimeTreeCost` choose both constants from `TreeConvolutionSaturation` before introducing the packet. Apply the field estimate at each prime with its own code groups and gates. The dyadic divisibility and the comparison of the lengths come from `RawPrimeScales`. Substituting `RawPrimeMass` gives the bound above for this packet and establishes that every list of requested coefficients is admissible.

At zero the fresh contexts keep their vector legs: `RawPrimeTreeCost` states its bound for these contexts alone and no longer carries it to the contexts with finite lists of digit taps attached at zero. The digits enter below, where the vector legs are forgotten.

**From separate to simultaneous readings.** Enumerate the active primes without repetition as $P_0,\ldots,P_{s-1}$. Write $a(P)$ for the cost on the individual factor at $P$ and $b(w)$ for the accumulated cost after $w$ factors. Start with a nonnegative cost. At step $w$ use disjoint sets of input indices for the first $w$ factors and the new factor. In `TermIndependentCost`, enlarge the allowed set of the preceding list on the old context by setting the inputs of the new factor to their group identities. The new list supplies the group and sector conditions for this step. Take the product of the contexts and carry the two sets of inputs along the left and right inclusions. Read the new list first and the preceding list second. The first assertion of `TermDecoupling` gives
$$
a(P_w)+b(w)\le b(w+1)
$$
in the ultrafilter order. In `UltraBelowIncrements` subtract $b(w)$ and sum over $w<s$ by `UltraBelowFiniteSum`. At each index the sum on the right telescopes to $b(s)-b(0)$. Allow half the tolerance for this comparison and half for the lower bound on $b(0)$. Thus `TermProductFold` bounds the final joint term cost from below by the sum at all active primes. The trees in `RawPrimeTreeCost` all use the same initial segment of leaf numbers. By `TermInputBlocks` enumerate the Cartesian product of the active primes with the leaf numbers. At each resulting address decode the pair and use its group, sector and input value. The inverse law makes the sets of addresses at different primes disjoint. In `TermRelabelCost` the realized values of the relabeled list also realize the original list after composition with the renumbering of its terms. Use the costs of the relabeled lists as $a(P)$ in the product calculation. For all active primes at once, `TermDisjointCostSum` supplies a common input table, the relabelings, and equality of the two sums along the filter. It applies `UltraEqualFiniteSum` to the per-prime comparisons. Replacing old inputs outside their allowed set by identities gives an exact equality by `TermListCostInputs`. This distinction matters because the witnesses for the product step specify their costs as functions of the index.

For the coefficient lists, take the initial context to be the fresh context of arity zero. Its validity follows from `FreshLimitContext` with an empty range of indices. For the fresh factors apply the same theorem to the finite nonempty carriers of the leaf groups. Take the common local input set to be the first $1+2^D$ numbers. For `TermFiniteProduct` use the enumeration of the active primes, these contexts, the repeated root terms and the coordinate pulls in the conclusion of `RawPrimeTreeCost`. Its lower bound is exactly the bound on the sum required there. The construction starts with no readings. At each step it takes the product with the new factor on the right and prepends its readings on the left. Thus the arithmetic bound on $D_{\mathrm{fresh}}$ holds for the single list of all the readings in reverse order of the blocks, preserving the order of the degrees inside each block. If the set of primes is empty, no step is taken and the list remains empty.

**Forgetting the vector legs.** Work on the same assignment space in the two descriptions of a leaf. In the first window the leg reads a vector code. In the second each leg reads one digit of that code. All the sites are at the origin. In the first window every digit is supplied by `WindowDigitTap`. For the converse, `WindowDigitLeg` reads the digit from its own leg in the second window. The position of that leg need not be the index of the leaf. Apply `WindowDigitInverse` to the sublist belonging to this leaf. All the arguments have the same sector. The digits separate its alphabet by `VectorCodingProjections`, so `ProbeLimitTapFunctionSupplied` supplies the vector itself at zero. If the sublist is empty the separation hypothesis already says that the alphabet has at most one element.

For each leaf enumerate the active positions of its vector. The set of all pairs of a leaf and one of its positions is finite by `num_segment.PositionListing`. To hit any prescribed value of a digit, take the vector constant at that value on its active indices and zero beyond them. The vector code covers it by `VectorCodingRange`. The other leaves can take their identity elements. Thus the whole test has the same range on that digit as the one leaf does (`WindowDigitRange`). The separation condition also implies that two assignments with equal readings agree everywhere, including the padded tail. This gives `WindowDigitContext` for the window of digits alone.

Append the digits to the first window and the vectors to the second. The two resulting windows differ by a permutation. At the origin, reading the coordinates along a map of the leg numbers and setting the unused labels to zero gives a restriction at every truncation level (`WindowOriginRestriction`). Use both directions of the permutation for the two restrictions. Its forward direction also gives an extension fixing the variables (`WindowOriginPermutation`). In `WindowOriginSwap` the permutation moves the first block past the second. Interchanging the two lengths gives its inverse.

A window uses the image of a reading on assignments, whereas a probe tap uses its entire group. The surjectivity above makes the label sets equal. Attaching the tap then gives the same body on assignments as the enlarged window (`ProbeAttachTapData`, `WindowTapListData`). The inactive entries of the alphabet and sector functions can still differ. The identity extension compares only active entries, and both restrictions compare tensors only on assignments (`ProbeBaseActive`). Thus `WindowOriginPair` gives the extension and both restrictions for the actual probe lists.

Take an evaluation of each list of supplied probes by `ProbeLimitSuppliedListEvaluation`. Attaching a tap of arity one adds no variable, even outside the large set where the contexts are valid. Thus the endpoints agree in arity everywhere. On a large set `WindowOriginPair` gives the remaining comparisons. Applying `TermEvaluationComparison` yields `WindowOriginCost`, equality of the two original costs along the filter. With one leg per vector in the first window and only its digits in the second, this gives `FreshMappedDigitOnlyCost`, whose terms read the letters through arbitrary maps on their sectors. The second window supports the same terms because each leaf is tempered there.

**The joint digit cost.** By `RawPrimeTreeCost` the coded tree of each active prime is an admissible list on the fresh context of its $1+2^D$ leaves. The near leaf's alphabet is the carrier of the near group and the far leaves' the carrier of the last far level, and the sum of these costs over the active primes meets the lower bound. `FreshProductDigits` turns such a family into one list on the fresh context of all the digits. Enumerate the blocks and apply `TermFiniteProduct` to their fresh contexts (`FreshBlocksProduct`): the product is built in stages, each multiplying by the next block's context and prepending its terms, with disjoint labels. On a field the cone product of fresh contexts is fresh (`FreshContextProduct`), so on the fields the product of $r$ blocks of arity $d$ folds to one fresh context of arity $rd$ whose coordinate $sd+l$ carries leaf $l$ of block $s$ (`FreshProductFold`), and by induction over the stages the carried reading at that leaf's label reads the coordinate $sd+l$ (`FreshProductReadings`). Renumber the output terms by block and position (`VectorDigitProductReadings`), relabel the labels onto the coordinates (`FreshProductCoordinates`, by `TermRelabelCost`), and reindex by the identity onto the fresh context on the large set where the fields are fields (`TermReindex`). That context is the body of a window of coordinate taps (`FreshContextWindow`); `FreshLetterDigits` numbers the digits of all letters by `PositionListing`, packs the digits of one letter into exactly one letter by the vector coding, and applies `WindowLetterUnpack` once, so the list reads the packed letters on the fresh context of the digits at the original cost.

**The two orders of the blocks.** The product of `FreshBlocksProduct` prepends each new block's terms. If $k(s)$ counts output positions through the first $s$ primes and $r$ is the number of primes, then degree $j$ of prime $s$ has index $k(r)-k(s+1)+j$. `VectorDigitProductReadings` renumbers the outputs by block and position through `FiniteBlockListing`: reflect the index to locate a block in the reverse order, then subtract the offset in the original coordinates to preserve the order within the block. The input coordinates need no reflection: the fold places leaf $l$ of block $s$ at $sd+l$, and `FreshProductReadings` shows by induction over the stages that the carried reading at that leaf's label reads exactly this coordinate.

**Changing variables.** In `WindowDigitUnpack`, suppose each variable is in bijection with all the possible strings on its digit legs. For a digit assignment $x$ choose the unique letter on each variable and set every position past the arity to zero. Reading its digits recovers $x$. Conversely, starting with a letter assignment, reading and then packing recovers every letter by uniqueness. The same test for equality works on any subsector, since a letter and all its digits have the same sector. This gives a triangular change of variables. The image of each leg is the full digit alphabet because every digit extends to an assignment. The two words therefore have the same label sets and the same labels on corresponding assignments. Their sites are zero, so `TermReindex` preserves the list cost.

**A common digit assignment.** In the folded context each variable stands for a pair $(P,l)$ of a prime and a leaf. To recover a variable from the independent digits, read the row indexed by this pair and extend it by zeros. The vector coding gives exactly one letter with that row. In `FreshLetterDigits` this proves the bijection required for the change of variables, for a list whose sectors agree with the context's on the letters. It also identifies every coordinate of the vector at the relabeled leaf.

For the packet, fix the same numbering of the digits. Now a single letter at $l$ accounts for all the rows $(P,l)$. Choose integral representatives of the residue fields. Applying `RawLeafDigitBijection` to their images and then reading the residues gives `RawPacketLetterDigits`. Its last assertion places the difference between the scaled letter and the selected lifts in the ideal of the next unread position. This difference may depend on every row at $l$.

The quotient tree takes the class of a scaled letter as input. To handle that map, `FreshMappedDigitOnlyCost` first recovers the letter and then applies the map on its sector. This works even if different letters have the same class. The digit window uses the full sector table $S$. The term inputs have a table $S_1$ that only needs to agree with $S$ on the active leaves.

**The cost after packing.** To apply `WindowLetterUnpack`, give each finite nonempty letter alphabet an abelian group structure. Only the underlying set is used to recognize assignments. Every digit value extends to a string by filling the other positions with their neutral elements, so the bijection supplies a letter with that value. This verifies the range condition for replacing the original legs by digit legs.

In `RawPacketDigitCost` the homogeneous quotient gate comes from reducing the literal product at each internal node. The leaf test has one leg per leaf. Replace these legs by the individual digits and denote the inverse assignment by $a$. Two assignments which agree on all the digits on sector $S(l)$ give the same letter $a(l)$ by uniqueness of the inverse on that leaf. Thus the reduced label for the leaf is already supplied there at zero. This argument works even if the leaf has no digits.

In `RawPrimeWindows` the blocks are the active primes, enumerated by `FiniteEnumeration`, with the same residue field and the same encoding at each length as in the projection of the refined tree. For a prime $P$ with $m_P$ output digits set $L_P(a)=m_P/2^{a+1}$. Divisibility by $2^{D+1}$ gives $m_P=2L_P(0)$ and $L_P(a)=2L_P(a+1)$ for $a<D$. Hence the field products in the preceding estimate have the required input and output lengths. Digit $h$ at coordinate $c$ belongs to the prime $\omega_0(\lfloor c/d\rfloor)$ and the leaf $c \bmod d$, and the relabeling of a prime's tree is its block relabeling followed by the coordinate relabeling. The output list counts each prime $P$ with multiplicity $m_P$. Applying this count to the weight $\log \lvert k_P\rvert$ and using `RawPrimeMass` gives $NW$.

For row $(P,l)$, `RawSlotLeafValue` uses the scaled packet letter at $l$ and the lifts selected for $P$. Summing both columns recovers the class of the scaled letter. Reading the leading coefficients in the first column recovers just this row of field digits.

In `RawPrimeReadings` fix a prime $P$ and use this choice of lifts throughout the tree. The two projections at every leaf now agree on assignments with the quotient label and the encoded row. At the root the lift slot of index $j$ belongs to $A_j$, so its truncation is the image of the corresponding field coordinate. All higher slots vanish in the same truncation. These assertions and the depth estimates hold for the same choice of tree, at every realization.

In `RawSlotLabeledBounds` let $\sigma(P,l)$ be the global name of leaf $l$ at prime $P$. Invert this map on the names used by the field trees. The same inverse places the groups and inputs of the refined trees at those names. Pulling a realization back along the relabeling gives an ordinary realization on the original leaf indices. At zero do this for both the refined and field trees. The single quotient tree keeps its own input table. At a general gradient carry the supplied leaf slots to the evaluation context before applying the root depth estimate. The argument needs uniqueness of the address of a leaf and works for arbitrary realizations of the internal terms.

In `RawPacketCurves` fix the quotient and its leaf test before choosing any local trees. For each prime use a single encoding of the residue field both in the independent product and in the leading coefficients of the lifts. Index a digit by its prime, physical leaf and degree. The inverse to this indexing has two uses. It reads a field row without looking at other primes, and it recovers a whole letter from the rows at that leaf. The latter operation supplies the remainder, which can depend on every prime. Both comparisons at zero now use the same independent variables as the depth estimates. Use the bound $Y$ for the single quotient tap at zero gradient. The weight sum $NW$ from `RawPrimeWindows` supplies the coefficient in the growth estimate for the field curve.

**Two comparisons of realized readings.** Use `TermJointEvaluation` on the lists with their own input tables. Write $u_j$ for a projected refined root and $v_j$ for the corresponding comparison root. If these are congruent at $h$, the quotient $W_j=u_jv_j^{-1}$ is supplied at $h$. The realized outer map agrees with $g_j=\alpha_j(u_j)$ on assignments on a large set. On a fibre of $W_j$ the multiplier in
$$
g_j=\alpha_j(W_j)\alpha_j(v_j)
$$
is fixed. Thus equal values of $g_j$ imply equal values of $\alpha_j(v_j)$. In `TermProjectedTapCosts` apply `ProbeLimitCorrectedTapBound` with source index $j$ and correction $W_j$. In the other direction, if every $v_j$ is the same reading, its value and $W_j$ determine $g_j$, so source index zero of the singleton list works for every $j$.

In `TermProjectionComparison` pass from ordinary readings to terms. For $D(0)$ take the first projection onto the field vectors. The last remainder may use digits from other primes, but it disappears from this projection at the leaves. Propagate congruence to the root. The field roots are supplied at zero by `TermRealizationTapped`, so `TermListPullCost` with floor zero gives their coordinate readings at $h$. Apply the first inequality to bound the field cost from above by $D(0)$. For $F(0)$ take the projection by summing all slots. The second inequality bounds the cost of the truncations by one tap of the whole quotient root. In each case `TermAttachmentRule` identifies the cost of the mapped list on the common endpoint.

### Adjoining the shadow

Choose the packet frame by `PacketShadowExists` and `PacketShadowChoice`. There are no markers. Thus the numerator of `packet_net_cost` for one packet is the increment in cone value on adding the desired output tap to the frame. `RawPacketTapCost` reduces the packet test to this single tap. By `WindowTestBareValue` the empty lists of masks and windows contribute zero. Thus `RawPacketTapLimit` realizes the unnormalized charge as the difference of two body values in the ultrafilter order. The equality of the test body with a single ordinary tap is `WindowTestTapBody`. The distinguished leg determines the output, so $f$ of that output has the root sector type. To read a quotient after the ordinary tap, use the new leg itself. Its number label is fixed on each assignment and the set of such labels is finite. By `ProbeLimitTapDeterminedSupply` the tapped context supplies any value in a finite abelian group determined by this label at that site. No group law on the label alphabet is required.

We need an upper bound on $F(0)$ in terms of the charge $C_f$ of the quotient label. There are two comparisons. First compute the price of the recovered label on the enlarged context. Then bound the change in the price of the filtered reading when the frame is removed.

To compare the two output charges, follow the increment from adjoining the frame. Write $V$ for cone value and $B^+$ for $B$ with the frame adjoined along the original leaves. By `ConeAdjoinAssignments` an assignment of $B^+$ gives an assignment of $B$ and one of the window. Together the two determine every coordinate, since the window reads all the new coordinates beyond its linked prefix. This embeds the adjoined context in the product. By `ConeAdjoinExtension` it extends $B$ along the identity.

Suppose the next evaluation step attaches a supplied reading to $B$, giving $D$. Compare the two orders of attachment. `ConeAdjoinProbeRotation` applies `ConeBlockRotation` to exchange the seed variables and the unlinked window variables. The old variables stay fixed, and `ConeAdjoinProbeInputs` identifies both input assignments, including all entries beyond their arities. `ConeReindexedBody` puts both contexts on the same variables while preserving the first cone value. `ConeAdjoinProbeReadings` factors both bodies into the same three tensors. The last two exchange places by `ConeSwapReadings`, proving `ConeAdjoinProbeSwap`. This comparison allows both inputs to depend on the old variables.

In the limit the increase from $B$ to $D$ is the seed value. By `ProbeLimitSuppliedDef` the probe costs zero on every extension, in particular on $B^+$ along the identity. Thus the increase from $B^+$ to $D^+$ is the same seed value. Apply `ProbeLimitSuppliedExchange` to get `ConeAdjoinSuppliedStep`. Iterating gives `ConeAdjoinEvaluation`.

First use a window $L$ that reads the original $m$ leaf letters at zero. Write $B$ for the result of a supplied evaluation from $L$ and $B^+(T)$ for the context obtained by adjoining a frame $T$ along those letters. The first $m$ active legs of $T$ already read these coordinates at zero. By `WindowLeafAdjoinValue` one can move the duplicate readings to the end of $T$, where they are free by `WindowLeafAdjoinZero`. Thus `WindowLeafEvaluationValue` gives
$$
V(B^+(T))-V(B) \simeq V(T)-V(L)
$$
where the difference tends to zero along the filter. This also holds with the frame $T'$ obtained by tapping an output label $r$ at height $h$. Subtract the two equations. Both the evaluation value and the leaf value cancel.

For the left side, every assignment of $T$ occurs in $B^+(T)$. Indeed its prefix lifts to $B$ by `ConeExtensionPrefix`, and the new variables can be filled with the prescribed suffix by `ConeAdjoinOnto`. Hence the recovered label $r^+$ and the original $r$ have the same image. Regrouping the tensor factors now gives the same value for $B^+(T')$ and a tap of $r^+$ on $B^+(T)$ by `WindowLeafAdjoinTap`. For the right side use `RawPacketTapLimit` with $r=f\circ w$, where $w$ is the packet output. The resulting comparison combines `WindowLeafEvaluationTap` with its packet specialization `RawPacketEvaluationTap`.
$$
V(\operatorname{tap}_h(B^+(T),r^+))-V(B^+(T)) \simeq V(T')-V(T) \simeq S C_f.
$$

Write $A$ for one further probe on a value of $B$. The context $D$ obtained by attaching $A$ to $B$ still extends the leaf along the identity by `WindowLeafProbeExtensions`. Hence `RawLeafShadowCharge` bounds the difference of the two frame charges for $B$ and $D$ by $S\eta$. The exchange of the probe and the frame leaves the seed value unchanged. For the probe carried to $B^+(T)$ we therefore have
$$
\operatorname{cost}_B(A)-\operatorname{cost}_{B^+(T)}(A)
\simeq V(D)-V(B)-\bigl(V(D^+(T))-V(B^+(T))\bigr).
$$
If the tap of $r^+$ supplies the carried reading, `ProbeLimitCostBelowTap` bounds its cost by the tap increment. This uses monotonicity under an additional tap and the vanishing cost of the probe after that tap. Apply `WindowLeafProbeBound` and substitute the charge of the recovered output. For an unmarked packet, `RawPacketEvaluationProbeBound` gives
$$
\operatorname{cost}_B(A)\le S(C_f+\eta).
$$
The two charges for adjoining the frame lie in a common interval $[\sigma,\sigma+S\eta]$, so the pitch appears only once.

For the simultaneous quotient let $F_{\mathrm{joint}}(0)$ denote the cost of the one-entry list reading the reduced tree at depth $h$ over the original leaf letters. By `RawPacketLeafTaps` every additive image of a transformed leaf is available at zero. Apply `TermSingleTapEvaluation` with these input taps to obtain an evaluation whose root tap computes this cost. The root is tempered, hence admissible, and `ProbeChainPrefix` gives the required alphabet and sector equalities pointwise. Now `RawPacketEvaluationReadback` supplies the carried root after tapping the recovered label. Taking this tap as $A$ in the charge estimate gives `RawPacketZeroCost`. In particular `RawPacketZeroComparison` chooses the rescaled system, the leaf window and the quotient together and gives
$$
F_{\mathrm{joint}}(0)\le S(C_f+\eta)
$$
in the order along the rescaled filter. The threshold comes from `RawPacketUpperThreshold`. The class map uses the given $f$ at every integral batch.

To compare $F(0)$ with this single tap, change the input variables in two steps. First keep the original variables and alphabets. On this table the letter supplies each digit. Conversely the digits at each leaf determine its letter. Thus `WindowOriginCost` exchanges the two sets of legs at zero. Only now replace the variables by individual digits, keeping the same ordered digit legs. The leaf bijections preserve each leaf sector, so equality on all variables in a subsector is equivalent to equality on the corresponding digits. The ordered labels agree on each assignment, and both sets of legs are at zero. This gives the change of variables required by `TermReindex`.

The remaining comparison is between the refined and the quotient trees. At every leaf the total agrees with the image of the transformed letter because the last remainder restores the terms omitted from the lift sum. At a gate the total intertwines the two products. Propagating congruence to the root therefore allows the single quotient tap at $h$ to supply each truncated total at $h$. The required direction is
$$
F(0)\le F_{\mathrm{joint}}(0)\le S(C_f+\eta).
$$

Use `RawPacketUpperThreshold` to impose the shadow, sector and capacity conditions together. For the upper bound write $F$ for the frame, $m$ for the number of leaves and $D$ for the frame with the $m$ letter taps at $h$ appended. Form a test on just the first $m$ variables using `WindowLeafTestOn`. Its legs read the letters at $h$. The labels are finite by `WindowTestLabelsFinite`, and `WindowTestLegExplicit` identifies the reading on every supported word. By `WindowTestVariable` the coordinate has the required sector and range. Applying `WindowLiteralReading` at depth zero supplies the decoded letter. The letters have the prescribed alphabets, so we can adjoin the frame at unit scale by `PacketShadowAdjoin`.

The adjoined body reads the $m$ coordinates first and the original frame second by `WindowLeafAdjoinBody`. A leaf leg $j<m$ goes to leg $F.\mathrm{legs}+j$ of $D$, and every frame leg $m+i$ goes to leg $i$. This preserves both the site and the reading. By `WindowTestLegPermutation` this permutation gives an extension along the identity, as recorded in `WindowLeafAdjoinExtension`. At every index the adjoined arity is $m+F.\mathrm{arity}-m=F.\mathrm{arity}$, the arity of $D$. The restriction to the first $m$ variables pads only the tail, leaving all the leaf inputs intact. For $i\ge m$ the new variable has index $m+i-m=i$. Thus the output still sees the original assignment. Apply `LiteralShadowExtension` to obtain the shadow on $D$. This is `PacketRaisedShadow`.

Choose a prime above the auxiliary prime as in `DigitFramePrime`. Two elements of a finite set of possible outputs with the same class modulo $I_L$ agree if $L$ exceeds the weights of all their nonzero coordinate differences. This is `BatchDigitSeparatesFinite`, using also the zero tails. By `BatchLiteralSeparatesFinite` and finiteness of the frame assignments, `FrameOutputQuotient` gives a single literal quotient separating the outputs for all $h$. The assignments are unchanged by the extra taps, and `PacketShadowOutputArgument` gives the type and range of the quotient argument on $D$. For leaf $l$ use the appended leg at index $F.\mathrm{legs}+l$. Apply `WindowLiteralReading` with both depths equal to $h$, as in `WindowRaisedLiteralReading`. Decode its letter, apply the matrix $\mu(l)$ and take batch coordinates. This supplies every finite additive image of the transformed leaf at $h$. Since $h$ is at most the precision of the shadow, `TreeShadowTapped` supplies the reduced output at $h$.

Write $g$ for the literal label and $V$ for cone value. Write $F+g$ and $D+g$ for adjoining the tap of $g$ at $h$ to the respective bodies. In the same ultrafilter order we have
$$
V(F+g)\le V(D+g)\le V(D)\le V(F)+SWh.
$$
For the first and last inequalities use `PacketFrameRaise`, which applies `WindowTestTapsBound` to the initial legs of the frame. Appending the letter taps preserves the comparison in the presence of the extra tap. On the frame alone, each letter already has a tap at zero, so `ConeDepthTapBound` charges at most $h$ times the unit width of its leaf sector times the log size of its alphabet. The sum is at most $SWh$ by `RawLeafCapacityBound`. For the middle inequality, the supplied quotient determines $g$ on assignments. By `ProbeTapDeterminedCost` the extra cost of the ordinary tap is at most the probe cost, even if some elements of the quotient do not occur. The identity extension preserves determination on assignments, so `ProbeLimitTapDeterminedCost` bounds this increment by zero in the limit. This gives `PacketRaisedOutputFree` for any label of the output. To pass to net cost, `RawPacketRaisedBound` chooses a common index for the two frame inequalities, the original tap limit and the bound on the extra cost. Letting the two approximation errors tend to zero gives $S C_l\le SWh$. This proves the estimate for any label in a given frame by `RawPacketUpperInFrame`. Applying `RawPacketUpperThreshold` gives `RawPacketUpperBound` with a threshold independent of the modulus, reading depth and output label. The label $f$ is a function of the literal label by `LiteralCodeInjective`. Hence `WindowTapOrder` and `RawPacketLiteralDominates` give $C_f\le C_l\le Wh$.

### Uniformity

Fix the field, the height parameter, the finite prime set and the requested exponent first. If the set fails the frame conditions there is nothing to check. By `RawDigitsBound` every digit count is at most $K=O(NG^{100})$ uniformly in the index. Indeed the order of the fixed product of primes is bounded by the sum of the exponents in its principal ideal, and the split prime has order at most one. By `RawWidthBound` we have $W\le d_E(3+2\log(\prod_{q\in F} q))G^{100}$. The tree depth and $q$ are fixed. With $N$ the ceiling of $\exp((\log G)^2)$ and $\eta=\exp(-(\log G)^4)$, eventually $8r\varepsilon qK\le1$. The parameter multiplying the share error in `RawPacketGradientComparison` is $2r$ here. Thus its gap condition implies $2e_r qK\le1$, and its slope bound is $B=2SWr\varepsilon$.

Let $c_2=8d_Ec$ for the constant $c$ in the residue field estimate. The extrapolation costs $2Bb/S=8Wr\varepsilon qKh$ after normalization. By `RawCostBounds` both normalized errors are bounded by
$$
c_2Wh(1/\sqrt{N}+\eta)+8Wr\varepsilon qKh+\eta.
$$
Here $h\le G^{300}$. The first term is $O(G^{400}(1/\sqrt{N}+\eta))$ and the second is $O(G^{500}N\eta)$. By `RawCalibrationLoss` their sum is smaller than every fixed inverse power for sufficiently large $G$. The single threshold of `RawUniformBudget` controls both the gain at the root and the combined cost error. The threshold can therefore be chosen before the system, the frame, the width index, the packet, the tap height and its label, as required.


## Definitions

| Member | Statement |
|---|---|
| `CalibrationBatchDef` | `calibration_batch`: num → num |
| `CalibrationPitchDef` | `calibration_pitch`: num → real |
| `CalibrationErrorDef` | `calibration_error`: num → real |
| `CalibrationMarkerTopDef` | `calibration_marker_top`: num → real |
| `CalibrationPrefixTopDef` | `calibration_prefix_top`: num → real |
| `CalibrationPrefixLevelsDef` | `calibration_prefix_levels`: num → num |
| `CalibrationDepthDef` | `calibration_depth`: num → real |
| `PrefixModulusDef` | `prefix_modulus`: set(num) → num → num |
| `PrefixAverageDef` | `prefix_average`: num → (num → real) → real |
| `RootSectorDef` | `root_sector`: real → prod(real, real) |
| `GateChildDef` | `gate_child`: real → prod(real, real) → num → prod(real, real) |
| `FarSectorDef` | `far_sector`: real → num → num → prod(real, real) |
| `LeafSectorDef` | `leaf_sector`: real → num → num → prod(real, real) |
| `FarTermDef` | `far_term`: real → real → num → num → num → literal_term(D) |
| `TreeTermDef` | `tree_term`: real → real → num → literal_term(D) |
| `BatchBasisDef` | `batch_basis`: field_ops(complex) → num → complex |
| `BatchVectorsDef` | `batch_vectors`: field_ops(complex) → num → set(num → complex) |
| `BatchProductDef` | `batch_product`: num → complex → (num → complex) → (num → complex) → num → complex |
| `BatchDigitIdealDef` | `batch_digit_ideal`: field_ops(complex) → set(complex) → num → num → set(num → complex) |
| `BatchCoordinatesDef` | `batch_coordinates`: field_ops(complex) → (num → complex) → num → int |
| `BatchStructureDef` | `batch_structure`: field_ops(complex) → num → complex → num → num → num → int |
| `BatchApplyDef` | `batch_apply`: num → (num → num → complex) → (num → complex) → num → complex |
| `TreePacketData` | the record `tree_packet_of(letters, decode, markers, leaf, label, band)` |
| `TreePacketOnDef` | `tree_packet_on`: field_ops(complex) → real → num → tree_packet → bool |
| `BatchRingOnDef` | `batch_ring_on`: field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → bool |
| `ConeAdjoinDef` | `cone_adjoin`: field_ops(A) → cone_context(A) → window_test → num → (num → (num → num) → num) → cone_context(A) |
| `PacketShadowDef` | `packet_shadow`: field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → tree_packet → window_test → ((num → num) → num → complex) → bool |
| `PacketFrameDef` | `packet_frame`: field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → tree_packet → window_test |
| `PacketOutputDef` | `packet_output`: field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → tree_packet → (num → num) → num → complex |
| `PacketTestDef` | `packet_test`: field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → tree_packet → real → window_test |
| `WindowTestJoinDef` | `window_test_join`: window_test → window_test → window_test |
| `WindowTestPileDef` | `window_test_pile`: num → (num → window_test) → window_test |
| `WindowTestTapsDef` | `window_test_taps`: window_test → num → (num → (num → num) → num) → (num → real) → window_test |
| `PacketPileDef` | `packet_pile`: field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → num → (num → tree_packet) → real → window_test |
| `PileOutputDef` | `pile_output`: field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → (num → tree_packet) → num → (num → num) → num → complex |
| `PacketReadingDef` | `packet_reading`: field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → num → (num → tree_packet) → real → num → (num → (num → num → complex) → num) → (num → real) → window_test |
| `OutputTestOnDef` | `output_test_on`: field_ops(complex) → num → num → set(num) → real → num → (num → (num → num → complex) → num) → (num → real) → bool |
| `PacketCapacityDef` | `packet_capacity`: real → num → tree_packet → real |
| `PacketNetCostDef` | `packet_net_cost`: (window_test → real) → field_ops(complex) → set(real) → real → num → complex → (num → num → num → complex) → num → (num → tree_packet) → num → (num → (num → num → complex) → num) → (num → real) → real |
| `PacketStepDef` | `packet_step`: field_ops(complex) → real → num → (num → complex) → set(prod(num, prod(permutation(complex), prod(real, real)))) → tree_packet → tree_packet → bool |
| `FillerMarkersDef` | `filler_markers`: field_ops(complex) → real → filler_table → band_positions → num → set(prod(num, num)) → set(prod(num, prod(permutation(complex), prod(real, real)))) |
| `SymbolMarkersDef` | `symbol_markers`: double_window → num → real → set(prod(num, prod(permutation(complex), prod(real, real)))) |
| `PacketLevelDef` | `packet_level`: double_window → num → (num → num) → filler_table → band_positions → num → num → num → tree_packet → tree_packet → bool |
| `PacketBuiltDef` | `packet_built`: double_window → num → (num → num) → filler_table → band_positions → (num → num) → (num → num) → num → tree_packet → tree_packet → bool |
| `RawModulusDef` | `raw_modulus`: real → set(num) → num → num → num → num → num |
| `RawWidthDef` | `raw_width`: num → num → num → num → real |
| `RawDigitsDef` | `raw_digits`: field_ops(complex) → num → num → num → num → set(complex) → num |
| `DigitLatticeDef` | `digit_lattice`: field_ops(complex) → num → (set(complex) → num) → set(num → complex) |
| `AlphabetRmsDef` | `alphabet_rms`: field_ops(complex) → num → set(num → complex) → real |
| `RawAlphabetDef` | `raw_alphabet`: field_ops(complex) → real → num → num → num → num → (num → num → complex) → num → set(num → complex) → bool |
| `PacketRawDef` | `packet_raw`: field_ops(complex) → real → num → num → num → num → (num → num → num → complex) → tree_packet → bool |
| `DigitFrameDef` | `digit_frame`: field_ops(complex) → real → num → set(num) → num → num → num → num → complex → bool |
| `PacketLengthDef` | `packet_length`: tree_packet → num → real |
| `LiteralCodeDef` | `literal_code`: field_ops(complex) → num → (num → complex) → num |
| `LiteralVectorDef` | `literal_vector`: field_ops(complex) → num → num → num → complex |
| `ResidueCodeDef` | `residue_code`: field_ops(complex) → num → num → (num → complex) → num |
| `LevelMultiplierDef` | `level_multiplier`: (num → num) → filler_table → num → num → complex |
| `FieldConvolutionDef` | `field_convolution`: field_ops(num) → num → (num → num) → (num → num) → num → num |
| `VectorCodingDef` | `vector_coding`: field_ops(num) → num → group_ops(num) → (num → num → num) → bool |
| `RawSlotCodingDef` | `raw_slot_coding`: num → (num → group_ops(num)) → group_ops(num) → (num → num → num) → (num → num → num) → bool |
| `FarGateDef` | `far_gate`: real → (num → num → D → num → num → num) → (num → num → D → group_ops(num)) → num → num → num → gate_term(D) |
| `DigitQuotientDef` | `digit_quotient`: field_ops(complex) → set(complex) → num → complex → group_ops(num) → ((num → complex) → num) → bool |
| `DigitGradesDef` | `digit_grades`: num → field_ops(complex) → set(complex) → num → ((num → complex) → num) → group_ops(num) → (num → num → num) → (num → group_ops(num)) → field_ops(num) → (num → num → num) → bool |
| `DigitTruncationsDef` | `digit_truncations`: num → field_ops(complex) → num → complex → ((num → complex) → num) → group_ops(num) → field_ops(num) → (complex → num) → (num → group_ops(num)) → (num → group_ops(num)) → (num → num → num) → (num → num → num) → (num → num → num) → bool |
| `DigitLayersDef` | `digit_layers`: num → field_ops(complex) → set(complex) → num → complex → ((num → complex) → num) → group_ops(num) → (num → group_ops(num)) → (num → num → num) → (complex → num) → bool |
| `LetterDigitsDef` | `letter_digits`: num → field_ops(complex) → set(complex) → num → complex → (complex → num) → set(num) → (num → num → complex) → (num → complex) → (num → num → num) → bool |
| `ResidueCodesDef` | `residue_codes`: field_ops(num) → (num → group_ops(num)) → (num → num → num → num) → (num → num → num → num) → bool |
| `SlotCodesDef` | `slot_codes`: num → field_ops(num) → (num → group_ops(num)) → (num → num → num → num) → (num → num → num → num) → bool |
| `SlotGradesDef` | `slot_grades`: num → group_ops(num) → (num → num → num) → (num → group_ops(num)) → field_ops(num) → (num → num → num) → bool |
| `SlotPositionsDef` | `slot_positions`: num → set(prod(num, num)) |
| `SlotGroupDef` | `slot_group`: num → group_ops(num) → (num → group_ops(num)) → (num → num → num) → group_ops(num) → (num → num → num) → group_ops(num) → (prod(num, num) → num → num) → (num → num) → (num → num) → bool |
| `SlotTreeDef` | `slot_tree`: real → real → num → (num → num) → bool |
| `FreshInputsDef` | `fresh_inputs`: num → (num → group_ops(num)) → (num → prod(real, real)) → (num → real) → real → bool |
| `LeafLettersDef` | `leaf_letters`: num → num → (num → group_ops(num)) → (num → prod(real, real)) → (num → real) → prod(real, real) → (num → num) → set(num) → (num → num → num) → ((num → num) → num) → group_ops(num) → (num → num → num) → (D → (num → num) → num) → bool |

## Members

### Packet estimates and calibration

The [open statements](cards.go) are marked in the table. The [raw packet proof](raw_packet_saturation.go) uses the [two convex costs](raw_packet_curves.go).

| Member | Statement |
|---|---|
| `TreeSectorShares` | For a tree of a given depth and every small pitch η: the mass of the root sector lies between η²/4 and η²/2; the sector of every gate lies strictly between the sectors of its two children; at every gate the least shares of both children are within a constant times η of one half; and the mass of every node is at most that of the root and at least that mass times one less a constant times η². — card |
| `PacketShadowExists` | For a number field and a height, at every large calibration integer every packet of every batch ring has a shadow frame: fresh variables and ordinary taps at fixed sites, independent of the limit systems, that make a literal output of the sector of the root, tapped at the origin, congruent to the term of the tree in every finite quotient at every dilation, of size bounded through the sizes of the leaves, at a negligible charge wherever the leaves are at hand. — card |
| `PacketShadowChoice` | Whenever a packet admits a shadow, the chosen frame and output realize a shadow together. |
| `PacketShadowAdjoin` | Adjoining the dilated frame along leaves tapped at the origin makes the output a literal shadow of the tree on the transformed leaves up to the dilated marker height. |
| `ConeAdjoinWindowType` | Recovering a window assignment from the common prefix and the added suffix preserves the sector of a label. |
| `ConeAdjoinAssignments` | When the prefix fits and its values lie in the prescribed alphabets, both projections are admissible. Together they determine the full assignment. |
| `ConeAdjoinOnto` | A window assignment lifts through adjunction whenever its prefix can be filled by an old assignment. |
| `ConeAdjoinTapValue` | When all window prefixes occur, tapping a function of the window before adjoining it gives the same value as tapping the corresponding function afterwards. |
| `ConeAdjoinTapExtension` | Adjoining a window along its common prefix and tapping a label extends the original context along the identity. |
| `ConeAdjoinExtension` | Adjoining a window with admissible prefix values extends the original context along the identity. |
| `ConeAdjoinProbeInputs` | Exchanging the new variables of the probe and window preserves their two inputs and the restriction to the old variables, including the zero tails. |
| `ConeAdjoinProbeReadings` | The two bodies on corresponding assignments read the same three tensors with the window and the probe in opposite orders. |
| `ConeAdjoinProbeRotation` | Moving the probe seeds past the remaining window variables gives a triangular map between the two orders of attachment. |
| `ConeAdjoinProbeSwap` | Attaching a probe and adjoining a window on the original variables give the same cone value in either order. |
| `ConeAdjoinSuppliedStep` | The extra cost of adjoining a window is invariant under a supplied probe step in the limit. |
| `ConeAdjoinEvaluation` | A supplied evaluation preserves the limiting increment from adjoining a window along the original inputs. |
| `GateJetBand` | For 0 ≤ a ≤ r ≤ b and τ ≥ 0, least shares at least ½ − ε with ε ≤ ⅙ put both child radii in [(½ − ε)a,(½ + ε)b]. Each child radius times τ covers rτ/3. |
| `GateJetRectangle` | Along an equilibrium ray each enlarged child rectangle covers the parent rectangle at a third of the common height, with heights weighted by vertical frequency. |
| `CalibrationPitchSmall` | Eventually the pitch is positive and below any prescribed positive bound, and the batch is nonempty. |
| `CalibrationRootWidthNonneg` | At all sufficiently large calibration integers the root sector has nonnegative width at unit depth. |
| `CalibrationScalesOrdered` | For a tree depth n and an exponent A, at every large calibration integer G the scales are in order: the marker top exceeds 3 to the n + 1 times the prefix top, the prefix top exceeds the basal depth plus G²; the batch size is the reciprocal of the slack rounded up and exceeds G to the A; and the pitch, the slack and the calibration error are each smaller than G to the −A times the next. — card |
| `JetRectangleWindow` | A bound on the product of the outer radius and the height gives the capacity condition for a rectangular jet window. |
| `GateJetProduct` | At a gate the two jet orders add on the output fragment, with a third of the input height on the common rectangle. |
| `MarkedLeavesSupply` | At every large calibration integer, in a rescaled system of positive scale with natural number indices at a place where the coefficient field is unramified, dilate the background of a packet by s > 0 and let the windows of a common top T, at most s times the marker top, be supplied at one label on the coordinates of a set of leaves, on the bands of an output band J moved to the leaves and enlarged by the slack. Then every coordinate of the output is supplied the jet at that label, of order the number of those leaves, on J, from the floor zero to the top T divided by 3 to the number of gates above the far leaves. — card |
| `PacketStepComparison` | At every large calibration integer one step does not lower the net cost of any output test by more than a fixed power of 1/G. The step adds one nonempty list of markers to every packet of a collection, at frequencies below all the old ones by a factor exp(G), for a completely split prime outside the primes of the targets with a place v; at each leaf and label it touches, the added lengths total the logarithm of the prime up to the slack and the enlarged leaf bands cover the circle of that length; and the multiplier of a leaf generates the product of the primes carried to v by the labels touched there. The bound is uniform in the number of packets and in the test. — card |
| `LevelMultiplierLength` | For calibrated periods and a filler partition, the multiplier of a whole level on a leaf for a symbol s is a positive rational integer A, so every embedding sees the same growth. Its logarithm is at most the nominal value, the logarithm of the last completion prime plus the mean over the labels of the mark length of s less that of the symbol 2, and falls short of it by at most the slack for each group above s. — card |
| `LevelAlphabetWidths` | At every large calibration integer, a packet built from a raw packet of the width w through any number of whole levels of a schedule has, on each leaf, with Ω the share of the leaf times w plus the total nominal length of its markers there over the degree: an alphabet whose logarithmic size over the batch size is the degree times Ω up to a fixed power of 1/G; entries of absolute value at most exp(Ω + (log G)⁵) at every embedding; and a root mean square whose logarithm is at most Ω plus half the logarithm of the root discriminant less half of log(2πe), up to a fixed power of 1/G. — card |
| `PacketLevelComparison` | At every large calibration integer, take a collection of packets built from packets without markers through the same number of levels of a schedule, with one symbol and one candidate at the last level and any earlier histories. For every output test its net cost is at least that of the collection truncated by the last level, less a fixed power of 1/G, uniformly in the test and in the number of packets. — card |
| `OutputDigitLattice` | For a digit frame at a calibration integer G ≥ 2 and a width index up to G, the vectors of a batch of integers with all the digits of the output zero form a lattice whose classes number the exponential of the batch size times the degree times the width; and every entry of a vector of the lattice is a multiple of the prefix modulus of every level up to G⁹⁹, so the digits of an output determine its prefixes. — card |
| `GateConvolutionSaturation` | Take independently coded fresh vectors of n field elements in the two sectors of a gate. Let σ bound both least shares from below. Choose subsectors of equal slope width whose equal-radius sums lie in the output sector. Reading the convolution at height h across that sector costs at least h times the smaller subsector mass, times the logarithm of the field size less log((1 − σ) / σ), times 2n − √(2n). — card |
| `TreeDeficitRecursion` | In a rescaled limit system put fresh inputs in finite abelian groups on the leaves of the tree, with only their taps at zero, and biadditive maps at the gates, each gate taking the fragment of its raw product on its sector; let every gate have both least shares at least one third. Then the deficit of the tap of a gate at a depth u is at most the deficit of the same gate on two fresh inputs, plus the deficits of the taps of its two children at the depth 3u; at the root the child that is a leaf has none. — card |
| `GateConvolutionBand` | If both least shares of a separated gate are at least ½ − δ with 0 ≤ δ ≤ ⅛, an output band of logarithmic length at least log m − 8δ puts both input radii into their dilation bands of ratio m ≥ 2. |
| `GateChildSubsectors` | For pitch 0 < η ≤ 1 and a central slope of absolute value at most s ≤ 1/64, if the parent covers the interval of width (1 − 16s)η² about that slope, its children have subsectors of this width whose equal-radius momenta add into the parent cone. |
| `TreeGateSectors` | For fixed depth and small pitch, each gate admits equal-width child subsectors whose equal-radius sums lie in the gate sector. The smaller mass is at least the root mass times 1 − cη. |
| `FreshGateTest` | A test can read any function of the two fresh letters with values in the output group. The third leg taps that function at the origin and a single mask reads it across the gate sector. |
| `FreshProductMask` | The two origin taps supply the tap of any group-valued function of the two letters. Adding its leg cannot increase the mask cost. |
| `WindowMaskIncrement` | For one mask and no windows, the gain over the move to zero is at most the cost of the mask on the test body. |
| `GateMaskCost` | The cost of the mask on a raw product is bounded by the tap cost of the corresponding gate on two leaves. |
| `FreshLeafDeficit` | Reading any one fresh leaf at nonnegative depth spends its full capacity, even when the leaf is followed by other inputs. |
| `TreeGatePitch` | The share and subsector bounds hold at every gate with one choice of constants for the whole tree. |
| `TreeVectorGates` | The coded convolution maps are biadditive on the carriers and the dyadic lengths split exactly at each gate. |
| `GateConvolutionCost` | Apply the field estimate to the gate test and compare its mask with the gate tap. The two input codes are independent. |
| `GateConvolutionDeficit` | A lower bound for the tap cost of one coded vector gives a deficit bound uniform in all output lengths up to the root length. |
| `TreeDeficitBound` | A deficit at most uA at each fresh gate and zero at the leaves gives a root bound of (1 + 3(6ⁿ − 1)/5)uA. The near child is a leaf. |
| `TreeConvolutionSaturation` | Fix a tree depth and a small positive pitch η. In a rescaled limit system realizing a zero-scale cost, put on each leaf a fresh vector of coefficients of a finite field, of the share of the leaf in a length k that the common denominator of the shares divides, with only its tap at zero, and at each gate multiply the polynomials and take the fragment on the sector of the gate. The deficit of the tap of the root vector at a depth u ≥ 0 is at most a constant of the tree times its capacity, u times the mass of the root sector times k times the logarithm of the size of the field, times 1/√k + η. |
| `RawLeafDigitSize` | Group the residue digits of a leaf into words to count its letters over all active primes. |
| `RawPrimeMass` | Counting the near alphabet twice gives the log size of all output digits, with no rounding of their lengths. |
| `RawLeafShareSize` | Decoding preserves cardinality, so each raw alphabet contributes the log size prescribed by its leaf share. |
| `RawLeafLogSize` | The logarithmic sizes of all leaf alphabets sum to the batch size times the degree times the raw width. |
| `RawLeafCapacityBound` | For a sufficiently small pitch the sum of the capacities of the leaf taps through any nonnegative height is bounded by the raw digit budget times that height and the root width. |
| `RawPacketUpperThreshold` | One threshold gives the chosen shadow, positive mass, ordered gate sectors and the leaf cost bound for every raw packet at the specified height parameter. |
| `PacketLeafSectorsOrdered` | Every leaf sector of a packet with a shadow is a strict interval. |
| `BatchProductAdditive` | The batch product distributes over pointwise addition in each variable. |
| `BatchDigitIdealZero` | The zeroth digit ideal at a prime is the set of batch vectors. |
| `BatchDigitIdealAdditive` | Each digit ideal is closed under pointwise addition and subtraction. |
| `BatchDigitSeparatesFinite` | A single digit precision separates all pairs in any finite set of batch vectors. |
| `BatchDigitIdealAntitone` | Vanishing through b digits implies vanishing through every shorter prefix. |
| `BatchDigitIdealMul` | Multiplication by an integral batch vector preserves every digit ideal on either side. |
| `BatchProductFilteredCongruence` | Knowing the factors through k further digits beyond their levels determines the product through k further digits beyond the sum of those levels. |
| `BatchProductCongruence` | Changing both input vectors modulo a digit ideal preserves the product modulo that ideal. |
| `BatchDigitFiltration` | With a constant shift of weight at least N, multiplication adds the numbers of guaranteed initial zero digits in the batch ring. |
| `BatchDigitSingleton` | A batch vector supported at one slot meets the digit bound exactly when that coefficient does. |
| `BatchDigitLift` | The vector with cδᵗ at slot s and zero elsewhere lies in Iⱼ for j = tN + s. It lies in Iⱼ₊₁ exactly when c ∈ P. |
| `BatchDigitCRT` | One batch vector realizes prescribed initial digits at any finite collection of prime ideals, with the precision allowed to vary by prime. |
| `GateDepthAverage` | The equilibrium depth is at least the mean depth less the share error times the absolute difference of the depths. |
| `RawSlotDepthStep` | For either sign of the gradient, averaging the input degrees and routing their tags gives a parent depth with twice the share error added to the loss. |
| `RawSlotTruncation` | Truncation splits off one lift and keeps the remainder at the same degree in the correction. |
| `RawCorrectionDepth` | All terms in the correction reach the requested depth once the gradient reaches the threshold. |
| `RawSlotReadback` | When the corrections agree, equality of the truncations is equivalent to equality of the selected residue coefficients. |
| `RawCorrectionArgument` | Summing the images of finitely many arguments in one sector preserves the sector type and the target carrier. |
| `RawCorrectionSupply` | The truncated correction is supplied whenever every summand is available at or above the requested depth. |
| `RawSlotFibers` | On each fiber of the correction, the truncation and the field coefficient determine one another on a large set of indices. |
| `RawCorrectionTap` | The correction is a valid supplied reading at the output depth when the two lists meet the root depth bounds. |
| `RawSlotLabeledBounds` | Use the disjoint leaf names to realize all refined trees on the joint digit window and transfer the projection and depth bounds from each prime. |
| `RawSlotCurveBounds` | Convex costs for the two readings compare with the given zero-gradient costs. The field curve has a linear growth bound. If $2e(qM)\le 1$, the curves coincide for $z\ge 2qMh$. |
| `RawSlotReadingCosts` | Evaluating both projections of the same tree bounds the field cost for signed gradients and identifies the two costs beyond the depth threshold. |
| `RawPositiveListCost` | Given the two lists with their root depth bounds, all truncations together cost as much as the corresponding field coefficients at and above the threshold. |
| `RawConvexComparison` | A midpoint inequality for F and a convex comparison cost D of growth slope B give F(0) ≥ D(0) − 2Bb from the two comparisons at b and 2b in the ultrafilter order. |
| `RawShadowCharge` | Adjoining the same shadow frame in two contexts changes their value difference by at most one pitch times the batch size and the root width, provided both contexts supply the decoded leaves at zero. |
| `RawLeafExtensionInputs` | The coordinates of a leaf test carried into an extension give legal packet letters tapped at zero. |
| `RawPacketAdjoinLabel` | Determination of a coordinate label by the packet label on integral batches passes to the recovered assignments in the root sector. |
| `RawPacketLeafTaps` | The coordinate taps on the leaf window supply every additive image of the transformed leaf at depth zero. |
| `RawLeafExtensionShadow` | The packet shadow holds over an extended leaf test after adjoining the frame and reading the common prefix by coordinates. |
| `RawLeafShadowCharge` | Two extensions retaining the coordinates of a leaf test at zero incur the same frame charge up to the batch mass times the pitch. |
| `RawDigitsSupport` | A prime ideal carrying a positive number of digits contains the auxiliary integer or one of the fixed primes. |
| `RawActivePrimes` | The active prime ideals form a finite set and the shift has order one at each of them. |
| `RawFieldCostSum` | Sum the field lower bounds with one common batch error, charging the error in proportion to the field capacity. |
| `RawPrimeScales` | Active lengths are multiples of the tree denominator and control the batch size uniformly. |
| `RawDigitsDivisible` | The denominator of every leaf share divides every digit count. A positive count is at least the batch size divided by eight times the degree. |
| `RawDigitsBound` | The number of digits at any prime is at most a fixed multiple of the batch size times G¹⁰⁰, uniformly in the frame and the truncation index. |
| `RawWidthBound` | The width is nonnegative and bounded by G¹⁰⁰ times a constant depending only on the fixed primes. |
| `BatchDigitLiftProduct` | Two monomial lifts multiply by adding their degrees, with a factor of δ when the sum reaches the batch size. |
| `BatchDigitGradedProduct` | If two vectors agree with monomial lifts through one further digit, their product agrees to the same precision at the sum of the levels with the lift of the coefficient product. |
| `BatchDigitLiftAdd` | In digit indices, multiplying the lifts of two coefficients gives the lift of their product at the sum of the indices. |
| `BatchDigitLayerRepresentatives` | A vector of level j agrees with a monomial lift at j modulo level j + 1. |
| `BatchDigitUniqueLayer` | From a complete set of residues there is exactly one lift at the given level whose removal reaches the next level. |
| `BatchDigitExpansion` | Given residue representatives, every batch vector has a unique digit string up to any prescribed length. |
| `BatchDigitSynthesis` | The sum of the lifts of a finite list of integral digits is a batch vector. |
| `BatchDigitClassifier` | Two batch vectors have the same code in a finite image exactly when their difference lies in the digit ideal. |
| `BatchAdditiveQuotient` | A class map on integral batches whose kernel is closed under sums transports addition to an abelian group on its image. |
| `BatchDigitLatticeFiniteImage` | The classes of a digit lattice supported at finitely many primes have finite image. |
| `BatchQuotientProductGate` | If changing either representative preserves the product class, multiplication descends to a biadditive gate on the quotient. |
| `BatchDigitLatticeCongruence` | The simultaneous digit bounds are closed under sums and are preserved by changes of representatives in a product. |
| `BatchDigitQuotient` | Every finite truncation admits a finite abelian code group with a biadditive product and the prescribed kernel. |
| `BatchDigitSubgroup` | The image of a digit ideal under an additive class map is a finite abelian subgroup. Its inclusion into the ambient quotient is a homomorphism. |
| `BatchDigitTruncation` | Passing to a shorter prefix induces a surjective group homomorphism between the two digit quotients. |
| `BatchDigitLayerEmbedding` | Lifting each residue to the specified coordinate with the chosen power of the shift embeds the additive residue group into the quotient ending at that digit. |
| `BatchDigitLeadingMap` | On classes vanishing below the indicated digit the truncation factors through the residue embedding. Applying the inverse of the embedding on its image to the truncated class gives an additive leading coefficient map. |
| `BatchDigitLayerMaps` | For every level below the length of a batch quotient, there are compatible truncation, residue embedding and leading coefficient homomorphisms. |
| `BatchDigitLeadingProduct` | On products of two filtered classes the leading coefficient at the sum of the indices is the product of their leading coefficients. |
| `DigitFramePrime` | The batch has positive length and there is a prime above the auxiliary prime at which the nonzero shift has order one. |
| `BatchBasisIntegral` | The chosen basis is integral and each of its active entries lies in the ring of integers. |
| `BatchCoordinateDecoding` | Decoding in the integral basis is additive, depends only on the first N blocks and recovers every batch vector from its coordinates. |
| `AdditiveAgreementByBasis` | Two additive maps to complex sequences depending on a finite prefix agree if they agree on its unit vectors. |
| `BatchStructureOnBasis` | Decoding the structure constants gives the batch product of the two basis monomials, including the factor of δ when their degrees sum to at least N. |
| `BatchProductByBasis` | An additive decoder depending on the first d coordinates preserves products if it does so on pairs of unit vectors. |
| `BatchLiteralReduction` | An additive, multiplicative decoder recovering each integral batch from its coordinates pulls a finite batch quotient back to a literal quotient. |
| `BatchLiteralClassMap` | An integral batch quotient has a coordinate reduction with the same group, the same multiplication and the same class on each integral batch. |
| `RawPacketLiteralQuotient` | The given label for the simultaneous digit classes is a literal quotient on batch coordinates. |
| `BatchDigitLiteralQuotient` | At a prime where the nonzero shift has order one, each digit truncation is a literal quotient in the chosen integral basis. |
| `BatchLiteralSeparatesFinite` | A literal quotient at one such prime distinguishes all the batches of a given finite set. |
| `FrameOutputQuotient` | One literal quotient recovers the output on all assignments to a frame with finite alphabets. |
| `PacketShadowOutputArgument` | Additional taps preserve the frame assignments. A group-valued encoding of the output is a root argument if the distinguished root leg determines the output. |
| `PacketRaisedOutputFree` | A quotient separating the outputs makes every output label free in the frame with raised leaf readings through the shadow precision. |
| `PacketRaisedShadow` | The frame with raised leaf taps carries the shadow on the original assignment through the marker top. |
| `TreeReductionFormed` | Reducing the literal tree over finite abelian groups with a biadditive product gives a well-formed term with the prescribed group and root sector. |
| `BatchDigitClasses` | Local digit prescriptions at finitely many primes specify a nonempty coset of the digit lattice. |
| `BatchApplyIntegral` | A matrix with integral entries in the batch sends integral batch vectors to integral batch vectors. |
| `RawLeafIntegral` | Every transformed letter of a packet belongs to the set of batch vectors. |
| `RawPacketLetterDigits` | The scaled packet letters correspond bijectively to the residue digits on the active primes of their leaf. |
| `RawLeafDigitBijection` | Every choice of residue digits on the active slots determines one letter and each letter has a unique choice on those slots. |
| `RawLeafRepresentatives` | At each raw leaf exactly one letter realizes each compatible collection of local residues after applying the matrix to the decoded vector. |
| `VectorCodingExists` | The additive groups of a finite field along an initial interval give a finite code for its vectors with zero padding. |
| `VectorCodingRange` | Every field element occurs at each active position of a vector code. |
| `VectorCodingProjections` | The coordinates of a coded vector are homomorphisms into the additive field group and separate the codes. |
| `VectorProjectedCostLower` | A deficit bound for one vector tap gives a cost lower bound for all its coefficient taps at the same height. |
| `FreshVectorCostLower` | For a formed term on fresh group variables, the deficit of the encoded root bounds the cost of reading all coordinates at one height. |
| `GateTreeReadings` | In a realized tree with one gate law per level, each leaf reading is tempered and agrees with its input on assignments on a large set of indices. Each gate reads a fragment of the product. |
| `GateTreeProjection` | If the projections intertwine the gates and match the leaves, the projected first root is tempered and congruent at every depth to the second root in their common realization context. |
| `GateTreeFormed` | Biadditive gates between successive levels of the tree give a formed term with the stated output group and root sector. |
| `GateTreeCostSum` | The deficits of the single vector readings bound the sum of all coefficient reading costs over the independent trees. |
| `RawPrimeWindows` | Use the same convolution groups for the lower bound and the per-prime readings. The independent digit window retains the lower bound and the sum of the output weights. |
| `RawPrimeTreeCost` | The independent residue trees have admissible coefficient readings and satisfy the packet lower bound. |
| `FreshPlacedFunctionTap` | A function of independent variables on a single sector is supplied at any depth attained by the coordinates that determine it. |
| `FreshGradientConvex` | Moving independent inputs and requested depths linearly in one real parameter makes the term list cost convex in the ultrafilter order. |
| `FreshMappedDigitOnlyCost` | A complete set of digits on each input sector has the same cost as the original letters for terms read through arbitrary maps of those letters. |
| `FreshContextProduct` | On a field the cone product of two fresh contexts is the fresh context whose alphabets and sectors concatenate. |
| `FreshBlocksProduct` | `TermFiniteProduct` at the fresh contexts of an enumerated family of blocks: their admissible lists multiply into one list on the staged product, with disjoint labels, relabelings and the summed lower bound. |
| `FreshProductFold` | On the fields the product of $r$ fresh contexts of arity $d$ is one fresh context of arity $rd$ whose coordinate $sd+l$ carries the alphabet and sector of leaf $l$ of block $s$. |
| `FreshProductReadings` | The active labels of the fold are the leaves' labels, and the carried reading at the label of leaf $l$ of block $s$ reads the coordinate $sd+l$. |
| `VectorDigitProductReadings` | Numbering the blocks in reverse order gives inverse addresses for the output digits. The resulting list preserves validity and cost, and the weight of each factor occurs once per digit. |
| `FreshProductCoordinates` | The product's labels are relabeled onto the coordinates $sd+l$; the list keeps the leaves' groups and sectors and its cost. |
| `FreshLetterDigits` | A list on letters coding vectors of field digits, with sectors agreeing with the context's on the letters, pulls back to the digits: they are numbered together, each letter's digits pack into exactly one letter, and the cost is kept. |
| `FreshProductDigits` | A finite family of admissible lists on fresh digit tests is one admissible list on the fresh context of all their digits, counting every block's weight once per output and retaining the summed lower bound. |
| `GateTreeCostLower` | On the fresh tree context the one-entry deficit bounds the price of all the output coefficients together. |
| `VectorCodingMap` | Homomorphisms into the individual coefficient groups give a single homomorphism to the code group for vectors of the prescribed length. |
| `VectorConvolutionGate` | Codes for two length N inputs and one length 2N output admit a biadditive gate computing padded convolution. |
| `VectorTapCostLower` | Subtracting the deficit bound from the tap capacity gives a lower bound in units of the coefficient alphabet. |
| `WindowZeroCostRealization` | A single rescaled system over the prime two realizes the costs of all admissible tests at scale zero. |
| `WindowTestBareValue` | With no masks or windows the test value is the value of the body. |
| `WindowTestTapBody` | Appending one tap to a test appends the corresponding leg to its body. |
| `WindowTestTapsStep` | The next reading in a list at a common height adds one tap to the body of the prefix. The empty prefix uses the original test. |
| `WindowTapOrder` | If one label determines another on assignments, its tap costs at least as much at the same site. |
| `RawPacketTapCost` | For an unmarked packet the net cost of one output label is the normalized increase in frame cost on adding its tap. |
| `RawPacketTapLimit` | In a realizing system the difference of the two body values represents the net cost times the normalizing mass. |
| `RawPacketEvaluationTap` | For a supplied evaluation starting at the packet’s leaf readings at zero, the recovered output tap costs the packet net cost multiplied by the batch mass in the limit. |
| `RawPacketEvaluationReadback` | In the extension by the recovered packet label the realized quotient root is supplied at the requested depth. |
| `RawPacketZeroCost` | The singleton quotient reading of the leaf window costs at most the mass times the sum of the net packet cost and one pitch. |
| `RawPacketDigitCost` | The reduced packet tree has the same upper bound over independent digits. The decoding of a leaf is local to its sector. |
| `RawPacketZeroComparison` | Past one threshold the rescaling, the leaf window and the quotient are chosen together as a zero-scale realization of the label's literal quotient, whose root tap over the leaf letters costs at most the mass times the sum of the packet net cost and one pitch; the packet has no markers and positive root mass. |
| `RawPacketEvaluationProbeBound` | A probe supplied by the recovered packet output after adjoining the frame costs at most the normalized packet charge plus the pitch error, scaled by the batch mass. |
| `RawPacketRaisedBound` | An output label costs at most the normalized charge for raising the frame when its tap is free afterwards and raising preserves the order of the tapped values. |
| `RawPacketUpperInFrame` | The leaf capacity bound on a packet shadow with ordered sectors bounds the net cost of every output label through the marker top. |
| `RawPacketUpperBound` | For large calibration integers every label of an unmarked raw packet costs at most the degree times the raw width times its depth through the marker top. |
| `RawPacketLiteralDominates` | For positive mass the literal tap costs at least as much as any label of the same output at the same depth. |
| `RawCalibrationLoss` | The scale estimates meet the digit separation condition and beat any fixed inverse power at a common threshold. |
| `RawUniformBudget` | The same threshold controls the gain and the combined losses for all admissible parameters with a common coefficient bound. |
| `RawCostBounds` | Two comparisons at b and 2b and the bounds at zero transfer the field estimate to both packet costs. |
| `RawPacketGradientComparison` | Given the two cost curves in the form `RawPacketCurves` gives them, with the field lower bound and the literal upper bound, one threshold suffices for the two absolute errors. |
| `FiniteSlotGate` | Finitely many biadditive maps with common input groups are projections of a single biadditive gate. |
| `FiniteSlotProductGate` | A single gate realizes a finite family of pair products when the chosen inputs map additively to the ambient group and each product lands in the specified subgroup. |
| `RawSlotDigitInput` | The slot input at each leaf agrees with both original readings at the origin. Its selected lifts need only one digit each, while the final remainder may use every digit on the leaf. |
| `RawSlotLeafValue` | The selected lift slots and the last remainder of a letter give a slot input whose sum is its actual quotient class and whose leading coefficients are the prescribed digits. |
| `RawSlotLeaf` | The free pair of slot lists has a total in the quotient and a vector of leading coefficients. Each is a homomorphic image. |
| `RawSlotPairGate` | A biadditive gate records each input pair separately, sums pairs into tagged slots and takes the total to the product of the two totals. |
| `RawSlotStep` | A gate on two groups of tagged slots carries both the product of the totals and the convolution of the leading coefficients. Its individual pair projections are available before summation. |
| `RawPrimeSlotData` | For one active prime the slot data of the quotient: the residue field with its reduction, the digit grades and digit truncations through the digit count, and the residue codes that multiply by field convolution. |
| `RawPrimeReadings` | A letter at each leaf determines a single refined input. On that tree the two root maps are compatible with truncation and the leading field coefficient at every requested degree. |
| `RawSlotRefinement` | One refined tree projects both to the quotient tree and to the convolution tree. In every realization the same root slots also satisfy the signed depth estimate. |
| `RawSlotLevels` | For a sequence of lengths doubling towards the root, one choice of a group and both projections at each far level and a free near leaf suffices for the whole tree. |
| `RawSlotRootDepths` | For $z\ge0$ each gate halves the remainder gain. For $z<0$ the remainder correction stays at $z$. In either case the loss at the root is at most $2(n+1)\varepsilon\lvert z\rvert$. |
| `RawSlotTreeTemperature` | Slot depths propagate from leaves to the root when each routed pair attains the depth of its parent slot. |
| `RawSlotRouting` | Adding indices sends each pair of child slots to a parent slot. The pairs reaching a lift slot are indexed exactly once by the convolution interval. |
| `RawSlotCodingExists` | Two lists of elements of finite abelian groups, one ending just before L and the other at L, admit a joint coding with additive projections. |
| `GateSumFibres` | A biadditive gate on two finite sums equals the sum of the pairwise outputs grouped by any map to a finite set. |
| `RawSlotFieldProjection` | Reading the leading parts of the first slots gives a homomorphism to the coded vector of field coefficients. When the pairs of lifts have the prescribed leading products, this projection sends their sums to the convolution code. |
| `RawSlotTemperature` | When every contributing product reaches a given depth, the projection of a gate fragment onto their slot is supplied at that depth. |
| `RawSlotLeadingSum` | When the products in a lift slot have the prescribed leading terms, reading its sum gives the corresponding coefficient of the field convolution. |
| `RawPacketCurves` | A raw prime frame, a zero-scale realization and the tree shares at the pitch give convex costs $F,D$ with $F(0)\le Y$ and the field lower bound on $D(0)$. The growth bound on $D$ holds for real gradients. If $4r\varepsilon qR\le1$, the costs agree along the filter for $z\ge 2qRh$, where $R$ bounds the digit counts. |
| `RawPacketSaturation` | For every sufficiently large calibration integer $G$, the quotient and literal taps of a raw packet both have net cost within $G^{-A}$ of $[E:\mathbb{Q}]wh$, uniformly in the width index and the allowed height $h$. |
| `PacketOutputCalibration` | At every large calibration integer, take a collection of packets, each built from a raw packet of its own width through its own number of levels of one schedule, from none to all. Tap every literal output through one depth u up to the prefix top and every output modulo the prefix modulus of a level L, up to twice the number of prefix levels, through the prefix top. The net cost for one packet is the degree times u times the mean width less log of the modulus, plus the degree times log of the modulus times the prefix top, up to a fixed power of 1/G, uniformly in u, in L and in the collection. — card |
| `AuxiliaryPrimeFrame` | If every interval (X, 2X] with X large holds at least X/(2·[E:ℚ]·log(2X)) primes that split completely in E, then at every large calibration integer there is a digit frame for a given finite set of primes: an auxiliary completely split prime outside the set with logarithm near (log G)³, digit numbers that are multiples of the common denominator of the shares, and a nonzero integer of E of order one at every prime above the auxiliary prime or the set, of absolute value at most exp((log G)⁴) at every embedding. — card |
| `LeafAlphabetsExist` | At every large calibration integer and for every digit frame there are matrices, one for each leaf and the same for every width index, with integers of E of absolute value at most exp((log G)⁴) for entries, such that each leaf has a raw alphabet at every width index up to G: its vectors, multiplied by the matrix, run once through all the strings of the digits of the leaf, and it has the stated size, bound on the entries and root mean square. — card |
| `PacketLevelExists` | At every large calibration integer, for calibrated periods and a filler partition, every packet of the tree can be taken through any level of the schedule for any symbol and any candidate: there is a packet that arises from it by the steps of the level, and it is again a packet of the tree. — card |
| `WindowTestJoinAssignments` | The join and the product of the two bodies have the same assignments. |
| `WindowTestJoinAssignmentParts` | Splitting a joined assignment at the first arity gives an assignment of each test. |
| `WindowTestJoinLeftType` | A tap of the first test retains its type when read on the first block of variables. |
| `WindowTestJoinRightType` | A tap of the second test retains its type when read on the second block of variables. |
| `WindowTestJoinOn` | The join of two admissible tests is admissible. |
| `WindowTestJoinBody` | For nonempty assignment sets the body of a join is the product of the bodies. |
| `WindowTestBodyOn` | The body of an admissible test is a context over any field. |
| `WindowTestLimitContext` | An admissible test defines a limit context wherever the scalar data give tensor functionals on a large set. |
| `WindowTestLabelsFinite` | The labels on every leg of an admissible test form a finite set. |
| `WindowTestLegExplicit` | Each active leg of a test gives an explicit tap in its body at the indicated site. |
| `WindowTestVariable` | A coordinate has its own sector as type and takes values in its prescribed alphabet. |
| `FreshContextWindow` | A fresh context with inhabited alphabets is exactly a window reading its own variables at zero. |
| `FreshInputTaps` | Each variable in a fresh context of finite abelian groups is tempered and supplied at zero. |
| `FreshLimitContext` | A fresh context of finite inhabited alphabets in positive sectors is a limit context. |
| `WindowDigitLeg` | A digit read explicitly on a window leg at the origin is supplied in its leaf sector. |
| `WindowDigitInverse` | A family of origin legs separating the letters of one variable supplies that variable at depth zero. |
| `WindowTapListData` | Attaching surjective taps to a window preserves its variables and realizes the enlarged window on every assignment. |
| `WindowDigitRange` | A digit has the same range on the whole window as on its own alphabet. |
| `WindowDigitContext` | A digit window whose sublists separate each leaf alphabet defines a limit context. |
| `WindowDigitTap` | A function of one active letter with values in a finite abelian group is supplied at its zero-depth coordinate leg. |
| `WindowLiteralReading` | A coordinate reading supplies every integer vector decoded from the letter at each depth up to the site of the reading. |
| `WindowLeafExtensionReading` | An extension retaining the indices of the original variables keeps a coordinate in its alphabet and supplies every decoded vector at the original tap depth or below. |
| `WindowLeafProbeExtensions` | A probe chain and one further probe both extend the leaf test along the identity. The original coordinates retain their letters. |
| `WindowRaisedLiteralReading` | The m appended taps supply any literal value decoded from an active coordinate among the first m, at the common height. |
| `WindowLeafAdjoinExtension` | Reordering the leaf readings after the frame gives an extension along the identity at unit scale. |
| `WindowLeafAdjoinBody` | Adjoining a test to the coordinate readings of its first variables gives the body with those readings prepended. |
| `WindowLeafAdjoinTap` | When the leaf variables keep their indices in an extension, tapping the recovered frame output gives the same value as adjoining the tapped frame. |
| `WindowLeafAdjoinValue` | Moving a block of coordinate readings from before the frame to the end of its legs preserves the cone value. |
| `WindowLeafAdjoinZero` | Adjoining the frame along its first coordinates at depth zero preserves its value when the corresponding taps already occur there. |
| `WindowLeafEvaluationValue` | Along a supplied evaluation from the coordinate readings at zero, the increment of adjoining the frame equals the difference of the original frame and leaf values in the limit. |
| `WindowLeafEvaluationTap` | An output tap after adjoining a frame to an evaluation on its leaf coordinates costs as much in the limit as the tap on the original frame. |
| `WindowLeafProbeBound` | If the recovered output tap supplies a probe on the adjoined frame, its original cost is bounded by that tap plus the change in frame charge. |
| `WindowOriginRestriction` | At the origin a list of taps read from the coordinates of another word gives a restriction through truncations. |
| `WindowOriginSwap` | Appending each of two origin windows to the other gives contexts related by a permutation of the two blocks. |
| `WindowOriginPair` | When both tap lists cover their respective target groups, exchanging the order of the origins preserves the active data up to permutation. |
| `WindowLetterUnpack` | Replace an origin tap of each letter by the independent digits encoding it on the same sector. The term cost is unchanged. |
| `WindowDigitUnpack` | If the digits of each variable encode its letter bijectively, splitting the letters into independent variables preserves term costs and the assignment reads back every digit. |
| `WindowOriginCost` | Two origin windows supplying each other’s surjective taps give the same joint term cost. |
| `WindowOriginPermutation` | Permuting origin taps with unchanged variables gives an identity extension and mutually restricting bodies on the origin. |
| `WindowTestLegPermutation` | Permuting the legs while keeping their readings and sites gives a context extension along the identity. |
| `WindowTestTapsBound` | Raising a list of readings from zero costs at most the sum of the individual alphabet bounds. A further tap gives at least its original total value. |
| `PacketFrameRaise` | When the initial legs read the leaves at the origin, appending leaf readings costs at most the sum of their individual bounds and preserves the comparison after a further tap. |
| `WindowPrependOn` | Prepending the first m coordinate readings to the original legs preserves separation of assignments. |
| `WindowLeafLabels` | The labels of a coordinate reading range over the number labels of the corresponding alphabet. |
| `WindowLeafTestOn` | Reading m coordinates with finite nonempty alphabets and admissible sectors at one depth gives a test with no masks or windows. |
| `TreeShadowTapped` | Through the precision of the shadow, a common tap of the leaves supplies the reduced root in any admissible literal quotient. |
| `WindowTestReadingsOn` | On one large set of indices every reading is a probe with a valid argument. |
| `WindowTestJoinReadings` | Interchanging the first block of windows with the second block of masks puts the readings in test order. |
| `WindowZeroCostAddition` | Additivity on a large set of indices passes to the zero-scale costs of the three tests. |
| `PacketReadingLegs` | The windows preserve the frame legs, and a list of k output taps adds k legs. |
| `PacketReadingMarkerOn` | An admissible packet reading is a marker test. Every window has denominator one and a constant top across its whole sector. |
| `WindowTestJoinCost` | The join of two admissible tests is admissible and costs the sum of their costs. The two lists of readings act on separate blocks of variables. |
| `WindowTestPileCost` | A pile of tests costs the sum of the costs of its tests. If the first N tests of a family are tests over a number field with sector ends in the given set, their pile is such a test and its zero-scale cost is the sum of their costs; so the cost of a pile does not depend on the order of its tests. The pile of no test is the test with no variable, leg or reading, which costs zero. It is read at the frames of a collection of packets, whose pile is the background of the collection, and at the packets with their markers. — card |
| `PacketReadingSplitCost` | A collection of packets with an output test whose taps each read the packets of one of two parts costs the sum of the costs of the two parts, each with its own packets, markers and taps. The parts may be interleaved in any way: e₀ and e₁ number the packets of the two parts inside the collection, one-to-one and with every index of the collection in one of the two images, and t₀ and t₁ number their taps inside the list of taps in the same way. A tap of a part has its depth, and its letter is a function of the outputs of the packets of the part alone, the same function of them as in the part read by itself. It is an equality, so it is used in both directions, and the costs are those of the whole tests, markers included; the backgrounds, which are piles of frames, split by WindowTestPileCost. Every packet with its markers is asked to be an admissible test. With no tap it is the additivity of a pile, and a part may be empty. — card |

### The literal encoding ([literal_vector.go](literal_vector.go))

| Member | Statement |
|---|---|
| `LiteralCodeInjective` | The chosen literal encoding gives different vectors different letters: two vectors of a batch of n integers of a number field inside ℂ that have one letter are equal. — card |
| `LiteralVectorOfCode` | The vector that the letter of a batch vector stands for is the vector itself, for a vector of a batch of integers of a number field inside ℂ. |

### The shape of taps and piles ([pile_shape.go](pile_shape.go))

| Member | Statement |
|---|---|
| `WindowTestTapsMoved` | The table of taps of a test at one family of depths is the table of the same taps at any other family of depths, moved to the sites of the first: the legs of the test keep their sites, each tap stands at its depth of the first family, and the mask tops and the window tops are those of the test. |
| `WindowTestTapsFields` | The table of k taps on a test has k more legs, the tapped values and the sites of the test followed by those of the taps at their depths, and every other field of the test. |
| `WindowTestPileMasks` | A pile of tests without masks has no mask. |
| `PacketPileMasks` | A pile of packets has no mask. |
| `PacketPileWindowLegs` | The windows of a pile of packets read legs of the pile: if each packet of the pile is a packet of the tree with a shadow frame, the leg a window of the pile names is below the number of legs of the pile. — card |

### The frame of jets at a prime ([jet_frame_at_prime.go](jet_frame_at_prime.go))

| Member | Statement |
|---|---|
| `JetFrameAtPrime` | Let a rescaled limit system of positive scale κ induce W on a number field E Galois over the rationals and unramified at the prime p, and let φ be an element of the Galois group that acts on the integers of E as the p-th power modulo W. Then some valuation ring O of the algebraic numbers above p cuts the integers of E in W, has φ for its Frobenius element in E, and is the reference place of a frame of jets on the system, of the scale κ, with conjugations onto the places of the indices. |
