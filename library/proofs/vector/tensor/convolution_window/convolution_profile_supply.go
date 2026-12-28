package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_integral"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CoefficientSupply — a convolution coefficient of the fresh
// inputs is supplied under the residual probe on the hull: the coefficient
// is the sum over its diagonal of the products of two input letters, each
// product supplied by hypothesis, and a sum of supplied readings on the hull
// is supplied, by finite induction on the diagonal starting from the zero
// reading (the group identity, supplied by every probe).
var CoefficientSupply = coefficientSupplyThm{family.Add(registry.ProofEntry{
	Name: "CoefficientSupply",
	Key:  "prop_4d7da5c15e88ca47",
	Reading: "S is the local limit system at the scale κ / b with an ultrafilter; K is the " +
		"fresh context of its blocks with k inputs on each of the two sectors, f their readings " +
		"and x the readings carried to the attachment Z of the ray at the parameter t; pv is a " +
		"profile on the hull. The product of the letters i and k + j of the pulled word is a " +
		"reading of Z, and it is what the hypothesis supplies under the residual probe.",
	Build: family.Theorem(Statement{
		Binders: "∀k:num. " +
			"∀S:window_system(D). " +
			"∀Z:(D → cone_context(rational_function(complex))). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀pv:((num → real) → real). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀x:(num → D → (num → num) → num). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀t:real. " +
			"∀f:(D → num → (num → num) → num). " +
			"∀b:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real. " +
			"∀r:num.",
		Hypotheses: []string{
			"ultra_on(S.filter)",
			"∀i j:num. " +
				"    i < k ∧ j < k ⇒ " +
				"    window_supplied(S, " +
				"        Z, " +
				"        profile_probe(S, conv_hull(I₁, I₂), &0, pv), " +
				"        λz:D. λy:(num → num). " +
				"            module_sum(S.ring(z).mul, " +
				"                S.ring(z).one, " +
				"                {r₄:num | r₄ < 2}, " +
				"                λr₄:num. x(COND(r₄ = 0, i, k + j), z, y)))",
			"K = λz:D. conv_fresh(S, z, k, I₁, I₂)",
			"Z = λz:D. probe_list_attach(window_field(S, z), K(z), O(t, z), f(z), 2 * k)",
			"f = λz:D. conv_readings(S, z, k)",
			"x = λi:num. probe_limit_carry(K, λz:D. λj:num. j, λz:D. f(z, i))",
			"local_limit_system(H, p, κ / &b, S)",
			"two_sectors(I₁, I₂)",
			"momentum_profile(conv_hull(I₁, I₂), &0, pv)",
		},
		Conclusion: "window_supplied(S, " +
			"    Z, " +
			"    profile_probe(S, conv_hull(I₁, I₂), &0, pv), " +
			"    probe_limit_carry(K, λz:D. λj:num. j, λz:D. λy:(num → num). conv_coeff(S.ring(z), k, r, y)))",
	}, func(
		arg *Argument,
		k *Expr[Nat],
		S *Expr[WindowSystem[D]],
		Z *Arrow[D, ConeContext[blockScalar]],
		I1, I2 *Expr[Prod[Real, Real]],
		pv *Arrow[Fun[Nat, Real], Real],
		K *Arrow[D, ConeContext[blockScalar]],
		x *Arrow[Nat, Fun[D, Fun[Fun[Nat, Nat], Nat]]],
		O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
		t *Expr[Real],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		b *Expr[Nat],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		r *Expr[Nat],
		ultra, products, freshDef, attached, readingsDef, coordinates, local, sectorsOf, suppliedProfile Fact,
	) {
		sectorParts := arg.Conjuncts(
			arg.Unfolded(sectorsOf, TwoSectorsDef),
			"The first sector has positive width",
			"The second sector lies above the first",
			"The two sectors have the same width")
		fresh := arg.Unfolded(freshDef, ConvFreshDef)
		readings := arg.Unfolded(readingsDef, ConvReadingsDef)

		system := arg.Have(
			"Use the window limit system",
			"probe_limit_system(S.filter, window_field(S), window_valuation(S), window_price(S))",
			By(
				local,
				At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S),
				At(tensor_window.WindowSystemLimit, H, p, S)))
		ordered := arg.Have(
			"The hull of the two sectors is nonempty",
			"fst(I₁) < snd(I₂)",
			ByArith(sectorParts[0], sectorParts[1], sectorParts[2]))
		residual := arg.Let("Φ", arg.Term("profile_probe(S, conv_hull(I₁, I₂), &0, pv)"))
		probe := arg.Have(
			"The residual profile defines a limit probe on the hull",
			"probe_limit_on(S.filter, "+
				"    window_field(S), "+
				"    window_valuation(S), "+
				"    window_group(S), "+
				"    λz:D. conv_hull(I₁, I₂), "+
				"    Φ)",
			Derive(func(arg *Argument) {
				admissible := arg.Have(
					"Read the width and profile hypotheses on the hull",
					"fst(conv_hull(I₁, I₂)) < snd(conv_hull(I₁, I₂))",
					ByArith(
						ordered,
						At(ConvHullDef, I1, I2),
						At(pairs.Fst, arg.Term("fst(I₁)"), arg.Term("snd(I₂)")),
						At(pairs.Snd, arg.Term("fst(I₁)"), arg.Term("snd(I₂)"))))
				arg.Do(By(
					Normalized,
					local,
					admissible,
					suppliedProfile,
					residual,
					At(
						momentum_profile.ProfileProbeOn,
						H,
						p,
						arg.Term("κ / &b"),
						S,
						arg.Term("conv_hull(I₁, I₂)"),
						arg.Term("&0"),
						pv),
					At(
						tensor_window.WindowProbeOnDef,
						S,
						arg.Term("conv_hull(I₁, I₂)"),
						arg.Term("profile_probe(S, conv_hull(I₁, I₂), &0, pv)"))))
			}))
		diagonal := arg.Let("Np", arg.Term("conv_diag(k, r)"))
		pulled := arg.Let(
			"w", arg.Term("λz:D. λy:(num → num). cone_assignment_pull(K(z).arity, λj:num. j, y)"))
		term := arg.Let(
			"δ", arg.Term("λi:num. λz:D. λy:(num → num). S.ring(z).mul(w(z, y, i), w(z, y, k + (r - i)))"))
		arg.Let(
			"π",
			arg.Term(
				"λi:num. λz:D. λy:(num → num). "+
					"    module_sum(S.ring(z).mul, "+
					"        S.ring(z).one, "+
					"        {r:num | r < 2}, "+
					"        λr:num. x(COND(r = 0, i, k + (r - i)), z, y))"))
		partialSum := arg.Let(
			"A",
			arg.Term(
				"λd:set(num). λz:D. λy:(num → num). "+
					"    module_sum(S.ring(z).add, S.ring(z).zero, d, λi:num. δ(i, z, y))"))
		finite := arg.Have(
			"The contributing indices form a finite set",
			"finite(Np) ∧ (∀y:num. y ∈ Np ⇒ y ∈ Np)",
			BySets(
				diagonal,
				At(ConvDiagDef, k, r),
				At(num_segment.FiniteBelowStrict, k),
				At(finite_set.FiniteSubset, arg.Term("Np"), arg.Term("{i:num | i < k}"))))
		empty := arg.Have(
			"The context supplies the zero sum",
			"probe_limit_argument(S.filter, Z, window_group(S), λz:D. conv_hull(I₁, I₂), A(∅)) ∧ "+
				"probe_limit_supplied(S.filter, window_field(S), window_valuation(S), window_price(S), Z, Φ, A(∅))",
			Derive(func(arg *Argument) {
				zero := arg.Have(
					"The empty sum takes the group identity value",
					"A(∅) = λz:D. λy:(num → num). window_group(S, z).one",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.Fix("z")
						arg.Fix("y")
						arg.Do(By(
							partialSum,
							finite_sum.ModuleSumEmpty,
							tensor_window.WindowGroupDef,
							module_record.AdditiveGroupDef,
							group.GroupOneDef))
					}))
				valid := arg.Have(
					"Collect the price and probe conditions",
					"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
						"S.filter ∧ "+
						"{z:D | "+
						"    probe_on(window_field(S, z), "+
						"        window_valuation(S, z), "+
						"        window_group(S, z), "+
						"        conv_hull(I₁, I₂), "+
						"        Φ(z))} ∈ "+
						"S.filter",
					By(
						system,
						probe,
						At(
							probe_limit.ProbeLimitOnDef,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_group(S)"),
							arg.Term("λz:D. conv_hull(I₁, I₂)"),
							arg.Term("Φ")),
						At(
							probe_limit.ProbeLimitSystemDef,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"))))
				pointwise := arg.Have(
					"The group identity gives a valid and supplied reading",
					Statement{
						Binders: "∀z:D.",
						Hypotheses: []string{
							"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
							"probe_on(window_field(S, z), window_valuation(S, z), window_group(S, z), conv_hull(I₁, I₂), Φ(z))",
						},
						Conclusion: "probe_argument(Z(z), " +
							"    window_group(S, z), " +
							"    conv_hull(I₁, I₂), " +
							"    λy:(num → num). window_group(S, z).one) ∧ " +
							"probe_supplied(window_field(S, z), " +
							"    window_valuation(S, z), " +
							"    window_price(S, z), " +
							"    Z(z), " +
							"    Φ(z), " +
							"    λy:(num → num). window_group(S, z).one)",
					},
					Derive(func(arg *Argument) {
						arg.Fix("z")
						data := arg.Assume()
						abelian := arg.Have(
							"Use the abelian window group",
							"abelian_group_on(window_group(S, z))",
							By(data, cone_probe.ProbeGroupsAbelian, cone_probe.ProbeHasPort, cone_probe.ProbePortGroup))
						identity := arg.Have(
							"The identity belongs to the carrier",
							"window_group(S, z).one ∈ window_group(S, z).carrier",
							By(abelian, abelian_group.GroupOn, group.OneIn))
						arg.Do(By(
							data,
							identity,
							At(
								probe_lattice.ProbeConstantSupplied,
								arg.Term("window_field(S, z)"),
								arg.Term("window_valuation(S, z)"),
								arg.Term("window_price(S, z)"),
								arg.Term("window_group(S, z)"),
								arg.Term("conv_hull(I₁, I₂)"),
								arg.Term("Z(z)"),
								arg.Term("Φ(z)"),
								arg.Term("window_group(S, z).one")),
							At(
								cone_probe.ProbeArgumentDef,
								arg.Term("Z(z)"),
								arg.Term("window_group(S, z)"),
								arg.Term("conv_hull(I₁, I₂)"),
								arg.Term("λy:(num → num). window_group(S, z).one")),
							At(
								cone_context.ConeTypeDef,
								arg.Term("Z(z)"),
								arg.Term("conv_hull(I₁, I₂)"),
								arg.Term("λy:(num → num). window_group(S, z).one"))))
					}))
				large := arg.Have(
					"Pass the two conclusions to the filter",
					"{z:D | "+
						"    probe_argument(Z(z), "+
						"        window_group(S, z), "+
						"        conv_hull(I₁, I₂), "+
						"        λy:(num → num). window_group(S, z).one)} ∈ "+
						"S.filter ∧ "+
						"{z:D | "+
						"    probe_supplied(window_field(S, z), "+
						"        window_valuation(S, z), "+
						"        window_price(S, z), "+
						"        Z(z), "+
						"        Φ(z), "+
						"        λy:(num → num). window_group(S, z).one)} ∈ "+
						"S.filter",
					By(
						ultra,
						valid,
						pointwise,
						ultrafilter.UltraLargeOfTwo.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_on(window_field(S, z), "+
									"        window_valuation(S, z), "+
									"        window_group(S, z), "+
									"        conv_hull(I₁, I₂), "+
									"        Φ(z))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_argument(Z(z), "+
									"        window_group(S, z), "+
									"        conv_hull(I₁, I₂), "+
									"        λy:(num → num). window_group(S, z).one)}")),
						ultrafilter.UltraLargeOfTwo.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_on(window_field(S, z), "+
									"        window_valuation(S, z), "+
									"        window_group(S, z), "+
									"        conv_hull(I₁, I₂), "+
									"        Φ(z))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_supplied(window_field(S, z), "+
									"        window_valuation(S, z), "+
									"        window_price(S, z), "+
									"        Z(z), "+
									"        Φ(z), "+
									"        λy:(num → num). window_group(S, z).one)}"))))
				arg.Do(By(
					ultra,
					zero,
					large,
					At(
						probe_limit.ProbeLimitArgumentDef,
						arg.Term("S.filter"),
						Z,
						arg.Term("window_group(S)"),
						arg.Term("λz:D. conv_hull(I₁, I₂)"),
						arg.Term("λz:D. λy:(num → num). window_group(S, z).one")),
					At(
						probe_limit.ProbeLimitPointwiseSupplied,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						arg.Term("window_price(S)"),
						Z,
						arg.Term("Φ"),
						arg.Term("λz:D. λy:(num → num). window_group(S, z).one"))))
			}))
		insert := arg.Have(
			"Adjoining one diagonal product preserves the reading and its supply",
			Statement{
				Binders: "∀i:num. ∀d:set(num).",
				Hypotheses: []string{
					"probe_limit_argument(S.filter, Z, window_group(S), λz:D. conv_hull(I₁, I₂), A(d))",
					"probe_limit_supplied(S.filter, window_field(S), window_valuation(S), window_price(S), Z, Φ, A(d))",
					"i ∉ d",
					"finite(d)",
					"i ∈ Np",
					"∀j:num. j ∈ d ⇒ j ∈ Np",
				},
				Conclusion: "probe_limit_argument(S.filter, " +
					"    Z, " +
					"    window_group(S), " +
					"    λz:D. conv_hull(I₁, I₂), " +
					"    A(insert(i, d))) ∧ " +
					"probe_limit_supplied(S.filter, " +
					"    window_field(S), " +
					"    window_valuation(S), " +
					"    window_price(S), " +
					"    Z, " +
					"    Φ, " +
					"    A(insert(i, d)))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("i")
				arg.Fix("d")
				prefix := arg.Assume()
				product := arg.Let(
					"pt",
					arg.Term(
						"λz:D. λy:(num → num). "+
							"    module_sum(S.ring(z).mul, "+
							"        S.ring(z).one, "+
							"        {r:num | r < 2}, "+
							"        λa:num. x(COND(a = 0, i, k + (r - i)), z, y))"))
				sum := arg.Let("sm", arg.Term("λz:D. λy:(num → num). window_group(S, z).mul(pt(z, y), A(d, z, y))"))
				indices := arg.Have(
					"The new index contributes a pair of inputs",
					"i < k ∧ i ≤ r ∧ r - i < k",
					BySets(diagonal, prefix, At(ConvDiagDef, k, r)))
				supplied := arg.Have(
					"The cross product supplies the residual probe",
					"window_supplied(S, Z, Φ, pt)",
					By(At(products, arg.Term("i"), arg.Term("r - i")), indices, product))
				limitSupply := arg.Have(
					"Read this as a limit supply",
					"probe_limit_supplied(S.filter, window_field(S), window_valuation(S), window_price(S), Z, Φ, pt)",
					By(supplied, At(tensor_window.WindowSuppliedDef, S, Z, arg.Term("Φ"), arg.Term("pt"))))
				localStep := arg.Have(
					"Verify the argument and addition laws over each admissible local ring",
					Statement{
						Binders: "∀z:D.",
						Hypotheses: []string{
							"comm_ring_on(S.ring(z))",
							"probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(d, z))",
						},
						Conclusion: "probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), pt(z)) ∧ " +
							"probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), sm(z)) ∧ " +
							"probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(insert(i, d), z)) ∧ " +
							"(∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ A(insert(i, d), z, y) = sm(z, y))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("z")
						localData := arg.Assume()
						shape := arg.Have(
							"Read the arity, alphabets and sectors of the fresh context",
							"K(z).arity = 2 * k ∧ "+
								"K(z).alphabet = (λj:num. S.ring(z).carrier) ∧ "+
								"K(z).sector = conv_sector(k, I₁, I₂)",
							ByArith(
								fresh,
								At(
									FreshContextDef,
									arg.Term("window_field(S, z)"),
									arg.Term("2 * k"),
									arg.Term("λj:num. S.ring(z).carrier"),
									arg.Term("conv_sector(k, I₁, I₂)")),
								cone_context.ConeArityDef,
								cone_context.ConeAlphabetDef,
								cone_context.ConeSectorDef))
						extended := arg.Have(
							"The attached context retains all fresh coordinates",
							"K(z).arity ≤ Z(z).arity ∧ "+
								"(∀j:num. j < K(z).arity ⇒ Z(z).sector(j) = K(z).sector(j)) ∧ "+
								"(∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ w(z, y) ∈ cone_assignments(K(z)))",
							By(
								attached,
								pulled,
								At(
									probe_lattice.ProbeListAttachArity,
									arg.Term("window_field(S, z)"),
									arg.Term("K(z)"),
									arg.Term("O(t, z)"),
									arg.Term("f(z)"),
									arg.Term("2 * k")),
								At(
									probe_lattice.ProbeListAttachOldVariables,
									arg.Term("window_field(S, z)"),
									arg.Term("K(z)"),
									arg.Term("O(t, z)"),
									arg.Term("f(z)"),
									arg.Term("2 * k"))))
						groupData := arg.Have(
							"The window group uses ring addition",
							"window_group(S, z).carrier = S.ring(z).carrier ∧ window_group(S, z).mul = S.ring(z).add",
							By(
								tensor_window.WindowGroupDef,
								module_record.AdditiveGroupDef,
								group.GroupOneDef,
								group.GroupMulDef,
								group.GroupCarrierDef))
						contained := arg.Have(
							"Both sectors lie inside the hull",
							"sector_within(I₁, conv_hull(I₁, I₂)) ∧ sector_within(I₂, conv_hull(I₁, I₂))",
							ByArith(
								sectorParts[2],
								sectorParts[0],
								sectorParts[1],
								plane_sector.SectorWithinDef,
								At(ConvHullDef, I1, I2),
								At(pairs.Fst, arg.Term("fst(I₁)"), arg.Term("snd(I₂)")),
								At(pairs.Snd, arg.Term("fst(I₁)"), arg.Term("snd(I₂)"))))
						inHull := arg.Have(
							"The sector of each input lies inside the hull",
							"∀j:num. j < 2 * k ⇒ sector_within(conv_sector(k, I₁, I₂, j), conv_hull(I₁, I₂))",
							Derive(func(arg *Argument) {
								arg.Fix("j")
								arg.Assume()
								arg.Do(Simp(Fwd(ConvSectorDef)))
								arg.Cases(arg.Term("j < k"))
								arg.When(
									"Use the first sector",
									func(arg *Argument, holds Fact) {
										arg.Do(ByArith(contained, holds))
									})
								arg.Otherwise(
									"Use the second sector",
									func(arg *Argument, fails Fact) {
										arg.Do(ByArith(contained, fails))
									})
							}))
						visible := arg.Have(
							"All input coordinates are visible on this hull",
							"∀j:num. j < 2 * k ⇒ j < Z(z).arity ∧ sector_within(Z(z).sector(j), conv_hull(I₁, I₂))",
							Derive(func(arg *Argument) {
								arg.Fix("j")
								input := arg.Assume()
								sector := arg.Have(
									"Read the sector of this attached coordinate",
									"j < Z(z).arity ∧ Z(z).sector(j) = conv_sector(k, I₁, I₂, j)",
									Derive(func(arg *Argument) {
										bounds := arg.Have(
											"The coordinate is present before and after attachment",
											"j < K(z).arity ∧ j < Z(z).arity",
											ByArith(shape, extended, input))
										arg.Do(By(Normalized, shape, extended, bounds))
									}))
								arg.Do(ByArith(sector, At(inHull, arg.Term("j")), input))
							}))
						agree := arg.Have(
							"Agreement on the hull gives identical pulled assignments",
							Statement{
								Binders: "∀y v:(num → num).",
								Hypotheses: []string{
									"y ∈ cone_assignments(Z(z))",
									"v ∈ cone_assignments(Z(z))",
									"∀j:num. j < Z(z).arity ∧ sector_within(Z(z).sector(j), conv_hull(I₁, I₂)) ⇒ y(j) = v(j)",
								},
								Conclusion: "w(z, y) = w(z, v)",
							},
							Derive(func(arg *Argument) {
								arg.Fix("y")
								arg.Fix("v")
								assignments := arg.Assume()
								arg.Do(Funext())
								arg.Do(ByArith(visible, assignments, pulled, shape, cone_context.ConeAssignmentPullDef))
							}))
						values := arg.Have(
							"Every pulled input belongs to the ring",
							"∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ ∀j:num. j < 2 * k ⇒ w(z, y, j) ∈ S.ring(z).carrier",
							Derive(func(arg *Argument) {
								arg.Fix("y")
								assignment := arg.Assume()
								arg.Fix("j")
								input := arg.Assume()
								legal := arg.Have(
									"Pull back to the fresh context",
									"w(z, y) ∈ cone_assignments(K(z))",
									By(assignment, extended))
								value := arg.Have(
									"Read this entry in its alphabet",
									"w(z, y, j) ∈ K(z).alphabet(j)",
									BySets(
										legal,
										input,
										shape,
										At(
											indexed_functions.IndexedFunctionsCoordinate,
											arg.Term("{j:num | j < K(z).arity}"),
											arg.Term("λj:num. 0"),
											arg.Term("K(z).alphabet"),
											arg.Term("j"),
											arg.Term("w(z, y)")),
										At(cone_context.ConeAssignmentsDef, arg.Term("K(z)"))))
								carrier := arg.Have(
									"Identify the fresh alphabet with the ring carrier",
									"K(z).alphabet(j) = S.ring(z).carrier",
									By(shape))
								arg.Do(By(Normalized, carrier, value))
							}))
						products := arg.Have(
							"Every term on the diagonal belongs to the ring",
							"∀y:(num → num). ∀j:num. y ∈ cone_assignments(Z(z)) ∧ j ∈ Np ⇒ δ(j, z, y) ∈ S.ring(z).carrier",
							Derive(func(arg *Argument) {
								arg.Fix("y")
								arg.Fix("j")
								pair := arg.Assume()
								positions := arg.Have(
									"Recover the two indices",
									"j < k ∧ r - j < k",
									BySets(diagonal, pair, At(ConvDiagDef, k, r)))
								bounds := arg.Have(
									"Both shifted positions lie in the input range",
									"j < 2 * k ∧ k + (r - j) < 2 * k",
									ByArith(positions))
								factors := arg.Have(
									"Both factors are ring elements",
									"w(z, y, j) ∈ S.ring(z).carrier ∧ w(z, y, k + (r - j)) ∈ S.ring(z).carrier",
									By(pair, bounds, values))
								arg.Do(By(
									term,
									localData,
									factors,
									At(
										comm_ring.MulIn, arg.Term("S.ring(z)"), arg.Term("w(z, y, j)"), arg.Term("w(z, y, k + (r - j))"))))
							}))
						identify := arg.Have(
							"The supplied product is the new diagonal term",
							"∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ pt(z, y) = δ(i, z, y)",
							Derive(func(arg *Argument) {
								arg.Fix("y")
								assignment := arg.Assume()
								pair := arg.Let("χ", arg.Term("λa:num. x(COND(a = 0, i, k + (r - i)), z, y)"))
								factors := arg.Have(
									"Read the two factors of the product",
									"χ(0) = w(z, y, i) ∧ χ(1) = w(z, y, k + (r - i))",
									ByArith(pulled, indices, coordinates, readings, pair, probe_limit.ProbeLimitCarryDef))
								monoid := arg.Have(
									"Multiply in the commutative monoid of the ring",
									"comm_monoid_on(S.ring(z).carrier, S.ring(z).mul, S.ring(z).one)",
									By(localData, At(comm_ring.MulMonoidOn, arg.Term("S.ring(z)"))))
								bounds := arg.Have(
									"Both fresh inputs lie in range",
									"i < 2 * k ∧ k + (r - i) < 2 * k",
									ByArith(indices))
								legal := arg.Have(
									"Both factors belong to the carrier",
									"χ(0) ∈ S.ring(z).carrier ∧ χ(1) ∈ S.ring(z).carrier",
									By(factors, bounds, assignment, values))
								indices := arg.Have(
									"Split the two positions into a singleton and the first position",
									"{r:num | r < 2} = {0, 1} ∧ finite({1}) ∧ 0 ∉ {1} ∧ 1 ∈ {1} ∧ {1} ⊆ {1}",
									Derive(func(arg *Argument) {
										arithmetic := arg.Have(
											"These are precisely positions zero and one",
											"(∀r:num. r < 2 ⇔ r = 1 ∨ r = 0) ∧ 0 ≠ 1",
											ByArith())
										arg.Do(BySets(arithmetic, finite_set.FiniteSing))
									}))
								tail := arg.Have(
									"The remaining factor belongs to the carrier",
									"∀a:num. a ∈ {1} ⇒ χ(a) ∈ S.ring(z).carrier",
									BySets(legal))
								last := arg.Have(
									"Evaluate the singleton product",
									"module_sum(S.ring(z).mul, S.ring(z).one, {1}, χ) = χ(1)",
									ByModuleSum(legal, monoid, indices))
								split := arg.Have(
									"Extract the first factor",
									"module_sum(S.ring(z).mul, S.ring(z).one, {0, 1}, χ) = "+
										"S.ring(z).mul(χ(0), module_sum(S.ring(z).mul, S.ring(z).one, {1}, χ))",
									ByModuleSum(legal, monoid, indices, tail))
								arg.Do(ByArith(factors, pair, term, product, indices, split, last))
							}))
						addition := arg.Have(
							"Inserting the new term is pointwise group addition",
							"∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ A(insert(i, d), z, y) = sm(z, y)",
							Derive(func(arg *Argument) {
								arg.Fix("y")
								assignment := arg.Assume()
								monoid := arg.Have(
									"Use the additive commutative monoid",
									"comm_monoid_on(S.ring(z).carrier, S.ring(z).add, S.ring(z).zero)",
									By(localData, At(comm_ring.AddMonoidOn, arg.Term("S.ring(z)"))))
								legal := arg.Have(
									"The summation set is finite and the new summand is admissible",
									"finite(d) ∧ "+
										"i ∉ d ∧ "+
										"δ(i, z, y) ∈ S.ring(z).carrier ∧ "+
										"(∀j:num. j ∈ d ⇒ δ(j, z, y) ∈ S.ring(z).carrier)",
									By(prefix, products, assignment))
								insertSum := arg.Have(
									"Separate the newly inserted summand",
									"module_sum(S.ring(z).add, S.ring(z).zero, insert(i, d), λa:num. δ(a, z, y)) = "+
										"S.ring(z).add(δ(i, z, y), module_sum(S.ring(z).add, S.ring(z).zero, d, λa:num. δ(a, z, y)))",
									ByModuleSum(legal, monoid))
								arg.Do(ByArith(partialSum, sum, insertSum, assignment, identify, groupData))
							}))
						argument := arg.Have(
							"The new product is a valid probe argument on the hull",
							"probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), pt(z))",
							Derive(func(arg *Argument) {
								values := arg.Have(
									"Every value belongs to the window group",
									"∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ pt(z, y) ∈ window_group(S, z).carrier",
									By(products, identify, groupData, prefix))
								respects := arg.Have(
									"Agreement on the hull preserves the product",
									Statement{
										Binders: "∀y v:(num → num).",
										Hypotheses: []string{
											"y ∈ cone_assignments(Z(z))",
											"v ∈ cone_assignments(Z(z))",
											"∀j:num. j < Z(z).arity ∧ sector_within(Z(z).sector(j), conv_hull(I₁, I₂)) ⇒ y(j) = v(j)",
										},
										Conclusion: "pt(z, y) = pt(z, v)",
									},
									Derive(func(arg *Argument) {
										arg.Fix("y")
										arg.Fix("v")
										assignments := arg.Assume()
										same := arg.Have(
											"Pull both assignments back",
											"w(z, y) = w(z, v)",
											By(At(agree, arg.Term("y"), arg.Term("v")), assignments))
										first := arg.Have(
											"Evaluate the product on the first assignment",
											"pt(z, y) = δ(i, z, y)",
											By(At(identify, arg.Term("y")), assignments))
										second := arg.Have(
											"Evaluate it on the second assignment",
											"pt(z, v) = δ(i, z, v)",
											By(At(identify, arg.Term("v")), assignments))
										arg.Do(By(first, second, term, same))
									}))
								arg.Do(By(
									respects,
									values,
									At(
										cone_probe.ProbeArgumentDef,
										arg.Term("Z(z)"),
										arg.Term("window_group(S, z)"),
										arg.Term("conv_hull(I₁, I₂)"),
										arg.Term("pt(z)")),
									At(cone_context.ConeTypeDef, arg.Term("Z(z)"), arg.Term("conv_hull(I₁, I₂)"), arg.Term("pt(z)"))))
							}))
						groupOn := arg.Have(
							"Use the group law of the window",
							"group_on(window_group(S, z))",
							By(
								Normalized,
								localData,
								abelian_group.GroupOn,
								comm_ring.AddGroupOn,
								tensor_window.WindowGroupDef))
						sumArgument := arg.Have(
							"Adding the product to the preceding sum gives a valid argument",
							"probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), sm(z))",
							By(
								Normalized,
								localData,
								groupOn,
								sum,
								argument,
								At(
									cone_probe.ProbeArgumentProduct,
									arg.Term("Z(z)"),
									arg.Term("window_group(S, z)"),
									arg.Term("conv_hull(I₁, I₂)"),
									arg.Term("A(d, z)"),
									arg.Term("pt(z)"))))
						arg.Do(By(
							addition,
							argument,
							sumArgument,
							At(
								cone_probe.ProbeArgumentDef,
								arg.Term("Z(z)"),
								arg.Term("window_group(S, z)"),
								arg.Term("conv_hull(I₁, I₂)"),
								arg.Term("A(insert(i, d), z)")),
							At(
								cone_context.ConeTypeDef,
								arg.Term("Z(z)"),
								arg.Term("conv_hull(I₁, I₂)"),
								arg.Term("A(insert(i, d), z)")),
							At(
								cone_probe.ProbeArgumentDef,
								arg.Term("Z(z)"),
								arg.Term("window_group(S, z)"),
								arg.Term("conv_hull(I₁, I₂)"),
								arg.Term("sm(z)")),
							At(cone_context.ConeTypeDef, arg.Term("Z(z)"), arg.Term("conv_hull(I₁, I₂)"), arg.Term("sm(z)"))))
					}))
				limitStep := arg.Have(
					"All three readings and their addition law hold in the limit",
					"probe_limit_argument(S.filter, Z, window_group(S), λz:D. conv_hull(I₁, I₂), pt) ∧ "+
						"probe_limit_argument(S.filter, Z, window_group(S), λz:D. conv_hull(I₁, I₂), sm) ∧ "+
						"probe_limit_argument(S.filter, Z, window_group(S), λz:D. conv_hull(I₁, I₂), A(insert(i, d))) ∧ "+
						"{z:D | ∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ A(insert(i, d), z, y) = sm(z, y)} ∈ S.filter",
					Derive(func(arg *Argument) {
						windows := arg.Have(
							"Start on the large set of admissible windows",
							"{z:D | "+
								"    nf_host(S.base(z)) ∧ "+
								"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
								"    window_ring_on(S, z)} ∈ "+
								"S.filter",
							By(
								local,
								At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S),
								At(tensor_window.WindowSystemOnDef, H, p, S)))
						commutative := arg.Have(
							"Each window ring is commutative",
							"∀z:D. window_ring_on(S, z) ⇒ comm_ring_on(S.ring(z))",
							Derive(func(arg *Argument) {
								arg.Fix("z")
								ringOn := arg.Assume()
								arg.Do(By(ringOn, At(tensor_window.WindowRingOnDef, S, arg.Term("z"))))
							}))
						rings := arg.Have(
							"Keep the commutative ring condition on a large set",
							"{z:D | comm_ring_on(S.ring(z))} ∈ S.filter",
							By(
								ultra,
								windows,
								commutative,
								ultrafilter.UltraSuperset.At(
									arg.TermAs[Set[Set[D]]]("S.filter"),
									arg.TermAs[Set[D]](
										"{z:D | "+
											"    nf_host(S.base(z)) ∧ "+
											"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
											"    window_ring_on(S, z)}"),
									arg.TermAs[Set[D]]("{z:D | comm_ring_on(S.ring(z))}"))))
						preceding := arg.Have(
							"Read the preceding partial sum",
							"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(d, z))} ∈ S.filter",
							By(
								prefix,
								At(
									probe_limit.ProbeLimitArgumentDef,
									arg.Term("S.filter"),
									Z,
									arg.Term("window_group(S)"),
									arg.Term("λz:D. conv_hull(I₁, I₂)"),
									arg.Term("A(d)"))))
						common := arg.Have(
							"Keep the product and sum conclusions together",
							"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), pt(z))} ∈ S.filter ∧ "+
								"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), sm(z))} ∈ S.filter ∧ "+
								"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(insert(i, d), z))} ∈ "+
								"S.filter ∧ "+
								"{z:D | ∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ A(insert(i, d), z, y) = sm(z, y)} ∈ S.filter",
							By(
								ultra,
								rings,
								preceding,
								localStep,
								ultrafilter.UltraLargeOfTwo.At(
									arg.TermAs[Set[Set[D]]]("S.filter"),
									arg.TermAs[Set[D]]("{z:D | comm_ring_on(S.ring(z))}"),
									arg.TermAs[Set[D]](
										"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(d, z))}"),
									arg.TermAs[Set[D]](
										"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), pt(z))}")),
								ultrafilter.UltraLargeOfTwo.At(
									arg.TermAs[Set[Set[D]]]("S.filter"),
									arg.TermAs[Set[D]]("{z:D | comm_ring_on(S.ring(z))}"),
									arg.TermAs[Set[D]](
										"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(d, z))}"),
									arg.TermAs[Set[D]](
										"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), sm(z))}")),
								ultrafilter.UltraLargeOfTwo.At(
									arg.TermAs[Set[Set[D]]]("S.filter"),
									arg.TermAs[Set[D]]("{z:D | comm_ring_on(S.ring(z))}"),
									arg.TermAs[Set[D]](
										"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(d, z))}"),
									arg.TermAs[Set[D]](
										"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(insert(i, d), z))}")),
								ultrafilter.UltraLargeOfTwo.At(
									arg.TermAs[Set[Set[D]]]("S.filter"),
									arg.TermAs[Set[D]]("{z:D | comm_ring_on(S.ring(z))}"),
									arg.TermAs[Set[D]](
										"{z:D | probe_argument(Z(z), window_group(S, z), conv_hull(I₁, I₂), A(d, z))}"),
									arg.TermAs[Set[D]](
										"{z:D | ∀y:(num → num). y ∈ cone_assignments(Z(z)) ⇒ A(insert(i, d), z, y) = sm(z, y)}"))))
						arg.Do(By(
							common,
							At(
								probe_limit.ProbeLimitArgumentDef,
								arg.Term("S.filter"),
								Z,
								arg.Term("window_group(S)"),
								arg.Term("λz:D. conv_hull(I₁, I₂)"),
								arg.Term("pt")),
							At(
								probe_limit.ProbeLimitArgumentDef,
								arg.Term("S.filter"),
								Z,
								arg.Term("window_group(S)"),
								arg.Term("λz:D. conv_hull(I₁, I₂)"),
								arg.Term("sm")),
							At(
								probe_limit.ProbeLimitArgumentDef,
								arg.Term("S.filter"),
								Z,
								arg.Term("window_group(S)"),
								arg.Term("λz:D. conv_hull(I₁, I₂)"),
								arg.Term("A(insert(i, d))"))))
					}))
				sumSupply := arg.Have(
					"Supply the sum using the two summands",
					"probe_limit_supplied(S.filter, window_field(S), window_valuation(S), window_price(S), Z, Φ, sm)",
					Derive(func(arg *Argument) {
						arg.Do(Simp(Fwd(probe_limit.ProbeLimitSuppliedDef)))
						arg.Fix("E")
						arg.Fix("values")
						extension := arg.Assume()
						extended := arg.Have(
							"The target is a limit context",
							"probe_limit_context(S.filter, window_field(S), window_valuation(S), E)",
							By(
								ultra,
								extension,
								At(
									probe_limit.ProbeLimitExtensionTarget,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									Z,
									arg.Term("E"),
									arg.Term("values"))))
						carried := arg.Have(
							"Both summands carry to the target as arguments",
							"probe_limit_argument(S.filter, "+
								"    E, "+
								"    window_group(S), "+
								"    λz:D. conv_hull(I₁, I₂), "+
								"    probe_limit_carry(Z, values, A(d))) ∧ "+
								"probe_limit_argument(S.filter, "+
								"    E, "+
								"    window_group(S), "+
								"    λz:D. conv_hull(I₁, I₂), "+
								"    probe_limit_carry(Z, values, pt))",
							By(
								ultra,
								extension,
								prefix,
								limitStep,
								At(
									probe_limit.ProbeLimitArgumentCarry,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									Z,
									arg.Term("E"),
									arg.Term("values"),
									arg.Term("window_group(S)"),
									arg.Term("λz:D. conv_hull(I₁, I₂)"),
									arg.Term("A(d)")),
								At(
									probe_limit.ProbeLimitArgumentCarry,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									Z,
									arg.Term("E"),
									arg.Term("values"),
									arg.Term("window_group(S)"),
									arg.Term("λz:D. conv_hull(I₁, I₂)"),
									arg.Term("pt"))))
						previousSupply := arg.Have(
							"The carried preceding sum remains supplied",
							"probe_limit_supplied(S.filter, "+
								"    window_field(S), "+
								"    window_valuation(S), "+
								"    window_price(S), "+
								"    E, "+
								"    Φ, "+
								"    probe_limit_carry(Z, values, A(d)))",
							By(
								system,
								extension,
								prefix,
								At(
									probe_limit.ProbeLimitSupplyExtension,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									arg.Term("window_price(S)"),
									Z,
									arg.Term("E"),
									arg.Term("values"),
									arg.Term("Φ"),
									arg.Term("A(d)"))))
						free := arg.Have(
							"The carried product has zero cost in the limit",
							"ultra_equal(S.filter, "+
								"    λz:D. "+
								"        probe_cost(window_field(S, z), "+
								"            window_price(S, z), "+
								"            E(z), "+
								"            Φ(z), "+
								"            probe_limit_carry(Z, values, pt)(z)), "+
								"    λz:D. &0)",
							By(
								extension,
								limitSupply,
								At(
									probe_limit.ProbeLimitSuppliedDef,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									arg.Term("window_price(S)"),
									Z,
									arg.Term("Φ"),
									arg.Term("pt"))))
						equal := arg.Have(
							"Adding the supplied partial sum preserves that limiting cost",
							"ultra_equal(S.filter, "+
								"    λz:D. "+
								"        probe_cost(window_field(S, z), "+
								"            window_price(S, z), "+
								"            E(z), "+
								"            Φ(z), "+
								"            λy:(num → num). "+
								"                window_group(S, z).mul(probe_limit_carry(Z, values, pt)(z, y), "+
								"                    probe_limit_carry(Z, values, A(d))(z, y))), "+
								"    λz:D. "+
								"        probe_cost(window_field(S, z), "+
								"            window_price(S, z), "+
								"            E(z), "+
								"            Φ(z), "+
								"            probe_limit_carry(Z, values, pt)(z)))",
							By(
								system,
								extended,
								probe,
								carried,
								previousSupply,
								At(
									probe_limit.ProbeLimitSuppliedShift,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									arg.Term("window_price(S)"),
									arg.Term("window_group(S)"),
									arg.Term("λz:D. conv_hull(I₁, I₂)"),
									arg.Term("E"),
									arg.Term("Φ"),
									arg.Term("probe_limit_carry(Z, values, A(d))"),
									arg.Term("probe_limit_carry(Z, values, pt)"))))
						commute := arg.Have(
							"Carrying the sum gives the sum of the carried readings",
							"probe_limit_carry(Z, values, sm) = "+
								"λz:D. λy:(num → num). "+
								"    window_group(S, z).mul(probe_limit_carry(Z, values, pt)(z, y), "+
								"        probe_limit_carry(Z, values, A(d))(z, y))",
							Derive(func(arg *Argument) {
								arg.Do(Funext())
								arg.Do(ByArith(
									sum,
									At(probe_limit.ProbeLimitCarryDef, Z, arg.Term("values"), arg.Term("pt")),
									At(probe_limit.ProbeLimitCarryDef, Z, arg.Term("values"), arg.Term("sm")),
									At(probe_limit.ProbeLimitCarryDef, Z, arg.Term("values"), arg.Term("A(d)"))))
							}))
						arg.Do(By(
							ultra,
							commute,
							free,
							equal,
							At(
								probe_limit.UltraEqualTransitive,
								arg.Term("S.filter"),
								arg.Term(
									"λz:D. "+
										"    probe_cost(window_field(S, z), "+
										"        window_price(S, z), "+
										"        E(z), "+
										"        Φ(z), "+
										"        λy:(num → num). "+
										"            window_group(S, z).mul(probe_limit_carry(Z, values, pt)(z, y), "+
										"                probe_limit_carry(Z, values, A(d))(z, y)))"),
								arg.Term(
									"λz:D. "+
										"    probe_cost(window_field(S, z), "+
										"        window_price(S, z), "+
										"        E(z), "+
										"        Φ(z), "+
										"        probe_limit_carry(Z, values, pt)(z))"),
								arg.Term("λz:D. &0"))))
					}))
				arg.Do(By(
					system,
					probe,
					sumSupply,
					limitStep,
					At(
						probe_limit.ProbeLimitSuppliedCongruence,
						arg.Term("S.filter"),
						arg.Term("window_field(S)"),
						arg.Term("window_valuation(S)"),
						arg.Term("window_price(S)"),
						arg.Term("window_group(S)"),
						arg.Term("λz:D. conv_hull(I₁, I₂)"),
						Z,
						arg.Term("Φ"),
						arg.Term("sm"),
						arg.Term("A(insert(i, d))"))))
			}))
		complete := arg.Have(
			"Apply finite induction on the full diagonal",
			"probe_limit_argument(S.filter, Z, window_group(S), λz:D. conv_hull(I₁, I₂), A(Np)) ∧ "+
				"probe_limit_supplied(S.filter, "+
				"    window_field(S), "+
				"    window_valuation(S), "+
				"    window_price(S), "+
				"    Z, "+
				"    Φ, "+
				"    A(Np))",
			By(
				empty,
				insert,
				finite,
				At(
					finite_set.FiniteInductFreshOn,
					arg.Term(
						"λd:set(num). "+
							"    probe_limit_argument(S.filter, Z, window_group(S), λz:D. conv_hull(I₁, I₂), A(d)) ∧ "+
							"    probe_limit_supplied(S.filter, "+
							"        window_field(S), "+
							"        window_valuation(S), "+
							"        window_price(S), "+
							"        Z, "+
							"        Φ, "+
							"        A(d))"),
					arg.Term("λi:num. i ∈ Np"),
					arg.Term("Np"))))
		coefficient := arg.Have(
			"The full sum is the carried convolution coefficient",
			"A(Np) = "+
				"probe_limit_carry(K, λz:D. λv:num. v, λz:D. λy:(num → num). conv_coeff(S.ring(z), k, r, y))",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.Do(ByArith(
					partialSum,
					pulled,
					term,
					diagonal,
					ConvCoeffDef,
					At(
						probe_limit.ProbeLimitCarryDef,
						K,
						arg.Term("λz:D. λj:num. j"),
						arg.Term("λz:D. λy:(num → num). conv_coeff(S.ring(z), k, r, y)"))))
			}))
		arg.Show(
			"Read the carried coefficient under the supplied residual probe",
			By(
				coefficient,
				complete,
				At(
					tensor_window.WindowSuppliedDef,
					S,
					Z,
					arg.Term("Φ"),
					arg.Term(
						"probe_limit_carry(K, λz:D. λv:num. v, λz:D. λy:(num → num). conv_coeff(S.ring(z), k, r, y))"))))
	}),
})}

// InputArguments — the fresh context of a block is a limit
// context of the window system, and the reading of each of the 2k input
// slots is a limit argument on the sector of its input: at every index where
// the price is a tensor functional and the ring of the block is a finite
// commutative ring, the fresh context is a cone context, by the placement of
// its legs at the origin (FreshPlacedValue), and the coordinate projection
// of a slot is a probe argument on that slot's sector.
var InputArguments = inputArgumentsThm{family.Add(registry.ProofEntry{
	Name: "InputArguments",
	Key:  "prop_cbf9757fbde4aad2",
	Reading: "S is an ultra window system and the local limit system at the scale κ / " +
		"b; K is the fresh context of its blocks with k inputs on each of the two sectors, " +
		"and f their readings. The two sectors give the inputs their nondegenerate sectors.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀k:num. " +
			"∀f:(D → num → (num → num) → num). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀b:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"ultra_window(S)",
			"local_limit_system(H, p, κ / &b, S)",
			"K = λz:D. conv_fresh(S, z, k, I₁, I₂)",
			"f = λz:D. conv_readings(S, z, k)",
			"two_sectors(I₁, I₂)",
		},
		Conclusion: "probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
			"(∀j:num. " +
			"    j < 2 * k ⇒ " +
			"    probe_limit_argument(S.filter, " +
			"        K, " +
			"        window_group(S), " +
			"        λz:D. conv_sector(k, I₁, I₂, j), " +
			"        λz:D. f(z, j)))",
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		K *Arrow[D, ConeContext[blockScalar]],
		k *Expr[Nat],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		I1, I2 *Expr[Prod[Real, Real]],
		b *Expr[Nat],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		window, local, freshDef, readingsDef, sectorsOf Fact,
	) {
		ultraParts := arg.Conjuncts(
			arg.Unfolded(window, UltraWindowDef),
			"The filter is an ultrafilter",
			"The window system is a probe limit system")
		ultra, system := ultraParts[0], ultraParts[1]
		sectorParts := arg.Conjuncts(
			arg.Unfolded(sectorsOf, TwoSectorsDef),
			"The first sector has positive width",
			"The second sector lies above the first",
			"The two sectors have the same width")
		fresh := arg.Unfolded(freshDef, ConvFreshDef)
		readings := arg.Unfolded(readingsDef, ConvReadingsDef)
		functional := arg.Have(
			"Read the tensor price at the local fields",
			"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
				"S.filter",
			By(
				system,
				At(
					probe_limit.ProbeLimitSystemDef,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					arg.Term("window_price(S)"))))
		rings := arg.Have(
			"Read the number field and ring conditions on a large set",
			"{z:D | "+
				"    nf_host(S.base(z)) ∧ "+
				"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
				"    window_ring_on(S, z)} ∈ "+
				"S.filter",
			By(
				local,
				At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S),
				At(tensor_window.WindowSystemOnDef, H, p, S)))
		ringData := arg.Have(
			"A window ring is commutative and has finite carrier",
			"∀z:D. window_ring_on(S, z) ⇒ comm_ring_on(S.ring(z)) ∧ finite(S.ring(z).carrier)",
			Derive(func(arg *Argument) {
				arg.Fix("z")
				ring := arg.Assume()
				arg.Do(By(ring, At(tensor_window.WindowRingOnDef, S, arg.Term("z"))))
			}))
		localData := arg.Have(
			"Impose price and ring conditions simultaneously",
			"{z:D | "+
				"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
				"    comm_ring_on(S.ring(z)) ∧ "+
				"    finite(S.ring(z).carrier)} ∈ "+
				"S.filter",
			By(
				ultra,
				functional,
				rings,
				ringData,
				ultrafilter.UltraLargeOfTwo.At(
					arg.TermAs[Set[Set[D]]]("S.filter"),
					arg.TermAs[Set[D]](
						"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    nf_host(S.base(z)) ∧ "+
							"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
							"    window_ring_on(S, z)}"),
					arg.TermAs[Set[D]](
						"{z:D | "+
							"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
							"    comm_ring_on(S.ring(z)) ∧ "+
							"    finite(S.ring(z).carrier)}"))))
		intervals := arg.Have(
			"Both input sectors have positive width",
			"∀j:num. j < 2 * k ⇒ fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j))",
			Derive(func(arg *Argument) {
				arg.Fix("j")
				arg.Assume()
				arg.Do(Simp(Fwd(ConvSectorDef)))
				arg.Cases(arg.Term("j < k"))
				arg.When(
					"Use the first interval",
					func(arg *Argument, holds Fact) {
						arg.Do(ByArith(holds, sectorParts[2], sectorParts[0], sectorParts[1]))
					})
				arg.Otherwise(
					"Use equal widths for the second interval",
					func(arg *Argument, fails Fact) {
						arg.Do(ByArith(fails, sectorParts[2], sectorParts[0], sectorParts[1]))
					})
			}))
		legality := arg.Have(
			"Check all input slots at one index",
			Statement{
				Binders: "∀z:D.",
				Hypotheses: []string{
					"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
					"comm_ring_on(S.ring(z))",
					"finite(S.ring(z).carrier)",
				},
				Conclusion: "cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ " +
					"(∀j:num. " +
					"    j < 2 * k ⇒ probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j)))",
			},
			Derive(func(arg *Argument) {
				arg.Fix("z")
				valid := arg.Assume()
				freshContext := arg.Have(
					"The independent inputs form a cone context",
					"cone_context_on(window_field(S, z), window_valuation(S, z), K(z))",
					Derive(func(arg *Argument) {
						zero := arg.Have(
							"The origin lies in the plane",
							"(λi:num. &0) ∈ vec_plane",
							ByArith(At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("λi:num. &0"))))
						nonempty := arg.Have(
							"The ring alphabet contains its zero",
							"S.ring(z).carrier ≠ ∅",
							BySets(valid, comm_ring.OneIn))
						placed := arg.Have(
							"Placing every leg at the origin preserves this context",
							"K(z) = cone_place(K(z), λj:num. λi:num. &0)",
							Derive(func(arg *Argument) {
								fields := arg.Have(
									"Read the record of the fresh context",
									"K(z) = "+
										"cone_context_of(2 * k, "+
										"    λa:num. S.ring(z).carrier, "+
										"    conv_sector(k, I₁, I₂), "+
										"    2 * k, "+
										"    λj:num. λi:num. &0, "+
										"    K(z).body)",
									ByArith(
										fresh,
										At(
											FreshContextDef,
											arg.Term("window_field(S, z)"),
											arg.Term("2 * k"),
											arg.Term("λj:num. S.ring(z).carrier"),
											arg.Term("conv_sector(k, I₁, I₂)")),
										cone_context.ConeBodyDef))
								dimensions := arg.Have(
									"Recover its alphabet sectors and input count",
									"K(z).arity = 2 * k ∧ "+
										"K(z).alphabet = (λj:num. S.ring(z).carrier) ∧ "+
										"K(z).sector = conv_sector(k, I₁, I₂) ∧ "+
										"K(z).legs = 2 * k",
									ByArith(
										fresh,
										At(
											FreshContextDef,
											arg.Term("window_field(S, z)"),
											arg.Term("2 * k"),
											arg.Term("λj:num. S.ring(z).carrier"),
											arg.Term("conv_sector(k, I₁, I₂)")),
										cone_context.ConeArityDef,
										cone_context.ConeAlphabetDef,
										cone_context.ConeSectorDef,
										cone_context.ConeLegsDef))
								inputData := arg.Conjuncts(
									dimensions,
									"Read the input arity",
									"Read the ring alphabet",
									"Read the two sectors",
									"Read the number of legs")
								placement := arg.Have(
									"Placing the legs changes only the sites",
									"cone_place(K(z), λj:num. λi:num. &0) = "+
										"cone_context_of(2 * k, "+
										"    λa:num. S.ring(z).carrier, "+
										"    conv_sector(k, I₁, I₂), "+
										"    2 * k, "+
										"    λj:num. λi:num. &0, "+
										"    K(z).body)",
									ByArith(
										inputData[1],
										inputData[2],
										inputData[0],
										inputData[3],
										At(cone_context.ConePlaceDef, arg.Term("K(z)"), arg.Term("λj:num. λi:num. &0"))))
								arg.Do(By(fields, placement))
							}))
						arg.Do(By(
							valid,
							intervals,
							fresh,
							placed,
							zero,
							nonempty,
							At(
								FreshPlacedValue,
								arg.Term("window_field(S, z)"),
								arg.Term("window_valuation(S, z)"),
								arg.Term("window_price(S, z)"),
								arg.Term("λj:num. S.ring(z).carrier"),
								arg.Term("conv_sector(k, I₁, I₂)"),
								arg.Term("λj:num. λi:num. &0"),
								arg.Term("2 * k"))))
					}))
				arg.Do(SplitConj(Case(
					"Use the fresh context",
					Derive(func(arg *Argument) {
						arg.Do(By(freshContext))
					})), Case(
					"Read each input coordinate",
					Derive(func(arg *Argument) {
						arg.Fix("j")
						input := arg.Assume()
						parameters := arg.Have(
							"Identify the slots and their alphabets",
							"K(z).arity = 2 * k ∧ "+
								"K(z).alphabet = (λj:num. S.ring(z).carrier) ∧ "+
								"K(z).sector = conv_sector(k, I₁, I₂)",
							ByArith(
								fresh,
								At(
									FreshContextDef,
									arg.Term("window_field(S, z)"),
									arg.Term("2 * k"),
									arg.Term("λj:num. S.ring(z).carrier"),
									arg.Term("conv_sector(k, I₁, I₂)")),
								cone_context.ConeArityDef,
								cone_context.ConeAlphabetDef,
								cone_context.ConeSectorDef))
						groupOn := arg.Have(
							"Read the additive group of the ring",
							"window_group(S, z).carrier = S.ring(z).carrier ∧ window_group(S, z).mul = S.ring(z).add",
							By(
								tensor_window.WindowGroupDef,
								module_record.AdditiveGroupDef,
								group.GroupOneDef,
								group.GroupMulDef,
								group.GroupCarrierDef))
						selected := arg.Have(
							"The input branch reads the coordinate on its own sector",
							"f(z, j) = λy:(num → num). y(j)",
							ByArith(readings, input))
						typeData := arg.Have(
							"This coordinate has a legal position and sector",
							"j < K(z).arity ∧ sector_within(K(z).sector(j), conv_sector(k, I₁, I₂, j))",
							Derive(func(arg *Argument) {
								sector := arg.Have(
									"The position belongs to the corresponding input block",
									"K(z).sector(j) = conv_sector(k, I₁, I₂, j) ∧ j < K(z).arity",
									ByArith(parameters, input))
								arg.Do(ByArith(
									sector,
									At(
										plane_sector.SectorWithinDef, arg.Term("K(z).sector(j)"), arg.Term("conv_sector(k, I₁, I₂, j)"))))
							}))
						values := arg.Have(
							"A coordinate takes values in the additive group",
							"∀y:(num → num). y ∈ cone_assignments(K(z)) ⇒ y(j) ∈ window_group(S, z).carrier",
							Derive(func(arg *Argument) {
								arg.Fix("y")
								assignment := arg.Assume()
								inAlphabet := arg.Have(
									"Read the assignment at this slot",
									"y(j) ∈ K(z).alphabet(j)",
									BySets(
										assignment,
										typeData,
										At(
											indexed_functions.IndexedFunctionsCoordinate,
											arg.Term("{j:num | j < K(z).arity}"),
											arg.Term("λj:num. 0"),
											arg.Term("K(z).alphabet"),
											arg.Term("j"),
											arg.Term("y")),
										At(cone_context.ConeAssignmentsDef, arg.Term("K(z)"))))
								alphabet := arg.Have(
									"The alphabet is the local ring carrier",
									"K(z).alphabet(j) = S.ring(z).carrier",
									By(parameters))
								arg.Do(By(Normalized, inAlphabet, alphabet, groupOn))
							}))
						typed := arg.Have(
							"The coordinate depends only on the specified sector",
							"cone_type(K(z), conv_sector(k, I₁, I₂, j), λy:(num → num). y(j))",
							By(
								typeData,
								At(
									cone_context.ConeTypeDef,
									arg.Term("K(z)"),
									arg.Term("conv_sector(k, I₁, I₂, j)"),
									arg.Term("λy:(num → num). y(j)"))))
						argument := arg.Have(
							"The coordinate is a legal probe argument",
							"probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), λy:(num → num). y(j))",
							By(
								values,
								typed,
								At(
									cone_probe.ProbeArgumentDef,
									arg.Term("K(z)"),
									arg.Term("window_group(S, z)"),
									arg.Term("conv_sector(k, I₁, I₂, j)"),
									arg.Term("λy:(num → num). y(j)"))))
						arg.Do(ByArith(argument, selected))
					}))))
			}))
		large := arg.Have(
			"Each coordinate condition holds on a large set",
			"{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))} ∈ S.filter ∧ "+
				"(∀j:num. "+
				"    j < 2 * k ⇒ "+
				"    {z:D | probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))} ∈ "+
				"    S.filter)",
			Derive(func(arg *Argument) {
				context := arg.Have(
					"The fresh context is a cone context on a large set",
					"{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))} ∈ S.filter",
					By(
						ultra,
						localData,
						legality,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
									"    comm_ring_on(S.ring(z)) ∧ "+
									"    finite(S.ring(z).carrier)}"),
							arg.TermAs[Set[D]](
								"{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))}"))))
				arguments := arg.Have(
					"Each input coordinate is a legal argument on a large set",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2 * k"},
						Conclusion: "{z:D | " +
							"    probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))} ∈ " +
							"S.filter",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						index := arg.Assume()
						arg.Do(By(
							ultra,
							localData,
							index,
							legality,
							ultrafilter.UltraSuperset.At(
								arg.TermAs[Set[Set[D]]]("S.filter"),
								arg.TermAs[Set[D]](
									"{z:D | "+
										"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
										"    comm_ring_on(S.ring(z)) ∧ "+
										"    finite(S.ring(z).carrier)}"),
								arg.TermAs[Set[D]](
									"{z:D | probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))}"))))
					}))
				arg.Do(By(context, arguments))
			}))
		arg.Show(
			"The fresh context and its input projections are valid limit arguments",
			By(
				large,
				At(
					probe_limit.ProbeLimitContextDef,
					arg.Term("S.filter"),
					arg.Term("window_field(S)"),
					arg.Term("window_valuation(S)"),
					K),
				probe_limit.ProbeLimitArgumentDef))
	}),
})}

// JointArguments — the fresh context of a block is a limit
// context, and the reading of each of the 2k + (2k − 1) slots of the ray
// is a limit argument on the sector of its slot: the input slots read their
// letters on the input sectors (InputArguments), and the output
// slots read the convolution coefficients on the hull, where both input
// sectors are visible and a coefficient is a ring element of the word.
var JointArguments = jointArgumentsThm{family.Add(registry.ProofEntry{
	Name: "JointArguments",
	Key:  "prop_1cf8f73d2365c02",
	Reading: "S is an ultra window system and the local limit system at the " +
		"scale κ / b; K is the fresh context of its blocks with k inputs on each of " +
		"the two sectors, f their readings and I the sectors of the slots. The two " +
		"sectors make the input sectors nondegenerate and place both within the hull.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀b:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"ultra_window(S)",
			"local_limit_system(H, p, κ / &b, S)",
			"K = λz:D. conv_fresh(S, z, k, I₁, I₂)",
			"f = λz:D. conv_readings(S, z, k)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"two_sectors(I₁, I₂)",
		},
		Conclusion: "probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
			"(∀j:num. " +
			"    j < 2 * k + (2 * k - 1) ⇒ " +
			"    probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j)))",
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		K *Arrow[D, ConeContext[blockScalar]],
		k *Expr[Nat],
		I *Arrow[Nat, Prod[Real, Real]],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		I1, I2 *Expr[Prod[Real, Real]],
		b *Expr[Nat],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		window, local, freshDef, readingsDef, slotSectors, sectorsOf Fact,
	) {
		ultraParts := arg.Conjuncts(
			arg.Unfolded(window, UltraWindowDef),
			"The filter is an ultrafilter",
			"The window system is a probe limit system")
		ultra := ultraParts[0]
		sectorParts := arg.Conjuncts(
			arg.Unfolded(sectorsOf, TwoSectorsDef),
			"The first sector has positive width",
			"The second sector lies above the first",
			"The two sectors have the same width")
		fresh := arg.Unfolded(freshDef, ConvFreshDef)
		readings := arg.Unfolded(readingsDef, ConvReadingsDef)
		slots := arg.Unfolded(slotSectors, ConvSlotSectorDef)
		inputs := arg.Have(
			"Read the input arguments in the fresh context",
			"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ "+
				"(∀j:num. "+
				"    j < 2 * k ⇒ "+
				"    probe_limit_argument(S.filter, "+
				"        K, "+
				"        window_group(S), "+
				"        λz:D. conv_sector(k, I₁, I₂, j), "+
				"        λz:D. f(z, j)))",
			By(
				window,
				local,
				freshDef,
				readingsDef,
				sectorsOf,
				At(InputArguments, S, K, k, f, I1, I2, b, H, p, κ)))
		outputs := arg.Have(
			"Every coefficient is a legal argument on the hull",
			"∀r:num. "+
				"    probe_limit_argument(S.filter, "+
				"        K, "+
				"        window_group(S), "+
				"        λz:D. conv_hull(I₁, I₂), "+
				"        λz:D. λy:(num → num). conv_coeff(S.ring(z), k, r, y))",
			Derive(func(arg *Argument) {
				arg.Fix("r")
				rings := arg.Have(
					"The window rings are available on a large set",
					"{z:D | "+
						"    nf_host(S.base(z)) ∧ "+
						"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
						"    window_ring_on(S, z)} ∈ "+
						"S.filter",
					By(
						local,
						At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S),
						At(tensor_window.WindowSystemOnDef, H, p, S)))
				commutative := arg.Have(
					"Read commutativity of each window ring",
					"∀z:D. window_ring_on(S, z) ⇒ comm_ring_on(S.ring(z))",
					By(tensor_window.WindowRingOnDef))
				coefficient := arg.Have(
					"Check the convolution polynomial in one ring",
					Statement{
						Binders:    "∀z:D.",
						Hypotheses: []string{"comm_ring_on(S.ring(z))"},
						Conclusion: "probe_argument(K(z), " +
							"    window_group(S, z), " +
							"    conv_hull(I₁, I₂), " +
							"    λy:(num → num). conv_coeff(S.ring(z), k, r, y))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("z")
						ring := arg.Assume()
						reading := arg.Let("w", arg.Term("λy:(num → num). conv_coeff(S.ring(z), k, r, y)"))
						dimensions := arg.Have(
							"Recover the ring alphabet and the two input sectors",
							"K(z).arity = 2 * k ∧ "+
								"K(z).alphabet = (λj:num. S.ring(z).carrier) ∧ "+
								"K(z).sector = conv_sector(k, I₁, I₂)",
							ByArith(
								fresh,
								At(
									FreshContextDef,
									arg.Term("window_field(S, z)"),
									arg.Term("2 * k"),
									arg.Term("λj:num. S.ring(z).carrier"),
									arg.Term("conv_sector(k, I₁, I₂)")),
								cone_context.ConeArityDef,
								cone_context.ConeAlphabetDef,
								cone_context.ConeSectorDef))
						groupOn := arg.Have(
							"Identify the carrier of the additive group",
							"window_group(S, z).carrier = S.ring(z).carrier ∧ window_group(S, z).mul = S.ring(z).add",
							By(
								tensor_window.WindowGroupDef,
								module_record.AdditiveGroupDef,
								group.GroupOneDef,
								group.GroupMulDef,
								group.GroupCarrierDef))
						included := arg.Have(
							"Both input blocks lie in the hull",
							"∀i:num. i < K(z).arity ⇒ sector_within(K(z).sector(i), conv_hull(I₁, I₂))",
							Derive(func(arg *Argument) {
								arg.Fix("i")
								arg.Assume()
								sector := arg.Have(
									"The sector depends on the block containing the slot",
									"K(z).sector(i) = conv_sector(k, I₁, I₂, i)",
									ByArith(
										fresh,
										At(
											FreshContextDef,
											arg.Term("window_field(S, z)"),
											arg.Term("2 * k"),
											arg.Term("λj:num. S.ring(z).carrier"),
											arg.Term("conv_sector(k, I₁, I₂)")),
										cone_context.ConeSectorDef))
								arg.Do(sector.Rw())
								arg.Do(Simp(Fwd(ConvSectorDef), Fwd(ConvHullDef)))
								arg.Cases(arg.Term("i < k"))
								arg.When(
									"The first interval lies in the hull",
									func(arg *Argument, holds Fact) {
										arg.Do(ByArith(
											sectorParts[2],
											sectorParts[1],
											sectorParts[0],
											holds,
											plane_sector.SectorWithinDef,
											pairs.Fst,
											pairs.Snd))
									})
								arg.Otherwise(
									"The second interval lies in the hull",
									func(arg *Argument, fails Fact) {
										arg.Do(ByArith(
											sectorParts[2],
											sectorParts[1],
											sectorParts[0],
											fails,
											plane_sector.SectorWithinDef,
											pairs.Fst,
											pairs.Snd))
									})
							}))
						determined := arg.Have(
							"Agreement in the hull determines the whole assignment",
							Statement{
								Binders: "∀y v:(num → num).",
								Hypotheses: []string{
									"y ∈ cone_assignments(K(z))",
									"v ∈ cone_assignments(K(z))",
									"∀i:num. i < K(z).arity ∧ sector_within(K(z).sector(i), conv_hull(I₁, I₂)) ⇒ y(i) = v(i)",
								},
								Conclusion: "y = v",
							},
							Derive(func(arg *Argument) {
								arg.Fix("y")
								arg.Fix("v")
								assignments := arg.Assume()
								arg.Do(BySets(
									included,
									assignments,
									At(
										indexed_functions.IndexedFunctionsExtensional,
										arg.Term("{i:num | i < K(z).arity}"),
										arg.Term("λi:num. 0"),
										arg.Term("K(z).alphabet"),
										arg.Term("y"),
										arg.Term("v")),
									At(cone_context.ConeAssignmentsDef, arg.Term("K(z)"))))
							}))
						values := arg.Have(
							"The convolution takes its values in the local ring",
							"∀y:(num → num). y ∈ cone_assignments(K(z)) ⇒ w(y) ∈ window_group(S, z).carrier",
							Derive(func(arg *Argument) {
								arg.Fix("y")
								assignment := arg.Assume()
								entries := arg.Have(
									"Every input value is a ring element",
									"∀i:num. i < 2 * k ⇒ y(i) ∈ S.ring(z).carrier",
									Derive(func(arg *Argument) {
										arg.Fix("i")
										input := arg.Assume()
										alphabet := arg.Have(
											"Read the constant ring alphabet",
											"K(z).alphabet(i) = S.ring(z).carrier",
											ByArith(
												fresh,
												At(
													FreshContextDef,
													arg.Term("window_field(S, z)"),
													arg.Term("2 * k"),
													arg.Term("λj:num. S.ring(z).carrier"),
													arg.Term("conv_sector(k, I₁, I₂)")),
												cone_context.ConeAlphabetDef))
										value := arg.Have(
											"Each assignment respects the alphabet",
											"y(i) ∈ K(z).alphabet(i)",
											BySets(
												assignment,
												input,
												dimensions,
												At(
													indexed_functions.IndexedFunctionsCoordinate,
													arg.Term("{i:num | i < K(z).arity}"),
													arg.Term("λi:num. 0"),
													arg.Term("K(z).alphabet"),
													arg.Term("i"),
													arg.Term("y")),
												At(cone_context.ConeAssignmentsDef, arg.Term("K(z)"))))
										arg.Do(By(Normalized, alphabet, value))
									}))
								products := arg.Have(
									"Every term on the convolution diagonal belongs to the ring",
									"∀i:num. i ∈ conv_diag(k, r) ⇒ S.ring(z).mul(y(i), y(k + (r - i))) ∈ S.ring(z).carrier",
									Derive(func(arg *Argument) {
										arg.Fix("i")
										diagonal := arg.Assume()
										indices := arg.Have(
											"The two factors have indices below the block length",
											"i < k ∧ r - i < k",
											BySets(diagonal, At(ConvDiagDef, k, arg.Term("r"))))
										slots := arg.Have(
											"Both factors are legitimate input coordinates",
											"i < 2 * k ∧ k + (r - i) < 2 * k",
											ByArith(indices))
										arg.Do(By(
											ring,
											slots,
											entries,
											At(comm_ring.MulIn, arg.Term("S.ring(z)"), arg.Term("y(i)"), arg.Term("y(k + (r - i))"))))
									}))
								monoid := arg.Have(
									"Use the additive monoid of the ring",
									"comm_monoid_on(S.ring(z).carrier, S.ring(z).add, S.ring(z).zero)",
									By(ring, At(comm_ring.AddMonoidOn, arg.Term("S.ring(z)"))))
								finite := arg.Have(
									"The convolution diagonal is finite",
									"finite(conv_diag(k, r))",
									BySets(
										At(num_segment.FiniteBelowStrict, k),
										At(finite_set.FiniteSubset, arg.Term("conv_diag(k, r)"), arg.Term("{i:num | i < k}")),
										At(ConvDiagDef, k, arg.Term("r"))))
								sum := arg.Have(
									"Close the diagonal sum in the carrier",
									"conv_coeff(S.ring(z), k, r, y) ∈ S.ring(z).carrier",
									By(
										monoid,
										finite,
										products,
										At(ConvCoeffDef, arg.Term("S.ring(z)"), k, arg.Term("r"), arg.Term("y")),
										At(
											finite_sum.ModuleSumIn,
											arg.Term("S.ring(z).carrier"),
											arg.Term("S.ring(z).add"),
											arg.Term("S.ring(z).zero"),
											arg.Term("conv_diag(k, r)"),
											arg.Term("λi:num. S.ring(z).mul(y(i), y(k + (r - i)))"))))
								arg.Do(ByArith(sum, groupOn, reading))
							}))
						arg.Do(By(
							determined,
							values,
							At(
								cone_probe.ProbeArgumentDef,
								arg.Term("K(z)"),
								arg.Term("window_group(S, z)"),
								arg.Term("conv_hull(I₁, I₂)"),
								arg.Term("w")),
							At(cone_context.ConeTypeDef, arg.Term("K(z)"), arg.Term("conv_hull(I₁, I₂)"), arg.Term("w"))))
					}))
				arg.Show(
					"Pass from good rings to valid coefficient readings",
					By(
						ultra,
						rings,
						commutative,
						coefficient,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    nf_host(S.base(z)) ∧ "+
									"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
									"    window_ring_on(S, z)}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    probe_argument(K(z), "+
									"        window_group(S, z), "+
									"        conv_hull(I₁, I₂), "+
									"        λy:(num → num). conv_coeff(S.ring(z), k, r, y))}")),
						At(
							probe_limit.ProbeLimitArgumentDef,
							arg.Term("S.filter"),
							K,
							arg.Term("window_group(S)"),
							arg.Term("λz:D. conv_hull(I₁, I₂)"),
							arg.Term("λz:D. λy:(num → num). conv_coeff(S.ring(z), k, r, y)"))))
			}))
		arg.Do(SplitConj(Case(
			"Retain the original context",
			Derive(func(arg *Argument) {
				arg.Do(By(inputs))
			})), Case(
			"Check all slots of the joint list",
			Derive(func(arg *Argument) {
				arg.Fix("j")
				arg.Assume()
				arg.Cases(arg.Term("j < 2 * k"))
				arg.When(
					"Use the corresponding input argument",
					func(arg *Argument, holds Fact) {
						input := arg.Have(
							"The slot reads its input on the input's sector",
							"I(j) = conv_sector(k, I₁, I₂, j)",
							ByArith(slots, holds))
						arg.Do(By(inputs, holds, input))
					})
				arg.Otherwise(
					"Use the shifted coefficient argument",
					func(arg *Argument, fails Fact) {
						output := arg.Have(
							"The shifted slot reads the corresponding coefficient on the hull",
							"I(j) = conv_hull(I₁, I₂) ∧ "+
								"(λz:D. f(z, j)) = λz:D. λy:(num → num). conv_coeff(S.ring(z), k, j - 2 * k, y)",
							ByArith(slots, readings, fails))
						arg.Do(By(At(outputs, arg.Term("j - 2 * k")), output))
					})
			}))))
	}),
})}

// ReducedReadings — the readings of the ray of profiles on a
// large set of blocks: the fresh context is a limit context, and every slot
// is a probe on its sector read at its argument, for the full list and for
// the input slots alone at the parameters 0 and t, and for the reduced list
// that keeps the input probes at t and puts the probe of a profile pv on the
// hull in every output slot. Each entry is the probe of a momentum profile
// on the sector of its slot (RayProfiles), the readings are the
// limit arguments of the slots (JointArguments), and the
// readings of the slots are collected on one large set of the ultrafilter.
var ReducedReadings = reducedReadingsThm{family.Add(registry.ProofEntry{
	Name: "ReducedReadings",
	Key:  "prop_e530218d9b45640d",
	Reading: "S is an ultra window system and the local limit system at the scale κ / b; K is " +
		"the fresh context of its blocks with k inputs on each of the two sectors, f their " +
		"readings, O the probes of the ramp G of the profile data on the slot sectors I, and Jv the " +
		"reduced list at the ray parameter t ≥ 1 with the profile pv on the hull in the output slots.",
	Build: family.Theorem(Statement{
		Binders: "∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀t:real. " +
			"∀Jv:(D → num → cone_probe(rational_function(complex))). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀pv V:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀Dp:((num → real) → real). " +
			"∀b:num. " +
			"∀P Q:((num → real) → real). " +
			"∀σ:(num → real). " +
			"∀h:real. " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀J:prod(real, real). " +
			"∀l u:real. " +
			"∀B:(num → (num → real) → real). " +
			"∀η:real. " +
			"∀G:(real → num → (num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"ultra_window(S)",
			"local_limit_system(H, p, κ / &b, S)",
			"K = λz:D. conv_fresh(S, z, k, I₁, I₂)",
			"f = λz:D. conv_readings(S, z, k)",
			"Jv = λz:D. λi:num. COND(i < 2 * k, O(t, z, i), profile_probe(S, conv_hull(I₁, I₂), &0, pv, z))",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"O = conv_profile_probe(S, I, G)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"&1 ≤ t",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
			"momentum_profile(conv_hull(I₁, I₂), &0, pv)",
		},
		Conclusion: "probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k + (2 * k - 1) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            O(&0, z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            O(&0, z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k + (2 * k - 1) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            O(t, z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            O(t, z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k + (2 * k - 1) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            Jv(z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter",
	}, func(
		arg *Argument,
		S *Expr[WindowSystem[D]],
		K *Arrow[D, ConeContext[blockScalar]],
		k *Expr[Nat],
		I *Arrow[Nat, Prod[Real, Real]],
		O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
		f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
		t *Expr[Real],
		Jv *Arrow[D, Fun[Nat, ConeProbe[blockScalar]]],
		I1, I2 *Expr[Prod[Real, Real]],
		pv, V *Arrow[Fun[Nat, Real], Real],
		s *Expr[Nat],
		g *Expr[Real],
		Dp *Arrow[Fun[Nat, Real], Real],
		b *Expr[Nat],
		P, Q *Arrow[Fun[Nat, Real], Real],
		σ *Arrow[Nat, Real],
		h *Expr[Real],
		m *Expr[Nat],
		ρ *Expr[Real],
		J *Expr[Prod[Real, Real]],
		l, u *Expr[Real],
		B *Arrow[Nat, Fun[Fun[Nat, Real], Real]],
		η *Expr[Real],
		G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		κ *Expr[Real],
		window, local, freshDef, readingsDef, reduced, density, residual, outputDef, rect, stripDef, slotSectors, scores, probesDef, ramp, ray, scale, grid, sectorsOf, hullWithin, height, start, suppliedProfile Fact,
	) {
		ultraParts := arg.Conjuncts(
			arg.Unfolded(window, UltraWindowDef),
			"The filter is an ultrafilter",
			"The window system is a probe limit system")
		ultra, system := ultraParts[0], ultraParts[1]
		sectors := arg.Unfolded(slotSectors, ConvSlotSectorDef)
		probes := arg.Unfolded(probesDef, ConvProfileProbeDef)
		family := arg.Have(
			"Every slot of the ray carries an admissible nonnegative profile",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
				Conclusion: "fst(I(j)) < snd(I(j)) ∧ " +
					"(∀α:real. &0 ≤ α ⇒ momentum_profile(I(j), &0, G(α, j)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j, ξ)))",
			},
			By(
				density,
				residual,
				outputDef,
				rect,
				stripDef,
				slotSectors,
				scores,
				ramp,
				scale,
				grid,
				sectorsOf,
				hullWithin,
				height,
				start,
				At(RayProfiles, k, I, G, I1, I2, V, s, g, Dp, b, P, Q, σ, h, m, ρ, J, l, u, B, η)))
		argumentList := arg.Have(
			"The letters and the coefficients are the legal arguments of the slots",
			"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ "+
				"(∀j:num. "+
				"    j < 2 * k + (2 * k - 1) ⇒ "+
				"    probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j)))",
			By(
				window,
				local,
				freshDef,
				readingsDef,
				slotSectors,
				sectorsOf,
				At(JointArguments, S, K, k, I, f, I1, I2, b, H, p, κ)))
		parameters := arg.Have(
			"Both endpoints lie on the ray",
			"&0 ≤ t ∧ &0 ≤ &0",
			ByArith(ray))
		full := arg.Have(
			"Read the full list at an arbitrary point on the ray",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"&0 ≤ t"},
				Conclusion: "{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k + (2 * k - 1) ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(t, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter",
			},
			Derive(func(arg *Argument) {
				arg.Fix("slope")
				scalar := arg.Assume()
				legalFull := arg.Have(
					"Pair each profile probe with its argument",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
						Conclusion: "probe_limit_on(S.filter, " +
							"    window_field(S), " +
							"    window_valuation(S), " +
							"    window_group(S), " +
							"    λz:D. I(j), " +
							"    λz:D. O(slope, z, j)) ∧ " +
							"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						slot := arg.Assume()
						valid := arg.Have(
							"Read the profile on its own sector",
							"fst(I(j)) < snd(I(j)) ∧ momentum_profile(I(j), &0, G(slope, j))",
							By(At(family, arg.Term("j")), slot, scalar))
						probe := arg.Have(
							"Use the corresponding profile probe",
							"window_probe_on(S, I(j), profile_probe(S, I(j), &0, G(slope, j)))",
							By(
								local,
								valid,
								At(
									momentum_profile.ProfileProbeOn,
									H,
									p,
									arg.Term("κ / &b"),
									S,
									arg.Term("I(j)"),
									arg.Term("&0"),
									arg.Term("G(slope, j)"))))
						identify := arg.Have(
							"Recover the selected list entry",
							"window_probe_on(S, I(j), λz:D. O(slope, z, j))",
							ByArith(probe, probes))
						arg.Do(By(identify, argumentList, slot, tensor_window.WindowProbeOnDef))
					}))
				together := arg.Have(
					"Read all slots simultaneously",
					"{z:D | "+
						"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
						"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
						"    (∀j:num. "+
						"        j < 2 * k + (2 * k - 1) ⇒ "+
						"        probe_on(window_field(S, z), "+
						"            window_valuation(S, z), "+
						"            window_group(S, z), "+
						"            I(j), "+
						"            O(slope, z, j)) ∧ "+
						"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))} ∈ "+
						"S.filter",
					By(
						argumentList,
						system,
						legalFull,
						At(
							probe_limit.ProbeLimitReadingsTogether,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"),
							K,
							arg.Term("O(slope)"),
							f,
							arg.Term("λz:D. λj:num. window_group(S, z)"),
							arg.Term("λz:D. λj:num. I(j)"),
							arg.Term("2 * k + (2 * k - 1)"))))
				arg.Show(
					"Retain just the conditions on the full list",
					By(
						ultra,
						together,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
									"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
									"    (∀j:num. "+
									"        j < 2 * k + (2 * k - 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            O(slope, z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    ∀j:num. "+
									"        j < 2 * k + (2 * k - 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            O(slope, z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"))))
			}))
		inputs := arg.Have(
			"Read the input sublist at an arbitrary parameter",
			Statement{
				Binders:    "∀t:real.",
				Hypotheses: []string{"&0 ≤ t"},
				Conclusion: "{z:D | " +
					"    ∀j:num. " +
					"        j < 2 * k ⇒ " +
					"        probe_on(window_field(S, z), " +
					"            window_valuation(S, z), " +
					"            window_group(S, z), " +
					"            I(j), " +
					"            O(t, z, j)) ∧ " +
					"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
					"S.filter",
			},
			Derive(func(arg *Argument) {
				arg.Fix("slope")
				scalar := arg.Assume()
				legalInput := arg.Have(
					"Pair each input with its own argument",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2 * k"},
						Conclusion: "probe_limit_on(S.filter, " +
							"    window_field(S), " +
							"    window_valuation(S), " +
							"    window_group(S), " +
							"    λz:D. I(j), " +
							"    λz:D. O(slope, z, j)) ∧ " +
							"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						slot := arg.Assume()
						position := arg.Have(
							"The slot belongs to the full list as well",
							"j < 2 * k + (2 * k - 1)",
							ByArith(slot))
						valid := arg.Have(
							"Take its sector and profile from the full list",
							"fst(I(j)) < snd(I(j)) ∧ momentum_profile(I(j), &0, G(slope, j))",
							By(At(family, arg.Term("j")), position, scalar))
						probe := arg.Have(
							"Take the corresponding profile probe",
							"window_probe_on(S, I(j), profile_probe(S, I(j), &0, G(slope, j)))",
							By(
								local,
								valid,
								At(
									momentum_profile.ProfileProbeOn,
									H,
									p,
									arg.Term("κ / &b"),
									S,
									arg.Term("I(j)"),
									arg.Term("&0"),
									arg.Term("G(slope, j)"))))
						identify := arg.Have(
							"Read this entry in the input list",
							"window_probe_on(S, I(j), λz:D. O(slope, z, j))",
							ByArith(probe, probes))
						arg.Do(By(identify, argumentList, position, tensor_window.WindowProbeOnDef))
					}))
				together := arg.Have(
					"Impose all input readings together",
					"{z:D | "+
						"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
						"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
						"    (∀j:num. "+
						"        j < 2 * k ⇒ "+
						"        probe_on(window_field(S, z), "+
						"            window_valuation(S, z), "+
						"            window_group(S, z), "+
						"            I(j), "+
						"            O(slope, z, j)) ∧ "+
						"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))} ∈ "+
						"S.filter",
					By(
						argumentList,
						system,
						legalInput,
						At(
							probe_limit.ProbeLimitReadingsTogether,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"),
							K,
							arg.Term("O(slope)"),
							f,
							arg.Term("λz:D. λj:num. window_group(S, z)"),
							arg.Term("λz:D. λj:num. I(j)"),
							arg.Term("2 * k"))))
				arg.Show(
					"Keep the input conditions",
					By(
						ultra,
						together,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
									"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
									"    (∀j:num. "+
									"        j < 2 * k ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            O(slope, z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    ∀j:num. "+
									"        j < 2 * k ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            O(slope, z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"))))
			}))
		adjusted := arg.Have(
			"Read the reduced list with the original arguments",
			"{z:D | "+
				"    ∀j:num. "+
				"        j < 2 * k + (2 * k - 1) ⇒ "+
				"        probe_on(window_field(S, z), "+
				"            window_valuation(S, z), "+
				"            window_group(S, z), "+
				"            I(j), "+
				"            Jv(z, j)) ∧ "+
				"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ "+
				"S.filter",
			Derive(func(arg *Argument) {
				legalAdjusted := arg.Have(
					"Supply a legal probe in each slot",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
						Conclusion: "probe_limit_on(S.filter, " +
							"    window_field(S), " +
							"    window_valuation(S), " +
							"    window_group(S), " +
							"    λz:D. I(j), " +
							"    λz:D. Jv(z, j)) ∧ " +
							"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
					},
					Derive(func(arg *Argument) {
						arg.Fix("j")
						slot := arg.Assume()
						valid := arg.Have(
							"Recover its sector and the current profile",
							"fst(I(j)) < snd(I(j)) ∧ momentum_profile(I(j), &0, G(t, j))",
							By(At(family, arg.Term("j")), slot, parameters))
						arg.Cases(arg.Term("j < 2 * k"))
						arg.When(
							"In an input slot retain the current probe",
							func(arg *Argument, holds Fact) {
								probe := arg.Have(
									"The current profile defines an admissible probe",
									"window_probe_on(S, I(j), profile_probe(S, I(j), &0, G(t, j)))",
									By(
										local,
										valid,
										At(
											momentum_profile.ProfileProbeOn,
											H,
											p,
											arg.Term("κ / &b"),
											S,
											arg.Term("I(j)"),
											arg.Term("&0"),
											arg.Term("G(t, j)"))))
								identify := arg.Have(
									"Read this probe in the reduced list",
									"window_probe_on(S, I(j), λz:D. Jv(z, j))",
									ByArith(probe, probes, reduced, holds))
								arg.Do(By(identify, argumentList, slot, tensor_window.WindowProbeOnDef))
							})
						arg.Otherwise(
							"In an output slot use the residual profile",
							func(arg *Argument, fails Fact) {
								hull := arg.Have(
									"The output sector is the hull",
									"I(j) = conv_hull(I₁, I₂)",
									By(sectors, fails))
								probe := arg.Have(
									"The residual defines an admissible probe there",
									"window_probe_on(S, I(j), profile_probe(S, I(j), &0, pv))",
									By(
										local,
										valid,
										suppliedProfile,
										hull,
										At(
											momentum_profile.ProfileProbeOn,
											H,
											p,
											arg.Term("κ / &b"),
											S,
											arg.Term("I(j)"),
											arg.Term("&0"),
											pv)))
								identify := arg.Have(
									"Identify the output of the reduced list",
									"window_probe_on(S, I(j), λz:D. Jv(z, j))",
									ByArith(probe, reduced, fails, hull))
								arg.Do(By(identify, argumentList, slot, tensor_window.WindowProbeOnDef))
							})
					}))
				together := arg.Have(
					"Collect the reduced list readings on one large set",
					"{z:D | "+
						"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
						"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
						"    (∀j:num. "+
						"        j < 2 * k + (2 * k - 1) ⇒ "+
						"        probe_on(window_field(S, z), "+
						"            window_valuation(S, z), "+
						"            window_group(S, z), "+
						"            I(j), "+
						"            Jv(z, j)) ∧ "+
						"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))} ∈ "+
						"S.filter",
					By(
						argumentList,
						system,
						legalAdjusted,
						At(
							probe_limit.ProbeLimitReadingsTogether,
							arg.Term("S.filter"),
							arg.Term("window_field(S)"),
							arg.Term("window_valuation(S)"),
							arg.Term("window_price(S)"),
							K,
							Jv,
							f,
							arg.Term("λz:D. λj:num. window_group(S, z)"),
							arg.Term("λz:D. λj:num. I(j)"),
							arg.Term("2 * k + (2 * k - 1)"))))
				arg.Show(
					"Retain just the required probe and argument conditions",
					By(
						ultra,
						together,
						ultrafilter.UltraSuperset.At(
							arg.TermAs[Set[Set[D]]]("S.filter"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
									"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
									"    (∀j:num. "+
									"        j < 2 * k + (2 * k - 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            Jv(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))}"),
							arg.TermAs[Set[D]](
								"{z:D | "+
									"    ∀j:num. "+
									"        j < 2 * k + (2 * k - 1) ⇒ "+
									"        probe_on(window_field(S, z), "+
									"            window_valuation(S, z), "+
									"            window_group(S, z), "+
									"            I(j), "+
									"            Jv(z, j)) ∧ "+
									"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"))))
			}))
		arg.Show(
			"Use the same context and arguments for the full and reduced lists",
			By(argumentList, parameters, inputs, full, adjusted))
	}),
})}

// RectangleSupply — at the ray parameter 0 the list of the 2k − 1
// rectangle probes on the hull, attached to the fresh context and read at
// the convolution coefficients, supplies every probe of the ray: an input
// slot carries the zero profile, which the tap of the fresh context at the
// origin supplies with the letter of the input, since the fresh tensor is
// the word of its letters and the tap at a coordinate is explicit; and an
// output slot carries the rectangle, which is its own entry of the attached
// list.
var RectangleSupply = rectangleSupplyThm{family.Add(registry.ProofEntry{
	Name: "RectangleSupply",
	Key:  "prop_2eb818f84146637d",
	Reading: "S is an ultra window system and the local limit system at the scale κ / b; K is " +
		"the fresh context of its blocks with k inputs on each of the two sectors, f their " +
		"readings, O the probes of the ramp G of the profile data on the slot sectors I, and V the " +
		"rectangle over J; the output slot 2k + j of the ray reads the convolution coefficient j.",
	Build: family.Sections(Statement{
		Binders: "∀S:window_system(D). " +
			"∀K:(D → cone_context(rational_function(complex))). " +
			"∀k:num. " +
			"∀I:(num → prod(real, real)). " +
			"∀O:(real → D → num → cone_probe(rational_function(complex))). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀h:real. " +
			"∀J:prod(real, real). " +
			"∀l u:real. " +
			"∀b:num. " +
			"∀V:((num → real) → real). " +
			"∀s:num. " +
			"∀g:real. " +
			"∀Dp P Q:((num → real) → real). " +
			"∀σ:(num → real). " +
			"∀m:num. " +
			"∀ρ:real. " +
			"∀B:(num → (num → real) → real). " +
			"∀η:real. " +
			"∀G:(real → num → (num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"ultra_window(S)",
			"local_limit_system(H, p, κ / &b, S)",
			"K = λz:D. conv_fresh(S, z, k, I₁, I₂)",
			"f = λz:D. conv_readings(S, z, k)",
			"Dp = conv_density_profile(b, conv_envelope(g, s, σ))",
			"P = conv_residual(Q, V)",
			"Q = conv_output_envelope(b, g, s, m, ρ, h, σ)",
			"V = conv_rectangle(b, h, J, l, u)",
			"B = conv_strip(k, I₁, I₂, b, h, l, u, η)",
			"I = conv_slot_sector(k, I₁, I₂)",
			"σ = conv_scores(g, ρ, m)",
			"O = conv_profile_probe(S, I, G)",
			"G = conv_ramp(k, Dp, B, V, P)",
			"0 < b",
			"conv_grid(h, g, ρ, m, s)",
			"two_sectors(I₁, I₂)",
			"sector_within(J, conv_hull(I₁, I₂))",
			"&0 < h",
			"&0 < l",
		},
		Conclusion: "probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k + (2 * k - 1) ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            I(j), " +
			"            O(&0, z, j)) ∧ " +
			"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
			"S.filter ∧ " +
			"{z:D | " +
			"    ∀j:num. " +
			"        j < 2 * k - 1 ⇒ " +
			"        probe_on(window_field(S, z), " +
			"            window_valuation(S, z), " +
			"            window_group(S, z), " +
			"            conv_hull(I₁, I₂), " +
			"            profile_probe(S, conv_hull(I₁, I₂), &0, V, z)) ∧ " +
			"        probe_argument(K(z), " +
			"            window_group(S, z), " +
			"            conv_hull(I₁, I₂), " +
			"            λy:(num → num). conv_coeff(S.ring(z), k, j, y))} ∈ " +
			"S.filter ∧ " +
			"(∀j:num. " +
			"    j < 2 * k + (2 * k - 1) ⇒ " +
			"    probe_limit_supplied(S.filter, " +
			"        window_field(S), " +
			"        window_valuation(S), " +
			"        window_price(S), " +
			"        λz:D. " +
			"            probe_list_attach(window_field(S, z), " +
			"                K(z), " +
			"                λm:num. profile_probe(S, conv_hull(I₁, I₂), &0, V, z), " +
			"                λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y), " +
			"                2 * k - 1), " +
			"        λz:D. O(&0, z, j), " +
			"        probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		wordSupport := ctx.Lemma(Statement{
			Binders: "∀S:window_system(D). " +
				"∀z:D. " +
				"∀K:(D → cone_context(rational_function(complex))). " +
				"∀k:num. " +
				"∀x:(num → num). " +
				"∀y:(num → num → num).",
			Hypotheses: []string{
				"K(z).body(x).coeff(y) ≠ field_ring(window_field(S, z)).zero",
				"K(z).body(x) = " +
					"site_word(field_ring(window_field(S, z)), " +
					"    λi:num. COND(i < 2 * k, {number_label(a) | a | a ∈ S.ring(z).carrier}, {λv:num. 0}), " +
					"    λi:num. COND(i < 2 * k, number_label(x(i)), λv:num. 0))",
			},
			Conclusion: "y = λi:num. COND(i < 2 * k, number_label(x(i)), λv:num. 0)",
		}, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			z *Expr[D],
			K *Arrow[D, ConeContext[blockScalar]],
			k *Expr[Nat],
			x *Arrow[Nat, Nat],
			y *Arrow[Nat, Fun[Nat, Nat]],
			nonzero, word Fact,
		) {
			coefficient := arg.Have(
				"Read the coefficient as a conditional",
				"K(z).body(x).coeff(y) = "+
					"COND(y = λi:num. COND(i < 2 * k, number_label(x(i)), λv:num. 0), "+
					"    field_ring(window_field(S, z)).one, "+
					"    field_ring(window_field(S, z)).zero)",
				Derive(func(arg *Argument) {
					entry := arg.Have(
						"Evaluate the word at the chosen labels",
						"site_word(field_ring(window_field(S, z)), "+
							"    λi:num. COND(i < 2 * k, {number_label(a) | a | a ∈ S.ring(z).carrier}, {λv:num. 0}), "+
							"    λi:num. COND(i < 2 * k, number_label(x(i)), λv:num. 0)).coeff(y) = "+
							"COND(y = λi:num. COND(i < 2 * k, number_label(x(i)), λv:num. 0), "+
							"    field_ring(window_field(S, z)).one, "+
							"    field_ring(window_field(S, z)).zero)",
						Derive(func(arg *Argument) {
							arg.Do(Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteCoeffDef)))
							arg.Do(ByArith())
						}))
					arg.Do(word.RwRev())
					arg.Do(By(entry))
				}))
			arg.Do(By(nonzero, coefficient))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			S *Expr[WindowSystem[D]],
			K *Arrow[D, ConeContext[blockScalar]],
			k *Expr[Nat],
			I *Arrow[Nat, Prod[Real, Real]],
			O *Arrow[Real, Fun[D, Fun[Nat, ConeProbe[blockScalar]]]],
			f *Arrow[D, Fun[Nat, Fun[Fun[Nat, Nat], Nat]]],
			I1, I2 *Expr[Prod[Real, Real]],
			h *Expr[Real],
			J *Expr[Prod[Real, Real]],
			l, u *Expr[Real],
			b *Expr[Nat],
			V *Arrow[Fun[Nat, Real], Real],
			s *Expr[Nat],
			g *Expr[Real],
			Dp, P, Q *Arrow[Fun[Nat, Real], Real],
			σ *Arrow[Nat, Real],
			m *Expr[Nat],
			ρ *Expr[Real],
			B *Arrow[Nat, Fun[Fun[Nat, Real], Real]],
			η *Expr[Real],
			G *Arrow[Real, Fun[Nat, Fun[Fun[Nat, Real], Real]]],
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			p *Expr[Nat],
			κ *Expr[Real],
			window, local, freshDef, readingsDef, density, excess, outputDef, rect, stripDef, slotSectors, scores, probesDef, ramp, scale, grid, sectorsOf, hullWithin, height, start Fact,
		) {
			ultraParts := arg.Conjuncts(
				arg.Unfolded(window, UltraWindowDef),
				"The filter is an ultrafilter",
				"The window system is a probe limit system")
			ultra, system := ultraParts[0], ultraParts[1]
			fresh := arg.Unfolded(freshDef, ConvFreshDef)
			arguments := arg.Unfolded(readingsDef, ConvReadingsDef)
			sectors := arg.Unfolded(slotSectors, ConvSlotSectorDef)
			probes := arg.Unfolded(probesDef, ConvProfileProbeDef)
			familyAt := arg.Unfolded(ramp, ConvRampDef)
			profilesOn := arg.Have(
				"Every slot of the ray carries an admissible nonnegative profile",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
					Conclusion: "fst(I(j)) < snd(I(j)) ∧ " +
						"(∀α:real. &0 ≤ α ⇒ momentum_profile(I(j), &0, G(α, j)) ∧ (∀ξ:(num → real). &0 ≤ G(α, j, ξ)))",
				},
				By(
					density,
					excess,
					outputDef,
					rect,
					stripDef,
					slotSectors,
					scores,
					ramp,
					scale,
					grid,
					sectorsOf,
					hullWithin,
					height,
					start,
					At(RayProfiles, k, I, G, I1, I2, V, s, g, Dp, b, P, Q, σ, h, m, ρ, J, l, u, B, η)))
			legal := arg.Have(
				"The letters and the coefficients are the legal arguments of the slots",
				"probe_limit_context(S.filter, window_field(S), window_valuation(S), K) ∧ "+
					"(∀j:num. "+
					"    j < 2 * k + (2 * k - 1) ⇒ "+
					"    probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j)))",
				By(
					window,
					local,
					freshDef,
					readingsDef,
					slotSectors,
					sectorsOf,
					At(JointArguments, S, K, k, I, f, I1, I2, b, H, p, κ)))
			readings := arg.Have(
				"Read every list of the ray simultaneously",
				Statement{
					Binders:    "∀t:real.",
					Hypotheses: []string{"&0 ≤ t"},
					Conclusion: "{z:D | " +
						"    ∀j:num. " +
						"        j < 2 * k + (2 * k - 1) ⇒ " +
						"        probe_on(window_field(S, z), " +
						"            window_valuation(S, z), " +
						"            window_group(S, z), " +
						"            I(j), " +
						"            O(t, z, j)) ∧ " +
						"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))} ∈ " +
						"S.filter",
				},
				Derive(func(arg *Argument) {
					arg.Fix("t")
					parameter := arg.Assume()
					pointwise := arg.Have(
						"Each profile can be read at its assigned argument",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
							Conclusion: "probe_limit_on(S.filter, " +
								"    window_field(S), " +
								"    window_valuation(S), " +
								"    window_group(S), " +
								"    λz:D. I(j), " +
								"    λz:D. O(t, z, j)) ∧ " +
								"probe_limit_argument(S.filter, K, window_group(S), λz:D. I(j), λz:D. f(z, j))",
						},
						Derive(func(arg *Argument) {
							arg.Fix("j")
							slot := arg.Assume()
							admissible := arg.Have(
								"The current profile is admissible on this sector",
								"fst(I(j)) < snd(I(j)) ∧ momentum_profile(I(j), &0, G(t, j))",
								By(At(profilesOn, arg.Term("j")), slot, parameter))
							probe := arg.Have(
								"It defines a window probe",
								"window_probe_on(S, I(j), profile_probe(S, I(j), &0, G(t, j)))",
								By(
									local,
									admissible,
									At(
										momentum_profile.ProfileProbeOn,
										H,
										p,
										arg.Term("κ / &b"),
										S,
										arg.Term("I(j)"),
										arg.Term("&0"),
										arg.Term("G(t, j)"))))
							identify := arg.Have(
								"Read this probe from the list",
								"window_probe_on(S, I(j), λz:D. O(t, z, j))",
								ByArith(probe, probes))
							arg.Do(By(identify, legal, slot, tensor_window.WindowProbeOnDef))
						}))
					together := arg.Have(
						"Collect the slot conditions with the tensor price",
						"{z:D | "+
							"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
							"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
							"    (∀j:num. "+
							"        j < 2 * k + (2 * k - 1) ⇒ "+
							"        probe_on(window_field(S, z), "+
							"            window_valuation(S, z), "+
							"            window_group(S, z), "+
							"            I(j), "+
							"            O(t, z, j)) ∧ "+
							"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))} ∈ "+
							"S.filter",
						By(
							legal,
							system,
							pointwise,
							At(
								probe_limit.ProbeLimitReadingsTogether,
								arg.Term("S.filter"),
								arg.Term("window_field(S)"),
								arg.Term("window_valuation(S)"),
								arg.Term("window_price(S)"),
								K,
								arg.Term("O(t)"),
								f,
								arg.Term("λz:D. λj:num. window_group(S, z)"),
								arg.Term("λz:D. λj:num. I(j)"),
								arg.Term("2 * k + (2 * k - 1)"))))
					arg.Show(
						"Retain only the readings",
						By(
							ultra,
							together,
							ultrafilter.UltraSuperset.At(
								arg.TermAs[Set[Set[D]]]("S.filter"),
								arg.TermAs[Set[D]](
									"{z:D | "+
										"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
										"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
										"    (∀j:num. "+
										"        j < 2 * k + (2 * k - 1) ⇒ "+
										"        probe_on(window_field(S, z), "+
										"            window_valuation(S, z), "+
										"            window_group(S, z), "+
										"            I(j), "+
										"            O(t, z, j)) ∧ "+
										"        probe_argument(K(z), window_group(S, z), I(j), f(z, j)))}"),
								arg.TermAs[Set[D]](
									"{z:D | "+
										"    ∀j:num. "+
										"        j < 2 * k + (2 * k - 1) ⇒ "+
										"        probe_on(window_field(S, z), "+
										"            window_valuation(S, z), "+
										"            window_group(S, z), "+
										"            I(j), "+
										"            O(t, z, j)) ∧ "+
										"        probe_argument(K(z), window_group(S, z), I(j), f(z, j))}"))))
				}))
			rectangleList := arg.Let(
				"Vr", arg.Term("λz:D. λj:num. profile_probe(S, conv_hull(I₁, I₂), &0, V, z)"))
			nonnegative := arg.Have(
				"The initial parameter lies on the ray",
				"&0 ≤ &0",
				ByArith())
			rectangleReadings := arg.Have(
				"Read the rectangle profiles on the convolution coefficients",
				"{z:D | "+
					"    ∀j:num. "+
					"        j < 2 * k - 1 ⇒ "+
					"        probe_on(window_field(S, z), "+
					"            window_valuation(S, z), "+
					"            window_group(S, z), "+
					"            conv_hull(I₁, I₂), "+
					"            Vr(z, j)) ∧ "+
					"        probe_argument(K(z), "+
					"            window_group(S, z), "+
					"            conv_hull(I₁, I₂), "+
					"            λy:(num → num). conv_coeff(S.ring(z), k, j, y))} ∈ "+
					"S.filter",
				Derive(func(arg *Argument) {
					pointwise := arg.Have(
						"Each coefficient gives a legal argument",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < 2 * k - 1"},
							Conclusion: "probe_limit_argument(S.filter, " +
								"    K, " +
								"    window_group(S), " +
								"    λz:D. conv_hull(I₁, I₂), " +
								"    λz:D. λy:(num → num). conv_coeff(S.ring(z), k, j, y)) ∧ " +
								"probe_limit_on(S.filter, " +
								"    window_field(S), " +
								"    window_valuation(S), " +
								"    window_group(S), " +
								"    λz:D. conv_hull(I₁, I₂), " +
								"    λz:D. Vr(z, j))",
						},
						Derive(func(arg *Argument) {
							arg.Fix("j")
							coefficient := arg.Assume()
							address := arg.Have(
								"Locate this coefficient in the full list",
								"2 * k + j < 2 * k + (2 * k - 1) ∧ ¬(2 * k + j < 2 * k) ∧ 2 * k + j - 2 * k = j",
								ByArith(coefficient))
							identify := arg.Have(
								"Read the hull and the corresponding argument",
								"I(2 * k + j) = conv_hull(I₁, I₂) ∧ "+
									"(λz:D. f(z, 2 * k + j)) = λz:D. λy:(num → num). conv_coeff(S.ring(z), k, j, y)",
								ByArith(sectors, arguments, address))
							initial := arg.Have(
								"The initial output profile is the rectangle",
								"G(&0, 2 * k + j) = V",
								Derive(func(arg *Argument) {
									arg.Do(Funext())
									arg.Do(ByArith(familyAt, address))
								}))
							admissible := arg.Have(
								"This rectangle is admissible on the hull",
								"fst(conv_hull(I₁, I₂)) < snd(conv_hull(I₁, I₂)) ∧ momentum_profile(conv_hull(I₁, I₂), &0, V)",
								By(At(profilesOn, arg.Term("2 * k + j")), address, identify, initial, nonnegative))
							probe := arg.Have(
								"The rectangle defines a window probe",
								"window_probe_on(S, conv_hull(I₁, I₂), profile_probe(S, conv_hull(I₁, I₂), &0, V))",
								By(
									local,
									admissible,
									At(
										momentum_profile.ProfileProbeOn,
										H,
										p,
										arg.Term("κ / &b"),
										S,
										arg.Term("conv_hull(I₁, I₂)"),
										arg.Term("&0"),
										V)))
							entry := arg.Have(
								"Identify the repeated probe",
								"window_probe_on(S, conv_hull(I₁, I₂), λz:D. Vr(z, j))",
								ByArith(probe, rectangleList))
							arg.Do(By(entry, legal, address, identify, tensor_window.WindowProbeOnDef))
						}))
					together := arg.Have(
						"Impose all rectangle readings along with the tensor price",
						"{z:D | "+
							"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
							"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
							"    (∀j:num. "+
							"        j < 2 * k - 1 ⇒ "+
							"        probe_on(window_field(S, z), "+
							"            window_valuation(S, z), "+
							"            window_group(S, z), "+
							"            conv_hull(I₁, I₂), "+
							"            Vr(z, j)) ∧ "+
							"        probe_argument(K(z), "+
							"            window_group(S, z), "+
							"            conv_hull(I₁, I₂), "+
							"            λy:(num → num). conv_coeff(S.ring(z), k, j, y)))} ∈ "+
							"S.filter",
						By(
							legal,
							system,
							pointwise,
							At(
								probe_limit.ProbeLimitReadingsTogether,
								arg.Term("S.filter"),
								arg.Term("window_field(S)"),
								arg.Term("window_valuation(S)"),
								arg.Term("window_price(S)"),
								K,
								arg.Term("Vr"),
								arg.Term("λz:D. λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y)"),
								arg.Term("λz:D. λj:num. window_group(S, z)"),
								arg.Term("λz:D. λj:num. conv_hull(I₁, I₂)"),
								arg.Term("2 * k - 1"))))
					arg.Show(
						"Retain the rectangle readings",
						By(
							ultra,
							together,
							ultrafilter.UltraSuperset.At(
								arg.TermAs[Set[Set[D]]]("S.filter"),
								arg.TermAs[Set[D]](
									"{z:D | "+
										"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
										"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
										"    (∀j:num. "+
										"        j < 2 * k - 1 ⇒ "+
										"        probe_on(window_field(S, z), "+
										"            window_valuation(S, z), "+
										"            window_group(S, z), "+
										"            conv_hull(I₁, I₂), "+
										"            Vr(z, j)) ∧ "+
										"        probe_argument(K(z), "+
										"            window_group(S, z), "+
										"            conv_hull(I₁, I₂), "+
										"            λy:(num → num). conv_coeff(S.ring(z), k, j, y)))}"),
								arg.TermAs[Set[D]](
									"{z:D | "+
										"    ∀j:num. "+
										"        j < 2 * k - 1 ⇒ "+
										"        probe_on(window_field(S, z), "+
										"            window_valuation(S, z), "+
										"            window_group(S, z), "+
										"            conv_hull(I₁, I₂), "+
										"            Vr(z, j)) ∧ "+
										"        probe_argument(K(z), "+
										"            window_group(S, z), "+
										"            conv_hull(I₁, I₂), "+
										"            λy:(num → num). conv_coeff(S.ring(z), k, j, y))}"))))
				}))
			supplied := arg.Have(
				"The fresh coordinates already supply every initial input profile",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < 2 * k"},
					Conclusion: "probe_limit_supplied(S.filter, " +
						"    window_field(S), " +
						"    window_valuation(S), " +
						"    window_price(S), " +
						"    K, " +
						"    λz:D. O(&0, z, j), " +
						"    λz:D. f(z, j))",
				},
				Derive(func(arg *Argument) {
					arg.Fix("j")
					input := arg.Assume()
					localSystem := arg.Have(
						"Read the window system in the given scale",
						"window_system_on(H, p, S)",
						By(local, At(tensor_window.LocalLimitSystemDef, H, p, arg.Term("κ / &b"), S)))
					address := arg.Have(
						"The selected input lies on its designated sector",
						"j < 2 * k + (2 * k - 1) ∧ I(j) = conv_sector(k, I₁, I₂, j)",
						ByArith(input, sectors))
					admissible := arg.Have(
						"The initial profile is valid there",
						"fst(conv_sector(k, I₁, I₂, j)) < snd(conv_sector(k, I₁, I₂, j)) ∧ "+
							"momentum_profile(conv_sector(k, I₁, I₂, j), &0, G(&0, j))",
						By(At(profilesOn, arg.Term("j")), address, nonnegative))
					argument := arg.Have(
						"The input value belongs to the fresh context",
						"probe_limit_argument(S.filter, "+
							"    K, "+
							"    window_group(S), "+
							"    λz:D. conv_sector(k, I₁, I₂, j), "+
							"    λz:D. f(z, j))",
						By(legal, address))
					value := arg.Have(
						"Read it as a window value",
						"window_context(S, K) ∧ window_value(S, K, conv_sector(k, I₁, I₂, j), λz:D. f(z, j))",
						By(
							legal,
							argument,
							tensor_window.WindowContextDef,
							At(
								tensor_window.WindowValueDef,
								S,
								K,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("λz:D. f(z, j)"))))
					origin := arg.Have(
						"Depth zero denotes the origin",
						"depth_site(&0) = λi:num. &0",
						Derive(func(arg *Argument) {
							arg.Do(Funext())
							arg.Do(ByArith(At(plane_sector.DepthSiteDef, arg.Term("&0"))))
						}))
					plane := arg.Have(
						"This site belongs to the plane",
						"depth_site(&0) ∈ vec_plane",
						ByArith(origin, At(vec_space.VecDef, arg.Term("&0"), arg.Term("2"), arg.Term("λi:num. &0"))))
					tap := arg.Have(
						"The tap at the origin is a window probe",
						"window_probe_on(S, "+
							"    conv_sector(k, I₁, I₂, j), "+
							"    window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0)))",
						By(
							localSystem,
							admissible,
							plane,
							At(
								tensor_window.WindowTapProbeOn,
								H,
								p,
								S,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("depth_site(&0)"))))
					probe := arg.Have(
						"The initial profile is a window probe",
						"window_probe_on(S, "+
							"    conv_sector(k, I₁, I₂, j), "+
							"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))) ∧ "+
							"window_below(S, "+
							"    window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0)), "+
							"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j)))",
						By(
							local,
							admissible,
							At(
								momentum_profile.ProfileProbeOn,
								H,
								p,
								arg.Term("κ / &b"),
								S,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("&0"),
								arg.Term("G(&0, j)"))))
					prices := arg.Have(
						"The window carries a tensor price on a large set",
						"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))} ∈ "+
							"S.filter",
						By(
							system,
							At(
								probe_limit.ProbeLimitSystemDef,
								arg.Term("S.filter"),
								arg.Term("window_field(S)"),
								arg.Term("window_valuation(S)"),
								arg.Term("window_price(S)"))))
					tapOn := arg.Have(
						"Read the tap as a limit probe",
						"probe_limit_on(S.filter, "+
							"    window_field(S), "+
							"    window_valuation(S), "+
							"    window_group(S), "+
							"    λz:D. conv_sector(k, I₁, I₂, j), "+
							"    λz:D. "+
							"        probe_tap(window_field(S, z), "+
							"            window_group(S, z), "+
							"            conv_sector(k, I₁, I₂, j), "+
							"            depth_site(&0)))",
						By(
							probe,
							tap,
							At(
								tensor_window.WindowProbeOnDef,
								S,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0))")),
							At(
								tensor_window.WindowTapDef, S, arg.Term("conv_sector(k, I₁, I₂, j)"), arg.Term("depth_site(&0)"))))
					taps := arg.Have(
						"Restrict to indices where the tap is valid",
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        probe_tap(window_field(S, z), "+
							"            window_group(S, z), "+
							"            conv_sector(k, I₁, I₂, j), "+
							"            depth_site(&0)))} ∈ "+
							"S.filter",
						By(
							tapOn,
							At(
								probe_limit.ProbeLimitOnDef,
								arg.Term("S.filter"),
								arg.Term("window_field(S)"),
								arg.Term("window_valuation(S)"),
								arg.Term("window_group(S)"),
								arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
								arg.Term(
									"λz:D. "+
										"    probe_tap(window_field(S, z), "+
										"        window_group(S, z), "+
										"        conv_sector(k, I₁, I₂, j), "+
										"        depth_site(&0))"))))
					probeOn := arg.Have(
						"Read the initial profile as a limit probe",
						"probe_limit_on(S.filter, "+
							"    window_field(S), "+
							"    window_valuation(S), "+
							"    window_group(S), "+
							"    λz:D. conv_sector(k, I₁, I₂, j), "+
							"    λz:D. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z))",
						By(
							probe,
							tap,
							At(
								tensor_window.WindowProbeOnDef,
								S,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))")),
							At(
								tensor_window.WindowTapDef, S, arg.Term("conv_sector(k, I₁, I₂, j)"), arg.Term("depth_site(&0)"))))
					localProbes := arg.Have(
						"Restrict to indices where the profile probe is valid",
						"{z:D | "+
							"    probe_on(window_field(S, z), "+
							"        window_valuation(S, z), "+
							"        window_group(S, z), "+
							"        conv_sector(k, I₁, I₂, j), "+
							"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z))} ∈ "+
							"S.filter",
						By(
							tapOn,
							probeOn,
							At(
								probe_limit.ProbeLimitOnDef,
								arg.Term("S.filter"),
								arg.Term("window_field(S)"),
								arg.Term("window_valuation(S)"),
								arg.Term("window_group(S)"),
								arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
								arg.Term("λz:D. profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)"))))
					coordinate := arg.Have(
						"The fresh context supplies the tap at this coordinate",
						"window_supplied(S, K, window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0)), λz:D. f(z, j))",
						Derive(func(arg *Argument) {
							contexts := arg.Have(
								"The fresh context is admissible on a large set",
								"{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))} ∈ S.filter",
								By(
									legal,
									At(
										probe_limit.ProbeLimitContextDef,
										arg.Term("S.filter"),
										arg.Term("window_field(S)"),
										arg.Term("window_valuation(S)"),
										K)))
							localArguments := arg.Have(
								"The selected coordinate is a legal argument on a large set",
								"{z:D | probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))} ∈ S.filter",
								By(
									argument,
									At(
										probe_limit.ProbeLimitArgumentDef,
										arg.Term("S.filter"),
										K,
										arg.Term("window_group(S)"),
										arg.Term("λz:D. conv_sector(k, I₁, I₂, j)"),
										arg.Term("λz:D. f(z, j)"))))
							windows := arg.Have(
								"Use the local window data at almost every index",
								"{z:D | "+
									"    nf_host(S.base(z)) ∧ "+
									"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
									"    window_ring_on(S, z)} ∈ "+
									"S.filter",
								By(localSystem, At(tensor_window.WindowSystemOnDef, H, p, S)))
							pointwise := arg.Have(
								"Each fresh tensor there supplies the tap",
								Statement{
									Binders: "∀z:D.",
									Hypotheses: []string{
										"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
										"cone_context_on(window_field(S, z), window_valuation(S, z), K(z))",
										"probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))",
										"probe_on(window_field(S, z), " +
											"    window_valuation(S, z), " +
											"    window_group(S, z), " +
											"    conv_sector(k, I₁, I₂, j), " +
											"    probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0)))",
										"nf_host(S.base(z))",
										"∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)",
										"window_ring_on(S, z)",
									},
									Conclusion: "probe_supplied(window_field(S, z), " +
										"    window_valuation(S, z), " +
										"    window_price(S, z), " +
										"    K(z), " +
										"    probe_tap(window_field(S, z), " +
										"        window_group(S, z), " +
										"        conv_sector(k, I₁, I₂, j), " +
										"        depth_site(&0)), " +
										"    f(z, j))",
								},
								Derive(func(arg *Argument) {
									arg.Fix("z")
									hypotheses := arg.Assume()
									groups := arg.Have(
										"All legs of the tap have admissible groups",
										"0 < "+
											"probe_tap(window_field(S, z), "+
											"    window_group(S, z), "+
											"    conv_sector(k, I₁, I₂, j), "+
											"    depth_site(&0)).context.arity ∧ "+
											"probe_tap(window_field(S, z), "+
											"    window_group(S, z), "+
											"    conv_sector(k, I₁, I₂, j), "+
											"    depth_site(&0)).group(0) = "+
											"window_group(S, z) ∧ "+
											"(∀i:num. "+
											"    i < "+
											"    probe_tap(window_field(S, z), "+
											"        window_group(S, z), "+
											"        conv_sector(k, I₁, I₂, j), "+
											"        depth_site(&0)).context.arity ⇒ "+
											"    abelian_group_on(probe_tap(window_field(S, z), "+
											"            window_group(S, z), "+
											"            conv_sector(k, I₁, I₂, j), "+
											"            depth_site(&0)).group(i)))",
										By(
											hypotheses,
											At(
												cone_probe.ProbeOn,
												arg.Term("window_field(S, z)"),
												arg.Term("window_valuation(S, z)"),
												arg.Term("window_group(S, z)"),
												arg.Term("conv_sector(k, I₁, I₂, j)"),
												arg.Term(
													"probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0))"))))
									abelian := arg.Have(
										"The window group is abelian",
										"abelian_group_on(window_group(S, z))",
										By(groups))
									ring := arg.Have(
										"The local ring is finite",
										"finite(S.ring(z).carrier)",
										By(hypotheses, At(tensor_window.WindowRingOnDef, S, arg.Term("z"))))
									finite := arg.Have(
										"The window group has finite carrier",
										"finite(window_group(S, z).carrier)",
										By(
											ring,
											tensor_window.WindowGroupDef,
											module_record.AdditiveGroupDef,
											group.GroupOneDef,
											group.GroupMulDef,
											group.GroupCarrierDef))
									explicit := arg.Have(
										"The selected leg realizes an explicit tap",
										"cone_explicit_tap(window_field(S, z), K(z), f(z, j), depth_site(&0))",
										Derive(func(arg *Argument) {
											arg.Do(Unfold(cone_tap.ConeExplicitTapDef))
											arg.Take(arg.Term("j"))
											arg.Do(SplitConj(Case(
												"Locate the leg at the origin",
												Derive(func(arg *Argument) {
													arg.Do(ByArith(
														input,
														fresh,
														origin,
														At(
															FreshContextDef,
															arg.Term("window_field(S, z)"),
															arg.Term("2 * k"),
															arg.Term("λj:num. S.ring(z).carrier"),
															arg.Term("conv_sector(k, I₁, I₂)")),
														cone_context.ConeLegsDef,
														cone_context.ConeSiteDef))
												})), Case(
												"Read its label from every nonzero coefficient",
												Derive(func(arg *Argument) {
													arg.Fix("x")
													arg.Fix("y")
													support := arg.Assume()
													inputValue := arg.Have(
														"The coordinate reads this assignment",
														"f(z, j, x) = x(j)",
														ByArith(input, arguments))
													nonzero := arg.Have(
														"The selected coefficient is nonzero in the field",
														"K(z).body(x).coeff(y) ≠ field_ring(window_field(S, z)).zero",
														By(support, tensor_window.WindowFieldDef))
													word := arg.Have(
														"The fresh tensor is the word of its assignment labels",
														"K(z).body(x) = "+
															"site_word(field_ring(window_field(S, z)), "+
															"    λi:num. COND(i < 2 * k, {number_label(a) | a | a ∈ S.ring(z).carrier}, {λv:num. 0}), "+
															"    λi:num. COND(i < 2 * k, number_label(x(i)), λv:num. 0))",
														By(
															fresh,
															At(
																FreshContextDef,
																arg.Term("window_field(S, z)"),
																arg.Term("2 * k"),
																arg.Term("λj:num. S.ring(z).carrier"),
																arg.Term("conv_sector(k, I₁, I₂)")),
															cone_context.ConeBodyDef))
													unique := arg.Have(
														"A supported word has exactly these labels",
														"y = λi:num. COND(i < 2 * k, number_label(x(i)), λv:num. 0)",
														By(nonzero, word, At(wordSupport, S, arg.Term("z"), K, k, arg.Term("x"), arg.Term("y"))))
													arg.Do(ByArith(unique, inputValue, input))
												}))))
										}))
									arg.Do(By(
										hypotheses,
										explicit,
										finite,
										abelian,
										admissible,
										At(
											probe_lattice.ProbeExplicitTapSupplied,
											arg.Term("window_field(S, z)"),
											arg.Term("window_valuation(S, z)"),
											arg.Term("window_price(S, z)"),
											arg.Term("window_group(S, z)"),
											arg.Term("conv_sector(k, I₁, I₂, j)"),
											arg.Term("K(z)"),
											arg.Term("f(z, j)"),
											arg.Term("depth_site(&0)"))))
								}))
							localEvents := arg.Have(
								"The price, the context and the leg's argument are available together on a large set",
								"{z:D | "+
									"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
									"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
									"    probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))} ∈ "+
									"S.filter",
								By(
									ultra,
									prices,
									contexts,
									localArguments,
									ultrafilter.UltraLargeOfThree.At(
										arg.TermAs[Set[Set[D]]]("S.filter"),
										arg.TermAs[Set[D]](
											"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
										arg.TermAs[Set[D]](
											"{z:D | cone_context_on(window_field(S, z), window_valuation(S, z), K(z))}"),
										arg.TermAs[Set[D]](
											"{z:D | probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))}"),
										arg.TermAs[Set[D]](
											"{z:D | "+
												"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
												"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
												"    probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))}"))))
							supplied := arg.Have(
								"Pass the pointwise supply to the filter",
								"{z:D | "+
									"    probe_supplied(window_field(S, z), "+
									"        window_valuation(S, z), "+
									"        window_price(S, z), "+
									"        K(z), "+
									"        probe_tap(window_field(S, z), "+
									"            window_group(S, z), "+
									"            conv_sector(k, I₁, I₂, j), "+
									"            depth_site(&0)), "+
									"        f(z, j))} ∈ "+
									"S.filter",
								By(
									ultra,
									localEvents,
									taps,
									windows,
									pointwise,
									ultrafilter.UltraLargeOfThree.At(
										arg.TermAs[Set[Set[D]]]("S.filter"),
										arg.TermAs[Set[D]](
											"{z:D | "+
												"    tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z)) ∧ "+
												"    cone_context_on(window_field(S, z), window_valuation(S, z), K(z)) ∧ "+
												"    probe_argument(K(z), window_group(S, z), conv_sector(k, I₁, I₂, j), f(z, j))}"),
										arg.TermAs[Set[D]](
											"{z:D | "+
												"    probe_on(window_field(S, z), "+
												"        window_valuation(S, z), "+
												"        window_group(S, z), "+
												"        conv_sector(k, I₁, I₂, j), "+
												"        probe_tap(window_field(S, z), "+
												"            window_group(S, z), "+
												"            conv_sector(k, I₁, I₂, j), "+
												"            depth_site(&0)))}"),
										arg.TermAs[Set[D]](
											"{z:D | "+
												"    nf_host(S.base(z)) ∧ "+
												"    (∃t:real. &0 < t ∧ S.point(z) ∈ price_system(H, t, p)) ∧ "+
												"    window_ring_on(S, z)}"),
										arg.TermAs[Set[D]](
											"{z:D | "+
												"    probe_supplied(window_field(S, z), "+
												"        window_valuation(S, z), "+
												"        window_price(S, z), "+
												"        K(z), "+
												"        probe_tap(window_field(S, z), "+
												"            window_group(S, z), "+
												"            conv_sector(k, I₁, I₂, j), "+
												"            depth_site(&0)), "+
												"        f(z, j))}"))))
							arg.Do(By(
								supplied,
								ultra,
								At(
									probe_limit.ProbeLimitPointwiseSupplied,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									arg.Term("window_price(S)"),
									K,
									arg.Term(
										"λz:D. "+
											"    probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0))"),
									arg.Term("λz:D. f(z, j)")),
								At(
									tensor_window.WindowSuppliedDef,
									S,
									K,
									arg.Term("window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0))"),
									arg.Term("λz:D. f(z, j)")),
								At(
									tensor_window.WindowTapDef, S, arg.Term("conv_sector(k, I₁, I₂, j)"), arg.Term("depth_site(&0)"))))
						}))
					dominated := arg.Have(
						"The initial profile lies below its tap in the limit",
						"window_below(S, "+
							"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j)), "+
							"    window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0)))",
						Derive(func(arg *Argument) {
							familyOn := arg.Have(
								"Use the window profile family",
								"profile_family(S, profile_probe(S))",
								By(local, At(momentum_profile.ProfileTheorem, H, p, arg.Term("κ / &b"), S)))
							integral := arg.Have(
								"Evaluate the capacity of the initial profile",
								"ultra_equal(S.filter, "+
									"    window_capacity(S, "+
									"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j)), "+
									"        depth_site(&0)), "+
									"    λz:D. capacity_integral(conv_sector(k, I₁, I₂, j), λξ:(num → real). G(&0, j, ξ) - &0))",
								By(admissible, familyOn, At(tensor_window.ProfileFamilyDef, S, arg.Term("profile_probe(S)"))))
							zero := arg.Have(
								"Its restriction to the positive cone vanishes",
								"(λξ:(num → real). COND(ξ ∈ momentum_cone(conv_sector(k, I₁, I₂, j)), G(&0, j, ξ) - &0, &0)) = "+
									"λξ:(num → real). &0",
								Derive(func(arg *Argument) {
									arg.Do(Funext())
									arg.Do(ByArith(familyAt, input))
								}))
							vanishing := arg.Have(
								"The capacity integral is zero",
								"capacity_integral(conv_sector(k, I₁, I₂, j), λξ:(num → real). G(&0, j, ξ) - &0) = &0",
								By(
									zero,
									At(
										tensor_window.CapacityIntegralDef,
										arg.Term("conv_sector(k, I₁, I₂, j)"),
										arg.Term("λξ:(num → real). G(&0, j, ξ) - &0")),
									At(
										measure_integral.IntegralZero,
										arg.Term("vec_plane ∖ {λi:num. &0}"),
										arg.Term("borel_sets(subtopology(euclidean_topology(2), vec_plane ∖ {λi:num. &0}))"),
										arg.Term("capacity_measure"))))
							negligible := arg.Have(
								"The initial capacity therefore tends to zero",
								"ultra_equal(S.filter, "+
									"    λz:D. "+
									"        probe_capacity(window_field(S, z), "+
									"            window_price(S, z), "+
									"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
									"            depth_site(&0)), "+
									"    λz:D. &0)",
								By(
									integral,
									vanishing,
									At(
										tensor_window.WindowCapacityDef,
										S,
										arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))"),
										arg.Term("depth_site(&0)"))))
							reverse := arg.Have(
								"The defect of the tap against the profile tends to zero",
								"ultra_equal(S.filter, "+
									"    λz:D. "+
									"        probe_defect(window_field(S, z), "+
									"            window_price(S, z), "+
									"            probe_tap(window_field(S, z), "+
									"                window_group(S, z), "+
									"                conv_sector(k, I₁, I₂, j), "+
									"                depth_site(&0)), "+
									"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)), "+
									"    λz:D. &0)",
								By(
									probe,
									At(
										tensor_window.WindowBelowDef,
										S,
										arg.Term("window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0))"),
										arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))")),
									At(
										probe_limit.ProbeLimitBelowDef,
										arg.Term("S.filter"),
										arg.Term("window_field(S)"),
										arg.Term("window_price(S)"),
										arg.Term("window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0))"),
										arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))")),
									At(
										tensor_window.WindowTapDef, S, arg.Term("conv_sector(k, I₁, I₂, j)"), arg.Term("depth_site(&0)"))))
							identity := arg.Have(
								"The opposite defect is the reverse defect plus the capacity",
								Statement{
									Binders: "∀z:D.",
									Hypotheses: []string{
										"tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))",
										"probe_on(window_field(S, z), " +
											"    window_valuation(S, z), " +
											"    window_group(S, z), " +
											"    conv_sector(k, I₁, I₂, j), " +
											"    probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0)))",
										"probe_on(window_field(S, z), " +
											"    window_valuation(S, z), " +
											"    window_group(S, z), " +
											"    conv_sector(k, I₁, I₂, j), " +
											"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z))",
									},
									Conclusion: "probe_defect(window_field(S, z), " +
										"    window_price(S, z), " +
										"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), " +
										"    probe_tap(window_field(S, z), " +
										"        window_group(S, z), " +
										"        conv_sector(k, I₁, I₂, j), " +
										"        depth_site(&0))) = " +
										"probe_defect(window_field(S, z), " +
										"    window_price(S, z), " +
										"    probe_tap(window_field(S, z), " +
										"        window_group(S, z), " +
										"        conv_sector(k, I₁, I₂, j), " +
										"        depth_site(&0)), " +
										"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) + " +
										"probe_capacity(window_field(S, z), " +
										"    window_price(S, z), " +
										"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), " +
										"    depth_site(&0))",
								},
								Derive(func(arg *Argument) {
									arg.Fix("z")
									valid := arg.Assume()
									localData := arg.Conjuncts(
										valid,
										"The functional is a tensor price",
										"The initial probe is valid",
										"The target probe is valid")
									commute := arg.Have(
										"Swapping the probes preserves the joined length",
										"probe_length(window_field(S, z), "+
											"    window_price(S, z), "+
											"    probe_join(window_field(S, z), "+
											"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
											"        probe_tap(window_field(S, z), "+
											"            window_group(S, z), "+
											"            conv_sector(k, I₁, I₂, j), "+
											"            depth_site(&0)))) = "+
											"probe_length(window_field(S, z), "+
											"    window_price(S, z), "+
											"    probe_join(window_field(S, z), "+
											"        probe_tap(window_field(S, z), "+
											"            window_group(S, z), "+
											"            conv_sector(k, I₁, I₂, j), "+
											"            depth_site(&0)), "+
											"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)))",
										ByArith(
											localData[0],
											localData[1],
											localData[2],
											At(
												probe_lattice.ProbeJoinSwapValue,
												arg.Term("window_field(S, z)"),
												arg.Term("window_valuation(S, z)"),
												arg.Term("window_price(S, z)"),
												arg.Term("window_group(S, z)"),
												arg.Term("conv_sector(k, I₁, I₂, j)"),
												arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)"),
												arg.Term(
													"probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0))")),
											At(
												probe_lattice.ProbeJoinOn,
												arg.Term("window_field(S, z)"),
												arg.Term("window_valuation(S, z)"),
												arg.Term("window_price(S, z)"),
												arg.Term("window_group(S, z)"),
												arg.Term("conv_sector(k, I₁, I₂, j)"),
												arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)"),
												arg.Term(
													"probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0))")),
											At(
												probe_lattice.ProbeJoinOn,
												arg.Term("window_field(S, z)"),
												arg.Term("window_valuation(S, z)"),
												arg.Term("window_price(S, z)"),
												arg.Term("window_group(S, z)"),
												arg.Term("conv_sector(k, I₁, I₂, j)"),
												arg.Term(
													"probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0))"),
												arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)")),
											At(
												cone_probe.ProbeLengthDef,
												arg.Term("window_field(S, z)"),
												arg.Term("window_price(S, z)"),
												arg.Term(
													"probe_join(window_field(S, z), "+
														"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
														"    probe_tap(window_field(S, z), "+
														"        window_group(S, z), "+
														"        conv_sector(k, I₁, I₂, j), "+
														"        depth_site(&0)))")),
											At(
												cone_probe.ProbeLengthDef,
												arg.Term("window_field(S, z)"),
												arg.Term("window_price(S, z)"),
												arg.Term(
													"probe_join(window_field(S, z), "+
														"    probe_tap(window_field(S, z), "+
														"        window_group(S, z), "+
														"        conv_sector(k, I₁, I₂, j), "+
														"        depth_site(&0)), "+
														"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z))"))))
									sector := arg.Have(
										"Read the group and sector of the initial probe",
										"profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z).group(0) = window_group(S, z) ∧ "+
											"profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z).context.sector(0) = "+
											"conv_sector(k, I₁, I₂, j)",
										By(
											localData[2],
											At(
												cone_probe.ProbeOn,
												arg.Term("window_field(S, z)"),
												arg.Term("window_valuation(S, z)"),
												arg.Term("window_group(S, z)"),
												arg.Term("conv_sector(k, I₁, I₂, j)"),
												arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)"))))
									difference := arg.Have(
										"The capacity is the profile length less the tap length",
										"probe_capacity(window_field(S, z), "+
											"    window_price(S, z), "+
											"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
											"    depth_site(&0)) = "+
											"probe_length(window_field(S, z), "+
											"    window_price(S, z), "+
											"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) - "+
											"probe_length(window_field(S, z), "+
											"    window_price(S, z), "+
											"    probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0)))",
										By(
											sector,
											At(
												probe_lattice.ProbeCapacityDef,
												arg.Term("window_field(S, z)"),
												arg.Term("window_price(S, z)"),
												arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)"),
												arg.Term("depth_site(&0)"))))
									arg.Do(ByArith(
										difference,
										commute,
										At(
											probe_lattice.ProbeDefectDef,
											arg.Term("window_field(S, z)"),
											arg.Term("window_price(S, z)"),
											arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)"),
											arg.Term(
												"probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0))")),
										At(
											probe_lattice.ProbeDefectDef,
											arg.Term("window_field(S, z)"),
											arg.Term("window_price(S, z)"),
											arg.Term(
												"probe_tap(window_field(S, z), window_group(S, z), conv_sector(k, I₁, I₂, j), depth_site(&0))"),
											arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)"))))
								}))
							equality := arg.Have(
								"Use this identity on a large set",
								"{z:D | "+
									"    probe_defect(window_field(S, z), "+
									"        window_price(S, z), "+
									"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
									"        probe_tap(window_field(S, z), "+
									"            window_group(S, z), "+
									"            conv_sector(k, I₁, I₂, j), "+
									"            depth_site(&0))) = "+
									"    probe_defect(window_field(S, z), "+
									"        window_price(S, z), "+
									"        probe_tap(window_field(S, z), "+
									"            window_group(S, z), "+
									"            conv_sector(k, I₁, I₂, j), "+
									"            depth_site(&0)), "+
									"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) + "+
									"    probe_capacity(window_field(S, z), "+
									"        window_price(S, z), "+
									"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
									"        depth_site(&0))} ∈ "+
									"S.filter",
								By(
									ultra,
									prices,
									taps,
									localProbes,
									identity,
									ultrafilter.UltraLargeOfThree.At(
										arg.TermAs[Set[Set[D]]]("S.filter"),
										arg.TermAs[Set[D]](
											"{z:D | tensor_functional(window_field(S, z), window_valuation(S, z), window_price(S, z))}"),
										arg.TermAs[Set[D]](
											"{z:D | "+
												"    probe_on(window_field(S, z), "+
												"        window_valuation(S, z), "+
												"        window_group(S, z), "+
												"        conv_sector(k, I₁, I₂, j), "+
												"        probe_tap(window_field(S, z), "+
												"            window_group(S, z), "+
												"            conv_sector(k, I₁, I₂, j), "+
												"            depth_site(&0)))}"),
										arg.TermAs[Set[D]](
											"{z:D | "+
												"    probe_on(window_field(S, z), "+
												"        window_valuation(S, z), "+
												"        window_group(S, z), "+
												"        conv_sector(k, I₁, I₂, j), "+
												"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z))}"),
										arg.TermAs[Set[D]](
											"{z:D | "+
												"    probe_defect(window_field(S, z), "+
												"        window_price(S, z), "+
												"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
												"        probe_tap(window_field(S, z), "+
												"            window_group(S, z), "+
												"            conv_sector(k, I₁, I₂, j), "+
												"            depth_site(&0))) = "+
												"    probe_defect(window_field(S, z), "+
												"        window_price(S, z), "+
												"        probe_tap(window_field(S, z), "+
												"            window_group(S, z), "+
												"            conv_sector(k, I₁, I₂, j), "+
												"            depth_site(&0)), "+
												"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) + "+
												"    probe_capacity(window_field(S, z), "+
												"        window_price(S, z), "+
												"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
												"        depth_site(&0))}"))))
							limit := arg.Have(
								"The forward defect tends to zero",
								"ultra_equal(S.filter, "+
									"    λz:D. "+
									"        probe_defect(window_field(S, z), "+
									"            window_price(S, z), "+
									"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
									"            probe_tap(window_field(S, z), "+
									"                window_group(S, z), "+
									"                conv_sector(k, I₁, I₂, j), "+
									"                depth_site(&0))), "+
									"    λz:D. &0)",
								Derive(func(arg *Argument) {
									estimate := arg.Have(
										"Bound the defect to arbitrary accuracy",
										Statement{
											Binders:    "∀e:real.",
											Hypotheses: []string{"&0 < e"},
											Conclusion: "{z:D | " +
												"    |probe_defect(window_field(S, z), " +
												"            window_price(S, z), " +
												"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), " +
												"            probe_tap(window_field(S, z), " +
												"                window_group(S, z), " +
												"                conv_sector(k, I₁, I₂, j), " +
												"                depth_site(&0))) - " +
												"        &0| < " +
												"    e} ∈ " +
												"S.filter",
										},
										Derive(func(arg *Argument) {
											arg.Fix("e")
											tolerance := arg.Assume()
											first := arg.Have(
												"Use half the tolerance on the reverse defect",
												"{z:D | "+
													"    |probe_defect(window_field(S, z), "+
													"            window_price(S, z), "+
													"            probe_tap(window_field(S, z), "+
													"                window_group(S, z), "+
													"                conv_sector(k, I₁, I₂, j), "+
													"                depth_site(&0)), "+
													"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) - "+
													"        &0| < "+
													"    e / &2} ∈ "+
													"S.filter",
												ByArith(
													negligible,
													reverse,
													tolerance,
													At(
														probe_limit.UltraEqualDef,
														arg.Term("S.filter"),
														arg.Term(
															"λz:D. "+
																"    probe_defect(window_field(S, z), "+
																"        window_price(S, z), "+
																"        probe_tap(window_field(S, z), "+
																"            window_group(S, z), "+
																"            conv_sector(k, I₁, I₂, j), "+
																"            depth_site(&0)), "+
																"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z))"),
														arg.Term("λz:D. &0"))))
											second := arg.Have(
												"Use the other half on the capacity",
												"{z:D | "+
													"    |probe_capacity(window_field(S, z), "+
													"            window_price(S, z), "+
													"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
													"            depth_site(&0)) - "+
													"        &0| < "+
													"    e / &2} ∈ "+
													"S.filter",
												ByArith(
													negligible,
													reverse,
													tolerance,
													At(
														probe_limit.UltraEqualDef,
														arg.Term("S.filter"),
														arg.Term(
															"λz:D. "+
																"    probe_capacity(window_field(S, z), "+
																"        window_price(S, z), "+
																"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
																"        depth_site(&0))"),
														arg.Term("λz:D. &0"))))
											add := arg.Have(
												"Combine both estimates through the identity",
												Statement{
													Binders: "∀z:D.",
													Hypotheses: []string{
														"probe_defect(window_field(S, z), " +
															"    window_price(S, z), " +
															"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), " +
															"    probe_tap(window_field(S, z), " +
															"        window_group(S, z), " +
															"        conv_sector(k, I₁, I₂, j), " +
															"        depth_site(&0))) = " +
															"probe_defect(window_field(S, z), " +
															"    window_price(S, z), " +
															"    probe_tap(window_field(S, z), " +
															"        window_group(S, z), " +
															"        conv_sector(k, I₁, I₂, j), " +
															"        depth_site(&0)), " +
															"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) + " +
															"probe_capacity(window_field(S, z), " +
															"    window_price(S, z), " +
															"    profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), " +
															"    depth_site(&0))",
														"|probe_defect(window_field(S, z), " +
															"        window_price(S, z), " +
															"        probe_tap(window_field(S, z), " +
															"            window_group(S, z), " +
															"            conv_sector(k, I₁, I₂, j), " +
															"            depth_site(&0)), " +
															"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) - " +
															"    &0| < " +
															"e / &2",
														"|probe_capacity(window_field(S, z), " +
															"        window_price(S, z), " +
															"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), " +
															"        depth_site(&0)) - " +
															"    &0| < " +
															"e / &2",
													},
													Conclusion: "|probe_defect(window_field(S, z), " +
														"        window_price(S, z), " +
														"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), " +
														"        probe_tap(window_field(S, z), " +
														"            window_group(S, z), " +
														"            conv_sector(k, I₁, I₂, j), " +
														"            depth_site(&0))) - " +
														"    &0| < " +
														"e",
												},
												ByArith())
											arg.Do(By(
												ultra,
												equality,
												first,
												second,
												add,
												ultrafilter.UltraLargeOfThree.At(
													arg.TermAs[Set[Set[D]]]("S.filter"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    probe_defect(window_field(S, z), "+
															"        window_price(S, z), "+
															"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
															"        probe_tap(window_field(S, z), "+
															"            window_group(S, z), "+
															"            conv_sector(k, I₁, I₂, j), "+
															"            depth_site(&0))) = "+
															"    probe_defect(window_field(S, z), "+
															"        window_price(S, z), "+
															"        probe_tap(window_field(S, z), "+
															"            window_group(S, z), "+
															"            conv_sector(k, I₁, I₂, j), "+
															"            depth_site(&0)), "+
															"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) + "+
															"    probe_capacity(window_field(S, z), "+
															"        window_price(S, z), "+
															"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
															"        depth_site(&0))}"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    |probe_defect(window_field(S, z), "+
															"            window_price(S, z), "+
															"            probe_tap(window_field(S, z), "+
															"                window_group(S, z), "+
															"                conv_sector(k, I₁, I₂, j), "+
															"                depth_site(&0)), "+
															"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z)) - "+
															"        &0| < "+
															"    e / &2}"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    |probe_capacity(window_field(S, z), "+
															"            window_price(S, z), "+
															"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
															"            depth_site(&0)) - "+
															"        &0| < "+
															"    e / &2}"),
													arg.TermAs[Set[D]](
														"{z:D | "+
															"    |probe_defect(window_field(S, z), "+
															"            window_price(S, z), "+
															"            profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
															"            probe_tap(window_field(S, z), "+
															"                window_group(S, z), "+
															"                conv_sector(k, I₁, I₂, j), "+
															"                depth_site(&0))) - "+
															"        &0| < "+
															"    e}"))))
										}))
									arg.Do(By(
										estimate,
										At(
											probe_limit.UltraEqualDef,
											arg.Term("S.filter"),
											arg.Term(
												"λz:D. "+
													"    probe_defect(window_field(S, z), "+
													"        window_price(S, z), "+
													"        profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j), z), "+
													"        probe_tap(window_field(S, z), "+
													"            window_group(S, z), "+
													"            conv_sector(k, I₁, I₂, j), "+
													"            depth_site(&0)))"),
											arg.Term("λz:D. &0"))))
								}))
							arg.Do(By(
								limit,
								At(
									tensor_window.WindowBelowDef,
									S,
									arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))"),
									arg.Term("window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0))")),
								At(
									probe_limit.ProbeLimitBelowDef,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_price(S)"),
									arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))"),
									arg.Term("window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0))")),
								At(
									tensor_window.WindowTapDef, S, arg.Term("conv_sector(k, I₁, I₂, j)"), arg.Term("depth_site(&0)"))))
						}))
					initial := arg.Have(
						"The tap therefore supplies the initial profile",
						"window_supplied(S, K, profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j)), λz:D. f(z, j))",
						By(
							localSystem,
							value,
							coordinate,
							dominated,
							probe,
							tap,
							At(
								tensor_window.WindowOrderSupplied,
								H,
								p,
								S,
								K,
								arg.Term("conv_sector(k, I₁, I₂, j)"),
								arg.Term("λz:D. f(z, j)"),
								arg.Term("window_tap(S, conv_sector(k, I₁, I₂, j), depth_site(&0))"),
								arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))"))))
					identify := arg.Have(
						"Read this profile as the initial entry",
						"(λz:D. O(&0, z, j)) = profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))",
						ByArith(probes, address))
					arg.Do(By(
						identify,
						initial,
						At(
							tensor_window.WindowSuppliedDef,
							S,
							K,
							arg.Term("profile_probe(S, conv_sector(k, I₁, I₂, j), &0, G(&0, j))"),
							arg.Term("λz:D. f(z, j)"))))
				}))
			full := arg.Have(
				"The rectangle list supplies every entry of the initial list",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < 2 * k + (2 * k - 1)"},
					Conclusion: "probe_limit_supplied(S.filter, " +
						"    window_field(S), " +
						"    window_valuation(S), " +
						"    window_price(S), " +
						"    λz:D. " +
						"        probe_list_attach(window_field(S, z), " +
						"            K(z), " +
						"            Vr(z), " +
						"            λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y), " +
						"            2 * k - 1), " +
						"    λz:D. O(&0, z, j), " +
						"    probe_limit_carry(K, λz:D. λv:num. v, λz:D. f(z, j)))",
				},
				Derive(func(arg *Argument) {
					extension := arg.Have(
						"Attach the repeated rectangle probes",
						"probe_limit_extension(S.filter, "+
							"    window_field(S), "+
							"    window_valuation(S), "+
							"    K, "+
							"    λz:D. "+
							"        probe_list_attach(window_field(S, z), "+
							"            K(z), "+
							"            Vr(z), "+
							"            λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y), "+
							"            2 * k - 1), "+
							"    λz:D. λv:num. v) ∧ "+
							"(∀j:num. "+
							"    j < 2 * k - 1 ⇒ "+
							"    probe_limit_supplied(S.filter, "+
							"        window_field(S), "+
							"        window_valuation(S), "+
							"        window_price(S), "+
							"        λz:D. "+
							"            probe_list_attach(window_field(S, z), "+
							"                K(z), "+
							"                Vr(z), "+
							"                λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y), "+
							"                2 * k - 1), "+
							"        λz:D. Vr(z, j), "+
							"        probe_limit_carry(K, "+
							"            λz:D. λv:num. v, "+
							"            λz:D. λy:(num → num). conv_coeff(S.ring(z), k, j, y))))",
						By(
							legal,
							system,
							rectangleReadings,
							At(
								probe_limit.ProbeLimitListSelfSupply,
								arg.Term("S.filter"),
								arg.Term("window_field(S)"),
								arg.Term("window_valuation(S)"),
								arg.Term("window_price(S)"),
								K,
								arg.Term("Vr"),
								arg.Term("λz:D. λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y)"),
								arg.Term("λz:D. λj:num. window_group(S, z)"),
								arg.Term("λz:D. λj:num. conv_hull(I₁, I₂)"),
								arg.Term("2 * k - 1"))))
					arg.Fix("j")
					slot := arg.Assume()
					arg.Cases(arg.Term("j < 2 * k"))
					arg.When(
						"Carry an initial input reading to the extension",
						func(arg *Argument, holds Fact) {
							arg.Do(By(
								holds,
								system,
								extension,
								supplied,
								At(
									probe_limit.ProbeLimitSupplyExtension,
									arg.Term("S.filter"),
									arg.Term("window_field(S)"),
									arg.Term("window_valuation(S)"),
									arg.Term("window_price(S)"),
									K,
									arg.Term(
										"λz:D. "+
											"    probe_list_attach(window_field(S, z), "+
											"        K(z), "+
											"        Vr(z), "+
											"        λr:num. λy:(num → num). conv_coeff(S.ring(z), k, r, y), "+
											"        2 * k - 1)"),
									arg.Term("λz:D. λv:num. v"),
									arg.Term("λz:D. O(&0, z, j)"),
									arg.Term("λz:D. f(z, j)"))))
						})
					arg.Otherwise(
						"Select an attached rectangle",
						func(arg *Argument, fails Fact) {
							index := arg.Have(
								"Recover the output index",
								"j - 2 * k < 2 * k - 1",
								ByArith(slot, fails))
							initial := arg.Have(
								"This entry is the rectangle",
								"G(&0, j) = V",
								Derive(func(arg *Argument) {
									arg.Do(Funext())
									arg.Do(ByArith(familyAt, fails))
								}))
							identify := arg.Have(
								"Identify both the probe and the argument",
								"(λz:D. O(&0, z, j)) = (λz:D. Vr(z, j - 2 * k)) ∧ "+
									"(λz:D. f(z, j)) = λz:D. λy:(num → num). conv_coeff(S.ring(z), k, j - 2 * k, y)",
								ByArith(rectangleList, probes, sectors, initial, arguments, fails))
							arg.Do(By(extension, index, identify))
						})
				}))
			arg.Show(
				"Attach the rectangle readings to supply the full initial list",
				ByArith(legal, At(readings, arg.Term("&0")), nonnegative, rectangleReadings, rectangleList, full))
		})
	}),
})}
