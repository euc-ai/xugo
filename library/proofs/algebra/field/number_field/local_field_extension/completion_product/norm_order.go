// norm_order.go — the local norm from the completion at W to the completion at P: a
// homomorphism of the groups of nonzero elements that multiplies orders by the residue degree.

package completion_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// InFieldUnits — the units of a field are its nonzero elements: x is a unit exactly when it lies
// in the field and is not zero.
var InFieldUnits = inFieldUnitsThm{family.Add(registry.ProofEntry{
	Name: "InFieldUnits",
	Key:  "prop_5551c7421d7e6b1a",
	Build: family.Theorem("∀K:field_ops(A). ∀x:A. "+
		"    x ∈ field_units(K).carrier ⇔ x ∈ K.carrier ∧ x ≠ K.zero",
		func(a *Argument, K *Expr[FieldOps[A]], x *Expr[A]) {
			a.Show(
				"the unit group carries the elements of the field other than zero",
				BySets())
		}),
})}

// InAdicIdeal — x lies in the n-th ideal of the completion at P exactly when it lies in the
// completion and is zero or of order at least n.
var InAdicIdeal = inAdicIdealThm{family.Add(registry.ProofEntry{
	Name: "InAdicIdeal",
	Key:  "prop_ce6dbf358b40cb14",
	Build: family.Theorem("∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀x:complex. "+
		"    x ∈ adic_ideal(K, P, n) ⇔ "+
		"    x ∈ adic_field(K, P).carrier ∧ (x = adic_field(K, P).zero ∨ &n ≤ adic_order(K, P, x))",
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			n *Expr[Nat],
			x *Expr[Complex],
		) {
			a.Show(
				"the n-th ideal is the ball of radius n about zero",
				Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
				BySets(),
			)
		}),
})}

// adicNormSetting — the setting of the local norm: both completions are fields carrying their
// valuations, with groups of nonzero elements; the lift makes the completion at W a finite
// extension of the completion at P, so it is a one-to-one ring homomorphism onto a subfield
// over which the completion at W is finite; the valuation ring at W is a commutative subring
// of its completion; and the regular module of the completion at W has the completion as its
// carrier. CompletionDegree gives the extension, and the rest are read off it, off the chosen
// models of the two completions and off the residue field at W.
var adicNormSetting = adicNormSettingThm{family.Add(registry.ProofEntry{
	Name: "adicNormSetting",
	Key:  "prop_bd1a70695cdff007",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "field_on(adic_field(F, P)) ∧ " +
			"valuation_order(field_ring(adic_field(F, P)), adic_order(F, P)) ∧ " +
			"group_on(field_units(adic_field(F, P))) ∧ " +
			"field_on(adic_field(E, W)) ∧ " +
			"valuation_order(field_ring(adic_field(E, W)), adic_order(E, W)) ∧ " +
			"group_on(field_units(adic_field(E, W))) ∧ " +
			"trace_base_map(adic_field(F, P), adic_field(E, W), «lift») ∧ " +
			"ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), «lift») ∧ " +
			"injective_on(adic_field(F, P).carrier, «lift») ∧ " +
			"subfield(adic_field(E, W), adic_base(F, E, P, W)) ∧ " +
			"finite_extension(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier) ∧ " +
			"subring(field_ring(adic_field(E, W)), adic_ideal(E, W, 0)) ∧ " +
			"comm_ring_on(«O») ∧ " +
			"«regular».carrier = adic_field(E, W).carrier",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			extension, prime, above Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			lift := a.TermAs[Fun[Complex, Complex]]("«lift»")
			hosts := local_field_extension.ExtensionHosts(a, extension, above)
			modelP := local_field_extension.ChosenModelParts(a, hosts[0], prime, F, P)
			modelW := local_field_extension.ChosenModelParts(a, hosts[1], hosts[3], E, W)
			extensionMap := a.Have(
				"the lift makes the completion at W a finite extension of the completion at P",
				"trace_base_map(adic_field(F, P), adic_field(E, W), «lift»)",
				By(extension, prime, above, local_field_extension.CompletionDegree.At(F, E, P, W)),
			)
			embedding := a.Have(
				"so the lift is a one-to-one ring homomorphism onto "+
					"a subfield, over which the completion at W is finite",
				"ring_homomorphism(field_ring(adic_field(F, P)), field_ring(adic_field(E, W)), «lift») ∧ "+
					"injective_on(adic_field(F, P).carrier, «lift») ∧ "+
					"subfield(adic_field(E, W), adic_base(F, E, P, W)) ∧ "+
					"finite_extension(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier)",
				By(
					extensionMap,
					separable_trace_norm.TraceBaseMapDef.At(lower, upper, lift),
					local_field_extension.AdicBaseDef.At(F, E, P, W),
					ring_homomorphism.ImageSubfield.At(lower, upper, lift),
					ring_homomorphism.FieldHomomorphismInjective.At(lower, upper, lift)),
			)
			unitGroups := a.Have(
				"the nonzero elements of each completion form a group",
				"group_on(field_units(adic_field(F, P))) ∧ group_on(field_units(adic_field(E, W)))",
				By(
					modelP[0],
					modelW[0],
					field.FieldUnitsAbelianGroupOn.At(lower),
					field.FieldUnitsAbelianGroupOn.At(upper),
					abelian_group.GroupOn.At(a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(F, P))")),
					abelian_group.GroupOn.At(a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(E, W))"))),
			)
			integers := a.Have(
				"the valuation ring at W is a commutative subring of its completion",
				"subring(field_ring(adic_field(E, W)), adic_ideal(E, W, 0)) ∧ comm_ring_on(«O»)",
				By(hosts[1], hosts[3], local_field_extension.AdicResidueField.At(E, W)),
			)
			regularCarrier := a.Have(
				"the regular module of the completion at W has the completion as its carrier",
				"«regular».carrier = adic_field(E, W).carrier",
				By(
					module_record.RegularModuleDef.At(a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))")),
					field.FieldRingDef.At(upper),
					module_record.RingCarrierDef,
					module_record.ModCarrierDef),
			)
			a.Show(
				"with both completions fields carrying their valuations, that is the setting",
				By(
					modelP[0],
					modelP[1],
					modelW[0],
					modelW[1],
					unitGroups,
					extensionMap,
					embedding,
					integers,
					regularCarrier),
			)
		}),
})}

// normSetting is the setting adicNormSetting states, one fact to a part.
type normSetting struct {
	// lowerField, lowerOrder, lowerUnits: the completion at P is a field, its order is a
	// valuation, and its nonzero elements form a group.
	lowerField, lowerOrder, lowerUnits Fact
	// upperField, upperOrder, upperUnits: the same of the completion at W.
	upperField, upperOrder, upperUnits Fact
	// baseMap: the lift makes the completion at W a finite extension of the completion at P.
	baseMap Fact
	// liftHom, liftInjective: the lift is a one-to-one ring homomorphism.
	liftHom, liftInjective Fact
	// baseSubfield, baseFinite: its image is a subfield of the completion at W, over which
	// the completion at W is finite.
	baseSubfield, baseFinite Fact
	// integersSubring, integerRing: the valuation ring at W is a subring of the completion,
	// and a commutative ring.
	integersSubring, integerRing Fact
	// regularCarrier: the regular module of the completion at W has the completion as its
	// carrier.
	regularCarrier Fact
}

// readNormSetting reads the setting adicNormSetting states at F, E, P and W as its parts.
func readNormSetting(
	a *Argument,
	F, E *Expr[FieldOps[Complex]],
	P, W *Expr[Set[Complex]],
	extension, prime, above Fact,
) normSetting {
	parts := a.Conjuncts(
		GroupPremises(extension, prime, above, adicNormSetting.At(F, E, P, W)),
		"the completion at P is a field",
		"the order at P is a valuation",
		"the nonzero elements at P form a group",
		"the completion at W is a field",
		"the order at W is a valuation",
		"the nonzero elements at W form a group",
		"the lift makes the completion at W a finite extension of the completion at P",
		"the lift is a ring homomorphism",
		"the lift is one to one",
		"its image is a subfield of the completion at W",
		"over which the completion at W is finite",
		"the valuation ring at W is a subring of the completion",
		"the valuation ring at W is a commutative ring",
		"the regular module of the completion at W has the completion as its carrier")
	return normSetting{
		lowerField:      parts[0],
		lowerOrder:      parts[1],
		lowerUnits:      parts[2],
		upperField:      parts[3],
		upperOrder:      parts[4],
		upperUnits:      parts[5],
		baseMap:         parts[6],
		liftHom:         parts[7],
		liftInjective:   parts[8],
		baseSubfield:    parts[9],
		baseFinite:      parts[10],
		integersSubring: parts[11],
		integerRing:     parts[12],
		regularCarrier:  parts[13],
	}
}

// adicNormLifted — the local norm of x lies in the completion at P, and the lift carries it
// to the field norm of x over the image of the lift: the lift makes the completion at W a
// finite extension of the completion at P, and the local norm is its relative norm.
var adicNormLifted = adicNormLiftedThm{family.Add(registry.ProofEntry{
	Name: "adicNormLifted",
	Key:  "prop_bf4ea88926df8bde",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ adic_field(E, W).carrier",
		},
		Conclusion: "«norm»(x) ∈ adic_field(F, P).carrier ∧ «lift»(«norm»(x)) = «fieldNorm»(x)",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			x *Expr[Complex],
			extension, prime, above, xIn Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			lift := a.TermAs[Fun[Complex, Complex]]("«lift»")
			setting := readNormSetting(a, F, E, P, W, extension, prime, above)
			a.Show(
				"the relative norm lies in the lower completion and lifts to the field norm",
				By(
					setting.baseMap,
					xIn,
					separable_trace_norm.RelativeTraceNormValues.At(lower, upper, lift, x),
					local_field_extension.AdicNormDef.At(F, E, P, W, x),
					local_field_extension.AdicBaseDef.At(F, E, P, W)))
		}),
})}

// AdicNormHomomorphism carries the multiplicative group of the upper
// completion to the multiplicative group of the lower completion.
var AdicNormHomomorphism = adicNormHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "AdicNormHomomorphism",
	Key:  "prop_7fc3756f8e8bf8d0",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "group_homomorphism(field_units(adic_field(E, W)), " +
			"    field_units(adic_field(F, P)), " +
			"    adic_norm(F, E, P, W))",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			extension, prime, above Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
			lowerRing := a.TermAs[RingOps[Complex]]("field_ring(adic_field(F, P))")
			upperRing := a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))")
			lift := a.TermAs[Fun[Complex, Complex]]("«lift»")
			base := a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")
			setting := readNormSetting(a, F, E, P, W, extension, prime, above)
			nonzero := a.Have(
				"the local norm of a nonzero element is nonzero",
				Statement{
					Binders: "∀x:complex.",
					Hypotheses: []string{
						"x ∈ field_units(adic_field(E, W)).carrier",
					},
					Conclusion: "«norm»(x) ∈ field_units(adic_field(F, P)).carrier",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Complex]("x")
					xUnit := d.Assume()
					normLift := d.Have(
						"the lift carries it to the field norm of x",
						"«norm»(x) ∈ adic_field(F, P).carrier ∧ «lift»(«norm»(x)) = «fieldNorm»(x)",
						By(extension, prime, above, xUnit, At(InFieldUnits, upper, x), adicNormLifted.At(F, E, P, W, x)),
					)
					fieldNormNonzero := d.Have(
						"which is not zero, x not being zero",
						"«fieldNorm»(x) ≠ adic_field(E, W).zero",
						By(
							xUnit,
							At(InFieldUnits, upper, x),
							setting.upperField,
							setting.baseSubfield,
							setting.baseFinite,
							field_norm.FieldNormZeroIffZero.At(upper, base, x)),
					)
					liftZero := d.Have(
						"the lift keeps zero",
						"«lift»(adic_field(F, P).zero) = adic_field(E, W).zero",
						By(
							setting.liftHom,
							ring_homomorphism.MapZero.At(lowerRing, upperRing, lift),
							field.FieldRingDef.At(lower),
							field.FieldRingDef.At(upper),
							module_record.RingZeroDef),
					)
					d.Show(
						"so the local norm of x is not zero",
						By(normLift, fieldNormNonzero, liftZero, At(InFieldUnits, lower, d.TermAs[Complex]("«norm»(x)"))),
					)
				}),
			)
			multiplicative := a.Have(
				"the local norm of a product of nonzero elements is the product of their local norms",
				Statement{
					Binders: "∀x y:complex.",
					Hypotheses: []string{
						"x ∈ field_units(adic_field(E, W)).carrier",
						"y ∈ field_units(adic_field(E, W)).carrier",
					},
					Conclusion: "«norm»(adic_field(E, W).mul(x, y)) = adic_field(F, P).mul(«norm»(x), «norm»(y))",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Complex]("x")
					y := d.FixAs[Complex]("y")
					factors := d.Assume()
					product := d.TermAs[Complex]("adic_field(E, W).mul(x, y)")
					normX := d.TermAs[Complex]("«norm»(x)")
					normY := d.TermAs[Complex]("«norm»(y)")
					factorsIn := d.Have(
						"x and y lie in the completion at W, and so does their product",
						"x ∈ adic_field(E, W).carrier ∧ "+
							"y ∈ adic_field(E, W).carrier ∧ "+
							"adic_field(E, W).mul(x, y) ∈ adic_field(E, W).carrier",
						By(
							factors,
							At(InFieldUnits, upper, x),
							At(InFieldUnits, upper, y),
							setting.upperField,
							field.RingOn.At(upper),
							comm_ring.MulIn.At(upperRing, x, y),
							field.FieldRingDef.At(upper),
							module_record.RingCarrierDef),
					)
					normLifts := d.Have(
						"the lift carries the local norms of x, y and x·y to their field norms",
						"«norm»(x) ∈ adic_field(F, P).carrier ∧ "+
							"«lift»(«norm»(x)) = «fieldNorm»(x) ∧ "+
							"«norm»(y) ∈ adic_field(F, P).carrier ∧ "+
							"«lift»(«norm»(y)) = «fieldNorm»(y) ∧ "+
							"«norm»(adic_field(E, W).mul(x, y)) ∈ adic_field(F, P).carrier ∧ "+
							"«lift»(«norm»(adic_field(E, W).mul(x, y))) = «fieldNorm»(adic_field(E, W).mul(x, y))",
						By(
							extension,
							prime,
							above,
							factorsIn,
							adicNormLifted.At(F, E, P, W, x),
							adicNormLifted.At(F, E, P, W, y),
							adicNormLifted.At(F, E, P, W, product)),
					)
					liftsAgree := d.Have(
						"the field norm is multiplicative and the lift a ring homomorphism, so both sides have one lift",
						"«lift»(«norm»(adic_field(E, W).mul(x, y))) = «lift»(adic_field(F, P).mul(«norm»(x), «norm»(y)))",
						By(
							factorsIn,
							setting.upperField,
							setting.baseSubfield,
							setting.baseFinite,
							setting.liftHom,
							normLifts,
							field_norm.FieldNormMultiplicative.At(upper, base, x, y),
							ring_homomorphism.MapMul.At(lowerRing, upperRing, lift, normX, normY),
							field.FieldRingDef.At(lower),
							field.FieldRingDef.At(upper),
							module_record.RingMulDef),
					)
					d.Show(
						"the lift being one to one, the two sides agree",
						By(
							liftsAgree,
							setting.lowerField,
							setting.liftInjective,
							normLifts,
							field.RingOn.At(lower),
							comm_ring.MulIn.At(lowerRing, normX, normY),
							field.FieldRingDef.At(lower),
							module_record.RingCarrierDef,
							functions.InjectiveOnDef.At(a.TermAs[Set[Complex]]("adic_field(F, P).carrier"), lift)),
					)
				}),
			)
			a.Show(
				"so the local norm is a homomorphism of the groups of nonzero elements",
				By(
					setting.lowerUnits,
					setting.upperUnits,
					multiplicative,
					nonzero,
					group_homomorphism.GroupHomomorphism.At(
						a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(E, W))"),
						a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(F, P))"),
						a.TermAs[Fun[Complex, Complex]]("«norm»")),
					field.FieldUnitsDef.At(upper),
					field.FieldUnitsDef.At(lower),
					group.GroupMulDef),
			)
		}),
})}

// LocalNormOrder — the local norm from the completion at W to the completion at P multiplies the
// order of a nonzero element by the residue degree f(W/P), and sends units to units.
var LocalNormOrder = localNormOrderThm{family.Add(registry.ProofEntry{
	Name: "LocalNormOrder",
	Key:  "prop_21731b35b2f1fb14",
	Reading: "The local norm of x ≠ 0 has order f(W/P) times the order of x, each " +
		"order normalized so that a uniformizer has order one. It sends units to units.",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ field_units(adic_field(E, W)).carrier",
		},
		Conclusion: "adic_order(F, P, adic_norm(F, E, P, W, x)) = " +
			"int_of_num(nf_rel_f(F, E, P, W)) * adic_order(E, W, x) ∧ " +
			"(x ∈ adic_units(E, W) ⇒ adic_norm(F, E, P, W, x) ∈ adic_units(F, P))",
		Abbrev: Abbrev{
			{Name: "upperPower", Text: "monoid_pow(adic_field(E, W).mul, " +
				"    adic_field(E, W).one, " +
				"    x, " +
				"    nf_rel_e(F, E, P, W))"},
			{Name: "degree", Text: "extension_degree(adic_field(E, W), " +
				"    adic_base(F, E, P, W), " +
				"    adic_field(E, W).carrier)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The completion at W has an indexed basis over the image of the lift whose vectors are
			// integral and in which every integral element has integral coordinates: the residue
			// lifts times the powers of a uniformizer.
			integralDigitBasis := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"W ∈ nf_fibre(F, E, P)",
				},
				Conclusion: "∃n:num. ∃b:(num → complex). " +
					"    indexed_module_basis(«scalars», «regular», n, b) ∧ " +
					"    (∀i:num. i < n ⇒ b(i) ∈ adic_ideal(E, W, 0)) ∧ " +
					"    (∀y:complex. " +
					"        y ∈ adic_ideal(E, W, 0) ⇒ " +
					"        ∃c:(num → complex). " +
					"            (∀i:num. i < n ⇒ c(i) ∈ adic_ideal(F, P, 0)) ∧ " +
					"            y = " +
					"            module_sum(adic_field(E, W).add, " +
					"                adic_field(E, W).zero, " +
					"                {i:num | i < n}, " +
					"                λi:num. adic_field(E, W).mul(«lift»(c(i)), b(i))))",
				Abbrev: Abbrev{
					{Name: "digitPairs", Text: "set_cross({i:num | i < nf_rel_e(F, E, P, W)}, " +
						"    {i:num | i < nf_rel_f(F, E, P, W)})"},
					{Name: "digitVector", Text: "λp:prod(num, num). " +
						"    adic_field(E, W).mul(adic_map(E, W, u(snd(p))), " +
						"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, fst(p)))"},
					{Name: "digitBasis", Text: "«digitVector» ∘ a"},
				},
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					extension, prime, above Fact,
				) {
					upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					upperRing := a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))")
					integerRing := a.TermAs[RingOps[Complex]]("«O»")
					scalars := a.TermAs[RingOps[Complex]]("«scalars»")
					regular := a.TermAs[ModuleOps[Complex, Complex]]("«regular»")
					integers := a.TermAs[Set[Complex]]("adic_ideal(E, W, 0)")
					e := a.TermAs[Nat]("nf_rel_e(F, E, P, W)")
					f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
					exponents := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_e(F, E, P, W)}")
					residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
					count := a.TermAs[Nat]("«ef»")
					indices := a.TermAs[Set[Nat]]("{i:num | i < «ef»}")
					pairs := a.TermAs[Set[Prod[Nat, Nat]]]("«digitPairs»")
					setting := readNormSetting(a, F, E, P, W, extension, prime, above)
					hosts := local_field_extension.ExtensionHosts(a, extension, above)
					π, uniformizer := a.ObtainAs[Complex](
						"choose a uniformizer π at W, a nonzero element of order one",
						"∃π:complex. π ∈ field_units(adic_field(E, W)).carrier ∧ adic_order(E, W, π) = 1",
						By(hosts[1], hosts[3], local_fields.AdicCompletion.At(E, W)),
					)
					u, residueBasis := a.ObtainAs[Fun[Nat, Complex]](
						"lift a basis of the residue field at W over the one at P to u",
						"∃u:(num → complex). adic_residue_basis(F, E, P, W, u)",
						By(Normalized, extension, prime, above, local_field_extension.AdicResidueBasis.At(F, E, P, W)),
					)
					vector := a.TermAs[Fun[Prod[Nat, Nat], Complex]]("«digitVector»")
					digitBasis := a.Have(
						"the products u(i)·πʲ are distinct and form a basis over the image of the lift",
						"injective_on(«digitPairs», «digitVector») ∧ "+
							"module_basis(«scalars», "+
							"    restrict_module(«regular», adic_field(E, W).carrier), "+
							"    image(«digitVector», «digitPairs»))",
						By(
							extension,
							prime,
							above,
							residueBasis,
							uniformizer,
							local_field_extension.AdicSeriesBasis.At(F, E, P, W, u, π)),
					)
					wholeModule := a.Have(
						"the regular module restricted to the whole completion is itself",
						"restrict_module(«regular», adic_field(E, W).carrier) = «regular»",
						By(setting.regularCarrier, module_record.RestrictModuleCarrier.At(regular)),
					)
					digitCount := a.Have(
						"there are ef digit pairs",
						"finite(«digitPairs») ∧ card(«digitPairs») = «ef»",
						By(
							num_segment.FiniteBelowStrict.At(e),
							num_segment.CardBelowStrict.At(e),
							num_segment.FiniteBelowStrict.At(f),
							num_segment.CardBelowStrict.At(f),
							finite_set.FiniteProduct.At(exponents, residues),
							cardinality.CardProduct.At(exponents, residues)),
					)
					numbering, _, enumeration := a.Obtain2As[Fun[Nat, Prod[Nat, Nat]], Fun[Prod[Nat, Nat], Nat]](
						"number the digit pairs by the indices below ef, with an inverse r",
						"∃a:(num → prod(num, num)). ∃r:(prod(num, num) → num). "+
							"    (∀i:num. i ∈ {i:num | i < «ef»} ⇒ a(i) ∈ «digitPairs» ∧ r(a(i)) = i) ∧ "+
							"    (∀p:prod(num, num). p ∈ «digitPairs» ⇒ r(p) ∈ {i:num | i < «ef»} ∧ a(r(p)) = p)",
						By(
							digitCount,
							num_segment.FiniteBelowStrict.At(count),
							num_segment.CardBelowStrict.At(count),
							cardinality.CardEqMutualInverses.At(indices, pairs)),
					)
					digitBasisVectors := a.TermAs[Fun[Nat, Complex]]("«digitBasis»")
					numberingInjective := a.Have(
						"the numbering is one to one",
						"injective_on({i:num | i < «ef»}, a)",
						By(enumeration, functions.InjectiveOnDef.At(indices, numbering)),
					)
					numberingOnto := a.Have(
						"and onto the digit pairs",
						"image(a, {i:num | i < «ef»}) = «digitPairs»",
						BySets(enumeration),
					)
					numberingInto := a.Have(
						"each index below ef names a digit pair",
						"∀i:num. i ∈ {i:num | i < «ef»} ⇒ a(i) ∈ «digitPairs»",
						By(enumeration),
					)
					indexedBasis := a.Have(
						"so the numbered digit vectors form an indexed basis",
						"indexed_module_basis(«scalars», «regular», «ef», «digitBasis»)",
						By(
							wholeModule,
							digitBasis,
							numberingInjective,
							numberingOnto,
							numberingInto,
							functions.InjectiveOnCompose.At(vector, numbering, indices, pairs),
							set_image.ImageCompose.At(vector, numbering, indices),
							set_image.SimpleImageGen.At(digitBasisVectors, a.TermAs[Set[Nat]]("λi:num. i < «ef»")),
							linear_independence.IndexedModuleBasisDef.At(scalars, regular, count, digitBasisVectors)),
					)
					a.Show(
						"the numbered digit vectors are the integral basis",
						Witness(count),
						Witness(digitBasisVectors),
						SplitConjAll(
							Case(
								"they are an indexed basis",
								By(indexedBasis),
							),
							Case(
								"each of them is integral",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									below := d.Assume()
									pair := d.TermAs[Prod[Nat, Nat]]("a(i)")
									digitIndices := d.Have(
										"i names a digit pair, whose residue index is below f",
										"a(i) ∈ «digitPairs» ∧ snd(a(i)) < nf_rel_f(F, E, P, W)",
										BySets(numberingInto.At(i), below, set_product.InCrossProjections.At(exponents, residues, pair)),
									)
									residueIntegral := d.Have(
										"so its residue lift is integral",
										"adic_map(E, W, u(snd(a(i)))) ∈ adic_ideal(E, W, 0)",
										By(digitIndices, residueBasis, local_field_extension.AdicResidueBasisDef.At(F, E, P, W, u)),
									)
									uniformizerIntegral := d.Have(
										"π is integral, of order one",
										"π ∈ adic_ideal(E, W, 0)",
										ByArith(uniformizer, At(InFieldUnits, upper, π), At(InAdicIdeal, E, W, d.TermAs[Nat]("0"), π)),
									)
									powerIntegral := d.Have(
										"and so is its power",
										"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, fst(a(i))) ∈ adic_ideal(E, W, 0)",
										By(
											uniformizerIntegral,
											setting.integerRing,
											comm_ring.RingOn.At(integerRing),
											ring.PowIn.At(integerRing, π, d.TermAs[Nat]("fst(a(i))")),
											module_record.RestrictRingDef.At(upperRing, integers),
											field.FieldRingDef.At(upper),
											module_record.RingCarrierDef),
									)
									d.Show(
										"the valuation ring holds the product of the two",
										By(
											residueIntegral,
											powerIntegral,
											setting.integersSubring,
											comm_ring.SubringMul.At(
												upperRing,
												integers,
												d.TermAs[Complex]("adic_map(E, W, u(snd(a(i))))"),
												d.TermAs[Complex]("monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, fst(a(i)))")),
											field.FieldRingDef.At(upper),
											module_record.RingMulDef,
											functions.ComposeApply),
									)
								}),
							),
							Case(
								"an integral element has integral coordinates",
								Derive(func(d *Argument) {
									y := d.FixAs[Complex]("y")
									yIntegral := d.Assume()
									c, expansion := d.ObtainAs[Fun[Nat, Fun[Nat, Complex]]](
										"expand y in digits with integral coefficients c",
										"∃c:(num → num → complex). "+
											"    (∀i j:num. "+
											"        i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ c(i, j) ∈ adic_ideal(F, P, 0)) ∧ "+
											"    y = adic_digit_series(F, E, P, W, u, π, c)",
										By(
											extension,
											prime,
											above,
											uniformizer,
											residueBasis,
											yIntegral,
											local_field_extension.AdicIntegralSpan.At(F, E, P, W, u, π, y)),
									)
									coefficients := d.Conjuncts(
										expansion,
										"the digit coefficients are integral",
										"the digit series is y")
									d.Show(
										"take the coefficients read along the numbering",
										Witness(d.TermAs[Fun[Nat, Complex]]("λi:num. c(snd(a(i)), fst(a(i)))")),
										SplitConj(
											Case(
												"they are integral",
												Derive(func(g *Argument) {
													i := g.FixAs[Nat]("i")
													below := g.Assume()
													g.Show(
														"the coefficient at the i-th digit pair is integral",
														BySets(
															below,
															numberingInto.At(i),
															coefficients[0].At(g.TermAs[Nat]("snd(a(i))"), g.TermAs[Nat]("fst(a(i))")),
															set_product.InCrossProjections.At(exponents, residues, g.TermAs[Prod[Nat, Nat]]("a(i)"))),
													)
												}),
											),
											Case(
												"the numbered series gives y",
												Derive(func(g *Argument) {
													residueIntegrality := g.Have(
														"every residue lift in the expansion is integral",
														"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
														By(residueBasis, local_field_extension.AdicResidueBasisDef.At(F, E, P, W, u)),
													)
													coefficientsIn := g.Have(
														"the digit coefficients lie in the completion at P",
														Statement{
															Binders: "∀i j:num.",
															Hypotheses: []string{
																"i < nf_rel_f(F, E, P, W)",
																"j < nf_rel_e(F, E, P, W)",
															},
															Conclusion: "c(i, j) ∈ adic_field(F, P).carrier",
														},
														BySets(coefficients[0], At(InAdicIdeal, F, P, g.TermAs[Nat]("0"))),
													)
													pairExpansion := g.Have(
														"the digit series is a sum over the digit pairs",
														"y = "+
															"module_sum(adic_field(E, W).add, "+
															"    adic_field(E, W).zero, "+
															"    «digitPairs», "+
															"    λp:prod(num, num). "+
															"        adic_field(E, W).mul(«lift»(c(snd(p), fst(p))), "+
															"            adic_field(E, W).mul(adic_map(E, W, u(snd(p))), "+
															"                monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, fst(p)))))",
														By(
															extension,
															prime,
															above,
															uniformizer,
															residueIntegrality,
															coefficientsIn,
															expansion,
															local_field_extension.AdicSeriesPairs.At(F, E, P, W, u, π, c)),
													)
													additive := g.Have(
														"the completion at W adds as a commutative monoid",
														"comm_monoid_on(adic_field(E, W).carrier, adic_field(E, W).add, adic_field(E, W).zero)",
														By(
															setting.upperField,
															field.RingOn.At(upper),
															comm_ring.AddMonoidOn.At(upperRing),
															field.FieldRingDef.At(upper),
															module_record.RingCarrierDef),
													)
													summandsIn := g.Have(
														"each summand of the numbered sum lies in the completion at W",
														Statement{
															Binders: "∀i:num.",
															Hypotheses: []string{
																"i ∈ {i:num | i < «ef»}",
															},
															Conclusion: "adic_field(E, W).mul(«lift»(c(snd(a(i)), fst(a(i)))), " +
																"    adic_field(E, W).mul(adic_map(E, W, u(snd(a(i)))), " +
																"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, fst(a(i))))) ∈ " +
																"adic_field(E, W).carrier",
														},
														Derive(func(l *Argument) {
															i := l.FixAs[Nat]("i")
															inRange := l.Assume()
															coefficient := l.TermAs[Complex]("c(snd(a(i)), fst(a(i)))")
															vectorValue := l.TermAs[Complex](
																"adic_field(E, W).mul(adic_map(E, W, u(snd(a(i)))), " +
																	"    monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, fst(a(i))))")
															coefficientIn := l.Have(
																"its coefficient lies in the completion at P",
																"c(snd(a(i)), fst(a(i))) ∈ adic_field(F, P).carrier",
																BySets(
																	inRange,
																	numberingInto.At(i),
																	coefficientsIn.At(l.TermAs[Nat]("snd(a(i))"), l.TermAs[Nat]("fst(a(i))")),
																	set_product.InCrossProjections.At(exponents, residues, l.TermAs[Prod[Nat, Nat]]("a(i)"))),
															)
															vectorIn := l.Have(
																"and its digit vector in the completion at W",
																"adic_field(E, W).mul(adic_map(E, W, u(snd(a(i)))), "+
																	"    monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, fst(a(i)))) ∈ "+
																	"adic_field(E, W).carrier",
																BySets(
																	inRange,
																	indexedBasis,
																	linear_independence.IndexedBasisInCarrier.At(scalars, regular, count, digitBasisVectors, i),
																	functions.ComposeApply,
																),
															)
															l.Show(
																"so does their product",
																By(
																	setting.upperField,
																	coefficientIn,
																	vectorIn,
																	extension,
																	prime,
																	above,
																	local_field_extension.AdicLiftIdeal.At(F, E, P, W, l.TermAs[Nat]("0"), coefficient),
																	field.RingOn.At(upper),
																	comm_ring.MulIn.At(upperRing, l.TermAs[Complex]("«lift»(c(snd(a(i)), fst(a(i))))"), vectorValue),
																	field.FieldRingDef.At(upper),
																	module_record.RingCarrierDef),
															)
														}),
													)
													g.Show(
														"reindex the sum over the digit pairs along the numbering",
														Simp(Fwd(functions.ComposeApply)),
														By(
															pairExpansion,
															numberingOnto,
															numberingInjective,
															summandsIn,
															num_segment.FiniteBelowStrict.At(count),
															finite_sum.ModuleSumImage.Read(additive).At(
																indices,
																numbering,
																g.TermAs[Fun[Prod[Nat, Nat], Complex]](
																	"λp:prod(num, num). "+
																		"    adic_field(E, W).mul(«lift»(c(snd(p), fst(p))), "+
																		"        adic_field(E, W).mul(adic_map(E, W, u(snd(p))), "+
																		"            monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, fst(p))))"))),
													)
												}),
											),
										),
									)
								}),
							),
						),
					)
				})
			integralNorm := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"W ∈ nf_fibre(F, E, P)",
					"x ∈ adic_ideal(E, W, 0)",
				},
				Conclusion: "«norm»(x) ∈ adic_ideal(F, P, 0)",
				Abbrev: Abbrev{
					{Name: "multiplication", Text: "module_basis_matrix(«scalars», " +
						"    «regular», " +
						"    n, " +
						"    b, " +
						"    adic_field(E, W).mul(x))"},
				},
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					x *Expr[Complex],
					extension, prime, above, xIntegral Fact,
				) {
					upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					upperRing := a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))")
					integerRing := a.TermAs[RingOps[Complex]]("«O»")
					scalars := a.TermAs[RingOps[Complex]]("«scalars»")
					regular := a.TermAs[ModuleOps[Complex, Complex]]("«regular»")
					base := a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")
					integers := a.TermAs[Set[Complex]]("adic_ideal(E, W, 0)")
					multiplyByX := a.TermAs[Fun[Complex, Complex]]("adic_field(E, W).mul(x)")
					setting := readNormSetting(a, F, E, P, W, extension, prime, above)
					n, b, integralBasis := a.Unpack2As[Nat, Fun[Nat, Complex]](
						GroupPremises(extension, prime, above, At(integralDigitBasis, F, E, P, W)))
					basis := a.Conjuncts(
						integralBasis,
						"b is an indexed basis over the image of the lift",
						"its vectors are integral",
						"an integral element has integral coordinates in it")
					multiplication := a.TermAs[Fun2[Nat, Nat, Complex]]("«multiplication»")
					vectorSpace := a.Have(
						"the completion at W is a vector space over the image of the lift",
						"module_on(«scalars», «regular»)",
						By(
							setting.upperField,
							setting.baseSubfield,
							setting.regularCarrier,
							field_extension.ExtensionModuleOn.At(
								upper, base, a.TermAs[Set[Complex]]("adic_field(E, W).carrier")),
							field.CarrierSubfield.At(upper),
							field.SubfieldSubset.At(upper, base),
							module_record.RestrictModuleCarrier.At(regular)),
					)
					matrixEntries := a.Have(
						"the matrix of multiplication by x in b has integral entries, and zero ones off the square",
						"∀i j:num. "+
							"    «multiplication»(i, j) ∈ adic_ideal(E, W, 0) ∧ "+
							"    (n ≤ i ∨ n ≤ j ⇒ «multiplication»(i, j) = adic_field(E, W).zero)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							j := c.FixAs[Nat]("j")
							c.Cases(c.TermAs[Bool]("i < n ∧ j < n"))
							c.When(
								"inside the square an entry is an integral coordinate of x·b(j)",
								func(d *Argument, inside Fact) {
									column := d.TermAs[Complex]("adic_field(E, W).mul(x, b(j))")
									columnIntegral := d.Have(
										"x·b(j) is integral",
										"adic_field(E, W).mul(x, b(j)) ∈ adic_ideal(E, W, 0)",
										By(
											xIntegral,
											inside,
											setting.integersSubring,
											basis[1].At(j),
											comm_ring.SubringMul.At(upperRing, integers, x, d.TermAs[Complex]("b(j)")),
											field.FieldRingDef.At(upper),
											module_record.RingMulDef),
									)
									_, columnExpansion := d.Obtain(
										"so it has integral coordinates c in b",
										"∃c:(num → complex). "+
											"    (∀k:num. k < n ⇒ c(k) ∈ adic_ideal(F, P, 0)) ∧ "+
											"    adic_field(E, W).mul(x, b(j)) = "+
											"    module_sum(adic_field(E, W).add, "+
											"        adic_field(E, W).zero, "+
											"        {i:num | i < n}, "+
											"        λk:num. adic_field(E, W).mul(«lift»(c(k)), b(k)))",
										By(columnIntegral, basis[2].At(column)),
									)
									coordinates := d.Conjuncts(
										columnExpansion,
										"the coordinates are integral",
										"they expand x·b(j)")
									liftedCoordinates := d.Have(
										"their lifts lie in the image of the lift",
										"∀k:num. k < n ⇒ «lift»(c(k)) ∈ «scalars».carrier",
										BySets(
											coordinates[0],
											At(InAdicIdeal, F, P, d.TermAs[Nat]("0")),
											module_record.RestrictRingDef.At(upperRing, base),
											module_record.RingCarrierDef,
											local_field_extension.AdicBaseDef.At(F, E, P, W)),
									)
									moduleExpansion := d.Have(
										"the expansion is a sum in the regular module",
										"adic_field(E, W).mul(x, b(j)) = "+
											"module_sum(«regular».add, "+
											"    «regular».zero, "+
											"    {i:num | i < n}, "+
											"    λk:num. «regular».smul(«lift»(c(k)), b(k)))",
										By(
											coordinates[1],
											module_record.RegularModuleDef.At(upperRing),
											field.FieldRingDef.At(upper),
											module_record.ModAddDef,
											module_record.ModZeroDef,
											module_record.ModSmulDef),
									)
									coordinate := d.Have(
										"coordinates in a basis are unique, so the i-th coordinate of x·b(j) is the lift of c(i)",
										"module_basis_coordinates(«scalars», "+
											"    «regular», "+
											"    image(b, {i:num | i < n}), "+
											"    adic_field(E, W).mul(x, b(j)), "+
											"    b(i)) = "+
											"«lift»(c(i))",
										By(
											vectorSpace,
											basis[0],
											liftedCoordinates,
											moduleExpansion,
											inside,
											module_dimension.IndexedBasisSumCoordinates.At(
												scalars,
												regular,
												n,
												b,
												d.TermAs[Fun[Nat, Complex]]("λk:num. «lift»(c(k))"))),
									)
									entry := d.Have(
										"which is the (i, j) entry of the matrix",
										"«multiplication»(i, j) = «lift»(c(i))",
										By(
											inside,
											coordinate,
											linear_determinant.ModuleBasisMatrixDef.At(scalars, regular, n, b, multiplyByX, i, j),
											set_image.SimpleImageGen.At(b, d.TermAs[Set[Nat]]("λk:num. k < n"))),
									)
									d.Show(
										"the lift of an integral coordinate is integral",
										ByArith(
											inside,
											extension,
											prime,
											above,
											coordinates[0].At(i),
											entry,
											local_field_extension.AdicLiftIntegers.At(F, E, P, W, d.TermAs[Complex]("c(i)"))),
									)
								})
							c.Otherwise(
								"off the square an entry is zero, which is integral",
								func(d *Argument, outside Fact) {
									d.Show(
										"the matrix vanishes off the square",
										By(
											outside,
											setting.integersSubring,
											linear_determinant.ModuleBasisMatrixDef.At(scalars, regular, n, b, multiplyByX, i, j),
											comm_ring.SubringZero.At(upperRing, integers),
											module_record.RestrictRingDef.At(upperRing, base),
											field.FieldRingDef.At(upper),
											module_record.RingZeroDef),
									)
								})
						}),
					)
					integralMatrix := a.Have(
						"so it is a matrix over the valuation ring at W",
						"matrix_over(«O», n, «multiplication»)",
						By(
							matrixEntries,
							setting.integerRing,
							matrix.MatrixOverEntries.At(integerRing, n, multiplication),
							module_record.RestrictRingDef.At(upperRing, integers),
							field.FieldRingDef.At(upper),
							module_record.RingCarrierDef,
							module_record.RingZeroDef),
					)
					determinantIntegral := a.Have(
						"and its determinant is integral",
						"determinant(«O», n, «multiplication») ∈ adic_ideal(E, W, 0)",
						By(
							setting.integerRing,
							integralMatrix,
							determinant.DeterminantInCarrier.At(integerRing, n, multiplication),
							module_record.RestrictRingDef.At(upperRing, integers),
							module_record.RingCarrierDef),
					)
					xIn := a.Have(
						"x lies in the completion at W",
						"x ∈ adic_field(E, W).carrier",
						By(xIntegral, At(InAdicIdeal, E, W, a.TermAs[Nat]("0"), x)),
					)
					determinantIsNorm := a.Have(
						"that determinant is the field norm of x, a determinant being unchanged by restricting the ring",
						"«fieldNorm»(x) = determinant(«O», n, «multiplication»)",
						By(
							setting.upperField,
							setting.baseSubfield,
							xIn,
							basis[0],
							field_norm.FieldNormFromBasis.At(upper, base, x, n, b),
							determinant.DeterminantRestrictRing.At(upperRing, base, n, multiplication),
							determinant.DeterminantRestrictRing.At(upperRing, integers, n, multiplication)),
					)
					normLift := a.Have(
						"the lift carries the local norm of x to that field norm",
						"«norm»(x) ∈ adic_field(F, P).carrier ∧ «lift»(«norm»(x)) = «fieldNorm»(x)",
						By(extension, prime, above, xIn, adicNormLifted.At(F, E, P, W, x)),
					)
					scaledNonnegative := a.Have(
						"the lift of the local norm, that determinant, is integral, "+
							"so the local norm is zero or e times its order is nonnegative",
						"«norm»(x) = adic_field(F, P).zero ∨ 0 ≤ nf_rel_e(F, E, P, W) * adic_order(F, P, «norm»(x))",
						By(
							extension,
							prime,
							above,
							normLift,
							determinantIsNorm,
							determinantIntegral,
							local_field_extension.AdicLiftIdeal.At(
								F, E, P, W, a.TermAs[Nat]("0"), a.TermAs[Complex]("«norm»(x)"))),
					)
					nonnegative := a.Have(
						"e being positive, the local norm is zero or of nonnegative order",
						"«norm»(x) = adic_field(F, P).zero ∨ 0 ≤ adic_order(F, P, «norm»(x))",
						ByArith(
							scaledNonnegative,
							extension,
							prime,
							above,
							local_field_extension.RelativeRamificationPositive.At(F, E, P, W),
							int_ring.LessEqCancelMulLeft.At(
								a.TermAs[Int]("int_of_num(nf_rel_e(F, E, P, W))"),
								a.TermAs[Int]("int_of_num(0)"),
								a.TermAs[Int]("adic_order(F, P, «norm»(x))"))),
					)
					a.Show(
						"so it lies in the valuation ring at P",
						By(
							nonnegative,
							normLift,
							At(InAdicIdeal, F, P, a.TermAs[Nat]("0"), a.TermAs[Complex]("«norm»(x)"))),
					)
				})
			normOfLift := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"W ∈ nf_fibre(F, E, P)",
					"x ∈ adic_field(F, P).carrier",
				},
				Conclusion: "«norm»(«lift»(x)) = monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, x, «ef»)",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					x *Expr[Complex],
					extension, prime, above, xIn Fact,
				) {
					lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
					upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					lowerRing := a.TermAs[RingOps[Complex]]("field_ring(adic_field(F, P))")
					upperRing := a.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))")
					lift := a.TermAs[Fun[Complex, Complex]]("«lift»")
					base := a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")
					count := a.TermAs[Nat]("«ef»")
					setting := readNormSetting(a, F, E, P, W, extension, prime, above)
					liftIn := a.Have(
						"the lift of x lies in the completion at W, in the image of the lift",
						"«lift»(x) ∈ adic_field(E, W).carrier ∧ «lift»(x) ∈ adic_base(F, E, P, W)",
						BySets(
							extension,
							prime,
							above,
							xIn,
							local_field_extension.AdicLiftIdeal.At(F, E, P, W, a.TermAs[Nat]("0"), x),
							local_field_extension.AdicBaseDef.At(F, E, P, W)),
					)
					normLift := a.Have(
						"the lift carries its local norm to its field norm",
						"«norm»(«lift»(x)) ∈ adic_field(F, P).carrier ∧ «lift»(«norm»(«lift»(x))) = «fieldNorm»(«lift»(x))",
						By(extension, prime, above, liftIn, adicNormLifted.At(F, E, P, W, a.TermAs[Complex]("«lift»(x)"))),
					)
					degree := a.Have(
						"the completion at W has degree ef over the image of the lift",
						"«degree» = «ef»",
						By(extension, prime, above, local_field_extension.CompletionDegree.At(F, E, P, W)),
					)
					liftsAgree := a.Have(
						"the field norm of the scalar lift(x) is its power to the degree ef, the lift of xᵉᶠ",
						"«lift»(«norm»(«lift»(x))) = "+
							"«lift»(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, x, «ef»))",
						By(
							normLift,
							setting.upperField,
							setting.baseSubfield,
							setting.baseFinite,
							setting.liftHom,
							liftIn,
							xIn,
							degree,
							field_norm.FieldNormScalar.At(upper, base, a.TermAs[Complex]("«lift»(x)")),
							ring_homomorphism.RingMapPower.At(lowerRing, upperRing, lift, count, x),
							field.FieldRingDef.At(lower),
							field.FieldRingDef.At(upper),
							module_record.RingCarrierDef),
					)
					a.Show(
						"the lift being one to one, the local norm is xᵉᶠ",
						By(
							liftsAgree,
							normLift,
							setting.lowerField,
							setting.liftInjective,
							xIn,
							field.RingOn.At(lower),
							comm_ring.RingOn.At(lowerRing),
							ring.PowIn.At(lowerRing, x, count),
							field.FieldRingDef.At(lower),
							module_record.RingCarrierDef,
							functions.InjectiveOnDef.At(a.TermAs[Set[Complex]]("adic_field(F, P).carrier"), lift)),
					)
				})
			normOfUnit := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"W ∈ nf_fibre(F, E, P)",
					"x ∈ adic_units(E, W)",
				},
				Conclusion: "«norm»(x) ∈ adic_units(F, P)",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					x *Expr[Complex],
					extension, prime, above, unit Fact,
				) {
					lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
					upper := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					upperUnits := a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(E, W))")
					lowerUnits := a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(F, P))")
					norm := a.TermAs[Fun[Complex, Complex]]("«norm»")
					inverse := a.TermAs[Complex]("adic_field(E, W).inv(x)")
					normX := a.TermAs[Complex]("«norm»(x)")
					normInverse := a.TermAs[Complex]("«norm»(adic_field(E, W).inv(x))")
					zero := a.TermAs[Nat]("0")
					setting := readNormSetting(a, F, E, P, W, extension, prime, above)
					parts := a.Conjuncts(
						a.Unfolded(unit, local_fields.AdicUnitsDef),
						"x is nonzero",
						"of order zero")
					xUnit, xOrder := parts[0], parts[1]
					normHom := a.Have(
						"the local norm is a homomorphism of the groups of nonzero elements",
						"group_homomorphism(field_units(adic_field(E, W)), field_units(adic_field(F, P)), «norm»)",
						By(extension, prime, above, AdicNormHomomorphism.At(F, E, P, W)),
					)
					inverseOrder := a.Have(
						"the inverse of x lies in the completion at W, of order zero",
						"adic_field(E, W).inv(x) ∈ adic_field(E, W).carrier ∧ "+
							"adic_order(E, W, adic_field(E, W).inv(x)) = 0",
						ByArith(
							setting.upperField,
							setting.upperOrder,
							xUnit,
							At(InFieldUnits, upper, x),
							xOrder,
							field.InvIn.At(upper, x),
							valuation_order.InverseOrder.At(upper, a.TermAs[Fun[Complex, Int]]("adic_order(E, W)"))),
					)
					integral := a.Have(
						"so x and its inverse are integral",
						"x ∈ adic_ideal(E, W, 0) ∧ adic_field(E, W).inv(x) ∈ adic_ideal(E, W, 0)",
						ByArith(
							xUnit,
							At(InFieldUnits, upper, x),
							xOrder,
							inverseOrder,
							At(InAdicIdeal, E, W, zero, x),
							At(InAdicIdeal, E, W, zero, inverse)),
					)
					inverseUnit := a.Have(
						"the inverse of x is nonzero",
						"adic_field(E, W).inv(x) ∈ field_units(adic_field(E, W)).carrier",
						By(
							setting.upperUnits,
							xUnit,
							group.InvIn.At(upperUnits, x),
							field.FieldUnitsDef.At(upper),
							group.GroupInvDef),
					)
					normsNonzero := a.Have(
						"the local norms of x and of its inverse are nonzero",
						"«norm»(x) ∈ field_units(adic_field(F, P)).carrier ∧ "+
							"«norm»(adic_field(E, W).inv(x)) ∈ field_units(adic_field(F, P)).carrier",
						By(
							xUnit,
							inverseUnit,
							normHom,
							group_homomorphism.MapIn.At(upperUnits, lowerUnits, norm, x),
							group_homomorphism.MapIn.At(upperUnits, lowerUnits, norm, inverse)),
					)
					normsNonnegative := a.Have(
						"and integral, so of nonnegative order",
						"0 ≤ adic_order(F, P, «norm»(x)) ∧ 0 ≤ adic_order(F, P, «norm»(adic_field(E, W).inv(x)))",
						By(
							normsNonzero,
							At(InFieldUnits, lower, normX),
							At(InFieldUnits, lower, normInverse),
							extension,
							prime,
							above,
							integral,
							At(integralNorm, F, E, P, W, x),
							At(integralNorm, F, E, P, W, inverse),
							At(InAdicIdeal, F, P, zero, normX),
							At(InAdicIdeal, F, P, zero, normInverse)),
					)
					normOfInverse := a.Have(
						"the local norm of the inverse is the inverse of the local norm",
						"«norm»(adic_field(E, W).inv(x)) = adic_field(F, P).inv(«norm»(x))",
						By(
							xUnit,
							normHom,
							group_homomorphism.MapInv.At(upperUnits, lowerUnits, norm, x),
							field.FieldUnitsDef.At(upper),
							field.FieldUnitsDef.At(lower),
							group.GroupInvDef),
					)
					orderZero := a.Have(
						"so the order of the local norm and its negative are nonnegative, and it is zero",
						"adic_order(F, P, «norm»(x)) = 0",
						ByArith(
							normsNonnegative,
							normOfInverse,
							setting.lowerField,
							setting.lowerOrder,
							normsNonzero,
							At(InFieldUnits, lower, normX),
							valuation_order.InverseOrder.At(lower, a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"))),
					)
					a.Show(
						"the local norm of x is a unit at P",
						BySets(normsNonzero, orderZero, local_fields.AdicUnitsDef.At(F, P)),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, W *Expr[Set[Complex]],
					x *Expr[Complex],
					extension, prime, above, xUnit Fact,
				) {
					a.Do(
						SplitConj(
							Case(
								"the local norm multiplies the order of x by the residue degree",
								Derive(func(d *Argument) {
									lower := d.TermAs[FieldOps[Complex]]("adic_field(F, P)")
									upper := d.TermAs[FieldOps[Complex]]("adic_field(E, W)")
									lowerRing := d.TermAs[RingOps[Complex]]("field_ring(adic_field(F, P))")
									upperRing := d.TermAs[RingOps[Complex]]("field_ring(adic_field(E, W))")
									lowerUnits := d.TermAs[group.GroupOps[Complex]]("field_units(adic_field(F, P))")
									upperUnits := d.TermAs[group.GroupOps[Complex]]("field_units(adic_field(E, W))")
									orderP := d.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
									orderW := d.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
									lift := d.TermAs[Fun[Complex, Complex]]("«lift»")
									norm := d.TermAs[Fun[Complex, Complex]]("«norm»")
									e := d.TermAs[Nat]("nf_rel_e(F, E, P, W)")
									power := d.TermAs[Complex]("«upperPower»")
									setting := readNormSetting(d, F, E, P, W, extension, prime, above)
									normHom := d.Have(
										"the local norm is a homomorphism of the groups of nonzero elements",
										"group_homomorphism(field_units(adic_field(E, W)), field_units(adic_field(F, P)), «norm»)",
										By(extension, prime, above, AdicNormHomomorphism.At(F, E, P, W)),
									)
									y, yOrder := d.ObtainAs[Complex](
										"choose a nonzero y at P of the order of x",
										"∃y:complex. y ∈ field_units(adic_field(F, P)).carrier ∧ adic_order(F, P, y) = adic_order(E, W, x)",
										By(
											extension,
											prime,
											number_field_places.NfExtensionDef.At(F, E),
											local_fields.AdicOrderOnto.At(F, P, d.TermAs[Int]("adic_order(E, W, x)"))),
									)
									liftY := d.TermAs[Complex]("«lift»(y)")
									inverseLiftY := d.TermAs[Complex]("adic_field(E, W).inv(«lift»(y))")
									q, qDef := d.LetAs[Complex](
										"q", "adic_field(E, W).mul(«upperPower», adic_field(E, W).inv(«lift»(y)))")
									nonzero := d.Have(
										"xᵉ, the lift of y, its inverse and q are nonzero",
										"«upperPower» ∈ field_units(adic_field(E, W)).carrier ∧ "+
											"«lift»(y) ∈ field_units(adic_field(E, W)).carrier ∧ "+
											"adic_field(E, W).inv(«lift»(y)) ∈ field_units(adic_field(E, W)).carrier ∧ "+
											"q ∈ field_units(adic_field(E, W)).carrier",
										Derive(func(b *Argument) {
											powerUnit := b.Have(
												"xᵉ is nonzero",
												"«upperPower» ∈ field_units(adic_field(E, W)).carrier",
												By(
													setting.upperUnits,
													xUnit,
													group.PowIn.At(upperUnits, x, e),
													field.FieldUnitsDef.At(upper),
													group.GroupMulDef,
													group.GroupOneDef),
											)
											liftUnit := b.Have(
												"the lift, a homomorphism of fields, keeps y nonzero",
												"«lift»(y) ∈ field_units(adic_field(E, W)).carrier",
												By(
													setting.lowerField,
													setting.upperField,
													setting.liftHom,
													yOrder,
													ring_homomorphism.FieldHomomorphismUnits.At(lower, upper, lift),
													group_homomorphism.MapIn.At(lowerUnits, upperUnits, lift, y)),
											)
											inverseUnit := b.Have(
												"and so is its inverse",
												"adic_field(E, W).inv(«lift»(y)) ∈ field_units(adic_field(E, W)).carrier",
												By(
													setting.upperUnits,
													liftUnit,
													group.InvIn.At(upperUnits, liftY),
													field.FieldUnitsDef.At(upper),
													group.GroupInvDef),
											)
											b.Show(
												"so is q, their product",
												By(
													qDef,
													setting.upperUnits,
													powerUnit,
													liftUnit,
													inverseUnit,
													group.MulIn.At(upperUnits, power, inverseLiftY),
													field.FieldUnitsDef.At(upper),
													group.GroupMulDef),
											)
										}),
									)
									qUnit := d.Have(
										"q is a unit at W: its order is e·ord x − e·ord y = 0",
										"q ∈ adic_units(E, W)",
										Derive(func(b *Argument) {
											powerOrder := b.Have(
												"xᵉ has order e·ord x",
												"adic_order(E, W, «upperPower») = nf_rel_e(F, E, P, W) * adic_order(E, W, x)",
												By(
													setting.upperField,
													setting.upperOrder,
													xUnit,
													At(InFieldUnits, upper, x),
													valuation_order.PowerOrder.At(upper, orderW, x, e)),
											)
											liftOrder := b.Have(
												"the lift of y has order e·ord y, which is e·ord x",
												"adic_order(E, W, «lift»(y)) = nf_rel_e(F, E, P, W) * adic_order(E, W, x)",
												By(extension, prime, above, yOrder, local_field_extension.AdicLiftChosen.At(F, E, P, W)),
											)
											inverseOrder := b.Have(
												"and its inverse the negative order",
												"adic_order(E, W, adic_field(E, W).inv(«lift»(y))) = -adic_order(E, W, «lift»(y))",
												By(
													setting.upperField,
													setting.upperOrder,
													nonzero,
													At(InFieldUnits, upper, liftY),
													valuation_order.InverseOrder.At(upper, orderW)),
											)
											quotientOrder := b.Have(
												"the order of q is the sum of the two orders",
												"adic_order(E, W, q) = "+
													"adic_order(E, W, «upperPower») + adic_order(E, W, adic_field(E, W).inv(«lift»(y)))",
												By(
													qDef,
													setting.upperOrder,
													nonzero,
													At(InFieldUnits, upper, power),
													At(InFieldUnits, upper, inverseLiftY),
													valuation_order.ValuationOrderDef.At(upperRing, orderW),
													field.FieldRingDef.At(upper),
													module_record.RingCarrierDef,
													module_record.RingZeroDef),
											)
											orderZero := b.Have(
												"which is zero",
												"adic_order(E, W, q) = 0",
												ByArith(powerOrder, liftOrder, inverseOrder, quotientOrder),
											)
											b.Show(
												"so q is a unit",
												BySets(nonzero, orderZero, local_fields.AdicUnitsDef.At(E, W)),
											)
										}),
									)
									normPower := d.Have(
										"taking local norms, N(x)ᵉ = N(q)·N(lift(y)) = N(q)·yᵉᶠ",
										"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, «norm»(x), nf_rel_e(F, E, P, W)) = "+
											"adic_field(F, P).mul(«norm»(q), monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, y, «ef»))",
										Derive(func(b *Argument) {
											factorization := b.Have(
												"xᵉ is q times the lift of y",
												"adic_field(E, W).mul(q, «lift»(y)) = «upperPower»",
												By(
													qDef,
													setting.upperUnits,
													nonzero,
													group.MulInvCancelRightOn.At(upperUnits, inverseLiftY, power),
													group.InvInvOn.At(upperUnits, liftY),
													field.FieldUnitsDef.At(upper),
													group.GroupMulDef),
											)
											normOfPower := b.Have(
												"the local norm of xᵉ is N(x)ᵉ",
												"«norm»(«upperPower») = "+
													"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, «norm»(x), nf_rel_e(F, E, P, W))",
												By(
													xUnit,
													normHom,
													group_homomorphism.MapPow.At(upperUnits, lowerUnits, norm, x, e),
													field.FieldUnitsDef.At(upper),
													field.FieldUnitsDef.At(lower),
													group.GroupMulDef),
											)
											normOfProduct := b.Have(
												"the local norm of q times the lift of y is N(q)·N(lift(y))",
												"«norm»(adic_field(E, W).mul(q, «lift»(y))) = adic_field(F, P).mul(«norm»(q), «norm»(«lift»(y)))",
												By(
													nonzero,
													normHom,
													group_homomorphism.MapMul.At(upperUnits, lowerUnits, norm, q, liftY),
													field.FieldUnitsDef.At(upper),
													field.FieldUnitsDef.At(lower),
													group.GroupMulDef),
											)
											b.Show(
												"and the local norm of the lift of y is yᵉᶠ",
												By(
													factorization,
													normOfPower,
													normOfProduct,
													extension,
													prime,
													above,
													yOrder,
													At(InFieldUnits, lower, y),
													At(normOfLift, F, E, P, W, y)),
											)
										}),
									)
									orders := d.Have(
										"comparing orders, e·ord N(x) = 0 + ef·ord y = e·(f·ord x)",
										"nf_rel_e(F, E, P, W) * adic_order(F, P, «norm»(x)) = "+
											"nf_rel_e(F, E, P, W) * (nf_rel_f(F, E, P, W) * adic_order(E, W, x))",
										Derive(func(b *Argument) {
											normX := b.TermAs[Complex]("«norm»(x)")
											normQ := b.TermAs[Complex]("«norm»(q)")
											yPower := b.TermAs[Complex](
												"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, y, «ef»)")
											count := b.TermAs[Nat]("«ef»")
											factorsNonzero := b.Have(
												"N(x), N(q) and yᵉᶠ are nonzero, and N(q) is a unit at P",
												"«norm»(x) ∈ field_units(adic_field(F, P)).carrier ∧ "+
													"«norm»(q) ∈ adic_units(F, P) ∧ "+
													"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, y, «ef») ∈ "+
													"field_units(adic_field(F, P)).carrier",
												By(
													xUnit,
													normHom,
													group_homomorphism.MapIn.At(upperUnits, lowerUnits, norm, x),
													extension,
													prime,
													above,
													qUnit,
													At(normOfUnit, F, E, P, W, q),
													setting.lowerUnits,
													yOrder,
													group.PowIn.At(lowerUnits, y, count),
													field.FieldUnitsDef.At(lower),
													group.GroupMulDef,
													group.GroupOneDef),
											)
											quotientNormOrder := b.Have(
												"N(q), a unit, is nonzero of order zero",
												"«norm»(q) ∈ field_units(adic_field(F, P)).carrier ∧ adic_order(F, P, «norm»(q)) = 0",
												BySets(factorsNonzero, local_fields.AdicUnitsDef.At(F, P)),
											)
											leftOrder := b.Have(
												"N(x)ᵉ has order e·ord N(x)",
												"adic_order(F, "+
													"    P, "+
													"    monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, «norm»(x), nf_rel_e(F, E, P, W))) = "+
													"nf_rel_e(F, E, P, W) * adic_order(F, P, «norm»(x))",
												By(
													setting.lowerField,
													setting.lowerOrder,
													factorsNonzero,
													At(InFieldUnits, lower, normX),
													valuation_order.PowerOrder.At(lower, orderP, normX, e)),
											)
											rightOrder := b.Have(
												"N(q)·yᵉᶠ has order ord N(q) + ef·ord y, where ord y = ord x",
												"adic_order(F, "+
													"    P, "+
													"    adic_field(F, P).mul(«norm»(q), "+
													"        monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, y, «ef»))) = "+
													"adic_order(F, P, «norm»(q)) + «ef» * adic_order(E, W, x)",
												By(
													setting.lowerField,
													setting.lowerOrder,
													factorsNonzero,
													quotientNormOrder,
													yOrder,
													At(InFieldUnits, lower, normQ),
													At(InFieldUnits, lower, yPower),
													At(InFieldUnits, lower, y),
													valuation_order.ValuationOrderDef.At(lowerRing, orderP),
													valuation_order.PowerOrder.At(lower, orderP, y, count),
													field.FieldRingDef.At(lower),
													module_record.RingCarrierDef,
													module_record.RingZeroDef),
											)
											b.Show(
												"so e·ord N(x) = ef·ord x",
												ByArith(
													normPower,
													leftOrder,
													rightOrder,
													quotientNormOrder,
													int_embed.OfNumMul.At(e, b.TermAs[Nat]("nf_rel_f(F, E, P, W)"))),
											)
										}),
									)
									d.Show(
										"cancel the positive ramification index e",
										ByArith(
											orders,
											extension,
											prime,
											above,
											local_field_extension.RelativeRamificationPositive.At(F, E, P, W),
											int_ring.MulLeftCancel.At(
												d.TermAs[Int]("int_of_num(nf_rel_e(F, E, P, W))"),
												d.TermAs[Int]("adic_order(F, P, «norm»(x))"),
												d.TermAs[Int]("nf_rel_f(F, E, P, W) * adic_order(E, W, x)"))),
									)
								}),
							),
							Case(
								"the local norm sends units to units",
								Derive(func(d *Argument) {
									unit := d.Assume()
									d.Show(
										"the local norm of a unit is a unit",
										By(extension, prime, above, unit, At(normOfUnit, F, E, P, W, x)),
									)
								}),
							),
						),
					)
				})
		}),
})}
