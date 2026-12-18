// idele_norm.go — the idèle norm along an extension of number fields: its
// coordinates at the finite primes and at the embeddings, why it keeps the
// restricted product and the multiplication, its value on a diagonal idèle,
// and its composition in a tower, collected with the product formula in
// IdeleNormQuotient.

package idele_class

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// IdeleNormQuotient — for number fields F ⊆ E ⊆ L, the idèle norm from E to F
// is a homomorphism of the idèle groups, takes the diagonal idèle of a nonzero
// a in E to the diagonal idèle of the field norm of a, and composes along the
// tower; and every nonzero a in F satisfies the product formula: the product of
// |u(a)| over the embeddings u of F times the product of N(P)^(−ord_P(a)) over
// the primes P of the support of a is one. Each identity of idèles is checked
// one coordinate at a time, at a finite prime through the local norms above it
// and at an embedding through the product over its extensions.
var IdeleNormQuotient = ideleNormQuotientThm{family.Add(registry.ProofEntry{
	Name: "IdeleNormQuotient",
	Key:  "prop_34046c9b7a12849b",
	Reading: "The idèle norm is a group homomorphism, sends diagonal idèles to the " +
		"diagonal idèles of field norms and composes in towers. Every nonzero element of the " +
		"base field satisfies the multiplicative product formula: the product of its absolute " +
		"values at the embeddings and of its normalized absolute values at the primes is one.",
	Build: family.Sections(Statement{
		Binders: "∀F E L:field_ops(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_extension(E, L)",
		},
		Conclusion: "group_homomorphism(idele_group(E), idele_group(F), idele_norm(F, E)) ∧ " +
			"(∀a:complex. " +
			"    a ∈ field_units(E).carrier ⇒ " +
			"    idele_norm(F, E, idele_diagonal(E, a)) = " +
			"    idele_diagonal(F, field_norm(field_ring(E), F.carrier, a))) ∧ " +
			"(∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"    x ∈ idele_carrier(L) ⇒ idele_norm(F, L, x) = idele_norm(F, E, idele_norm(E, L, x))) ∧ " +
			"(∀a:complex. " +
			"    a ∈ field_units(F).carrier ⇒ " +
			"    real_product(nf_embeddings(F), λu:(complex → complex). |u(a)|) * " +
			"    real_product(nf_support(F, a), " +
			"        λP:set(complex). real_zpow(&number_ideal_norm(field_ring(F), P), -nf_order(F, P, a))) = " +
			"    &1)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		finiteReadout := ideleFiniteNormReadout(ctx)
		archReadout := ideleArchNormReadout(ctx)
		finitelyManyExtensions := ideleFinitelyManyExtensions(ctx)
		localFactors := ideleLocalNormFactors(ctx)

		finiteCoordinate := ideleNormFiniteCoordinate(ctx, finiteReadout, localFactors)
		almostAllUnits := ideleNormAlmostAllUnits(ctx, finiteCoordinate)
		conjugateFibre := ideleConjugateFibre(ctx)
		archCoordinate := ideleNormArchCoordinate(ctx, finitelyManyExtensions, archReadout, conjugateFibre)
		normIn := ideleNormIn(ctx, finiteCoordinate, almostAllUnits, archCoordinate)
		finiteMul := ideleFiniteNormMul(ctx, finiteReadout, localFactors)
		archMul := ideleArchNormMul(ctx, finitelyManyExtensions, archReadout)

		diagonalFinite := ideleDiagonalFiniteNorm(ctx)
		archFibreSeparable := ideleArchFibreSeparable(ctx)
		archScalarNorm := ideleArchScalarNorm(ctx, archFibreSeparable, finitelyManyExtensions)
		diagonalArch := ideleDiagonalArchNorm(ctx, archScalarNorm)

		finiteTower := ideleFiniteNormTower(ctx, finiteReadout, localFactors)
		archTower := ideleArchNormTower(ctx, finitelyManyExtensions, archReadout)
		return ctx.Theorem(headline, func(
			b *Argument, F, E, L *Expr[FieldOps[Complex]], lower, upper Fact,
		) {
			hosts := b.Have(
				"F and E are number fields",
				"nf_host(F) ∧ nf_host(E)",
				By(lower, number_field_places.NfExtensionDef.At(F, E)))
			b.Do(SplitConjAll(
				Case(
					"the idèle norm is a group homomorphism",
					Derive(func(c *Argument) {
						ideleE := c.TermAs[group.GroupOps[idele]]("idele_group(E)")
						ideleF := c.TermAs[group.GroupOps[idele]]("idele_group(F)")
						norm := c.TermAs[Fun[idele, idele]]("idele_norm(F, E)")
						groups := c.Have(
							"both restricted products are groups",
							"group_on(idele_group(E)) ∧ group_on(idele_group(F))",
							By(
								hosts,
								IdeleGroupAbelian.At(E),
								IdeleGroupAbelian.At(F),
								abelian_group.GroupOn.At(ideleE),
								abelian_group.GroupOn.At(ideleF)))
						carriers := c.Have(
							"the carriers of the groups are the restricted products",
							"idele_group(E).carrier = idele_carrier(E) ∧ idele_group(F).carrier = idele_carrier(F)",
							By(IdeleGroupDef.At(E), IdeleGroupDef.At(F), group.GroupCarrierDef))
						maps := c.Have(
							"the norm takes the source group into the target group",
							Statement{
								Binders: "∀x:prod(set(complex) → complex, (complex → complex) → complex).",
								Hypotheses: []string{
									"x ∈ idele_group(E).carrier",
								},
								Conclusion: "idele_norm(F, E, x) ∈ idele_group(F).carrier",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[idele]("x")
								inE := d.Assume()
								d.Show(
									"the restricted-product conditions hold for the norm",
									By(lower, inE, carriers, At(normIn, F, E, x)))
							}))
						multiplies := c.Have(
							"the norm preserves multiplication",
							Statement{
								Binders: "∀x y:prod(set(complex) → complex, (complex → complex) → complex).",
								Hypotheses: []string{
									"x ∈ idele_group(E).carrier",
									"y ∈ idele_group(E).carrier",
								},
								Conclusion: "idele_norm(F, E, idele_group(E).mul(x, y)) = " +
									"idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y))",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[idele]("x")
								y := d.FixAs[idele]("y")
								members := d.Assume()
								product := d.TermAs[idele]("idele_group(E).mul(x, y)")
								normX := d.TermAs[idele]("idele_norm(F, E, x)")
								normY := d.TermAs[idele]("idele_norm(F, E, y)")
								closed := d.Have(
									"both sides are idèles of F",
									"idele_norm(F, E, idele_group(E).mul(x, y)) ∈ idele_carrier(F) ∧ "+
										"idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y)) ∈ idele_carrier(F)",
									By(
										groups,
										carriers,
										members,
										maps.At(product),
										maps.At(x),
										maps.At(y),
										group.MulIn.At(ideleE, x, y),
										group.MulIn.At(ideleF, normX, normY)))
								finite := d.Have(
									"the finite coordinates multiply",
									Statement{
										Binders:    "∀P:set(complex).",
										Hypotheses: []string{"nf_prime(F, P)"},
										Conclusion: "fst(idele_norm(F, E, idele_group(E).mul(x, y)), P) = " +
											"fst(idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y)), P)",
									},
									Derive(func(e *Argument) {
										P := e.FixAs[Set[Complex]]("P")
										prime := e.Assume()
										e.Show(
											"use the finite-coordinate product law",
											By(lower, members, carriers, prime, At(finiteMul, F, E, x, y, P)))
									}))
								arch := d.Have(
									"the archimedean coordinates multiply",
									Statement{
										Binders:    "∀u:(complex → complex).",
										Hypotheses: []string{"u ∈ nf_embeddings(F)"},
										Conclusion: "snd(idele_norm(F, E, idele_group(E).mul(x, y)), u) = " +
											"snd(idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y)), u)",
									},
									Derive(func(e *Argument) {
										u := e.FixAs[Fun[Complex, Complex]]("u")
										embedding := e.Assume()
										e.Show(
											"use the archimedean product law",
											By(lower, embedding, At(archMul, F, E, x, y, u)))
									}))
								d.Show(
									"the product agrees at every place",
									By(
										closed,
										finite,
										arch,
										ideleCoordinateEquality.At(
											F,
											d.TermAs[idele]("idele_norm(F, E, idele_group(E).mul(x, y))"),
											d.TermAs[idele]("idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y))"))))
							}))
						c.Show(
							"the norm maps carriers and preserves their products",
							By(groups, maps, multiplies, group_homomorphism.GroupHomomorphism.At(ideleE, ideleF, norm)))
					})),
				Case(
					"the norm sends diagonal idèles to the diagonal scalar norm",
					Derive(func(c *Argument) {
						a := c.FixAs[Complex]("a")
						unit := c.Assume()
						diagonal := c.TermAs[idele]("idele_diagonal(E, a)")
						norm := c.TermAs[Complex]("field_norm(field_ring(E), F.carrier, a)")
						member := c.Have(
							"a belongs to E",
							"a ∈ E.carrier",
							By(unit, local_field_extension.InFieldUnits.At(E, a)))
						members := c.Have(
							"both sides are idèles of F",
							"idele_norm(F, E, idele_diagonal(E, a)) ∈ idele_carrier(F) ∧ "+
								"idele_diagonal(F, field_norm(field_ring(E), F.carrier, a)) ∈ idele_carrier(F)",
							By(
								lower,
								hosts,
								unit,
								fieldNormUnit.At(F, E, a),
								IdeleDiagonalIn.At(E, a),
								IdeleDiagonalIn.At(F, norm),
								At(normIn, F, E, diagonal)))
						finite := c.Have(
							"the diagonal norms agree in the finite coordinates",
							Statement{
								Binders:    "∀P:set(complex).",
								Hypotheses: []string{"nf_prime(F, P)"},
								Conclusion: "fst(idele_norm(F, E, idele_diagonal(E, a)), P) = " +
									"fst(idele_diagonal(F, field_norm(field_ring(E), F.carrier, a)), P)",
							},
							Derive(func(d *Argument) {
								P := d.FixAs[Set[Complex]]("P")
								prime := d.Assume()
								d.Show(
									"use the decomposition of the scalar norm",
									By(lower, prime, member, At(diagonalFinite, F, E, P, a)))
							}))
						arch := c.Have(
							"the diagonal norms agree in the archimedean coordinates",
							Statement{
								Binders:    "∀u:(complex → complex).",
								Hypotheses: []string{"u ∈ nf_embeddings(F)"},
								Conclusion: "snd(idele_norm(F, E, idele_diagonal(E, a)), u) = " +
									"snd(idele_diagonal(F, field_norm(field_ring(E), F.carrier, a)), u)",
							},
							Derive(func(d *Argument) {
								u := d.FixAs[Fun[Complex, Complex]]("u")
								embedding := d.Assume()
								d.Show(
									"use the archimedean formula for the scalar norm",
									By(lower, embedding, member, At(diagonalArch, F, E, u, a)))
							}))
						c.Show(
							"the two idèles agree at every place",
							By(
								members,
								finite,
								arch,
								ideleCoordinateEquality.At(
									F,
									c.TermAs[idele]("idele_norm(F, E, idele_diagonal(E, a))"),
									c.TermAs[idele]("idele_diagonal(F, field_norm(field_ring(E), F.carrier, a))"))))
					})),
				Case(
					"the idèle norm composes in a tower",
					Derive(func(c *Argument) {
						x := c.FixAs[idele]("x")
						inL := c.Assume()
						middle := c.TermAs[idele]("idele_norm(E, L, x)")
						members := c.Have(
							"both tower norms are idèles of F",
							"idele_norm(F, L, x) ∈ idele_carrier(F) ∧ idele_norm(F, E, idele_norm(E, L, x)) ∈ idele_carrier(F)",
							By(
								lower,
								upper,
								inL,
								extensionTransitive.At(F, E, L),
								At(normIn, F, L, x),
								At(normIn, E, L, x),
								At(normIn, F, E, middle)))
						finite := c.Have(
							"the two tower norms agree in the finite coordinates",
							Statement{
								Binders:    "∀P:set(complex).",
								Hypotheses: []string{"nf_prime(F, P)"},
								Conclusion: "fst(idele_norm(F, L, x), P) = fst(idele_norm(F, E, idele_norm(E, L, x)), P)",
							},
							Derive(func(d *Argument) {
								P := d.FixAs[Set[Complex]]("P")
								prime := d.Assume()
								d.Show(
									"partition the finite primes by contraction",
									By(lower, upper, inL, prime, At(finiteTower, F, E, L, x, P)))
							}))
						arch := c.Have(
							"the two tower norms agree in the archimedean coordinates",
							Statement{
								Binders:    "∀u:(complex → complex).",
								Hypotheses: []string{"u ∈ nf_embeddings(F)"},
								Conclusion: "snd(idele_norm(F, L, x), u) = snd(idele_norm(F, E, idele_norm(E, L, x)), u)",
							},
							Derive(func(d *Argument) {
								u := d.FixAs[Fun[Complex, Complex]]("u")
								embedding := d.Assume()
								d.Show(
									"partition the embeddings by restriction",
									By(lower, upper, embedding, At(archTower, F, E, L, x, u)))
							}))
						c.Show(
							"the tower identity holds at every place",
							By(
								members,
								finite,
								arch,
								ideleCoordinateEquality.At(
									F,
									c.TermAs[idele]("idele_norm(F, L, x)"),
									c.TermAs[idele]("idele_norm(F, E, idele_norm(E, L, x))"))))
					})),
				Case(
					"a nonzero element of F satisfies the product formula",
					Derive(func(c *Argument) {
						a := c.FixAs[Complex]("a")
						unit := c.Assume()
						c.Show(
							"apply the global product formula to the scalar",
							By(hosts, unit, multiplicativeProductFormula.At(F, a)))
					}))))
		})
	}),
})}

func ideleFiniteNormReadout(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"∀P:set(complex).",
		Hypotheses: []string{"nf_prime(F, P)"},
		Conclusion: "fst(idele_norm(F, E, x), P) = " +
			"module_sum(adic_field(F, P).mul, " +
			"    adic_field(F, P).one, " +
			"    nf_fibre(F, E, P), " +
			"    λW:set(complex). adic_norm(F, E, P, W, fst(x, W)))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		x *Expr[idele],
		P *Expr[Set[Complex]],
		prime Fact,
	) {
		a.Show(
			"the finite coordinate is the product over primes above P",
			Simp(Fwd(IdeleNormDef), Fwd(pairs.Fst)),
			By(prime))
	})
}

func ideleArchNormReadout(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"∀u:(complex → complex).",
		Hypotheses: []string{"u ∈ nf_embeddings(F)"},
		Conclusion: "snd(idele_norm(F, E, x), u) = " +
			"product( " +
			"    {w:complex → complex | w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))}, " +
			"    snd(x))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		x *Expr[idele],
		u *Arrow[Complex, Complex],
		embedding Fact,
	) {
		a.Show(
			"the archimedean coordinate is the product over the extensions of u",
			Simp(Fwd(IdeleNormDef), Fwd(pairs.Snd)),
			By(embedding))
	})
}

func ideleFinitelyManyExtensions(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀F E:field_ops(complex). ∀u:(complex → complex).",
		Hypotheses: []string{"nf_host(E)"},
		Conclusion: "finite(«archFibre»)",
		Abbrev: Abbrev{{Name: "archFibre", Text: "{w:complex → complex | " +
			"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))}"}},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex], host Fact) {
		finitelyManyEmbeddings := a.Have(
			"the number field E has finitely many embeddings",
			"finite(nf_embeddings(E))",
			By(host, number_field_places.EmbeddingCount.At(E)))
		subset := a.Have(
			"the fibre is a subset of the embeddings of E",
			"«archFibre» ⊆ nf_embeddings(E)",
			BySets())
		a.Show(
			"u has finitely many extensions to E",
			By(
				finitelyManyEmbeddings,
				subset,
				finite_set.FiniteSubset.At(
					a.TermAs[Set[Fun[Complex, Complex]]]("«archFibre»"),
					a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(E)"))))
	})
}

func ideleLocalNormFactors(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ idele_carrier(E)",
		},
		Conclusion: "nf_prime(E, W) ∧ " +
			"fst(x, W) ∈ field_units(adic_field(E, W)).carrier ∧ " +
			"adic_norm(F, E, P, W, fst(x, W)) ∈ field_units(adic_field(F, P)).carrier",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P, W *Expr[Set[Complex]],
		x *Expr[idele], extension, prime, above, inCarrier Fact,
	) {
		upperPrime := a.Have(
			"W is a finite prime of E",
			"nf_prime(E, W)",
			By(extension, prime, above, number_field_places.PrimeAboveContraction.At(F, E, P, W)))
		component := a.Have(
			"the idèle supplies a nonzero local element",
			"fst(x, W) ∈ field_units(adic_field(E, W)).carrier",
			BySets(inCarrier, upperPrime, IdeleCarrierDef.At(E)))
		upper := a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(E, W))")
		lower := a.TermAs[group.GroupOps[Complex]]("field_units(adic_field(F, P))")
		norm := a.TermAs[Fun[Complex, Complex]]("adic_norm(F, E, P, W)")
		hom := a.Have(
			"the local norm is a homomorphism on the nonzero elements",
			"group_homomorphism(field_units(adic_field(E, W)), "+
				"    field_units(adic_field(F, P)), "+
				"    adic_norm(F, E, P, W))",
			By(extension, prime, above, local_field_extension.AdicNormHomomorphism.At(F, E, P, W)))
		a.Show(
			"the norm of the component is again nonzero",
			By(
				upperPrime,
				component,
				hom,
				group_homomorphism.MapIn.At(
					upper, lower, norm, a.TermAs[Complex]("fst(x, W)"))))
	})
}

func ideleNormFiniteCoordinate(
	ctx *Script,
	finiteReadout, localFactors *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex).",
		Hypotheses: []string{"nf_extension(F, E)", "nf_prime(F, P)", "x ∈ idele_carrier(E)"},
		Conclusion: "«normAtPrime» ∈ field_units(adic_field(F, P)).carrier ∧ " +
			"(«allUpperUnits» ⇒ «normAtPrime» ∈ adic_units(F, P))",
		Abbrev: Abbrev{
			{Name: "normAtPrime", Text: "fst(idele_norm(F, E, x), P)"},
			{Name: "normFactors", Text: "λW:set(complex). adic_norm(F, E, P, W, fst(x, W))"},
			{Name: "allUpperUnits", Text: "∀W:set(complex). " +
				"    W ∈ nf_fibre(F, E, P) ⇒ fst(x, W) ∈ adic_units(E, W)"},
		},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], x *Expr[idele],
		extension, prime, inCarrier Fact,
	) {
		hosts := a.Have(
			"the endpoints are number fields",
			"nf_host(F) ∧ nf_host(E)",
			By(extension, number_field_places.NfExtensionDef.At(F, E)))
		finitelyManyAbove := a.Have(
			"there are finitely many primes over P",
			"finite(nf_fibre(F, E, P))",
			By(extension, prime, number_field_places.RelativeDegreeSum.At(F, E, P)))
		monoids := a.Have(
			"both local carriers are closed under products with the same identity",
			"comm_monoid_on(field_units(adic_field(F, P)).carrier, "+
				"    adic_field(F, P).mul, "+
				"    adic_field(F, P).one) ∧ "+
				"comm_monoid_on(adic_units(F, P), adic_field(F, P).mul, adic_field(F, P).one)",
			By(hosts, prime, adicUnitsSubgroup.At(F, P)))
		mul := a.TermAs[Op[Complex]]("adic_field(F, P).mul")
		one := a.TermAs[Complex]("adic_field(F, P).one")
		fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
		factors := a.TermAs[Fun[Set[Complex], Complex]]("«normFactors»")
		readout := At(finiteReadout, F, E, x, P)
		local := a.Have(
			"each prime above P carries a nonzero component with a nonzero local norm",
			Statement{
				Binders:    "∀W:set(complex).",
				Hypotheses: []string{"W ∈ nf_fibre(F, E, P)"},
				Conclusion: "nf_prime(E, W) ∧ " +
					"fst(x, W) ∈ field_units(adic_field(E, W)).carrier ∧ " +
					"«normFactors»(W) ∈ field_units(adic_field(F, P)).carrier",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[Complex]]("W")
				above := b.Assume()
				b.Show(
					"the local norm sends the nonzero component to a nonzero element",
					By(extension, prime, above, inCarrier, At(localFactors, F, E, P, W, x)))
			}))
		nonzeroProduct := a.Have(
			"the product belongs to the multiplicative group at P",
			"«normAtPrime» ∈ field_units(adic_field(F, P)).carrier",
			By(
				prime,
				readout,
				finitelyManyAbove,
				monoids,
				local,
				finite_sum.ModuleSumIn.At(
					a.TermAs[Set[Complex]]("field_units(adic_field(F, P)).carrier"), mul, one, fibre, factors)))
		a.Do(SplitConj(
			Case(
				"the finite component is nonzero",
				By(nonzeroProduct)),
			Case(
				"when all components above P are local units, their product of norms is a local unit",
				Derive(func(b *Argument) {
					units := b.Assume()
					normUnits := b.Have(
						"each local norm preserves the order-zero units",
						"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ «normFactors»(W) ∈ adic_units(F, P)",
						Derive(func(c *Argument) {
							W := c.FixAs[Set[Complex]]("W")
							above := c.Assume()
							c.Show(
								"an order-zero component has an order-zero norm",
								By(
									extension,
									prime,
									above,
									local.At(W),
									units.At(W),
									local_field_extension.LocalNormOrder.At(F, E, P, W, c.TermAs[Complex]("fst(x, W)"))))
						}))
					b.Show(
						"the product lies in the local unit monoid",
						By(
							prime,
							readout,
							finitelyManyAbove,
							monoids,
							normUnits,
							finite_sum.ModuleSumIn.At(
								b.TermAs[Set[Complex]]("adic_units(F, P)"), mul, one, fibre, factors)))
				}))))
	})
}

func ideleNormAlmostAllUnits(ctx *Script, finiteCoordinate *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex).",
		Hypotheses: []string{"nf_extension(F, E)", "x ∈ idele_carrier(E)"},
		Conclusion: "finite(«exceptionsBelow»)",
		Abbrev: Abbrev{
			{Name: "exceptionsAbove", Text: "{W:set(complex) | nf_prime(E, W) ∧ fst(x, W) ∉ adic_units(E, W)}"},
			{Name: "exceptionsBelow", Text: "{P:set(complex) | " +
				"    nf_prime(F, P) ∧ fst(idele_norm(F, E, x), P) ∉ adic_units(F, P)}"},
			{Name: "contraction", Text: "λW:set(complex). nf_integers(F).carrier ∩ W"},
			{Name: "contractedExceptions", Text: "image(«contraction», «exceptionsAbove»)"},
		},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], x *Expr[idele], extension, inCarrier Fact) {
		finitelyManyExceptions := a.Have(
			"the idèle has finitely many non-unit primes",
			"finite(«exceptionsAbove»)",
			BySets(inCarrier, IdeleCarrierDef.At(E)))
		finitelyManyContracted := a.Have(
			"the exceptional primes contract to finitely many",
			"finite(«contractedExceptions»)",
			By(
				finitelyManyExceptions,
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Set[Complex], Set[Complex]]]("«contraction»"),
					a.TermAs[Set[Set[Complex]]]("«exceptionsAbove»"))))
		exception := a.Have(
			"every non-unit prime of the norm is the contraction of an exception upstairs",
			"∀P:set(complex). P ∈ «exceptionsBelow» ⇒ P ∈ «contractedExceptions»",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				exceptionBelow := b.Assume()
				nonunit := b.Have(
					"the norm at P is not a local unit",
					"nf_prime(F, P) ∧ fst(idele_norm(F, E, x), P) ∉ adic_units(F, P)",
					BySets(exceptionBelow))
				W, above := b.ObtainAs[Set[Complex]](
					"some prime above P carries a non-unit component",
					"∃W:set(complex). W ∈ nf_fibre(F, E, P) ∧ fst(x, W) ∉ adic_units(E, W)",
					By(extension, nonunit, inCarrier, At(finiteCoordinate, F, E, P, x)))
				contracts := b.Have(
					"the exceptional upper prime contracts to P",
					"nf_prime(E, W) ∧ nf_integers(F).carrier ∩ W = P",
					By(extension, above, nonunit, number_field_places.PrimeAboveContraction.At(F, E, P, W)))
				b.Show(
					"P belongs to the image of the exceptional set",
					BySets(above, contracts))
			}))
		subset := a.Have(
			"the norm can have exceptions only in the image of the upper exceptional set",
			"«exceptionsBelow» ⊆ «contractedExceptions»",
			BySets(exception))
		a.Show(
			"the norm is a local unit outside finitely many primes",
			By(
				subset,
				finitelyManyContracted,
				finite_set.FiniteSubset.At(
					a.TermAs[Set[Set[Complex]]]("«exceptionsBelow»"),
					a.TermAs[Set[Set[Complex]]]("«contractedExceptions»"))))
	})
}

func ideleConjugateFibre(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀F E:field_ops(complex). ∀u:(complex → complex).",
		Conclusion: "image(«conjugateEmbedding», «archFibre») = «conjugateArchFibre»",
		Abbrev: Abbrev{
			{Name: "conjugateEmbedding", Text: "λw:(complex → complex). λa:complex. conj(w(a))"},
			{Name: "archFibre", Text: "{w:complex → complex | " +
				"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))}"},
			{Name: "conjugateArchFibre", Text: "{w:complex → complex | " +
				"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = conj(u(b)))}"},
		},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex]) {
		forward := a.Have(
			"conjugation sends an extension of u to an extension of its conjugate",
			"∀w:(complex → complex). w ∈ «archFibre» ⇒ «conjugateEmbedding»(w) ∈ «conjugateArchFibre»",
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[Complex, Complex]]("w")
				fibre := b.Assume()
				restricts := b.Have(
					"w is an embedding and it restricts to u",
					"w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))",
					BySets(fibre))
				conjugate := b.Have(
					"conjugation preserves embeddings of E",
					"«conjugateEmbedding»(w) ∈ nf_embeddings(E)",
					By(restricts, number_field_places.ConjugateEmbedding.At(E, w)))
				b.Show(
					"the conjugated embedding agrees with the conjugate on F",
					BySets(conjugate, restricts))
			}))
		backward := a.Have(
			"conjugation sends an extension of the conjugate back over u",
			"∀w:(complex → complex). w ∈ «conjugateArchFibre» ⇒ «conjugateEmbedding»(w) ∈ «archFibre»",
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[Complex, Complex]]("w")
				fibre := b.Assume()
				restricts := b.Have(
					"w restricts to the conjugate of u",
					"w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = conj(u(b)))",
					BySets(fibre))
				conjugate := b.Have(
					"the conjugate of w is still an embedding of E",
					"«conjugateEmbedding»(w) ∈ nf_embeddings(E)",
					By(restricts, number_field_places.ConjugateEmbedding.At(E, w)))
				b.Show(
					"conjugating twice gives u on F",
					BySets(conjugate, restricts, complex_field.ConjConj))
			}))
		imageIn := a.Have(
			"the image lies in the fibre over the conjugate",
			"image(«conjugateEmbedding», «archFibre») ⊆ «conjugateArchFibre»",
			BySets(forward))
		preimage := a.Have(
			"every embedding over the conjugate has a preimage under conjugation",
			"∀w:(complex → complex). w ∈ «conjugateArchFibre» ⇒ w ∈ image(«conjugateEmbedding», «archFibre»)",
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[Complex, Complex]]("w")
				fibre := b.Assume()
				involution := b.Have(
					"the double conjugate is the original embedding",
					"(λa:complex. conj(conj(w(a)))) = w",
					By(complex_field.ConjConj))
				b.Show(
					"the conjugate of w lies in the original fibre and maps back to w",
					BySets(fibre, backward.At(w), involution))
			}))
		inImage := a.Have(
			"the whole conjugate fibre lies in the image",
			"«conjugateArchFibre» ⊆ image(«conjugateEmbedding», «archFibre»)",
			BySets(preimage))
		a.Show(
			"the conjugate fibre is exactly the image under conjugation",
			By(
				imageIn,
				inImage,
				set_order.SubsetAntisym.At(
					a.TermAs[Set[Fun[Complex, Complex]]]("image(«conjugateEmbedding», «archFibre»)"),
					a.TermAs[Set[Fun[Complex, Complex]]]("«conjugateArchFibre»"))))
	})
}

func ideleNormArchCoordinate(
	ctx *Script,
	finitelyManyExtensions, archReadout, conjugateFibre *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"∀u:(complex → complex).",
		Hypotheses: []string{"nf_extension(F, E)", "x ∈ idele_carrier(E)", "u ∈ nf_embeddings(F)"},
		Conclusion: "snd(idele_norm(F, E, x), u) ≠ complex_of_real(&0) ∧ " +
			"snd(idele_norm(F, E, x), «conjugateEmbedding»(u)) = conj(snd(idele_norm(F, E, x), u))",
		Abbrev: Abbrev{
			{Name: "conjugateEmbedding", Text: "λw:(complex → complex). λa:complex. conj(w(a))"},
			{Name: "archFibre", Text: "{w:complex → complex | " +
				"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))}"},
			{Name: "conjugateArchFibre", Text: "{w:complex → complex | " +
				"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = conj(u(b)))}"},
			{Name: "conjugatedFactors", Text: "λw:(complex → complex). snd(x, «conjugateEmbedding»(w))"},
			{Name: "factorConjugates", Text: "λw:(complex → complex). conj(snd(x, w))"},
		},
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], x *Expr[idele], u *Arrow[Complex, Complex],
		extension, inCarrier, embedding Fact,
	) {
		host := a.Have(
			"E is a number field",
			"nf_host(E)",
			By(extension, number_field_places.NfExtensionDef.At(F, E)))
		finitelyMany := a.Have(
			"u has finitely many extensions to E",
			"finite(«archFibre»)",
			By(host, At(finitelyManyExtensions, F, E, u)))
		fibre := a.TermAs[Set[Fun[Complex, Complex]]]("«archFibre»")
		values := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("snd(x)")
		conjugation := a.TermAs[Fun[Fun[Complex, Complex], Fun[Complex, Complex]]]("«conjugateEmbedding»")
		conjugate := a.TermAs[Fun[Complex, Complex]]("«conjugateEmbedding»(u)")
		conjugateIn := a.Have(
			"the conjugate of u is an embedding of F",
			"«conjugateEmbedding»(u) ∈ nf_embeddings(F)",
			By(embedding, number_field_places.ConjugateEmbedding.At(F, u)))
		factors := a.Have(
			"the idèle has nonzero, conjugation-compatible factors on this fibre",
			Statement{
				Binders: "∀w:(complex → complex).", Hypotheses: []string{"w ∈ «archFibre»"},
				Conclusion: "snd(x, w) ≠ complex_of_real(&0) ∧ «conjugatedFactors»(w) = «factorConjugates»(w)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Complex, Complex]]("w")
				inFibre := b.Assume()
				embeds := b.Have(
					"an index in the fibre is an embedding of E",
					"w ∈ nf_embeddings(E)",
					BySets(inFibre))
				b.Show(
					"the two factor conditions follow from the idèle carrier",
					BySets(inCarrier, embeds, IdeleCarrierDef.At(E)))
			}))
		nonzeroProduct := a.Have(
			"the product over the fibre is nonzero",
			"product(«archFibre», snd(x)) ≠ complex_of_real(&0)",
			By(factors, complexProductNonzero.At(fibre, values)))
		image := At(conjugateFibre, F, E, u)
		injective := conjugationInjective.At(fibre)
		reindexed := a.Have(
			"conjugation reindexes the product over the conjugate fibre",
			"product(«conjugateArchFibre», snd(x)) = product(«archFibre», «conjugatedFactors»)",
			Simp(Fwd(complex_field.ComplexProductDef)),
			By(
				image,
				injective,
				comm_monoid.Monoidal.Read(complex_field.MulMonoid),
				functions.ComposeApply.At(values, conjugation),
				monoidal.Image.At(a.TermAs[Op[Complex]]("complex_mul"), conjugation, values, fibre)))
		products := a.Have(
			"the reindexed product is the product of the conjugated factors",
			"product(«archFibre», «conjugatedFactors») = product(«archFibre», «factorConjugates»)",
			By(
				factors,
				complex_field.ProductCongruence.At(fibre,
					a.TermAs[Fun[Fun[Complex, Complex], Complex]]("«conjugatedFactors»"),
					a.TermAs[Fun[Fun[Complex, Complex], Complex]]("«factorConjugates»"))))
		conjugateProduct := a.Have(
			"the product over the conjugate embedding is the complex conjugate of the original product",
			"product(«conjugateArchFibre», snd(x)) = conj(product(«archFibre», snd(x)))",
			By(finitelyMany, reindexed, products, complexProductConjugate.At(fibre, values)))
		a.Show(
			"both archimedean norm coordinates have the required carrier properties",
			By(
				embedding,
				conjugateIn,
				nonzeroProduct,
				conjugateProduct,
				At(archReadout, F, E, x, u),
				At(archReadout, F, E, x, conjugate)))
	})
}

// ideleNormIn — the idèle norm of an idèle of E is an idèle of F: at a finite
// prime the local norms keep nonzero elements and local units, and at an
// embedding conjugation passes through the product over its extensions.
func ideleNormIn(
	ctx *Script,
	finiteCoordinate, almostAllUnits, archCoordinate *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex).",
		Hypotheses: []string{"nf_extension(F, E)", "x ∈ idele_carrier(E)"},
		Conclusion: "idele_norm(F, E, x) ∈ idele_carrier(F)",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], x *Expr[idele], extension, inCarrier Fact) {
		finite := a.Have(
			"the finite coordinates are nonzero at primes and zero away from them",
			"∀P:set(complex). "+
				"    (nf_prime(F, P) ⇒ fst(idele_norm(F, E, x), P) ∈ field_units(adic_field(F, P)).carrier) ∧ "+
				"    (¬nf_prime(F, P) ⇒ fst(idele_norm(F, E, x), P) = complex_of_real(&0))",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				b.Do(SplitConj(
					Case(
						"the component at a finite prime is a field unit",
						Derive(func(c *Argument) {
							prime := c.Assume()
							c.Show(
								"the norm has a nonzero finite coordinate",
								By(prime, extension, inCarrier, At(finiteCoordinate, F, E, P, x)))
						})),
					Case(
						"zero padding holds outside the primes",
						Derive(func(c *Argument) {
							offPrime := c.Assume()
							c.Show(
								"the conditional finite norm coordinate is zero",
								Simp(Fwd(IdeleNormDef), Fwd(pairs.Fst)),
								ByArith(offPrime))
						}))))
			}))
		arch := a.Have(
			"the archimedean coordinates satisfy the carrier conditions",
			"∀u:(complex → complex). "+
				"    (u ∈ nf_embeddings(F) ⇒ "+
				"        snd(idele_norm(F, E, x), u) ≠ complex_of_real(&0) ∧ "+
				"        snd(idele_norm(F, E, x), λa:complex. conj(u(a))) = conj(snd(idele_norm(F, E, x), u))) ∧ "+
				"    (u ∉ nf_embeddings(F) ⇒ snd(idele_norm(F, E, x), u) = complex_of_real(&0))",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Complex, Complex]]("u")
				b.Do(SplitConj(
					Case(
						"over an embedding the norm is nonzero and respects conjugation",
						Derive(func(c *Argument) {
							embedding := c.Assume()
							c.Show(
								"the archimedean fibre product satisfies both properties",
								By(extension, inCarrier, embedding, At(archCoordinate, F, E, x, u)))
						})),
					Case(
						"zero padding holds outside the embeddings",
						Derive(func(c *Argument) {
							offEmbedding := c.Assume()
							c.Show(
								"the conditional archimedean coordinate is zero",
								Simp(Fwd(IdeleNormDef), Fwd(pairs.Snd)),
								ByArith(offEmbedding))
						}))))
			}))
		support := a.Have(
			"the norm is a local unit at all but finitely many primes",
			"finite({P:set(complex) | nf_prime(F, P) ∧ fst(idele_norm(F, E, x), P) ∉ adic_units(F, P)})",
			By(extension, inCarrier, At(almostAllUnits, F, E, x)))
		a.Show(
			"the norm tuple lies in the restricted product",
			BySets(finite, arch, support, IdeleCarrierDef.At(F)))
	})
}

func ideleFiniteNormMul(
	ctx *Script,
	finiteReadout, localFactors *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀x y:prod(set(complex) → complex, (complex → complex) → complex). " +
			"∀P:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"x ∈ idele_carrier(E)",
			"y ∈ idele_carrier(E)",
			"nf_prime(F, P)",
		},
		Conclusion: "fst(idele_norm(F, E, idele_group(E).mul(x, y)), P) = " +
			"fst(idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y)), P)",
		Abbrev: Abbrev{
			{Name: "productXY", Text: "idele_group(E).mul(x, y)"},
			{Name: "factorX", Text: "λW:set(complex). adic_norm(F, E, P, W, fst(x, W))"},
			{Name: "factorY", Text: "λW:set(complex). adic_norm(F, E, P, W, fst(y, W))"},
			{Name: "factorXY", Text: "λW:set(complex). adic_norm(F, E, P, W, fst(«productXY», W))"},
			{Name: "productFactors", Text: "λW:set(complex). adic_field(F, P).mul(«factorX»(W), «factorY»(W))"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		x, y *Expr[idele],
		P *Expr[Set[Complex]],
		extension, inX, inY, prime Fact,
	) {
		s := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
		op := a.TermAs[Op[Complex]]("adic_field(F, P).mul")
		one := a.TermAs[Complex]("adic_field(F, P).one")
		xs := a.TermAs[Fun[Set[Complex], Complex]]("«factorX»")
		ys := a.TermAs[Fun[Set[Complex], Complex]]("«factorY»")
		xys := a.TermAs[Fun[Set[Complex], Complex]]("«factorXY»")
		products := a.TermAs[Fun[Set[Complex], Complex]]("«productFactors»")
		finitelyManyAbove := a.Have(
			"only finitely many primes lie above P",
			"finite(nf_fibre(F, E, P))",
			By(extension, prime, number_field_places.RelativeDegreeSum.At(F, E, P)))
		monoid := a.Have(
			"the nonzero elements at P form a commutative multiplicative monoid",
			"comm_monoid_on(field_units(adic_field(F, P)).carrier, adic_field(F, P).mul, adic_field(F, P).one)",
			By(extension, prime, number_field_places.NfExtensionDef.At(F, E), adicUnitsSubgroup.At(F, P)))
		factors := a.Have(
			"above P both idèles have nonzero components with nonzero local norms",
			Statement{
				Binders:    "∀W:set(complex).",
				Hypotheses: []string{"W ∈ nf_fibre(F, E, P)"},
				Conclusion: "nf_prime(E, W) ∧ " +
					"fst(x, W) ∈ field_units(adic_field(E, W)).carrier ∧ " +
					"fst(y, W) ∈ field_units(adic_field(E, W)).carrier ∧ " +
					"«factorX»(W) ∈ field_units(adic_field(F, P)).carrier ∧ " +
					"«factorY»(W) ∈ field_units(adic_field(F, P)).carrier",
			},
			Derive(func(c *Argument) {
				W := c.FixAs[Set[Complex]]("W")
				above := c.Assume()
				c.Show(
					"each local norm preserves nonzero elements",
					By(
						extension,
						prime,
						above,
						inX,
						inY,
						At(localFactors, F, E, P, W, x),
						At(localFactors, F, E, P, W, y)))
			}))
		pointwise := a.Have(
			"each local norm carries the product to the product of norms",
			"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ «factorXY»(W) = «productFactors»(W)",
			Derive(func(c *Argument) {
				W := c.FixAs[Set[Complex]]("W")
				above := c.Assume()
				source := c.TermAs[FieldOps[Complex]]("adic_field(E, W)")
				target := c.TermAs[FieldOps[Complex]]("adic_field(F, P)")
				upper := c.TermAs[group.GroupOps[Complex]]("field_units(adic_field(E, W))")
				lower := c.TermAs[group.GroupOps[Complex]]("field_units(adic_field(F, P))")
				n := c.TermAs[Fun[Complex, Complex]]("adic_norm(F, E, P, W)")
				r := c.TermAs[Complex]("fst(x, W)")
				t := c.TermAs[Complex]("fst(y, W)")
				components := GroupPremises(above, factors.At(W))
				product := c.Have(
					"the W coordinate multiplies in its completion",
					"fst(«productXY», W) = adic_field(E, W).mul(fst(x, W), fst(y, W))",
					Simp(Fwd(group.GroupMulDef), Fwd(IdeleGroupDef), Fwd(pairs.Fst)),
					By(components))
				hom := c.Have(
					"the local norm is multiplicative",
					"group_homomorphism(field_units(adic_field(E, W)), "+
						"    field_units(adic_field(F, P)), "+
						"    adic_norm(F, E, P, W))",
					By(extension, prime, above, local_field_extension.AdicNormHomomorphism.At(F, E, P, W)))
				c.Show(
					"the norm of the W coordinate factors",
					By(
						product,
						components,
						hom,
						group_homomorphism.MapMul.At(upper, lower, n, r, t),
						field.FieldUnitsDef.At(source),
						field.FieldUnitsDef.At(target),
						group.GroupMulDef))
			}))
		same := a.Have(
			"the factors agree within the product",
			"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «factorXY») = "+
				"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «productFactors»)",
			By(finitelyManyAbove, pointwise, finite_sum.ModuleSumCongruence.At(op, one, s, xys, products)))
		separate := a.Have(
			"commutativity separates the two products",
			"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «productFactors») = "+
				"adic_field(F, P).mul( "+
				"    module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «factorX»), "+
				"    module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «factorY»))",
			By(
				finitelyManyAbove,
				monoid,
				factors,
				finite_sum.ModuleSumAdd.At(
					a.TermAs[Set[Complex]]("field_units(adic_field(F, P)).carrier"), op, one, s, xs, ys)))
		product := a.Have(
			"multiplication in the target group is coordinatewise at P",
			"fst(idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y)), P) = "+
				"adic_field(F, P).mul(fst(idele_norm(F, E, x), P), fst(idele_norm(F, E, y), P))",
			Simp(Fwd(group.GroupMulDef), Fwd(IdeleGroupDef), Fwd(pairs.Fst)),
			By(prime))
		a.Show(
			"take the local products and multiply them",
			By(
				prime,
				At(finiteReadout, F, E, a.TermAs[idele]("«productXY»"), P),
				At(finiteReadout, F, E, x, P),
				At(finiteReadout, F, E, y, P),
				product,
				same,
				separate))
	})
}

func ideleArchNormMul(
	ctx *Script,
	finitelyManyExtensions, archReadout *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀x y:prod(set(complex) → complex, (complex → complex) → complex). " +
			"∀u:(complex → complex).",
		Hypotheses: []string{"nf_extension(F, E)", "u ∈ nf_embeddings(F)"},
		Conclusion: "snd(idele_norm(F, E, idele_group(E).mul(x, y)), u) = " +
			"snd(idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y)), u)",
		Abbrev: Abbrev{
			{Name: "archFibre", Text: "{w:complex → complex | " +
				"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))}"},
			{Name: "productXY", Text: "idele_group(E).mul(x, y)"},
			{Name: "factorXY", Text: "λw:(complex → complex). snd(«productXY», w)"},
			{Name: "productFactors", Text: "λw:(complex → complex). snd(x, w) * snd(y, w)"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		x, y *Expr[idele],
		u *Arrow[Complex, Complex],
		extension, embedding Fact,
	) {
		fibre := a.TermAs[Set[Fun[Complex, Complex]]]("«archFibre»")
		xys := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("«factorXY»")
		products := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("«productFactors»")
		finitelyMany := a.Have(
			"u has finitely many extensions to E",
			"finite(«archFibre»)",
			By(extension, number_field_places.NfExtensionDef.At(F, E), At(finitelyManyExtensions, F, E, u)))
		pointwise := a.Have(
			"multiplication is pointwise on the extension embeddings",
			"∀w:(complex → complex). w ∈ «archFibre» ⇒ «factorXY»(w) = «productFactors»(w)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Complex, Complex]]("w")
				above := c.Assume()
				c.Show(
					"use the coordinate at the embedding w",
					Simp(Fwd(group.GroupMulDef), Fwd(IdeleGroupDef), Fwd(pairs.Snd)),
					BySets(above))
			}))
		replace := a.Have(
			"the factors agree at every embedding in the fibre",
			"product(«archFibre», «factorXY») = product(«archFibre», «productFactors»)",
			By(pointwise, complex_field.ProductCongruence.At(fibre, xys, products)))
		separate := a.Have(
			"the product separates into the two norm values",
			"product(«archFibre», «productFactors») = "+
				"product(«archFibre», snd(x)) * product(«archFibre», snd(y))",
			Simp(Fwd(complex_field.ComplexProductDef)),
			By(finitelyMany, monoidal.Pointwise, comm_monoid.Monoidal.Read(complex_field.MulMonoid)))
		product := a.Have(
			"multiplication in the target group is coordinatewise at u",
			"snd(idele_group(F).mul(idele_norm(F, E, x), idele_norm(F, E, y)), u) = "+
				"snd(idele_norm(F, E, x), u) * snd(idele_norm(F, E, y), u)",
			Simp(Fwd(group.GroupMulDef), Fwd(IdeleGroupDef), Fwd(pairs.Snd)),
			By(embedding))
		a.Show(
			"combine the archimedean products",
			By(
				embedding,
				At(archReadout, F, E, a.TermAs[idele]("«productXY»"), u),
				At(archReadout, F, E, x, u),
				At(archReadout, F, E, y, u),
				replace,
				separate,
				product))
	})
}

func ideleDiagonalFiniteNorm(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀F E:field_ops(complex). ∀P:set(complex). ∀a:complex.",
		Hypotheses: []string{"nf_extension(F, E)", "nf_prime(F, P)", "a ∈ E.carrier"},
		Conclusion: "fst(idele_norm(F, E, idele_diagonal(E, a)), P) = " +
			"fst(idele_diagonal(F, field_norm(field_ring(E), F.carrier, a)), P)",
		Abbrev: Abbrev{
			{Name: "diagonalFactor", Text: "λW:set(complex). " +
				"    adic_norm(F, E, P, W, COND(nf_prime(E, W), adic_map(E, W, a), complex_of_real(&0)))"},
			{Name: "scalarFactor", Text: "λW:set(complex). adic_norm(F, E, P, W, adic_map(E, W, a))"},
		},
	}, func(b *Argument, F, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]],
		a *Expr[Complex], extension, prime, inE Fact,
	) {
		agree := b.Have(
			"the diagonal supplies the scalar at each prime above P",
			"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ «diagonalFactor»(W) = «scalarFactor»(W)",
			Derive(func(c *Argument) {
				W := c.FixAs[Set[Complex]]("W")
				above := c.Assume()
				c.Show(
					"an index above P is a prime of E",
					By(extension, prime, above, number_field_places.PrimeAboveContraction.At(F, E, P, W)))
			}))
		products := b.Have(
			"the two local products have the same factors",
			"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «diagonalFactor») = "+
				"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «scalarFactor»)",
			By(
				agree,
				finite_sum.ModuleSumCongruence.At(
					b.TermAs[Fun[Complex, Fun[Complex, Complex]]]("adic_field(F, P).mul"),
					b.TermAs[Complex]("adic_field(F, P).one"),
					b.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
					b.TermAs[Fun[Set[Complex], Complex]]("«diagonalFactor»"),
					b.TermAs[Fun[Set[Complex], Complex]]("«scalarFactor»"))))
		b.Show(
			"the local–global decomposition computes the diagonal norm at P",
			Simp(Fwd(IdeleNormDef), Fwd(IdeleDiagonalDef), Fwd(pairs.Fst)),
			By(extension, inE, prime, products, local_field_extension.LocalGlobalDecomposition.At(F, E, P, a)))
	})
}

func ideleArchFibreSeparable(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E:field_ops(complex). ∀u:(complex → complex).",
		Conclusion: "{w:complex → complex | " +
			"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))} = " +
			"separable_embeddings(E, complex_field_ops, F.carrier, u)",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex]) {
		zero := a.Have(
			"the complex field has zero 0",
			"complex_field_ops.zero = complex_of_real(&0)",
			By(complex_field.ComplexFieldOpsDef, field.FieldZeroDef))
		a.Show(
			"the defining homomorphism, restriction and zero padding agree",
			Simp(
				Fwd(number_field_places.NfEmbeddingsDef),
				Fwd(separable_trace_norm.SeparableEmbeddingsDef),
				Fwd(complex_field.ComplexFieldRing)),
			BySets(zero))
	})
}

func ideleArchScalarNorm(
	ctx *Script,
	archFibreSeparable, finitelyManyExtensions *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀F E:field_ops(complex). ∀u:(complex → complex). ∀a:complex.",
		Hypotheses: []string{"nf_extension(F, E)", "u ∈ nf_embeddings(F)", "a ∈ E.carrier"},
		Conclusion: "product(«archFibre», λw:(complex → complex). w(a)) = " +
			"u(field_norm(field_ring(E), F.carrier, a))",
		Abbrev: Abbrev{
			{Name: "archFibre", Text: "{w:complex → complex | " +
				"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))}"},
			{Name: "separableFibre", Text: "separable_embeddings(E, complex_field_ops, F.carrier, u)"},
		},
	}, func(b *Argument, F, E *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex],
		a *Expr[Complex], extension, embedding, inE Fact,
	) {
		complexes := b.TermAs[FieldOps[Complex]]("complex_field_ops")
		base := b.TermAs[Set[Complex]]("F.carrier")
		fibre := b.TermAs[Set[Fun[Complex, Complex]]]("«archFibre»")
		values := b.TermAs[Fun[Fun[Complex, Complex], Complex]]("λw:(complex → complex). w(a)")
		embeddingOfBase := b.Have(
			"u embeds the ring of E restricted to the base",
			"ring_homomorphism(restrict_ring(field_ring(E), F.carrier), field_ring(complex_field_ops), u)",
			BySets(
				extension,
				embedding,
				number_field_places.ExtensionSubfield.At(F, E),
				number_field_places.NfEmbeddingsDef.At(F),
				complex_field.ComplexFieldRing))
		closed := b.Have(
			"ℂ is algebraically closed",
			"algebraically_closed_field_on(complex_field_ops)",
			By(
				complex_field.FieldOn,
				complex_polynomial.AlgebraicallyClosed,
				algebraic_closure.AlgebraicallyClosedFieldOnIff.At(complexes)))
		fieldExtension := b.Have(
			"E is a finite extension of F in characteristic zero",
			"field_on(E) ∧ "+
				"characteristic_zero(field_ring(E)) ∧ "+
				"subfield(E, F.carrier) ∧ "+
				"finite_extension(E, F.carrier, E.carrier)",
			By(
				extension,
				number_field_places.ExtensionSubfield.At(F, E),
				number_field_places.NfHostDef.At(E),
				number_field_places.HostRationalExtension.At(E),
				number_field_places.ExtensionFinite.At(F, E)))
		separable := At(archFibreSeparable, F, E, u)
		law := b.Have(
			"the field norm at u is the fold of the extended images",
			"u(field_norm(field_ring(E), F.carrier, a)) = "+
				"module_sum(complex_field_ops.mul, "+
				"    complex_field_ops.one, "+
				"    «separableFibre», "+
				"    λw:(complex → complex). w(a))",
			By(
				closed,
				fieldExtension,
				embeddingOfBase,
				inE,
				separable_trace_norm.TraceNormEmbeddings.At(E, complexes, base, u, a)))
		fold := b.Have(
			"the multiplicative fold is the one of ℂ over the archimedean fibre",
			"u(field_norm(field_ring(E), F.carrier, a)) = "+
				"module_sum(complex_mul, complex_of_real(&1), «archFibre», λw:(complex → complex). w(a))",
			By(law, separable, complex_field.ComplexFieldOpsDef, field.FieldMulDef, field.FieldOneDef))
		b.Show(
			"the fold over the finitely many extensions of u is the complex product",
			By(
				extension,
				number_field_places.NfExtensionDef.At(F, E),
				At(finitelyManyExtensions, F, E, u),
				fold,
				complex_field.ComplexProductModuleSum.At(values, fibre)))
	})
}

func ideleDiagonalArchNorm(ctx *Script, archScalarNorm *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀F E:field_ops(complex). ∀u:(complex → complex). ∀a:complex.",
		Hypotheses: []string{"nf_extension(F, E)", "u ∈ nf_embeddings(F)", "a ∈ E.carrier"},
		Conclusion: "snd(idele_norm(F, E, idele_diagonal(E, a)), u) = " +
			"snd(idele_diagonal(F, field_norm(field_ring(E), F.carrier, a)), u)",
		Abbrev: Abbrev{
			{Name: "archFibre", Text: "{w:complex → complex | " +
				"    w ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b))}"},
			{Name: "diagonalValues", Text: "λw:(complex → complex). " +
				"    COND(w ∈ nf_embeddings(E), w(a), complex_of_real(&0))"},
		},
	}, func(b *Argument, F, E *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex],
		a *Expr[Complex], extension, embedding, inE Fact,
	) {
		agree := b.Have(
			"the diagonal coordinate at an extending embedding is its value",
			"∀w:(complex → complex). w ∈ «archFibre» ⇒ «diagonalValues»(w) = w(a)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Complex, Complex]]("w")
				above := c.Assume()
				c.Show(
					"an extending embedding belongs to the embeddings of E",
					BySets(above))
			}))
		products := b.Have(
			"the products agree over the archimedean fibre",
			"product(«archFibre», «diagonalValues») = product(«archFibre», λw:(complex → complex). w(a))",
			By(
				agree,
				complex_field.ProductCongruence.At(
					b.TermAs[Set[Fun[Complex, Complex]]]("«archFibre»"),
					b.TermAs[Fun[Fun[Complex, Complex], Complex]]("«diagonalValues»"),
					b.TermAs[Fun[Fun[Complex, Complex], Complex]]("λw:(complex → complex). w(a)"))))
		b.Show(
			"the archimedean product gives the norm under u",
			Simp(Fwd(IdeleNormDef), Fwd(IdeleDiagonalDef), Fwd(pairs.Snd)),
			By(extension, embedding, inE, products, At(archScalarNorm, F, E, u, a)))
	})
}

func idelePrimeTowerContraction(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E L:field_ops(complex). ∀P V:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)", "nf_extension(E, L)", "nf_prime(F, P)", "V ∈ nf_fibre(F, L, P)",
		},
		Conclusion: "nf_integers(E).carrier ∩ V ∈ nf_fibre(F, E, P)",
	}, func(a *Argument, F, E, L *Expr[FieldOps[Complex]], P, V *Expr[Set[Complex]],
		lower, upper, prime, above Fact,
	) {
		extension := a.Have(
			"the top field extends the base field",
			"nf_extension(F, L)",
			By(lower, upper, extensionTransitive.At(F, E, L)))
		top := a.Have(
			"V is a prime containing P",
			"nf_prime(L, V) ∧ P ⊆ V",
			By(extension, prime, above, number_field_places.PrimeAboveContraction.At(F, L, P, V)))
		setting := a.Have(
			"the integers of F lie in the integers of E",
			"nf_host(F) ∧ nf_host(E) ∧ nf_host(L) ∧ nf_integers(F).carrier ⊆ nf_integers(E).carrier",
			By(
				lower,
				upper,
				number_field_places.ExtensionSubfield.At(F, E),
				number_field_places.NfExtensionDef.At(E, L)))
		containment := a.Have(
			"P contains the rational prime below it and is inside the integers of F",
			"P ⊆ nf_integers(F).carrier ∧ nat_prime(nf_below(F, P)) ∧ P ∈ nf_above(F, nf_below(F, P))",
			By(
				setting,
				prime,
				number_field_places.FinitePlaceData.At(F, P),
				number_field_places.NonzeroPrimeIdeal.At(F, P)))
		below := a.TermAs[Nat]("nf_below(F, P)")
		contracted := a.TermAs[Set[Complex]]("nf_integers(E).carrier ∩ V")
		containsP := a.Have(
			"the contraction still contains P",
			"P ⊆ nf_integers(E).carrier ∩ V",
			BySets(top, setting, containment))
		preimage := a.Have(
			"contraction is the preimage under integer inclusion",
			"preimage_on(nf_integers(E).carrier, λz:complex. z, V) = nf_integers(E).carrier ∩ V",
			BySets())
		primeIdeal := a.Have(
			"the preimage of the prime ideal is prime",
			"prime_ideal(nf_integers(E), nf_integers(E).carrier ∩ V)",
			By(
				Normalized,
				upper,
				top,
				setting,
				preimage,
				number_field_places.NfPrimeDef.At(L, V),
				number_field_places.IntegersInclusion.At(E, L),
				number_field_places.IntegersCommRing.At(E),
				number_field_places.IntegersCommRing.At(L),
				ring_homomorphism.PreimagePrime.At(
					a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)"),
					a.TermAs[module_record.RingOps[Complex]]("nf_integers(L)"),
					a.TermAs[Fun[Complex, Complex]]("λz:complex. z"), V)))
		rationalPrime := a.Have(
			"the rational prime lies in the contraction",
			"complex_of_real(&nf_below(F, P)) ∈ nf_integers(E).carrier ∩ V",
			BySets(containment, containsP, number_field_places.NfAboveDef.At(F, below)))
		nonzeroPrime := a.Have(
			"the rational prime is nonzero",
			"complex_of_real(&nf_below(F, P)) ≠ complex_of_real(&0)",
			ByArith(containment, nat_prime.PrimeAtLeastTwo.At(below)))
		nonzero := a.Have(
			"the contracted prime contains a nonzero element",
			"nf_integers(E).carrier ∩ V ≠ {complex_of_real(&0)}",
			BySets(rationalPrime, nonzeroPrime))
		place := a.Have(
			"the contraction is a nonzero prime of E",
			"nf_prime(E, nf_integers(E).carrier ∩ V)",
			By(primeIdeal, nonzero, number_field_places.NfPrimeDef.At(E, contracted)))
		a.Show(
			"the contracted prime lies above P",
			BySets(place, containsP, number_field_places.NfFibreDef.At(F, E, P)))
	})
}

func idelePrimeTowerFibre(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F E L:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_extension(E, L)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "{V:set(complex) | V ∈ nf_fibre(F, L, P) ∧ nf_integers(E).carrier ∩ V = W} = " +
			"nf_fibre(E, L, W)",
	}, func(
		a *Argument,
		F, E, L *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		lower, upper, prime, above Fact,
	) {
		middle := a.Have(
			"W is a prime containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(lower, prime, above, number_field_places.PrimeAboveContraction.At(F, E, P, W)))
		aboveP := number_field_places.NfFibreDef.At(F, L, P)
		aboveW := number_field_places.NfFibreDef.At(E, L, W)
		a.Do(Simp(Fwd(set_basic.Extension)))
		V := a.FixAs[Set[Complex]]("V")
		a.Iff()
		a.Forward(
			"a top prime contracting to W lies above W",
			func(b *Argument, contracted Fact) {
				b.Show(
					"the contraction is contained in the upper prime",
					BySets(contracted, aboveP, aboveW))
			})
		a.Backward(
			"a prime above W contains P and contracts to W",
			func(b *Argument, higher Fact) {
				contracted := b.Have(
					"its contraction is W",
					"nf_integers(E).carrier ∩ V = W",
					By(upper, middle, higher, number_field_places.PrimeAboveContraction.At(E, L, W, V)))
				b.Show(
					"the top prime has the specified contraction and lies over P",
					BySets(middle, higher, contracted, aboveP, aboveW))
			})
	})
}

func ideleFiniteNormTower(
	ctx *Script,
	finiteReadout, localFactors *GoalStackNode,
) *GoalStackNode {
	primeContraction := idelePrimeTowerContraction(ctx)
	fibreOfContraction := idelePrimeTowerFibre(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀F E L:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"∀P:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_extension(E, L)",
			"x ∈ idele_carrier(L)",
			"nf_prime(F, P)",
		},
		Conclusion: "fst(idele_norm(F, L, x), P) = fst(idele_norm(F, E, idele_norm(E, L, x)), P)",
		Abbrev: Abbrev{
			{Name: "contraction", Text: "λV:set(complex). nf_integers(E).carrier ∩ V"},
			{Name: "topFactor", Text: "λV:set(complex). adic_norm(F, L, P, V, fst(x, V))"},
			{Name: "middleFactor", Text: "λW:set(complex). adic_norm(F, E, P, W, fst(idele_norm(E, L, x), W))"},
			{Name: "partitionFactor", Text: "λW:set(complex). " +
				"    module_sum(adic_field(F, P).mul, " +
				"        adic_field(F, P).one, " +
				"        {V:set(complex) | V ∈ nf_fibre(F, L, P) ∧ «contraction»(V) = W}, " +
				"        «topFactor»)"},
			{Name: "upperFactor", Text: "λW V:set(complex). adic_norm(E, L, W, V, fst(x, V))"},
			{Name: "innerProduct", Text: "λW:set(complex). " +
				"    module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(E, L, W), «topFactor»)"},
		},
	}, func(a *Argument, F, E, L *Expr[FieldOps[Complex]], x *Expr[idele], P *Expr[Set[Complex]],
		lower, upper, inL, prime Fact,
	) {
		top := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, L, P)")
		middle := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
		op := a.TermAs[Op[Complex]]("adic_field(F, P).mul")
		one := a.TermAs[Complex]("adic_field(F, P).one")
		contraction := a.TermAs[Fun[Set[Complex], Set[Complex]]]("«contraction»")
		topFactor := a.TermAs[Fun[Set[Complex], Complex]]("«topFactor»")
		partitionFactor := a.TermAs[Fun[Set[Complex], Complex]]("«partitionFactor»")
		innerProduct := a.TermAs[Fun[Set[Complex], Complex]]("«innerProduct»")
		middleFactor := a.TermAs[Fun[Set[Complex], Complex]]("«middleFactor»")
		extension := a.Have(
			"the top field extends the base field",
			"nf_extension(F, L)",
			By(lower, upper, extensionTransitive.At(F, E, L)))
		host := a.Have(
			"the base is a host",
			"nf_host(F)",
			By(lower, number_field_places.NfExtensionDef.At(F, E)))
		finitelyManyAbove := a.Have(
			"finitely many primes of L and of E lie above P",
			"finite(nf_fibre(F, L, P)) ∧ finite(nf_fibre(F, E, P))",
			By(
				lower,
				extension,
				prime,
				number_field_places.RelativeDegreeSum.At(F, E, P),
				number_field_places.RelativeDegreeSum.At(F, L, P)))
		monoid := a.Have(
			"the nonzero elements at P form a commutative multiplicative monoid",
			"comm_monoid_on(field_units(adic_field(F, P)).carrier, adic_field(F, P).mul, adic_field(F, P).one)",
			By(host, prime, adicUnitsSubgroup.At(F, P)))
		landsInMiddle := a.Have(
			"contraction carries every top prime above P into the middle fibre",
			"∀V:set(complex). V ∈ nf_fibre(F, L, P) ⇒ «contraction»(V) ∈ nf_fibre(F, E, P)",
			Derive(func(c *Argument) {
				V := c.FixAs[Set[Complex]]("V")
				above := c.Assume()
				c.Show(
					"contract V to the integers of E",
					By(lower, upper, prime, above, At(primeContraction, F, E, L, P, V)))
			}))
		image := a.Have(
			"the contraction image lies in the middle fibre",
			"image(«contraction», nf_fibre(F, L, P)) ⊆ nf_fibre(F, E, P)",
			By(landsInMiddle, set_image.ImageSubsetIff.At(contraction, top, middle)))
		topValues := a.Have(
			"the direct local norms are nonzero",
			"∀V:set(complex). V ∈ nf_fibre(F, L, P) ⇒ «topFactor»(V) ∈ field_units(adic_field(F, P)).carrier",
			Derive(func(c *Argument) {
				V := c.FixAs[Set[Complex]]("V")
				above := c.Assume()
				c.Show(
					"the local norm carries the idèle's nonzero entry",
					By(extension, prime, above, inL, At(localFactors, F, L, P, V, x)))
			}))
		reindexed := a.Have(
			"partition the direct product by intermediate contraction",
			"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, L, P), «topFactor») = "+
				"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «partitionFactor»)",
			By(
				finitelyManyAbove,
				monoid,
				image,
				topValues,
				finite_sum.ModuleSumFibres.At(
					a.TermAs[Set[Complex]]("field_units(adic_field(F, P)).carrier"),
					op, one, top, middle, contraction, topFactor)))
		fibreProducts := a.Have(
			"a part of the partition is the fibre above its middle prime",
			"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ «partitionFactor»(W) = «innerProduct»(W)",
			Derive(func(c *Argument) {
				W := c.FixAs[Set[Complex]]("W")
				above := c.Assume()
				c.Show(
					"use the equality of the two fibres",
					By(lower, upper, prime, above, At(fibreOfContraction, F, E, L, P, W)))
			}))
		parts := a.Have(
			"the partition factors can be read over the upper fibres",
			"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «partitionFactor») = "+
				"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «innerProduct»)",
			By(
				fibreProducts,
				finite_sum.ModuleSumCongruence.At(op, one, middle, partitionFactor, innerProduct)))
		iterated := a.Have(
			"the inner product is the norm of the intermediate component",
			"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ «middleFactor»(W) = «innerProduct»(W)",
			Derive(func(c *Argument) {
				W := c.FixAs[Set[Complex]]("W")
				above := c.Assume()
				upperFibre := c.TermAs[Set[Set[Complex]]]("nf_fibre(E, L, W)")
				upperFactor := c.TermAs[Fun[Set[Complex], Complex]]("«upperFactor»(W)")
				upperPrime := c.Have(
					"W is a prime of E",
					"nf_prime(E, W)",
					By(lower, prime, above, number_field_places.PrimeAboveContraction.At(F, E, P, W)))
				finitelyManyAboveW := c.Have(
					"there are finitely many primes above W",
					"finite(nf_fibre(E, L, W))",
					By(upper, upperPrime, number_field_places.RelativeDegreeSum.At(E, L, W)))
				upperNonzero := c.Have(
					"each prime above W carries a nonzero component with a nonzero norm to W",
					Statement{
						Binders:    "∀V:set(complex).",
						Hypotheses: []string{"V ∈ nf_fibre(E, L, W)"},
						Conclusion: "nf_prime(L, V) ∧ " +
							"fst(x, V) ∈ field_units(adic_field(L, V)).carrier ∧ " +
							"«upperFactor»(W, V) ∈ field_units(adic_field(E, W)).carrier",
					},
					Derive(func(d *Argument) {
						V := d.FixAs[Set[Complex]]("V")
						higher := d.Assume()
						d.Show(
							"apply the local unit homomorphism",
							By(upper, upperPrime, higher, inL, At(localFactors, E, L, W, V, x)))
					}))
				inside := c.Have(
					"the norm passes through the product at W",
					"«middleFactor»(W) = "+
						"module_sum(adic_field(F, P).mul, "+
						"    adic_field(F, P).one, "+
						"    nf_fibre(E, L, W), "+
						"    λV:set(complex). adic_norm(F, E, P, W, «upperFactor»(W, V)))",
					By(
						lower,
						prime,
						above,
						upperPrime,
						finitelyManyAboveW,
						upperNonzero,
						At(finiteReadout, E, L, x, W),
						adicNormProduct.At(F, E, P, W, upperFibre, upperFactor)))
				sameFactors := c.Have(
					"the local norm composes for each prime above W",
					Statement{Binders: "∀V:set(complex).", Hypotheses: []string{"V ∈ nf_fibre(E, L, W)"},
						Conclusion: "adic_norm(F, E, P, W, «upperFactor»(W, V)) = «topFactor»(V)"},
					Derive(func(d *Argument) {
						V := d.FixAs[Set[Complex]]("V")
						higher := d.Assume()
						entry := d.Have(
							"the component lies in the completion at V",
							"fst(x, V) ∈ adic_field(L, V).carrier",
							By(
								higher,
								upperNonzero.At(V),
								local_field_extension.InFieldUnits.At(d.TermAs[FieldOps[Complex]]("adic_field(L, V)"),
									d.TermAs[Complex]("fst(x, V)"))))
						d.Show(
							"compose along the two chosen completion lifts",
							By(
								lower,
								upper,
								prime,
								above,
								higher,
								entry,
								adicNormTower.At(F, E, L, P, W, V, d.TermAs[Complex]("fst(x, V)"))))
					}))
				c.Show(
					"all factors of the inner product agree",
					By(
						inside,
						sameFactors,
						finite_sum.ModuleSumCongruence.At(op, one, upperFibre,
							c.TermAs[Fun[Set[Complex], Complex]]("λV:set(complex). adic_norm(F, E, P, W, «upperFactor»(W, V))"),
							topFactor)))
			}))
		outer := a.Have(
			"the iterated norm has the same factors in the outer product",
			"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «middleFactor») = "+
				"module_sum(adic_field(F, P).mul, adic_field(F, P).one, nf_fibre(F, E, P), «innerProduct»)",
			By(iterated, finite_sum.ModuleSumCongruence.At(op, one, middle, middleFactor, innerProduct)))
		a.Show(
			"the direct norm equals the iterated norm at P",
			By(
				prime,
				reindexed,
				parts,
				outer,
				At(finiteReadout, F, L, x, P),
				At(finiteReadout, F, E, a.TermAs[idele]("idele_norm(E, L, x)"), P)))
	})
}

func ideleRestrictEmbedding(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀E L:field_ops(complex). ∀v:(complex → complex).",
		Hypotheses: []string{"nf_extension(E, L)", "v ∈ nf_embeddings(L)"},
		Conclusion: "«restriction» ∈ nf_embeddings(E)",
		Abbrev: Abbrev{
			{Name: "restriction", Text: "λa:complex. COND(a ∈ E.carrier, v(a), complex_of_real(&0))"},
		},
	}, func(
		a *Argument,
		E, L *Expr[FieldOps[Complex]],
		v *Arrow[Complex, Complex],
		extension, embedding Fact,
	) {
		S := a.TermAs[Set[Complex]]("E.carrier")
		ringE := a.TermAs[module_record.RingOps[Complex]]("field_ring(E)")
		ringL := a.TermAs[module_record.RingOps[Complex]]("field_ring(L)")
		complexes := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		restriction := a.TermAs[Fun[Complex, Complex]]("«restriction»")
		subfield := a.Have(
			"the ring of E is the restriction of the ring of L",
			"subfield(L, E.carrier) ∧ field_ring(E) = restrict_ring(field_ring(L), E.carrier)",
			By(extension, number_field_places.ExtensionSubfield.At(E, L)))
		fieldL := a.Have(
			"L is a field",
			"field_on(L)",
			By(
				extension,
				number_field_places.NfExtensionDef.At(E, L),
				number_field_places.NfHostDef.At(L),
				number_field_places.HostRationalExtension.At(L)))
		hom := a.Have(
			"v is a ring homomorphism on L",
			"ring_homomorphism(field_ring(L), complex_ring, v)",
			BySets(embedding, number_field_places.NfEmbeddingsDef.At(L)))
		subring := a.Have(
			"the carrier of E is a subring of L",
			"subring(field_ring(L), E.carrier)",
			By(subfield, fieldL, field.SubfieldSubring.At(L, S)))
		restrictedHom := a.Have(
			"v restricts to a ring homomorphism on E",
			"ring_homomorphism(field_ring(E), complex_ring, v)",
			By(
				Normalized,
				subring,
				subfield,
				hom,
				ring_homomorphism.RingHomRestrictSource.At(ringL, complexes, v, S)))
		padded := a.Have(
			"zero padding preserves the homomorphism on E",
			"ring_homomorphism(field_ring(E), complex_ring, «restriction»)",
			By(
				restrictedHom,
				ring_homomorphism.RingHomCongruence.At(ringE, complexes, v, restriction),
				field.FieldRingDef))
		a.Show(
			"the restriction is a normalized embedding",
			BySets(padded, number_field_places.NfEmbeddingsDef.At(E)))
	})
}

func ideleEmbeddingTowerFibre(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀F E L:field_ops(complex). ∀u w:(complex → complex).",
		Hypotheses: []string{"nf_extension(F, E)", "w ∈ «middle»"},
		Conclusion: "«restrictionFibre» = «extensionFibre»",
		Abbrev: Abbrev{
			{Name: "middle", Text: "{v:complex → complex | " +
				"    v ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ v(b) = u(b))}"},
			{Name: "restrictionFibre", Text: "{v:complex → complex | " +
				"    v ∈ nf_embeddings(L) ∧ " +
				"    (∀b:complex. b ∈ F.carrier ⇒ v(b) = u(b)) ∧ " +
				"    (λa:complex. COND(a ∈ E.carrier, v(a), complex_of_real(&0))) = w}"},
			{Name: "extensionFibre", Text: "{v:complex → complex | " +
				"    v ∈ nf_embeddings(L) ∧ (∀b:complex. b ∈ E.carrier ⇒ v(b) = w(b))}"},
		},
	}, func(
		a *Argument,
		F, E, L *Expr[FieldOps[Complex]],
		u, w *Arrow[Complex, Complex],
		extension, above Fact,
	) {
		base := a.Have(
			"F is contained in E and w embeds E",
			"F.carrier ⊆ E.carrier ∧ w ∈ nf_embeddings(E)",
			BySets(extension, above, number_field_places.NfExtensionDef.At(F, E)))
		padded := a.Have(
			"w is zero outside E",
			"∀a:complex. a ∉ E.carrier ⇒ w(a) = complex_of_real(&0)",
			BySets(base, number_field_places.NfEmbeddingsDef.At(E)))
		agrees := a.Have(
			"w restricts to u on the base",
			"∀b:complex. b ∈ F.carrier ⇒ w(b) = u(b)",
			BySets(above))
		a.Do(Simp(Fwd(set_basic.Extension)))
		a.FixAs[Fun[Complex, Complex]]("v")
		a.Iff()
		a.Forward(
			"restricting to w implies agreement throughout E",
			func(b *Argument, restricts Fact) {
				b.Show(
					"evaluate the normalized restriction inside E",
					BySets(restricts))
			})
		a.Backward(
			"agreement throughout E determines the normalized restriction",
			func(b *Argument, extends Fact) {
				b.Show(
					"use agreement on E and zero outside E",
					BySets(padded, agrees, base, extends))
			})
	})
}

func ideleArchNormTower(
	ctx *Script,
	finitelyManyExtensions, archReadout *GoalStackNode,
) *GoalStackNode {
	restrict := ideleRestrictEmbedding(ctx)
	restrictionFibre := ideleEmbeddingTowerFibre(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀F E L:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
			"∀u:(complex → complex).",
		Hypotheses: []string{"nf_extension(F, E)", "nf_extension(E, L)", "u ∈ nf_embeddings(F)"},
		Conclusion: "snd(idele_norm(F, L, x), u) = snd(idele_norm(F, E, idele_norm(E, L, x)), u)",
		Abbrev: Abbrev{
			{Name: "top", Text: "{v:complex → complex | " +
				"    v ∈ nf_embeddings(L) ∧ (∀b:complex. b ∈ F.carrier ⇒ v(b) = u(b))}"},
			{Name: "middle", Text: "{v:complex → complex | " +
				"    v ∈ nf_embeddings(E) ∧ (∀b:complex. b ∈ F.carrier ⇒ v(b) = u(b))}"},
			{Name: "restriction", Text: "λv:(complex → complex). λa:complex. " +
				"    COND(a ∈ E.carrier, v(a), complex_of_real(&0))"},
			{Name: "innerProduct", Text: "λw:(complex → complex). " +
				"    product({v:complex → complex | v ∈ «top» ∧ «restriction»(v) = w}, snd(x))"},
			{Name: "middleNorm", Text: "snd(idele_norm(E, L, x))"},
		},
	}, func(a *Argument, F, E, L *Expr[FieldOps[Complex]], x *Expr[idele], u *Arrow[Complex, Complex],
		lower, upper, embedding Fact,
	) {
		s := a.TermAs[Set[Fun[Complex, Complex]]]("«top»")
		t := a.TermAs[Set[Fun[Complex, Complex]]]("«middle»")
		r := a.TermAs[Fun[Fun[Complex, Complex], Fun[Complex, Complex]]]("«restriction»")
		values := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("snd(x)")
		inners := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("«innerProduct»")
		norms := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("«middleNorm»")
		hosts := a.Have(
			"the intermediate and top fields are hosts and F is contained in E",
			"nf_host(E) ∧ nf_host(L) ∧ F.carrier ⊆ E.carrier",
			By(
				lower,
				upper,
				number_field_places.NfExtensionDef.At(F, E),
				number_field_places.NfExtensionDef.At(E, L)))
		lands := a.Have(
			"restricting a top embedding gives an intermediate one over u",
			"∀v:(complex → complex). v ∈ «top» ⇒ «restriction»(v) ∈ «middle»",
			Derive(func(c *Argument) {
				v := c.FixAs[Fun[Complex, Complex]]("v")
				above := c.Assume()
				embedsL := c.Have(
					"v embeds the top field",
					"v ∈ nf_embeddings(L)",
					BySets(above))
				embedsE := c.Have(
					"its normalized restriction embeds E",
					"«restriction»(v) ∈ nf_embeddings(E)",
					By(upper, embedsL, At(restrict, E, L, v)))
				c.Show(
					"the restriction still agrees with u on F",
					BySets(above, hosts, embedsE))
			}))
		image := a.Have(
			"the restriction map sends the top fibre into the intermediate fibre",
			"image(«restriction», «top») ⊆ «middle»",
			By(lands, set_image.ImageSubsetIff.At(r, s, t)))
		reindexed := a.Have(
			"split the product over the top fibre by its restriction",
			"product(«top», snd(x)) = product(«middle», «innerProduct»)",
			Simp(Fwd(complex_field.ComplexProductDef)),
			By(
				hosts,
				At(finitelyManyExtensions, F, L, u),
				image,
				comm_monoid.Monoidal.Read(complex_field.MulMonoid),
				monoidal.Regroup.At(a.TermAs[Op[Complex]]("complex_mul"), r, values, s, t)))
		inside := a.Have(
			"each inner product is the norm at the corresponding embedding of E",
			"∀w:(complex → complex). w ∈ «middle» ⇒ «innerProduct»(w) = «middleNorm»(w)",
			Derive(func(c *Argument) {
				w := c.FixAs[Fun[Complex, Complex]]("w")
				above := c.Assume()
				fibre := c.Have(
					"the restriction fibre consists of the extensions of w",
					"{v:complex → complex | v ∈ «top» ∧ «restriction»(v) = w} = "+
						"{v:complex → complex | v ∈ nf_embeddings(L) ∧ (∀b:complex. b ∈ E.carrier ⇒ v(b) = w(b))}",
					By(lower, above, At(restrictionFibre, F, E, L, u, w)))
				embeds := c.Have(
					"w embeds E",
					"w ∈ nf_embeddings(E)",
					BySets(above))
				c.Show(
					"evaluate the intermediate norm at w",
					By(fibre, embeds, At(archReadout, E, L, x, w)))
			}))
		outer := a.Have(
			"the outer product multiplies the intermediate norm values",
			"product(«middle», «innerProduct») = product(«middle», «middleNorm»)",
			By(inside, complex_field.ProductCongruence.At(t, inners, norms)))
		a.Show(
			"identify the direct and iterated norm coordinates",
			By(
				embedding,
				reindexed,
				outer,
				At(archReadout, F, L, x, u),
				At(archReadout, F, E, a.TermAs[idele]("idele_norm(E, L, x)"), u)))
	})
}
