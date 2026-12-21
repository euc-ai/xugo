// idele_group.go — the idèle group of a number field: two idèles that agree
// at every finite prime and at every embedding are equal, the idèles form an
// abelian group under coordinatewise multiplication, and a nonzero element of
// the field is an idèle on the diagonal.

package idele_class

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/completion_product"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ideleCoordinateEquality — two idèles of K that agree at every finite prime
// and at every embedding are equal: both vanish at every other place, so their
// two coordinate functions agree everywhere.
var ideleCoordinateEquality = ideleCoordinateEqualityThm{family.Add(registry.ProofEntry{
	Name: "ideleCoordinateEquality",
	Key:  "prop_6ef10fbc5f9aa928",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀x y:prod(set(complex) → complex, (complex → complex) → complex).",
		Hypotheses: []string{
			"x ∈ idele_carrier(K)",
			"y ∈ idele_carrier(K)",
			"∀P:set(complex). nf_prime(K, P) ⇒ fst(x, P) = fst(y, P)",
			"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ snd(x, u) = snd(y, u)",
		},
		Conclusion: "x = y",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		x, y *Expr[idele],
		xIn, yIn, finite, arch Fact,
	) {
		padding := a.Have(
			"both idèles vanish off the primes and off the embeddings",
			"(∀P:set(complex). ¬nf_prime(K, P) ⇒ fst(x, P) = &0 ∧ fst(y, P) = &0) ∧ "+
				"(∀u:(complex → complex). u ∉ nf_embeddings(K) ⇒ snd(x, u) = &0 ∧ snd(y, u) = &0)",
			BySets(xIn, yIn, IdeleCarrierDef.At(K)))
		coordinates := a.Have(
			"so both coordinate functions agree everywhere",
			"fst(x) = fst(y) ∧ snd(x) = snd(y)",
			By(finite, arch, padding))
		a.Show(
			"the pair is determined by its two projections",
			By(coordinates, pairs.PairEta.At(x), pairs.PairEta.At(y)))
	}),
})}

// IdeleGroupAbelian — the idèles of a number field form an abelian group under
// coordinatewise multiplication: the restricted product holds the identity and is
// closed under products and inverses, the group laws hold at every place, and two
// idèles commute because they commute at each prime, in the local unit group, and
// at each embedding, in ℂ.
var IdeleGroupAbelian = ideleGroupAbelianThm{family.Add(registry.ProofEntry{
	Name: "IdeleGroupAbelian",
	Key:  "prop_bac54069b953e5eb",
	Build: family.Sections(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "abelian_group_on(idele_group(K))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		groupLaws := ideleGroupOn(ctx, ideleOneIn(ctx), ideleMulIn(ctx), ideleInvIn(ctx))
		return ctx.Theorem(headline, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			G := a.TermAs[group.GroupOps[idele]]("idele_group(K)")
			groupOn := a.Have(
				"the idèles form a group",
				"group_on(idele_group(K))",
				By(host, At(groupLaws, K)))
			commutes := a.Have(
				"two idèles commute at every coordinate",
				Statement{
					Binders:    "∀x y:prod(set(complex) → complex, (complex → complex) → complex).",
					Hypotheses: []string{"x ∈ idele_group(K).carrier", "y ∈ idele_group(K).carrier"},
					Conclusion: "idele_group(K).mul(x, y) = idele_group(K).mul(y, x)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[idele]("x")
					y := b.FixAs[idele]("y")
					members := b.Assume()
					inCarrier := b.Have(
						"both tuples are in the idèle carrier",
						"x ∈ idele_carrier(K) ∧ y ∈ idele_carrier(K)",
						By(IdeleGroupDef.At(K), group.GroupCarrierDef, members))
					products := b.Have(
						"both products are idèles",
						"idele_group(K).mul(x, y) ∈ idele_carrier(K) ∧ idele_group(K).mul(y, x) ∈ idele_carrier(K)",
						By(
							groupOn,
							members,
							IdeleGroupDef.At(K),
							group.GroupCarrierDef,
							group.MulIn.At(G, x, y),
							group.MulIn.At(G, y, x)))
					finite := b.Have(
						"finite coordinates commute",
						Statement{
							Binders:    "∀P:set(complex).",
							Hypotheses: []string{"nf_prime(K, P)"},
							Conclusion: "fst(idele_group(K).mul(x, y), P) = fst(idele_group(K).mul(y, x), P)",
						},
						Derive(func(c *Argument) {
							P := c.FixAs[Set[Complex]]("P")
							prime := c.Assume()
							F := c.TermAs[FieldOps[Complex]]("adic_field(K, P)")
							U := c.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))")
							units := c.Have(
								"the two local components are field units",
								"fst(x, P) ∈ field_units(adic_field(K, P)).carrier ∧ "+
									"fst(y, P) ∈ field_units(adic_field(K, P)).carrier",
								BySets(inCarrier, prime, IdeleCarrierDef.At(K)))
							c.Show(
								"the local product is commutative",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupMulDef), Fwd(pairs.Fst)),
								By(
									host,
									prime,
									adicCompletionModel.At(K, P),
									units,
									At(
										abelian_group.CommOn.Inst[Complex](),
										U,
										c.TermAs[Complex]("fst(x, P)"),
										c.TermAs[Complex]("fst(y, P)")),
									field.FieldUnitsDef.At(F),
									group.GroupMulDef))
						}))
					arch := b.Have(
						"archimedean coordinates commute",
						Statement{
							Binders:    "∀u:(complex → complex).",
							Hypotheses: []string{"u ∈ nf_embeddings(K)"},
							Conclusion: "snd(idele_group(K).mul(x, y), u) = snd(idele_group(K).mul(y, x), u)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Fun[Complex, Complex]]("u")
							embedding := c.Assume()
							c.Show(
								"complex multiplication is commutative",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupMulDef), Fwd(pairs.Snd)),
								ByArith(embedding))
						}))
					b.Show(
						"the two products agree at every place",
						By(
							products,
							finite,
							arch,
							ideleCoordinateEquality.At(
								K,
								b.TermAs[idele]("idele_group(K).mul(x, y)"),
								b.TermAs[idele]("idele_group(K).mul(y, x)"))))
				}))
			a.Show(
				"the group of idèles is abelian",
				By(groupOn, commutes, At(abelian_group.AbelianGroupOn, G)))
		})
	}),
})}

func ideleOneIn(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "idele_group(K).one ∈ idele_carrier(K)",
		Abbrev: Abbrev{
			{Name: "identity", Text: "idele_group(K).one"},
			{Name: "identityExceptions", Text: "{P:set(complex) | " +
				"    nf_prime(K, P) ∧ fst(«identity», P) ∉ adic_units(K, P)}"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		units := a.Have(
			"the identity has a local unit at every finite prime",
			"∀P:set(complex). nf_prime(K, P) ⇒ fst(«identity», P) ∈ adic_units(K, P)",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				prime := b.Assume()
				U := b.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))")
				subgroup := b.Have(
					"the order-zero units are a subgroup",
					"subgroup(field_units(adic_field(K, P)), adic_units(K, P))",
					By(host, prime, adicUnitsSubgroup.At(K, P)))
				b.Show(
					"the completion identity lies in the subgroup",
					Simp(Fwd(IdeleGroupDef), Fwd(IdeleDiagonalDef), Fwd(group.GroupOneDef), Fwd(pairs.Fst)),
					By(
						prime,
						host,
						subgroup,
						adicCompletionModel.At(K, P),
						group.SubgroupOne.At(U, b.TermAs[Set[Complex]]("adic_units(K, P)")),
						field.FieldUnitsDef.At(b.TermAs[FieldOps[Complex]]("adic_field(K, P)")),
						group.GroupOneDef))
			}))
		finiteCoordinates := a.Have(
			"the identity coordinates are nonzero at primes and zero elsewhere",
			"∀P:set(complex). "+
				"    (nf_prime(K, P) ⇒ fst(«identity», P) ∈ field_units(adic_field(K, P)).carrier) ∧ "+
				"    (¬nf_prime(K, P) ⇒ fst(«identity», P) = complex_of_real(&0))",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				b.Do(SplitConj(
					Case(
						"a local unit is a field unit",
						Derive(func(c *Argument) {
							prime := c.Assume()
							c.Show(
								"the component is nonzero",
								BySets(prime, units.At(P), local_fields.AdicUnitsDef.At(K, P)))
						})),
					Case(
						"the identity is padded with zero outside the primes",
						Derive(func(c *Argument) {
							offPrime := c.Assume()
							c.Show(
								"the conditional finite component is zero",
								Simp(Fwd(IdeleGroupDef), Fwd(IdeleDiagonalDef), Fwd(group.GroupOneDef), Fwd(pairs.Fst)),
								ByArith(offPrime))
						}))))
			}))
		empty := a.Have(
			"there are no exceptional primes",
			"«identityExceptions» = ∅",
			BySets(units))
		finitelyMany := a.Have(
			"so there are only finitely many",
			"finite(«identityExceptions»)",
			By(empty, finite_set.FiniteRules))
		archCoordinates := a.Have(
			"the identity is one at the embeddings and respects conjugation",
			"∀u:(complex → complex). "+
				"    (u ∈ nf_embeddings(K) ⇒ "+
				"        snd(«identity», u) ≠ complex_of_real(&0) ∧ "+
				"        snd(«identity», λa:complex. conj(u(a))) = conj(snd(«identity», u))) ∧ "+
				"    (u ∉ nf_embeddings(K) ⇒ snd(«identity», u) = complex_of_real(&0))",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Complex, Complex]]("u")
				b.Do(SplitConj(
					Case(
						"an embedding and its conjugate preserve one",
						Derive(func(c *Argument) {
							embedding := c.Assume()
							conjugate := c.Have(
								"the conjugate embedding belongs to the embedding set",
								"(λa:complex. conj(u(a))) ∈ nf_embeddings(K)",
								By(embedding, number_field_places.ConjugateEmbedding.At(K, u)))
							c.Show(
								"the two components are one and conjugate to each other",
								Simp(Fwd(IdeleGroupDef), Fwd(IdeleDiagonalDef), Fwd(group.GroupOneDef), Fwd(pairs.Snd)),
								ByArith(
									host,
									embedding,
									conjugate,
									number_field_places.EmbeddingMultiplicativeLaws.At(K, u),
									number_field_places.EmbeddingMultiplicativeLaws.At(K,
										c.TermAs[Fun[Complex, Complex]]("λa:complex. conj(u(a))")),
									complex_field.ConjOfReal))
						})),
					Case(
						"zero padding holds outside the embeddings",
						Derive(func(c *Argument) {
							offEmbedding := c.Assume()
							c.Show(
								"the conditional archimedean coordinate is zero",
								Simp(Fwd(IdeleGroupDef), Fwd(IdeleDiagonalDef), Fwd(group.GroupOneDef), Fwd(pairs.Snd)),
								ByArith(offEmbedding))
						}))))
			}))
		a.Show(
			"the diagonal identity satisfies the carrier conditions",
			BySets(finiteCoordinates, finitelyMany, archCoordinates, IdeleCarrierDef.At(K)))
	})
}

func ideleMulIn(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀x y:prod(set(complex) → complex, (complex → complex) → complex).",
		Hypotheses: []string{"nf_host(K)", "x ∈ idele_carrier(K)", "y ∈ idele_carrier(K)"},
		Conclusion: "idele_group(K).mul(x, y) ∈ idele_carrier(K)",
		Abbrev: Abbrev{
			{Name: "result", Text: "idele_group(K).mul(x, y)"},
			{Name: "exceptions", Text: "λz:prod(set(complex) → complex, (complex → complex) → complex). " +
				"    {P:set(complex) | nf_prime(K, P) ∧ fst(z, P) ∉ adic_units(K, P)}"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x, y *Expr[idele], host, xIn, yIn Fact) {
		carrier := IdeleCarrierDef.At(K)
		local := a.Have(
			"the product respects the local multiplicative group and its unit subgroup",
			Statement{
				Binders:    "∀P:set(complex).",
				Hypotheses: []string{"nf_prime(K, P)"},
				Conclusion: "fst(«result», P) ∈ field_units(adic_field(K, P)).carrier ∧ " +
					"(fst(x, P) ∈ adic_units(K, P) ∧ fst(y, P) ∈ adic_units(K, P) ⇒ " +
					"    fst(«result», P) ∈ adic_units(K, P))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				prime := b.Assume()
				U := b.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))")
				D := b.TermAs[FieldOps[Complex]]("adic_field(K, P)")
				xP := b.TermAs[Complex]("fst(x, P)")
				yP := b.TermAs[Complex]("fst(y, P)")
				laws := b.Have(
					"the units of the completion at P form a group with the order-zero subgroup",
					"group_on(field_units(adic_field(K, P))) ∧ "+
						"subgroup(field_units(adic_field(K, P)), adic_units(K, P))",
					By(host, prime, adicCompletionModel.At(K, P), adicUnitsSubgroup.At(K, P)))
				members := b.Have(
					"the given finite components lie in the multiplicative group",
					"fst(x, P) ∈ field_units(adic_field(K, P)).carrier ∧ "+
						"fst(y, P) ∈ field_units(adic_field(K, P)).carrier",
					BySets(prime, xIn, yIn, carrier))
				b.Do(Simp(Fwd(IdeleGroupDef), Fwd(group.GroupMulDef), Fwd(pairs.Fst)))
				b.Do(SplitConj(
					Case(
						"the finite component stays in the multiplicative group",
						By(prime, laws, members, group.MulIn.At(U, xP, yP), field.FieldUnitsDef.At(D), group.GroupMulDef)),
					Case(
						"the finite component stays a local unit under the unit hypothesis",
						Derive(func(c *Argument) {
							units := c.Assume()
							c.Show(
								"the local unit subgroup is closed under the operation",
								By(
									prime,
									laws,
									units,
									group.SubgroupMul.At(
										U, c.TermAs[Set[Complex]]("adic_units(K, P)"), xP, yP),
									field.FieldUnitsDef.At(D),
									group.GroupMulDef))
						}))))
			}))
		finiteCoordinates := a.Have(
			"the finite components are nonzero at primes and zero outside them",
			"∀P:set(complex). "+
				"    (nf_prime(K, P) ⇒ fst(«result», P) ∈ field_units(adic_field(K, P)).carrier) ∧ "+
				"    (¬nf_prime(K, P) ⇒ fst(«result», P) = complex_of_real(&0))",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				b.Do(SplitConj(
					Case(
						"the component at a prime lies in the multiplicative group",
						Derive(func(c *Argument) {
							prime := c.Assume()
							c.Show(
								"the local group law supplies a nonzero value",
								By(prime, local.At(P)))
						})),
					Case(
						"outside the primes the tuple is padded with zero",
						Derive(func(c *Argument) {
							offPrime := c.Assume()
							c.Show(
								"the conditional finite component is zero",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupMulDef), Fwd(pairs.Fst)),
								ByArith(offPrime))
						}))))
			}))
		within := a.Have(
			"every exceptional prime comes from the original idèles",
			"«exceptions»(«result») ⊆ «exceptions»(x) ∪ «exceptions»(y)",
			BySets(local))
		xFinitelyMany := a.Have(
			"the first idèle has finitely many exceptional primes",
			"finite(«exceptions»(x))",
			BySets(xIn, carrier))
		yFinitelyMany := a.Have(
			"the second idèle has finitely many exceptional primes",
			"finite(«exceptions»(y))",
			BySets(yIn, carrier))
		union := a.Have(
			"finitely many primes are exceptional for x or for y",
			"finite(«exceptions»(x) ∪ «exceptions»(y))",
			By(
				xFinitelyMany,
				yFinitelyMany,
				finite_set.FiniteUnion.At(
					a.TermAs[Set[Set[Complex]]]("«exceptions»(x)"),
					a.TermAs[Set[Set[Complex]]]("«exceptions»(y)"))))
		finitelyMany := a.Have(
			"so finitely many primes are exceptional",
			"finite(«exceptions»(«result»))",
			By(
				within,
				union,
				finite_set.FiniteSubset.At(a.TermAs[Set[Set[Complex]]]("«exceptions»(«result»)"),
					a.TermAs[Set[Set[Complex]]]("«exceptions»(x) ∪ «exceptions»(y)"))))
		archCoordinates := a.Have(
			"the archimedean coordinates are nonzero and conjugation-compatible",
			"∀u:(complex → complex). "+
				"    (u ∈ nf_embeddings(K) ⇒ "+
				"        snd(«result», u) ≠ complex_of_real(&0) ∧ "+
				"        snd(«result», λa:complex. conj(u(a))) = conj(snd(«result», u))) ∧ "+
				"    (u ∉ nf_embeddings(K) ⇒ snd(«result», u) = complex_of_real(&0))",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Complex, Complex]]("u")
				b.Do(SplitConj(
					Case(
						"complex conjugation preserves the operation",
						Derive(func(c *Argument) {
							embedding := c.Assume()
							conjugate := c.Have(
								"the conjugate embedding also belongs to the embedding set",
								"(λa:complex. conj(u(a))) ∈ nf_embeddings(K)",
								By(embedding, number_field_places.ConjugateEmbedding.At(K, u)))
							xArch := c.Have(
								"the first component is nonzero and respects conjugation",
								"snd(x, u) ≠ complex_of_real(&0) ∧ snd(x, λa:complex. conj(u(a))) = conj(snd(x, u))",
								BySets(embedding, xIn, carrier))
							yArch := c.Have(
								"the second component is nonzero and respects conjugation",
								"snd(y, u) ≠ complex_of_real(&0) ∧ snd(y, λa:complex. conj(u(a))) = conj(snd(y, u))",
								BySets(embedding, yIn, carrier))
							c.Show(
								"the resulting component is nonzero and respects conjugation",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupMulDef), Fwd(pairs.Snd)),
								ByArith(embedding, conjugate, xArch, yArch, complex_field.ConjMul))
						})),
					Case(
						"zero padding holds outside the embeddings",
						Derive(func(c *Argument) {
							offEmbedding := c.Assume()
							c.Show(
								"the conditional archimedean coordinate is zero",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupMulDef), Fwd(pairs.Snd)),
								ByArith(offEmbedding))
						}))))
			}))
		a.Show(
			"the resulting tuple is an idèle",
			BySets(finiteCoordinates, finitelyMany, archCoordinates, carrier))
	})
}

func ideleInvIn(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀x:prod(set(complex) → complex, (complex → complex) → complex).",
		Hypotheses: []string{"nf_host(K)", "x ∈ idele_carrier(K)"},
		Conclusion: "idele_group(K).inv(x) ∈ idele_carrier(K)",
		Abbrev: Abbrev{
			{Name: "result", Text: "idele_group(K).inv(x)"},
			{Name: "exceptions", Text: "λz:prod(set(complex) → complex, (complex → complex) → complex). " +
				"    {P:set(complex) | nf_prime(K, P) ∧ fst(z, P) ∉ adic_units(K, P)}"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[idele], host, xIn Fact) {
		carrier := IdeleCarrierDef.At(K)
		local := a.Have(
			"the inverse respects the local multiplicative group and its unit subgroup",
			Statement{
				Binders:    "∀P:set(complex).",
				Hypotheses: []string{"nf_prime(K, P)"},
				Conclusion: "fst(«result», P) ∈ field_units(adic_field(K, P)).carrier ∧ " +
					"(fst(x, P) ∈ adic_units(K, P) ⇒ fst(«result», P) ∈ adic_units(K, P))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				prime := b.Assume()
				U := b.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))")
				D := b.TermAs[FieldOps[Complex]]("adic_field(K, P)")
				xP := b.TermAs[Complex]("fst(x, P)")
				laws := b.Have(
					"the units of the completion at P form a group with the order-zero subgroup",
					"group_on(field_units(adic_field(K, P))) ∧ "+
						"subgroup(field_units(adic_field(K, P)), adic_units(K, P))",
					By(host, prime, adicCompletionModel.At(K, P), adicUnitsSubgroup.At(K, P)))
				members := b.Have(
					"the given finite components lie in the multiplicative group",
					"fst(x, P) ∈ field_units(adic_field(K, P)).carrier",
					BySets(prime, xIn, carrier))
				b.Do(Simp(Fwd(IdeleGroupDef), Fwd(group.GroupInvDef), Fwd(pairs.Fst)))
				b.Do(SplitConj(
					Case(
						"the finite component stays in the multiplicative group",
						By(prime, laws, members, group.InvIn.At(U, xP), field.FieldUnitsDef.At(D), group.GroupInvDef)),
					Case(
						"the finite component stays a local unit under the unit hypothesis",
						Derive(func(c *Argument) {
							units := c.Assume()
							c.Show(
								"the local unit subgroup is closed under the operation",
								By(
									prime,
									laws,
									units,
									group.SubgroupInv.At(
										U, c.TermAs[Set[Complex]]("adic_units(K, P)"), xP),
									field.FieldUnitsDef.At(D),
									group.GroupInvDef))
						}))))
			}))
		finiteCoordinates := a.Have(
			"the finite components are nonzero at primes and zero outside them",
			"∀P:set(complex). "+
				"    (nf_prime(K, P) ⇒ fst(«result», P) ∈ field_units(adic_field(K, P)).carrier) ∧ "+
				"    (¬nf_prime(K, P) ⇒ fst(«result», P) = complex_of_real(&0))",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				b.Do(SplitConj(
					Case(
						"the component at a prime lies in the multiplicative group",
						Derive(func(c *Argument) {
							prime := c.Assume()
							c.Show(
								"the local group law supplies a nonzero value",
								By(prime, local.At(P)))
						})),
					Case(
						"outside the primes the tuple is padded with zero",
						Derive(func(c *Argument) {
							offPrime := c.Assume()
							c.Show(
								"the conditional finite component is zero",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupInvDef), Fwd(pairs.Fst)),
								ByArith(offPrime))
						}))))
			}))
		within := a.Have(
			"every exceptional prime comes from the original idèles",
			"«exceptions»(«result») ⊆ «exceptions»(x)",
			BySets(local))

		xFinitelyMany := a.Have(
			"the original idèle has finitely many exceptional primes",
			"finite(«exceptions»(x))",
			BySets(xIn, carrier))
		finitelyMany := a.Have(
			"so finitely many primes are exceptional",
			"finite(«exceptions»(«result»))",
			By(
				within,
				xFinitelyMany,
				finite_set.FiniteSubset.At(a.TermAs[Set[Set[Complex]]]("«exceptions»(«result»)"),
					a.TermAs[Set[Set[Complex]]]("«exceptions»(x)"))))
		archCoordinates := a.Have(
			"the archimedean coordinates are nonzero and conjugation-compatible",
			"∀u:(complex → complex). "+
				"    (u ∈ nf_embeddings(K) ⇒ "+
				"        snd(«result», u) ≠ complex_of_real(&0) ∧ "+
				"        snd(«result», λa:complex. conj(u(a))) = conj(snd(«result», u))) ∧ "+
				"    (u ∉ nf_embeddings(K) ⇒ snd(«result», u) = complex_of_real(&0))",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Complex, Complex]]("u")
				b.Do(SplitConj(
					Case(
						"complex conjugation preserves the operation",
						Derive(func(c *Argument) {
							embedding := c.Assume()
							conjugate := c.Have(
								"the conjugate embedding also belongs to the embedding set",
								"(λa:complex. conj(u(a))) ∈ nf_embeddings(K)",
								By(embedding, number_field_places.ConjugateEmbedding.At(K, u)))
							xArch := c.Have(
								"the first component is nonzero and respects conjugation",
								"snd(x, u) ≠ complex_of_real(&0) ∧ snd(x, λa:complex. conj(u(a))) = conj(snd(x, u))",
								BySets(embedding, xIn, carrier))
							c.Show(
								"the resulting component is nonzero and respects conjugation",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupInvDef), Fwd(pairs.Snd)),
								ByArith(embedding, conjugate, xArch, complex_field.ConjInv))
						})),
					Case(
						"zero padding holds outside the embeddings",
						Derive(func(c *Argument) {
							offEmbedding := c.Assume()
							c.Show(
								"the conditional archimedean coordinate is zero",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupInvDef), Fwd(pairs.Snd)),
								ByArith(offEmbedding))
						}))))
			}))
		a.Show(
			"the resulting tuple is an idèle",
			BySets(finiteCoordinates, finitelyMany, archCoordinates, carrier))
	})
}

// ideleGroupOn — the idèles of a number field form a group: the restricted
// product holds the identity and is closed under products and inverses, and
// the group laws hold one coordinate at a time.
func ideleGroupOn(ctx *Script, oneIn, mulIn, invIn *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀K:field_ops(complex).",
		Hypotheses: []string{"nf_host(K)"},
		Conclusion: "group_on(idele_group(K))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		carrier := IdeleCarrierDef.At(K)
		a.Do(Simp(Fwd(group.GroupOn)))
		a.Do(SplitConjAll(
			Case(
				"the identity lies in the restricted product",
				By(host, At(oneIn, K), IdeleGroupDef)),
			Case(
				"the restricted product is closed under multiplication",
				Derive(func(b *Argument) {
					x := b.FixAs[idele]("x")
					y := b.FixAs[idele]("y")
					members := b.Assume()
					b.Show(
						"the coordinatewise product is an idèle",
						By(host, members, At(mulIn, K, x, y), IdeleGroupDef))
				})),
			Case(
				"the restricted product is closed under inverse",
				Derive(func(b *Argument) {
					x := b.FixAs[idele]("x")
					member := b.Assume()
					b.Show(
						"the coordinatewise inverse is an idèle",
						By(host, member, At(invIn, K, x), IdeleGroupDef))
				})),
			Case(
				"multiplication is associative",
				Derive(func(b *Argument) {
					x := b.FixAs[idele]("x")
					y := b.FixAs[idele]("y")
					z := b.FixAs[idele]("z")
					members := b.Assume()
					xy := b.TermAs[idele]("idele_group(K).mul(x, y)")
					yz := b.TermAs[idele]("idele_group(K).mul(y, z)")
					closed := b.Have(
						"both bracketings are idèles",
						"idele_group(K).mul(x, idele_group(K).mul(y, z)) ∈ idele_carrier(K) ∧ "+
							"idele_group(K).mul(idele_group(K).mul(x, y), z) ∈ idele_carrier(K)",
						By(host, members, At(mulIn, K, y, z), At(mulIn, K, x, yz), At(mulIn, K, x, y), At(mulIn, K, xy, z)))
					finite := b.Have(
						"the bracketings agree at each finite prime",
						Statement{
							Binders:    "∀P:set(complex).",
							Hypotheses: []string{"nf_prime(K, P)"},
							Conclusion: "fst(idele_group(K).mul(x, idele_group(K).mul(y, z)), P) = " +
								"fst(idele_group(K).mul(idele_group(K).mul(x, y), z), P)",
						},
						Derive(func(c *Argument) {
							P := c.FixAs[Set[Complex]]("P")
							prime := c.Assume()
							U := c.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))")
							units := c.Have(
								"all three coordinates are field units",
								"fst(x, P) ∈ field_units(adic_field(K, P)).carrier ∧ "+
									"fst(y, P) ∈ field_units(adic_field(K, P)).carrier ∧ "+
									"fst(z, P) ∈ field_units(adic_field(K, P)).carrier",
								BySets(prime, members, carrier))
							c.Show(
								"the local unit group supplies associativity",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupMulDef), Fwd(pairs.Fst)),
								By(
									host,
									prime,
									adicCompletionModel.At(K, P),
									units,
									group.AssocOn.At(U,
										c.TermAs[Complex]("fst(x, P)"), c.TermAs[Complex]("fst(y, P)"), c.TermAs[Complex]("fst(z, P)")),
									field.FieldUnitsDef.At(c.TermAs[FieldOps[Complex]]("adic_field(K, P)")),
									group.GroupMulDef))
						}))
					arch := b.Have(
						"the bracketings agree at each embedding",
						Statement{
							Binders:    "∀u:(complex → complex).",
							Hypotheses: []string{"u ∈ nf_embeddings(K)"},
							Conclusion: "snd(idele_group(K).mul(x, idele_group(K).mul(y, z)), u) = " +
								"snd(idele_group(K).mul(idele_group(K).mul(x, y), z), u)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Fun[Complex, Complex]]("u")
							embedding := c.Assume()
							c.Show(
								"complex multiplication is associative",
								Simp(Fwd(IdeleGroupDef), Fwd(group.GroupMulDef), Fwd(pairs.Snd)),
								ByArith(embedding))
						}))
					b.Show(
						"the bracketings agree at every place",
						By(
							closed,
							finite,
							arch,
							IdeleGroupDef,
							ideleCoordinateEquality.At(
								K,
								b.TermAs[idele]("idele_group(K).mul(x, idele_group(K).mul(y, z))"),
								b.TermAs[idele]("idele_group(K).mul(idele_group(K).mul(x, y), z)"))))
				})),
			Case(
				"the diagonal identity acts on the left",
				Derive(func(b *Argument) {
					x := b.FixAs[idele]("x")
					member := b.Assume()
					one := b.TermAs[idele]("idele_group(K).one")
					closed := b.Have(
						"the product with the identity is an idèle",
						"idele_group(K).mul(idele_group(K).one, x) ∈ idele_carrier(K)",
						By(host, member, At(oneIn, K), At(mulIn, K, one, x)))
					finite := b.Have(
						"the identity acts on each finite coordinate",
						"∀P:set(complex). nf_prime(K, P) ⇒ fst(idele_group(K).mul(idele_group(K).one, x), P) = fst(x, P)",
						Derive(func(c *Argument) {
							P := c.FixAs[Set[Complex]]("P")
							prime := c.Assume()
							U := c.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))")
							unit := c.Have(
								"the component is a field unit",
								"fst(x, P) ∈ field_units(adic_field(K, P)).carrier",
								BySets(prime, member, carrier))
							c.Show(
								"the local unit identity acts on the component",
								Simp(
									Fwd(IdeleGroupDef),
									Fwd(group.GroupMulDef),
									Fwd(group.GroupOneDef),
									Fwd(IdeleDiagonalDef),
									Fwd(pairs.Fst)),
								By(
									host,
									prime,
									unit,
									adicCompletionModel.At(K, P),
									group.LeftIdentityOn.At(U, c.TermAs[Complex]("fst(x, P)")),
									field.FieldUnitsDef.At(c.TermAs[FieldOps[Complex]]("adic_field(K, P)")),
									group.GroupMulDef))
						}))
					arch := b.Have(
						"the identity acts on each archimedean coordinate",
						Statement{
							Binders:    "∀u:(complex → complex).",
							Hypotheses: []string{"u ∈ nf_embeddings(K)"},
							Conclusion: "snd(idele_group(K).mul(idele_group(K).one, x), u) = snd(x, u)",
						},
						Derive(func(c *Argument) {
							u := c.FixAs[Fun[Complex, Complex]]("u")
							embedding := c.Assume()
							unitImage := c.Have(
								"u sends one to one",
								"u(complex_of_real(&1)) = complex_of_real(&1)",
								By(host, embedding, number_field_places.EmbeddingMultiplicativeLaws.At(K, u)))
							c.Show(
								"complex one acts as the identity",
								Simp(
									Fwd(IdeleGroupDef),
									Fwd(group.GroupMulDef),
									Fwd(group.GroupOneDef),
									Fwd(IdeleDiagonalDef),
									Fwd(pairs.Snd)),
								ByArith(unitImage, embedding))
						}))
					b.Show(
						"the product agrees with x at every place",
						By(
							closed,
							member,
							finite,
							arch,
							IdeleGroupDef,
							ideleCoordinateEquality.At(K, b.TermAs[idele]("idele_group(K).mul(idele_group(K).one, x)"), x)))
				})),
			Case(
				"the inverse gives the identity on the left",
				Derive(func(b *Argument) {
					x := b.FixAs[idele]("x")
					member := b.Assume()
					inverse := b.TermAs[idele]("idele_group(K).inv(x)")
					one := b.TermAs[idele]("idele_group(K).one")
					closed := b.Have(
						"the product of the inverse with x and the identity are idèles",
						"idele_group(K).mul(idele_group(K).inv(x), x) ∈ idele_carrier(K) ∧ "+
							"idele_group(K).one ∈ idele_carrier(K)",
						By(host, member, At(invIn, K, x), At(mulIn, K, inverse, x), At(oneIn, K)))
					finite := b.Have(
						"the finite inverse cancels the finite component",
						Statement{
							Binders:    "∀P:set(complex).",
							Hypotheses: []string{"nf_prime(K, P)"},
							Conclusion: "fst(idele_group(K).mul(idele_group(K).inv(x), x), P) = fst(idele_group(K).one, P)",
						},
						Derive(func(c *Argument) {
							P := c.FixAs[Set[Complex]]("P")
							prime := c.Assume()
							U := c.TermAs[group.GroupOps[Complex]]("field_units(adic_field(K, P))")
							unit := c.Have(
								"the component is a field unit",
								"fst(x, P) ∈ field_units(adic_field(K, P)).carrier",
								BySets(prime, member, carrier))
							c.Show(
								"the local inverse gives the identity component",
								Simp(
									Fwd(IdeleGroupDef),
									Fwd(group.GroupMulDef),
									Fwd(group.GroupInvDef),
									Fwd(group.GroupOneDef),
									Fwd(IdeleDiagonalDef),
									Fwd(pairs.Fst)),
								By(
									host,
									prime,
									unit,
									adicCompletionModel.At(K, P),
									group.LeftInverseOn.At(U, c.TermAs[Complex]("fst(x, P)")),
									field.FieldUnitsDef.At(c.TermAs[FieldOps[Complex]]("adic_field(K, P)")),
									group.GroupMulDef))
						}))
					arch := b.Have(
						"the complex inverse cancels the archimedean coordinate",
						Statement{
							Binders:    "∀u:(complex → complex).",
							Hypotheses: []string{"u ∈ nf_embeddings(K)"},
							Conclusion: "snd(idele_group(K).mul(idele_group(K).inv(x), x), u) = snd(idele_group(K).one, u)",
						},
						Derive(func(c *Argument) {
							u := c.FixAs[Fun[Complex, Complex]]("u")
							embedding := c.Assume()
							unitImage := c.Have(
								"u sends one to one",
								"u(complex_of_real(&1)) = complex_of_real(&1)",
								By(host, embedding, number_field_places.EmbeddingMultiplicativeLaws.At(K, u)))
							nonzero := c.Have(
								"the archimedean coordinate is nonzero",
								"snd(x, u) ≠ complex_of_real(&0)",
								BySets(embedding, member, carrier))
							c.Show(
								"the complex inverse gives the identity component",
								Simp(
									Fwd(IdeleGroupDef),
									Fwd(group.GroupMulDef),
									Fwd(group.GroupInvDef),
									Fwd(group.GroupOneDef),
									Fwd(IdeleDiagonalDef),
									Fwd(pairs.Snd)),
								ByArith(unitImage, nonzero, embedding))
						}))
					b.Show(
						"the product agrees with the identity at every place",
						By(
							closed,
							finite,
							arch,
							IdeleGroupDef,
							ideleCoordinateEquality.At(
								K,
								b.TermAs[idele]("idele_group(K).mul(idele_group(K).inv(x), x)"),
								one)))
				}))))
	})
}

// IdeleDiagonalIn — a nonzero element of a number field sits on the diagonal as
// an idèle: at each finite prime its image in the completion is nonzero and has
// the order of the element, so it fails to be a local unit only at the finitely
// many primes of the element's support; at each embedding its value is nonzero,
// and the conjugate embedding takes the conjugate value.
var IdeleDiagonalIn = ideleDiagonalInThm{family.Add(registry.ProofEntry{
	Name: "IdeleDiagonalIn",
	Key:  "prop_ef683053fe39afd",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀a:complex.",
		Hypotheses: []string{"nf_host(K)", "a ∈ field_units(K).carrier"},
		Conclusion: "idele_diagonal(K, a) ∈ idele_carrier(K)",
		Abbrev: Abbrev{
			{Name: "exceptions", Text: "{P:set(complex) | " +
				"    nf_prime(K, P) ∧ fst(idele_diagonal(K, a), P) ∉ adic_units(K, P)}"},
		},
	}, func(b *Argument, K *Expr[FieldOps[Complex]], a *Expr[Complex], host, unit Fact) {
		nonzero := b.Have(
			"a is a nonzero element of K",
			"a ∈ K.carrier ∧ a ≠ &0",
			By(host, unit, completion_product.InFieldUnits.At(K, a), number_field_places.HostOperations.At(K)))
		local := b.Have(
			"at each prime the image of a is a nonzero element of the completion, of the order of a",
			Statement{
				Binders:    "∀P:set(complex).",
				Hypotheses: []string{"nf_prime(K, P)"},
				Conclusion: "adic_map(K, P, a) ∈ field_units(adic_field(K, P)).carrier ∧ " +
					"adic_order(K, P, adic_map(K, P, a)) = nf_order(K, P, a)",
			},
			Derive(func(c *Argument) {
				P := c.FixAs[Set[Complex]]("P")
				prime := c.Assume()
				completion := c.TermAs[FieldOps[Complex]]("adic_field(K, P)")
				c.Show(
					"the completion map is a ring embedding that keeps the order",
					By(
						host,
						prime,
						nonzero,
						local_field_extension.AdicMapOrder.At(K, P, a),
						adicCompletionModel.At(K, P),
						number_field_places.HostOperations.At(K),
						ring_homomorphism.MapIn.At(
							c.TermAs[module_record.RingOps[Complex]]("field_ring(K)"),
							c.TermAs[module_record.RingOps[Complex]]("field_ring(adic_field(K, P))"),
							c.TermAs[Fun[Complex, Complex]]("adic_map(K, P)"),
							a),
						completion_product.InFieldUnits.At(completion, c.TermAs[Complex]("adic_map(K, P, a)")),
						field.FieldRingDef))
			}))
		embeddings := b.Have(
			"at each embedding u the value u(a) is nonzero, and the conjugate of u is an embedding",
			Statement{
				Binders:    "∀u:(complex → complex).",
				Hypotheses: []string{"u ∈ nf_embeddings(K)"},
				Conclusion: "u(a) ≠ &0 ∧ (λx:complex. conj(u(x))) ∈ nf_embeddings(K)",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Fun[Complex, Complex]]("u")
				embedding := c.Assume()
				c.Show(
					"an embedding keeps a nonzero element off zero",
					ByArith(
						host,
						embedding,
						nonzero,
						number_field_places.EmbeddingAbsPositive.At(K, u, a),
						number_field_places.ConjugateEmbedding.At(K, u)))
			}))
		finiteCoordinates := b.Have(
			"the diagonal coordinates are nonzero in the completions at the primes and zero elsewhere",
			"∀P:set(complex). "+
				"    (nf_prime(K, P) ⇒ fst(idele_diagonal(K, a), P) ∈ field_units(adic_field(K, P)).carrier) ∧ "+
				"    (¬nf_prime(K, P) ⇒ fst(idele_diagonal(K, a), P) = &0)",
			Derive(func(c *Argument) {
				P := c.FixAs[Set[Complex]]("P")
				c.Show(
					"the coordinate at a prime is the image of a",
					Simp(Fwd(IdeleDiagonalDef), Fwd(pairs.Fst)),
					By(local.At(P)))
			}))
		support := b.Have(
			"the image of a fails to be a local unit only at primes of the support of a",
			"«exceptions» ⊆ nf_support(K, a)",
			BySets(
				local,
				local_fields.AdicUnitsDef,
				number_field_places.NfSupportDef.At(K, a),
				IdeleDiagonalDef.At(K, a),
				pairs.Fst))
		finitelyMany := b.Have(
			"so there are finitely many such primes",
			"finite(«exceptions»)",
			By(
				host,
				nonzero,
				support,
				relative_primes.ProductFormula.At(K, a),
				finite_set.FiniteSubset.At(
					b.TermAs[Set[Set[Complex]]]("«exceptions»"),
					b.TermAs[Set[Set[Complex]]]("nf_support(K, a)"))))
		archCoordinates := b.Have(
			"the diagonal coordinates are nonzero and "+
				"conjugation-compatible at the embeddings and zero elsewhere",
			"∀u:(complex → complex). "+
				"    (u ∈ nf_embeddings(K) ⇒ "+
				"        snd(idele_diagonal(K, a), u) ≠ &0 ∧ "+
				"        snd(idele_diagonal(K, a), λx:complex. conj(u(x))) = "+
				"        conj(snd(idele_diagonal(K, a), u))) ∧ "+
				"    (u ∉ nf_embeddings(K) ⇒ snd(idele_diagonal(K, a), u) = &0)",
			Derive(func(c *Argument) {
				u := c.FixAs[Fun[Complex, Complex]]("u")
				c.Show(
					"the coordinate at an embedding is the value of a there",
					Simp(Fwd(IdeleDiagonalDef), Fwd(pairs.Snd)),
					By(embeddings.At(u)))
			}))
		b.Show(
			"the diagonal tuple meets the conditions of the restricted product",
			BySets(finiteCoordinates, finitelyMany, archCoordinates, IdeleCarrierDef.At(K)))
	}),
})}
