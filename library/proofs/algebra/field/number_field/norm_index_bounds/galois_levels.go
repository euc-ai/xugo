// galois_levels.go — the absolute Galois group of a host number field read
// through its finite Galois levels: it shrinks as the field grows, it
// restricts onto the Galois group of each finite Galois extension, and
// finitely many characters of finite order factor through one level.

package norm_index_bounds

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// AbsoluteGroupAntitone — a larger host field has a smaller absolute Galois
// group: an automorphism fixing M pointwise fixes its part L.
var AbsoluteGroupAntitone = absoluteGroupAntitoneThm{family.Add(registry.ProofEntry{
	Name: "AbsoluteGroupAntitone",
	Key:  "prop_e7cb756f0a135b2a",
	Build: family.Theorem(Statement{
		Binders: "∀L M:field_ops(complex).",
		Hypotheses: []string{
			"L.carrier ⊆ M.carrier",
		},
		Conclusion: "nf_absolute(M).carrier ⊆ nf_absolute(L).carrier",
	}, func(a *Argument, L, M *Expr[FieldOps[Complex]], inclusion Fact) {
		a.Show(
			"an automorphism fixing M pointwise fixes L",
			Simp(
				Fwd(NfAbsoluteDef),
				Fwd(field_automorphism.GaloisGroupDef),
				Fwd(field_automorphism.FieldAutomorphismsDef)),
			BySets(inclusion))
	}),
})}

// AbsoluteRestriction — for a finite Galois extension E of F among the host
// number fields, restriction to E is a homomorphism of the absolute Galois
// group of F onto the Galois group of E over F, and the restriction of an
// element agrees with it on E: the algebraic numbers are the separable
// closure of F as of ℚ, and the automorphisms of E over F are those of ℂ.
var AbsoluteRestriction = absoluteRestrictionThm{family.Add(registry.ProofEntry{
	Name: "AbsoluteRestriction",
	Key:  "prop_997be7b8d6822502",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"galois_over(E, F.carrier, E.carrier)",
		},
		Conclusion: "group_homomorphism(nf_absolute(F), " +
			"    nf_relative_group(F, E), " +
			"    permutation_restrict(E.carrier)) ∧ " +
			"image(permutation_restrict(E.carrier), nf_absolute(F).carrier) = " +
			"nf_relative_group(F, E).carrier ∧ " +
			"(∀p:permutation(complex). " +
			"    p ∈ nf_absolute(F).carrier ⇒ " +
			"    ∀x:complex. " +
			"        x ∈ E.carrier ⇒ " +
			"        permutation_map(permutation_restrict(E.carrier, p), x) = permutation_map(p, x))",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], extension, galois Fact) {
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		carrierE := a.TermAs[Set[Complex]]("E.carrier")
		hosts := a.Conjuncts(
			a.Unfolded(extension, number_field_places.NfExtensionDef),
			"F is a host",
			"E is a host",
			"F lies in E")
		atF := a.Conjuncts(
			GroupPremises(hosts[0], number_field_places.HostAlgebraic.At(F)),
			"F has the rationals of ℂ",
			"F is a subfield of ℂ",
			"ℚ lies in F",
			"F is finite over ℚ",
			"F lies in the algebraic numbers")
		subfieldE := a.Have(
			"E is a subfield of ℂ",
			"subfield(complex_field_ops, E.carrier)",
			By(hosts[1], number_field_places.HostAlgebraic.At(E)))
		inside := a.Conjuncts(
			a.Unfolded(hosts[1], number_field_places.NfHostDef),
			"E is a number field",
			"E is ℂ restricted to its carrier")[1]
		galoisC := a.Have(
			"E is Galois over F inside ℂ",
			"galois_over(complex_field_ops, F.carrier, E.carrier)",
			By(
				Normalized,
				inside,
				galois,
				galois_correspondence.RestrictFieldGalois.At(C, carrierE, carrierF, carrierE)))
		automorphisms := a.Have(
			"and its automorphisms over F are those of ℂ",
			"field_automorphisms(E, F.carrier, E.carrier) = "+
				"field_automorphisms(complex_field_ops, F.carrier, E.carrier)",
			By(
				Normalized,
				inside,
				galois_correspondence.RestrictFieldGalois.At(C, carrierE, carrierF, carrierE)))
		closure := a.Have(
			"the separable closure of F in ℂ is that of ℚ, the algebraic numbers",
			"separable_closure(complex_field_ops, F.carrier) = "+
				"separable_closure(complex_field_ops, rational_image(complex_field_ops))",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalEmbedding.Read(complex_field.FieldOn),
				atF[1],
				atF[2],
				atF[4],
				complex_polynomial.AlgebraicallyClosed,
				separable_closure.SeparableClosureIntermediate.Read(complex_field.FieldOn).At(Q, carrierF)))
		restriction := a.Conjuncts(
			GroupPremises(
				atF[1],
				subfieldE,
				hosts[2],
				galoisC,
				complex_polynomial.AlgebraicallyClosed,
				separable_closure.AbsoluteGaloisRestriction.Read(complex_field.FieldOn).At(carrierF, carrierE)),
			"restriction to E is a homomorphism from the automorphisms of the separable closure of F",
			"onto the Galois group of E over F",
			"agreeing on E with the automorphism restricted")
		a.Show(
			"read at the absolute group of F and the Galois group of E over F",
			By(
				closure,
				automorphisms,
				restriction[0],
				restriction[1],
				restriction[2],
				NfAbsoluteDef,
				number_field_places.NfRelativeGroupDef,
				field_automorphism.GaloisGroupDef))
	}),
})}

// CharacterThroughLevel — a character of the absolute Galois group of F
// that kills the absolute group of a Galois host M over F factors through
// restriction to M: M is Galois over F, restriction maps the absolute group
// of F onto the Galois group of M over F, and an element restricting to the
// identity fixes M, so lies in the absolute group of M and in the kernel.
var CharacterThroughLevel = characterThroughLevelThm{family.Add(registry.ProofEntry{
	Name: "CharacterThroughLevel",
	Key:  "prop_db117ec85a301eff",
	Build: family.Theorem(Statement{
		Binders: "∀F M:field_ops(complex). ∀ρ:(permutation(complex) → complex).",
		Hypotheses: []string{
			"nf_extension(F, M)",
			"nf_galois(M)",
			"group_character(nf_absolute(F), ρ)",
			"nf_absolute(M).carrier ⊆ group_kernel(&1, nf_absolute(F).carrier, ρ)",
		},
		Conclusion: "∃χ:(permutation(complex) → complex). " +
			"    group_character(nf_relative_group(F, M), χ) ∧ " +
			"    (∀g:permutation(complex). " +
			"        g ∈ nf_absolute(F).carrier ⇒ ρ(g) = χ(permutation_restrict(M.carrier, g)))",
	}, func(
		a *Argument,
		F, M *Expr[FieldOps[Complex]],
		ρ *Arrow[Permutation[Complex], Complex],
		extension, galoisM, character, trivial Fact,
	) {
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		Q := a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")
		algebraic := a.TermAs[Set[Complex]](
			"separable_closure(complex_field_ops, rational_image(complex_field_ops))")
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		carrierM := a.TermAs[Set[Complex]]("M.carrier")
		hosts := a.Conjuncts(
			a.Unfolded(extension, number_field_places.NfExtensionDef),
			"F is a host",
			"M is a host",
			"F lies in M")
		overQ := a.Conjuncts(
			a.Unfolded(galoisM, number_field_places.NfGaloisDef),
			"M is a host",
			"M is Galois over its rationals")[1]
		atF := a.Conjuncts(
			GroupPremises(hosts[0], number_field_places.HostAlgebraic.At(F)),
			"F has the rationals of ℂ",
			"F is a subfield of ℂ",
			"ℚ lies in F",
			"F is finite over ℚ",
			"F lies in the algebraic numbers")
		atM := a.Conjuncts(
			GroupPremises(hosts[1], number_field_places.HostAlgebraic.At(M)),
			"M has the rationals of ℂ",
			"M is a subfield of ℂ",
			"ℚ lies in M",
			"M is finite over ℚ",
			"M lies in the algebraic numbers")
		inside := a.Conjuncts(
			a.Unfolded(hosts[1], number_field_places.NfHostDef),
			"M is a number field",
			"M is ℂ restricted to its carrier")[1]
		galoisQ := a.Have(
			"M is Galois over ℚ inside ℂ",
			"galois_over(complex_field_ops, rational_image(complex_field_ops), M.carrier)",
			By(
				Normalized,
				inside,
				atM[0],
				overQ,
				galois_correspondence.RestrictFieldGalois.At(C, carrierM, Q, carrierM)))
		galoisF := a.Have(
			"so M is Galois over F, in its own operations as in those of ℂ",
			"galois_over(M, F.carrier, M.carrier)",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				rational_image.RationalEmbedding.Read(complex_field.FieldOn),
				atF[1],
				atM[1],
				atF[2],
				hosts[2],
				galoisQ,
				inside,
				galois_correspondence.GaloisTower.Read(complex_field.FieldOn).At(Q, carrierF, carrierM),
				galois_correspondence.RestrictFieldGalois.At(C, carrierM, carrierF, carrierM)))
		restriction := a.Conjuncts(
			GroupPremises(extension, galoisF, AbsoluteRestriction.At(F, M)),
			"restriction to M is a homomorphism",
			"onto the Galois group of M over F",
			"agreeing on M with the automorphism restricted")
		fixes := a.Have(
			"an automorphism over F restricting to the identity "+
				"on M fixes M, so lies in the absolute group of M",
			Statement{
				Binders: "∀k:permutation(complex).",
				Hypotheses: []string{
					"k ∈ nf_absolute(F).carrier",
					"permutation_restrict(M.carrier, k) = nf_relative_group(F, M).one",
				},
				Conclusion: "k ∈ nf_absolute(M).carrier",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Permutation[Complex]]("k")
				parts := b.Conjuncts(
					b.Assume(),
					"k lies in the absolute group of F",
					"it restricts to the identity on M")
				fixed := b.Have(
					"k fixes M pointwise",
					"∀x:complex. x ∈ M.carrier ⇒ permutation_map(k, x) = x",
					By(
						restriction[2].At(k),
						parts[1],
						parts[0],
						number_field_places.NfRelativeGroupDef,
						field_automorphism.GaloisGroupDef,
						group.RestrictGroupDef,
						symmetric_group.PermutationGroupDef,
						symmetric_group.MapIdentity))
				b.Show(
					"an automorphism over F fixing M is one over M",
					BySets(
						fixed,
						parts[0],
						field_automorphism.FieldAutomorphismsDef.At(C, carrierF, algebraic),
						field_automorphism.FieldAutomorphismsDef.At(C, carrierM, algebraic)))
			}))
		kernel := a.Have(
			"the kernel of restriction to M lies in the kernel of ρ",
			"group_kernel(nf_relative_group(F, M).one, "+
				"    nf_absolute(F).carrier, "+
				"    permutation_restrict(M.carrier)) ⊆ "+
				"group_kernel(&1, nf_absolute(F).carrier, ρ)",
			BySets(fixes, trivial, group_homomorphism.GroupKernelDef))
		a.Show(
			"so ρ descends to the Galois group of M over F",
			By(
				restriction[0],
				restriction[1],
				character,
				kernel,
				group_character.CharacterDescends.At(
					a.TermAs[group.GroupOps[Permutation[Complex]]]("nf_absolute(F)"),
					a.TermAs[group.GroupOps[Permutation[Complex]]]("nf_relative_group(F, M)"),
					a.TermAs[Fun[Permutation[Complex], Permutation[Complex]]]("permutation_restrict(M.carrier)"),
					ρ)))
	}),
})}

// FiniteGaloisLevels — restriction maps the absolute Galois group of F onto
// the Galois group of each finite Galois extension E of F; E and finitely
// many host fields lie in one Galois host; and finitely many characters of
// finite order of the absolute group of F all factor through the Galois
// group over F of one Galois host M holding E and those fields. Each
// character ρ is trivial on the absolute group of an extension lev(ρ) of F;
// a common Galois level M of E, the fields of T and the lev(ρ) has an
// absolute group inside every one of those kernels, so each ρ descends
// through restriction to M.
var FiniteGaloisLevels = finiteGaloisLevelsThm{family.Add(registry.ProofEntry{
	Name: "FiniteGaloisLevels",
	Key:  "prop_3bf52047ccfb77eb",
	Reading: "Absolute Galois restriction surjects onto every finite Galois level. Finitely " +
		"many fields and finite characters admit a common finite normal level in the fixed host.",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀T:set(field_ops(complex)).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"galois_over(E, F.carrier, E.carrier)",
			"finite(T)",
			"∀L:field_ops(complex). L ∈ T ⇒ nf_host(L)",
		},
		Conclusion: "image(permutation_restrict(E.carrier), nf_absolute(F).carrier) = " +
			"nf_relative_group(F, E).carrier ∧ " +
			"(∃K:field_ops(complex). " +
			"    nf_galois(K) ∧ " +
			"    E.carrier ⊆ K.carrier ∧ " +
			"    (∀L:field_ops(complex). L ∈ T ⇒ L.carrier ⊆ K.carrier)) ∧ " +
			"(∀X:set(permutation(complex) → complex). " +
			"    finite(X) ∧ (∀ρ:(permutation(complex) → complex). ρ ∈ X ⇒ nf_character(F, ρ)) ⇒ " +
			"    ∃M:field_ops(complex). " +
			"        nf_galois(M) ∧ " +
			"        E.carrier ⊆ M.carrier ∧ " +
			"        (∀L:field_ops(complex). L ∈ T ⇒ L.carrier ⊆ M.carrier) ∧ " +
			"        (∀ρ:(permutation(complex) → complex). " +
			"            ρ ∈ X ⇒ " +
			"            ∃χ:(permutation(complex) → complex). " +
			"                group_character(nf_relative_group(F, M), χ) ∧ " +
			"                (∀g:permutation(complex). " +
			"                    g ∈ nf_absolute(F).carrier ⇒ ρ(g) = χ(permutation_restrict(M.carrier, g)))))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		T *Expr[Set[FieldOps[Complex]]],
		extension, galois, finiteT, hostsT Fact,
	) {
		carrierF := a.TermAs[Set[Complex]]("F.carrier")
		carrierE := a.TermAs[Set[Complex]]("E.carrier")
		hosts := a.Conjuncts(
			a.Unfolded(extension, number_field_places.NfExtensionDef),
			"F is a host",
			"E is a host",
			"F lies in E")
		a.Show(
			"the three statements in turn",
			SplitConjAll(
				Case(
					"restriction maps the absolute group of F onto the Galois group of E over F",
					By(extension, galois, AbsoluteRestriction.At(F, E))),
				Case(
					"E and the fields of T lie in one Galois host",
					By(hosts[1], finiteT, hostsT, number_field_places.CommonGaloisLevel.At(E, T))),
				Case(
					"finitely many characters of finite order factor through one common Galois level",
					Derive(func(b *Argument) {
						X := b.FixAs[Set[Fun[Permutation[Complex], Complex]]]("X")
						given := b.Conjuncts(
							b.Assume(),
							"X is finite",
							"each member of X is a character of finite order")
						lev, levDef := b.LetAs[Fun[Fun[Permutation[Complex], Complex], FieldOps[Complex]]](
							"lev",
							"λρ:(permutation(complex) → complex). εL:field_ops(complex). "+
								"    nf_extension(F, L) ∧ nf_absolute(L).carrier ⊆ group_kernel(&1, nf_absolute(F).carrier, ρ)")
						levels := b.Have(
							"each ρ in X is a character killing the absolute group of the extension lev(ρ) of F",
							Statement{
								Binders:    "∀ρ:(permutation(complex) → complex).",
								Hypotheses: []string{"ρ ∈ X"},
								Conclusion: "group_character(nf_absolute(F), ρ) ∧ " +
									"nf_extension(F, lev(ρ)) ∧ " +
									"nf_absolute(lev(ρ)).carrier ⊆ group_kernel(&1, nf_absolute(F).carrier, ρ)",
							},
							Derive(func(c *Argument) {
								ρ := c.FixAs[Fun[Permutation[Complex], Complex]]("ρ")
								inX := c.Assume()
								c.Show(
									"ρ has such an extension, and lev(ρ) chooses one",
									By(HilbertDenoted, given[1].At(ρ), inX, levDef, NfCharacterDef))
							}))
						fields := b.TermAs[Set[FieldOps[Complex]]]("T ∪ image(lev, X)")
						finiteFields := b.Have(
							"T with the fields lev(ρ) is finite",
							"finite(T ∪ image(lev, X))",
							By(finiteT, given[0], finite_set.FiniteUnion, finite_set.FiniteImage))
						hostFields := b.Have(
							"and consists of hosts",
							"∀L:field_ops(complex). L ∈ T ∪ image(lev, X) ⇒ nf_host(L)",
							By(hostsT, levels, set_basic.InUnion, set_basic.InImage, number_field_places.NfExtensionDef))
						M, common := b.ObtainAs[FieldOps[Complex]](
							"a Galois host M holding E, the fields of T and each lev(ρ)",
							"∃M:field_ops(complex). "+
								"    nf_galois(M) ∧ "+
								"    E.carrier ⊆ M.carrier ∧ "+
								"    (∀L:field_ops(complex). L ∈ T ∪ image(lev, X) ⇒ L.carrier ⊆ M.carrier)",
							By(hosts[1], finiteFields, hostFields, number_field_places.CommonGaloisLevel.At(E, fields)))
						level := b.Conjuncts(
							common,
							"M is a Galois host",
							"E lies in M",
							"so do the fields of T and each lev(ρ)")
						carrierM := b.TermAs[Set[Complex]]("M.carrier")
						extensionM := b.Have(
							"M is an extension of F",
							"nf_extension(F, M)",
							By(
								level[0],
								hosts[0],
								level[1],
								hosts[2],
								number_field_places.NfGaloisDef,
								number_field_places.NfExtensionDef,
								set_order.SubsetTrans.At(carrierF, carrierE, carrierM)))
						factors := b.Have(
							"each ρ in X factors through the Galois group of M over F",
							Statement{
								Binders:    "∀ρ:(permutation(complex) → complex).",
								Hypotheses: []string{"ρ ∈ X"},
								Conclusion: "∃χ:(permutation(complex) → complex). " +
									"    group_character(nf_relative_group(F, M), χ) ∧ " +
									"    (∀g:permutation(complex). " +
									"        g ∈ nf_absolute(F).carrier ⇒ ρ(g) = χ(permutation_restrict(M.carrier, g)))",
							},
							Derive(func(c *Argument) {
								ρ := c.FixAs[Fun[Permutation[Complex], Complex]]("ρ")
								inX := c.Assume()
								levρ := c.TermAs[FieldOps[Complex]]("lev(ρ)")
								inside := c.Have(
									"lev(ρ) lies in M",
									"lev(ρ).carrier ⊆ M.carrier",
									By(level[2].At(levρ), inX, set_basic.InUnion, set_image.FunInImage.At(lev, X, ρ)))
								c.Show(
									"the absolute group of M lies in that of lev(ρ), which ρ kills, so ρ descends through M",
									By(
										level[0],
										levels.At(ρ),
										inX,
										extensionM,
										inside,
										AbsoluteGroupAntitone.At(levρ, M),
										set_order.SubsetTrans.At(
											c.TermAs[Set[Permutation[Complex]]]("nf_absolute(M).carrier"),
											c.TermAs[Set[Permutation[Complex]]]("nf_absolute(lev(ρ)).carrier"),
											c.TermAs[Set[Permutation[Complex]]]("group_kernel(&1, nf_absolute(F).carrier, ρ)")),
										CharacterThroughLevel.At(F, M, ρ)))
							}))
						b.Take(M)
						b.Show(
							"M is the common level",
							By(level[0], level[1], level[2], factors, set_basic.InUnion))
					}))))
	}),
})}
