// locally_finite_sections.go — locally finite sums of sections on the open site.

package open_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenLocallyFiniteSectionSum — a locally finite family of compatible sections
// has a unique sum. Its restriction to an open where the summands outside a fixed finite index set
// vanish on every subopen is the sum over that set.
var OpenLocallyFiniteSectionSum = openLocallyFiniteSectionSumThm{family.Add(registry.ProofEntry{
	Name: "OpenLocallyFiniteSectionSum",
	Key:  "prop_9a0990fb3fc8d13b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, D)). " +
			"∀res:(morphism_triple(set(A), bool) → D → D). " +
			"∀W:set(A). " +
			"∀S:set(E). " +
			"∀h:(set(A) → E → D).",
		Hypotheses: []string{
			"is_topology(T)",
			"module_site_sheaf(R, open_site(T), open_site_coverage(T), F, res)",
			"W ∈ T",
			"∀V:set(A). ∀i:E. V ∈ T ∧ V ⊆ W ∧ i ∈ S ⇒ h(V, i) ∈ F(V).carrier",
			"∀V Z:set(A). ∀i:E. V ∈ T ∧ Z ∈ T ∧ Z ⊆ V ∧ V ⊆ W ∧ i ∈ S ⇒ res(«incl»(Z, V), h(V, i)) = h(Z, i)",
			"∀x:A. x ∈ W ⇒ ∃V:set(A). ∃K:set(E). V ∈ T ∧ x ∈ V ∧ V ⊆ W ∧ «finite support»(V, K)",
		},
		Conclusion: "∃s:D. " +
			"    s ∈ F(W).carrier ∧ " +
			"    (∀V:set(A). ∀K:set(E). " +
			"        V ∈ T ∧ V ⊆ W ∧ «finite support»(V, K) ⇒ res(«incl»(V, W), s) = «sum»(V, K)) ∧ " +
			"    (∀t:D. " +
			"        t ∈ F(W).carrier ∧ " +
			"        (∀V:set(A). ∀K:set(E). " +
			"            V ∈ T ∧ V ⊆ W ∧ «finite support»(V, K) ⇒ res(«incl»(V, W), t) = «sum»(V, K)) ⇒ " +
			"        t = s)",
		Abbrev: Abbrev{
			{Name: "finite support", Text: "λV:set(A). λK:set(E). " +
				"    finite(K) ∧ K ⊆ S ∧ (∀Z:set(A). ∀i:E. Z ∈ T ∧ Z ⊆ V ∧ i ∈ S ∧ i ∉ K ⇒ h(Z, i) = F(Z).zero)"},
			{Name: "sum", Text: "λV:set(A). λK:set(E). module_sum(F(V).add, F(V).zero, K, h(V))"},
			{Name: "finite domains", Text: "{V:set(A) | V ∈ T ∧ V ⊆ W ∧ (∃K:set(E). «finite support»(V, K))}"},
			{Name: "local indices", Text: "λV:set(A). εK:set(E). «finite support»(V, K)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[B]],
			T *Expr[Set[Set[A]]],
			F *Arrow[Set[A], ModuleOps[B, D]],
			res *Arrow2[MorphismTriple[Set[A], Bool], D, D],
			W *Expr[Set[A]],
			S *Expr[Set[E]],
			h *Arrow2[Set[A], E, D],
			given Fact,
		) {
			facts := a.Conjuncts(
				given,
				"T is a topology",
				"F is a sheaf of modules",
				"W is open",
				"each summand is a section",
				"the summands commute with restriction",
				"a finite set of indices suffices near each point")
			topology, sheaf, open, summands, natural, locallyFinite :=
				facts[0], facts[1], facts[2], facts[3], facts[4], facts[5]
			underlying := a.Have(
				"the section carriers form a sheaf on the topology",
				"sheaf(T, λV:set(A). F(V).carrier, λV Z:set(A). res(«incl»(Z, V)))",
				By(topology, sheaf, site.ModuleSheafSets, OpenSiteSheaf))
			modulePresheaf := a.Have(
				"F is a presheaf of modules on the open site",
				"module_site_presheaf(R, open_site(T), F, res)",
				By(sheaf, site.ModuleSheafPresheaf))
			restrictionLinear := a.Have(
				"restriction along an inclusion is linear",
				"∀V Z:set(A). V ∈ T ∧ Z ∈ T ∧ Z ⊆ V ⇒ module_homomorphism(R, F(V), F(Z), res(«incl»(Z, V)))",
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("V")
					b.FixAs[Set[A]]("Z")
					nested := b.Assume()
					b.Show(
						"the inclusion is an arrow of the open site",
						By(Normalized, nested, modulePresheaf, OpenSiteParts.At(T), site.ModulePresheafLinear))
				}))
			sumIn := a.Have(
				"a finite sum of the sections is a section",
				"∀V:set(A). ∀K:set(E). V ∈ T ∧ V ⊆ W ∧ finite(K) ∧ K ⊆ S ⇒ «sum»(V, K) ∈ F(V).carrier",
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					K := b.FixAs[Set[E]]("K")
					finite := b.Assume()
					additive := b.Have(
						"the section module has a commutative additive monoid",
						"comm_monoid_on(F(V).carrier, F(V).add, F(V).zero)",
						By(
							finite,
							OpenSiteParts.At(T),
							At(site.ModulePresheafModule.Read(modulePresheaf), V),
							module.AddMonoidOn))
					b.Show(
						"finite sums stay in the additive monoid",
						BySets(
							Normalized,
							finite,
							summands,
							finite_sum.ModuleSumIn.Read(additive).At(K, b.TermAs[Fun[E, D]]("h(V)"))))
				}))
			transport := a.Have(
				"a restricted finite sum is the sum of the restricted sections",
				Statement{
					Binders:    "∀V Z:set(A). ∀K:set(E).",
					Hypotheses: []string{"V ∈ T", "Z ∈ T", "V ⊆ W", "Z ⊆ V", "finite(K)", "K ⊆ S"},
					Conclusion: "res(«incl»(Z, V), «sum»(V, K)) = «sum»(Z, K)",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					Z := b.FixAs[Set[A]]("Z")
					K := b.FixAs[Set[E]]("K")
					nested := b.Assume()
					in := b.Have(
						"the summands indexed by K belong to the section module over V",
						"∀i:E. i ∈ K ⇒ h(V, i) ∈ F(V).carrier",
						BySets(nested, summands))
					pointwise := b.Have(
						"each summand restricts to its section over Z",
						"∀i:E. i ∈ K ⇒ res(«incl»(Z, V), h(V, i)) = h(Z, i)",
						BySets(nested, natural))
					b.Show(
						"linearity transports the sum, and the summands agree over Z",
						By(
							nested,
							in,
							restrictionLinear.At(V, Z),
							pointwise,
							module_homomorphism.HomSum.At(
								R,
								F.Apply(V),
								F.Apply(Z),
								b.TermAs[Fun[D, D]]("res(«incl»(Z, V))"),
								K,
								b.TermAs[Fun[E, D]]("h(V)")),
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[D]]("F(Z).add"),
								b.TermAs[D]("F(Z).zero"),
								K,
								b.TermAs[Fun[E, D]]("λi:E. res(«incl»(Z, V), h(V, i))"),
								b.TermAs[Fun[E, D]]("h(Z)"))))
				}))
			widen := a.Have(
				"enlarging a finite support leaves the sum unchanged",
				Statement{
					Binders:    "∀V:set(A). ∀K L:set(E).",
					Hypotheses: []string{"V ∈ T", "V ⊆ W", "«finite support»(V, K)", "finite(L)", "K ⊆ L", "L ⊆ S"},
					Conclusion: "«sum»(V, L) = «sum»(V, K)",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					K := b.FixAs[Set[E]]("K")
					L := b.FixAs[Set[E]]("L")
					nested := b.Assume()
					additive := b.Have(
						"the section module has a commutative additive monoid",
						"comm_monoid_on(F(V).carrier, F(V).add, F(V).zero)",
						By(
							nested,
							OpenSiteParts.At(T),
							At(site.ModulePresheafModule.Read(modulePresheaf), V),
							module.AddMonoidOn))
					b.Show(
						"the added terms are zero",
						BySets(
							Normalized,
							nested,
							summands,
							finite_sum.ModuleSumSupport.Read(additive).At(L, K, b.TermAs[Fun[E, D]]("h(V)"))))
				}))
			shrink := a.Have(
				"a finite support also works on a smaller open",
				"∀V Z:set(A). ∀K:set(E). Z ⊆ V ∧ «finite support»(V, K) ⇒ «finite support»(Z, K)",
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("V")
					b.FixAs[Set[A]]("Z")
					b.FixAs[Set[E]]("K")
					nested := b.Assume()
					b.Show(
						"an open inside Z also lies inside V",
						BySets(Normalized, nested))
				}))
			independent := a.Have(
				"the sum is independent of its finite support",
				Statement{
					Binders:    "∀V:set(A). ∀K L:set(E).",
					Hypotheses: []string{"V ∈ T", "V ⊆ W", "«finite support»(V, K)", "«finite support»(V, L)"},
					Conclusion: "«sum»(V, K) = «sum»(V, L)",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					K := b.FixAs[Set[E]]("K")
					L := b.FixAs[Set[E]]("L")
					both := b.Assume()
					union := b.TermAs[Set[E]]("K ∪ L")
					common := b.Have(
						"the union is a finite enlargement of both supports",
						"finite(K ∪ L) ∧ K ∪ L ⊆ S ∧ K ⊆ K ∪ L ∧ L ⊆ K ∪ L",
						BySets(Normalized, both, finite_set.FiniteUnion.At(K, L)))
					b.Show(
						"both sums agree with the sum over the union",
						By(both, common, widen.At(V, K, union), widen.At(V, L, union)))
				}))
			cover := a.Have(
				"the open sets with a finite support cover W",
				"«finite domains» ⊆ T ∧ ⋃«finite domains» = W",
				SplitConj(
					Case(
						"every member is open by construction",
						BySets()),
					Case(
						"every point of W has such an open neighborhood",
						Derive(func(b *Argument) {
							covered := b.Have(
								"every point lies in the union of these opens",
								"∀x:A. x ∈ W ⇒ x ∈ ⋃«finite domains»",
								Derive(func(c *Argument) {
									x := c.FixAs[A]("x")
									in := c.Assume()
									c.Show(
										"a neighborhood with finite support belongs to the family",
										BySets(Normalized, in, locallyFinite.At(x)))
								}))
							b.Do(Simp(Fwd(set_basic.Extension)))
							x := b.FixAs[A]("x")
							b.Iff()
							b.Forward(
								"each member lies inside W",
								func(c *Argument, in Fact) {
									c.Show(
										"membership in the union gives membership in W",
										BySets(in))
								})
							b.Backward(
								"the neighborhoods cover every point",
								func(c *Argument, in Fact) {
									c.Show(
										"the point lies in the union",
										By(in, covered.At(x)))
								})
						}))))
			localSupport := a.Have(
				"choose a finite support for every member of the cover",
				"∀V:set(A). V ∈ «finite domains» ⇒ V ∈ T ∧ V ⊆ W ∧ «finite support»(V, «local indices»(V))",
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("V")
					in := b.Assume()
					exists := b.Have(
						"a member of the cover is open and has a finite support",
						"V ∈ T ∧ V ⊆ W ∧ (∃K:set(E). «finite support»(V, K))",
						BySets(in))
					b.Show(
						"the chosen support has the stated property",
						By(exists))
				}))
			localIn := a.Have(
				"the finite sum over each member is a section there",
				"∀V:set(A). V ∈ «finite domains» ⇒ «sum»(V, «local indices»(V)) ∈ F(V).carrier",
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					in := b.Assume()
					b.Show(
						"use the finite support of V",
						By(in, localSupport.At(V), sumIn.At(V, b.TermAs[Set[E]]("«local indices»(V)"))))
				}))
			matching := a.Have(
				"the chosen finite sums agree on every overlap",
				Statement{
					Binders:    "∀V Z:set(A).",
					Hypotheses: []string{"V ∈ «finite domains»", "Z ∈ «finite domains»"},
					Conclusion: "res(«incl»(V ∩ Z, V), «sum»(V, «local indices»(V))) = " +
						"res(«incl»(V ∩ Z, Z), «sum»(Z, «local indices»(Z)))",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					Z := b.FixAs[Set[A]]("Z")
					both := b.Assume()
					K := b.TermAs[Set[E]]("«local indices»(V)")
					L := b.TermAs[Set[E]]("«local indices»(Z)")
					intersection := b.TermAs[Set[A]]("V ∩ Z")
					support := b.Have(
						"the two opens have their chosen finite supports",
						"V ∈ T ∧ "+
							"V ⊆ W ∧ "+
							"«finite support»(V, «local indices»(V)) ∧ "+
							"Z ∈ T ∧ "+
							"Z ⊆ W ∧ "+
							"«finite support»(Z, «local indices»(Z))",
						By(both, localSupport.At(V), localSupport.At(Z)))
					overlap := b.Have(
						"the overlap is open and included in both members",
						"V ∩ Z ∈ T ∧ V ∩ Z ⊆ V ∧ V ∩ Z ⊆ Z ∧ V ∩ Z ⊆ W",
						BySets(Normalized, support, topology, topological_space.InterOpen.At(T, V, Z)))
					agree := b.Have(
						"the two supports give the same sum on the overlap",
						"«sum»(V ∩ Z, «local indices»(V)) = «sum»(V ∩ Z, «local indices»(Z))",
						By(
							support,
							overlap,
							shrink.At(V, intersection, K),
							shrink.At(Z, intersection, L),
							independent.At(intersection, K, L)))
					b.Show(
						"restrict both sums to the overlap",
						By(support, overlap, agree, transport.At(V, intersection, K), transport.At(Z, intersection, L)))
				}))
			domains := a.TermAs[Set[Set[A]]]("«finite domains»")
			locals := a.TermAs[Fun[Set[A], D]]("λV:set(A). «sum»(V, «local indices»(V))")
			s, glued := a.ObtainAs[D](
				"glue the compatible finite sums",
				"∃s:D. "+
					"    s ∈ F(W).carrier ∧ "+
					"    (∀V:set(A). V ∈ «finite domains» ⇒ res(«incl»(V, W), s) = «sum»(V, «local indices»(V)))",
				By(open, cover, localIn, matching, At(presheaf.Gluing.Read(underlying), W, domains, locals)))
			sections := a.Conjuncts(
				glued,
				"the sum is a section over W",
				"its restrictions are the chosen local sums")
			in, local := sections[0], sections[1]
			all := a.Have(
				"the global sum restricts to the sum with any valid finite support",
				"∀V:set(A). ∀K:set(E). V ∈ T ∧ V ⊆ W ∧ «finite support»(V, K) ⇒ res(«incl»(V, W), s) = «sum»(V, K)",
				Derive(func(b *Argument) {
					V := b.FixAs[Set[A]]("V")
					K := b.FixAs[Set[E]]("K")
					good := b.Assume()
					member := b.Have(
						"this open belongs to the cover",
						"V ∈ «finite domains»",
						BySets(good))
					b.Show(
						"the chosen finite support gives the same sum as K",
						By(
							Normalized,
							good,
							member,
							localSupport.At(V),
							local.At(V),
							independent.At(V, b.TermAs[Set[E]]("«local indices»(V)"), K)))
				}))
			a.Take(s)
			a.Show(
				"the glued section is characterized by its local sums",
				SplitConj(
					Case(
						"the section has the prescribed restrictions",
						By(in, all)),
					Case(
						"locality makes the section unique",
						Derive(func(b *Argument) {
							t := b.FixAs[D]("t")
							comparison := b.Conjuncts(
								b.Assume(),
								"the competing section over W",
								"its finite-sum restrictions")
							agree := b.Have(
								"the two sections agree on the cover",
								"∀V:set(A). V ∈ «finite domains» ⇒ res(«incl»(V, W), t) = res(«incl»(V, W), s)",
								Derive(func(c *Argument) {
									V := c.FixAs[Set[A]]("V")
									member := c.Assume()
									c.Show(
										"both restrict to the same finite sum",
										By(
											member,
											localSupport.At(V),
											local.At(V),
											comparison[1].At(V, c.TermAs[Set[E]]("«local indices»(V)"))))
								}))
							b.Show(
								"sections agreeing on this cover are equal",
								By(open, cover, comparison[0], in, agree, At(presheaf.Locality.Read(underlying), W, domains, t, s)))
						}))))
		}),
})}
