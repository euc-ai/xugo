// lift_coordinates.go — a tuple of the family together with a point over
// the object it lives over is a lift tuple: its entries pushed along the
// tuple's legs. These coordinates commute with pulling a tuple back and with
// deleting an entry, read the coefficient of the common image, and through a
// fibre decomposition turn a cochain into a function of lift tuples, its
// evaluation, from which a cochain is recovered component by component.

package pointed_presheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// componentLiftTupleIn reads a tuple with a lift as a compatible
// tuple of lifts of the family members.
var componentLiftTupleIn = componentLiftTupleInThm{family.Add(registry.ProofEntry{
	Name: "componentLiftTupleIn",
	Key:  "prop_afaca43b0eb813dc",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀z:Z.",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"t ∈ overlap_tuples(C, S, n)",
			"z ∈ P(overlap_source(C, t))",
		},
		Conclusion: "component_lift_tuple(a, t, z) ∈ lift_tuples(C, P, a, S, n)",
		Abbrev: Abbrev{
			{Name: "member", Text: "λj:num. fst(snd(t, j))"},
			{Name: "leg", Text: "λj:num. snd(snd(t, j))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		z *Expr[Z],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"S consists of arrows",
			"the overlap tuple",
			"the lift at the tuple source")
		copresheaf, sConsistsArrows, overlapTuple2, liftTupleSource :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		cop := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"the category",
			"pushforward",
			"identities",
			"composition")
		pushforward, compositionLaw := cop[1], cop[3]
		tuple := b.Conjuncts(
			b.Unfolded(overlapTuple2, cech_complex.OverlapTuplesDef),
			"the degree",
			"the tuple legs and composites",
			"padding")
		zero := b.Ctx().Nat(0)
		zeroActive := b.Have(
			"zero is an active index",
			"0 ≤ n",
			ByArith())
		legs := b.Have(
			"each leg pushes the source lift to a lift over the family member",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "«member»(j) ∈ S ∧ " +
					"a(«leg»(j), z) ∈ P(C.source(«member»(j))) ∧ " +
					"a(«member»(j), a(«leg»(j), z)) = a(C.compose(«member»(j), «leg»(j)), z)",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				valid := c.Assume()
				f, g := c.TermAs[M]("«member»(j)"), c.TermAs[M]("«leg»(j)")
				arrows := c.Have(
					"the entries are composable arrows from the tuple source",
					"«member»(j) ∈ S ∧ "+
						"«member»(j) ∈ C.morphisms ∧ "+
						"«leg»(j) ∈ C.morphisms ∧ "+
						"C.target(«leg»(j)) = C.source(«member»(j)) ∧ "+
						"z ∈ P(C.source(«leg»(j)))",
					BySets(
						valid,
						sConsistsArrows,
						liftTupleSource,
						tuple[1].At(j),
						cech_complex.OverlapSourceDef.At(C, t),
						set_basic.SubsetDef))
				c.Show(
					"pushforward composes and lands over the member source",
					By(arrows, pushforward.At(g, z), compositionLaw.At(g, f, z)))
			}))
		reads := b.Have(
			"the lift tuple reads each active leg",
			"∀j:num. j ≤ n ⇒ component_lift_tuple(a, t, z, j) = («member»(j), a(«leg»(j), z))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				in := c.Assume()
				c.Show(
					"evaluate the encoding at the active coordinate",
					Simp(Fwd(componentLiftTupleDef), Fwd(tuple[0]), Fwd(in)),
					Basic())
			}))
		compatible := b.Have(
			"the resulting lifts have one image",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ≤ n",
				},
				Conclusion: "fst(component_lift_tuple(a, t, z, j)) ∈ S ∧ " +
					"snd(component_lift_tuple(a, t, z, j)) ∈ P(C.source(fst(component_lift_tuple(a, t, z, j)))) ∧ " +
					"a(fst(component_lift_tuple(a, t, z, j)), snd(component_lift_tuple(a, t, z, j))) = " +
					"a(fst(component_lift_tuple(a, t, z, 0)), snd(component_lift_tuple(a, t, z, 0)))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				shape := c.Have(
					"the coordinates at j and zero are the pushed pairs",
					"component_lift_tuple(a, t, z, j) = («member»(j), a(«leg»(j), z)) ∧ "+
						"component_lift_tuple(a, t, z, 0) = («member»(0), a(«leg»(0), z))",
					By(in, zeroActive, reads.At(j), reads.At(zero)))
				pair := c.Conjuncts(
					shape,
					"the j-th pair",
					"the zeroth pair")
				c.Show(
					"the composites of the overlap tuple agree",
					pair[0].Rw(),
					pair[1].Rw(),
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(in, zeroActive, tuple[1].At(j), legs.At(j), legs.At(zero)))
			}))
		pad := b.Have(
			"the tuple is padded past degree n",
			"∀j:num. n < j ⇒ component_lift_tuple(a, t, z, j) = junk",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				other := c.Assume()
				c.Show(
					"the padding clause gives junk",
					Simp(Fwd(componentLiftTupleDef), Fwd(tuple[0])),
					ByArith(other))
			}))
		b.Show(
			"the pushed sequence is a normalized compatible tuple",
			Simp(Fwd(liftTuplesDef)),
			BySets(compatible, pad))
	}),
})}

// componentOfLiftTuple reads the universal property of a
// fibre decomposition as a unique lifted component for a padded tuple.
var componentOfLiftTuple = componentOfLiftTupleThm{family.Add(registry.ProofEntry{
	Name: "componentOfLiftTuple",
	Key:  "prop_a53a8406c2ef89a",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀N:set(prod(num, num → prod(M, M))). " +
			"∀y:(num → prod(M, Z)).",
		Hypotheses: []string{
			"overlap_fibre_decomposition(C, P, a, S, n, N)",
			"y ∈ lift_tuples(C, P, a, S, n)",
		},
		Conclusion: "∃c:prod(num, num → prod(M, M)). ∃z:Z. " +
			"    «represents»(c, z) ∧ " +
			"    (∀c':prod(num, num → prod(M, M)). ∀z':Z. «represents»(c', z') ⇒ c' = c ∧ z' = z)",
		Abbrev: Abbrev{
			{Name: "represents", Text: "λc:prod(num, num → prod(M, M)). λz:Z. " +
				"    c ∈ N ∧ z ∈ P(overlap_source(C, c)) ∧ component_lift_tuple(a, c, z) = y"},
			{Name: "entries agree", Text: "λc:prod(num, num → prod(M, M)). λz:Z. ∀j:num. " +
				"    j ≤ n ⇒ fst(snd(c, j)) = fst(y(j)) ∧ a(snd(snd(c, j)), z) = snd(y(j))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		N *Expr[Set[overlapTuple]],
		y *Arrow[Nat, Prod[M, Z]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the fibre decomposition",
			"the lift tuple")
		fibreDecomposition, liftTuple := hypotheses[0], hypotheses[1]
		fibres := b.Conjuncts(
			b.Unfolded(fibreDecomposition, OverlapFibreDecompositionDef),
			"the tuple decomposition",
			"unique lifting of coordinates")
		decomp := b.Conjuncts(
			b.Unfolded(fibres[0], cech_complex.OverlapDecompositionDef),
			"components are tuples",
			"tuple factorization")
		coordinates := b.Have(
			"the active coordinates are compatible and the others are junk",
			"(∀j:num. "+
				"    j ≤ n ⇒ "+
				"    fst(y(j)) ∈ S ∧ "+
				"    snd(y(j)) ∈ P(C.source(fst(y(j)))) ∧ "+
				"    a(fst(y(j)), snd(y(j))) = a(fst(y(0)), snd(y(0)))) ∧ "+
				"(∀j:num. n < j ⇒ y(j) = junk)",
			BySets(b.Simplified(liftTuple, Fwd(liftTuplesDef))))
		parts := b.Conjuncts(
			coordinates,
			"the active coordinates",
			"padding")
		equivalent := b.Have(
			"the encoding agrees with y exactly when its active entries do",
			Statement{
				Binders: "∀c:prod(num, num → prod(M, M)). ∀z:Z.",
				Hypotheses: []string{
					"c ∈ N",
				},
				Conclusion: "component_lift_tuple(a, c, z) = y ⇔ «entries agree»(c, z)",
			},
			Derive(func(d *Argument) {
				c := d.FixAs[overlapTuple]("c")
				z := d.FixAs[Z]("z")
				tuple := d.Have(
					"the component is a tuple of degree n",
					"c ∈ overlap_tuples(C, S, n)",
					BySets(d.Assume(), decomp[0]))
				d.Show(
					"y is padded past n",
					By(tuple, parts[1], componentLiftTupleEntries.At(C, a, S, n, c, z, y)))
			}))
		c, z, lift := b.Obtain2As[overlapTuple, Z](
			"choose the component and its unique lift",
			"∃c:prod(num, num → prod(M, M)). ∃z:Z. "+
				"    c ∈ N ∧ "+
				"    z ∈ P(overlap_source(C, c)) ∧ "+
				"    «entries agree»(c, z) ∧ "+
				"    (∀c':prod(num, num → prod(M, M)). ∀z':Z. "+
				"        c' ∈ N ∧ z' ∈ P(overlap_source(C, c')) ∧ «entries agree»(c', z') ⇒ c' = c ∧ z' = z)",
			By(parts[0], fibres[1].At(y)))
		laws := b.Conjuncts(
			lift,
			"the component belongs to N",
			"the lift lies over the component",
			"the active entries agree",
			"uniqueness")
		component, lift, agree, unique := laws[0], laws[1], laws[2], laws[3]
		b.Take(c)
		b.Take(z)
		b.Do(SplitConjAll(
			Case(
				"the component belongs to N",
				By(component)),
			Case(
				"the lift lies over the component",
				By(lift)),
			Case(
				"the encoding equals y",
				By(component, agree, equivalent.At(c, z))),
			Case(
				"the lifted component is unique",
				Derive(func(d *Argument) {
					cPrime, zPrime := d.FixAs[overlapTuple]("c'"), d.FixAs[Z]("z'")
					d.Show(
						"another encoding of y has the same active coordinates",
						By(d.Assume(), equivalent.At(cPrime, zPrime), unique.At(cPrime, zPrime)))
				})),
		))
	}),
})}

// componentLiftTuplePull states that precomposing an overlap tuple
// and pushing the lift forward represent the same tuple of lifts.
var componentLiftTuplePull = componentLiftTuplePullThm{family.Add(registry.ProofEntry{
	Name: "componentLiftTuplePull",
	Key:  "prop_a82512c2ccb4d145",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀h:M. " +
			"∀z:Z.",
		Hypotheses: []string{"site_copresheaf(C, P, a)", "t ∈ overlap_tuples(C, S, n)", "h ∈ C.morphisms",
			"C.target(h) = overlap_source(C, t)", "z ∈ P(C.source(h))"},
		Conclusion: "component_lift_tuple(a, overlap_pull(C, t, h), z) = " +
			"component_lift_tuple(a, t, a(h, z))",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		h *Expr[M],
		z *Expr[Z],
		given Fact,
	) {
		f := b.Conjuncts(
			given,
			"the copresheaf",
			"the original tuple",
			"the precomposition arrow",
			"the arrow lands at the tuple source",
			"the lift")
		laws := b.Conjuncts(
			b.Unfolded(f[0], site_points.SiteCopresheafDef),
			"the category",
			"pushforward",
			"identity law",
			"composition law")
		compositionLaw := laws[3]
		tuple := b.Conjuncts(
			b.Unfolded(f[1], cech_complex.OverlapTuplesDef),
			"the tuple degree",
			"the entry laws",
			"padding")
		b.Do(Funext(), Derive(func(c *Argument) {
			j := c.FixAs[Nat]("j")
			c.Cases(c.Term("j ≤ n"))
			c.When(
				"a retained entry",
				func(d *Argument, valid Fact) {
					leg := d.TermAs[M]("snd(snd(t, j))")
					comp := d.Have(
						"push the lift along the composite leg",
						"a(C.compose(snd(snd(t, j)), h), z) = a(snd(snd(t, j)), a(h, z))",
						By(
							valid,
							f[2],
							f[3],
							f[4],
							tuple[1].At(j),
							cech_complex.OverlapSourceDef.At(C, t),
							compositionLaw.At(h, leg, z)))
					d.Show(
						"each entry of the lift tuple is given by the composite pushforward",
						Simp(
							Fwd(componentLiftTupleDef),
							Fwd(cech_complex.OverlapPullDef),
							Fwd(pairs.Fst),
							Fwd(pairs.Snd),
							Fwd(tuple[0]),
							Fwd(valid)),
						By(comp))
				})
			c.Otherwise(
				"a padding entry",
				func(d *Argument, off Fact) {
					d.Show(
						"both lift tuples have junk at the index",
						Simp(
							Fwd(componentLiftTupleDef),
							Fwd(cech_complex.OverlapPullDef),
							Fwd(pairs.Fst),
							Fwd(tuple[0]),
							Fwd(off)),
						Basic())
				})
		}))
	}),
})}

// componentLiftTupleDelete identifies deleting a face before and
// after decoding the tuple of lifts.
var componentLiftTupleDelete = componentLiftTupleDeleteThm{family.Add(registry.ProofEntry{
	Name: "componentLiftTupleDelete",
	Key:  "prop_9d5166db5da17ca9",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀a:(M → Z → Z). " +
			"∀S:set(M). " +
			"∀n i:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀z:Z.",
		Hypotheses: []string{"t ∈ overlap_tuples(C, S, n + 1)"},
		Conclusion: "component_lift_tuple(a, overlap_delete(t, i), z) = " +
			"tuple_take(n + 1, tuple_delete(i, component_lift_tuple(a, t, z)))",
		Abbrev: Abbrev{{Name: "skip", Text: "λj:num. COND(j < i, j, j + 1)"}},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		a *Arrow2[M, Z, Z],
		S *Expr[Set[M]],
		n, i *Expr[Nat],
		t *Expr[overlapTuple],
		z *Expr[Z],
		given Fact,
	) {
		source := b.Conjuncts(
			b.Unfolded(given, cech_complex.OverlapTuplesDef),
			"the tuple degree",
			"the tuple entries",
			"padding")
		face := b.Have(
			"the face records degree n",
			"fst(overlap_delete(t, i)) = n",
			Simp(Fwd(cech_complex.OverlapDeleteDef), Fwd(pairs.Fst), Fwd(source[0])),
			ByArith())
		b.Do(Funext(), Derive(func(c *Argument) {
			c.FixAs[Nat]("j")
			c.Cases(c.Term("j ≤ n"))
			c.When(
				"an active face entry",
				func(d *Argument, in Fact) {
					fits := d.Have(
						"the old entry is active and the new index is below n plus one",
						"«skip»(j) ≤ n + 1 ∧ j < n + 1",
						ByArith(in))
					d.Show(
						"the two sequences skip the same entry",
						Simp(
							Fwd(componentLiftTupleDef),
							Fwd(carrier.TupleTakeDef),
							Fwd(carrier.TupleDeleteDef),
							Fwd(face),
							Fwd(cech_complex.OverlapDeleteDef),
							Fwd(pairs.Snd),
							Fwd(source[0]),
							Fwd(in)),
						By(fits))
				})
			c.Otherwise(
				"a padding entry",
				func(d *Argument, off Fact) {
					d.Show(
						"both faces have junk at the index",
						Simp(
							Fwd(componentLiftTupleDef),
							Fwd(carrier.TupleTakeDef),
							Fwd(carrier.TupleDeleteDef),
							Fwd(face),
							Fwd(off)),
						ByArith(off))
				})
		}))
	}),
})}

// cochainAtLiftTuple reads a cochain value at a lifted tuple using
// its factorization through a lifted component.
var cochainAtLiftTuple = cochainAtLiftTupleThm{family.Add(registry.ProofEntry{
	Name: "cochainAtLiftTuple",
	Key:  "prop_882125bac7d69fb7",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num, num → prod(M, M))). " +
			"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀x:Z.",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"overlap_decomposition(C, S, n, K)",
			"α ∈ site_cech_terms(C, F, «pullback», S, n)",
			"t ∈ overlap_tuples(C, S, n)",
			"x ∈ P(overlap_source(C, t))",
		},
		Conclusion: "∃c:prod(num, num → prod(M, M)). ∃z:Z. " +
			"    c ∈ K ∧ " +
			"    z ∈ P(overlap_source(C, c)) ∧ " +
			"    component_lift_tuple(a, c, z) = component_lift_tuple(a, t, x) ∧ " +
			"    α(c, z) = α(t, x)",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[overlapTuple]],
		α *Arrow[overlapTuple, Fun[Z, D]],
		t *Expr[overlapTuple],
		x *Expr[Z],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"the overlap decomposition",
			"the natural cochain",
			"a tuple of degree n",
			"a lift to its source")
		copresheaf, overlapDecomposition, naturalCochain, tupleDegreeN, liftSource :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		cop := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"the category",
			"pushforward",
			"identities",
			"composition")
		pushforward := cop[1]
		components := b.Conjuncts(
			b.Unfolded(overlapDecomposition, cech_complex.OverlapDecompositionDef),
			"components are tuples",
			"factorization through a component")
		c, k, factor := b.Obtain2As[overlapTuple, M](
			"factor the tuple through its component",
			"∃c:prod(num, num → prod(M, M)). ∃k:M. "+
				"    c ∈ K ∧ "+
				"    k ∈ C.morphisms ∧ "+
				"    C.source(k) = overlap_source(C, t) ∧ "+
				"    C.target(k) = overlap_source(C, c) ∧ "+
				"    t = overlap_pull(C, c, k)",
			By(tupleDegreeN, components[1].At(t)))
		cTuple := b.Have(
			"the component is a tuple of degree n",
			"c ∈ overlap_tuples(C, S, n)",
			BySets(factor, components[0]))
		z := b.TermAs[Z]("a(k, x)")
		zIn := b.Have(
			"the pushed lift lies over the component",
			"a(k, x) ∈ P(overlap_source(C, c))",
			By(factor, liftSource, pushforward.At(k, x)))
		coords := b.Have(
			"the lift tuple of the component are those of the original tuple",
			"component_lift_tuple(a, c, a(k, x)) = component_lift_tuple(a, t, x)",
			By(copresheaf, liftSource, factor, cTuple, componentLiftTuplePull.At(C, P, a, S, n, c, k, x)))
		in := b.Have(
			"x lies in the source of k",
			"x ∈ P(C.source(k))",
			By(liftSource, factor))
		natural := b.Have(
			"naturality gives the restriction along the factorization arrow",
			"α(t) = «pullback»(k, α(c))",
			By(
				naturalCochain,
				cTuple,
				factor,
				cech_complex.InSiteCechTerms.At(C, F,
					b.TermAs[Fun2[M, Fun[Z, D], Fun[Z, D]]]("«pullback»"), S, n, α)))
		eval := b.Have(
			"the cochain agrees at the two lifted tuples",
			"α(c, a(k, x)) = α(t, x)",
			natural.Rw(),
			Simp(Fwd(CopresheafPullbackDef), Fwd(in)),
			Basic())
		b.Take(c)
		b.Take(z)
		b.Show(
			"the lifted component represents the value",
			By(factor, zIn, coords, eval))
	}),
})}

// liftEvaluationAt evaluates a cochain on any representative
// of the prescribed tuple of lifts.
var liftEvaluationAt = liftEvaluationAtThm{family.Add(registry.ProofEntry{
	Name: "liftEvaluationAt",
	Key:  "prop_4f75299f748989da",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num, num → prod(M, M))). " +
			"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀x:Z.",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"overlap_fibre_decomposition(C, P, a, S, n, K)",
			"α ∈ site_cech_terms(C, F, «pullback», S, n)",
			"t ∈ overlap_tuples(C, S, n)",
			"x ∈ P(overlap_source(C, t))",
		},
		Conclusion: "lift_evaluation(C, P, a, K, α, component_lift_tuple(a, t, x)) = α(t, x)",
		Abbrev: Abbrev{
			{Name: "rep", Text: "λc:prod(num, num → prod(M, M)). λz:Z. " +
				"    c ∈ K ∧ " +
				"    z ∈ P(overlap_source(C, c)) ∧ " +
				"    component_lift_tuple(a, c, z) = component_lift_tuple(a, t, x)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[overlapTuple]],
		α *Arrow[overlapTuple, Fun[Z, D]],
		t *Expr[overlapTuple],
		x *Expr[Z],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"the family consists of morphisms",
			"the fibre decomposition",
			"the natural cochain",
			"the overlap tuple",
			"the lift")
		copresheaf, fibreDecomposition, naturalCochain, overlapTuple2, lift :=
			hypotheses[0], hypotheses[2], hypotheses[3], hypotheses[4], hypotheses[5]
		y := b.TermAs[Fun[Nat, Prod[M, Z]]]("component_lift_tuple(a, t, x)")
		dec := b.Have(
			"the components decompose the overlap tuples",
			"overlap_decomposition(C, S, n, K)",
			By(fibreDecomposition, OverlapFibreDecompositionDef.At(C, P, a, S, n, K)))
		valid := b.Have(
			"the overlap tuple and its lift give a lift tuple",
			"component_lift_tuple(a, t, x) ∈ lift_tuples(C, P, a, S, n)",
			By(given, componentLiftTupleIn.At(C, P, a, S, n, t, x)))
		_, _, repr := b.Obtain2As[overlapTuple, Z](
			"take the lifted component of the lift tuple",
			"∃c:prod(num, num → prod(M, M)). ∃z:Z. "+
				"    «rep»(c, z) ∧ (∀c':prod(num, num → prod(M, M)). ∀z':Z. «rep»(c', z') ⇒ c' = c ∧ z' = z)",
			By(fibreDecomposition, valid, componentOfLiftTuple.At(C, P, a, S, n, K, y)))
		cPrime, zPrime, factor := b.Obtain2As[overlapTuple, Z](
			"read the cochain using a factorization",
			"∃c':prod(num, num → prod(M, M)). ∃z':Z. «rep»(c', z') ∧ α(c', z') = α(t, x)",
			By(
				copresheaf,
				dec,
				naturalCochain,
				overlapTuple2,
				lift,
				cochainAtLiftTuple.At(C, P, a, N, F, S, n, K, α, t, x)))
		chosen := b.Have(
			"the evaluation has a representing lift",
			"∃c':prod(num, num → prod(M, M)). ∃z':Z. "+
				"    «rep»(c', z') ∧ lift_evaluation(C, P, a, K, α, component_lift_tuple(a, t, x)) = α(c', z')",
			Simp(Fwd(liftEvaluationDef)),
			By(HilbertDenoted, repr))
		cc, zz, lookup := b.Unpack2As[overlapTuple, Z](chosen, "cc", "zz")
		unique := b.Conjuncts(
			repr,
			"the component lies in K",
			"the lift lies over the component",
			"its coordinates",
			"uniqueness")
		b.Show(
			"uniqueness identifies both values",
			By(factor, lookup, unique[3].At(cPrime, zPrime), unique[3].At(cc, zz)))
	}),
})}

// liftEvaluationValue puts a lift evaluation in the
// coefficient module over the common image.
var liftEvaluationValue = liftEvaluationValueThm{family.Add(registry.ProofEntry{
	Name: "liftEvaluationValue",
	Key:  "prop_10e0b6cfebc919e5",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num, num → prod(M, M))). " +
			"∀α:(prod(num, num → prod(M, M)) → Z → D). " +
			"∀y:(num → prod(M, Z)).",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"overlap_fibre_decomposition(C, P, a, S, n, K)",
			"α ∈ site_cech_terms(C, F, «pullback», S, n)",
			"y ∈ lift_tuples(C, P, a, S, n)",
			"∀W:A. F(W).carrier ⊆ indexed_product_module(P(W), N).carrier",
			"∀f:M. ∀z:Z. f ∈ C.morphisms ∧ z ∈ P(C.source(f)) ⇒ N(a(f, z)) = N(z)",
		},
		Conclusion: "lift_evaluation(C, P, a, K, α, y) ∈ N(a(fst(y(0)), snd(y(0)))).carrier",
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[overlapTuple]],
		α *Arrow[overlapTuple, Fun[Z, D]],
		y *Arrow[Nat, Prod[M, Z]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"the family of arrows",
			"the fibre decomposition",
			"the natural cochain",
			"the lift tuple",
			"the carrier inclusion",
			"coefficients are preserved")
		copresheaf, familyArrows, fibreDecomposition, naturalCochain, liftTuple, carrierInclusion, coefficientsPreserved :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6]
		c, z, lift := b.Obtain2As[overlapTuple, Z](
			"take a lifted component representing y",
			"∃c:prod(num, num → prod(M, M)). ∃z:Z. "+
				"    c ∈ K ∧ z ∈ P(overlap_source(C, c)) ∧ component_lift_tuple(a, c, z) = y",
			By(fibreDecomposition, liftTuple, componentOfLiftTuple.At(C, P, a, S, n, K, y)))
		decomp := b.Have(
			"the family decomposes the overlap tuples",
			"overlap_decomposition(C, S, n, K)",
			By(fibreDecomposition, OverlapFibreDecompositionDef.At(C, P, a, S, n, K)))
		parts := b.Conjuncts(
			b.Unfolded(decomp, cech_complex.OverlapDecompositionDef),
			"the components are overlap tuples",
			"factorization")
		valid := b.Have(
			"the component is a valid degree-n tuple",
			"c ∈ overlap_tuples(C, S, n)",
			BySets(lift, parts[0]))
		W := b.TermAs[A]("overlap_source(C, c)")
		section := b.Have(
			"the section at c belongs to the indexed product",
			"α(c) ∈ indexed_product_module(P(overlap_source(C, c)), N).carrier",
			BySets(
				valid,
				naturalCochain,
				carrierInclusion.At(W),
				cech_complex.InSiteCechTerms.At(C, F,
					b.TermAs[Fun2[M, Fun[Z, D], Fun[Z, D]]]("«pullback»"), S, n, α)))
		at := b.Have(
			"the section value belongs to the factor at z",
			"α(c, z) ∈ N(z).carrier",
			By(
				lift,
				section,
				pointwiseFunctionMembership.At(b.TermAs[Set[Z]]("P(overlap_source(C, c))"), N,
					b.TermAs[Fun[Z, D]]("α(c)"))))
		coefficient := b.Have(
			"the factor at z is the factor at the common image",
			"N(a(fst(y(0)), snd(y(0)))) = N(z)",
			By(
				Normalized,
				copresheaf,
				familyArrows,
				coefficientsPreserved,
				valid,
				lift,
				liftTupleCoefficient.At(C, P, a, N, S, n, c, z)))
		b.Show(
			"compute the evaluation on the lifted component",
			By(
				copresheaf,
				familyArrows,
				fibreDecomposition,
				naturalCochain,
				lift,
				valid,
				at,
				coefficient,
				liftEvaluationAt.At(C, P, a, N, F, S, n, K, α, c, z)))
	}),
})}

// liftTupleCoefficient identifies the coefficient at a
// lift of an overlap with the coefficient at its common image.
var liftTupleCoefficient = liftTupleCoefficientThm{family.Add(registry.ProofEntry{
	Name: "liftTupleCoefficient",
	Key:  "prop_2d8232e923b5b8cb",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀t:prod(num, num → prod(M, M)). " +
			"∀x:Z.",
		Hypotheses: []string{"site_copresheaf(C, P, a)", "S ⊆ C.morphisms", "t ∈ overlap_tuples(C, S, n)",
			"x ∈ P(overlap_source(C, t))",
			"∀f:M. ∀z:Z. f ∈ C.morphisms ∧ z ∈ P(C.source(f)) ⇒ N(a(f, z)) = N(z)"},
		Conclusion: "N( " +
			"    a(fst(component_lift_tuple(a, t, x, 0)), snd(component_lift_tuple(a, t, x, 0)))) = " +
			"N(x)",
		Abbrev: Abbrev{
			{Name: "member", Text: "fst(snd(t, 0))"},
			{Name: "leg", Text: "snd(snd(t, 0))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		t *Expr[overlapTuple],
		x *Expr[Z],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"S consists of arrows",
			"the overlap tuple",
			"the lift at the source",
			"coefficients are preserved")
		copresheaf, sConsistsArrows, overlapTuple2, liftSource, coefficientsPreserved :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		cop := b.Conjuncts(
			b.Unfolded(copresheaf, site_points.SiteCopresheafDef),
			"the category",
			"pushforward",
			"identity",
			"composition")
		pushforward := cop[1]
		tuple := b.Conjuncts(
			b.Unfolded(overlapTuple2, cech_complex.OverlapTuplesDef),
			"tuple degree",
			"the entries",
			"padding")
		valid := b.Have(
			"zero is an entry index",
			"0 ≤ n",
			ByArith())
		f, g := b.TermAs[M]("«member»"), b.TermAs[M]("«leg»")
		arrows := b.Have(
			"both legs of the composite are arrows and x lies over its source",
			"«member» ∈ C.morphisms ∧ "+
				"«leg» ∈ C.morphisms ∧ "+
				"C.target(«leg») = C.source(«member») ∧ "+
				"x ∈ P(C.source(«leg»))",
			BySets(
				valid,
				sConsistsArrows,
				liftSource,
				tuple[1].At(b.Ctx().Nat(0)),
				cech_complex.OverlapSourceDef.At(C, t)))
		y := b.TermAs[Z]("a(«leg», x)")
		push := b.Have(
			"the first image lies over the member source",
			"a(«leg», x) ∈ P(C.source(«member»))",
			By(arrows, pushforward.At(g, x)))
		b.Show(
			"each pushforward preserves the coefficient record",
			Simp(Fwd(componentLiftTupleDef), Fwd(tuple[0]), Fwd(valid), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(arrows, push, coefficientsPreserved.At(g, x), coefficientsPreserved.At(f, y)))
	}),
})}

// cochainFromLiftValues extends prescribed values on lift tuples to a
// Čech cochain, provided the induced section on each component lies in
// its coefficient module.
var cochainFromLiftValues = cochainFromLiftValuesThm{family.Add(registry.ProofEntry{
	Name: "cochainFromLiftValues",
	Key:  "prop_3ee58d41a30b5dd6",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num, num → prod(M, M))). " +
			"∀v:((num → prod(M, Z)) → D).",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"site_presheaf(C, λW:A. F(W).carrier, «pullback»)",
			"S ⊆ C.morphisms",
			"overlap_decomposition(C, S, n, K)",
			"∀c:prod(num, num → prod(M, M)). c ∈ K ⇒ «restriction»(c) ∈ F(overlap_source(C, c)).carrier",
		},
		Conclusion: "∃β:(prod(num, num → prod(M, M)) → Z → D). " +
			"    β ∈ site_cech_terms(C, F, «pullback», S, n) ∧ " +
			"    (∀t:prod(num, num → prod(M, M)). ∀x:Z. " +
			"        t ∈ overlap_tuples(C, S, n) ∧ x ∈ P(overlap_source(C, t)) ⇒ " +
			"        β(t, x) = v(component_lift_tuple(a, t, x)))",
		Abbrev: Abbrev{
			{Name: "restriction", Text: "λc:prod(num, num → prod(M, M)). λz:Z. " +
				"    COND(z ∈ P(overlap_source(C, c)), v(component_lift_tuple(a, c, z)), N(z).zero)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[overlapTuple]],
		v *Arrow[Fun[Nat, Prod[M, Z]], D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"the carrier presheaf",
			"S consists of arrows",
			"the decomposition",
			"the component sections")
		copresheaf, carrierPresheaf, sConsistsArrows, decomposition, componentSections :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		β, lift := b.ObtainAs[Fun[overlapTuple, Fun[Z, D]]](
			"extend the component sections",
			"∃β:(prod(num, num → prod(M, M)) → Z → D). "+
				"    β ∈ site_cech_terms(C, F, «pullback», S, n) ∧ "+
				"    (∀c:prod(num, num → prod(M, M)). c ∈ K ⇒ β(c) = «restriction»(c))",
			By(
				carrierPresheaf,
				sConsistsArrows,
				decomposition,
				componentSections,
				cech_complex.CechExtendComponentValues.At(
					C,
					F,
					b.TermAs[Fun2[M, Fun[Z, D], Fun[Z, D]]]("«pullback»"),
					S,
					n,
					K,
					b.TermAs[Fun[overlapTuple, Fun[Z, D]]]("«restriction»"))))
		laws := b.Conjuncts(
			lift,
			"the extended cochain",
			"its values at components")
		extended, values := laws[0], laws[1]
		b.Take(β)
		b.Do(SplitConj(
			Case(
				"the extension is a cochain",
				By(extended)),
			Case(
				"the extension gives the prescribed value at every lifted tuple",
				Derive(func(c *Argument) {
					t, x := c.FixAs[overlapTuple]("t"), c.FixAs[Z]("x")
					valid := c.Assume()
					cc, _, data := c.Obtain2As[overlapTuple, Z](
						"read the cochain at a lifted component",
						"∃c:prod(num, num → prod(M, M)). ∃z:Z. "+
							"    c ∈ K ∧ "+
							"    z ∈ P(overlap_source(C, c)) ∧ "+
							"    component_lift_tuple(a, c, z) = component_lift_tuple(a, t, x) ∧ "+
							"    β(c, z) = β(t, x)",
						By(
							copresheaf,
							decomposition,
							extended,
							valid,
							cochainAtLiftTuple.At(C, P, a, N, F, S, n, K, β, t, x)))
					c.Show(
						"the component has the desired value at its lift",
						By(data, values.At(cc)))
				})),
		))
	}),
})}

// liftEvaluationFinite bounds the support on lift tuples
// by the finite union of the supports over the components.
var liftEvaluationFinite = liftEvaluationFiniteThm{family.Add(registry.ProofEntry{
	Name: "liftEvaluationFinite",
	Key:  "prop_e13cf23f7061e7e7",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀P:(A → set(Z)). " +
			"∀a:(M → Z → Z). " +
			"∀N:(Z → module_ops(B, D)). " +
			"∀F:(A → module_ops(B, Z → D)). " +
			"∀S:set(M). " +
			"∀n:num. " +
			"∀K:set(prod(num, num → prod(M, M))). " +
			"∀α:(prod(num, num → prod(M, M)) → Z → D).",
		Hypotheses: []string{
			"site_copresheaf(C, P, a)",
			"S ⊆ C.morphisms",
			"overlap_fibre_decomposition(C, P, a, S, n, K)",
			"finite(K)",
			"α ∈ site_cech_terms(C, F, «pullback», S, n)",
			"∀f:M. ∀z:Z. f ∈ C.morphisms ∧ z ∈ P(C.source(f)) ⇒ N(a(f, z)) = N(z)",
			"∀c:prod(num, num → prod(M, M)). c ∈ K ⇒ finite(«component support»(c))",
		},
		Conclusion: "finite(«evaluation support»)",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "lift_tuples(C, P, a, S, n)"},
			{Name: "eval", Text: "lift_evaluation(C, P, a, K, α)"},
			{Name: "component support", Text: "λc:prod(num, num → prod(M, M)). " +
				"    {z:Z | z ∈ P(overlap_source(C, c)) ∧ α(c, z) ≠ N(z).zero}"},
			{Name: "evaluation support", Text: "{y:num → prod(M, Z) | " +
				"    y ∈ «tuples» ∧ «eval»(y) ≠ N(«common image»(y)).zero}"},
			{Name: "packed support", Text: "{component_lift_tuple(a, c, z) | " +
				"    c:prod(num, num → prod(M, M)), " +
				"    z:Z | " +
				"    c ∈ K ∧ z ∈ «component support»(c)}"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		P *Arrow2[A, Z, Bool],
		a *Arrow2[M, Z, Z],
		N *Arrow[Z, ModuleOps[B, D]],
		F *Arrow[A, ModuleOps[B, Fun[Z, D]]],
		S *Expr[Set[M]],
		n *Expr[Nat],
		K *Expr[Set[overlapTuple]],
		α *Arrow[overlapTuple, Fun[Z, D]],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the copresheaf",
			"the family consists of morphisms",
			"the fibre decomposition",
			"finitely many components",
			"the natural cochain",
			"pushforward preserves the coefficient record",
			"finite support over each component")
		copresheaf, familyConsistsMorphisms, fibreDecomposition, finitelyManyComponents, naturalCochain, pushforwardPreservesCoefficient, finiteSupportEach :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6]
		dec := b.Have(
			"the components decompose the overlap tuples",
			"overlap_decomposition(C, S, n, K)",
			By(fibreDecomposition, OverlapFibreDecompositionDef.At(C, P, a, S, n, K)))
		decomp := b.Conjuncts(
			b.Unfolded(dec, cech_complex.OverlapDecompositionDef),
			"the components are tuples",
			"the unique factorization")
		packed := b.Have(
			"the packed component supports form a finite set",
			"finite(«packed support»)",
			By(
				finitelyManyComponents,
				finiteSupportEach,
				finite_set.FiniteProductDependent.At(
					b.TermAs[Fun2[overlapTuple, Z, Fun[Nat, Prod[M, Z]]]]("component_lift_tuple(a)"), K,
					b.TermAs[Fun[overlapTuple, Set[Z]]]("«component support»"))))
		subset := b.Have(
			"nonzero evaluation comes from a component support",
			"«evaluation support» ⊆ «packed support»",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				y := c.FixAs[Fun[Nat, Prod[M, Z]]]("y")
				in := c.Assume()
				valid := c.Have(
					"the lift tuple is valid",
					"y ∈ «tuples»",
					BySets(in))
				cc, z, lift := c.Obtain2As[overlapTuple, Z](
					"read the unique lifted component",
					"∃c:prod(num, num → prod(M, M)). ∃z:Z. "+
						"    c ∈ K ∧ z ∈ P(overlap_source(C, c)) ∧ component_lift_tuple(a, c, z) = y",
					By(fibreDecomposition, valid, componentOfLiftTuple.At(C, P, a, S, n, K, y)))
				tuple := c.Have(
					"the component belongs to the overlap tuples",
					"c ∈ overlap_tuples(C, S, n)",
					BySets(lift, decomp[0]))
				reads := c.Have(
					"the evaluation reads the value at this component lift",
					"«eval»(y) = α(c, z)",
					By(
						copresheaf,
						familyConsistsMorphisms,
						fibreDecomposition,
						naturalCochain,
						lift,
						tuple,
						liftEvaluationAt.At(C, P, a, N, F, S, n, K, α, cc, z)))
				coefficient := c.Have(
					"the coefficients at z and at the common image are identical",
					"N(«common image»(y)) = N(z)",
					By(
						copresheaf,
						familyConsistsMorphisms,
						pushforwardPreservesCoefficient,
						lift,
						tuple,
						liftTupleCoefficient.At(C, P, a, N, S, n, cc, z)))
				nonzero := c.Have(
					"z is in the support of the component section",
					"z ∈ «component support»(c)",
					BySets(in, lift, reads, coefficient))
				c.Show(
					"this pair places the lift tuple in the packed support",
					BySets(lift, nonzero))
			}))
		b.Show(
			"the evaluation support is finite",
			By(
				packed,
				subset,
				finite_set.FiniteSubset.At(b.TermAs[Set[Fun[Nat, Prod[M, Z]]]]("«packed support»"),
					b.TermAs[Set[Fun[Nat, Prod[M, Z]]]]("«evaluation support»"))))
	}),
})}
