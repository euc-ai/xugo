// kernels.go — the linear algebra over ℝ that Huang's argument asks
// for: a homogeneous system with fewer equations than unknowns has a
// nonzero solution, read on a finite majority of the vertices.

package hypercube

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SmallRowsKernel solves a homogeneous system with fewer rows than
// unknowns. Rows may repeat, and the two finite index sets may have
// different element types.
var SmallRowsKernel = smallRowsKernelThm{family.Add(registry.ProofEntry{
	Name: "SmallRowsKernel", Key: "prop_c21bb4e67d14a0ce",
	Build: family.Sections(Statement{
		Binders:    "∀H:set(A). ∀K:set(B). ∀M:B → A → real.",
		Hypotheses: []string{"finite(H)", "finite(K)", "card(K) < card(H)"},
		Conclusion: "∃v:A → real. " +
			"    (∃i:A. i ∈ H ∧ v(i) ≠ &0) ∧ " +
			"    (∀i:A. i ∉ H ⇒ v(i) = &0) ∧ " +
			"    (∀j:B. j ∈ K ⇒ Σ_{i∈H} M(j, i) * v(i) = &0)",
		Abbrev: Abbrev{
			{Name: "row", Text: "λj:B. λi:A. COND(i ∈ H, M(j,i), &0)"},
			{Name: "rows", Text: "image(«row», K)"},
			{Name: "target", Text: "free_module_record(real_ring,«rows»)"},
			{Name: "pair", Text: "λv:A → real. λu:A → real. " +
				"    COND(u ∈ «rows», " +
				"        module_sum(real_ring.add,real_ring.zero,H, λi:A. real_ring.mul(u(i),v(i))),real_ring.zero)"},
			// «product» spells the kernel vector v the body obtains and the row index j it fixes per row.
			{Name: "product", Text: "λi:A. «row»(j,i) * v(i)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		supported := ctx.Lemma(Statement{
			Binders:    "∀S:set(A). ∀v:A → real.",
			Hypotheses: []string{"finite(S)"},
			Conclusion: "v ∈ free_module_record(real_ring, S).carrier ⇔ ∀i:A. i ∉ S ⇒ v(i) = &0",
		},
			func(a *Argument, S *Expr[Set[A]], v *Arrow[A, Real], finite Fact) {
				a.Show(
					"a function supported on the finite set S is a coordinate vector",
					Unfold(free_module.FreeModuleRecordDef),
					Unfold(function_module.FiniteSuppDef),
					Unfold(function_module.FiniteSupportDef),
					BySets(finite, finite_set.FiniteSubset.At(a.TermAs[Set[A]]("fun_support(&0,v)"), S)))
			})
		zeroVector := ctx.Lemma("∀S:set(A). free_module_record(real_ring, S).zero = (λi:A. real_of_num(0))",
			func(a *Argument, S *Expr[Set[A]]) {
				a.Show(
					"the zero vector is zero at every coordinate",
					By(
						Normalized,
						free_module.FreeModuleRecordDef.At(a.TermAs[module_record.RingOps[Real]]("real_ring"), S),
						real_ring.RealRingDef,
						function_module.FunZeroDef))
			})
		scalars := ctx.Lemma("ring_subfield(real_ring, "+
			"    real_field_ops.inv, "+
			"    real_ring.carrier)", func(a *Argument) {
			a.Show(
				"the scalars form a field on the real ring, the ring of the real field",
				By(Normalized, field.FieldRingSubfield.Read(real_field.FieldOn), real_field.RealFieldRing))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Expr[Set[A]],
			K *Expr[Set[B]],
			M *Arrow2[B, A, Real],
			finiteH, finiteK, fewer Fact,
		) {
			row := a.TermAs[Fun2[B, A, Real]]("«row»")
			rows := a.TermAs[Set[Fun[A, Real]]]("«rows»")
			R := a.TermAs[module_record.RingOps[Real]]("real_ring")
			finiteRows := a.Have(
				"there are finitely many distinct rows",
				"finite(«rows»)",
				By(finiteK, finite_set.FiniteImage.At(row, K)))
			fewerRows := a.Have(
				"identifying duplicate rows only decreases their number",
				"card(«rows») < card(H)",
				ByArith(finiteK, fewer, cardinality.CardImageLe.At(row, K)))
			eachRow := a.Have(
				"extending a row by zero puts it in the coordinate space on H",
				"∀j:B. j ∈ K ⇒ «row»(j) ∈ free_module_record(real_ring, H).carrier",
				By(finiteH, At(supported, H)))
			inSpace := a.Have(
				"the row image lies in that space",
				"«rows» ⊆ free_module_record(real_ring, H).carrier",
				By(
					eachRow,
					set_image.ImageSubsetIff.At(
						row, K, a.TermAs[Set[Fun[A, Real]]]("free_module_record(real_ring, H).carrier"))))
			v, kernel := a.ObtainAs[Fun[A, Real]](
				"a nonzero vector pairs to zero against all rows",
				"∃v:A → real. "+
					"    v ∈ free_module_record(real_ring, H).carrier ∧ "+
					"    v ≠ free_module_record(real_ring, H).zero ∧ "+
					"    «pair»(v) = «target».zero",
				By(
					finiteH,
					finiteRows,
					fewerRows,
					inSpace,
					scalars,
					real_ring.CommRingOn,
					module_dimension.PairingKernelVector.At(
						R, a.TermAs[Fun[Real, Real]]("real_field_ops.inv"), H, rows)))
			parts := a.Conjuncts(
				kernel,
				"vector in the domain",
				"nonzero vector",
				"all row pairings vanish")
			inDomain, nonzeroVector, pairingsVanish := parts[0], parts[1], parts[2]
			outside := a.Have(
				"the vector vanishes off H",
				"∀i:A. i ∉ H ⇒ v(i) = &0",
				By(finiteH, inDomain, At(supported, H, v)))
			nonzero := a.Have(
				"some coordinate in H is nonzero",
				"∃i:A. i ∈ H ∧ v(i) ≠ &0",
				By(nonzeroVector, outside, At(zeroVector, H)))
			zeroOnRows := ctx.AtTypeVars(zeroVector, TypeBinder.BindA[Fun[A, Real]]())
			annihilates := a.Have(
				"each original matrix row annihilates the vector",
				"∀j:B. j ∈ K ⇒ Σ_{i∈H} M(j,i)*v(i) = &0",
				Derive(func(b *Argument) {
					j := b.FixAs[B]("j")
					member := b.Assume()
					rowIn := b.Have(
						"the restricted row is among the pairings",
						"«row»(j) ∈ «rows»",
						By(member, set_image.FunInImage.At(row, K, j)))
					atRow := b.Have(
						"evaluate the pairing vector at this row",
						"«pair»(v,«row»(j)) = «target».zero(«row»(j))",
						By(pairingsVanish))
					sumZero := b.Have(
						"the coordinate pairing is zero",
						"module_sum(real_add,&0,H,«product») = &0",
						By(At(zeroOnRows, rows), atRow, rowIn, real_ring.RealRingDef))
					product := b.TermAs[Fun[A, Real]]("«product»")
					ordinary := b.Have(
						"over real scalars this is the usual sum",
						"sum(H,«product») = &0",
						By(finiteH, sumZero, real_sum.RealModuleSum.At(product, H)))
					agree := b.Have(
						"the restriction agrees with M on H",
						"∀i:A. i ∈ H ⇒ «product»(i) = M(j, i) * v(i)",
						ByArith())
					b.Show(
						"the same sum annihilates the original row",
						By(
							agree,
							ordinary,
							real_sum.Congruence.At(H, product, b.TermAs[Fun[A, Real]]("λi:A. M(j,i)*v(i)"))))
				}))
			a.Show(
				"the vector has every requested property",
				Witness(v),
				By(nonzero, outside, annihilates))
		})
	}),
})}

// MajorityKernelVector chooses v supported on H so that Mv is also
// supported on H within V. The rows indexed outside H give fewer
// equations than the number of coordinates available inside H.
var MajorityKernelVector = majorityKernelVectorThm{family.Add(registry.ProofEntry{
	Name: "MajorityKernelVector", Key: "prop_7455838e9c8613ea",
	Build: family.Theorem(Statement{
		Binders:    "∀V H:set(A). ∀M:A → A → real.",
		Hypotheses: []string{"finite(V)", "H ⊆ V", "card(V) < 2 * card(H)"},
		Conclusion: "∃v:A → real. " +
			"    (∃i:A. i ∈ H ∧ v(i) ≠ &0) ∧ " +
			"    (∀i:A. i ∉ H ⇒ v(i) = &0) ∧ " +
			"    (∀j:A. j ∈ V ∧ j ∉ H ⇒ Σ_{i∈V} M(j, i) * v(i) = &0)",
		Abbrev: Abbrev{{Name: "outside", Text: "V ∖ H"}},
	}, func(a *Argument, V, H *Expr[Set[A]], M *Arrow2[A, A, Real], finite, subset, majority Fact) {
		K := a.TermAs[Set[A]]("«outside»")
		finiteH := a.Have(
			"H is finite",
			"finite(H)",
			By(finite, subset, finite_set.FiniteSubset.At(H, V)))
		finiteK := a.Have(
			"the omitted vertices form a finite set",
			"finite(«outside»)",
			By(finite, finite_set.FiniteDiff.At(V, H)))
		smaller := a.Have(
			"there are fewer omitted vertices than retained ones",
			"card(«outside») < card(H)",
			ByArith(finite, subset, majority, cardinality.CardDiff.At(V, H), cardinality.CardSubset.At(H, V)))
		v, kernel := a.ObtainAs[Fun[A, Real]](
			"solve the homogeneous equations for the omitted rows",
			"∃v:A → real. "+
				"    (∃i:A. i ∈ H ∧ v(i) ≠ &0) ∧ "+
				"    (∀i:A. i ∉ H ⇒ v(i) = &0) ∧ "+
				"    (∀j:A. j ∈ «outside» ⇒ Σ_{i∈H} M(j,i)*v(i) = &0)",
			By(finiteH, finiteK, smaller, At(SmallRowsKernel, H, K, M)))
		parts := a.Conjuncts(
			kernel,
			"nonzero on H",
			"zero off H",
			"each omitted row kills v")
		nonzero, zeroOff, omittedRowsKill := parts[0], parts[1], parts[2]
		allRows := a.Have(
			"sum over all vertices for each omitted row",
			"∀j:A. j ∈ V ∧ j ∉ H ⇒ Σ_{i∈V} M(j, i) * v(i) = &0",
			Derive(func(b *Argument) {
				j := b.FixAs[A]("j")
				out := b.Assume()
				inK := b.Have(
					"j indexes an omitted row",
					"j ∈ «outside»",
					By(out, set_basic.InDiff.At(V, H, j)))
				vanishes := b.Have(
					"the added terms vanish off H",
					"∀i:A. i ∈ V ∧ i ∉ H ⇒ M(j, i) * v(i) = &0",
					ByArith(zeroOff))
				b.Show(
					"extending the sum preserves its zero value",
					By(
						inK,
						omittedRowsKill,
						subset,
						vanishes,
						real_sum.Superset.At(H, V, b.TermAs[Fun[A, Real]]("λi:A. M(j,i)*v(i)"))))
			}))
		a.Show(
			"the same nonzero vector has the required support before and after applying M",
			Witness(v),
			By(nonzero, zeroOff, allRows))
	}),
})}
