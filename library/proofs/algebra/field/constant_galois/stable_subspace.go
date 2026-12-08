package constant_galois

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantStableSubspace — a subspace of a finite extension of constants
// stable under every conjugation is spanned by the elements in the base field.
var ConstantStableSubspace = constantStableSubspaceThm{family.Add(registry.ProofEntry{
	Name: "ConstantStableSubspace",
	Key:  "prop_a58254f440f3a97e",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "l", Text: "finite_constants(field_ring(M),card(k),r)"},
			{Name: "C", Text: "constant_composite(M,K,«l»)"},
			{Name: "H", Text: "field_automorphisms(M,K,«C»)"},
			{Name: "V", Text: "regular_module(field_ring(M))"},
			{Name: "scal", Text: "λS:set(A). restrict_ring(field_ring(M),S)"},
			{Name: "vec", Text: "λS:set(A). restrict_module(«V»,S)"},
			{Name: "tr", Text: "λx:A. module_sum(M.add,M.zero,«H»,λg:permutation(A). permutation_map(g,x))"},
			{Name: "coord", Text: "λx:A. λe:A. module_basis_coordinates(«scal»(K),«vec»(«C»),E,x,e)"},
		},
		Binders: "∀M:field_on(A). ∀K k:set(A). ∀r:num. ∀N:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M,k,K)",
			"finite(k)",
			"0<r",
			"N ⊆ «C»",
			"submodule(«scal»(«l»),«V»,N)",
			"∀g:permutation(A). ∀x:A. g ∈ «H» ∧ x ∈ N ⇒ permutation_map(g,x) ∈ N",
		},
		Conclusion: "constant_chart(field_ring(M),«l»,N ∩ K)=N",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, k *Expr[Set[A]],
		r *Expr[Nat],
		N *Expr[Set[A]],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the ambient field is closed",
			"the function field is regular",
			"the constants are finite",
			"the extension degree is positive",
			"N lies in the composite",
			"N is a space over the extended constants",
			"conjugation preserves N")
		m := a.TermAs[FieldOps[A]]("M")
		l := a.TermAs[Set[A]]("«l»")
		V := a.TermAs[module_record.ModuleOps[A, A]]("«V»")
		lv := a.TermAs[module_record.ModuleOps[A, A]]("«vec»(«l»)")
		sk := a.TermAs[module_record.RingOps[A]]("«scal»(k)")
		sl := a.TermAs[module_record.RingOps[A]]("«scal»(«l»)")
		S := a.TermAs[Set[A]]("N ∩ K")
		data := a.Conjuncts(
			GroupPremises(M, h[0], h[1], h[2], h[3], ConstantCompositeData.At(m, K, k, r)),
			"k is a subfield",
			"K is a subfield",
			"k lies in K",
			"k is closed in K",
			"l is a subfield",
			"k lies in l",
			"l is finite",
			"l is finite over k",
			"the composite is a subfield",
			"K lies in the composite",
			"l lies in the composite")
		ringL := a.Have(
			"the extended constants form a subring",
			"subring(field_ring(M),«l»)",
			By(M, data[4], field.SubfieldSubring.At(m, l)))
		modL := a.Have(
			"the ambient field is a module over l",
			"module_on(«scal»(«l»),«V»)",
			By(M, ringL, fractional_ideal.FieldModuleOn.At(m, l)))
		E, eb := a.ObtainAs[Set[A]](
			"choose a finite basis of l over k",
			"∃E:set(A). finite(E) ∧ module_basis(«scal»(k),«vec»(«l»),E)",
			By(
				data[7],
				field_extension.FiniteExtensionDef.At(m, k, l),
				module_dimension.FiniteDimensionalDef.At(sk, lv)),
			Named("E"))
		ep := a.Conjuncts(
			eb,
			"the basis is finite",
			"the basis spans independently")
		_, dual := a.UnpackAs[Fun[A, A]](
			GroupPremises(M, h[0], h[1], h[2], h[3], ep[0], ep[1], ConstantTraceDual.At(m, K, k, E, r)), "d")
		dp := a.Conjuncts(
			dual,
			"the dual elements are constants",
			"the traces give coordinates")
		traces := a.Conjuncts(
			GroupPremises(M, h[0], h[1], h[2], h[3], ConstantTraceForm.At(m, K, k, r)),
			"the automorphism group is finite",
			"the extension is Galois",
			"the trace is K-linear",
			"it restricts to the constant field trace")
		nk := a.Have(
			"N is also a k-submodule",
			"submodule(«scal»(k),«V»,N)",
			By(h[5], data[5], submodule.SubmoduleRestrictScalars.At(sl, V, N, sk)))
		ksub := a.Have(
			"K is a k-submodule of M",
			"submodule(«scal»(k),«V»,K)",
			By(
				M,
				data[1],
				data[2],
				field.SubfieldSubring.At(m, K),
				fractional_ideal.SubringSubmodule.At(m, k, K)))
		inter := a.Have(
			"the intersection is a k-submodule of M",
			"submodule(«scal»(k),«V»,N ∩ K)",
			By(nk, ksub, submodule.SubmoduleInter.At(sk, V, N, K)))
		lies := a.Have(
			"the intersection belongs to K",
			"N ∩ K ⊆ K",
			BySets())
		restricted := a.Have(
			"the intersection is a k-subspace in K",
			"submodule(«scal»(k),«vec»(K),N ∩ K)",
			By(inter, lies, submodule.SubmoduleRestrict.At(sk, V, K, S)))
		all := a.Have(
			"the constant coordinates of each member of N belong to the intersection",
			"∀x:A. x ∈ N ⇒ (∀e:A. e ∈ E ⇒ «coord»(x,e) ∈ N ∩ K)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				hx := b.Assume()
				e := b.FixAs[A]("e")
				he := b.Assume()
				gx := b.TermAs[A]("d(e)*x")
				de := b.TermAs[A]("d(e)")
				sum := b.TermAs[Fun[symmetric_group.Permutation[A], A]](
					"λg:permutation(A). permutation_map(g,d(e)*x)")
				prod := b.Have(
					"scaling by the dual constant keeps the element in N",
					"d(e)*x ∈ N",
					By(he, hx, h[5], dp[0].At(e), submodule.SubmoduleSmul.At(sl, V, N, de, x)))
				conj := b.Have(
					"all conjugates of this product are in N",
					"∀g:permutation(A). g ∈ «H» ⇒ permutation_map(g,d(e)*x) ∈ N",
					Derive(func(c *Argument) {
						g := c.FixAs[symmetric_group.Permutation[A]]("g")
						hg := c.Assume()
						c.Show(
							"apply stability to the scaled element",
							By(hg, prod, h[6].At(g, gx)))
					}))
				sumIn := b.Have(
					"their finite sum is in N",
					"«tr»(d(e)*x) ∈ N",
					By(
						modL,
						h[5],
						traces[0],
						conj,
						submodule.SubmoduleModuleSum.At(
							sl, V, N, b.TermAs[Set[symmetric_group.Permutation[A]]]("«H»"), sum)))
				productIn := b.Have(
					"the scaled point lies in the composite",
					"d(e)*x ∈ «C»",
					BySets(h[4], prod))
				xIn := b.Have(
					"the original point lies in the composite",
					"x ∈ «C»",
					BySets(h[4], hx))
				trK := b.Have(
					"the trace belongs to K",
					"«tr»(d(e)*x) ∈ K",
					By(productIn, module_homomorphism.HomIn.Read(traces[2])))
				b.Show(
					"the coordinate is this trace",
					BySets(he, xIn, dp[1].At(e, x), sumIn, trK))
			}))
		contains := a.Have(
			"N is contained in the span of its contraction",
			"∀x:A. x ∈ N ⇒ x ∈ constant_chart(field_ring(M),«l»,N ∩ K)",
			Derive(func(b *Argument) {

				x := b.FixAs[A]("x")
				hx := b.Assume()
				b.Show(
					"its coordinates lie in the contracted space",
					BySets(
						hx,
						h[4],
						all.At(x),
						M,
						h[1],
						data[4],
						data[5],
						ep[0],
						ep[1],
						restricted,
						constant_field_extension.ConstantChartCoordinates.At(m, K, k, l, E, S, x)))
			}))
		back := a.Have(
			"the span of the intersection stays in N",
			"constant_chart(field_ring(M),«l»,N ∩ K) ⊆ N",
			BySets(
				h[5],
				constant_field_extension.ConstantChartLeast.At(
					a.TermAs[module_record.RingOps[A]]("field_ring(M)"), l, S, N)))
		a.Show(
			"the span is N",
			BySets(contains, back))
	}),
})}
