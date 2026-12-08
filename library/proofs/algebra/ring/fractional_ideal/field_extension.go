package fractional_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// FractionalMulSubfield — the product of two fractional ideals inside a
// subfield K is the same whether it is formed in K or in the whole field:
// both are the span over S of the same products, which lie in K, and K is a
// submodule over S of the field.
var FractionalMulSubfield = fractionalMulSubfieldThm{family.Add(registry.ProofEntry{
	Name: "FractionalMulSubfield",
	Key:  "prop_bec9fc921e687217",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S U V:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subring(field_ring(L), S)",
			"S ⊆ K",
			"U ⊆ K",
			"V ⊆ K",
		},
		Conclusion: "fractional_mul(field_ring(restrict_field(L, K)), S, U, V) = «wfMul»(U, V)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K, S, U, V *Expr[Set[A]],
		subfieldK, subringS, sInK, uInK, vInK Fact,
	) {
		m := a.TermAs[FieldOps[A]]("L")
		scalars := a.TermAs[RingOps[A]]("«wfScalars»")
		field_ := a.TermAs[module_record.ModuleOps[A, A]]("«wfField»")
		products := a.TermAs[Set[A]]("{x * y | x:A, y:A | x ∈ U ∧ y ∈ V}")
		kModule := a.Have(
			"K is a submodule over S of the field",
			"«wfFractional»(K)",
			By(L, subfieldK, sInK, field.SubfieldSubring.At(m, K), SubringSubmodule.At(m, S, K)))
		inK := a.Have(
			"the products of U and V lie in K",
			"{x * y | x:A, y:A | x ∈ U ∧ y ∈ V} ⊆ K",
			BySets(subfieldK, uInK, vInK, field.SubfieldMul))
		spans := a.Have(
			"their span over S is the same in K and in the field",
			"module_span(«wfScalars», restrict_module(«wfField», K), {x * y | x:A, y:A | x ∈ U ∧ y ∈ V}) = "+
				"«wfSpan»({x * y | x:A, y:A | x ∈ U ∧ y ∈ V})",
			By(
				L,
				subringS,
				kModule,
				inK,
				FieldModuleOn.At(m, S),
				linear_independence.SpanRestrict.At(scalars, field_, K, products)))
		a.Show(
			"both products are that span",
			Simp(
				Fwd(FractionalMulDef),
				Rev(field.RestrictFieldRing),
				Fwd(module_record.RestrictRingTwice),
				Fwd(module_record.RegularModuleRestrict)),
			By(spans))
	}),
})}

// InvertibleFieldExtension — the inverse of an invertible fractional
// ideal stays its inverse in a larger ambient field with the same scalars.
var InvertibleFieldExtension = invertibleFieldExtensionThm{family.Add(registry.ProofEntry{
	Name: "InvertibleFieldExtension",
	Key:  "prop_2bc665c688a5449a",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "KRing", Text: "field_ring(restrict_field(L,K))"},
			{Name: "KInv", Text: "fractional_inverse(«KRing»,S,I)"},
		},
		Binders: "∀L:field_on(A). ∀K S I:set(A).",
		Hypotheses: []string{
			"subfield(L,K)",
			"subring(field_ring(L),S)",
			"S ⊆ K",
			"invertible_fractional(«KRing»,S,I)",
		},
		Conclusion: "«wfInvertible»(I) ∧ «wfInverse»(I)=«KInv»",
	}, func(a *Argument, L field.FieldFact[on.L], K, S, I *Expr[Set[A]], given Fact) {
		m := a.TermAs[FieldOps[A]]("L")
		k := a.TermAs[FieldOps[A]]("restrict_field(L,K)")
		R := a.TermAs[RingOps[A]]("field_ring(L)")
		rk := a.TermAs[RingOps[A]]("«KRing»")
		scal := a.TermAs[RingOps[A]]("«wfScalars»")
		base := a.TermAs[RingOps[A]]("restrict_ring(«KRing»,S)")
		V := a.TermAs[module_record.ModuleOps[A, A]]("«wfField»")
		U := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«KRing»)")
		J := a.TermAs[Set[A]]("«KInv»")
		h := a.Conjuncts(
			given,
			"K is a subfield",
			"S is a subring",
			"the scalar ring lies in K",
			"I is invertible in K")
		small := a.Have(
			"the restricted field carries the same scalar ring",
			"field_on(restrict_field(L,K)) ∧ subring(«KRing»,S)",
			By(
				Normalized,
				L,
				h[0],
				h[1],
				h[2],
				field.SubfieldFieldOn.At(m, K),
				comm_ring.SubringRestrict.At(R, S, K),
				field.RestrictFieldRing.At(m, K)))
		orig := a.Simplified(h[3], Fwd(InvertibleFractionalDef))
		inside := a.Have(
			"the original ideal belongs to K",
			"I ⊆ K",
			By(orig, submodule.SubmoduleSubset.At(base, U, I)))
		inverse := a.Have(
			"the original inverse is an S-submodule in K",
			"submodule(restrict_ring(«KRing»,S),regular_module(«KRing»),«KInv»)",
			By(small, inside, FractionalInverseSubmodule.At(k, S, I)))
		both := a.Have(
			"both generating sets lie in K",
			"I ⊆ K ∧ «KInv» ⊆ K",
			By(inside, inverse, submodule.SubmoduleSubset.At(base, U, J)))
		Kmod := a.Have(
			"the subfield is an S-submodule of the ambient field",
			"«wfFractional»(K)",
			By(L, h[0], h[2], field.SubfieldSubring.At(m, K), SubringSubmodule.At(m, S, K)))
		lifted := a.Have(
			"the two S-submodules remain submodules of the larger field",
			"«wfFractional»(I) ∧ «wfFractional»(«KInv»)",
			Derive(func(b *Argument) {
				smaller := b.Have(
					"both submodules use the restriction of the ambient module to K",
					"submodule(«wfScalars»,restrict_module(«wfField»,K),I) ∧ "+
						"submodule(«wfScalars»,restrict_module(«wfField»,K),«KInv»)",
					By(
						orig,
						inverse,
						field.RestrictFieldRing.At(m, K),
						module_record.RestrictRingTwice,
						module_record.RegularModuleRestrict))
				b.Show(
					"apply transitivity of submodules to both ideals",
					By(
						Kmod,
						smaller,
						submodule.SubmoduleTrans.At(scal, V, K, I),
						submodule.SubmoduleTrans.At(scal, V, K, J)))
			}))
		E := a.TermAs[Set[A]]("{x*y | x:A, y:A | x ∈ I ∧ y ∈ «KInv»}")
		gens := a.Have(
			"products of the two ideals lie in K",
			"{x*y | x:A, y:A | x ∈ I ∧ y ∈ «KInv»} ⊆ K",
			BySets(both, small, field.RingOn.AsFact().At(k), comm_ring.MulIn.AsFact().At(rk)))
		spans := a.Have(
			"the S-span of these products is the same in K and L",
			"module_span(«wfScalars»,restrict_module(«wfField»,K),{x*y | x:A, y:A | x ∈ I ∧ y ∈ «KInv»})=module_span( "+
				"    «wfScalars»,«wfField»,{x*y | x:A, y:A | x ∈ I ∧ y ∈ «KInv»})",
			By(L, h[1], Kmod, gens, FieldModuleOn.At(m, S), linear_independence.SpanRestrict.At(scal, V, K, E)))
		product := a.Have(
			"the extended product is still S",
			"«wfMul»(I,«KInv»)=S",
			Derive(func(b *Argument) {
				eq := b.Have(
					"the restricted product computes the same span",
					"fractional_mul(«KRing»,S,I,«KInv»)=«wfMul»(I,«KInv»)",
					Simp(
						Fwd(FractionalMulDef),
						Rev(field.RestrictFieldRing),
						Fwd(module_record.RestrictRingTwice),
						Fwd(module_record.RegularModuleRestrict)),
					By(b.Simplified(spans, Rev(field.RestrictFieldRing))))
				b.Show(
					"use the unit product in K",
					By(Normalized, eq, orig))
			}))
		a.Show(
			"the old inverse gives an inverse in the larger field",
			By(L, h[1], lifted, product, FractionalInverseUnique.At(m, S, I, J)))
	}),
})}

// InvertibleFieldRestriction — an invertible fractional ideal I of S that is
// nonzero and lies, with S, in a subfield K stays invertible in K. Its
// inverse (S : I) lies in K: at a nonzero i in I, x·i lies in S for x in the
// inverse, and x = (x·i)·i⁻¹. The product of I and (S : I) formed in K is the
// one formed in L, which is S, so (S : I) is an inverse of I in K too.
var InvertibleFieldRestriction = invertibleFieldRestrictionThm{family.Add(registry.ProofEntry{
	Name: "InvertibleFieldRestriction",
	Key:  "prop_6576d3a3ef5f25ff",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S I:set(A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subring(field_ring(L), S)",
			"S ⊆ K",
			"I ⊆ K",
			"I ≠ {L.zero}",
			"«wfInvertible»(I)",
		},
		Conclusion: "invertible_fractional(«KRing», S, I)",
		Abbrev: Abbrev{
			{Name: "KRing", Text: "field_ring(restrict_field(L, K))"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], K, S, I *Expr[Set[A]], given Fact) {
		h := a.Conjuncts(
			given,
			"K is a subfield of L",
			"S is a subring of L",
			"S lies in K",
			"I lies in K",
			"I is not zero",
			"I is invertible")
		subfieldK, subringS, sInK, iInK, nonzero, invertible := h[0], h[1], h[2], h[3], h[4], h[5]
		lops := a.TermAs[FieldOps[A]]("L")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		inverse := a.TermAs[Set[A]]("«wfInverse»(I)")
		opened := a.Conjuncts(
			a.Simplified(invertible, Fwd(InvertibleFractionalDef)),
			"I is a fractional ideal",
			"I times its inverse is S")
		fractional, whole := opened[0], opened[1]
		i, member := a.ObtainAs[A](
			"I holds a nonzero member",
			"∃i:A. i ∈ I ∧ i ≠ L.zero",
			BySets(nonzero, fractional, submodule.SubmoduleZero))
		parts := a.Conjuncts(
			member,
			"i lies in I",
			"i is nonzero")
		iInL := a.Have(
			"i lies in L",
			"i ∈ L.carrier",
			BySets(parts[0], iInK, subfieldK, field.SubfieldSubset))
		inverseInK := a.Have(
			"every member of the inverse lies in K",
			"∀x:A. x ∈ «wfInverse»(I) ⇒ x ∈ K",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				xIn := b.Assume()
				multiplies := b.Have(
					"x lies in L and multiplies i into S",
					"x ∈ L.carrier ∧ x * i ∈ S",
					BySets(xIn, parts[0], FractionalInverseDef.At(fieldRing, S, I)))
				inK := b.Have(
					"i and x i lie in K",
					"i ∈ K ∧ x * i ∈ K",
					BySets(parts[0], iInK, sInK, multiplies))
				quotient := b.Have(
					"x is x i divided by i",
					"x = x * i * L.inv(i)",
					ByArith(L, iInL, parts[1], multiplies, field.InvIn.Read(L)))
				b.Show(
					"so x is a product of members of K",
					By(
						Normalized,
						subfieldK,
						inK,
						quotient,
						field.SubfieldInv.At(lops, K, i),
						field.SubfieldMul.At(lops, K, b.TermAs[A]("x * i"), b.TermAs[A]("L.inv(i)"))))
			}))
		inverseSubset := a.Have(
			"the inverse lies in K",
			"«wfInverse»(I) ⊆ K",
			BySets(inverseInK))
		small := a.Conjuncts(
			a.Have(
				"the restriction of L to K is a field with S a subring of it",
				"field_on(restrict_field(L, K)) ∧ subring(«KRing», S)",
				By(
					Normalized,
					L,
					subfieldK,
					subringS,
					sInK,
					field.SubfieldFieldOn.At(lops, K),
					comm_ring.SubringRestrict.At(fieldRing, S, K),
					field.RestrictFieldRing.At(lops, K))),
			"the restriction of L to K is a field",
			"S is a subring of it")
		inL := a.Have(
			"I lies in L",
			"I ⊆ L.carrier",
			BySets(iInK, subfieldK, field.SubfieldSubset))
		inverseFractional := a.Have(
			"the inverse is a fractional ideal",
			"«wfFractional»(«wfInverse»(I))",
			By(subringS, inL, FractionalInverseSubmodule.Read(L).At(S, I)))
		submodules := a.Have(
			"both lie in K, so both are fractional ideals of S inside K",
			"submodule(restrict_ring(«KRing», S), regular_module(«KRing»), I) ∧ "+
				"submodule(restrict_ring(«KRing», S), regular_module(«KRing»), «wfInverse»(I))",
			Simp(
				Rev(field.RestrictFieldRing),
				Fwd(module_record.RestrictRingTwice),
				Fwd(module_record.RegularModuleRestrict)),
			By(fractional, inverseFractional, iInK, inverseSubset, submodule.SubmoduleRestrict))
		product := a.Have(
			"their product formed in K is the one formed in L, which is S",
			"fractional_mul(«KRing», S, I, «wfInverse»(I)) = S",
			By(
				subfieldK,
				subringS,
				sInK,
				iInK,
				inverseSubset,
				whole,
				FractionalMulSubfield.Read(L).At(K, S, I, inverse)))
		a.Show(
			"so I is invertible in K, with the same inverse",
			By(product, small[1], submodules, FractionalInverseUnique.Read(small[0]).At(S, I, inverse)))
	}),
})}
