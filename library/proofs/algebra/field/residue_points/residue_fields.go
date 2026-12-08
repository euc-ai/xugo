// residue_fields.go — S modulo an ideal over a subfield k of M: the quotient as a k-space, its size over a
// finite k, primes with finite residues maximal, the residue field a finite extension of the classes of k,
// and a constant in every residue class when k is algebraically closed.

package residue_points

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ResidueModuleOn — over a subfield k of M inside a subring S, the quotient of
// S by an ideal is a k-module: S is M's ring restricted, and the regular
// module of that ring is M's regular module restricted to S.
var ResidueModuleOn = residueModuleOnThm{family.Add(registry.ProofEntry{
	Name: "ResidueModuleOn",
	Key:  "prop_f12f704fb92f1d90",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k S I:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"ring_ideal(«source», I)",
		},
		Conclusion: "module_on(«scalars», " +
			"    quotient_module(restrict_module(regular_module(field_ring(M)), S), I))",
	}, func(a *Argument, M field.FieldFact[on.M], k, S, I *Expr[Set[A]], subK, subS, kInS, ideal Fact) {
		ambient := a.TermAs[module_record.RingOps[A]]("field_ring(M)")
		source := a.TermAs[module_record.RingOps[A]]("«source»")
		inv := a.TermAs[Fun[A, A]]("M.inv")
		rings := a.Have(
			"S is a commutative ring holding the field k",
			"comm_ring_on(«source») ∧ ring_subfield(«source», M.inv, k) ∧ k ⊆ «source».carrier",
			By(
				subK,
				subS,
				kInS,
				comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(S),
				field.SubfieldRingSubfield.Read(M).At(k, S)))
		regular := a.Have(
			"M's regular module restricted to S is the regular module of S",
			"restrict_module(regular_module(field_ring(M)), S) = regular_module(«source»)",
			By(module_record.RegularModuleRestrict.At(ambient, S)))
		quotient := a.Have(
			"S modulo I is a module over k",
			"module_on(restrict_ring(«source», k), quotient_module(regular_module(«source»), I))",
			By(rings, ideal, module_dimension.IdealQuotientModuleOn.At(source, k, inv, I)))
		a.Show(
			"restricting S to k is restricting M to k",
			regular.Rw(),
			By(Normalized, quotient, module_record.RestrictRingTwice.At(ambient, S, k)))
	}),
})}

// ColengthCosetCount — an ideal of colength d over a finite subfield of q
// elements has q^d cosets: the quotient is a d-dimensional space over a finite
// field, and such a space has q^d elements.
var ColengthCosetCount = colengthCosetCountThm{family.Add(registry.ProofEntry{
	Name: "ColengthCosetCount",
	Key:  "prop_863e2d2ae1bd4d09",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k S H:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"finite(k)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"ring_ideal(«source», H)",
			"finite_dimensional(«scalars», «quotient»)",
		},
		Conclusion: "has_size(left_cosets(M.add, S, H), card(k) ^ module_dim(«scalars», «quotient»))",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "quotient_module(restrict_module(regular_module(field_ring(M)), S), H)"},
		},
	},
		func(
			a *Argument,
			M field.FieldFact[on.M],
			k, S, H *Expr[Set[A]],
			subK, finiteK, subS, kInS, ideal, colength Fact,
		) {
			record := a.TermAs[FieldOps[A]]("M")
			ring := a.TermAs[module_record.RingOps[A]]("field_ring(M)")
			source := a.TermAs[module_record.RingOps[A]]("«source»")
			scalarField := a.TermAs[FieldOps[A]]("restrict_field(M, k)")
			quotient := a.TermAs[module_record.ModuleOps[A, Set[A]]]("«quotient»")
			regularModule := a.Have(
				"the regular module of S is M's restricted to S",
				"regular_module(«source») = restrict_module(regular_module(field_ring(M)), S)",
				Simp(
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RestrictModuleDef)),
				Refl())
			space := a.Have(
				"the quotient is a vector space over k",
				"module_on(«scalars», «quotient»)",
				By(
					Normalized,
					subS,
					subK,
					kInS,
					ideal,
					regularModule,
					comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(S),
					field.SubfieldRingSubfield.Read(M).At(k, S),
					module_dimension.IdealQuotientModuleOn.At(source, k, a.TermAs[Fun[A, A]]("M.inv"), H),
					module_record.RestrictRingTwice.At(ring, S, k)))
			finiteField := a.Have(
				"k is a finite field",
				"finite_field(restrict_field(M, k))",
				By(
					subK,
					finiteK,
					field.SubfieldFieldOn.Read(M).At(k),
					finite_field.FiniteFieldDef.At(scalarField),
					field.RestrictFieldDef.At(record, k)))
			a.Show(
				"a finite-dimensional space over a finite field has q^d elements, here the cosets",
				By(
					Normalized,
					finiteField,
					space,
					colength,
					finite_field.FiniteDimensionalSpaceSize.At(scalarField, quotient),
					field.RestrictFieldRing.At(record, k),
					finite_field.FieldSizeDef.At(scalarField),
					field.RestrictFieldDef.At(record, k),
					submodule.QuotientModuleDef,
					module_record.RestrictModuleDef))
		}),
})}

// ResidueSize — S modulo a maximal ideal m, of dimension d over the finite
// field k, has q^d classes, and d is positive: m is an ideal of colength d,
// so it has q^d cosets (ColengthCosetCount), and the classes form a field,
// with at least two elements.
var ResidueSize = residueSizeThm{family.Add(registry.ProofEntry{
	Name: "ResidueSize",
	Key:  "prop_7fa0df307c2c91fb",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k S m:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"finite(k)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"maximal_ideal(«source», m)",
			"finite_dimensional(«scalars», «residues»)",
		},
		Conclusion: "0 < «degree» ∧ has_size(left_cosets(M.add, S, m), card(k) ^ «degree»)",
		Abbrev: Abbrev{
			{Name: "residueField", Text: "ideal_quotient_field(«source», m)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, S, m *Expr[Set[A]],
		subK, finiteK, subS, kInS, maximal, finiteDimension Fact,
	) {
		source := a.TermAs[module_record.RingOps[A]]("«source»")
		residueField := a.TermAs[FieldOps[Set[A]]]("«residueField»")
		size := a.Have(
			"m is an ideal of colength d over k, so it has q^d cosets",
			"has_size(left_cosets(M.add, S, m), card(k) ^ «degree»)",
			By(
				subK,
				finiteK,
				subS,
				kInS,
				maximal,
				finiteDimension,
				ring_ideal.MaximalIdealIdeal.At(source, m),
				ColengthCosetCount.Read(M).At(k, S, m)))
		counted := a.Have(
			"so the classes are finitely many, q^d of them",
			"finite(left_cosets(M.add, S, m)) ∧ card(left_cosets(M.add, S, m)) = card(k) ^ «degree»",
			By(size, cardinality.HasSizeDef))
		residuesField := a.Have(
			"the classes form a field",
			"field_on(«residueField»)",
			By(
				subS,
				comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(S),
				maximal,
				quotient_ring.QuotientFieldOn.At(source, m)))
		two := a.Have(
			"a finite field has at least two elements",
			"2 ≤ card(left_cosets(M.add, S, m))",
			By(
				residuesField,
				counted,
				field.CarrierSubfield.At(residueField),
				finite_field.FiniteSubfieldAtLeastTwo.At(
					residueField, a.TermAs[Set[Set[A]]]("«residueField».carrier"))))
		positive := a.Have(
			"so d is not zero",
			"0 < «degree»",
			Derive(func(b *Argument) {
				notPositive := b.SupposeNot()
				zero := b.Have(
					"the dimension would be zero",
					"«degree» = 0",
					ByArith(notPositive))
				b.Show(
					"q^0 is one, which is less than two",
					ByArith(zero, counted, two, nat_arith.NatPow))
			}))
		a.Show(
			"d is positive and the classes number q^d",
			By(positive, size))
	}),
})}

// FiniteResiduesPrimeMaximal — a prime ideal of a subring of M whose residues
// are finite-dimensional over a subfield inside the subring is maximal. For x
// outside p the images of S/p under the powers of x stop shrinking, so xᴺ
// times the class of one is xᴺ⁺¹ times the class of some w; then p holds
// xᴺ(wx − 1) and not xᴺ, so wx − 1 lies in p, and an ideal above p holding x
// holds one.
var FiniteResiduesPrimeMaximal = finiteResiduesPrimeMaximalThm{family.Add(registry.ProofEntry{
	Name: "FiniteResiduesPrimeMaximal",
	Key:  "prop_216c3f34c755b997",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k S p:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"prime_ideal(«source», p)",
			"finite_dimensional(«scalars», «primeResidues»)",
		},
		Conclusion: "maximal_ideal(«source», p)",
		Abbrev: Abbrev{
			{Name: "vectors", Text: "restrict_module(regular_module(field_ring(M)), S)"},
			{Name: "primeResidues", Text: "quotient_module(«vectors», p)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, S, p *Expr[Set[A]],
		subK, subS, kInS, prime, finiteResidues Fact,
	) {
		ambient := a.TermAs[module_record.RingOps[A]]("field_ring(M)")
		source := a.TermAs[module_record.RingOps[A]]("«source»")
		vectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»")
		residues := a.TermAs[module_record.ModuleOps[A, Set[A]]]("«primeResidues»")
		sourceRing := a.Have(
			"S is a commutative ring",
			"comm_ring_on(«source»)",
			By(subS, comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(S)))
		ideal := a.Have(
			"p is an ideal of S missing one",
			"ring_ideal(«source», p) ∧ M.one ∉ p",
			By(prime, ring_ideal.PrimeIdealIdeal.At(source, p), ring_ideal.PrimeIdealProper.At(source, p)))
		additive := abelian_group.GroupOn.Read(comm_ring.AddGroupOn.Read(sourceRing))
		modules := a.Have(
			"S is a module over itself with p a submodule, and S/p is a module over S",
			"module_on(«source», «vectors») ∧ "+
				"submodule(«source», «vectors», p) ∧ "+
				"module_on(«source», «primeResidues»)",
			By(
				Normalized,
				ideal,
				module.RegularModuleOn.Read(sourceRing),
				submodule.IdealIffRegularSubmodule.At(source, p),
				submodule.QuotientModuleOn.At(
					source, a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«source»)"), p),
				module_record.RegularModuleRestrict.At(ambient, S)))
		constants := a.Have(
			"k is a subfield of M's ring",
			"ring_subfield(field_ring(M), M.inv, k)",
			By(
				subK,
				field.SubfieldRingSubfield.Read(M).At(k, S),
				field.RingSubfieldRestrict.At(ambient, S, a.TermAs[Fun[A, A]]("M.inv"), k)))
		unit := a.Have(
			"an element of S outside p is a unit modulo p",
			"∀x:A. x ∈ S ∧ x ∉ p ⇒ ∃w:A. w ∈ S ∧ w * x - M.one ∈ p",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in S",
					"x lies outside p")
				N, stable := b.ObtainAs[Nat](
					"the images of S/p under the powers of x stop shrinking "+
						"at some N, S/p being finite-dimensional over k",
					"∃N:num. ∀n:num. "+
						"    N ≤ n ⇒ "+
						"    image(λu:set(A). quotient_smul(M.add, M.mul, p, monoid_pow(M.mul, M.one, x, n), u), "+
						"        left_cosets(M.add, S, p)) = "+
						"    image(λu:set(A). quotient_smul(M.add, M.mul, p, monoid_pow(M.mul, M.one, x, N), u), "+
						"        left_cosets(M.add, S, p))",
					By(
						finiteResidues,
						kInS,
						given[0],
						modules,
						constants,
						module_dimension.ScalarPowerImagesStabilize.At(
							ambient, S, k, a.TermAs[Fun[A, A]]("M.inv"), residues, x)))
				one := b.Have(
					"one lies in S, so its class is a class of S/p",
					"M.one ∈ S ∧ left_coset(M.add, M.one, p) ∈ left_cosets(M.add, S, p)",
					By(
						subS,
						ideal,
						comm_ring.SubringOne.At(ambient, S),
						ring_ideal.IdealSubset.At(source, p),
						quotient_group.LeftCosetInLeftCosets.Read(additive).AsFact().At(p, b.TermAs[A]("M.one"))))
				// σ and τ multiply the classes of S/p by xᴺ and by xᴺ⁺¹.
				σ, σDef := b.LetAs[Fun[Set[A], Set[A]]](
					"σ", "λu:set(A). quotient_smul(M.add, M.mul, p, monoid_pow(M.mul, M.one, x, N), u)")
				τ, τDef := b.LetAs[Fun[Set[A], Set[A]]](
					"τ", "λu:set(A). quotient_smul(M.add, M.mul, p, monoid_pow(M.mul, M.one, x, N + 1), u)")
				classes := b.TermAs[Set[Set[A]]]("left_cosets(M.add, S, p)")
				unitClass := b.TermAs[Set[A]]("left_coset(M.add, M.one, p)")
				reached := b.Have(
					"xᴺ times the class of one lies in the image of xᴺ⁺¹, the images having stopped at N",
					"σ(left_coset(M.add, M.one, p)) ∈ image(τ, left_cosets(M.add, S, p))",
					By(
						stable.At(b.TermAs[Nat]("N + 1")),
						one,
						τDef,
						nat_order.LessEqAdd.At(N, b.TermAs[Nat]("1")),
						set_image.FunInImage.At(σ, classes, unitClass)))
				Y, preimage := b.ObtainAs[Set[A]](
					"so it is xᴺ⁺¹ times some class Y of S/p",
					"∃Y:set(A). "+
						"    Y ∈ left_cosets(M.add, S, p) ∧ "+
						"    quotient_smul(M.add, "+
						"        M.mul, "+
						"        p, "+
						"        monoid_pow(M.mul, M.one, x, N), "+
						"        left_coset(M.add, M.one, p)) = "+
						"    quotient_smul(M.add, M.mul, p, monoid_pow(M.mul, M.one, x, N + 1), Y)",
					By(
						reached,
						σDef,
						τDef,
						set_basic.InImage.At(τ, classes, b.TermAs[Set[A]]("σ(left_coset(M.add, M.one, p))"))))
				image := b.Conjuncts(
					preimage,
					"Y is a class of S/p",
					"xᴺ times the class of one is xᴺ⁺¹ times Y")
				w, representative := b.ObtainAs[A](
					"Y is the class of some w in S",
					"∃w:A. w ∈ S ∧ Y = left_coset(M.add, w, p)",
					By(
						image[0],
						ideal,
						ring_ideal.IdealSubset.At(source, p),
						quotient_group.InLeftCosets.Read(additive).At(p, Y)))
				chosen := b.Conjuncts(
					representative,
					"w lies in S",
					"Y is the class of w")
				powers := comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(sourceRing))
				powerIn := b.Have(
					"xᴺ and xᴺ⁺¹ lie in S",
					"monoid_pow(M.mul, M.one, x, N) ∈ S ∧ monoid_pow(M.mul, M.one, x, N + 1) ∈ S",
					By(given[0], At(powers, x, N), At(powers, x, b.TermAs[Nat]("N + 1"))))
				xN := b.TermAs[A]("monoid_pow(M.mul, M.one, x, N)")
				xN1 := b.TermAs[A]("monoid_pow(M.mul, M.one, x, N + 1)")
				sameClass := b.Have(
					"so xᴺ and xᴺ⁺¹w lie in one class of p",
					"left_coset(M.add, monoid_pow(M.mul, M.one, x, N) * M.one, p) = "+
						"left_coset(M.add, monoid_pow(M.mul, M.one, x, N + 1) * w, p)",
					By(
						chosen[1],
						chosen[0],
						image[1],
						one,
						powerIn,
						modules,
						submodule.QuotientSmulCoset.At(source, vectors, p, xN, b.TermAs[A]("M.one")),
						submodule.QuotientSmulCoset.At(source, vectors, p, xN1, w)))
				difference := b.Have(
					"so their difference lies in p",
					"-(monoid_pow(M.mul, M.one, x, N) * M.one) + monoid_pow(M.mul, M.one, x, N + 1) * w ∈ p",
					By(
						sameClass,
						ideal,
						chosen[0],
						one,
						powerIn,
						quotient_ring.IdealNormal.Read(sourceRing).At(p),
						group.NormalSubgroupSubgroup.At(b.TermAs[group.GroupOps[A]]("additive_group(«source»)"), p),
						At(comm_ring.MulIn.Read(sourceRing), xN, b.TermAs[A]("M.one")),
						At(comm_ring.MulIn.Read(sourceRing), xN1, w),
						group.LeftCosetEqOn.Read(additive).AsFact().At(
							b.TermAs[A]("monoid_pow(M.mul, M.one, x, N) * M.one"),
							b.TermAs[A]("monoid_pow(M.mul, M.one, x, N + 1) * w"),
							p)))
				successor := b.Have(
					"xᴺ⁺¹ is xᴺx",
					"monoid_pow(M.mul, M.one, x, N + 1) = monoid_pow(M.mul, M.one, x, N) * x",
					By(
						given[0],
						At(comm_monoid.PowAddOn.Read(comm_ring.MulMonoidOn.Read(sourceRing)), x, N, b.TermAs[Nat]("1")),
						At(comm_monoid.PowOneOn.Read(comm_ring.MulMonoidOn.Read(sourceRing)), x)))
				inField := b.Have(
					"x, w and xᴺ lie in M",
					"x ∈ M.carrier ∧ w ∈ M.carrier ∧ monoid_pow(M.mul, M.one, x, N) ∈ M.carrier",
					BySets(subS, chosen[0], given[0], powerIn, comm_ring.SubringSubset.At(ambient, S)))
				regrouped := b.Have(
					"so that difference is xᴺ(wx − 1)",
					"-(monoid_pow(M.mul, M.one, x, N) * M.one) + (monoid_pow(M.mul, M.one, x, N) * x) * w = "+
						"monoid_pow(M.mul, M.one, x, N) * (w * x - M.one)",
					ByArith(M, inField))
				b.Take(w)
				b.Show(
					"p is prime and does not hold xᴺ, x lying outside it, so it holds wx − 1",
					By(
						regrouped,
						successor,
						difference,
						prime,
						chosen[0],
						given[0],
						given[1],
						one,
						powerIn,
						At(comm_ring.MulIn.Read(sourceRing), w, x),
						At(comm_ring.SubIn.Read(sourceRing), b.TermAs[A]("w * x"), b.TermAs[A]("M.one")),
						ring_ideal.PrimeIdealPrime.At(source, p, xN, b.TermAs[A]("w * x - M.one")),
						At(ring_ideal.PrimeIdealPow.Read(sourceRing), p, x, N)))
			}))
		enlarged := a.Have(
			"an ideal above p other than p holds one",
			"∀J:set(A). ring_ideal(«source», J) ∧ p ⊆ J ∧ J ≠ p ⇒ M.one ∈ J",
			Derive(func(b *Argument) {
				J := b.FixAs[Set[A]]("J")
				given := b.Conjuncts(
					b.Assume(),
					"J is an ideal",
					"J contains p",
					"J is not p")
				x, outside := b.ObtainAs[A](
					"J holds some x outside p",
					"∃x:A. x ∈ J ∧ x ∉ p",
					BySets(given[1], given[2]))
				parts := b.Conjuncts(
					outside,
					"x lies in J",
					"x lies outside p")
				w, inverse := b.ObtainAs[A](
					"x is a unit modulo p",
					"∃w:A. w ∈ S ∧ w * x - M.one ∈ p",
					BySets(unit.At(x), given[0], parts[0], parts[1], ring_ideal.IdealSubset.At(source, J)))
				chosen := b.Conjuncts(
					inverse,
					"w lies in S",
					"wx − 1 lies in p")
				products := b.Have(
					"so J holds wx and wx − 1",
					"w * x ∈ J ∧ w * x - M.one ∈ J",
					BySets(given[0], given[1], chosen[0], chosen[1], parts[0], ring_ideal.IdealMul.At(source, J, w, x)))
				inField := b.Have(
					"w and x lie in M",
					"w ∈ M.carrier ∧ x ∈ M.carrier",
					BySets(
						subS,
						given[0],
						chosen[0],
						parts[0],
						ring_ideal.IdealSubset.At(source, J),
						comm_ring.SubringSubset.At(ambient, S)))
				difference := b.Have(
					"one is wx minus wx − 1",
					"w * x + -(w * x - M.one) = M.one",
					ByArith(M, inField))
				b.Show(
					"and J holds that difference",
					By(
						difference,
						given[0],
						products,
						sourceRing,
						ring_ideal.IdealSub.At(source, J, b.TermAs[A]("w * x"), b.TermAs[A]("w * x - M.one"))))
			}))
		a.Show(
			"p is a proper ideal, and an ideal above it is p or holds one",
			Simp(Fwd(ring_ideal.MaximalIdealDef)),
			By(Normalized, ideal, enlarged))
	}),
})}

// ResidueFieldFiniteOverConstants — modulo a maximal ideal m of finite
// dimension over k, the projection carries k into the residue field S/m by a
// map of fields onto a subfield, over which S/m is a finite extension: a finite
// spanning set of S/m over k spans it over the classes of k, a constant acting
// on a residue as its class multiplies it. The projection takes S onto S/m.
var ResidueFieldFiniteOverConstants = residueFieldFiniteOverConstantsThm{family.Add(registry.ProofEntry{
	Name: "ResidueFieldFiniteOverConstants",
	Key:  "prop_aefcc1ec15c0288d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k S m:set(A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"maximal_ideal(«source», m)",
			"finite_dimensional(«scalars», «residues»)",
		},
		Conclusion: "ring_homomorphism(field_ring(restrict_field(M, k)), " +
			"    field_ring(«residueField»), " +
			"    «projection») ∧ " +
			"subfield(«residueField», «base») ∧ " +
			"finite_extension(«residueField», «base», «residueField».carrier) ∧ " +
			"image(«projection», S) = «residueField».carrier ∧ " +
			"«residues».carrier = «residueField».carrier",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "ideal_quotient_ring(«source», m)"},
			{Name: "residueField", Text: "ideal_quotient_field(«source», m)"},
			{Name: "projection", Text: "ideal_quotient_projection(«source», m)"},
			{Name: "base", Text: "image(«projection», k)"},
			{Name: "vectors", Text: "restrict_module(regular_module(field_ring(«residueField»)), " +
				"    «residueField».carrier)"},
			{Name: "baseRing", Text: "restrict_ring(field_ring(«residueField»), «base»)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, S, m *Expr[Set[A]],
		subK, subS, kInS, maximal, finiteDimension Fact,
	) {
		fieldM := a.TermAs[FieldOps[A]]("M")
		fieldK := a.TermAs[FieldOps[A]]("restrict_field(M, k)")
		ambient := a.TermAs[module_record.RingOps[A]]("field_ring(M)")
		source := a.TermAs[module_record.RingOps[A]]("«source»")
		quotient := a.TermAs[module_record.RingOps[Set[A]]]("«quotient»")
		residue := a.TermAs[FieldOps[Set[A]]]("«residueField»")
		baseRing := a.TermAs[module_record.RingOps[Set[A]]]("«baseRing»")
		projection := a.TermAs[Fun[A, Set[A]]]("«projection»")
		base := a.TermAs[Set[Set[A]]]("«base»")
		carrier := a.TermAs[Set[Set[A]]]("«residueField».carrier")
		sourceRing := a.Have(
			"S is a commutative ring",
			"comm_ring_on(«source»)",
			By(subS, comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(S)))
		ideal := a.Have(
			"m is an ideal of S",
			"ring_ideal(«source», m)",
			By(maximal, ring_ideal.MaximalIdealIdeal.At(source, m)))
		kField := a.Have(
			"k is a field under the operations of M",
			"field_on(restrict_field(M, k))",
			By(M, subK, field.SubfieldFieldOn.At(fieldM, k)))
		residueField := a.Have(
			"S/m is a field",
			"field_on(«residueField»)",
			By(sourceRing, maximal, quotient_ring.QuotientFieldOn.At(source, m)))
		projects := a.Have(
			"the projection is a ring map",
			"ring_homomorphism(«source», «quotient», «projection»)",
			By(sourceRing, ideal, quotient_ring.ProjectionHomomorphism.At(source, m)))
		kInSource := a.Have(
			"k is a subring of S",
			"subring(«source», k)",
			By(
				Normalized,
				M,
				subK,
				kInS,
				sourceRing,
				comm_ring.SubringRingOn.At(source, k),
				module_record.RestrictRingTwice.At(ambient, S, k),
				comm_ring.SubringRingOn.At(ambient, k),
				field.SubfieldSubring.At(fieldM, k),
				field.RingOn.At(fieldM)))
		onK := a.Have(
			"the projection restricts to a map of fields from k to S/m",
			"ring_homomorphism(field_ring(restrict_field(M, k)), field_ring(«residueField»), «projection»)",
			Derive(func(b *Argument) {
				restricted := b.Have(
					"the projection restricts to k",
					"ring_homomorphism(restrict_ring(«source», k), «quotient», «projection»)",
					By(
						projects,
						kInSource,
						ring_homomorphism.RingHomRestrictSource.At(source, quotient, projection, k)))
				b.Show(
					"read in the field records",
					By(
						Normalized,
						restricted,
						module_record.RestrictRingTwice.At(ambient, S, k),
						field.RestrictFieldRing.At(fieldM, k),
						quotient_ring.IdealQuotientFieldRing.At(source, m)))
			}))
		copyOfK := a.Have(
			"so the classes of k are a subfield",
			"subfield(«residueField», «base»)",
			By(kField, residueField, onK, ring_homomorphism.ImageSubfield.At(fieldK, residue, projection)))
		scalars := a.TermAs[module_record.RingOps[A]]("«scalars»")
		residueSpace := a.TermAs[module_record.ModuleOps[A, Set[A]]]("«residues»")
		residueVectors := a.TermAs[module_record.ModuleOps[Set[A], Set[A]]]("«vectors»")
		regularModule := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«source»)")
		invK := a.TermAs[Fun[A, A]]("M.inv")
		invBase := a.TermAs[Fun[Set[A], Set[A]]]("«residueField».inv")
		modules := a.Have(
			"the two residue modules are vector spaces over the corresponding copies of the constants",
			"module_on(«scalars», «residues») ∧ "+
				"module_on(«baseRing», «vectors») ∧ "+
				"ring_subfield(«scalars», M.inv, k) ∧ "+
				"ring_subfield(«baseRing», «residueField».inv, «base»)",
			BySets(
				M,
				residueField,
				copyOfK,
				subK,
				subS,
				kInS,
				ideal,
				ResidueModuleOn.At(fieldM, k, S, m),
				field.SubfieldRingSubfield.At(fieldM, k, k),
				field.SubfieldRingSubfield.At(residue, base, base),
				field_extension.ExtensionModuleOn.At(residue, base, carrier),
				field.CarrierSubfield.At(residue),
				field.SubfieldSubset.At(residue, base)))
		regular := a.Have(
			"the ideal is a submodule of the regular representation",
			"module_on(«source», regular_module(«source»)) ∧ submodule(«source», regular_module(«source»), m)",
			By(
				sourceRing,
				ideal,
				module.RegularModuleOn.At(source),
				submodule.IdealIffRegularSubmodule.At(source, m)))
		onto := a.Have(
			"the quotient map represents every residue by an element of S",
			"image(«projection», S) = «residueField».carrier ∧ «residues».carrier = «residueField».carrier",
			By(
				sourceRing,
				ideal,
				quotient_ring.IdealQuotientProjection.At(source, m),
				quotient_ring.IdealQuotientFieldRing.At(source, m),
				submodule.QuotientModuleDef,
				module_record.RestrictModuleDef,
				module_record.RegularModuleDef,
				module_record.RestrictRingDef,
				quotient_ring.IdealQuotientFieldDef))
		products := a.Have(
			"multiplication by a projected scalar is the quotient scalar action on representatives",
			Statement{
				Binders: "∀c x:A.",
				Hypotheses: []string{
					"c ∈ k",
					"x ∈ S",
				},
				Conclusion: "«residues».smul(c, «projection»(x)) = " +
					"«vectors».smul(«projection»(c), «projection»(x))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				x := b.FixAs[A]("x")
				h := b.Assume()
				within := b.Have(
					"both representatives belong to the source ring",
					"c ∈ «source».carrier ∧ x ∈ «source».carrier ∧ x ∈ regular_module(«source»).carrier",
					BySets(h, kInS))
				quotientModule := b.Have(
					"the coset module action projects the product",
					"quotient_smul(«source».add, «source».mul, m, c, left_coset(«source».add, x, m)) = "+
						"left_coset(«source».add, «source».mul(c, x), m)",
					By(
						within,
						regular,
						submodule.QuotientSmulCoset.At(source, regularModule, m, c, x),
						module_record.RegularModuleDef.At(source)))
				quotientRing := b.Have(
					"the quotient ring product projects the same product",
					"quotient_mul(«source».add, "+
						"    «source».mul, "+
						"    m, "+
						"    left_coset(«source».add, c, m), "+
						"    left_coset(«source».add, x, m)) = "+
						"left_coset(«source».add, «source».mul(c, x), m)",
					By(within, sourceRing, ideal, quotient_ring.QuotientMulCoset.At(source, m, c, x)))
				b.Show(
					"the two actions are equal on a coset",
					Simp(
						Fwd(quotient_ring.IdealQuotientProjectionDef),
						Fwd(quotient_ring.IdealQuotientFieldDef),
						Fwd(field.FieldRingDef),
						Fwd(submodule.QuotientModuleDef),
						Fwd(module_record.RestrictModuleDef),
						Fwd(module_record.RegularModuleDef),
						Fwd(module_record.RestrictRingDef)),
					By(
						quotientModule,
						quotientRing,
						module_record.RestrictRingDef.At(ambient, S),
						field.FieldRingDef.At(fieldM)))
			}))
		same := a.Have(
			"the two modules have the same addition and carrier",
			"module_additive_group(«residues») = module_additive_group(«vectors»)",
			Simp(
				Fwd(module_record.ModuleAdditiveGroupDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(submodule.QuotientModuleDef),
				Fwd(quotient_ring.IdealQuotientFieldDef),
				Fwd(field.FieldRingDef),
				Fwd(module_record.RestrictRingDef)),
			Refl())
		restricts := a.Have(
			"every subspace over the image is closed under the original scalars",
			"∀N:set(set(A)). submodule(«baseRing», «vectors», N) ⇒ submodule(«scalars», «residues», N)",
			Derive(func(b *Argument) {
				N := b.FixAs[Set[Set[A]]]("N")
				h := b.Assume()
				scales := b.Have(
					"every scalar acts on every residue by its projected value",
					"∀c:A. ∀u:set(A). c ∈ k ∧ u ∈ N ⇒ «residues».smul(c, u) ∈ N",
					Derive(func(d *Argument) {
						c := d.FixAs[A]("c")
						u := d.FixAs[Set[A]]("u")
						cu := d.Assume()
						carrierU := d.Have(
							"a member of N is in the carrier of the residue field",
							"u ∈ «residueField».carrier",
							BySets(cu, h, submodule.SubmoduleSubset.At(baseRing, residueVectors, N)))
						x, rep := d.ObtainAs[A](
							"choose a representative of the vector",
							"∃x:A. x ∈ S ∧ «projection»(x) = u",
							BySets(onto, carrierU),
							Named("x"))
						projected := d.TermAs[Set[A]]("«projection»(c)")
						scalar := d.Have(
							"the projected constant belongs to the base",
							"«projection»(c) ∈ «base»",
							BySets(cu))
						closed := d.Have(
							"N contains the quotient ring product",
							"«vectors».smul(«projection»(c), u) ∈ N",
							By(h, cu, scalar, submodule.SubmoduleSmul.At(baseRing, residueVectors, N, projected, u)))
						d.Show(
							"the product computes the quotient scalar action",
							By(Normalized, cu, rep, products.At(c, x), closed))
					}))
				b.Show(
					"additivity and stability under scalars give the restricted subspace",
					By(
						same,
						scales,
						h,
						submodule.SubmoduleDef.At(baseRing, residueVectors, N),
						submodule.SubmoduleDef.At(scalars, residueSpace, N)))
			}))
		E, generates := a.ObtainAs[Set[Set[A]]](
			"choose a finite spanning set for the residue module",
			"∃E:set(set(A)). "+
				"    finite(E) ∧ "+
				"    E ⊆ «residues».carrier ∧ "+
				"    module_span(«scalars», «residues», E) = «residues».carrier",
			By(
				modules,
				finiteDimension,
				module_dimension.FiniteDimensionalSpanning.At(scalars, residueSpace, invK)),
			Named("E"))
		Z := a.TermAs[Set[Set[A]]]("module_span(«baseRing», «vectors», E)")
		vectors := a.Have(
			"the two readings have the same vector carrier",
			"«vectors».carrier = «residues».carrier",
			By(
				onto,
				module_record.RestrictModuleDef.At(
					a.TermAs[module_record.ModuleOps[Set[A], Set[A]]]("regular_module(field_ring(«residueField»))"),
					carrier)))
		EIn := a.Have(
			"the generators lie in the residue field",
			"E ⊆ «vectors».carrier",
			By(vectors, generates))
		baseSpan := a.Have(
			"the span over the image is an image submodule containing E",
			"submodule(«baseRing», «vectors», module_span(«baseRing», «vectors», E)) ∧ "+
				"E ⊆ module_span(«baseRing», «vectors», E)",
			By(
				EIn,
				modules,
				submodule.SpanSubmodule.At(baseRing, residueVectors, E),
				submodule.SubsetSpan.At(baseRing, residueVectors, E)))
		originalSpan := a.Have(
			"it is also a submodule over the original field",
			"submodule(«scalars», «residues», module_span(«baseRing», «vectors», E))",
			By(baseSpan, restricts.At(Z)))
		contains := a.Have(
			"it contains the original span",
			"module_span(«scalars», «residues», E) ⊆ module_span(«baseRing», «vectors», E)",
			By(baseSpan, originalSpan, submodule.SpanLeast.At(scalars, residueSpace, E, Z)))
		withinSpan := a.Have(
			"the span is contained in the residue field",
			"module_span(«baseRing», «vectors», E) ⊆ «vectors».carrier",
			By(baseSpan, submodule.SubmoduleSubset.At(baseRing, residueVectors, Z)))
		allOld := a.Have(
			"the original span fills the whole vector carrier",
			"module_span(«scalars», «residues», E) = «residues».carrier",
			By(generates))
		larger := a.Have(
			"the span over the image contains every vector",
			"«vectors».carrier ⊆ module_span(«baseRing», «vectors», E)",
			vectors.Rw(),
			Simp(Rev(allOld)),
			By(contains))
		spans := a.Have(
			"E spans over the projected constants",
			"E ⊆ «vectors».carrier ∧ module_span(«baseRing», «vectors», E) = «vectors».carrier",
			By(
				EIn,
				larger,
				withinSpan,
				set_order.SubsetAntisym.At(Z, a.TermAs[Set[Set[A]]]("«vectors».carrier"))))
		finiteExt := a.Have(
			"the residue field is a finite extension of the image",
			"finite_extension(«residueField», «base», «residueField».carrier)",
			By(
				modules,
				generates,
				spans,
				module_dimension.FiniteDimensionalSpanning.At(baseRing, residueVectors, invBase),
				field_extension.FiniteExtensionDef.At(residue, base, carrier)))
		a.Show(
			"the projection embeds k as a subfield of S/m, over "+
				"which S/m is finite, and represents every residue",
			By(onK, copyOfK, finiteExt, onto))
	}),
})}

// ClosedConstantsResidues — over algebraically closed constants, a maximal ideal
// whose quotient is finite-dimensional has a constant in every residue class:
// S/m is a finite extension of the classes of k
// (ResidueFieldFiniteOverConstants), so each class is algebraic over them and,
// k being closed, is the class of a constant.
var ClosedConstantsResidues = closedConstantsResiduesThm{family.Add(registry.ProofEntry{
	Name: "ClosedConstantsResidues",
	Key:  "prop_d6f6630a61a19aae",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k S m:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(restrict_field(M, k))",
			"subfield(M, k)",
			"subring(field_ring(M), S)",
			"k ⊆ S",
			"maximal_ideal(«source», m)",
			"finite_dimensional(«scalars», «residues»)",
		},
		Conclusion: "rational_ideal(field_ring(M), k, S, m)",
		Abbrev: Abbrev{
			{Name: "residueField", Text: "ideal_quotient_field(«source», m)"},
			{Name: "projection", Text: "ideal_quotient_projection(«source», m)"},
			{Name: "base", Text: "image(«projection», k)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, S, m *Expr[Set[A]],
		closed, subK, subS, kInS, maximal, finiteDimension Fact,
	) {
		fieldM := a.TermAs[FieldOps[A]]("M")
		fieldK := a.TermAs[FieldOps[A]]("restrict_field(M, k)")
		ambient := a.TermAs[module_record.RingOps[A]]("field_ring(M)")
		source := a.TermAs[module_record.RingOps[A]]("«source»")
		residue := a.TermAs[FieldOps[Set[A]]]("«residueField»")
		projection := a.TermAs[Fun[A, Set[A]]]("«projection»")
		base := a.TermAs[Set[Set[A]]]("«base»")
		carrier := a.TermAs[Set[Set[A]]]("«residueField».carrier")
		regularModule := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«source»)")
		sourceRing := a.Have(
			"S is a commutative ring",
			"comm_ring_on(«source»)",
			By(subS, comm_ring.SubringRingOn.Read(field.RingOn.Read(M)).At(S)))
		ideal := a.Have(
			"m is an ideal of S",
			"ring_ideal(«source», m)",
			By(maximal, ring_ideal.MaximalIdealIdeal.At(source, m)))
		kField := a.Have(
			"k is a field under the operations of M",
			"field_on(restrict_field(M, k))",
			By(M, subK, field.SubfieldFieldOn.At(fieldM, k)))
		residueField := a.Have(
			"S/m is a field",
			"field_on(«residueField»)",
			By(sourceRing, maximal, quotient_ring.QuotientFieldOn.At(source, m)))
		residueData := a.Conjuncts(
			GroupPremises(
				subK,
				subS,
				kInS,
				maximal,
				finiteDimension,
				ResidueFieldFiniteOverConstants.Read(M).At(k, S, m)),
			"the projection restricts to a map of fields from k to S/m",
			"the classes of k are a subfield",
			"S/m is a finite extension of them",
			"the projection takes S onto S/m",
			"the residues are the classes of S/m")
		onK, copyOfK, finiteExt := residueData[0], residueData[1], residueData[2]
		onto := residueData[3]
		regular := a.Have(
			"the ideal is a submodule of the regular module",
			"module_on(«source», regular_module(«source»)) ∧ submodule(«source», regular_module(«source»), m)",
			By(
				sourceRing,
				ideal,
				module.RegularModuleOn.At(source),
				submodule.IdealIffRegularSubmodule.At(source, m)))
		residuesConstant := a.Have(
			"every residue of S belongs to the projected constants",
			"∀x:A. x ∈ S ⇒ «projection»(x) ∈ «base»",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				h := b.Assume()
				z := b.TermAs[Set[A]]("«projection»(x)")
				inside := b.Have(
					"the class lies in the residue field",
					"«projection»(x) ∈ «residueField».carrier",
					By(onto, h, set_image.FunInImage.At(projection, S, x)))
				algebraic := b.Have(
					"the class is algebraic over the projected constants",
					"algebraic_over(«residueField», «base», «projection»(x))",
					By(
						residueField,
						copyOfK,
						finiteExt,
						inside,
						field.CarrierSubfield.At(residue),
						field.SubfieldSubset.At(residue, base),
						algebraic_element.FiniteExtensionAlgebraic.At(residue, base, carrier, z)))
				b.Show(
					"algebraic closedness puts it in the image",
					By(
						kField,
						residueField,
						closed,
						onK,
						inside,
						algebraic,
						At(algebraic_closure.ClosedFieldImageContainsAlgebraic, fieldK, residue, projection, z)))
			}))
		congruent := a.Have(
			"equal residue classes represent a difference in the ideal",
			"∀x y:A. x ∈ S ∧ y ∈ k ∧ «projection»(x) = «projection»(y) ⇒ M.add(x, M.neg(y)) ∈ m",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				h := b.Assume()
				inModule := b.Have(
					"both arguments are vectors in the source regular module",
					"x ∈ regular_module(«source»).carrier ∧ y ∈ regular_module(«source»).carrier",
					BySets(h, kInS))
				b.Show(
					"equality of additive cosets puts the difference in m",
					By(
						h,
						inModule,
						regular,
						submodule.SubmoduleCosetEq.At(source, regularModule, m, x, y),
						At(quotient_ring.IdealQuotientProjectionDef, source, m),
						module_record.RegularModuleDef.At(source),
						module_record.RestrictRingDef.At(ambient, S),
						field.FieldRingDef.At(fieldM)))
			}))
		representatives := a.Have(
			"the representative and its constant differ by an element of the ideal",
			"∀x:A. x ∈ S ⇒ ∃y:A. y ∈ k ∧ M.add(x, M.neg(y)) ∈ m",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inS := b.Assume()
				y, rep := b.ObtainAs[A](
					"choose the constant with the same residue",
					"∃y:A. y ∈ k ∧ «projection»(y) = «projection»(x)",
					BySets(inS, residuesConstant.At(x)),
					Named("y"))
				b.Take(y)
				b.Show(
					"the two representatives are congruent",
					By(inS, rep, congruent.At(x, y)))
			}))
		a.Show(
			"every element has a constant representative modulo the maximal ideal",
			By(
				representatives,
				ideal,
				maximal,
				ring_ideal.MaximalIdealProper.At(source, m),
				quotient_ring.RationalIdealDef.At(ambient, k, S, m)))
	}),
})}
