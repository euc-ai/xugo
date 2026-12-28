// integers_reduce.go — the constants of an integer of a number field
// reduce into the rings of a local limit system and of a rescaled limit system.

package window_sensor

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/multivariate_rational_function"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// LocalIntegersReduce — in a local limit system the constants of an integer of
// a number field reduce into the rings of the system. The integer lies in the
// valuation ring of the place (AlgebraicValuationIntegers), so its valuation
// there is not negative; at almost every index the field holds the number
// field, the ring is a ring of residues and the valuation of a nonzero constant
// is the scale times the negative of its valuation at the place
// (LocalSystemPlace), so the constant is zero or integral, and a ring of
// residues holds a letter congruent to it.
var LocalIntegersReduce = localIntegersReduceThm{family.Add(registry.ProofEntry{
	Name: "LocalIntegersReduce",
	Key:  "prop_d92f06b49d9169ce",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀K:field_ops(complex). " +
			"∀x:complex.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"nf_host(K)",
			"x ∈ nf_integers(K).carrier",
		},
		Conclusion: "window_reduces(S, λi:D. window_constant(S, i, x))",
		Abbrev: Abbrev{
			{Name: "good", Text: "{i:D | " +
				"    nf_host(S.base(i)) ∧ " +
				"    (∃s:real. &0 < s ∧ S.point(i) ∈ price_system(H, s, p)) ∧ " +
				"    window_ring_on(S, i)}"},
			{Name: "holds", Text: "{i:D | K.carrier ⊆ S.base(i).carrier}"},
			{Name: "placed", Text: "λz:prod(set(complex), site_tensor(complex, num → real) → real). " +
				"    {i:D | " +
				"        S.point(i) = z ∧ " +
				"        (∀c:complex. " +
				"            c ∈ S.base(i).carrier ∧ c ≠ &0 ⇒ " +
				"            window_valuation(S, i, window_constant(S, i, c)) = " +
				"            -(t * place_value(p, window_place(p, z), c))) ∧ " +
				"        (∀L:num. ∀c d:complex. " +
				"            window_valuation(S, i, S.modulus(i)) = -(&L * (t * log(&p))) ∧ " +
				"            c ∈ S.base(i).carrier ∧ " +
				"            d ∈ S.base(i).carrier ∧ " +
				"            c ∈ window_place(p, z) ∧ " +
				"            d ∈ window_place(p, z) ⇒ " +
				"            (window_residue(S, i, window_constant(S, i, c)) = " +
				"                window_residue(S, i, window_constant(S, i, d)) ⇔ " +
				"                place_residue(p, window_place(p, z), L, c) = " +
				"                place_residue(p, window_place(p, z), L, d)))}"},
			{Name: "reduces", Text: "{i:D | " +
				"    ∃y:num. " +
				"        y ∈ S.ring(i).carrier ∧ window_congruent(S, i, window_constant(S, i, x), S.lift(i, y))}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Expr[Real],
		S *Expr[WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		x *Expr[Complex],
		local, host, integer Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(local, tensor_window.LocalLimitSystemDef),
			"S is a window system",
			"its scale is positive",
			"almost every point of S is one point of the price system",
			"every number field lies in almost every number field of S")
		system, positive, exhausts := parts[0], parts[1], parts[3]
		window := a.Conjuncts(
			a.Unfolded(system, tensor_window.WindowSystemOnDef),
			"H is an adelic comparison",
			"p is prime",
			"the indices carry an ultrafilter",
			"almost every index has a number field, a point of a price system and a ring of residues",
			"the precision tends to infinity")
		ultra, good := window[2], window[3]
		_, place := a.Unpack(
			GroupPremises(local, tensor_window.LocalSystemPlace.At(H, p, t, S)),
			"z")
		placed := a.Conjuncts(
			place,
			"z is a point of the price system",
			"its place is a valuation ring above p",
			"which meets the integers of each number field in the prime z names",
			"almost every point of S is z, and there a nonzero constant has the valuation the place gives it")
		valuationRing, valued := placed[1], placed[3]
		O := a.TermAs[Set[Complex]]("window_place(p, z)")
		ring := a.Conjuncts(
			a.Unfolded(valuationRing, valuation_tilt.AlgebraicValuationRingDef),
			"p is prime",
			"the place is a subring of the algebraic numbers",
			"which holds every nonzero algebraic number or its inverse",
			"and not the inverse of p")
		inPlace := a.Have(
			"x lies in the valuation ring of the place, which holds the integers of K",
			"x ∈ window_place(p, z)",
			BySets(host, ring[1], ring[2], integer, valuation_tilt.AlgebraicValuationIntegers.At(O, K)))
		inK := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(host, integer, number_field_places.HostComplexArithmetic.At(K)))
		algebraic := a.Have(
			"so x is an algebraic number",
			"x ∈ algebraic_numbers",
			BySets(host, inK, valuation_tilt.AlgebraicNumbersGaloisHost))
		nonnegative := a.Have(
			"unless x is zero its valuation at the place is not negative",
			"x ≠ &0 ⇒ &0 ≤ place_value(p, window_place(p, z), x)",
			Derive(func(b *Argument) {
				nonzero := b.Assume()
				b.Show(
					"an element of the valuation ring has a nonnegative valuation",
					By(
						nonzero,
						valuationRing,
						algebraic,
						inPlace,
						valuation_tilt.AlgebraicValuationLaws.At(p, O, x, x)))
			}))
		zeroConstant := a.Have(
			"at an index whose field is a number field the constant zero is the zero of the field",
			"∀i:D. nf_host(S.base(i)) ⇒ window_constant(S, i, &0) = window_field(S, i).zero",
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				baseHost := b.Assume()
				zero := b.Have(
					"the zero of that number field is the complex zero",
					"S.base(i).zero = &0",
					By(
						baseHost,
						number_field_places.HostComplexArithmetic.At(b.TermAs[FieldOps[Complex]]("S.base(i)"))))
				b.Show(
					"both are the class of the zero polynomial over one",
					Simp(
						Fwd(tensor_window.WindowConstantDef),
						Fwd(tensor_window.WindowFieldDef),
						Fwd(multivariate_rational_function.RationalFunctionFieldDef),
						Fwd(multivariate_rational_function.PolynomialFractionDef),
						Fwd(ring_localization.FractionFieldRecordDef),
						Fwd(ring_localization.FractionZeroDef),
						Fwd(polynomial_algebra.PolynomialAlgebraConstDef),
						Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
						Fwd(free_module.DeltaAtDef),
						Fwd(function_module.FunZeroDef)),
					zero.Rw(),
					Basic())
			}))
		pointwise := a.Have(
			"at an index with a ring of residues, a field holding K and "+
				"the place's valuation, the constant of x is congruent to a lift",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"nf_host(S.base(i))",
					"window_ring_on(S, i)",
					"K.carrier ⊆ S.base(i).carrier",
					"∀c:complex. " +
						"    c ∈ S.base(i).carrier ∧ c ≠ &0 ⇒ " +
						"    window_valuation(S, i, window_constant(S, i, c)) = " +
						"    -(t * place_value(p, window_place(p, z), c))",
				},
				Conclusion: "∃y:num. " +
					"    y ∈ S.ring(i).carrier ∧ window_congruent(S, i, window_constant(S, i, x), S.lift(i, y))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				facts := b.Conjuncts(
					b.Assume(),
					"the field of the index is a number field",
					"its ring is a ring of residues",
					"it holds K",
					"a nonzero constant has the valuation the place gives it")
				baseHost, residues, holds, valuation := facts[0], facts[1], facts[2], facts[3]
				inBase := b.Have(
					"x lies in the number field of the index",
					"x ∈ S.base(i).carrier",
					BySets(inK, holds))
				b.Cases(b.TermAs[Bool]("x = &0"))
				b.When(
					"the constant of zero is the zero of the field",
					func(c *Argument, zero Fact) {
						constant := c.Have(
							"the constant of x is zero",
							"window_constant(S, i, x) = window_field(S, i).zero",
							By(baseHost, zero, zeroConstant.At(i)))
						c.Show(
							"so it is congruent to the lift of a letter",
							By(residues, constant, inBase, At(tensor_window.WindowRingOnDef, S, i)))
					})
				b.Otherwise(
					"a nonzero integer has a constant of valuation at most zero",
					func(c *Argument, nonzero Fact) {
						integral := c.Have(
							"the constant of x is integral",
							"window_valuation(S, i, window_constant(S, i, x)) ≤ &0",
							ByArith(valuation.At(x), nonzero, inBase, positive, nonnegative))
						c.Show(
							"so it is congruent to the lift of a letter",
							By(residues, integral, inBase, At(tensor_window.WindowRingOnDef, S, i)))
					})
			}))
		meet := a.Have(
			"almost every index has a ring of residues, a field holding K and the valuation of the place",
			"«good» ∩ «holds» ∩ «placed»(z) ∈ S.filter",
			By(ultra, good, exhausts.At(K), host, valued, ultrafilter.UltraOnDef))
		inside := a.Have(
			"and there the constant of x reduces",
			"«good» ∩ «holds» ∩ «placed»(z) ⊆ «reduces»",
			BySets(pointwise))
		large := a.Have(
			"so it reduces at almost every index",
			"«reduces» ∈ S.filter",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
		a.Show(
			"the constants of x reduce into the rings of the system",
			By(large, WindowReducesDef))
	}),
})}

// RescaledIntegersReduce — in a rescaled limit system the constants of an
// integer of a number field reduce into the rings of the system. Almost every
// inner system is a local limit system, in which they reduce at almost every
// index (LocalIntegersReduce); the rescaled system has at each pair the
// constants and the congruence of the inner system at its inner index, and a
// set of pairs is large when almost every one of its fibres is.
var RescaledIntegersReduce = rescaledIntegersReduceThm{family.Add(registry.ProofEntry{
	Name: "RescaledIntegersReduce",
	Key:  "prop_8bbf2cf9ac4e704a",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀x:complex.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"nf_host(K)",
			"x ∈ nf_integers(K).carrier",
		},
		Conclusion: "window_reduces(rescaled_system(V, Z), " +
			"    λz:prod(num, D). window_constant(rescaled_system(V, Z), z, x))",
		Abbrev: Abbrev{
			{Name: "inner", Text: "λb:num. " +
				"    {n:D | " +
				"        ∃y:num. " +
				"            y ∈ Z(b).ring(n).carrier ∧ " +
				"            window_congruent(Z(b), n, window_constant(Z(b), n, x), Z(b).lift(n, y))}"},
			{Name: "paired", Text: "{w:prod(num, D) | " +
				"    ∃y:num. " +
				"        y ∈ Z(fst(w)).ring(snd(w)).carrier ∧ " +
				"        window_congruent(Z(fst(w)), " +
				"            snd(w), " +
				"            window_constant(Z(fst(w)), snd(w), x), " +
				"            Z(fst(w)).lift(snd(w), y))}"},
			{Name: "rescaled", Text: "{w:prod(num, D) | " +
				"    ∃y:num. " +
				"        y ∈ rescaled_system(V, Z).ring(w).carrier ∧ " +
				"        window_congruent(rescaled_system(V, Z), " +
				"            w, " +
				"            window_constant(rescaled_system(V, Z), w, x), " +
				"            rescaled_system(V, Z).lift(w, y))}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		x *Expr[Complex],
		rescaled, host, integer Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(rescaled, tensor_window.RescaledLimitSystemDef),
			"V is an ultrafilter",
			"its tails are large",
			"almost every inner system is a local limit system",
			"the scales are bounded")
		ultra, locals := parts[0], parts[2]
		fibres := a.Have(
			"in a local inner system the constants of x reduce at almost every index",
			"∀b:num. local_limit_system(H, p, t(b), Z(b)) ⇒ «inner»(b) ∈ Z(b).filter",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("b")
				local := b.Assume()
				b.Show(
					"which is what it is for them to reduce there",
					By(
						local,
						host,
						integer,
						WindowReducesDef,
						At(LocalIntegersReduce, H, p, b.TermAs[Real]("t(b)"), b.TermAs[WindowSystem[D]]("Z(b)"), K, x)))
			}))
		within := a.Have(
			"so every local inner system has the constants of x reducing at almost all its indices",
			"{b:num | local_limit_system(H, p, t(b), Z(b))} ⊆ {b:num | «inner»(b) ∈ Z(b).filter}",
			BySets(fibres))
		large := a.Have(
			"and almost every rescaling index has them",
			"{b:num | «inner»(b) ∈ Z(b).filter} ∈ V",
			By(ultra, locals, within, ultrafilter.UltraOnDef))
		same := a.Have(
			"at each pair the rescaled system has the constants, "+
				"the ring and the congruence of its inner system",
			"«rescaled» = «paired»",
			Simp(
				Fwd(tensor_window.RescaledSystemDef),
				Fwd(tensor_window.WindowCongruentDef),
				Fwd(tensor_window.WindowFieldDef),
				Fwd(tensor_window.WindowValuationDef),
				Fwd(tensor_window.WindowConstantDef)),
			Basic())
		fibre := a.Have(
			"the fibre over b of the pairs where the constant "+
				"reduces is the set of indices of Z(b) where it does",
			"∀b:num. {n:D | (b, n) ∈ «paired»} = «inner»(b)",
			BySets(pairs.Fst, pairs.Snd))
		iterated := a.Have(
			"so the pairs where it reduces are large in the iterated filter",
			"{b:num | {n:D | (b, n) ∈ «paired»} ∈ Z(b).filter} ∈ V",
			Simp(Fwd(fibre)),
			By(large))
		inFilter := a.Have(
			"which is the filter of the rescaled system",
			"«paired» ∈ rescaled_system(V, Z).filter",
			Simp(Fwd(tensor_window.RescaledSystemDef), Fwd(probe_limit.UltraIterateDef)),
			By(iterated))
		a.Show(
			"the constants of x reduce into the rings of the rescaled system",
			By(same, inFilter, WindowReducesDef))
	}),
})}
