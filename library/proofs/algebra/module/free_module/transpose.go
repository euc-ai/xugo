// transpose.go — the transpose of a linear map between free modules,
// hom_precompose with coefficients in a module N: for Φ from the free
// module on S to the free module on S', a function u on the target
// generators goes to s ↦ Σ_t Φ(δ_s)(t) • u(t) on S, and to N.zero off S.
// The pairing of a free-module element v with an N-valued function u is
// free_lift(R.zero, N.add, N.zero, N.smul, u, v). The transpose is linear
// between the function modules, adjoint to Φ under the pairing, reads Φ
// only on the free module, reverses composites, is linear in Φ and
// commutes with a linear map of coefficient modules: the laws every
// statement about the dual complex reduces to.

package free_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// HomPrecomposeDef — `hom_precompose(R, N, S, Φ, u, x)`: the transpose
// of Φ with coefficients in N, applied to a function u on the target
// basis set and read at x. For x in S it is the pairing of u with
// Φ(δ_x), free_lift(R.zero, N.add, N.zero, N.smul, u, Φ(δ_x)) =
// Σ_t Φ(δ_x)(t) • u(t); off S it is N.zero.
var HomPrecomposeDef = homPrecomposeDefThm{family.Define(registry.DefEntry{
	Name:  "HomPrecomposeDef",
	Const: "hom_precompose",
	Type:  "ring_ops(A) → module_ops(A, D) → set(I) → ((I → A) → E → A) → (E → D) → I → D",
	Key:   "prop_2204f59b6e9b2549",
	Equations: []string{
		"∀R:ring_ops(A). ∀N:module_ops(A, D). ∀S:set(I). ∀Φ:((I → A) → E → A). ∀u:(E → D). ∀x:I. " +
			"    hom_precompose(R, N, S, Φ, u, x) = " +
			"    COND(x ∈ S, " +
			"        free_lift(R.zero, N.add, N.zero, N.smul, u, Φ(delta_at(R.zero, R.one, x))), " +
			"        N.zero)",
	},
	Deps: []registry.EntryLike{FreeLiftDef, DeltaAtDef},
})}

// ---------------------------------------------------------------------------
// The transpose of one map
// ---------------------------------------------------------------------------

// HomPrecomposeHom — the transpose of a map carrying the free module on S
// into the free module on S' is linear between the function modules: at a
// point t of S it is the pairing with Φ(δ_t), a member of the free module
// on S', which is linear in the function, and off S it is N.zero, so it is
// a family of linear maps padded by zero.
var HomPrecomposeHom = homPrecomposeHomThm{family.Add(registry.ProofEntry{
	Name: "HomPrecomposeHom",
	Key:  "prop_7ed0e6f1f64c89c7",
	Reading: "Φ need not be linear: the transpose reads it only at the generators δ_s, s ∈ S, so " +
		"the splittings of a short exact sequence and a combination of maps transpose the same way.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀N:module_ops(A, C). ∀S:set(I). ∀S':set(E). ∀Φ:((I → A) → E → A).",
		Hypotheses: []string{
			"module_on(R, N)",
			"∀a:(I → A). a ∈ finite_supp(R.zero, R.carrier, S) ⇒ Φ(a) ∈ finite_supp(R.zero, R.carrier, S')",
		},
		Conclusion: "module_homomorphism(R, " +
			"    function_module(N, S'), " +
			"    function_module(N, S), " +
			"    hom_precompose(R, N, S, Φ))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			N *Expr[ModuleOps[A, C]],
			S *Expr[Set[I]],
			SPrime *Expr[Set[E]],
			Φ *Arrow2[Fun[I, A], E, A],
			coefficients module.ModuleFact[on.R, on.N],
			carries Fact,
		) {
			ring := module.RingOn.Read(coefficients)
			pairings := a.Have(
				"at a point t of S, pairing with Φ(δ_t) is linear in the function",
				Statement{
					Binders:    "∀t:I.",
					Hypotheses: []string{"t ∈ S"},
					Conclusion: "module_homomorphism(R, " +
						"    function_module(N, S'), " +
						"    N, " +
						"    λu:(E → C). free_lift(R.zero, N.add, N.zero, N.smul, u, Φ(delta_at(t))))",
				},
				Derive(func(b *Argument) {
					t := b.FixAs[I]("t")
					b.Show(
						"Φ(δ_t) lies in the free module on S', and pairing with a member of it is linear",
						By(b.Assume(), carries, DeltaAtIn.Read(ring).At(S, t), Read(FreeLiftMapHom, coefficients)))
				}))
			a.Show(
				"the transpose is these pairings on S and N.zero off it",
				Simp(Fwd(HomPrecomposeDef)),
				By(
					coefficients,
					pairings,
					function_module.FunModuleOn.Read(coefficients),
					function_module.PaddedFamilyHom))
		}),
})}

// HomPrecomposePairing — the transpose is adjoint to Φ under the pairing
// free_lift: ⟨Φ(v), u⟩ = ⟨v, Φᵗ(u)⟩. Both sides are linear in v on the free
// module on S, the left the pairing with u after Φ and the right the pairing
// with Φᵗ(u), whose values lie in N as Φᵗ is linear between the function
// modules. At a generator δ_s the right side is Φᵗ(u)(s), the pairing of u
// with Φ(δ_s), so the two agree on the generators and hence everywhere.
var HomPrecomposePairing = homPrecomposePairingThm{family.Add(registry.ProofEntry{
	Name: "HomPrecomposePairing",
	Key:  "prop_b264abfe9b61ff43",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀S:set(I). " +
			"∀S':set(E). " +
			"∀Φ:((I → A) → E → A). " +
			"∀v:(I → A). " +
			"∀u:(E → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"«transposeFreeMap»",
			"v ∈ finite_supp(R.zero, R.carrier, S)",
			"u ∈ fun_module(N.zero, N.carrier, S')",
		},
		Conclusion: "free_lift(R.zero, N.add, N.zero, N.smul, u, Φ(v)) = " +
			"free_lift(R.zero, N.add, N.zero, N.smul, hom_precompose(R, N, S, Φ, u), v)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			N *Expr[ModuleOps[A, C]],
			S *Expr[Set[I]],
			SPrime *Expr[Set[E]],
			Φ *Arrow2[Fun[I, A], E, A],
			v *Arrow[I, A],
			u *Arrow[E, C],
			coefficients module.ModuleFact[on.R, on.N],
			linear, vIn, uIn Fact,
		) {
			uParts := a.Conjuncts(
				a.Unfolded(uIn, function_module.FunModuleDef),
				"u takes its values in N",
				"and vanishes off S'")
			transpose := a.TermAs[Fun[I, C]]("hom_precompose(R, N, S, Φ, u)")
			transposeIn := a.Have(
				"Φᵗ is linear between the function modules, so Φᵗ(u) lies in the function module on S",
				"hom_precompose(R, N, S, Φ, u) ∈ function_module(N, S).carrier",
				By(
					uIn,
					coefficients,
					a.Unfolded(linear, module_homomorphism.ModuleHomomorphismDef),
					HomPrecomposeHom.At(R, N, S, SPrime, Φ),
					module_homomorphism.HomIn))
			transposeValues := a.Have(
				"so Φᵗ(u) takes its values in N",
				"∀x:I. hom_precompose(R, N, S, Φ, u, x) ∈ N.carrier",
				By(transposeIn, function_module.FunctionModuleValueIn))
			pairing := a.Have(
				"pairing with u is linear on the free module on S'",
				"module_homomorphism(R, free_module_record(R, S'), N, free_lift(R.zero, N.add, N.zero, N.smul, u))",
				By(uParts[0], FreeLiftHom.Read(coefficients)))
			left := a.Simplified(
				a.Have(
					"so is its composite with Φ, w ↦ ⟨Φ(w), u⟩, on the free module on S",
					"module_homomorphism(R, "+
						"    free_module_record(R, S), "+
						"    N, "+
						"    free_lift(R.zero, N.add, N.zero, N.smul, u) ∘ Φ)",
					By(linear, pairing, module_homomorphism.HomCompose)),
				Fwd(functions.ComposeApply))
			right := a.Have(
				"and w ↦ ⟨w, Φᵗ(u)⟩ is linear on the free module on S",
				"module_homomorphism(R, "+
					"    free_module_record(R, S), "+
					"    N, "+
					"    free_lift(R.zero, N.add, N.zero, N.smul, hom_precompose(R, N, S, Φ, u)))",
				By(transposeValues, FreeLiftHom.Read(coefficients)))
			generators := a.Have(
				"they agree at each generator: at s in S, ⟨δ_s, Φᵗ(u)⟩ is Φᵗ(u)(s), which is ⟨Φ(δ_s), u⟩",
				Statement{
					Binders:    "∀s:I.",
					Hypotheses: []string{"s ∈ S"},
					Conclusion: "free_lift(R.zero, N.add, N.zero, N.smul, u, Φ(delta_at(s))) = " +
						"free_lift(R.zero, N.add, N.zero, N.smul, hom_precompose(R, N, S, Φ, u), delta_at(s))",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[I]("s")
					b.Show(
						"the pairing with δ_s reads Φᵗ(u) at s, and at s in S the transpose pairs u with Φ(δ_s)",
						By(
							b.Assume(),
							transposeValues,
							FreeLiftDelta.Read(coefficients).At(S, transpose, s),
							HomPrecomposeDef.At(R, N, S, Φ, u, s)))
				}))
			a.Show(
				"two linear maps out of the free module on S that agree on its generators agree at v",
				By(
					vIn,
					left,
					right,
					generators,
					FreeLiftUnique.Read(coefficients).At(
						S,
						a.TermAs[Fun[Fun[I, A], C]]("λw:(I → A). free_lift(R.zero, N.add, N.zero, N.smul, u, Φ(w))"),
						a.TermAs[Fun[Fun[I, A], C]](
							"free_lift(R.zero, N.add, N.zero, N.smul, hom_precompose(R, N, S, Φ, u))"),
						v)))
		}),
})}

// HomPrecomposeCongruence — the transpose reads a map only on the free
// module: two maps equal there have one transpose, for at a point x of S
// both transposes pair with the maps' values at the generator δ_x, a member
// of the free module on S, and off S both are N.zero.
var HomPrecomposeCongruence = homPrecomposeCongruenceThm{family.Add(registry.ProofEntry{
	Name: "HomPrecomposeCongruence",
	Key:  "prop_e258d493943f26a6",
	Reading: "No hypothesis on u or on N: the two total functions are " +
		"equal. The ring puts each generator δ_x in the free module on S.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀N:module_ops(A, C). ∀S:set(I). ∀Φ Ψ:((I → A) → E → A).",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"∀a:(I → A). a ∈ finite_supp(R.zero, R.carrier, S) ⇒ Φ(a) = Ψ(a)",
		},
		Conclusion: "hom_precompose(R, N, S, Φ) = hom_precompose(R, N, S, Ψ)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			N *Expr[ModuleOps[A, C]],
			S *Expr[Set[I]],
			Φ, Ψ *Arrow2[Fun[I, A], E, A],
			ring comm_ring.CommRingFact[on.R],
			agree Fact,
		) {
			a.Show(
				"at a function u and a point x of S both pair u with the "+
					"maps' values at δ_x, where they agree; off S both are N.zero",
				Funext(),
				Simp(Fwd(HomPrecomposeDef)),
				By(agree, DeltaAtIn.Read(ring)))
		}),
})}

// ---------------------------------------------------------------------------
// Composites, combinations of maps and change of coefficients
// ---------------------------------------------------------------------------

// HomPrecomposeIdentity — the identity transposes to the identity on the
// function module: at a point x of S the transpose pairs u with the
// generator δ_x, which gives u(x), and off S it is N.zero, which is u(x)
// there too.
var HomPrecomposeIdentity = homPrecomposeIdentityThm{family.Add(registry.ProofEntry{
	Name: "HomPrecomposeIdentity",
	Key:  "prop_7e1f1335868be337",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀N:module_ops(A, C). ∀S:set(I). ∀u:(I → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"u ∈ fun_module(N.zero, N.carrier, S)",
		},
		Conclusion: "hom_precompose(R, N, S, λa:(I → A). a, u) = u",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			N *Expr[ModuleOps[A, C]],
			S *Expr[Set[I]],
			u *Arrow[I, C],
			coefficients module.ModuleFact[on.R, on.N],
			uIn Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(uIn, function_module.FunModuleDef),
				"u takes its values in N",
				"and vanishes off S")
			a.Show(
				"pointwise, the pairing of u with δ_x is u(x) at x in S, and off S both sides are N.zero",
				Funext(),
				Simp(Fwd(HomPrecomposeDef)),
				By(parts[0], parts[1], FreeLiftDelta.Read(coefficients)))
		}),
})}

// HomPrecomposeCompose — a composite transposes to the reversed composite
// of the transposes, for Ψ linear and Φ carrying the free module on S into
// that on S': at a point x of S the transpose of Ψ ∘ Φ pairs u with
// Ψ(Φ(δ_x)), which the adjunction for Ψ at Φ(δ_x), a member of the free
// module on S', turns into the pairing of Ψᵗ(u) with Φ(δ_x), the transpose
// of Φ at Ψᵗ(u); off S both are N.zero.
var HomPrecomposeCompose = homPrecomposeComposeThm{family.Add(registry.ProofEntry{
	Name: "HomPrecomposeCompose",
	Key:  "prop_c1caac7e90080907",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀S:set(I). " +
			"∀S':set(E). " +
			"∀S'':set(F). " +
			"∀Φ:((I → A) → E → A). " +
			"∀Ψ:((E → A) → F → A). " +
			"∀u:(F → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"∀a:(I → A). a ∈ finite_supp(R.zero, R.carrier, S) ⇒ Φ(a) ∈ finite_supp(R.zero, R.carrier, S')",
			"module_homomorphism(R, free_module_record(R, S'), free_module_record(R, S''), Ψ)",
			"u ∈ fun_module(N.zero, N.carrier, S'')",
		},
		Conclusion: "hom_precompose(R, N, S, λa:(I → A). Ψ(Φ(a)), u) = " +
			"hom_precompose(R, N, S, Φ, hom_precompose(R, N, S', Ψ, u))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			N *Expr[ModuleOps[A, C]],
			S *Expr[Set[I]],
			SPrime *Expr[Set[E]],
			SDoublePrime *Expr[Set[F]],
			Φ *Arrow2[Fun[I, A], E, A],
			Ψ *Arrow2[Fun[E, A], F, A],
			u *Arrow[F, C],
			coefficients module.ModuleFact[on.R, on.N],
			carriesΦ, linearΨ, uIn Fact,
		) {
			ring := module.RingOn.Read(coefficients)
			composite := a.TermAs[Fun2[Fun[I, A], F, A]]("λa:(I → A). Ψ(Φ(a))")
			transposeΨ := a.TermAs[Fun[E, C]]("hom_precompose(R, N, S', Ψ, u)")
			a.Show(
				"pointwise at x in S, the adjunction for Ψ at Φ(δ_x) turns ⟨Ψ(Φ(δ_x)), u⟩ into ⟨Φ(δ_x), Ψᵗ(u)⟩",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[I]("x")
					b.Show(
						"both transposes read the pairing at x in S and N.zero off S",
						By(
							carriesΦ,
							linearΨ,
							uIn,
							coefficients,
							HomPrecomposeDef.At(R, N, S, composite, u, x),
							HomPrecomposeDef.At(R, N, S, Φ, transposeΨ, x),
							DeltaAtIn.Read(ring).At(S, x),
							HomPrecomposePairing.Read(coefficients).At(
								SPrime,
								SDoublePrime,
								Ψ,
								b.TermAs[Fun[E, A]]("Φ(delta_at(x))"),
								u)))
				}))
		}),
})}

// HomPrecomposeLinear — the transpose is linear in the map: zero, sums,
// negatives, scalings and finite combinations. Pairing with u is linear on
// the free module on S'. At a point x of S each transpose pairs u with the
// map's value at the generator δ_x, a member of the free module on S', so a
// combination of maps transposes to the same combination of the pairings;
// off S every transpose is N.zero, and so is every combination of N.zero.
var HomPrecomposeLinear = homPrecomposeLinearThm{family.Add(registry.ProofEntry{
	Name: "HomPrecomposeLinear",
	Key:  "prop_5719ffba7f2d6c99",
	Reading: "The finite combination is the shape of an alternating face sum Σ_i " +
		"(−1)^i J(d_i), whose transpose is Σ_i (−1)^i J(d_i)ᵗ without expanding the sum in " +
		"the proof that reads it. The maps need not be linear, only carry the free module " +
		"on S into the one on S', and u is read only on S', where the pairing reads it.",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀N:module_ops(A, C). ∀S:set(I). ∀S':set(E). ∀u:(E → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"∀y:E. y ∈ S' ⇒ u(y) ∈ N.carrier",
		},
		Conclusion: "hom_precompose(R, N, S, λa:(I → A). fun_zero⟨D:E⟩(R.zero), u) = " +
			"fun_zero⟨D:I⟩(N.zero) ∧ " +
			"(∀Φ Ψ:((I → A) → E → A). " +
			"    (∀a:(I → A). " +
			"        a ∈ finite_supp(R.zero, R.carrier, S) ⇒ " +
			"        Φ(a) ∈ finite_supp(R.zero, R.carrier, S') ∧ " +
			"        Ψ(a) ∈ finite_supp(R.zero, R.carrier, S')) ⇒ " +
			"    hom_precompose(R, N, S, λa:(I → A). fun_add⟨D:E⟩(R.add, Φ(a), Ψ(a)), u) = " +
			"    fun_add⟨D:I⟩(N.add, hom_precompose(R, N, S, Φ, u), hom_precompose(R, N, S, Ψ, u)) ∧ " +
			"    hom_precompose(R, N, S, λa:(I → A). fun_neg⟨D:E⟩(R.neg, Φ(a)), u) = " +
			"    fun_neg⟨D:I⟩(N.neg, hom_precompose(R, N, S, Φ, u)) ∧ " +
			"    (∀c:A. " +
			"        c ∈ R.carrier ⇒ " +
			"        hom_precompose(R, N, S, λa:(I → A). fun_smul⟨D:E⟩(R.mul, c, Φ(a)), u) = " +
			"        fun_smul⟨D:I⟩(N.smul, c, hom_precompose(R, N, S, Φ, u)))) ∧ " +
			"(∀K:set(H). ∀φ:(H → (I → A) → E → A). ∀c:(H → A). " +
			"    finite(K) ∧ " +
			"    (∀k:H. " +
			"        k ∈ K ⇒ " +
			"        c(k) ∈ R.carrier ∧ " +
			"        (∀a:(I → A). " +
			"            a ∈ finite_supp(R.zero, R.carrier, S) ⇒ " +
			"            φ(k)(a) ∈ finite_supp(R.zero, R.carrier, S'))) ⇒ " +
			"    hom_precompose(R, " +
			"        N, " +
			"        S, " +
			"        λa:(I → A). " +
			"            module_sum(fun_add⟨D:E⟩(R.add), " +
			"                fun_zero⟨D:E⟩(R.zero), " +
			"                K, " +
			"                λk:H. fun_smul⟨D:E⟩(R.mul, c(k), φ(k)(a))), " +
			"        u) = " +
			"    module_sum(fun_add⟨D:I⟩(N.add), " +
			"        fun_zero⟨D:I⟩(N.zero), " +
			"        K, " +
			"        λk:H. fun_smul⟨D:I⟩(N.smul, c(k), hom_precompose(R, N, S, φ(k), u))))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			N *Expr[ModuleOps[A, C]],
			S *Expr[Set[I]],
			SPrime *Expr[Set[E]],
			u *Arrow[E, C],
			coefficients module.ModuleFact[on.R, on.N],
			uValues Fact,
		) {
			ring := module.RingOn.Read(coefficients)
			sums := module.AddMonoidOn.Read(coefficients)
			pairing := a.Have(
				"pairing with u is linear on the free module on S'",
				"module_homomorphism(R, free_module_record(R, S'), N, free_lift(R.zero, N.add, N.zero, N.smul, u))",
				By(uValues, FreeLiftHom.Read(coefficients)))
			pairWithU := a.TermAs[Fun[Fun[E, A], C]]("free_lift(R.zero, N.add, N.zero, N.smul, u)")
			free := a.TermAs[ModuleOps[A, Fun[E, A]]]("free_module_record(R, S')")
			zero := a.TermAs[C]("N.zero")
			zeroMap := a.TermAs[Fun2[Fun[I, A], E, A]]("λa:(I → A). fun_zero⟨D:E⟩(R.zero)")
			a.Show(
				"the transpose takes the zero map, sums, negatives, scalings "+
					"and finite combinations to the same of the transposes",
				SplitConjAll(
					Case(
						"the zero map: the pairing of u with the zero function is N.zero",
						Funext(),
						a.ForEach(func(x *Expr[I]) Action {
							return By(
								HomPrecomposeDef.At(R, N, S, zeroMap, u, x),
								function_module.FunZeroDef.At(zero, x),
								module_homomorphism.HomZero.Read(pairing))
						})),
					Case(
						"sums, negatives and scalings of maps carrying the free module on S into that on S'",
						Derive(func(b *Argument) {
							Φ := b.FixAs[Fun2[Fun[I, A], E, A]]("Φ")
							Ψ := b.FixAs[Fun2[Fun[I, A], E, A]]("Ψ")
							images := b.Assume()
							transposeΦ := b.TermAs[Fun[I, C]]("hom_precompose(R, N, S, Φ, u)")
							transposeΨ := b.TermAs[Fun[I, C]]("hom_precompose(R, N, S, Ψ, u)")
							b.Show(
								"pointwise: at x in S each transpose pairs u with its map's "+
									"value at δ_x, where pairing is linear; off S all are N.zero",
								SplitConjAll(
									Case(
										"sums",
										Funext(),
										Derive(func(d *Argument) {
											x := d.FixAs[I]("x")
											d.Show(
												"the pairing of u is additive at Φ(δ_x) and Ψ(δ_x), and N.zero + N.zero = N.zero",
												By(
													images.At(d.TermAs[Fun[I, A]]("delta_at(x)")),
													DeltaAtIn.Read(ring).At(S, x),
													HomPrecomposeDef.At(
														R,
														N,
														S,
														d.TermAs[Fun2[Fun[I, A], E, A]]("λa:(I → A). fun_add⟨D:E⟩(R.add, Φ(a), Ψ(a))"),
														u,
														x),
													HomPrecomposeDef.At(R, N, S, Φ, u, x),
													HomPrecomposeDef.At(R, N, S, Ψ, u, x),
													function_module.FunAddDef.At(d.TermAs[Op[C]]("N.add"), transposeΦ, transposeΨ, x),
													module_homomorphism.HomAdd.Read(pairing).AsFact().At(
														d.TermAs[Fun[E, A]]("Φ(delta_at(x))"),
														d.TermAs[Fun[E, A]]("Ψ(delta_at(x))")),
													comm_monoid.LeftIdentityOn.Read(sums).AsFact().At(zero),
													comm_monoid.IdentityIn.Read(sums)))
										})),
									Case(
										"negatives",
										Funext(),
										Derive(func(d *Argument) {
											x := d.FixAs[I]("x")
											d.Show(
												"the pairing of u keeps the negative of Φ(δ_x), and -N.zero = N.zero",
												By(
													images.At(d.TermAs[Fun[I, A]]("delta_at(x)")),
													pairing,
													DeltaAtIn.Read(ring).At(S, x),
													HomPrecomposeDef.At(
														R,
														N,
														S,
														d.TermAs[Fun2[Fun[I, A], E, A]]("λa:(I → A). fun_neg⟨D:E⟩(R.neg, Φ(a))"),
														u,
														x),
													HomPrecomposeDef.At(R, N, S, Φ, u, x),
													function_module.FunNegDef.At(d.TermAs[Fun[C, C]]("N.neg"), transposeΦ, x),
													module_homomorphism.HomNeg.At(R, free, N, pairWithU, d.TermAs[Fun[E, A]]("Φ(delta_at(x))")),
													group.InvOneOn.Read(module.AddGroupOn.Read(coefficients))))
										})),
									Case(
										"scalings",
										Derive(func(d *Argument) {
											c := d.FixAs[A]("c")
											cIn := d.Assume()
											d.Show(
												"pointwise, as the pairing of u commutes with scaling and c • N.zero = N.zero",
												Funext(),
												Derive(func(e *Argument) {
													x := e.FixAs[I]("x")
													e.Show(
														"the pairing of u with c • Φ(δ_x) is c times the pairing, and c • N.zero = N.zero",
														By(
															cIn,
															images.At(e.TermAs[Fun[I, A]]("delta_at(x)")),
															DeltaAtIn.Read(ring).At(S, x),
															HomPrecomposeDef.At(
																R,
																N,
																S,
																e.TermAs[Fun2[Fun[I, A], E, A]]("λa:(I → A). fun_smul⟨D:E⟩(R.mul, c, Φ(a))"),
																u,
																x),
															HomPrecomposeDef.At(R, N, S, Φ, u, x),
															function_module.FunSmulDef.At(e.TermAs[Fun2[A, C, C]]("N.smul"), c, transposeΦ, x),
															module_homomorphism.HomSmul.Read(pairing).AsFact().At(
																c,
																e.TermAs[Fun[E, A]]("Φ(delta_at(x))")),
															module.SmulZero.Read(coefficients).AsFact().At(c)))
												}))
										})),
								))
						})),
					Case(
						"finite combinations",
						Derive(func(b *Argument) {
							K := b.FixAs[Set[H]]("K")
							b.FixAs[Fun[H, Fun2[Fun[I, A], E, A]]]("φ")
							coefficient := b.FixAs[Fun[H, A]]("c")
							given := b.Conjuncts(
								b.Assume(),
								"K is finite",
								"each coefficient lies in R and each map carries the free module on S into that on S'")
							finite, each := given[0], given[1]
							combination := b.TermAs[Fun2[Fun[I, A], E, A]](
								"λa:(I → A). " +
									"    module_sum(fun_add⟨D:E⟩(R.add), " +
									"        fun_zero⟨D:E⟩(R.zero), " +
									"        K, " +
									"        λk:H. fun_smul⟨D:E⟩(R.mul, c(k), φ(k)(a)))")
							values := b.Have(
								"each transpose φ(k)ᵗ(u) takes its values in N: pairings of u on S, N.zero off it",
								"∀k:H. ∀z:I. k ∈ K ⇒ hom_precompose(R, N, S, φ(k), u, z) ∈ N.carrier",
								Derive(func(d *Argument) {
									k, z := d.FixAs[H]("k"), d.FixAs[I]("z")
									d.Show(
										"on S the pairing lies in N as φ(k)(δ_z) lies in the free module on S'",
										By(
											d.Assume(),
											each.At(k),
											HomPrecomposeDef.At(R, N, S, d.TermAs[Fun2[Fun[I, A], E, A]]("φ(k)"), u, z),
											DeltaAtIn.Read(ring).At(S, z),
											module_homomorphism.HomIn.Read(pairing).AsFact().At(
												d.TermAs[Fun[E, A]]("φ(k)(delta_at(z))")),
											comm_monoid.IdentityIn.Read(sums)))
								}))
							b.Show(
								"pointwise, the combination of the transposes is that of their values",
								Funext(),
								Derive(func(d *Argument) {
									x := d.FixAs[I]("x")
									evaluated := d.Have(
										"read at x, the combination of the transposes is the combination of their values at x",
										"module_sum(fun_add⟨D:I⟩(N.add), "+
											"    fun_zero⟨D:I⟩(N.zero), "+
											"    K, "+
											"    λk:H. fun_smul⟨D:I⟩(N.smul, c(k), hom_precompose(R, N, S, φ(k), u)), "+
											"    x) = "+
											"module_sum(N.add, N.zero, K, λk:H. c(k) • hom_precompose(R, N, S, φ(k), u, x))",
										Simp(Fwd(function_module.FunSmulDef)),
										By(
											finite,
											values,
											each,
											coefficients,
											function_module.ModuleSumApply,
											module.SmulIn.Read(coefficients)))
									d.Cases(d.Term("x ∈ S"))
									d.When(
										"at x in S the transpose of the combination pairs u with its value at δ_x",
										func(e *Argument, inS Fact) {
											atX := e.Have(
												"at x each transpose φ(k)ᵗ(u) pairs u with φ(k)(δ_x)",
												"∀k:H. "+
													"    hom_precompose(R, N, S, φ(k), u, x) = "+
													"    free_lift(R.zero, N.add, N.zero, N.smul, u, φ(k)(delta_at(x)))",
												By(inS, HomPrecomposeDef))
											e.Show(
												"the pairing is linear, so it takes the combination to the combination of the pairings",
												CalcEq(
													Leg(
														e.TermAs[C](
															"free_lift(R.zero, "+
																"    N.add, "+
																"    N.zero, "+
																"    N.smul, "+
																"    u, "+
																"    module_sum(fun_add⟨D:E⟩(R.add), "+
																"        fun_zero⟨D:E⟩(R.zero), "+
																"        K, "+
																"        λk:H. fun_smul⟨D:E⟩(R.mul, c(k), φ(k)(delta_at(x)))))"),
														"at x in S the transpose pairs u with the combination's value at δ_x",
														By(inS, HomPrecomposeDef.At(R, N, S, combination, u, x))),
													Leg(
														e.TermAs[C](
															"module_sum(N.add, "+
																"    N.zero, "+
																"    K, "+
																"    λk:H. c(k) • free_lift(R.zero, N.add, N.zero, N.smul, u, φ(k)(delta_at(x))))"),
														"the pairing is linear and each φ(k)(δ_x) lies in the free module on S'",
														By(
															finite,
															each,
															inS,
															pairing,
															DeltaAtIn.Read(ring).At(S, x),
															module_homomorphism.HomCombination.At(
																R,
																free,
																N,
																pairWithU,
																K,
																coefficient,
																e.TermAs[Fun[H, Fun[E, A]]]("λk:H. φ(k)(delta_at(x))")))),
													Leg(
														e.TermAs[C]("module_sum(N.add, N.zero, K, λk:H. c(k) • hom_precompose(R, N, S, φ(k), u, x))"),
														"termwise, each pairing is the transpose at x",
														By(atX, finite_sum.ModuleSumCongruence)),
													FinalLeg(
														"which is the combination of the transposes read at x",
														By(evaluated)),
												))
										})
									d.Otherwise(
										"off S every transpose vanishes at x, and so does the combination",
										func(e *Argument, outS Fact) {
											vanish := e.Have(
												"each term c(k) • φ(k)ᵗ(u)(x) is c(k) • N.zero = N.zero",
												"∀k:H. k ∈ K ⇒ c(k) • hom_precompose(R, N, S, φ(k), u, x) = N.zero",
												By(outS, each, HomPrecomposeDef, module.SmulZero.Read(coefficients)))
											e.Show(
												"both sides are N.zero",
												By(
													finite,
													outS,
													vanish,
													evaluated,
													HomPrecomposeDef.At(R, N, S, combination, u, x),
													finite_sum.ModuleSumIdentity.Read(sums).At(
														K,
														e.TermAs[Fun[H, C]]("λk:H. c(k) • hom_precompose(R, N, S, φ(k), u, x)"))))
										})
								}))
						})),
				))
		}),
})}

// HomPrecomposeDifference — the difference of two transposes is the
// transpose of the difference of the maps, read through any X that agrees
// with Φ − Ψ on the free module: Φᵗ(u) − Ψᵗ(u) = Xᵗ(u). With Φ and Ψ, −Ψ
// carries the free module on S into that on S', the free module on S' being
// closed under negatives; the transpose is linear in the map, so the
// difference of the transposes is the transpose of Φ + (−Ψ), and it reads a
// map only on the free module, where Φ + (−Ψ) is X.
var HomPrecomposeDifference = homPrecomposeDifferenceThm{family.Add(registry.ProofEntry{
	Name: "HomPrecomposeDifference",
	Key:  "prop_14b13083ad80f120",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀S:set(I). " +
			"∀S':set(E). " +
			"∀Φ Ψ X:((I → A) → E → A). " +
			"∀u:(E → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"∀a:(I → A). " +
				"    a ∈ finite_supp(R.zero, R.carrier, S) ⇒ " +
				"    Φ(a) ∈ finite_supp(R.zero, R.carrier, S') ∧ Ψ(a) ∈ finite_supp(R.zero, R.carrier, S')",
			"∀a:(I → A). " +
				"    a ∈ finite_supp(R.zero, R.carrier, S) ⇒ fun_add(R.add, Φ(a), fun_neg(R.neg, Ψ(a))) = X(a)",
			"∀y:E. y ∈ S' ⇒ u(y) ∈ N.carrier",
		},
		Conclusion: "fun_add(N.add, " +
			"    hom_precompose(R, N, S, Φ, u), " +
			"    fun_neg(N.neg, hom_precompose(R, N, S, Ψ, u))) = " +
			"hom_precompose(R, N, S, X, u)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			N *Expr[ModuleOps[A, C]],
			S *Expr[Set[I]],
			SPrime *Expr[Set[E]],
			Φ, Ψ, X *Arrow2[Fun[I, A], E, A],
			u *Arrow[E, C],
			coefficients module.ModuleFact[on.R, on.N],
			carries, agree, uValues Fact,
		) {
			ring := module.RingOn.Read(coefficients)
			free := a.Have(
				"the free module on S' is a module",
				"module_on(R, free_module_record(R, S'))",
				By(ring, FreeModuleOn))
			negatives := group.InvIn.Read(module.AddGroupOn.Read(free))
			values := a.Have(
				"Φ, Ψ and −Ψ carry the free module on S into that on S'",
				Statement{
					Binders: "∀a:(I → A).",
					Hypotheses: []string{
						"a ∈ finite_supp(R.zero, R.carrier, S)",
					},
					Conclusion: "Φ(a) ∈ finite_supp(R.zero, R.carrier, S') ∧ " +
						"Ψ(a) ∈ finite_supp(R.zero, R.carrier, S') ∧ " +
						"fun_neg(R.neg, Ψ(a)) ∈ finite_supp(R.zero, R.carrier, S')",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[I, A]]("a")
					b.Show(
						"the free module on S' holds the negative of each of its members",
						By(b.Assume(), carries.At(x), negatives.AsFact().At(b.TermAs[Fun[E, A]]("Ψ(a)"))))
				}))
			a.Show(
				"the transpose is linear in the map, and Φ − Ψ agrees with X on the free module",
				CalcEq(
					Leg(
						a.TermAs[Fun[I, C]](
							"hom_precompose(R, N, S, λa:(I → A). fun_add(R.add, Φ(a), fun_neg(R.neg, Ψ(a))), u)"),
						"the transposes of a sum and of a negative are the sum and the negative of the transposes",
						By(values, uValues, HomPrecomposeLinear.Read(coefficients).At(S, SPrime, u))),
					FinalLeg(
						"Φ − Ψ agrees with X on the free module, so the two have one transpose",
						By(
							agree,
							HomPrecomposeCongruence.Read(ring).At(
								N,
								S,
								a.TermAs[Fun2[Fun[I, A], E, A]]("λa:(I → A). fun_add(R.add, Φ(a), fun_neg(R.neg, Ψ(a)))"),
								X))),
				))
		}),
})}

// HomPrecomposeCoefficientNatural — a linear map of coefficient modules
// commutes with the transpose.
var HomPrecomposeCoefficientNatural = homPrecomposeCoefficientNaturalThm{family.Add(registry.ProofEntry{
	Name: "HomPrecomposeCoefficientNatural",
	Key:  "prop_b57bd46ed2ae1c31",
	Deps: []registry.EntryLike{HomPrecomposeDef, FreeLiftDef, HomDeltaIn, function_module.FunModuleDef,
		module_homomorphism.HomSum, module_homomorphism.HomSmul, module_homomorphism.HomZero},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀N:module_ops(A, C). " +
			"∀N':module_ops(A, D). " +
			"∀k:(C → D). " +
			"∀S:set(I). " +
			"∀S':set(E). " +
			"∀Φ:((I → A) → E → A). " +
			"∀u:(E → C).",
		Hypotheses: []string{
			"module_on(R, N)",
			"module_on(R, N')",
			"module_homomorphism(R, N, N', k)",
			"«transposeFreeMap»",
			"u ∈ fun_module(N.zero, N.carrier, S')",
		},
		Conclusion: "(λx:I. k(hom_precompose(R, N, S, Φ, u, x))) = " +
			"hom_precompose(R, N', S, Φ, λy:E. k(u(y)))",
	},
		"At s ∈ S, k of the finite sum Σ_t Φ(δ_s)(t) • u(t) — finite because Φ(δ_s) lies in the "+
			"free module on S' (HomDeltaIn) — is the sum of Φ(δ_s)(t) • k(u(t)) over the same index set "+
			"(HomSum, HomSmul; HomPrecomposeDef, FreeLiftDef); off S, k(N.zero) = N'.zero (HomZero)."),
})}
