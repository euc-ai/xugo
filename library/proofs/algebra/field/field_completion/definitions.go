package field_completion

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_transport"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicBallDef — the ball of radius n about zero for an integer order v on a
// field L: the points of L that are zero or of order at least n.
var AdicBallDef = adicBallDefThm{family.Define(registry.DefEntry{
	Name:  "AdicBallDef",
	Key:   "prop_b0e2842c5bd71e4f",
	Const: "adic_ball",
	Type:  "field_ops(A) → (A → int) → num → set(A)",
	Equations: []string{
		"∀L:field_ops(A). ∀v:(A → int). ∀n:num. " +
			"    adic_ball(L, v, n) = {x:A | x ∈ L.carrier ∧ (x = L.zero ∨ int_of_num(n) ≤ v(x))}",
	},
})}

// AdicConvergesDef — a sequence a in a field L converges to y under the order
// v: y lies in L, and from some index on y − a(i) lies in each ball about zero.
var AdicConvergesDef = adicConvergesDefThm{family.Define(registry.DefEntry{
	Name:  "AdicConvergesDef",
	Key:   "prop_1cb2ed103f74fa56",
	Deps:  []registry.EntryLike{AdicBallDef},
	Const: "adic_converges",
	Type:  "field_ops(A) → (A → int) → (num → A) → A → bool",
	Equations: []string{
		"∀L:field_ops(A). ∀v:(A → int). ∀a:(num → A). ∀y:A. " +
			"    adic_converges(L, v, a, y) ⇔ " +
			"    y ∈ L.carrier ∧ (∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ L.sub(y, a(i)) ∈ adic_ball(L, v, n))",
	},
})}

// AdicSequenceRingDef — the sequences in a field F under termwise
// operations, as a ring on the sequences whose terms lie in F.
var AdicSequenceRingDef = adicSequenceRingDefThm{family.Define(registry.DefEntry{
	Name:  "AdicSequenceRingDef",
	Key:   "prop_c85072b0113b1e55",
	Const: "adic_sequence_ring",
	Type:  "field_ops(A) → ring_ops(num → A)",
	Equations: []string{
		"∀F:field_ops(A). " +
			"    adic_sequence_ring(F) = " +
			"    mk_ring(λa:(num → A). λb:(num → A). λi:num. F.add(a(i), b(i)), " +
			"        λi:num. F.zero, " +
			"        λa:(num → A). λi:num. F.neg(a(i)), " +
			"        λa:(num → A). λb:(num → A). λi:num. F.mul(a(i), b(i)), " +
			"        λi:num. F.one, " +
			"        λa:(num → A). λb:(num → A). λi:num. F.sub(a(i), b(i)), " +
			"        {a:num → A | ∀i:num. a(i) ∈ F.carrier})",
	},
})}

// AdicCauchyDef — the Cauchy sequences of F for the order w: sequences in
// F whose terms are eventually within every ball of each other.
var AdicCauchyDef = adicCauchyDefThm{family.Define(registry.DefEntry{
	Name:  "AdicCauchyDef",
	Key:   "prop_86ef48f081508d0c",
	Deps:  []registry.EntryLike{AdicBallDef},
	Const: "adic_cauchy",
	Type:  "field_ops(complex) → (complex → int) → set(num → complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀w:(complex → int). " +
			"    adic_cauchy(F, w) = " +
			"    {a:num → complex | " +
			"        (∀i:num. a(i) ∈ F.carrier) ∧ " +
			"        (∀n:num. ∃m:num. ∀i j:num. m ≤ i ∧ m ≤ j ⇒ F.sub(a(i), a(j)) ∈ adic_ball(F, w, n))}",
	},
})}

// AdicNullDef — the null sequences of F for the order w: sequences in F
// eventually inside every ball around zero.
var AdicNullDef = adicNullDefThm{family.Define(registry.DefEntry{
	Name:  "AdicNullDef",
	Key:   "prop_ffeed17a70640c93",
	Deps:  []registry.EntryLike{AdicBallDef},
	Const: "adic_null",
	Type:  "field_ops(complex) → (complex → int) → set(num → complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀w:(complex → int). " +
			"    adic_null(F, w) = " +
			"    {a:num → complex | " +
			"        (∀i:num. a(i) ∈ F.carrier) ∧ (∀n:num. ∃m:num. ∀i:num. m ≤ i ⇒ a(i) ∈ adic_ball(F, w, n))}",
	},
})}

// AdicEventualOrderDef — a sequence a in a field F is eventually of order k
// under w: from some index on its terms are nonzero and of order k.
var AdicEventualOrderDef = adicEventualOrderDefThm{family.Define(registry.DefEntry{
	Name:  "AdicEventualOrderDef",
	Key:   "prop_77148519bb6f379f",
	Const: "adic_eventual_order",
	Type:  "field_ops(A) → (A → int) → (num → A) → int → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀w:(A → int). ∀a:(num → A). ∀k:int. " +
			"    adic_eventual_order(F, w, a, k) ⇔ ∃m:num. ∀i:num. m ≤ i ⇒ a(i) ≠ F.zero ∧ w(a(i)) = k",
	},
})}

// AdicLimitOrderDef — the eventual order of a sequence in F: the order its
// terms take from some index on, where they are nonzero and of one order.
var AdicLimitOrderDef = adicLimitOrderDefThm{family.Define(registry.DefEntry{
	Name:  "AdicLimitOrderDef",
	Key:   "prop_66f5ad650a28bc0d",
	Deps:  []registry.EntryLike{AdicEventualOrderDef},
	Const: "adic_limit_order",
	Type:  "field_ops(complex) → (complex → int) → (num → complex) → int",
	Equations: []string{
		"∀F:field_ops(complex). ∀w:(complex → int). ∀a:(num → complex). " +
			"    adic_limit_order(F, w, a) = εk:int. adic_eventual_order(F, w, a, k)",
	},
})}

// AdicSequenceCodeDef — a chosen injection of the complex sequences into ℂ.
var AdicSequenceCodeDef = adicSequenceCodeDefThm{family.Define(registry.DefEntry{
	Name:  "AdicSequenceCodeDef",
	Key:   "prop_60a7c49fd902f26b",
	Const: "adic_sequence_code",
	Type:  "(num → complex) → complex",
	Equations: []string{
		"adic_sequence_code = εc:((num → complex) → complex). injective_on(𝕌, c)",
	},
})}

// AdicCosetCodeDef — a set of complex sequences coded in ℂ by the code of a
// chosen member.
var AdicCosetCodeDef = adicCosetCodeDefThm{family.Define(registry.DefEntry{
	Name:  "AdicCosetCodeDef",
	Key:   "prop_8546f15b75b8e834",
	Deps:  []registry.EntryLike{AdicSequenceCodeDef},
	Const: "adic_coset_code",
	Type:  "set(num → complex) → complex",
	Equations: []string{
		"∀C:set(num → complex). adic_coset_code(C) = adic_sequence_code(εa:num → complex. a ∈ C)",
	},
})}

// AdicClassDef — the class of a sequence in ℂ: the code of its coset modulo
// the null sequences.
var AdicClassDef = adicClassDefThm{family.Define(registry.DefEntry{
	Name:  "AdicClassDef",
	Key:   "prop_17c060d79355011e",
	Deps:  []registry.EntryLike{AdicSequenceRingDef, AdicNullDef, AdicCosetCodeDef},
	Const: "adic_class",
	Type:  "field_ops(complex) → (complex → int) → (num → complex) → complex",
	Equations: []string{
		"∀F:field_ops(complex). ∀w:(complex → int). ∀a:(num → complex). " +
			"    adic_class(F, w, a) = " +
			"    adic_coset_code(left_coset(adic_sequence_ring(F).add, a, adic_null(F, w)))",
	},
})}

// AdicCompletionDef — the completion of F at the order w: the Cauchy
// sequences modulo the null sequences, carried into ℂ by the coset code.
var AdicCompletionDef = adicCompletionDefThm{family.Define(registry.DefEntry{
	Name:  "AdicCompletionDef",
	Key:   "prop_35d3bcc25c2fc245",
	Deps:  []registry.EntryLike{AdicSequenceRingDef, AdicCauchyDef, AdicNullDef, AdicCosetCodeDef},
	Const: "adic_completion",
	Type:  "field_ops(complex) → (complex → int) → field_ops(complex)",
	Equations: []string{
		"∀F:field_ops(complex). ∀w:(complex → int). " +
			"    adic_completion(F, w) = " +
			"    transport_field(adic_coset_code, " +
			"        ideal_quotient_field(restrict_ring(adic_sequence_ring(F), adic_cauchy(F, w)), " +
			"            adic_null(F, w)))",
	},
})}

// AdicCompletionOrderDef — the order on the completion: the eventual order
// of a Cauchy sequence whose class is the point.
var AdicCompletionOrderDef = adicCompletionOrderDefThm{family.Define(registry.DefEntry{
	Name:  "AdicCompletionOrderDef",
	Key:   "prop_af5f24e3721c2242",
	Deps:  []registry.EntryLike{AdicCauchyDef, AdicLimitOrderDef, AdicClassDef},
	Const: "adic_completion_order",
	Type:  "field_ops(complex) → (complex → int) → complex → int",
	Equations: []string{
		"∀F:field_ops(complex). ∀w:(complex → int). ∀z:complex. " +
			"    adic_completion_order(F, w, z) = " +
			"    adic_limit_order(F, w, εa:num → complex. a ∈ adic_cauchy(F, w) ∧ adic_class(F, w, a) = z)",
	},
})}

// AdicCompletionMapDef — F in its completion: the class of the constant
// sequence.
var AdicCompletionMapDef = adicCompletionMapDefThm{family.Define(registry.DefEntry{
	Name:  "AdicCompletionMapDef",
	Key:   "prop_e6df37050742545d",
	Deps:  []registry.EntryLike{AdicClassDef},
	Const: "adic_completion_map",
	Type:  "field_ops(complex) → (complex → int) → complex → complex",
	Equations: []string{
		"∀F:field_ops(complex). ∀w:(complex → int). ∀x:complex. " +
			"    adic_completion_map(F, w, x) = adic_class(F, w, λi:num. x)",
	},
})}
