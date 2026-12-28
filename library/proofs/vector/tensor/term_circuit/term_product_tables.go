package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// TermProductTables — the successive products admit compatible context,
// input, length, term and probe tables. Once the contexts and input sets
// are fixed, carry the inputs on the enlarged set and keep the remaining
// entries unchanged for their own turns.
var TermProductTables = termProductTablesThm{family.Add(registry.ProofEntry{
	Name: "TermProductTables",
	Key:  "prop_d32b224b2379e180",
	Build: family.Theorem("∀K:(D → field_ops(A)). "+
		"∀δ:(num → P). "+
		"∀C:(P → D → cone_context(A)). "+
		"∀M:(P → set(num)). "+
		"∀T:(P → num → gate_term(D)). "+
		"∀G:(P → D → num → cone_probe(A)). "+
		"∀n:(P → num). "+
		"∀H:(D → cone_context(A)). "+
		"∀u:(num → D → (num → num) → num). "+
		"∃E:(num → D → cone_context(A)). "+
		"∃l:(num → num → D → (num → num) → num). "+
		"∃N:(num → set(num)). "+
		"∃t:(num → num → gate_term(D)). "+
		"∃F:(num → D → num → cone_probe(A)). "+
		"∃k:(num → num). "+
		"    E(0) = H ∧ "+
		"    N(0) = ∅ ∧ "+
		"    k(0) = 0 ∧ "+
		"    l(0) = u ∧ "+
		"    (∀s:num. "+
		"        E(suc(s)) = (λi:D. cone_product(K(i), E(s, i), C(δ(s), i))) ∧ "+
		"        N(suc(s)) = N(s) ∪ M(δ(s)) ∧ "+
		"        k(suc(s)) = n(δ(s)) + k(s) ∧ "+
		"        t(suc(s)) = (λj:num. COND(j < n(δ(s)), T(δ(s), j), t(s, j - n(δ(s))))) ∧ "+
		"        F(suc(s)) = (λi:D. λj:num. COND(j < n(δ(s)), G(δ(s), i, j), F(s, i, j - n(δ(s))))) ∧ "+
		"        l(suc(s)) = "+
		"        λm:num. "+
		"            COND(m ∈ N(suc(s)), "+
		"                COND(m ∈ N(s), "+
		"                    probe_limit_carry(E(s), λi:D. λv:num. v, l(s, m)), "+
		"                    probe_limit_carry(C(δ(s)), λi:D. λv:num. E(s, i).arity + v, l(s, m))), "+
		"                l(s, m)))",
		func(
			a *Argument,
			K *Arrow[D, FieldOps[A]],
			δ *Arrow[Nat, P],
			C *Arrow2[P, D, ConeContext[A]],
			M *Arrow2[P, Nat, Bool],
			T *Arrow2[P, Nat, GateTerm[D]],
			G *Expr[Fun3[P, D, Nat, ConeProbe[A]]],
			n *Arrow[P, Nat],
			H *Arrow[D, ConeContext[A]],
			u *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
		) {
			type context = Fun[D, ConeContext[A]]
			type terms = Fun[Nat, GateTerm[D]]
			type probes = Fun2[D, Nat, ConeProbe[A]]
			type inputs = Fun3[Nat, D, Fun[Nat, Nat], Nat]

			E, products := a.Unpack(nat_arith.PrimRecursion.At(
				a.TermAs[Fun2[context, Nat, context]](
					"λX:(D → cone_context(A)). λs:num. λi:D. cone_product(K(i), X(i), C(δ(s), i))"),
				H), "E")
			N, supports := a.Unpack(nat_arith.PrimRecursion.At(
				a.TermAs[Fun2[Set[Nat], Nat, Set[Nat]]]("λS:set(num). λs:num. S ∪ M(δ(s))"),
				a.TermAs[Set[Nat]]("∅")), "N")
			k, lengths := a.Unpack(nat_arith.PrimRecursion.At(
				a.TermAs[Op[Nat]]("λq:num. λs:num. n(δ(s)) + q"),
				a.TermAs[Nat]("0")), "k")

			// The initial list has length zero, so its two tables may start at any block.
			t, termRows := a.Unpack(nat_arith.PrimRecursion.At(
				a.TermAs[Fun2[terms, Nat, terms]](
					"λh:(num → gate_term(D)). λs:num. λj:num. COND(j < n(δ(s)), T(δ(s), j), h(j - n(δ(s))))"),
				a.TermAs[terms]("T(δ(0))")), "t")
			F, probeRows := a.Unpack(nat_arith.PrimRecursion.At(
				a.TermAs[Fun2[probes, Nat, probes]](
					"λB:(D → num → cone_probe(A)). λs:num. λi:D. λj:num. "+
						"    COND(j < n(δ(s)), G(δ(s), i, j), B(i, j - n(δ(s))))"),
				a.TermAs[probes]("G(δ(0))")), "F")

			l, carries := a.Unpack(nat_arith.PrimRecursion.At(
				a.TermAs[Fun2[inputs, Nat, inputs]](
					"λr:(num → D → (num → num) → num). λs:num. λm:num. "+
						"    COND(m ∈ N(suc(s)), "+
						"        COND(m ∈ N(s), "+
						"            probe_limit_carry(E(s), λi:D. λv:num. v, r(m)), "+
						"            probe_limit_carry(C(δ(s)), λi:D. λv:num. E(s, i).arity + v, r(m))), "+
						"        r(m))"),
				u), "l")

			a.Take(E)
			a.Take(l)
			a.Take(N)
			a.Take(t)
			a.Take(F)
			a.Take(k)
			a.Show(
				"The six recurrences and four prescribed initial values hold",
				By(products, supports, lengths, termRows, probeRows, carries))
		}),
})}
