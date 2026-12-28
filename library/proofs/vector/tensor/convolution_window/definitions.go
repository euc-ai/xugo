// definitions.go — the chapter's definitional layer: the context of fresh
// variables over a field, and the fresh inputs with their queries from the
// origin on several lines.

package convolution_window

import (
	"github.com/euc-ai/xugo/library/registry"
)

// FreshContextDef — the context of m fresh variables over the field K: the
// variable i has the alphabet Q(i) and the sector S(i), and its only tap is
// the leg i at the origin.
var FreshContextDef = freshContextDefThm{family.Define(registry.DefEntry{
	Name:  "FreshContextDef",
	Key:   "prop_2ce04802dcb8cebc",
	Const: "fresh_context",
	Type:  "field_ops(A) → num → (num → set(num)) → (num → prod(real, real)) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀m:num. ∀Q:(num → set(num)). ∀S:(num → prod(real, real)). " +
			"    fresh_context(K, m, Q, S) = " +
			"    cone_context_of(m, " +
			"        Q, " +
			"        S, " +
			"        m, " +
			"        λj:num. λk:num. &0, " +
			"        λx:(num → num). " +
			"            site_word(field_ring(K), " +
			"                λj:num. COND(j < m, {number_label(a) | a | a ∈ Q(j)}, {λk:num. 0}), " +
			"                λj:num. COND(j < m, number_label(x(j)), λk:num. 0)))",
	},
	Reading: "It is the body of the test with these variables and their taps at " +
		"zero. The variables are independent, and each is tapped at zero and nowhere else.",
})}

// FreshQueriesDef — m fresh inputs in the group X, the input a on the sector
// I(a), with the power queries of s lines from the origin: after the tap of
// each input at the origin, the query of the input a on the line j, with the
// multiplier u(a, j), from the origin to the depth t(j), the queries of one
// input in a row.
var FreshQueriesDef = freshQueriesDefThm{family.Define(registry.DefEntry{
	Name:  "FreshQueriesDef",
	Key:   "prop_ec8eebe033575bf9",
	Const: "fresh_queries",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"(num → prod(real, real)) → " +
		"(num → A) → " +
		"(num → num → A) → " +
		"A → " +
		"(num → real) → " +
		"num → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:(num → prod(real, real)). " +
			"∀τ:(num → A). " +
			"∀u:(num → num → A). " +
			"∀η:A. " +
			"∀t:(num → real). " +
			"∀m s:num. " +
			"    fresh_queries(K, X, I, τ, u, η, t, m, s) = " +
			"    probe_list_attach(K, " +
			"        fresh_context(K, m, λa:num. X.carrier, I), " +
			"        λq:num. " +
			"            power_query(K, " +
			"                X, " +
			"                I(div(q, s)), " +
			"                τ, " +
			"                u(div(q, s), rem(q, s)), " +
			"                η, " +
			"                depth_site(&0), " +
			"                depth_site(t(rem(q, s)))), " +
			"        λq:num. λx:(num → num). x(div(q, s)), " +
			"        m * s)",
	},
	Deps: []registry.EntryLike{FreshContextDef},
	Reading: "The context has the m variables of the inputs and no other. Its legs are the " +
		"m taps and, for the input a and the line j, the three legs m + 3 · (a · s + j) and the " +
		"next two: the tap of the input at the origin, its power index at the depth t(j) and its " +
		"coefficient index at the origin. All the queries use the lifts τ and the modulus η.",
})}
