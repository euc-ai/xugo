package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/registry"
)

// EntryField — a power query entry lies in the field once its
// multiplier, modulus and symbol do: the entry is a binomial coefficient
// times three powers of these scalars, or zero.
var EntryField = entryFieldThm{family.Add(registry.ProofEntry{
	Name: "EntryField",
	Key:  "prop_4477c371f74d68eb",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀u η c:rational_function(complex). " +
			"∀p q:num.",
		Hypotheses: []string{"field_on(K)", "u ∈ K.carrier", "η ∈ K.carrier", "c ∈ K.carrier"},
		Conclusion: "power_query_entry(K, u, η, c, p, q) ∈ K.carrier",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		u, η, c *Expr[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]],
		p, q *Expr[Nat],
		fieldOn, multiplier, modulusIn, lifted Fact,
	) {
		a.Do(Simp(Fwd(power_query.PowerQueryEntryDef)))
		binomial := a.Have(
			"Map the binomial coefficient into the field",
			"integer_map(field_ring(K), int_of_num(binomial(p, q))) ∈ K.carrier",
			By(
				At(
					characteristic_zero.IntegerMapInCarrier.Read(field.RingOn.Read(fieldOn)),
					a.Term("int_of_num(binomial(p, q))"))))
		scale := a.Have(
			"The multiplier contributes a scalar power",
			"monoid_pow(K.mul, K.one, u, p) ∈ K.carrier",
			By(
				multiplier,
				At(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))), u, p)))
		symbol := a.Have(
			"The symbol contributes a scalar power",
			"monoid_pow(K.mul, K.one, c, p - q) ∈ K.carrier",
			By(
				lifted,
				At(
					comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))),
					c,
					a.Term("p - q"))))
		modulus := a.Have(
			"The modulus contributes a scalar power",
			"monoid_pow(K.mul, K.one, η, q) ∈ K.carrier",
			By(
				modulusIn,
				At(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(fieldOn))), η, q)))
		first := a.Have(
			"Multiply the binomial coefficient by the multiplier power",
			"K.mul(integer_map(field_ring(K), int_of_num(binomial(p, q))), monoid_pow(K.mul, K.one, u, p)) ∈ "+
				"K.carrier",
			By(
				binomial,
				scale,
				At(
					comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
					a.Term("integer_map(field_ring(K), int_of_num(binomial(p, q)))"),
					a.Term("monoid_pow(K.mul, K.one, u, p)"))))
		second := a.Have(
			"Include the symbol power",
			"K.mul(K.mul(integer_map(field_ring(K), int_of_num(binomial(p, q))), "+
				"        monoid_pow(K.mul, K.one, u, p)), "+
				"    monoid_pow(K.mul, K.one, c, p - q)) ∈ "+
				"K.carrier",
			By(
				first,
				symbol,
				At(
					comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
					a.Term(
						"K.mul(integer_map(field_ring(K), int_of_num(binomial(p, q))), monoid_pow(K.mul, K.one, u, p))"),
					a.Term("monoid_pow(K.mul, K.one, c, p - q)"))))
		product := a.Have(
			"Include the modulus power",
			"K.mul(K.mul(K.mul(integer_map(field_ring(K), int_of_num(binomial(p, q))), "+
				"            monoid_pow(K.mul, K.one, u, p)), "+
				"        monoid_pow(K.mul, K.one, c, p - q)), "+
				"    monoid_pow(K.mul, K.one, η, q)) ∈ "+
				"K.carrier",
			By(
				second,
				modulus,
				At(
					comm_ring.MulIn.Read(field.RingOn.Read(fieldOn)),
					a.Term(
						"K.mul(K.mul(integer_map(field_ring(K), int_of_num(binomial(p, q))), "+
							"        monoid_pow(K.mul, K.one, u, p)), "+
							"    monoid_pow(K.mul, K.one, c, p - q))"),
					a.Term("monoid_pow(K.mul, K.one, η, q)"))))
		zero := a.Have(
			"A vanishing entry is also a scalar",
			"K.zero ∈ K.carrier",
			By(comm_ring.ZeroIn.Read(field.RingOn.Read(fieldOn))))
		a.Do(By(zero, product))
	}),
})}
