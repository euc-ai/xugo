package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
)

// slabTrim is what TrimCopies gives at one slab of the batch: the conjuncts of «trimmed».
type slabTrim struct {
	// room: the copies fit the width.
	room Fact
	// over: each copy lies over a record and weighs at most 1.
	over Fact
	// weights: the weights of the copies over a record add up to its weight.
	weights Fact
	// plain: the label is 0 over a record with four distinct sockets.
	plain Fact
	// distinct: every copy carries four distinct sockets.
	distinct Fact
	// knit: the copies form a knit.
	knit Fact
	// oneToOne: their sockets are coded one-to-one beside their reverses.
	oneToOne Fact
	// coded: the codes lie below 2^W.
	coded Fact
}

// slabCopies reads what TrimCopies gives at a slab of the batch, which slabIn puts there.
func slabCopies(p *Argument, slabIn, copiesAt Fact) slabTrim {
	clauses := p.Conjuncts(
		GroupPremises(slabIn, copiesAt),
		"the copies fit the width",
		"each copy lies over a record and weighs at most 1",
		"the weights of the copies over a record add up to its weight",
		"the label is 0 over a record with four distinct sockets",
		"every copy carries four distinct sockets",
		"the copies form a knit",
		"their sockets are coded one-to-one beside their reverses",
		"below 2^W")
	return slabTrim{
		room:     clauses[0],
		over:     clauses[1],
		weights:  clauses[2],
		plain:    clauses[3],
		distinct: clauses[4],
		knit:     clauses[5],
		oneToOne: clauses[6],
		coded:    clauses[7],
	}
}

// lastQuota states the quota of the last round, N·B(z)·B(1): no round is left to divide it.
func lastQuota(p *Argument, T *Expr[Nat]) Fact {
	return p.Have(
		"at the last round the quota is N·B(z)·B(1)",
		"«quota»(α, T, N, z, T) = N * diag_budget(T, z) * diag_budget(T, 1)",
		ByArith(nat_monus.SubRefl.At(T), nat_arith.NatPow))
}
