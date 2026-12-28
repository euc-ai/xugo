package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

// roundParts reads the round test that passes at v, its antecedent stated by
// member, as its ten conditions.
func roundParts(a *Argument, passes Fact, v *Expr[Nat], member Fact) []Fact {
	return a.Conjuncts(
		a.Unfolded(GroupPremises(member, passes.At(v)), PortRoundTestDef),
		"the tree test",
		"field 5 adds the leaving ports along the tree",
		"field 6 is kept across the cluster",
		"at the root field 6 is field 5",
		"field 7 is kept across the cluster",
		"field 7 is the load",
		"field 8 is kept across the cluster",
		"every slot passes",
		"a candidate slot gives the merged key",
		"with no candidate slot the key stays")
}

// slotParts reads slot s of a round test read by roundParts, s < 1024 stated by
// below, as its twelve conditions.
func slotParts(a *Argument, round []Fact, s *Expr[Nat], below Fact) []Fact {
	return a.Conjuncts(
		GroupPremises(below, round[7].At(s)),
		"the slot key is kept across the cluster",
		"the count below the key is kept across the cluster",
		"the count at the key is kept across the cluster",
		"the slot's load is kept across the cluster",
		"the slot's merged key is kept across the cluster",
		"field 10 + 7s adds the leaving ports below the key along the tree",
		"at the root field 11 + 7s is field 10 + 7s",
		"field 12 + 7s adds the leaving ports at the key along the tree",
		"at the root field 13 + 7s is field 12 + 7s",
		"where darts leave, the slot's counts frame its rank",
		"where no dart leaves, the slot is empty",
		"a port to the slot key reads the load and merged key behind it")
}
