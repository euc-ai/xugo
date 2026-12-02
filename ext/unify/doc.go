// Package unify is higher-order unification of terms: pattern
// unification where it decides the problem, Huet's algorithm for the
// rest, and type unification carried along.
//
// Unify unifies two terms and their types together, and UnifyTerms the
// terms alone. TermMatch is the one-sided problem: a pattern, whose
// named variables may be instantiated, against a closed target.
//
// The pattern fragment includes its base case, a bare meta-variable
// against any term — the shape a first-order rewrite rule's variables
// take here (a projection law `re(complex(a, b)) = a` against
// `re(complex(X, Y))`): such a pair commits `M ↦ t` directly and never
// enters imitation. Terms are β-η normalized as the search runs,
// substitution avoids capture, and an occurs check refuses a circular
// binding.
//
// The search has two bounds of its own. The term bound to a variable of
// the two terms may not outgrow them (substsTooDeep). And no pair the
// search makes may have a side past pairSizeLimit: a binding that
// applies its argument copies what it is applied to, so bindings that
// each stay small can multiply a pair at every level of the search, and
// the branch whose pair passes the limit ends there with no unifier.
//
// The branches of the search tree are explored in one fixed order, on
// the caller's goroutine. Where the caller's context carries no deadline
// the search runs under a work budget (DefaultUnifyBudget), so Unify is
// a function of its two terms: the same result on any machine, which is
// what the replay of a recorded lemma step rests on. A caller that sets
// a deadline runs the same search, cut by its clock at the next poll.
package unify
