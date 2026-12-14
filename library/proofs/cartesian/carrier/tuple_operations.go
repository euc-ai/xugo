// tuple_operations.go — the operations on chains: prepend, tail, the
// one-tuple, append at the end, the entrywise map, and deleting an entry.
//
// A chain of length n is a tuple of dimension n, a function num → A that
// is junk from n on. Its operations are the corpus's prepend
// `family_cons(x, t)`, the tail `tuple_drop(1, t)`, the prefix
// `tuple_take(k, t)`, and the constants definitions.go adds:
// `tuple_single(x)`, `tuple_snoc(n, t, x)`, `tuple_map(n, f, t)` and
// `tuple_delete(i, t)`. Prepend, tail, append and delete read no length
// and keep whatever a tuple holds past its range; the map takes the
// length, since f need not send junk to junk.
//
// Four parts, marked by banners:
//
// - Prepend and tail
// - The entrywise map
// - Prefixes and appending
// - Deleting an entry

package carrier

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// ---------------------------------------------------------------------------
// Prepend and tail
// ---------------------------------------------------------------------------

// PrependEntries — a prepended tuple reads x at 0 and the old tuple one
// place back after it; the two cases are family_cons's recursion clauses.
var PrependEntries = prependEntriesThm{family.Add(registry.ProofEntry{
	Name: "PrependEntries",
	Key:  "prop_3012112c1dc311de",
	Build: family.Theorem(
		"∀x:A. ∀t:(num → A). ∀j:num. family_cons(x, t, j) = COND(j = 0, x, t(j - 1))",
		func(a *Argument, x *Expr[A], t *Arrow[Nat, A]) {
			a.Induct("j")
			a.Base(
				"at 0 the prepend reads x",
				By(datatype_universe.FamilyCons))
			a.Step(
				"at a successor it reads t one place back",
				ByArith(datatype_universe.FamilyCons))
		}),
})}

// TailOfPrepend — the tail of a prepended tuple is the tuple.
var TailOfPrepend = tailOfPrependThm{family.Add(registry.ProofEntry{
	Name: "TailOfPrepend",
	Key:  "prop_a41c5e6227d23960",
	Build: family.Theorem(
		"∀x:A. ∀t:(num → A). tuple_drop(1, family_cons(x, t)) = t",
		func(a *Argument, x *Expr[A], t *Arrow[Nat, A]) {
			a.Show(
				"entry j of the tail is entry j + 1 of the prepend, which is t(j)",
				Funext(),
				Simp(Fwd(TupleDropDef), Fwd(PrependEntries)),
				ByArith())
		}),
})}

// PrependHeadTail — a tuple is its first entry prepended to its tail.
var PrependHeadTail = prependHeadTailThm{family.Add(registry.ProofEntry{
	Name: "PrependHeadTail",
	Key:  "prop_bec5a4d95aaa95dc",
	Build: family.Theorem(
		"∀t:(num → A). family_cons(t(0), tuple_drop(1, t)) = t",
		func(a *Argument, t *Arrow[Nat, A]) {
			a.Show(
				"entry 0 is t(0) and a later entry j is t((j − 1) + 1)",
				Funext(),
				StripQuant(),
				Simp(Fwd(PrependEntries), Fwd(TupleDropDef)),
				CondRewrite(),
				ByArith())
		}),
})}

// SingleIsPrepend — the one-tuple is its entry prepended to the empty
// chain, the tuple that is junk everywhere.
var SingleIsPrepend = singleIsPrependThm{family.Add(registry.ProofEntry{
	Name: "SingleIsPrepend",
	Key:  "prop_6833f0c30b8e2ede",
	Build: family.Theorem(
		"∀x:A. tuple_single(x) = family_cons(x, λj:num. junk)",
		func(a *Argument, x *Expr[A]) {
			a.Show(
				"both read x at 0 and junk after it",
				Funext(),
				Simp(Fwd(TupleSingleDef), Fwd(PrependEntries)),
				ByArith())
		}),
})}

// PrependClosed — prepending an entry to a chain of length n gives a
// chain of length n + 1.
var PrependClosed = prependClosedThm{family.Add(registry.ProofEntry{
	Name: "PrependClosed",
	Key:  "prop_479f597cf9a00fec",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀x:A. ∀t:(num → A).",
		Hypotheses: []string{"tuple(n, t)"},
		Conclusion: "tuple(n + 1, family_cons(x, t))",
	}, func(a *Argument, n *Expr[Nat], x *Expr[A], t *Arrow[Nat, A], chain Fact) {
		pastRange := a.Unfolded(chain, TupleDef)
		a.Show(
			"past n + 1 the prepend reads t past n, which is junk",
			Simp(Fwd(TupleDef), Fwd(PrependEntries)),
			ByArith(pastRange))
	}),
})}

// ---------------------------------------------------------------------------
// The entrywise map
// ---------------------------------------------------------------------------

// MapClosed — the entrywise image of a tuple under f, taken at length n,
// is a chain of length n.
var MapClosed = mapClosedThm{family.Add(registry.ProofEntry{
	Name: "MapClosed",
	Key:  "prop_931db2387fb99a9e",
	Build: family.Theorem(
		"∀n:num. ∀f:(A → B). ∀t:(num → A). tuple(n, tuple_map(n, f, t))",
		func(a *Argument, n *Expr[Nat], f *Arrow[A, B], t *Arrow[Nat, A]) {
			a.Show(
				"past n the map reads junk by its definition",
				Simp(Fwd(TupleDef), Fwd(TupleMapDef)),
				ByArith())
		}),
})}

// MapPrepend — mapping a prepended tuple prepends the image of the entry
// to the image of the tuple.
var MapPrepend = mapPrependThm{family.Add(registry.ProofEntry{
	Name: "MapPrepend",
	Key:  "prop_d154e8f7ccd51e49",
	Build: family.Theorem(
		"∀n:num. ∀f:(A → B). ∀x:A. ∀t:(num → A). "+
			"    tuple_map(n + 1, f, family_cons(x, t)) = family_cons(f(x), tuple_map(n, f, t))",
		func(a *Argument, n *Expr[Nat], f *Arrow[A, B], x *Expr[A], t *Arrow[Nat, A]) {
			a.Show(
				"both read f(x) at 0 and f(t(j − 1)) below n + 1 after it",
				Funext(),
				StripQuant(),
				Simp(Fwd(TupleMapDef), Fwd(PrependEntries)),
				CondRewrite(),
				ByArith())
		}),
})}

// EntrywisePrepend — applying f to every entry of a list with x put in
// front is putting f(x) in front of the entrywise image of the list: at 0
// both read f(x), and past 0 both read f at the list one place back.
var EntrywisePrepend = entrywisePrependThm{family.Add(registry.ProofEntry{
	Name: "EntrywisePrepend",
	Key:  "prop_3c026a799f650083",
	Build: family.Theorem("∀f:(A → B). ∀x:A. ∀t:(num → A). "+
		"    (λj:num. f(family_cons(x, t, j))) = family_cons(f(x), λj:num. f(t(j)))",
		func(a *Argument, f *Arrow[A, B], x *Expr[A], t *Arrow[Nat, A]) {
			a.Show(
				"at 0 both read f(x), and past 0 both read f at the list one place back",
				Funext(),
				Simp(Fwd(PrependEntries)),
				CondRewrite(),
				Basic())
		}),
})}

// MapTail — the map commutes with the tail: the tail of the image at
// length n + 1 is the image of the tail at length n.
var MapTail = mapTailThm{family.Add(registry.ProofEntry{
	Name: "MapTail",
	Key:  "prop_700a348d6d70bda5",
	Build: family.Theorem(
		"∀n:num. ∀f:(A → B). ∀t:(num → A). "+
			"    tuple_map(n, f, tuple_drop(1, t)) = tuple_drop(1, tuple_map(n + 1, f, t))",
		func(a *Argument, n *Expr[Nat], f *Arrow[A, B], t *Arrow[Nat, A]) {
			a.Show(
				"both read f(t(j + 1)) exactly when j < n",
				Funext(),
				Simp(Fwd(TupleMapDef), Fwd(TupleDropDef)),
				ByArith())
		}),
})}

// MapSingle — the image of a one-tuple is the one-tuple of the image.
var MapSingle = mapSingleThm{family.Add(registry.ProofEntry{
	Name: "MapSingle",
	Key:  "prop_aa604611452555f2",
	Build: family.Theorem(
		"∀f:(A → B). ∀x:A. tuple_map(1, f, tuple_single(x)) = tuple_single(f(x))",
		func(a *Argument, f *Arrow[A, B], x *Expr[A]) {
			a.Show(
				"only position 0 lies below 1, and there both read f(x)",
				Funext(),
				StripQuant(),
				Simp(Fwd(TupleMapDef), Fwd(TupleSingleDef)),
				CondRewrite(),
				ByArith())
		}),
})}

// MapSnoc — the image of a tuple with x appended at n is the image of
// the tuple with f(x) appended at n.
var MapSnoc = mapSnocThm{family.Add(registry.ProofEntry{
	Name: "MapSnoc",
	Key:  "prop_4306be54f4b1afcd",
	Build: family.Theorem(
		"∀n:num. ∀f:(A → B). ∀t:(num → A). ∀x:A. "+
			"    tuple_map(n + 1, f, tuple_snoc(n, t, x)) = tuple_snoc(n, tuple_map(n, f, t), f(x))",
		func(a *Argument, n *Expr[Nat], f *Arrow[A, B], t *Arrow[Nat, A], x *Expr[A]) {
			a.Show(
				"both read f(t(j)) below n, f(x) at n and junk past it",
				Funext(),
				StripQuant(),
				Simp(Fwd(TupleMapDef), Fwd(TupleSnocDef)),
				CondRewrite(),
				ByArith())
		}),
})}

// MapCompose — mapping by f and then by g is mapping by g ∘ f.
var MapCompose = mapComposeThm{family.Add(registry.ProofEntry{
	Name: "MapCompose",
	Key:  "prop_c3af233bb98fc764",
	Build: family.Theorem(
		"∀n:num. ∀f:(A → B). ∀g:(B → C). ∀t:(num → A). "+
			"    tuple_map(n, g, tuple_map(n, f, t)) = tuple_map(n, g ∘ f, t)",
		func(a *Argument, n *Expr[Nat], f *Arrow[A, B], g *Arrow[B, C], t *Arrow[Nat, A]) {
			a.Show(
				"below n both read g(f(t(j))), and junk past it",
				Funext(),
				StripQuant(),
				Simp(Fwd(TupleMapDef), Fwd(functions.ComposeApply)),
				CondRewrite(),
				Basic())
		}),
})}

// MapTake — the map commutes with prefixes: the first k entries of the
// image at length n ≥ k are the image at length k.
var MapTake = mapTakeThm{family.Add(registry.ProofEntry{
	Name: "MapTake",
	Key:  "prop_6a5e64f49277e3a3",
	Build: family.Theorem(Statement{
		Binders:    "∀k n:num. ∀f:(A → B). ∀t:(num → A).",
		Hypotheses: []string{"k ≤ n"},
		Conclusion: "tuple_take(k, tuple_map(n, f, t)) = tuple_map(k, f, t)",
	}, func(a *Argument, k, n *Expr[Nat], f *Arrow[A, B], t *Arrow[Nat, A], bound Fact) {
		a.Show(
			"below k, which lies below n, both read f(t(j))",
			Funext(),
			StripQuant(),
			Simp(Fwd(TupleTakeDef), Fwd(TupleMapDef)),
			CondRewrite(),
			ByArith(bound))
	}),
})}

// ---------------------------------------------------------------------------
// Prefixes and appending
// ---------------------------------------------------------------------------

// TakePrepend — the prefix of length n + 1 of a prepended tuple is the
// entry prepended to the prefix of length n.
var TakePrepend = takePrependThm{family.Add(registry.ProofEntry{
	Name: "TakePrepend",
	Key:  "prop_49e138fcdc520a0b",
	Build: family.Theorem(
		"∀n:num. ∀x:A. ∀t:(num → A). "+
			"    tuple_take(n + 1, family_cons(x, t)) = family_cons(x, tuple_take(n, t))",
		func(a *Argument, n *Expr[Nat], x *Expr[A], t *Arrow[Nat, A]) {
			a.Show(
				"both read x at 0 and t(j − 1) below n + 1 after it",
				Funext(),
				StripQuant(),
				Simp(Fwd(TupleTakeDef), Fwd(PrependEntries)),
				CondRewrite(),
				ByArith())
		}),
})}

// SnocClosed — appending an entry to a chain of length n gives a chain
// of length n + 1.
var SnocClosed = snocClosedThm{family.Add(registry.ProofEntry{
	Name: "SnocClosed",
	Key:  "prop_f9767168cdbec289",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀t:(num → A). ∀x:A.",
		Hypotheses: []string{"tuple(n, t)"},
		Conclusion: "tuple(n + 1, tuple_snoc(n, t, x))",
	}, func(a *Argument, n *Expr[Nat], t *Arrow[Nat, A], x *Expr[A], chain Fact) {
		pastRange := a.Unfolded(chain, TupleDef)
		a.Show(
			"past n + 1 the appended tuple reads t past n, which is junk",
			Simp(Fwd(TupleDef), Fwd(TupleSnocDef)),
			ByArith(pastRange))
	}),
})}

// TakeSnoc — appending at n leaves every prefix of length k ≤ n as it
// was.
var TakeSnoc = takeSnocThm{family.Add(registry.ProofEntry{
	Name: "TakeSnoc",
	Key:  "prop_f235f815ad3d65be",
	Build: family.Theorem(Statement{
		Binders:    "∀k n:num. ∀t:(num → A). ∀x:A.",
		Hypotheses: []string{"k ≤ n"},
		Conclusion: "tuple_take(k, tuple_snoc(n, t, x)) = tuple_take(k, t)",
	}, func(a *Argument, k, n *Expr[Nat], t *Arrow[Nat, A], x *Expr[A], bound Fact) {
		a.Show(
			"a position below k is not n",
			Funext(),
			StripQuant(),
			Simp(Fwd(TupleTakeDef), Fwd(TupleSnocDef)),
			CondRewrite(),
			ByArith(bound))
	}),
})}

// SnocDecomposition — a chain of length n + 1 is its first n entries
// with its last entry appended.
var SnocDecomposition = snocDecompositionThm{family.Add(registry.ProofEntry{
	Name: "SnocDecomposition",
	Key:  "prop_13054c546232aca6",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀t:(num → A).",
		Hypotheses: []string{"tuple(n + 1, t)"},
		Conclusion: "tuple_snoc(n, tuple_take(n, t), t(n)) = t",
	}, func(a *Argument, n *Expr[Nat], t *Arrow[Nat, A], chain Fact) {
		pastRange := a.Unfolded(chain, TupleDef)
		a.Show(
			"the two functions agree at every position",
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"below n and at n both read t, and past n both are junk",
					Simp(Fwd(TupleSnocDef), Fwd(TupleTakeDef)),
					CondRewrite(),
					ByArith(pastRange.At(j)))
			}))
	}),
})}

// ---------------------------------------------------------------------------
// Deleting an entry
// ---------------------------------------------------------------------------

// DeleteIndexBound — a retained coordinate of a face of degree p
// reads a coordinate of the original tuple of degree p + 1.
var DeleteIndexBound = deleteIndexBoundThm{family.Add(registry.ProofEntry{
	Name: "DeleteIndexBound",
	Key:  "prop_cc4c05b930452d4",
	Build: family.Theorem(Statement{
		Binders:    "∀p i j:num.",
		Hypotheses: []string{"j ≤ p"},
		Conclusion: "COND(j < i, j, j + 1) ≤ p + 1",
	}, func(a *Argument, p, i, j *Expr[Nat], bounded Fact) {
		a.Cases(a.TermAs[Bool]("j < i"))
		a.When(
			"before the deletion the index stays put",
			func(b *Argument, before Fact) {
				b.Show(
					"the original bound suffices",
					ByArith(bounded, before))
			})
		a.Otherwise(
			"the remaining indices shift once",
			func(b *Argument, after Fact) {
				b.Show(
					"increase the index and its bound together",
					ByArith(bounded, after))
			})
	}),
})}

// DeleteClosed — deleting an entry at a position i ≤ n of a chain of
// length n + 1 gives a chain of length n.
var DeleteClosed = deleteClosedThm{family.Add(registry.ProofEntry{
	Name: "DeleteClosed",
	Key:  "prop_ffb0fbd289b014e4",
	Build: family.Theorem(Statement{
		Binders:    "∀n i:num. ∀t:(num → A).",
		Hypotheses: []string{"tuple(n + 1, t)", "i ≤ n"},
		Conclusion: "tuple(n, tuple_delete(i, t))",
	}, func(a *Argument, n, i *Expr[Nat], t *Arrow[Nat, A], chain, bound Fact) {
		pastRange := a.Unfolded(chain, TupleDef)
		a.Show(
			"past n, which is past i, the deleted tuple reads t past n + 1, which is junk",
			Simp(Fwd(TupleDef), Fwd(TupleDeleteDef)),
			ByArith(pastRange, bound))
	}),
})}

// DeleteFirstOfPrepend — deleting the first entry of a prepended tuple
// gives the tuple.
var DeleteFirstOfPrepend = deleteFirstOfPrependThm{family.Add(registry.ProofEntry{
	Name: "DeleteFirstOfPrepend",
	Key:  "prop_4b55406d81c7c2f9",
	Build: family.Theorem(
		"∀x:A. ∀t:(num → A). tuple_delete(0, family_cons(x, t)) = t",
		func(a *Argument, x *Expr[A], t *Arrow[Nat, A]) {
			a.Show(
				"entry j of the deleted tuple is entry j + 1 of the prepend, which is t(j)",
				Funext(),
				StripQuant(),
				Simp(Fwd(TupleDeleteDef), Fwd(PrependEntries)),
				CondRewrite(),
				ByArith())
		}),
})}

// DeleteAfterPrepend — deleting the entry at i + 1 of a prepended tuple
// is prepending to the tuple with its entry at i deleted.
var DeleteAfterPrepend = deleteAfterPrependThm{family.Add(registry.ProofEntry{
	Name: "DeleteAfterPrepend",
	Key:  "prop_a51f235358c0b92a",
	Build: family.Theorem(
		"∀i:num. ∀x:A. ∀t:(num → A). "+
			"    tuple_delete(i + 1, family_cons(x, t)) = family_cons(x, tuple_delete(i, t))",
		func(a *Argument, i *Expr[Nat], x *Expr[A], t *Arrow[Nat, A]) {
			a.Show(
				"both read x at 0 and, after it, t at the shifted position one place back",
				Funext(),
				StripQuant(),
				Simp(Fwd(TupleDeleteDef), Fwd(PrependEntries)),
				CondRewrite(),
				ByArith())
		}),
})}

// DeleteTwice — the face identity: deleting the entry at j + 1 and then
// the one at i ≤ j is deleting the one at i and then the one at j.
var DeleteTwice = deleteTwiceThm{family.Add(registry.ProofEntry{
	Name: "DeleteTwice",
	Key:  "prop_a2d62121a739a45b",
	Build: family.Theorem(Statement{
		Binders:    "∀i j:num. ∀t:(num → A).",
		Hypotheses: []string{"i ≤ j"},
		Conclusion: "tuple_delete(i, tuple_delete(j + 1, t)) = tuple_delete(j, tuple_delete(i, t))",
	}, func(a *Argument, i, j *Expr[Nat], t *Arrow[Nat, A], order Fact) {
		a.Show(
			"below i both read t(m), from i to j both read t(m + 1), and from j on both read t(m + 2)",
			Funext(),
			StripQuant(),
			Simp(Fwd(TupleDeleteDef)),
			CondRewrite(),
			ByArith(order))
	}),
})}

// MapDelete — the map commutes with deletion: the image at length n of a
// tuple with its entry at i ≤ n deleted is the image at length n + 1 with
// that entry deleted.
var MapDelete = mapDeleteThm{family.Add(registry.ProofEntry{
	Name: "MapDelete",
	Key:  "prop_281975ad2b021ae4",
	Build: family.Theorem(Statement{
		Binders:    "∀n i:num. ∀f:(A → B). ∀t:(num → A).",
		Hypotheses: []string{"i ≤ n"},
		Conclusion: "tuple_map(n, f, tuple_delete(i, t)) = tuple_delete(i, tuple_map(n + 1, f, t))",
	}, func(a *Argument, n, i *Expr[Nat], f *Arrow[A, B], t *Arrow[Nat, A], bound Fact) {
		a.Show(
			"a position below n reads f at the shifted position, which lies below n + 1",
			Funext(),
			StripQuant(),
			Simp(Fwd(TupleMapDef), Fwd(TupleDeleteDef)),
			CondRewrite(),
			ByArith(bound))
	}),
})}

// TakeDelete — deleting the entry at i ≤ j of the prefix of length j + 1
// is the prefix of length j of the tuple with that entry deleted.
var TakeDelete = takeDeleteThm{family.Add(registry.ProofEntry{
	Name: "TakeDelete",
	Key:  "prop_d5f4a9ccf8601431",
	Build: family.Theorem(Statement{
		Binders:    "∀i j:num. ∀t:(num → A).",
		Hypotheses: []string{"i ≤ j"},
		Conclusion: "tuple_delete(i, tuple_take(j + 1, t)) = tuple_take(j, tuple_delete(i, t))",
	}, func(a *Argument, i, j *Expr[Nat], t *Arrow[Nat, A], order Fact) {
		a.Show(
			"a position m reads t at the shifted position, which lies below j + 1 exactly when m < j",
			Funext(),
			StripQuant(),
			Simp(Fwd(TupleDeleteDef), Fwd(TupleTakeDef)),
			CondRewrite(),
			ByArith(order))
	}),
})}

// TakeBeforeDelete — deleting the entry at i leaves every prefix of
// length j ≤ i as it was.
var TakeBeforeDelete = takeBeforeDeleteThm{family.Add(registry.ProofEntry{
	Name: "TakeBeforeDelete",
	Key:  "prop_59b2cfb43c939d3a",
	Build: family.Theorem(Statement{
		Binders:    "∀i j:num. ∀t:(num → A).",
		Hypotheses: []string{"j ≤ i"},
		Conclusion: "tuple_take(j, tuple_delete(i, t)) = tuple_take(j, t)",
	}, func(a *Argument, i, j *Expr[Nat], t *Arrow[Nat, A], order Fact) {
		a.Show(
			"a position below j lies below i, where deletion moves nothing",
			Funext(),
			StripQuant(),
			Simp(Fwd(TupleTakeDef), Fwd(TupleDeleteDef)),
			CondRewrite(),
			ByArith(order))
	}),
})}

// EntrywiseDelete — deleting an entry of the entrywise image of a list is
// the entrywise image of the list with that entry deleted: both read the
// list at the same index.
var EntrywiseDelete = entrywiseDeleteThm{family.Add(registry.ProofEntry{
	Name: "EntrywiseDelete",
	Key:  "prop_bf222d0bc8201f53",
	Build: family.Theorem("∀f:(A → B). ∀i:num. ∀t:(num → A). "+
		"    tuple_delete(i, λj:num. f(t(j))) = (λj:num. f(tuple_delete(i, t, j)))",
		func(a *Argument, f *Arrow[A, B], i *Expr[Nat], t *Arrow[Nat, A]) {
			a.Show(
				"both read the list at j below i and at j + 1 from i on",
				Unfold(TupleDeleteDef))
		}),
})}
