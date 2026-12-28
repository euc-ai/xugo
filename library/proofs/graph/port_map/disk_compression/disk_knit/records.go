package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// RecordCopies — every multiplicity m on a finite set of records R is the record count of a finite
// assembly: with R listed by the numbers below N = card(R), copy c of the record at place i is the
// vertex c·N + i, so a vertex returns the place of its record as its remainder mod N, and the
// copies of a record are as many as the numbers below its multiplicity.
var RecordCopies = recordCopiesThm{family.Add(registry.ProofEntry{
	Name: "RecordCopies",
	Key:  "prop_6dfd0f42a2d5b5c7",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). ∀m:(A → num).",
		Hypotheses: []string{
			"finite(R)",
		},
		Conclusion: "∃V:set(num). ∃f:(num → A). " +
			"    finite(V) ∧ image(f, V) ⊆ R ∧ (∀j:A. j ∈ R ⇒ card({v:num | v ∈ V ∧ f(v) = j}) = m(j))",
	},
		func(a *Argument, R *Expr[Set[A]], m *Arrow[A, Nat], finite Fact) {
			_, listing := a.ObtainAs[Fun[Nat, A]](
				"list R by the numbers below its size",
				"∃π:(num → A). "+
					"    (∀i:num. i < card(R) ⇒ π(i) ∈ R) ∧ "+
					"    (∀x:A. x ∈ R ⇒ ∃i:num. i < card(R) ∧ π(i) = x) ∧ "+
					"    injective_on({i:num | i < card(R)}, π)",
				By(finite, num_segment.FiniteEnumeration.At(R)))
			a.LetAs[Nat]("N", "card(R)")
			listed := a.Conjuncts(
				listing,
				"π runs in R",
				"it reaches every record",
				"and repeats none")
			V, copies := a.LetAs[Set[Nat]](
				"V", "{c * N + i | i:num, c:num | i ∈ {k:num | k < N} ∧ c ∈ {k:num | k < m(π(i))}}")
			a.Take(V)
			a.Take(a.TermAs[Fun[Nat, A]]("λv:num. π(rem(v, N))"))
			remainder := a.Have(
				"a copy returns its place as its remainder mod N",
				"∀i c:num. i < N ⇒ rem(c * N + i, N) = i",
				By(nat_div_mod.ModUniq))
			finiteV := a.Have(
				"finitely many places have finitely many copies",
				"finite(V)",
				By(
					copies,
					num_segment.FiniteBelowStrict,
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[Nat, Nat, Nat]]("λi c:num. c * N + i"),
						a.TermAs[Set[Nat]]("{k:num | k < N}"),
						a.TermAs[Fun[Nat, Set[Nat]]]("λi:num. {k:num | k < m(π(i))}"))))
			records := a.Have(
				"each copy carries a record of R",
				"image(λv:num. π(rem(v, N)), V) ⊆ R",
				BySets(remainder, listed[0], copies))
			counts := a.Have(
				"record j has m(j) copies",
				"∀j:A. j ∈ R ⇒ card({v:num | v ∈ V ∧ π(rem(v, N)) = j}) = m(j)",
				Derive(func(b *Argument) {
					j := b.FixAs[A]("j")
					inR := b.Assume()
					_, placed := b.ObtainAs[Nat](
						"j sits at a place i of the listing",
						"∃i:num. i < N ∧ π(i) = j",
						By(listed[1].At(j), inR))
					only := b.Have(
						"and at no other place",
						"∀k:num. k < N ∧ π(k) = j ⇒ k = i",
						By(listed[2], placed, functions.InjectiveOnDef))
					fibre := b.Have(
						"the copies of j are the numbers c·N + i for c < m(j)",
						"{v:num | v ∈ V ∧ π(rem(v, N)) = j} = image(λc:num. c * N + i, {k:num | k < m(j)})",
						BySets(remainder, only, copies, placed))
					apart := b.Have(
						"distinct copies are distinct numbers, N lying past i",
						"injective_on({k:num | k < m(j)}, λc:num. c * N + i)",
						Derive(func(c *Argument) {
							c.Do(Simp(Fwd(functions.InjectiveOnDef)))
							c.FixAs[Nat]("x")
							c.FixAs[Nat]("y")
							same := c.Assume()
							c.Show(
								"cancel the positive N",
								ByArith(placed, same))
						}))
					b.Show(
						"so j has as many copies as numbers below m(j)",
						By(
							fibre,
							apart,
							num_segment.FiniteBelowStrict,
							cardinality.CardImageInj.At(
								b.TermAs[Fun[Nat, Nat]]("λc:num. c * N + i"),
								b.TermAs[Set[Nat]]("{k:num | k < m(j)}")),
							num_segment.CardBelowStrict))
				}))
			a.Show(
				"V and the listing read at the remainder mod N present m",
				By(finiteV, records, counts))
		}),
})}

// RecordDartCount — in an assembly of records whose record j has m(j) copies, the darts whose
// record and port satisfy P number Σ_j m(j) times the ports of record j satisfying P: grouped by
// the record of their vertex, the darts of record j are its copies times its ports with P.
var RecordDartCount = recordDartCountThm{family.Add(registry.ProofEntry{
	Name: "RecordDartCount",
	Key:  "prop_510774e2f6c17937",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀R:set(A). ∀f:(num → A). ∀m:(A → num). ∀P:(A → num → bool).",
		Hypotheses: []string{
			"finite(V)",
			"image(f, V) ⊆ R",
			"∀j:A. j ∈ R ⇒ card({v:num | v ∈ V ∧ f(v) = j}) = m(j)",
		},
		Conclusion: "card({d:prod(num, num) | d ∈ port_darts(V) ∧ P(f(fst(d)), snd(d))}) = " +
			"Σ_{j∈R} m(j) * card({p:num | p < 4 ∧ P(j, p)})",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			R *Expr[Set[A]],
			f *Arrow[Nat, A],
			m *Arrow[A, Nat],
			P *Arrow2[A, Nat, Bool],
			finiteV, records, counts Fact,
		) {
			darts := a.TermAs[Set[Prod[Nat, Nat]]](
				"{d:prod(num, num) | d ∈ port_darts(V) ∧ P(f(fst(d)), snd(d))}")
			products := a.Have(
				"the darts of record j are its copies times its ports with P",
				"∀j:A. "+
					"    {x:prod(num, num) | "+
					"        x ∈ {d:prod(num, num) | d ∈ port_darts(V) ∧ P(f(fst(d)), snd(d))} ∧ f(fst(x)) = j} = "+
					"    set_cross({v:num | v ∈ V ∧ f(v) = j}, {p:num | p < 4 ∧ P(j, p)})",
				BySets(port_map.PortDartMember, set_product.InCrossProjections))
			sizes := a.Have(
				"so record j carries m(j) times its ports with P",
				Statement{
					Binders: "∀j:A.",
					Hypotheses: []string{
						"j ∈ R",
					},
					Conclusion: "has_size({x:prod(num, num) | " +
						"        x ∈ {d:prod(num, num) | d ∈ port_darts(V) ∧ P(f(fst(d)), snd(d))} ∧ f(fst(x)) = j}, " +
						"    m(j) * card({p:num | p < 4 ∧ P(j, p)}))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[A]("j")
					inR := b.Assume()
					copiesOf := b.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ f(v) = j}")
					portsOf := b.TermAs[Set[Nat]]("{p:num | p < 4 ∧ P(j, p)}")
					factors := b.Have(
						"both factors are finite",
						"finite({v:num | v ∈ V ∧ f(v) = j}) ∧ finite({p:num | p < 4 ∧ P(j, p)})",
						By(
							finiteV,
							finite_set.FiniteRestrict.At(V, b.TermAs[Fun[Nat, Bool]]("λv:num. f(v) = j")),
							num_segment.FiniteBelowStrict,
							finite_set.FiniteRestrict.At(
								b.TermAs[Set[Nat]]("{p:num | p < 4}"),
								b.TermAs[Fun[Nat, Bool]]("λp:num. P(j, p)"))))
					b.Show(
						"a product of finite sets has the product of their sizes",
						By(
							products.At(j),
							counts.At(j),
							inR,
							factors,
							cardinality.HasSizeDef,
							cardinality.CardProduct.At(copiesOf, portsOf),
							finite_set.FiniteProduct.At(copiesOf, portsOf)))
				}))
			finite := a.Have(
				"there are finitely many darts",
				"finite({d:prod(num, num) | d ∈ port_darts(V) ∧ P(f(fst(d)), snd(d))})",
				By(
					finiteV,
					port_map.PortDartsFinite,
					finite_set.FiniteRestrict.At(
						a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
						a.TermAs[Fun[Prod[Nat, Nat], Bool]]("λd:prod(num, num). P(f(fst(d)), snd(d))"))))
			grouped := a.Have(
				"each dart has one record, that of its vertex",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ {d:prod(num, num) | d ∈ port_darts(V) ∧ P(f(fst(d)), snd(d))}",
					},
					Conclusion: "∃!j:A. j ∈ R ∧ f(fst(d)) = j",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					counted := b.Assume()
					b.Take(b.TermAs[A]("f(fst(d))"))
					b.Show(
						"the record of its vertex lies in R, and no other record is that one",
						By(
							counted,
							records,
							port_map.PortDartMember.At(V, d),
							set_image.FunInImage.At(f, V, b.TermAs[Nat]("fst(d)")),
							set_basic.SubsetDef))
				}))
			a.Show(
				"count the darts record by record",
				By(
					finite,
					grouped,
					sizes,
					nat_sum.CardByFibres.At(
						darts,
						R,
						a.TermAs[Fun2[Prod[Nat, Nat], A, Bool]]("λd:prod(num, num). λj:A. f(fst(d)) = j"),
						a.TermAs[Fun[A, Nat]]("λj:A. m(j) * card({p:num | p < 4 ∧ P(j, p)})"))))
		}),
})}

// RecordVertexCount — in an assembly of records whose record j has m(j) copies, the vertices whose
// record satisfies Q number Σ m(j) over the records with Q: grouped by their record, the vertices of
// a record with Q are its copies.
var RecordVertexCount = recordVertexCountThm{family.Add(registry.ProofEntry{
	Name: "RecordVertexCount",
	Key:  "prop_490486aead41816f",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀R:set(A). ∀f:(num → A). ∀m:(A → num). ∀Q:(A → bool).",
		Hypotheses: []string{
			"finite(V)",
			"image(f, V) ⊆ R",
			"∀j:A. j ∈ R ⇒ card({v:num | v ∈ V ∧ f(v) = j}) = m(j)",
		},
		Conclusion: "card({v:num | v ∈ V ∧ Q(f(v))}) = Σ_{j∈{i:A | i ∈ R ∧ Q(i)}} m(j)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			R *Expr[Set[A]],
			f *Arrow[Nat, A],
			m *Arrow[A, Nat],
			Q *Arrow[A, Bool],
			finiteV, records, counts Fact,
		) {
			sizes := a.Have(
				"the vertices of a record j with Q are its m(j) copies",
				Statement{
					Binders: "∀j:A.",
					Hypotheses: []string{
						"j ∈ {i:A | i ∈ R ∧ Q(i)}",
					},
					Conclusion: "has_size({x:num | x ∈ {v:num | v ∈ V ∧ Q(f(v))} ∧ f(x) = j}, m(j))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[A]("j")
					withQ := b.Assume()
					fibre := b.Have(
						"they are the copies of j",
						"{x:num | x ∈ {v:num | v ∈ V ∧ Q(f(v))} ∧ f(x) = j} = {v:num | v ∈ V ∧ f(v) = j}",
						BySets(withQ))
					b.Show(
						"of which there are m(j)",
						By(
							finiteV,
							counts.At(j),
							fibre,
							withQ,
							cardinality.HasSizeDef,
							finite_set.FiniteRestrict.At(V, b.TermAs[Fun[Nat, Bool]]("λv:num. f(v) = j"))))
				}))
			grouped := a.Have(
				"each vertex has one record, its own",
				"∀v:num. v ∈ {v:num | v ∈ V ∧ Q(f(v))} ⇒ ∃!j:A. j ∈ {i:A | i ∈ R ∧ Q(i)} ∧ f(v) = j",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					counted := b.Assume()
					b.Take(b.TermAs[A]("f(v)"))
					b.Show(
						"f(v) is a record with Q, and no other record is that one",
						By(counted, records, set_image.FunInImage.At(f, V, v), set_basic.SubsetDef))
				}))
			a.Show(
				"count the vertices record by record",
				By(
					finiteV,
					sizes,
					grouped,
					finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. Q(f(v))")),
					nat_sum.CardByFibres.At(
						a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ Q(f(v))}"),
						a.TermAs[Set[A]]("{i:A | i ∈ R ∧ Q(i)}"),
						a.TermAs[Fun2[Nat, A, Bool]]("λv:num. λj:A. f(v) = j"),
						m)))
		}),
})}

// RecordCopiesBalanced — a multiplicity m on a finite set of records whose sockets balance, counted
// with multiplicity, and which has exactly one root is the record count of a finite nonempty
// assembly whose sockets balance at the darts and which has exactly one root. Copies of the records
// assemble m (RecordCopies); counted record by record, the darts carrying a socket are the ports
// carrying it (RecordDartCount) and the root vertices are the copies of the root records
// (RecordVertexCount); the root is a vertex, so the assembly is not empty.
var RecordCopiesBalanced = recordCopiesBalancedThm{family.Add(registry.ProofEntry{
	Name: "RecordCopiesBalanced",
	Key:  "prop_161f22dbb9cd1fc9",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). ∀t:(A → num). ∀κ:(A → num → prod(B, B)). ∀m:(A → num).",
		Hypotheses: []string{
			"finite(R)",
			"disk_balanced(R, κ, m)",
			"Σ_{i∈{r:A | r ∈ R ∧ t(r) = 1}} m(i) = 1",
		},
		Conclusion: "∃V:set(num). ∃f:(num → A). " +
			"    finite(V) ∧ " +
			"    V ≠ ∅ ∧ " +
			"    image(f, V) ⊆ R ∧ " +
			"    (∀j:A. j ∈ R ⇒ card({v:num | v ∈ V ∧ f(v) = j}) = m(j)) ∧ " +
			"    (∀k:prod(B, B). " +
			"        card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(f(fst(d)), snd(d)) = pair_swap(k)}) = " +
			"        card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(f(fst(d)), snd(d)) = k})) ∧ " +
			"    card({v:num | v ∈ V ∧ t(f(v)) = 1}) = 1",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			t *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			m *Arrow[A, Nat],
			finite, balanced, rooted Fact,
		) {
			V, f, assembled := a.Obtain2As[Set[Nat], Fun[Nat, A]](
				"assemble m from copies of the records",
				"∃V:set(num). ∃f:(num → A). "+
					"    finite(V) ∧ image(f, V) ⊆ R ∧ (∀j:A. j ∈ R ⇒ card({v:num | v ∈ V ∧ f(v) = j}) = m(j))",
				By(finite, At(RecordCopies, R, m)))
			assembly := a.Conjuncts(
				assembled,
				"V is finite",
				"its vertices carry records of R",
				"record j has m(j) copies")
			finiteV, records, copies := assembly[0], assembly[1], assembly[2]
			weighed := a.Unfolded(balanced, DiskBalancedDef)
			balancedDarts := a.Have(
				"so the sockets of the assembly balance",
				"∀k:prod(B, B). "+
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(f(fst(d)), snd(d)) = pair_swap(k)}) = "+
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(f(fst(d)), snd(d)) = k})",
				Derive(func(b *Argument) {
					k := b.FixAs[Prod[B, B]]("k")
					b.Show(
						"count the darts of each socket record by record",
						By(
							weighed.At(k),
							finiteV,
							records,
							copies,
							At(
								RecordDartCount,
								V,
								R,
								f,
								m,
								b.TermAs[Fun2[A, Nat, Bool]]("λi:A. λp:num. κ(i, p) = pair_swap(k)")),
							At(RecordDartCount, V, R, f, m, b.TermAs[Fun2[A, Nat, Bool]]("λi:A. λp:num. κ(i, p) = k"))))
				}))
			oneRoot := a.Have(
				"and it has exactly one root",
				"card({v:num | v ∈ V ∧ t(f(v)) = 1}) = 1",
				By(
					rooted,
					finiteV,
					records,
					copies,
					At(RecordVertexCount, V, R, f, m, a.TermAs[Fun[A, Bool]]("λi:A. t(i) = 1"))))
			someRoot := a.Have(
				"the root is a vertex",
				"{v:num | v ∈ V ∧ t(f(v)) = 1} ≠ ∅",
				ByArith(
					oneRoot,
					finiteV,
					finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. t(f(v)) = 1")),
					cardinality.CardEqZero.At(a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ t(f(v)) = 1}"))))
			nonempty := a.Have(
				"so V is not empty",
				"V ≠ ∅",
				BySets(someRoot))
			a.Take(V)
			a.Take(f)
			a.Show(
				"the copies are a finite nonempty assembly counted by m, balanced, with one root",
				By(finiteV, nonempty, records, copies, balancedDarts, oneRoot))
		}),
})}

// WindowDartSum — finitely many finite windows laid out on a finite set of records R, window y
// taken c(y) times, carry
// the ports of their records with a property P as often as the records counted with multiplicity
// carry them, record a counted as often as the windows place it: Σ_y c(y) times the number of
// vertices of window y that ρ(y) sends to a. Window by window the darts are counted record by
// record (RecordDartCount); the two sums then exchange.
var WindowDartSum = windowDartSumThm{family.Add(registry.ProofEntry{
	Name: "WindowDartSum",
	Key:  "prop_594da18900da2764",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀Y₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀ρ:(C → num → A). " +
			"∀c:(C → num). " +
			"∀P:(A → num → bool).",
		Hypotheses: []string{
			"finite(R)",
			"finite(Y₀)",
			"∀y:C. y ∈ Y₀ ⇒ finite(U(y)) ∧ image(ρ(y), U(y)) ⊆ R",
		},
		Conclusion: "Σ_{y∈Y₀} c(y) * " +
			"card({d:prod(num, num) | d ∈ port_darts(U(y)) ∧ P(ρ(y, fst(d)), snd(d))}) = " +
			"Σ_{a∈R} (Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})) * " +
			"card({p:num | p < 4 ∧ P(a, p)})",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			Y0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			ρ *Arrow2[C, Nat, A],
			c *Arrow[C, Nat],
			P *Arrow2[A, Nat, Bool],
			finiteR, finiteY, windows Fact,
		) {
			perWindow := a.Have(
				"the c(y) copies of window y carry the ports with P record by record",
				Statement{
					Binders: "∀y:C.",
					Hypotheses: []string{
						"y ∈ Y₀",
					},
					Conclusion: "c(y) * card({d:prod(num, num) | d ∈ port_darts(U(y)) ∧ P(ρ(y, fst(d)), snd(d))}) = " +
						"Σ_{a∈R} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[C]("y")
					inY := b.Assume()
					placed := b.TermAs[Fun[A, Nat]]("λa:A. card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})")
					counted := b.Have(
						"one copy of window y carries record a at the vertices ρ(y) sends to a",
						"card({d:prod(num, num) | d ∈ port_darts(U(y)) ∧ P(ρ(y, fst(d)), snd(d))}) = "+
							"Σ_{a∈R} card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})",
						By(
							finiteR,
							windows.At(y),
							inY,
							At(RecordDartCount, U.Apply(y), R, b.TermAs[Fun[Nat, A]]("ρ(y)"), placed, P)))
					b.Show(
						"so c(y) copies carry c(y) times as many",
						ByArith(
							counted,
							finiteR,
							nat_sum.ScalarLeft.At(
								c.Apply(y),
								b.TermAs[Fun[A, Nat]](
									"λa:A. card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})"),
								R),
							nat_sum.Congruence.At(
								R,
								b.TermAs[Fun[A, Nat]](
									"λa:A. c(y) * (card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)}))"),
								b.TermAs[Fun[A, Nat]](
									"λa:A. c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})"))))
				}))
			exchanged := a.Have(
				"summed over the windows, the sums over the windows and over the records exchange",
				"Σ_{y∈Y₀} c(y) * card({d:prod(num, num) | d ∈ port_darts(U(y)) ∧ P(ρ(y, fst(d)), snd(d))}) = "+
					"Σ_{a∈R} Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})",
				By(
					finiteR,
					finiteY,
					perWindow,
					nat_sum.Congruence.At(
						Y0,
						a.TermAs[Fun[C, Nat]](
							"λy:C. c(y) * card({d:prod(num, num) | d ∈ port_darts(U(y)) ∧ P(ρ(y, fst(d)), snd(d))})"),
						a.TermAs[Fun[C, Nat]](
							"λy:C. Σ_{a∈R} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})")),
					nat_sum.Swap.At(
						Y0,
						R,
						a.TermAs[Fun2[C, A, Nat]](
							"λy:C. λa:A. c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})"))))
			factored := a.Have(
				"at each record the ports with P come out of the sum over the windows",
				"∀a:A. "+
					"    Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)}) = "+
					"    (Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})) * card({p:num | p < 4 ∧ P(a, p)})",
				Derive(func(b *Argument) {
					b.FixAs[A]("a")
					b.Show(
						"c(y) times the vertices placing a, times the ports of a with P, summed over y",
						ByArith(
							finiteY,
							nat_sum.ScalarLeft.At(
								b.TermAs[Nat]("card({p:num | p < 4 ∧ P(a, p)})"),
								b.TermAs[Fun[C, Nat]]("λy:C. c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})"),
								Y0),
							nat_sum.Congruence.At(
								Y0,
								b.TermAs[Fun[C, Nat]](
									"λy:C. c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})"),
								b.TermAs[Fun[C, Nat]](
									"λy:C. card({p:num | p < 4 ∧ P(a, p)}) * (c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}))"))))
				}))
			a.Show(
				"so each record is counted with its multiplicity",
				By(
					factored,
					exchanged,
					nat_sum.Congruence.At(
						R,
						a.TermAs[Fun[A, Nat]](
							"λa:A. Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a}) * card({p:num | p < 4 ∧ P(a, p)})"),
						a.TermAs[Fun[A, Nat]](
							"λa:A. "+
								"    (Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})) * card({p:num | p < 4 ∧ P(a, p)})"))))
		}),
})}

// WindowVertexSum — finitely many finite windows laid out on a finite set of records R, window y
// taken c(y) times, have
// as many vertices whose record satisfies Q as the records with Q counted with multiplicity, record
// a counted as often as the windows place it. Window by window the vertices are counted record by
// record (RecordVertexCount); the two sums then exchange.
var WindowVertexSum = windowVertexSumThm{family.Add(registry.ProofEntry{
	Name: "WindowVertexSum",
	Key:  "prop_25f744ccb960eb0",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀Y₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀ρ:(C → num → A). " +
			"∀c:(C → num). " +
			"∀Q:(A → bool).",
		Hypotheses: []string{
			"finite(R)",
			"finite(Y₀)",
			"∀y:C. y ∈ Y₀ ⇒ finite(U(y)) ∧ image(ρ(y), U(y)) ⊆ R",
		},
		Conclusion: "Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ Q(ρ(y, u))}) = " +
			"Σ_{a∈{a:A | a ∈ R ∧ Q(a)}} Σ_{y∈Y₀} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			Y0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			ρ *Arrow2[C, Nat, A],
			c *Arrow[C, Nat],
			Q *Arrow[A, Bool],
			finiteR, finiteY, windows Fact,
		) {
			withQ := a.TermAs[Set[A]]("{a:A | a ∈ R ∧ Q(a)}")
			perWindow := a.Have(
				"the c(y) copies of window y carry the records with Q record by record",
				Statement{
					Binders: "∀y:C.",
					Hypotheses: []string{
						"y ∈ Y₀",
					},
					Conclusion: "c(y) * card({u:num | u ∈ U(y) ∧ Q(ρ(y, u))}) = " +
						"Σ_{a∈{a:A | a ∈ R ∧ Q(a)}} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[C]("y")
					inY := b.Assume()
					placed := b.TermAs[Fun[A, Nat]]("λa:A. card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})")
					b.Show(
						"one copy of window y carries record a at the vertices ρ(y) sends to a",
						By(
							finiteR,
							windows.At(y),
							inY,
							At(RecordVertexCount, U.Apply(y), R, b.TermAs[Fun[Nat, A]]("ρ(y)"), placed, Q),
							nat_sum.ScalarLeft.At(c.Apply(y), placed, withQ),
							finite_set.FiniteRestrict.At(R, Q)))
				}))
			a.Show(
				"so, the sums exchanged, each record with Q is counted with its multiplicity",
				By(
					finiteR,
					finiteY,
					perWindow,
					nat_sum.Congruence.At(
						Y0,
						a.TermAs[Fun[C, Nat]]("λy:C. c(y) * card({u:num | u ∈ U(y) ∧ Q(ρ(y, u))})"),
						a.TermAs[Fun[C, Nat]](
							"λy:C. Σ_{a∈{a:A | a ∈ R ∧ Q(a)}} c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})")),
					nat_sum.Swap.At(
						Y0,
						withQ,
						a.TermAs[Fun2[C, A, Nat]]("λy:C. λa:A. c(y) * card({u:num | u ∈ U(y) ∧ ρ(y, u) = a})")),
					finite_set.FiniteRestrict.At(R, Q)))
		}),
})}
