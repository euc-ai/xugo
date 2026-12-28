package initial_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_surgery"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SlabKnit — every slab has an initial kit: a knit of at most (K + s)(2^w + 2)^4 records, each
// with a bit β below 2, a terminal label t at most s and a weight g at most 2^w, whose
// configurations at a word x of terminal bits take at most K + s records and weigh F(x) in total.
// Hang a pendant at each terminal of the slab's disk (PortPendantDisk). A record is a hung vertex
// with a labeling of its four ports below 2^w that vanishes at the open darts of V off the
// terminals, or, at a pendant, reads one bit at its ports 0 and 1 and 0 at its ports 2 and 3:
// at most (K + s)·(2^w)^4 pairs of a hung vertex and a labeling, within the bound stated. The
// record j lies over the hung vertex ρ(j), and its terminal label is ρ(j) + 1 − N in ℕ: 0 over V,
// whose vertices lie below N, and i + 1 over the pendant N + i. Socketed by its dart, the dart's
// mate and its label, the records form a knit (PatchKnitSound). A configuration is a copy of the
// hung map (PatchConfigurationCopy), so the configurations are the full decks over the records
// that read x at the terminals, and these weigh the contraction of the tables of the hung map:
// DeckWeight, read with the hung vertices as its records, each placed on itself and socketed at a
// port by its dart and the dart's mate, and with the records of the kit as its full records. The
// records over a vertex with given labels are one or none (EnumerationFibreSum), so the tables
// are the slab's on V and the indicators of (x(i), x(i), 0, 0) at the pendants, and hanging the
// pendants keeps the boundary value (PendantContraction).
var SlabKnit = slabKnitThm{family.Add(registry.ProofEntry{
	Name: "SlabKnit",
	Key:  "prop_ae431cd4cd5f7af5",
	Build: family.Theorem(Statement{
		Binders: "∀K s w:num. ∀F:((num → num) → int).",
		Hypotheses: []string{
			"disk_slab(K, s, w, F)",
		},
		Conclusion: "∃r:num. " +
			"∃t β:(num → num). " +
			"∃κ:(num → num → prod(prod(prod(num, num), num), prod(prod(num, num), num))). " +
			"∃g:(num → int). " +
			"    disk_knit({j:num | j < r}, s, t, κ) ∧ " +
			"    r ≤ (K + s) * (2 ^ w + 2) ^ 4 ∧ " +
			"    (∀j:num. j < r ⇒ β(j) < 2 ∧ t(j) ≤ s ∧ |g(j)| ≤ int_of_num(2 ^ w)) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀k:num. k < s ⇒ x(k) < 2) ⇒ " +
			"        (∀S:set(num). " +
			"            S ∈ disk_configurations({j:num | j < r}, s, t, β, κ, x) ⇒ card(S) ≤ K + s) ∧ " +
			"        Σ_{S∈disk_configurations({j:num | j < r}, s, t, β, κ, x)} (Π_{j∈S} g(j)) = F(x))",
		Abbrev: Abbrev{
			// Read by the proof alone, over the slab's disk (V, σ, b, f), the bound N, the hung
			// pairing τ, the listing (ρ, ℓ) of the records R and the records Q that agree with x.
			{Name: "pendants", Text: "{u:num | N ≤ u ∧ u < N + s}"},
			{Name: "hung", Text: "V ∪ «pendants»"},
			{Name: "labels", Text: "indexed_functions({p:num | p < 4}, " +
				"    λp:num. 0, " +
				"    λp:num. {α:num | α < 2 ^ w})"},
			{Name: "records", Text: "{q:prod(num, num → num) | " +
				"    snd(q) ∈ «labels» ∧ " +
				"    (fst(q) ∈ V ∧ " +
				"        (∀p:num. " +
				"            p < 4 ∧ (fst(q), p) ∈ port_open(V, σ) ∧ (fst(q), p) ∉ port_boundary(s, b) ⇒ " +
				"            snd(q)(p) = 0) ∨ " +
				"        N ≤ fst(q) ∧ " +
				"        fst(q) < N + s ∧ " +
				"        snd(q)(0) = snd(q)(1) ∧ " +
				"        snd(q)(0) < 2 ∧ " +
				"        snd(q)(2) = 0 ∧ " +
				"        snd(q)(3) = 0)}"},
			{Name: "port socket", Text: "λv:num. λp:num. ((v, p), τ((v, p)))"},
			{Name: "socket", Text: "λj:num. λp:num. (((ρ(j), p), ℓ(j, p)), (τ((ρ(j), p)), ℓ(j, p)))"},
			{Name: "weight", Text: "λj:num. COND(ρ(j) ∈ V, f(ρ(j), ℓ(j)), int_of_num(1))"},
			{Name: "balanced", Text: "λS:set(num). disk_balanced(S, «socket», λj:num. 1)"},
			{Name: "kit configurations", Text: "disk_configurations({j:num | j < card(R)}, " +
				"    s, " +
				"    λj:num. ρ(j) + 1 - N, " +
				"    λj:num. COND(N ≤ ρ(j), ℓ(j, 0), 0), " +
				"    «socket», " +
				"    x)"},
			{Name: "full", Text: "disk_lifts(Q, ρ, «socket», «hung»)"},
			{Name: "table", Text: "λv:num. λy:(num → num). " +
				"    Σ_{j∈{j:num | j ∈ Q ∧ ρ(j) = v ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = y(p))}} «weight»(j)"},
			{Name: "pendant letters", Text: "λd:prod(num, num). sum({i:num | i < s ∧ (N + i, 0) = d}, x)"},
		},
	}, func(a *Argument, K, s, w *Expr[Nat], F *Arrow[Fun[Nat, Nat], Int], slab Fact) {
		V, σ, b, f, data := a.Unpack4As[Set[Nat], Fun[Prod[Nat, Nat], Prod[Nat, Nat]], Fun[Nat, Prod[Nat, Nat]], Fun2[Nat, Fun[Nat, Nat], Int]](
			a.Unfolded(slab, disk_knit.DiskSlabDef),
			"V",
			"σ",
			"b",
			"f")
		disk := a.Conjuncts(
			data,
			"σ is a port map on V",
			"V has at most K vertices",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"and open",
			"V is a disk",
			"the tables are at most 2^w",
			"F is the boundary value of V")
		patch := a.Have(
			"V is a disk patch",
			"port_patch(V, σ, s, b)",
			By(disk[0], disk[2], disk[3], disk[4], disk[5], port_map.PortPatchDef))
		N, below := a.ObtainAs[Nat](
			"the finitely many vertices of V lie below some N",
			"∃N:num. ∀v:num. v ∈ V ⇒ v < N",
			Derive(func(c *Argument) {
				_, segment := c.ObtainAs[Nat](
					"V lies in a segment 0 .. M",
					"∃M:num. V ⊆ 0 .. M",
					By(disk[0], port_map.PortMapOnDef, num_segment.FiniteIffBounded.At(V)))
				c.Show(
					"so below M + 1",
					Witness(c.TermAs[Nat]("M + 1")),
					ByArith(segment, num_segment.Membership, set_basic.SubsetDef))
			}))
		τ, hangDef := a.LetAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ", "port_hang(σ, s, N, b)")
		hanging := a.Have(
			"hang the pendant N + i at the terminal b(i): the hung map τ is a "+
				"disk patch with the terminals (N + i, 0), and a disk (PortPendantDisk)",
			"port_patch(«hung», τ, s, λi:num. (N + i, 0)) ∧ port_disk(«hung», τ, s, λi:num. (N + i, 0))",
			By(hangDef, patch, disk[6], below, At(port_surgery.PortPendantDisk, V, σ, s, N, b)))
		hung := a.Conjuncts(
			hanging,
			"the hung map is a disk patch with the terminals (N + i, 0)",
			"and a disk")
		hungMap := a.Have(
			"τ is a port map on the hung vertices",
			"port_map_on(«hung», τ)",
			By(hung[0], port_map.PortPatchDef))
		hungSet := a.TermAs[Set[Nat]]("«hung»")
		lastPendant := a.TermAs[Nat]("N + s - 1")
		interval := a.Have(
			"the pendants are the segment N .. N + s − 1",
			"«pendants» = N .. N + s - 1",
			Derive(func(c *Argument) {
				c.Do(Simp(Fwd(set_basic.Extension)))
				u := c.FixAs[Nat]("u")
				c.Show(
					"as there is a terminal",
					ByArith(disk[3], num_segment.Membership.At(u, N, lastPendant)))
			}))
		size := a.Have(
			"the hung map has at most K + s vertices",
			"card(«hung») ≤ K + s",
			ByArith(
				interval,
				disk[3],
				disk[1],
				disk[0],
				port_map.PortMapOnDef.At(V, σ),
				num_segment.Finite.At(N, lastPendant),
				num_segment.Card.At(N, lastPendant),
				cardinality.CardUnionLe.At(V, a.TermAs[Set[Nat]]("«pendants»"))))
		R, records := a.LetAs[Set[Prod[Nat, Fun[Nat, Nat]]]]("R", "«records»")
		labelSet := a.TermAs[Set[Fun[Nat, Nat]]]("«labels»")
		cross := a.TermAs[Set[Prod[Nat, Fun[Nat, Nat]]]]("set_cross(«hung», «labels»)")
		pointwise := a.Have(
			"a record pairs a hung vertex with a labeling",
			"∀q:prod(num, num → num). q ∈ R ⇒ fst(q) ∈ «hung» ∧ snd(q) ∈ «labels»",
			BySets(records))
		within := a.Have(
			"so the records lie among the pairs of a hung vertex and a labeling",
			"R ⊆ set_cross(«hung», «labels»)",
			By(pointwise, set_basic.SubsetDef, At(set_product.InCrossProjections, hungSet, labelSet)))
		labelCount := a.Have(
			"the labelings of four ports below 2^w number (2^w)^4",
			"finite(«labels») ∧ card(«labels») = (2 ^ w) ^ 4",
			By(
				indexed_functions.WordCount.At(
					a.TermAs[Set[Nat]]("{p:num | p < 4}"),
					a.TermAs[Set[Nat]]("{α:num | α < 2 ^ w}"),
					a.TermAs[Nat]("0")),
				num_segment.FiniteBelowStrict,
				num_segment.CardBelowStrict))
		pairCount := a.Have(
			"those pairs are finitely many, at most (K + s)(2^w + 2)^4",
			"finite(set_cross(«hung», «labels»)) ∧ "+
				"card(set_cross(«hung», «labels»)) ≤ (K + s) * (2 ^ w + 2) ^ 4",
			ByArith(
				hungMap,
				size,
				labelCount,
				port_map.PortMapOnDef.At(hungSet, τ),
				finite_set.FiniteProduct.At(hungSet, labelSet),
				cardinality.CardProduct.At(hungSet, labelSet)))
		bound := a.TermAs[Nat]("(K + s) * (2 ^ w + 2) ^ 4")
		fewRecords := a.Have(
			"so the records are finitely many, at most (K + s)(2^w + 2)^4",
			"finite(R) ∧ card(R) ≤ (K + s) * (2 ^ w + 2) ^ 4",
			By(within, pairCount, cardinality.BoundedCountOfSubset.At(R, cross, bound)))
		_, listing := a.ObtainAs[Fun[Nat, Prod[Nat, Fun[Nat, Nat]]]](
			"list the records by the numbers below card(R)",
			"∃e:(num → prod(num, num → num)). "+
				"    (∀i:num. i < card(R) ⇒ e(i) ∈ R) ∧ "+
				"    (∀q:prod(num, num → num). q ∈ R ⇒ ∃i:num. i < card(R) ∧ e(i) = q) ∧ "+
				"    injective_on({i:num | i < card(R)}, e)",
			By(fewRecords, num_segment.FiniteEnumeration.At(R)))
		ρ, ℓ, enumerated := a.Obtain2As[Fun[Nat, Nat], Fun2[Nat, Nat, Nat]](
			"record j is the hung vertex ρ(j) with the labeling ℓ(j)",
			"∃ρ:(num → num). ∃ℓ:(num → num → num). "+
				"    (∀j:num. j < card(R) ⇒ (ρ(j), ℓ(j)) ∈ R) ∧ "+
				"    (∀q:prod(num, num → num). q ∈ R ⇒ ∃j:num. j < card(R) ∧ (ρ(j), ℓ(j)) = q) ∧ "+
				"    injective_on({j:num | j < card(R)}, λj:num. (ρ(j), ℓ(j)))",
			Derive(func(c *Argument) {
				c.Take(c.TermAs[Fun[Nat, Nat]]("λj:num. fst(e(j))"))
				c.Take(c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. snd(e(j))"))
				c.Show(
					"the two halves of the listing",
					Simp(Fwd(pairs.PairEta)),
					By(listing))
			}))
		listed := a.Conjuncts(
			enumerated,
			"each number below card(R) lists a record",
			"each record is listed",
			"and none twice")
		recordsAt := a.Have(
			"record j lies over V, vanishing at its open darts off the "+
				"terminals, or over a pendant, reading one bit at ports 0 and 1",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < card(R)",
				},
				Conclusion: "ℓ(j) ∈ «labels» ∧ " +
					"(ρ(j) ∈ V ∧ " +
					"    (∀p:num. " +
					"        p < 4 ∧ (ρ(j), p) ∈ port_open(V, σ) ∧ (ρ(j), p) ∉ port_boundary(s, b) ⇒ ℓ(j, p) = 0) ∨ " +
					"    N ≤ ρ(j) ∧ ρ(j) < N + s ∧ ℓ(j, 0) = ℓ(j, 1) ∧ ℓ(j, 0) < 2 ∧ ℓ(j, 2) = 0 ∧ ℓ(j, 3) = 0)",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inRange := c.Assume()
				member := c.Have(
					"(ρ(j), ℓ(j)) is a record",
					"(ρ(j), ℓ(j)) ∈ «records»",
					By(records, listed[0].At(j), inRange))
				fields := c.Conjuncts(
					member,
					"its labeling is a labeling",
					"and its vertex is in V or a pendant")
				c.Show(
					"read off the pair",
					By(
						c.Simplified(fields[0], Fwd(pairs.Snd)),
						c.Simplified(fields[1], Fwd(pairs.Fst), Fwd(pairs.Snd))))
			}))
		labelled := a.Have(
			"the records carry labelings",
			"∀j:num. j < card(R) ⇒ ℓ(j) ∈ «labels»",
			By(recordsAt))
		place := a.Have(
			"a record lies below N or over a pendant",
			"∀j:num. j < card(R) ⇒ ρ(j) < N ∨ N ≤ ρ(j) ∧ ρ(j) < N + s",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inRange := c.Assume()
				c.Show(
					"the vertices of V lie below N",
					By(recordsAt.At(j), inRange, below.At(c.TermAs[Nat]("ρ(j)"))))
			}))
		numbers := a.TermAs[Set[Nat]]("{j:num | j < card(R)}")
		lies := a.Have(
			"the records lie over hung vertices",
			"image(ρ, {j:num | j < card(R)}) ⊆ «hung»",
			BySets(recordsAt))
		terminalLabels := a.Have(
			"record j has terminal label i + 1 exactly when it lies over the pendant N + i",
			"∀j i:num. j ∈ {k:num | k < card(R)} ⇒ (ρ(j) + 1 - N = i + 1 ⇔ i < s ∧ ρ(j) = N + i)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.FixAs[Nat]("i")
				inRange := c.Assume()
				c.Show(
					"as it lies below N or over a pendant",
					ByArith(place.At(j), inRange))
			}))
		a.Take(a.TermAs[Nat]("card(R)"))
		a.Take(a.TermAs[Fun[Nat, Nat]]("λj:num. ρ(j) + 1 - N"))
		a.Take(a.TermAs[Fun[Nat, Nat]]("λj:num. COND(N ≤ ρ(j), ℓ(j, 0), 0)"))
		a.Take(
			a.TermAs[Fun2[Nat, Nat, Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]]]]("«socket»"))
		a.Take(a.TermAs[Fun[Nat, Int]]("«weight»"))
		pendantOf := a.TermAs[Fun[Nat, Nat]]("λi:num. N + i")
		terminalOf := a.TermAs[Fun[Nat, Nat]]("λj:num. ρ(j) + 1 - N")
		a.Show(
			"the records with their sockets, bits, terminal labels and weights are the kit",
			SplitConjAll(
				Case(
					"socketed by their darts, the records form a knit (PatchKnitSound)",
					By(
						hung[0],
						hung[1],
						lies,
						terminalLabels,
						At(PatchKnitSound, hungSet, τ, s, pendantOf, numbers, ρ, ℓ, terminalOf))),
				Case(
					"the records are at most (K + s)(2^w + 2)^4",
					By(fewRecords)),
				Case(
					"a record's bit is below 2, its terminal label at most s and its weight at most 2^w",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						inRange := c.Assume()
						vertex := c.TermAs[Nat]("ρ(j)")
						where := c.Have(
							"the record lies over V, or over a pendant with a bit at port 0",
							"ρ(j) ∈ V ∨ N ≤ ρ(j) ∧ ρ(j) < N + s ∧ ℓ(j, 0) < 2",
							By(recordsAt.At(j), inRange))
						c.Show(
							"in either place",
							where.SplitDisj(
								LeftHolds(
									"over V the record has no bit, no terminal, and a weight of the slab",
									Given(func(d *Argument, overV Fact) {
										d.Show(
											"the tables of the slab are at most 2^w",
											ByArith(overV, below.At(vertex), disk[7].At(vertex, d.TermAs[Fun[Nat, Nat]]("ℓ(j)"))))
									})),
								RightHolds(
									"over a pendant the record reads its bit, its terminal and weighs 1",
									Given(func(d *Argument, overPendant Fact) {
										notV := d.Have(
											"a pendant is no vertex of V",
											"ρ(j) ∉ V",
											ByArith(overPendant, below.At(vertex)))
										one := d.Have(
											"so the record weighs 1",
											"COND(ρ(j) ∈ V, f(ρ(j), ℓ(j)), int_of_num(1)) = int_of_num(1)",
											By(notV))
										positive := d.Have(
											"which is at most 2^w",
											"0 < 2 ^ w",
											ByArith())
										d.Show(
											"its bit and its terminal label",
											ByArith(overPendant, notV, one, positive))
									}))))
					})),
				Case(
					"at a word of terminal bits the configurations are copies of the hung map weighing F(x)",
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]("x")
						bits := c.Assume()
						Q, letters := c.LetAs[Set[Nat]](
							"Q",
							"{j:num | "+
								"    j < card(R) ∧ (∀z:num. z < s ∧ ρ(j) + 1 - N = z + 1 ⇒ COND(N ≤ ρ(j), ℓ(j, 0), 0) = x(z))}")
						copyOf := c.Have(
							"a balanced set of records with one root is a copy of the hung map (PatchConfigurationCopy)",
							Statement{
								Binders: "∀S:set(num).",
								Hypotheses: []string{
									"S ⊆ {j:num | j < card(R)}",
									"«balanced»(S)",
									"card({j:num | j ∈ S ∧ ρ(j) + 1 - N = 1}) = 1",
								},
								Conclusion: "injective_on(S, ρ) ∧ image(ρ, S) = «hung»",
							},
							Derive(func(d *Argument) {
								S := d.FixAs[Set[Nat]]("S")
								given := d.Conjuncts(
									d.Assume(),
									"S is a set of records",
									"whose sockets balance",
									"with one root")
								finite := d.Have(
									"S is finite",
									"finite(S)",
									By(given[0], finite_set.FiniteSubset.At(S, numbers), num_segment.FiniteBelowStrict))
								d.Show(
									"the assembly of S is a copy of the hung map",
									By(
										hung[0],
										lies,
										terminalLabels,
										finite,
										given[0],
										given[1],
										given[2],
										functions.BijectiveOnDef,
										At(PatchConfigurationCopy, hungSet, τ, s, pendantOf, numbers, S, ρ, ℓ, terminalOf)))
							}))
						firstPendant := c.Have(
							"the first pendant N is a hung vertex",
							"N ∈ «pendants»",
							ByArith(disk[3]))
						hungN := c.Have(
							"so N is a hung vertex",
							"N ∈ «hung»",
							BySets(firstPendant))
						rootLabel := c.Have(
							"a record has terminal label 1 exactly when it lies over N",
							"∀j:num. ρ(j) + 1 - N = 1 ⇔ ρ(j) = N",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								d.Show(
									"truncated subtraction",
									ByArith())
							}))
						members := c.Have(
							"a set of records is a configuration exactly when it is a full deck over Q",
							"∀X:set(num). X ∈ «kit configurations» ⇔ X ∈ «full»",
							Derive(func(d *Argument) {
								X := d.FixAs[Set[Nat]]("X")
								d.Iff()
								d.Forward(
									"a configuration reads x at its terminals and is a copy of the hung map",
									func(e *Argument, configuration Fact) {
										parts := e.Conjuncts(
											e.Unfolded(configuration, disk_knit.DiskConfigurationsDef),
											"X is a set of records",
											"whose sockets balance",
											"with one root",
											"reading x at the terminals")
										readsX := e.Have(
											"its records agree with x",
											"X ⊆ Q",
											BySets(parts[0], parts[3], letters))
										e.Show(
											"and it is a copy of the hung map",
											Simp(Fwd(disk_knit.DiskLiftsDef)),
											By(readsX, copyOf.At(X), parts[0], parts[1], parts[2], functions.BijectiveOnDef))
									})
								d.Backward(
									"a full deck has the record over N as its only root",
									func(e *Argument, deck Fact) {
										fields := e.Conjuncts(
											e.Unfolded(deck, disk_knit.DiskLiftsDef),
											"X lies in Q",
											"ρ carries X one-to-one onto the hung vertices",
											"and the sockets of X balance")
										onto := e.Conjuncts(
											e.Unfolded(fields[1], functions.BijectiveOnDef),
											"ρ is one-to-one on X",
											"onto the hung vertices")
										parts := []Fact{fields[0], onto[0], onto[1], fields[2]}
										overN := e.Have(
											"some record of X lies over N",
											"N ∈ image(ρ, X)",
											By(parts[2], hungN))
										rootSet := e.Have(
											"the roots of X are its record over N",
											"{j:num | j ∈ X ∧ ρ(j) + 1 - N = 1} = {inverse_on(X, ρ, N)}",
											Derive(func(g *Argument) {
												g.Do(Simp(Fwd(set_basic.Extension)))
												j := g.FixAs[Nat]("j")
												g.Show(
													"ρ is one-to-one on X",
													BySets(
														parts[1],
														overN,
														rootLabel,
														functions.InverseOnLeft.At(X, ρ, j),
														functions.InverseOnIn.At(X, ρ, N),
														functions.InverseOnRight.At(X, ρ, N)))
											}))
										inRange := e.Have(
											"its records are records reading x at the terminals",
											"X ⊆ {j:num | j < card(R)} ∧ "+
												"(∀j z:num. j ∈ X ∧ z < s ∧ ρ(j) + 1 - N = z + 1 ⇒ COND(N ≤ ρ(j), ℓ(j, 0), 0) = x(z))",
											BySets(parts[0], letters))
										e.Show(
											"with one root",
											Simp(Fwd(disk_knit.DiskConfigurationsDef)),
											By(inRange, parts[3], rootSet, cardinality.CardSing))
									})
							}))
						confs := c.TermAs[Set[Set[Nat]]]("«kit configurations»")
						decks := c.TermAs[Set[Set[Nat]]]("«full»")
						same := c.Have(
							"the configurations are the full decks over Q",
							"«kit configurations» = «full»",
							By(members, set_basic.Extension.At(confs, decks)))
						dartLetters := c.Have(
							"at an open dart of the hung map a record of Q reads the pendant letter (PendantOpenLetter)",
							Statement{
								Binders: "∀d:prod(num, num). ∀j:num.",
								Hypotheses: []string{
									"d ∈ port_open(«hung», τ)",
									"j ∈ Q",
									"ρ(j) = fst(d)",
								},
								Conclusion: "ℓ(j, snd(d)) = «pendant letters»(d)",
							},
							Derive(func(d *Argument) {
								dart := d.FixAs[Prod[Nat, Nat]]("d")
								j := d.FixAs[Nat]("j")
								given := d.Conjuncts(
									d.Assume(),
									"d is an open dart of the hung map",
									"record j agrees with x",
									"and lies over the vertex of d")
								agrees := d.Have(
									"record j agrees with x at the terminals",
									"j < card(R) ∧ (∀z:num. z < s ∧ ρ(j) + 1 - N = z + 1 ⇒ COND(N ≤ ρ(j), ℓ(j, 0), 0) = x(z))",
									BySets(given[1], letters))
								reads := d.Have(
									"over the pendant N + z it reads x(z) at port 0",
									"∀z:num. z < s ∧ ρ(j) = N + z ⇒ ℓ(j, 0) = x(z)",
									ByArith(agrees))
								atVertex := d.Have(
									"d is the dart of record j's vertex at the port snd(d)",
									"(ρ(j), snd(d)) = d",
									By(Normalized, given[2], pairs.PairEta.At(dart)))
								open := d.Have(
									"which is open in the hung map",
									"(ρ(j), snd(d)) ∈ port_open(«hung», port_hang(σ, s, N, b))",
									By(given[0], atVertex, hangDef))
								kind := d.Have(
									"record j lies over V, vanishing at its open darts off the terminals, or over a pendant",
									"ρ(j) ∈ V ∧ "+
										"(∀q:num. q < 4 ∧ (ρ(j), q) ∈ port_open(V, σ) ∧ (ρ(j), q) ∉ port_boundary(s, b) ⇒ ℓ(j, q) = 0) ∨ "+
										"N ≤ ρ(j) ∧ ρ(j) < N + s ∧ ℓ(j, 0) = ℓ(j, 1) ∧ ℓ(j, 2) = 0 ∧ ℓ(j, 3) = 0",
									By(recordsAt.At(j), agrees))
								letter := d.Have(
									"so it reads the pendant letter at (ρ(j), snd(d))",
									"ℓ(j, snd(d)) = sum({i:num | i < s ∧ (N + i, 0) = (ρ(j), snd(d))}, x)",
									By(
										GroupPremises(
											disk[4],
											disk[5],
											below,
											open,
											kind,
											reads,
											At(
												PendantOpenLetter,
												V,
												σ,
												s,
												N,
												b,
												x,
												d.TermAs[Nat]("ρ(j)"),
												d.TermAs[Fun[Nat, Nat]]("ℓ(j)"),
												d.TermAs[Nat]("snd(d)")))))
								d.Show(
									"which is d",
									By(letter, atVertex))
							}))
						itself := c.Have(
							"the hung vertices are their own records' vertices",
							"image(λv:num. v, «hung») = «hung»",
							BySets())
						reversed := c.Have(
							"τ reverses the socket of each dart, as it is an involution",
							"sockets_joined(«hung», τ, λv:num. v, «port socket»)",
							Unfold(disk_knit.SocketsJoinedDef),
							Simp(Fwd(pairs.PairSwapDef), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(pairs.PairEta)),
							By(hungMap, port_map.PortMapOnDef))
						named := c.Have(
							"a socket names its dart, so the sockets are one-to-one",
							"injective_on(port_darts(«hung»), λd:prod(num, num). «port socket»(fst(d), snd(d)))",
							By(functions.InjectiveOnDef, pairs.PairEq, pairs.PairEta))
						inRecords := c.Have(
							"the records of Q are records",
							"Q ⊆ {j:num | j < card(R)}",
							BySets(letters))
						finiteQ := c.Have(
							"so Q is finite",
							"finite(Q)",
							By(inRecords, finite_set.FiniteSubset.At(Q, numbers), num_segment.FiniteBelowStrict))
						paired := c.Have(
							"a record socket labels the socket of its port with its label",
							"∀j p:num. «socket»(j, p) = socket_label(«port socket»(ρ(j), p), ℓ(j, p))",
							By(disk_knit.SocketLabelDef, pairs.Fst, pairs.Snd))
						labelBound := c.Have(
							"the labels of the records of Q lie below 2^w",
							"∀j p:num. j ∈ Q ∧ p < 4 ⇒ ℓ(j, p) < 2 ^ w",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								p := d.FixAs[Nat]("p")
								given := d.Assume()
								labeling := d.Have(
									"record j carries a labeling",
									"ℓ(j) ∈ «labels»",
									BySets(labelled.At(j), given, letters))
								d.Show(
									"whose values lie below 2^w",
									By(
										labeling,
										given,
										indexed_functions.IndexedFunctionsCoordinate.At(
											d.TermAs[Set[Nat]]("{p:num | p < 4}"),
											d.TermAs[Fun[Nat, Nat]]("λp:num. 0"),
											d.TermAs[Fun[Nat, Set[Nat]]]("λp:num. {α:num | α < 2 ^ w}"),
											p,
											d.TermAs[Fun[Nat, Nat]]("ℓ(j)"))))
							}))
						deck := c.Have(
							"the full decks over Q weigh the contraction of the tables of the hung map (DeckWeight)",
							"Σ_{T∈«full»} (Π_{j∈T} «weight»(j)) = port_contract(«hung», τ, 2 ^ w, «table», «pendant letters»)",
							By(
								hungMap,
								itself,
								reversed,
								named,
								finiteQ,
								paired,
								labelBound,
								dartLetters,
								At(
									disk_knit.DeckWeight,
									c.TermAs[Fun2[Nat, Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]]("«port socket»"),
									hungSet,
									hungSet,
									c.TermAs[Fun[Nat, Nat]]("λv:num. v"),
									τ,
									Q,
									ρ,
									ℓ,
									c.TermAs[Fun2[Nat, Nat, Prod[Prod[Prod[Nat, Nat], Nat], Prod[Prod[Nat, Nat], Nat]]]]("«socket»"),
									c.TermAs[Fun[Nat, Int]]("«weight»"),
									c.TermAs[Nat]("2 ^ w"),
									c.TermAs[Fun[Prod[Nat, Nat], Nat]]("«pendant letters»"))))
						fibre := c.Have(
							"the table at v and a labeling y weighs the record (v, y) when it "+
								"is one agreeing with x, and is 0 otherwise (EnumerationFibreSum)",
							Statement{
								Binders: "∀v:num. ∀y:(num → num).",
								Hypotheses: []string{
									"y ∈ «labels»",
								},
								Conclusion: "«table»(v, y) = " +
									"COND((v, y) ∈ R ∧ (∀z:num. z < s ∧ v + 1 - N = z + 1 ⇒ COND(N ≤ v, y(0), 0) = x(z)), " +
									"    COND(v ∈ V, f(v, y), int_of_num(1)), " +
									"    int_of_num(0))",
							},
							Derive(func(d *Argument) {
								v := d.FixAs[Nat]("v")
								y := d.FixAs[Fun[Nat, Nat]]("y")
								labeling := d.Assume()
								agree := d.Have(
									"a record agrees with y at its four ports exactly when its labeling is y",
									"∀j:num. j < card(R) ⇒ ((∀p:num. p < 4 ⇒ ℓ(j, p) = y(p)) ⇔ ℓ(j) = y)",
									Derive(func(e *Argument) {
										j := e.FixAs[Nat]("j")
										inRange := e.Assume()
										own := e.Have(
											"record j carries a labeling",
											"ℓ(j) ∈ «labels»",
											By(labelled.At(j), inRange))
										e.Show(
											"two labelings agreeing at the four ports are one",
											By(
												own,
												labeling,
												indexed_functions.IndexedFunctionsExtensional.At(
													e.TermAs[Set[Nat]]("{p:num | p < 4}"),
													e.TermAs[Fun[Nat, Nat]]("λp:num. 0"),
													e.TermAs[Fun[Nat, Set[Nat]]]("λp:num. {α:num | α < 2 ^ w}"),
													e.TermAs[Fun[Nat, Nat]]("ℓ(j)"),
													y)))
									}))
								counted := d.Have(
									"the table counts the records listed as (v, y) that agree with x",
									"{j:num | j ∈ Q ∧ ρ(j) = v ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = y(p))} = "+
										"{j:num | "+
										"    j < card(R) ∧ "+
										"    (ρ(j), ℓ(j)) = (v, y) ∧ "+
										"    (∀z:num. z < s ∧ ρ(j) + 1 - N = z + 1 ⇒ COND(N ≤ ρ(j), ℓ(j, 0), 0) = x(z))}",
									Derive(func(e *Argument) {
										e.Do(Simp(Fwd(set_basic.Extension)))
										j := e.FixAs[Nat]("j")
										e.Show(
											"pointwise",
											BySets(
												letters,
												agree.At(j),
												pairs.PairEq.At(e.TermAs[Nat]("ρ(j)"), e.TermAs[Fun[Nat, Nat]]("ℓ(j)"), v, y)))
									}))
								single := d.Simplified(
									GroupPremises(
										listed[0],
										listed[1],
										listed[2],
										At(
											int_sum.EnumerationFibreSum,
											R,
											d.TermAs[Nat]("card(R)"),
											d.TermAs[Fun[Nat, Prod[Nat, Fun[Nat, Nat]]]]("λj:num. (ρ(j), ℓ(j))"),
											d.TermAs[Set[Prod[Nat, Fun[Nat, Nat]]]](
												"λq:prod(num, num → num). ∀z:num. "+
													"    z < s ∧ fst(q) + 1 - N = z + 1 ⇒ COND(N ≤ fst(q), snd(q)(0), 0) = x(z)"),
											d.TermAs[Fun[Prod[Nat, Fun[Nat, Nat]], Int]](
												"λq:prod(num, num → num). COND(fst(q) ∈ V, f(fst(q), snd(q)), int_of_num(1))"),
											d.TermAs[Prod[Nat, Fun[Nat, Nat]]]("(v, y)"))),
									Fwd(pairs.Fst),
									Fwd(pairs.Snd))
								d.Show(
									"the records listed as (v, y) are one or none",
									By(single, counted))
							}))
						onV := c.Have(
							"at a vertex of V the table is the slab's at the "+
								"labelings vanishing at its open darts off the terminals",
							Statement{
								Binders: "∀v:num. ∀y:(num → num).",
								Hypotheses: []string{
									"v ∈ V",
									"y ∈ «labels»",
									"∀p:num. p < 4 ∧ (v, p) ∈ port_open(V, σ) ∧ (v, p) ∉ port_boundary(s, b) ⇒ y(p) = 0",
								},
								Conclusion: "«table»(v, y) = f(v, y)",
							},
							Derive(func(d *Argument) {
								v := d.FixAs[Nat]("v")
								y := d.FixAs[Fun[Nat, Nat]]("y")
								given := d.Conjuncts(
									d.Assume(),
									"v is a vertex of V",
									"y is a labeling",
									"vanishing at the open darts of v off the terminals")
								read := d.Have(
									"(v, y) is a record",
									"(v, y) ∈ «records»",
									By(given[0], given[1], given[2], pairs.Fst.At(v, y), pairs.Snd.At(v, y)))
								record := d.Have(
									"of R",
									"(v, y) ∈ R",
									By(records, read))
								vacuous := d.Have(
									"with no terminal to read",
									"∀z:num. z < s ∧ v + 1 - N = z + 1 ⇒ COND(N ≤ v, y(0), 0) = x(z)",
									ByArith(given[0], below.At(v)))
								d.Show(
									"whose weight is the slab's table",
									By(fibre.At(v, y), given[1], record, vacuous, given[0]))
							}))
						onPendants := c.Have(
							"at the pendant N + i the table is the indicator of the labels (x(i), x(i), 0, 0)",
							Statement{
								Binders: "∀i:num. ∀y:(num → num).",
								Hypotheses: []string{
									"i < s",
									"y ∈ «labels»",
								},
								Conclusion: "«table»(N + i, y) = " +
									"COND(y(0) = x(i) ∧ y(1) = x(i) ∧ y(2) = 0 ∧ y(3) = 0, int_of_num(1), int_of_num(0))",
							},
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								y := d.FixAs[Fun[Nat, Nat]]("y")
								given := d.Conjuncts(
									d.Assume(),
									"i is a terminal",
									"y is a labeling")
								pendant := d.TermAs[Nat]("N + i")
								position := d.Have(
									"N + i is a pendant, not a vertex of V",
									"N + i ∉ V ∧ N ≤ N + i ∧ N + i < N + s",
									ByArith(given[0], below.At(pendant)))
								read := d.Have(
									"(N + i, y) is a record exactly when y reads one bit at ports 0 and 1 and 0 at ports 2 and 3",
									"(N + i, y) ∈ «records» ⇔ y(0) = y(1) ∧ y(0) < 2 ∧ y(2) = 0 ∧ y(3) = 0",
									By(position, given[1], pairs.Fst.At(pendant, y), pairs.Snd.At(pendant, y)))
								record := d.Have(
									"as a record of R",
									"(N + i, y) ∈ R ⇔ y(0) = y(1) ∧ y(0) < 2 ∧ y(2) = 0 ∧ y(3) = 0",
									records.Rw(),
									By(read))
								agreeing := d.Have(
									"it agrees with x exactly when its bit is x(i)",
									"(∀z:num. z < s ∧ N + i + 1 - N = z + 1 ⇒ COND(N ≤ N + i, y(0), 0) = x(z)) ⇔ y(0) = x(i)",
									Derive(func(e *Argument) {
										e.Iff()
										e.Forward(
											"read at the terminal i",
											func(g *Argument, all Fact) {
												g.Show(
													"z = i",
													ByArith(all.At(i), given[0]))
											})
										e.Backward(
											"the only terminal of the pendant N + i is i",
											func(g *Argument, bit Fact) {
												g.FixAs[Nat]("z")
												terminal := g.Assume()
												g.Show(
													"z = i",
													ByArith(bit, terminal))
											})
									}))
								weighed := d.Have(
									"so the table at (N + i, y) is 1 when y is that record's labeling",
									"«table»(N + i, y) = "+
										"COND((y(0) = y(1) ∧ y(0) < 2 ∧ y(2) = 0 ∧ y(3) = 0) ∧ y(0) = x(i), int_of_num(1), int_of_num(0))",
									By(fibre.At(pendant, y), given[1], record, agreeing, position))
								d.Show(
									"x(i) is a bit",
									ByArith(weighed, bits.At(i), given[0]))
							}))
						contraction := c.Have(
							"hanging the pendants keeps the boundary value (PendantContraction)",
							"disk_boundary_value(«hung», τ, s, λi:num. (N + i, 0), w, «table», x) = "+
								"disk_boundary_value(V, σ, s, b, w, f, x)",
							By(
								disk[0],
								disk[4],
								disk[5],
								below,
								hangDef,
								onV,
								onPendants,
								At(PendantContraction, V, σ, s, N, w, b, f, c.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«table»"), x)))
						c.Show(
							"a configuration is a copy of the hung map, and the configurations weigh F(x)",
							SplitConj(
								Case(
									"a configuration has as many records as the hung map has vertices",
									Derive(func(d *Argument) {
										S := d.FixAs[Set[Nat]]("S")
										parts := d.Conjuncts(
											d.Unfolded(d.Assume(), disk_knit.DiskConfigurationsDef),
											"S is a set of records",
											"whose sockets balance",
											"with one root",
											"reading x at the terminals")
										finite := d.Have(
											"S is finite",
											"finite(S)",
											By(parts[0], finite_set.FiniteSubset.At(S, numbers), num_segment.FiniteBelowStrict))
										d.Show(
											"S lies one-to-one over the hung map",
											ByArith(
												copyOf.At(S),
												parts[0],
												parts[1],
												parts[2],
												finite,
												size,
												cardinality.CardImageInj.At(ρ, S)))
									})),
								Case(
									"the configurations weigh the boundary value of the slab",
									CalcEq(
										Leg(
											c.TermAs[Int]("Σ_{T∈«full»} (Π_{j∈T} «weight»(j))"),
											"the configurations are the full decks",
											By(same)),
										Leg(
											c.TermAs[Int]("port_contract(«hung», τ, 2 ^ w, «table», «pendant letters»)"),
											"which weigh the contraction of the tables",
											By(deck)),
										Leg(
											c.TermAs[Int]("disk_boundary_value(«hung», τ, s, λi:num. (N + i, 0), w, «table», x)"),
											"the boundary value of the hung map",
											By(
												disk_value.DiskBoundaryValueDef.At(
													hungSet,
													τ,
													s,
													c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (N + i, 0)"),
													w,
													c.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«table»"),
													x))),
										Leg(
											c.TermAs[Int]("disk_boundary_value(V, σ, s, b, w, f, x)"),
											"which is the boundary value of the slab",
											By(contraction)),
										FinalLeg(
											"that is F(x)",
											By(Normalized, disk[8]))))))
					}))))
	}),
})}
