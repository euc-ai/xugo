package omega

import (
	"math/rand"
	"slices"
	"testing"
)

// lpRows is rows as the simplex takes them, an equation where free says
// so; free nil for inequalities alone.
func lpRows(rows []row, free []bool) []lpRow {
	out := make([]lpRow, len(rows))
	for i, r := range rows {
		out[i] = lpRowOf(r, free != nil && free[i])
	}
	return out
}

// denseRow is the row `Σ coeffs[i]·xᵢ + konst ⋈ 0`.
func denseRow(strict bool, konst int64, coeffs ...int64) row {
	entries := make([]_Integer, len(coeffs))
	for i, c := range coeffs {
		entries[i] = integerOf(c)
	}
	return row{coeffs: vectorOf(entries), konst: integerOf(konst), strict: strict}
}

// TestLpRefute_Decides: the simplex answers the Farkas question on rows
// whose answer is read off them — the strictness of the combined row
// included — and its multipliers combine the rows into the contradiction.
func TestLpRefute_Decides(t *testing.T) {
	for _, tc := range []struct {
		name string
		n    int
		rows []row
		want bool
	}{
		{"x ≤ 0 and 1 ≤ x", 1, []row{denseRow(false, 0, 1), denseRow(false, 1, -1)}, true},
		{"x ≤ 0 and 0 ≤ x", 1, []row{denseRow(false, 0, 1), denseRow(false, 0, -1)}, false},
		{"x < 0 and 0 ≤ x", 1, []row{denseRow(true, 0, 1), denseRow(false, 0, -1)}, true},
		{"x < 0 and 0 < x", 1, []row{denseRow(true, 0, 1), denseRow(true, 0, -1)}, true},
		{"x ≤ y, y ≤ z, z < x", 3, []row{denseRow(false, 0, 1, -1, 0), denseRow(false, 0, 0, 1, -1), denseRow(true, 0, -1, 0, 1)}, true},
		{"x ≤ y, y ≤ z, z ≤ x", 3, []row{denseRow(false, 0, 1, -1, 0), denseRow(false, 0, 0, 1, -1), denseRow(false, 0, -1, 0, 1)}, false},
		{"2x + 3y ≤ 6, 4 ≤ x, 0 ≤ y", 2, []row{denseRow(false, -6, 2, 3), denseRow(false, 4, -1, 0), denseRow(false, 0, 0, -1)}, true},
		{"2x + 3y ≤ 6, 3 ≤ x, 0 ≤ y", 2, []row{denseRow(false, -6, 2, 3), denseRow(false, 3, -1, 0), denseRow(false, 0, 0, -1)}, false},
		{"a contradiction with no atom", 2, []row{denseRow(false, 0, 1, -1), denseRow(false, 1)}, true},
		{"1 < 0 as a row", 0, []row{denseRow(true, 0)}, true},
		{"no row", 2, nil, false},
		// The refutation is two of the rows; the others share its atoms and
		// cancel nothing.
		{"a refutation among rows beside it", 3, []row{
			denseRow(false, 0, 1, 1, 0), denseRow(false, -5, 0, 1, 1), denseRow(false, 0, 1, 0, 0),
			denseRow(false, 2, -1, 0, 0), denseRow(false, 0, 0, 0, 1), denseRow(false, 0, 1, 0, -1)}, true},
	} {
		lambda, ok := lpRefute(lpRows(tc.rows, nil))
		if ok != tc.want {
			t.Errorf("%s: refuted=%v, want %v", tc.name, ok, tc.want)
			continue
		}
		if ok && !lpRefutes(lpRows(tc.rows, nil), lambda) {
			t.Errorf("%s: the multipliers %v do not refute", tc.name, lambda)
		}
	}
}

// TestLpRefute_AgreesWithFourierMotzkin: on systems small enough for
// Fourier–Motzkin to run to its end, the two deciders give one answer, and
// a refutation the simplex returns is one of the rows as given.
func TestLpRefute_AgreesWithFourierMotzkin(t *testing.T) {
	rng := rand.New(rand.NewSource(20261224))
	refuted := 0
	for trial := 0; trial < 4000; trial++ {
		n := 1 + rng.Intn(5)
		m := 1 + rng.Intn(9)
		rows := make([]row, m)
		for i := range rows {
			coeffs := make([]int64, n)
			for j := range coeffs {
				if rng.Intn(3) > 0 {
					coeffs[j] = int64(rng.Intn(7) - 3)
				}
			}
			rows[i] = denseRow(rng.Intn(3) == 0, int64(rng.Intn(9)-4), coeffs...)
		}
		_, fm := refute(n, rows)
		lambda, lp := lpRefute(lpRows(rows, nil))
		if fm != lp {
			t.Fatalf("trial %d: Fourier–Motzkin refutes=%v, the simplex refutes=%v, on %d rows over %d atoms", trial, fm, lp, m, n)
		}
		if lp {
			refuted++
			if len(lambda) != m || !lpRefutes(lpRows(rows, nil), lambda) {
				t.Fatalf("trial %d: the multipliers %v do not refute", trial, lambda)
			}
		}
	}
	if refuted < 400 || refuted > 3600 {
		t.Errorf("%d of 4000 random systems refuted: the sample does not try both answers", refuted)
	}
}

// TestLpRefute_Equations: a row given as an equation is combined at a
// multiplier of either sign, and at no multiplier where it alone holds an
// atom.
func TestLpRefute_Equations(t *testing.T) {
	for _, tc := range []struct {
		name string
		n    int
		rows []row
		free []bool
		want bool
		sign int // of the first row's multiplier where the system is refuted, 2 for either
	}{
		// x − y = 0 against y < x asks for the equation as it stands, against
		// x < y for the equation turned.
		{"x = y and y < x", 2, []row{denseRow(false, 0, 1, -1), denseRow(true, 0, -1, 1)}, []bool{true, false}, true, 1},
		{"x = y and x < y", 2, []row{denseRow(false, 0, 1, -1), denseRow(true, 0, 1, -1)}, []bool{true, false}, true, -1},
		{"x = y and x ≤ y", 2, []row{denseRow(false, 0, 1, -1), denseRow(false, 0, 1, -1)}, []bool{true, false}, false, 0},
		{"x ≤ y alone and x < y", 2, []row{denseRow(false, 0, 1, -1), denseRow(true, 0, 1, -1)}, nil, false, 0},
		{"x = 1 and x = 2", 1, []row{denseRow(false, -1, 1), denseRow(false, -2, 1)}, []bool{true, true}, true, 2},
		{"0 = 1 as a row", 1, []row{denseRow(false, -1, 0)}, []bool{true}, true, -1},
		{"0 = 0 as a row", 1, []row{denseRow(false, 0, 0)}, []bool{true}, false, 0},
		// The equation alone holds z, so it is no part of a combination: what
		// is left is x ≤ y beside y < x.
		{"an atom of one equation alone", 3, []row{denseRow(false, 0, 1, 0, -1), denseRow(false, 0, 1, -1, 0), denseRow(true, 0, -1, 1, 0)}, []bool{true, false, false}, true, 0},
		// x = y + z, 0 ≤ z, x < y: the equation turned, z cancelled by its sign.
		{"x = y + z, 0 ≤ z, x < y", 3, []row{denseRow(false, 0, 1, -1, -1), denseRow(false, 0, 0, 0, -1), denseRow(true, 0, 1, -1, 0)}, []bool{true, false, false}, true, -1},
	} {
		lambda, ok := lpRefute(lpRows(tc.rows, tc.free))
		if ok != tc.want {
			t.Errorf("%s: refuted=%v, want %v", tc.name, ok, tc.want)
			continue
		}
		if !ok {
			continue
		}
		if !lpRefutes(lpRows(tc.rows, tc.free), lambda) {
			t.Errorf("%s: the multipliers %v do not refute", tc.name, lambda)
		}
		if tc.sign != 2 && lambda[0].sign() != tc.sign {
			t.Errorf("%s: the first row is combined at %v, want sign %d", tc.name, lambda[0], tc.sign)
		}
	}
}

// TestLpRefute_EquationsAgreeWithTheirInequalities: a system with equations
// has the answer Fourier–Motzkin gives it with each equation written as its
// two inequalities.
func TestLpRefute_EquationsAgreeWithTheirInequalities(t *testing.T) {
	rng := rand.New(rand.NewSource(20261225))
	refuted := 0
	for trial := 0; trial < 4000; trial++ {
		n := 1 + rng.Intn(5)
		m := 1 + rng.Intn(8)
		rows := make([]row, m)
		free := make([]bool, m)
		var written []row
		for i := range rows {
			coeffs := make([]int64, n)
			for j := range coeffs {
				if rng.Intn(3) > 0 {
					coeffs[j] = int64(rng.Intn(7) - 3)
				}
			}
			konst := int64(rng.Intn(9) - 4)
			free[i] = rng.Intn(3) == 0
			rows[i] = denseRow(!free[i] && rng.Intn(3) == 0, konst, coeffs...)
			written = append(written, rows[i])
			if free[i] {
				for j := range coeffs {
					coeffs[j] = -coeffs[j]
				}
				written = append(written, denseRow(false, -konst, coeffs...))
			}
		}
		_, fm := refute(n, written)
		lambda, lp := lpRefute(lpRows(rows, free))
		if fm != lp {
			t.Fatalf("trial %d: Fourier–Motzkin refutes=%v, the simplex refutes=%v, on %d rows over %d atoms", trial, fm, lp, m, n)
		}
		if lp {
			refuted++
			if len(lambda) != m || !lpRefutes(lpRows(rows, free), lambda) {
				t.Fatalf("trial %d: the multipliers %v do not refute", trial, lambda)
			}
		}
	}
	if refuted < 400 || refuted > 3600 {
		t.Errorf("%d of 4000 random systems refuted: the sample does not try both answers", refuted)
	}
}

// TestLpRefute_EquationsInRelay: a refutation that goes through atoms only
// equations hold — x ≤ a₀, a chain of equations aᵢ = aᵢ₊₁ + bᵢ, each bᵢ ≤ 0,
// and a₄₀ < x — with equations over other atoms standing beside it, each
// solved for and gone. The multipliers name the chain and nothing else.
func TestLpRefute_EquationsInRelay(t *testing.T) {
	const links, beside = 40, 300
	// The atoms: x, then a₀…a₄₀, then b₀…b₃₉, then the others.
	x, a, b, other := 0, 1, 2+links, 2+2*links
	atoms := other + 3*beside
	var rows []row
	var free []bool
	var chain []int
	put := func(inChain, equation, strict bool, konst int64, entries map[int]int64) {
		coeffs := make([]int64, atoms)
		for i, c := range entries {
			coeffs[i] = c
		}
		if inChain {
			chain = append(chain, len(rows))
		}
		rows, free = append(rows, denseRow(strict, konst, coeffs...)), append(free, equation)
	}
	rng := rand.New(rand.NewSource(3))
	for i := 0; i < beside; i++ {
		u, v, w := other+3*i, other+3*i+1, other+3*i+2
		put(false, true, false, int64(rng.Intn(5)), map[int]int64{u: 1, v: -2, w: 3})
		put(false, false, false, 0, map[int]int64{v: 1, w: -1})
	}
	put(true, false, false, 0, map[int]int64{x: 1, a: -1}) // x ≤ a₀
	for i := 0; i < links; i++ {
		put(true, true, false, 0, map[int]int64{a + i: 1, a + i + 1: -1, b + i: -1}) // aᵢ = aᵢ₊₁ + bᵢ
		put(true, false, false, 0, map[int]int64{b + i: 1})                          // bᵢ ≤ 0
	}
	put(true, false, true, 0, map[int]int64{a + links: 1, x: -1}) // a₄₀ < x
	sparse := lpRows(rows, free)
	lambda, ok := lpRefute(sparse)
	if !ok {
		t.Fatal("the simplex declined a refutation through a chain of forty equations")
	}
	if !lpRefutes(sparse, lambda) {
		t.Fatal("the multipliers do not refute")
	}
	for _, i := range chain {
		if lambda[i].isZero() {
			t.Errorf("row %d of the chain is combined at zero", i)
		}
	}
	for i, l := range lambda {
		if !l.isZero() && !slices.Contains(chain, i) {
			t.Errorf("row %d, beside the chain, is combined at %v", i, l)
		}
	}
}

// TestLpEliminate: a row loses the atom an equation is solved for and is
// held over the gcd of its entries, the atoms in order.
func TestLpEliminate(t *testing.T) {
	// 2·(4x + 6z + 2 ≤ 0) − 4·(2x − 3y + 1 = 0) = 12y + 12z ≤ 0, over 12.
	a := lpRowOf(denseRow(true, 2, 4, 0, 6), false)
	b := lpRowOf(denseRow(false, 1, 2, -3, 0), true)
	got := lpEliminate(a, b, integerOf(2), integerOf(4))
	if !slices.Equal(got.atoms, []int32{1, 2}) || len(got.coeffs) != 2 || !got.coeffs[0].isOne() || !got.coeffs[1].isOne() ||
		!got.konst.isZero() || !got.strict || got.free {
		t.Errorf("eliminated row = %+v, want y + z < 0", got)
	}
}

// TestLpRefute_RowsBesideARefutation: a refutation of three rows is found
// with a few hundred rows over other atoms standing beside it — the size
// of system the products pass hands over.
func TestLpRefute_RowsBesideARefutation(t *testing.T) {
	const atoms, beside = 120, 600
	rng := rand.New(rand.NewSource(7))
	var rows []row
	for i := 0; i < beside; i++ {
		coeffs := make([]int64, atoms)
		for k := 0; k < 6; k++ {
			coeffs[3+rng.Intn(atoms-3)] = int64(rng.Intn(9) - 4)
		}
		rows = append(rows, denseRow(false, int64(-rng.Intn(5)), coeffs...))
	}
	at := func(konst int64, strict bool, c0, c1, c2 int64) row {
		coeffs := make([]int64, atoms)
		coeffs[0], coeffs[1], coeffs[2] = c0, c1, c2
		return denseRow(strict, konst, coeffs...)
	}
	// x ≤ y, y ≤ z, z < x.
	rows = append(rows, at(0, false, 1, -1, 0), at(0, false, 0, 1, -1), at(0, true, -1, 0, 1))
	lambda, ok := lpRefute(lpRows(rows, nil))
	if !ok {
		t.Fatal("the simplex declined a refutation of three rows among six hundred")
	}
	if !lpRefutes(lpRows(rows, nil), lambda) {
		t.Fatalf("the multipliers do not refute")
	}
}

// TestLpRefute_WordsAndWideAgree: the run over machine words and the run
// over integers of any size take the same pivots, so where the first one
// ends without leaving the word they end alike: the same answer, the same
// basis, the same right-hand sides.
func TestLpRefute_WordsAndWideAgree(t *testing.T) {
	rng := rand.New(rand.NewSource(11))
	compared := 0
	for trial := 0; trial < 1500; trial++ {
		n := 1 + rng.Intn(6)
		m := 1 + rng.Intn(12)
		rows := make([]row, m)
		for i := range rows {
			coeffs := make([]int64, n)
			for j := range coeffs {
				if rng.Intn(3) > 0 {
					coeffs[j] = int64(rng.Intn(11) - 5)
				}
			}
			rows[i] = denseRow(rng.Intn(3) == 0, int64(rng.Intn(9)-4), coeffs...)
		}
		columns := lpRows(rows, nil)
		equation, atoms := lpEquations(columns)
		if atoms == 0 {
			continue
		}
		wordValues, wordDens, wordBasis, wordState := lpWords(columns, equation, atoms)
		wideValues, wideDens, wideBasis, wideState := lpWide(lpSystem(columns, equation, atoms))
		if wordState == lpOverflow {
			t.Fatalf("trial %d: coefficients below six over at most six atoms left the machine word", trial)
		}
		compared++
		if wordState != wideState {
			t.Fatalf("trial %d: the word run ends in state %d, the wide run in %d", trial, wordState, wideState)
		}
		if wordState != lpFeasible {
			continue
		}
		for i := range wideBasis {
			// The two hold an equation at different scales: the values are
			// compared as fractions.
			same := wordValues[i].mul(wideDens[i]).equal(wideValues[i].mul(wordDens[i]))
			if wordBasis[i] != wideBasis[i] || !same {
				t.Fatalf("trial %d: equation %d stands on %d at %v/%v over words, on %d at %v/%v wide",
					trial, i, wordBasis[i], wordValues[i], wordDens[i], wideBasis[i], wideValues[i], wideDens[i])
			}
		}
	}
	if compared < 1200 {
		t.Errorf("%d of 1500 systems compared: too few hold an atom", compared)
	}
}

// TestLpEliminateWords: a row loses the pivot's column and is held over
// the gcd of its entries; an entry that leaves the word is reported.
func TestLpEliminateWords(t *testing.T) {
	row := []int64{6, 4, 0, 10}
	pivot := []int64{3, 0, 2, 4}
	// 3·row − 6·pivot = (0, 12, −12, 6), over 6: (0, 2, −2, 1).
	if !lpEliminateWords(row, pivot, 3, 6) {
		t.Fatal("a small elimination left the word")
	}
	if want := []int64{0, 2, -2, 1}; !slices.Equal(row, want) {
		t.Errorf("row = %v, want %v", row, want)
	}
	const big = int64(1) << 62
	if lpEliminateWords([]int64{big, 1}, []int64{1, 0}, 4, 1) {
		t.Error("2⁶⁴ fits no word, and the elimination did not say so")
	}
}
