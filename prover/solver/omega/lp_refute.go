package omega

import (
	"math"
	"math/bits"
	"slices"
)

// The Farkas question by elimination and a simplex — the decision a model
// with many rows asks. refute answers the same question by Fourier–Motzkin,
// which eliminates the unknowns one at a time and pays for every row a
// round multiplies out: a system of a few hundred rows over a hundred
// unknowns trips its fuses, and a combination of three of those rows is
// then not found. The products pass hands such a system over — the
// context's rows beside every pairwise product of its inequalities and
// every equation at the cofactors in sight (real_products.go) — and wants
// the few of those a refutation combines. The method here is complete for
// it at any number of rows: a combination that exists is found whatever
// stands beside it, so adding rows to a system never loses a refutation.
//
// The question. A row is `Σ coeffs[i]·xᵢ + konst ⋈ 0`, an inequality or an
// equation. A refutation is multipliers over the rows — λ ≥ 0 at an
// inequality, either sign at an equation — with `Σ λᵣ·coeffsᵣ = 0` and an
// infeasible constant: `Σ λᵣ·konstᵣ > 0`, or `= 0` with a strict row among
// the ones combined.
//
// It is answered in three steps (lpRefute).
//
// The equations first, by elimination (lpReduce). An equation is solved
// for one of its atoms and that atom is taken out of every other row, the
// equation leaving with it; an atom no combination can cancel takes the
// rows that hold it out. The rows are held sparse, an equation of the
// products model has a handful of atoms, and most of what an equation's
// multiple brings is an atom only another multiple holds: hundreds of
// equations go in a few thousand entries rewritten. What is left is
// inequalities over the atoms the equations did not solve for.
//
// Then the inequalities, by the first phase of the simplex method
// (lpSimplex). With σᵣ = 1 at a strict row and 0 elsewhere a refutation is
//
//	Σ λᵣ·coeffsᵣ = 0,   Σ λᵣ·konstᵣ ≥ 0,   Σ λᵣ·(konstᵣ + σᵣ) ≥ 1,   λ ≥ 0,
//
// the last one a normalization (a refutation scales): a feasibility
// question in λ, one equation an unknown of the rows and two more. Each
// equation starts on an artificial variable, and their sum is driven to
// zero or shown positive at an optimum.
//
// Last the multipliers, over the rows as they were given (lpCombine). The
// rows the simplex combines, and the equations each was reduced by, hold a
// refutation between them; the simplex is run once more on those rows
// alone, an equation standing in it twice, the second time with its signs
// turned, and its multiplier the difference of the two. So the elimination
// keeps no account of what it multiplied by what.
//
// Exactness. No entry is rounded. The elimination works in integers of any
// size, each row over the gcd of its entries. The tableau is kept in
// integers: an equation is held up to a positive scale, which neither the
// sign of a reduced cost nor the ratio test reads. Over machine words
// (lpWords) each equation has a scale of its own — a pivot on p in row r
// replaces row i, where it holds the entering column at f, by `p·rowᵢ −
// f·rowᵣ` over the gcd of its entries, and touches no row that does not
// hold the column. The first entry that does not fit a word sends the
// question, from its start, to the same method over integers of any size
// and one common denominator (lpWide, Edmonds' integer pivoting: `(a·p −
// f·b) / den`, the division exact). The two read the same signs and the
// same ratios, so they take the same pivots.
//
// Termination. The entering variable is the first one whose reduced cost
// is negative and the leaving one, among the rows the ratio test ties, the
// first in a fixed order (Bland's rule), so no basis recurs. An artificial
// that leaves the basis is dropped. lpWorkBudget bounds the entries
// rewritten, by the elimination and by a run of the simplex each — a
// counter and not a clock, so a decline is the same on every run; a
// healthy question is orders of magnitude below it.

// lpWorkBudget bounds the entries the elimination of one lpRefute call
// rewrites, and those a run of its simplex does.
const lpWorkBudget = 1 << 28

// lpRow is a row of the question, `Σ coeffs[k]·x(atoms[k]) + konst ⋈ 0`:
// the atoms it holds in ascending order and its coefficient at each, none
// zero. free marks an equation `… = 0`, combined at a multiplier of either
// sign; any other row is `≤ 0`, or `< 0` where strict.
type lpRow struct {
	atoms  []int32
	coeffs []_Integer
	konst  _Integer
	strict bool
	free   bool
}

// lpRowOf is r as an lpRow, an equation where free.
func lpRowOf(r row, free bool) lpRow {
	out := lpRow{konst: r.konst, strict: r.strict, free: free}
	for j := 0; j < r.coeffs.len(); j++ {
		if r.coeffs.sign(j) != 0 {
			out.atoms = append(out.atoms, int32(j))
			out.coeffs = append(out.coeffs, r.coeffs.at(j))
		}
	}
	return out
}

// contradicts is the sign of the multiplier at which a row with no atom is
// a contradiction by itself, 0 where the row holds an atom or is none.
func (r lpRow) contradicts() int {
	switch {
	case len(r.atoms) != 0:
		return 0
	case row{konst: r.konst, strict: r.strict}.infeasibleConst():
		return 1
	case r.free && r.konst.sign() < 0:
		return -1
	}
	return 0
}

// lpRefute decides whether a combination of rows has zero coefficients and
// an infeasible constant, and returns the multipliers, one a row, in whole
// numbers: none negative but an equation's. It answers what refute answers
// with an equation given as its two inequalities, and declines only where
// no combination exists or lpWorkBudget is spent.
func lpRefute(rows []lpRow) (lambda []_Integer, ok bool) {
	for i, r := range rows {
		if sign := r.contradicts(); sign != 0 {
			lambda = make([]_Integer, len(rows))
			lambda[i] = integerOf(int64(sign))
			return lambda, true
		}
	}
	support, ok := lpReduce(rows)
	if !ok {
		return nil, false
	}
	lambda, ok = lpCombine(rows, support)
	if !ok {
		return nil, false
	}
	if !lpRefutes(rows, lambda) {
		panic("omega: the simplex's multipliers do not combine the rows into a contradiction")
	}
	return lambda, true
}

// lpWork is a row as the elimination has it: reduced so far, live or out,
// and the equations it has been reduced by, a bit each.
type lpWork struct {
	lpRow
	live bool
	used []uint64
}

// lpReduce eliminates the equations and decides what is left: support is
// the rows, as given, that hold a refutation between them — the rows the
// simplex combines and the equations they were reduced by. ok=false where
// no combination exists or lpWorkBudget is spent.
//
// An equation is solved for the atom of its own that the fewest live rows
// hold, and every other row that holds the atom has it taken out: row i
// becomes `|p|·rowᵢ − sgn(p)·c·equation`, p and c the two coefficients at
// the atom, a positive multiple of itself and a multiple of the equation,
// so a combination of reduced rows is one of the rows as given. Between
// two eliminations the rows no combination can hold leave: an atom's
// column cancels in none where the live rows that hold it are
// inequalities whose coefficients there have one sign, or are one
// equation alone.
func lpReduce(rows []lpRow) (support []int, ok bool) {
	nAtoms := 0
	var equations []int
	bit := make([]int, len(rows))
	for i, r := range rows {
		if n := len(r.atoms); n > 0 && int(r.atoms[n-1]) >= nAtoms {
			nAtoms = int(r.atoms[n-1]) + 1
		}
		if r.free {
			bit[i] = len(equations)
			equations = append(equations, i)
		}
	}
	work := make([]lpWork, len(rows))
	holders := make([][]int32, nAtoms)
	// The live holders of each atom: inequalities by the sign of their
	// coefficient, and equations.
	pos, neg, both := make([]int32, nAtoms), make([]int32, nAtoms), make([]int32, nAtoms)
	stuck := func(a int32) bool {
		switch both[a] {
		case 0:
			return (pos[a] == 0) != (neg[a] == 0)
		case 1:
			return pos[a] == 0 && neg[a] == 0
		}
		return false
	}
	var queue []int32
	count := func(w *lpWork, by int32) {
		for k, a := range w.atoms {
			switch {
			case w.free:
				both[a] += by
			case w.coeffs[k].sign() > 0:
				pos[a] += by
			default:
				neg[a] += by
			}
		}
	}
	// recount is count over a change of w's entries: the atoms that have
	// become stuck are queued.
	recount := func(w *lpWork, by int32) {
		count(w, by)
		for _, a := range w.atoms {
			if stuck(a) {
				queue = append(queue, a)
			}
		}
	}
	for i, r := range rows {
		work[i] = lpWork{lpRow: r, live: len(r.atoms) > 0}
		if !work[i].live {
			continue
		}
		count(&work[i], 1)
		for _, a := range r.atoms {
			holders[a] = append(holders[a], int32(i))
		}
	}
	for a := range holders {
		if stuck(int32(a)) {
			queue = append(queue, int32(a))
		}
	}
	prune := func() {
		for len(queue) > 0 {
			a := queue[len(queue)-1]
			queue = queue[:len(queue)-1]
			if !stuck(a) {
				continue
			}
			for _, i := range holders[a] {
				w := &work[i]
				if !w.live {
					continue
				}
				if _, held := slices.BinarySearch(w.atoms, a); !held {
					continue
				}
				w.live = false
				recount(w, -1)
			}
		}
	}
	supportOf := func(i int) []int {
		out := []int{i}
		for word, set := range work[i].used {
			for ; set != 0; set &= set - 1 {
				out = append(out, equations[word*64+bits.TrailingZeros64(set)])
			}
		}
		slices.Sort(out)
		return out
	}

	spent := 0
	next := 0
	for {
		prune()
		for next < len(equations) && !work[equations[next]].live {
			next++
		}
		if next == len(equations) {
			break
		}
		f := equations[next]
		eq := &work[f]
		at := 0
		for k, a := range eq.atoms {
			best := eq.atoms[at]
			if pos[a]+neg[a]+both[a] < pos[best]+neg[best]+both[best] {
				at = k
			}
		}
		atom, p := eq.atoms[at], eq.coeffs[at]
		scale, turn := p, 1
		if p.sign() < 0 {
			scale, turn = p.neg(), -1
		}
		for _, i32 := range holders[atom] {
			i := int(i32)
			w := &work[i]
			if i == f || !w.live {
				continue
			}
			k, held := slices.BinarySearch(w.atoms, atom)
			if !held {
				continue
			}
			spent += len(w.atoms) + len(eq.atoms)
			if spent > lpWorkBudget {
				return nil, false
			}
			by := w.coeffs[k]
			if turn < 0 {
				by = by.neg()
			}
			reduced := lpEliminate(w.lpRow, eq.lpRow, scale, by)
			recount(w, -1)
			before := w.atoms
			w.atoms, w.coeffs, w.konst = reduced.atoms, reduced.coeffs, reduced.konst
			if w.used == nil {
				w.used = make([]uint64, (len(equations)+63)/64)
			}
			for word, set := range eq.used {
				w.used[word] |= set
			}
			w.used[bit[f]/64] |= 1 << (bit[f] % 64)
			if len(w.atoms) == 0 {
				w.live = false
				if w.contradicts() != 0 {
					return supportOf(i), true
				}
				continue
			}
			recount(w, 1)
			for _, a := range w.atoms {
				if _, was := slices.BinarySearch(before, a); !was {
					holders[a] = append(holders[a], i32)
				}
			}
		}
		eq.live = false
		recount(eq, -1)
	}

	var left []int
	var columns []lpRow
	for i := range work {
		if work[i].live {
			left = append(left, i)
			columns = append(columns, work[i].lpRow)
		}
	}
	multipliers, ok := lpSimplex(columns)
	if !ok {
		return nil, false
	}
	in := map[int]bool{}
	for k, m := range multipliers {
		if m.isZero() {
			continue
		}
		for _, i := range supportOf(left[k]) {
			in[i] = true
		}
	}
	for i := range in {
		support = append(support, i)
	}
	slices.Sort(support)
	return support, true
}

// lpEliminate is `scale·a − by·b` over the gcd of its entries, scale
// positive: the row a with every atom gone at which scale·a and by·b
// agree.
func lpEliminate(a, b lpRow, scale, by _Integer) lpRow {
	out := lpRow{strict: a.strict, free: a.free}
	out.atoms = make([]int32, 0, len(a.atoms)+len(b.atoms))
	out.coeffs = make([]_Integer, 0, len(a.atoms)+len(b.atoms))
	var g _Integer
	put := func(atom int32, c _Integer) {
		if c.isZero() {
			return
		}
		out.atoms, out.coeffs = append(out.atoms, atom), append(out.coeffs, c)
		if !g.isOne() {
			g = g.gcd(c)
		}
	}
	i, j := 0, 0
	for i < len(a.atoms) || j < len(b.atoms) {
		switch {
		case j == len(b.atoms) || (i < len(a.atoms) && a.atoms[i] < b.atoms[j]):
			put(a.atoms[i], scale.mul(a.coeffs[i]))
			i++
		case i == len(a.atoms) || b.atoms[j] < a.atoms[i]:
			put(b.atoms[j], by.mul(b.coeffs[j]).neg())
			j++
		default:
			put(a.atoms[i], scale.mul(a.coeffs[i]).sub(by.mul(b.coeffs[j])))
			i++
			j++
		}
	}
	out.konst = scale.mul(a.konst).sub(by.mul(b.konst))
	if !g.isOne() {
		g = g.gcd(out.konst)
	}
	if g.sign() > 0 && !g.isOne() {
		for k, c := range out.coeffs {
			out.coeffs[k], _ = c.divMod(g)
		}
		out.konst, _ = out.konst.divMod(g)
	}
	return out
}

// lpCombine is the multipliers of a refutation among the rows support
// names, one a row of rows: the simplex on those rows as they were given,
// an equation standing in it twice, the second time with its signs
// turned, and its multiplier the difference of the two. ok=false where
// lpWorkBudget is spent.
func lpCombine(rows []lpRow, support []int) (lambda []_Integer, ok bool) {
	var columns []lpRow
	var origin []int
	var turned []bool
	for _, i := range support {
		r := rows[i]
		r.free = false
		columns, origin, turned = append(columns, r), append(origin, i), append(turned, false)
		if !rows[i].free {
			continue
		}
		back := lpRow{atoms: r.atoms, coeffs: make([]_Integer, len(r.coeffs)), konst: r.konst.neg()}
		for k, c := range r.coeffs {
			back.coeffs[k] = c.neg()
		}
		columns, origin, turned = append(columns, back), append(origin, i), append(turned, true)
	}
	multipliers, ok := lpSimplex(columns)
	if !ok {
		return nil, false
	}
	lambda = make([]_Integer, len(rows))
	for k, m := range multipliers {
		if turned[k] {
			m = m.neg()
		}
		lambda[origin[k]] = lambda[origin[k]].add(m)
	}
	common := _Integer{}
	for _, l := range lambda {
		common = common.gcd(l)
	}
	if common.sign() > 0 && !common.isOne() {
		for i, l := range lambda {
			if !l.isZero() {
				lambda[i], _ = l.divMod(common)
			}
		}
	}
	return lambda, true
}

// lpSimplex decides the question for inequalities alone — every column a
// row combined at a multiplier that is not negative — and returns the
// multipliers of a refutation, one a column, in whole numbers. ok=false
// where no combination exists or lpWorkBudget is spent.
func lpSimplex(columns []lpRow) (multipliers []_Integer, ok bool) {
	if len(columns) == 0 {
		return nil, false
	}
	equation, n := lpEquations(columns)
	values, dens, basis, state := lpWords(columns, equation, n)
	if state == lpOverflow {
		values, dens, basis, state = lpWide(lpSystem(columns, equation, n))
	}
	if state != lpFeasible {
		return nil, false
	}
	// Every artificial is at zero: a column's multiplier is the right-hand
	// side of the equation that stands on it over that equation's scale,
	// and a refutation's own scale takes the multipliers to whole numbers.
	scale := integerOne
	for i, k := range basis {
		if k >= 0 && k < len(columns) && !values[i].isZero() {
			g := scale.gcd(dens[i])
			q, _ := dens[i].divMod(g)
			scale = scale.mul(q)
		}
	}
	multipliers = make([]_Integer, len(columns))
	for i, k := range basis {
		if k < 0 || k >= len(columns) || values[i].isZero() {
			continue
		}
		q, _ := scale.divMod(dens[i])
		multipliers[k] = values[i].mul(q)
	}
	return multipliers, true
}

// lpEquations numbers the atoms the columns hold: equation[a] is the
// tableau equation written for atom a, -1 where no column holds it, and n
// the number of them.
func lpEquations(columns []lpRow) (equation []int32, n int) {
	for _, c := range columns {
		if k := len(c.atoms); k > 0 && int(c.atoms[k-1]) >= len(equation) {
			equation = append(equation, make([]int32, int(c.atoms[k-1])+1-len(equation))...)
		}
	}
	held := make([]bool, len(equation))
	for _, c := range columns {
		for _, a := range c.atoms {
			held[a] = true
		}
	}
	for a := range equation {
		equation[a] = -1
		if held[a] {
			equation[a] = int32(n)
			n++
		}
	}
	return equation, n
}

// lpSystem is the starting tableau of the question over the columns, n
// atoms among them numbered by equation. The equations: one an atom, then
// the constant's sign, then the normalization. The variables: one a
// column, then the slack of each of the last two equations. The last
// column is the right-hand side, the last row the cost: minus the sum of
// the equations, each of which stands on its artificial.
func lpSystem(columns []lpRow, equation []int32, n int) [][]_Integer {
	nc, nv := n+2, len(columns)+2
	t := make([][]_Integer, nc+1)
	for i := range t {
		t[i] = make([]_Integer, nv+1)
	}
	for k, c := range columns {
		for e, a := range c.atoms {
			t[equation[a]][k] = c.coeffs[e]
		}
		t[nc-2][k] = c.konst
		t[nc-1][k] = c.konst
		if c.strict {
			t[nc-1][k] = c.konst.add(integerOne)
		}
	}
	t[nc-2][nv-2] = integerOf(-1)
	t[nc-1][nv-1] = integerOf(-1)
	t[nc-1][nv] = integerOne
	for i := 0; i < nc; i++ {
		for j := range t[nc] {
			t[nc][j] = t[nc][j].sub(t[i][j])
		}
	}
	return t
}

// The ways a run of the simplex ends.
const (
	lpFeasible   = iota // the artificials are at zero: a combination exists
	lpInfeasible        // an optimum leaves one above zero, or the budget is spent
	lpOverflow          // an entry left the machine word (lpWords only)
)

// lpWide runs the first phase on the tableau t — the equations, then the
// cost row; the variables, then the right-hand side — over integers of any
// size. At the end equation i stands on the variable basis[i], -1 for its
// artificial, at the value values[i] / dens[i].
func lpWide(start [][]_Integer) (values, dens []_Integer, basis []int, state int) {
	t := make([][]_Integer, len(start))
	for i := range start {
		t[i] = slices.Clone(start[i])
	}
	nc, nv := len(t)-1, len(t[0])-1
	rhs := nv
	basis = make([]int, nc)
	for i := range basis {
		basis[i] = -1
	}
	den := integerOne
	work := 0
	for t[nc][rhs].sign() < 0 {
		c := -1
		for k := 0; k < nv; k++ {
			if t[nc][k].sign() < 0 {
				c = k
				break
			}
		}
		if c < 0 {
			return nil, nil, nil, lpInfeasible // the optimum leaves an artificial above zero
		}
		r := -1
		for i := 0; i < nc; i++ {
			if t[i][c].sign() <= 0 {
				continue
			}
			if r < 0 {
				r = i
				continue
			}
			// rhsᵢ/tᵢ against rhsᵣ/tᵣ, the denominators positive.
			switch t[i][rhs].mul(t[r][c]).cmp(t[r][rhs].mul(t[i][c])) {
			case -1:
				r = i
			case 0:
				if lpLeavesFirst(basis[i], i, basis[r], r) {
					r = i
				}
			}
		}
		if r < 0 {
			panic("omega: a simplex column of negative cost has no positive entry — the sum of the artificials would be unbounded below")
		}
		work += (nc + 1) * (nv + 1)
		if work > lpWorkBudget {
			return nil, nil, nil, lpInfeasible
		}
		lpPivot(t, r, c, den)
		den = t[r][c]
		basis[r] = c
	}
	values, dens = make([]_Integer, nc), make([]_Integer, nc)
	for i := range values {
		values[i], dens[i] = t[i][rhs], den
	}
	return values, dens, basis, lpFeasible
}

// lpLeavesFirst orders the variables two tied rows stand on: an artificial
// before a variable of the system, the artificials by their equation and
// the others by their index.
func lpLeavesFirst(a, rowA, b, rowB int) bool {
	switch {
	case a < 0 && b < 0:
		return rowA < rowB
	case a < 0:
		return true
	case b < 0:
		return false
	}
	return a < b
}

// lpPivot makes column c the unit column of row r: every other row loses
// its entry there, the tableau going from the denominator den to t[r][c].
func lpPivot(t [][]_Integer, r, c int, den _Integer) {
	p := t[r][c]
	pivotRow := t[r]
	same := p.equal(den)
	for i := range t {
		if i == r {
			continue
		}
		row := t[i]
		f := row[c]
		if f.isZero() {
			if same {
				continue
			}
			for j, a := range row {
				if !a.isZero() {
					row[j] = lpExact(a.mul(p), den)
				}
			}
			continue
		}
		for j, a := range row {
			b := pivotRow[j]
			if a.isZero() && b.isZero() {
				continue
			}
			v := a.mul(p)
			if !b.isZero() {
				v = v.sub(f.mul(b))
			}
			row[j] = lpExact(v, den)
		}
	}
}

// lpExact is a / den, which integer pivoting makes exact.
func lpExact(a, den _Integer) _Integer {
	if den.isOne() || a.isZero() {
		return a
	}
	q, rem := a.divMod(den)
	if !rem.isZero() {
		panic("omega: an integer pivot left a remainder")
	}
	return q
}

// lpRefutes checks multipliers against the rows: none negative but an
// equation's, the coefficients cancelled, the constant infeasible.
func lpRefutes(rows []lpRow, lambda []_Integer) bool {
	var sum []_Integer
	var konst _Integer
	strict := false
	for i, l := range lambda {
		if l.isZero() {
			continue
		}
		r := rows[i]
		if l.sign() < 0 && !r.free {
			return false
		}
		for k, a := range r.atoms {
			if int(a) >= len(sum) {
				sum = append(sum, make([]_Integer, int(a)+1-len(sum))...)
			}
			sum[a] = sum[a].add(l.mul(r.coeffs[k]))
		}
		konst = konst.add(l.mul(r.konst))
		strict = strict || r.strict
	}
	for _, s := range sum {
		if !s.isZero() {
			return false
		}
	}
	return row{konst: konst, strict: strict}.infeasibleConst()
}

// lpWords runs the first phase over machine words, each equation at a
// scale of its own: the pivots lpWide takes, while every entry fits a
// word, and lpOverflow at the first that does not. The results read as
// lpWide's.
func lpWords(columns []lpRow, equation []int32, n int) (values, dens []_Integer, basis []int, state int) {
	nc, nv := n+2, len(columns)+2
	rhs := nv
	width := nv + 1
	flat := make([]int64, (nc+1)*width)
	t := make([][]int64, nc+1)
	for i := range t {
		t[i] = flat[i*width : (i+1)*width]
	}
	for k, c := range columns {
		for e, a := range c.atoms {
			if c.coeffs[e].wide != nil {
				return nil, nil, nil, lpOverflow
			}
			t[equation[a]][k] = c.coeffs[e].word
		}
		if c.konst.wide != nil || c.konst.word == math.MaxInt64 {
			return nil, nil, nil, lpOverflow
		}
		t[nc-2][k] = c.konst.word
		t[nc-1][k] = c.konst.word
		if c.strict {
			t[nc-1][k]++
		}
	}
	t[nc-2][nv-2] = -1
	t[nc-1][nv-1] = -1
	t[nc-1][rhs] = 1
	for i := 0; i < nc; i++ {
		for j, e := range t[i] {
			sum, ok := lpAddWord(t[nc][j], -e)
			if !ok {
				return nil, nil, nil, lpOverflow
			}
			t[nc][j] = sum
		}
	}
	basis = make([]int, nc)
	for i := range basis {
		basis[i] = -1
	}
	work := 0
	for t[nc][rhs] < 0 {
		c := -1
		for k := 0; k < nv; k++ {
			if t[nc][k] < 0 {
				c = k
				break
			}
		}
		if c < 0 {
			return nil, nil, nil, lpInfeasible
		}
		r := -1
		for i := 0; i < nc; i++ {
			if t[i][c] <= 0 {
				continue
			}
			if r < 0 {
				r = i
				continue
			}
			switch lpCompareProducts(t[i][rhs], t[r][c], t[r][rhs], t[i][c]) {
			case -1:
				r = i
			case 0:
				if lpLeavesFirst(basis[i], i, basis[r], r) {
					r = i
				}
			}
		}
		if r < 0 {
			panic("omega: a simplex column of negative cost has no positive entry — the sum of the artificials would be unbounded below")
		}
		p := t[r][c]
		pivotRow := t[r]
		for i := range t {
			if i == r || t[i][c] == 0 {
				continue
			}
			work += width
			if work > lpWorkBudget {
				return nil, nil, nil, lpInfeasible
			}
			if !lpEliminateWords(t[i], pivotRow, p, t[i][c]) {
				return nil, nil, nil, lpOverflow
			}
		}
		basis[r] = c
	}
	values, dens = make([]_Integer, nc), make([]_Integer, nc)
	for i, k := range basis {
		values[i] = integerOf(t[i][rhs])
		dens[i] = integerOne
		if k >= 0 {
			dens[i] = integerOf(t[i][k])
		}
	}
	return values, dens, basis, lpFeasible
}

// lpEliminateWords replaces row by `p·row − f·pivotRow` over the gcd of
// its entries, p positive: the row at a scale of its own with the pivot's
// column gone. ok=false where an entry leaves the word.
func lpEliminateWords(row, pivotRow []int64, p, f int64) bool {
	var g uint64
	for j, a := range row {
		b := pivotRow[j]
		if a == 0 && b == 0 {
			continue
		}
		x, ok1 := mulWord(a, p)
		y, ok2 := mulWord(f, b)
		if !ok1 || !ok2 {
			return false
		}
		v, ok := lpAddWord(x, -y)
		if !ok || y == math.MinInt64 {
			return false
		}
		row[j] = v
		if v != 0 && g != 1 {
			g = lpGcdWord(g, magnitude(v))
		}
	}
	if g > 1 {
		d := int64(g)
		for j, v := range row {
			if v != 0 {
				row[j] = v / d
			}
		}
	}
	return true
}

// lpAddWord is a + b, ok=false where the sum leaves the word.
func lpAddWord(a, b int64) (int64, bool) {
	sum := a + b
	if (a > 0 && b > 0 && sum <= 0) || (a < 0 && b < 0 && sum >= 0) {
		return 0, false
	}
	return sum, true
}

// lpGcdWord is the greatest common divisor of a and b, a where b is 0.
func lpGcdWord(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// lpProduct is a·b as a sign and a double-word magnitude.
func lpProduct(a, b int64) (neg bool, hi, lo uint64) {
	hi, lo = bits.Mul64(magnitude(a), magnitude(b))
	return (a < 0) != (b < 0) && (hi != 0 || lo != 0), hi, lo
}

// lpCompareProducts compares a·b with c·d.
func lpCompareProducts(a, b, c, d int64) int {
	xn, xh, xl := lpProduct(a, b)
	yn, yh, yl := lpProduct(c, d)
	switch {
	case xn && !yn:
		return -1
	case !xn && yn:
		return 1
	}
	cmp := 0
	switch {
	case xh != yh:
		if xh < yh {
			cmp = -1
		} else {
			cmp = 1
		}
	case xl != yl:
		if xl < yl {
			cmp = -1
		} else {
			cmp = 1
		}
	}
	if xn {
		return -cmp
	}
	return cmp
}
