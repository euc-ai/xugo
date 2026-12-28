package proofcert

import (
	"encoding/binary"

	"github.com/euc-ai/xugo/core"
)

// reduce runs the steps through the kernel in order and leaves each
// theorem one step. A step that proves what an earlier step proved
// from the same assumptions gives way to it in every premise and root
// that names it, so the steps and terms only the later one used fall
// out of the roots' reach and program does not write them. A rule the
// kernel refuses here would be refused when the program is replayed.
func (t *tables) reduce(roots []int32, resolve Resolve) {
	m := machine{resolve: resolve}
	built := make([]any, len(t.nodes))
	for i := 1; i < len(t.nodes); i++ {
		n := &t.nodes[i]
		for _, a := range n.args {
			m.nodes = append(m.nodes, built[a])
		}
		built[i] = m.build(n.op, n.name, len(n.args))
	}
	thms := make([]core.ThmCert, len(t.steps))
	first := make([]int32, len(t.steps))
	proved := make(map[string][]int32, len(t.steps))
	assumed := make(map[core.Assumption]int)
	var key []byte
	for i := 1; i < len(t.steps); i++ {
		s := &t.steps[i]
		if s.a != 0 {
			s.a = first[s.a]
			m.thms = append(m.thms, thms[s.a])
		}
		if s.b != 0 {
			s.b = first[s.b]
			m.thms = append(m.thms, thms[s.b])
		}
		for _, a := range s.args {
			m.nodes = append(m.nodes, built[a])
		}
		c := m.apply(s.rule, len(s.args)/2, s.name).AsThmCert()
		// The statement's key is a digest: it says which theorems to
		// compare with and decides nothing. An assumption is one object
		// per statement and door, so its number here is exact.
		key = append(key[:0], c.AlphaKey()...)
		for _, a := range c.Assumes() {
			id, ok := assumed[a]
			if !ok {
				id = len(assumed)
				assumed[a] = id
			}
			key = binary.AppendUvarint(append(key, 0), uint64(id))
		}
		first[i] = int32(i)
		for _, j := range proved[string(key)] {
			if thms[j].AlphaEquals(c) {
				first[i] = j
				break
			}
		}
		if first[i] == int32(i) {
			thms[i] = c
			proved[string(key)] = append(proved[string(key)], int32(i))
		}
	}
	for i, r := range roots {
		roots[i] = first[r]
	}
}
