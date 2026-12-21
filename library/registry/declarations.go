//go:build xugo_declarations

package registry

import "github.com/euc-ai/xugo/ext"

// The prooflink overlay leaves the original proof in an unreachable
// expression inside the second argument. Go still checks its names,
// imports and initialization dependencies. No proof runs at registration.
func (f *Family) DeclareTheorem(statement any, _ func(), sectionConsts ...ext.Term) BuildSpec {
	return declaration("Theorem", statement, sectionConsts)
}

func (f *Family) DeclareSections(statement any, _ func(), sectionConsts ...ext.Term) BuildSpec {
	return declaration("Sections", statement, sectionConsts)
}

func declaration(verb string, statement any, sectionConsts []ext.Term) BuildSpec {
	spec := headlineSpec(verb, statement)
	spec.HeadlineConsts = sectionConsts
	spec.declaration = true
	return spec
}

// DeclareLaw preserves the predicate dependency contributed by Law.
func (s *Structure) DeclareLaw(body any, _ func()) BuildSpec {
	spec := declaration("Theorem", s.Statement(body), nil)
	if s.ProofEntry != nil {
		spec.Deps = []EntryLike{s.ProofEntry}
	}
	return spec
}

func (e *ProofEntry) DeclareLaw(body any, omitted func()) BuildSpec {
	return e.predicateLaws("Law", "state its laws through the structure's own Law").DeclareLaw(body, omitted)
}
