// type_alias_lint_test.go — a chapter's type alias and the corpus's
// other names.
//
// A type position reads three kinds of name: a type's, a structure's
// (a bundle binder) and a chapter's type alias (ext/dsl/typealias.go).
// A declaration refuses the name of a type or a constant registered
// before it (registry.Family.WithTypeAlias), and the mint doors refuse
// a type under an alias's name. A constant registered after the alias
// passes both; this gate holds the whole corpus, once every chapter
// has registered, to one meaning a name.
package gates

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/library/registry"
)

func TestLintTypeAliasNames(t *testing.T) {
	mgr := registry.GetConstMetaManager()
	declared := map[string]string{}
	for _, f := range registry.Families() {
		for _, alias := range f.TypeAliases() {
			if home, twice := declared[alias.Name]; twice {
				t.Errorf("%s and %s both declare the type alias %s", home, f.Name, alias.Name)
			}
			declared[alias.Name] = f.Name
			if _, taken := mgr.LoadConstMeta(core.TermName(alias.Name)); taken {
				t.Errorf("%s declares the type alias %s, and %s is a constant of the corpus: name one of them otherwise",
					f.Name, alias.Head(), alias.Name)
			}
			if _, minted := mgr.TypeArity(alias.Name); minted {
				t.Errorf("%s declares the type alias %s, and %s is a type of the corpus: name one of them otherwise",
					f.Name, alias.Head(), alias.Name)
			}
		}
	}
}
