// corpus.go — the chapters this command links: all of them. It is the
// one file of the command that imports a chapter, and holds nothing
// else, because gen_family_bootstrap builds the command with this file
// replaced by one that imports the families it was given.

package main

import _ "github.com/euc-ai/xugo/library/proofs" // register the corpus
