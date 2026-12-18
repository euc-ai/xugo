package main

import (
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/library/landmarks"
	"github.com/euc-ai/xugo/library/visualize"
)

// browse reads its flags in either spelling, and refuses one it does not
// take.
func TestParseBrowseArgs(t *testing.T) {
	parsed, err := parseBrowseArgs([]string{"--port", "0", "--timeout=5m", "--root", "r", "--write=w", "--landmarks", "site"})
	require.NoError(t, err)
	require.Equal(t, browseArgs{port: 0, timeout: 5 * time.Minute, root: "r", write: "w", landmarks: "site"}, parsed)
	parsed, err = parseBrowseArgs(nil)
	require.NoError(t, err)
	require.Equal(t, browsePort, parsed.port)
	_, err = parseBrowseArgs([]string{"--pages", "x"})
	require.ErrorContains(t, err, "--landmarks DIR")
}

// Where --landmarks names no directory, browse reads the site's
// directory of the module its library/proofs lies in, and none where
// that module holds no landmarks list.
func TestSiteOf(t *testing.T) {
	mod := t.TempDir()
	root := filepath.Join(mod, "library", "proofs")
	require.NoError(t, os.MkdirAll(root, 0o755))
	require.Empty(t, siteOf(root))
	site := filepath.Join(mod, "site")
	require.NoError(t, os.MkdirAll(site, 0o755))
	require.Empty(t, siteOf(root))
	require.NoError(t, os.WriteFile(filepath.Join(site, landmarks.ListFile), []byte("{}"), 0o644))
	require.Equal(t, site, siteOf(root))

	here, err := moduleRoot()
	require.NoError(t, err)
	require.Equal(t, filepath.Join(here, "site"), siteOf(filepath.Join(here, "library", "proofs")))
}

// A landmarks page links each row's member at the path a site written
// with --landmarks holds its page of its own at, and each row's words
// title that page.
func TestLandmarkPages(t *testing.T) {
	mod, err := moduleRoot()
	require.NoError(t, err)
	site := filepath.Join(mod, "site")
	list, err := landmarks.Load(site)
	require.NoError(t, err)
	titles, err := landmarkTitles(site)
	require.NoError(t, err)
	rows := 0
	for _, s := range list.Subjects {
		for _, r := range s.Rows {
			rows++
			require.Equal(t, visualize.MemberPage(r.Member), landmarks.MemberPage(r.Member), r.Member)
			require.NotEmpty(t, titles[r.Member], r.Member)
		}
	}
	require.NotZero(t, rows)
}
