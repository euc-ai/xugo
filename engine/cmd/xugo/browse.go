package main

import (
	"context"
	"fmt"
	"net"
	"net/http"
	"os"
	"os/signal"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/euc-ai/xugo/library/index"
	"github.com/euc-ai/xugo/library/landmarks"
	"github.com/euc-ai/xugo/library/visualize"
)

// browsePort is the port `xugo browse` serves on where none is asked
// for: one address to open and to keep.
const browsePort = 8717

// browseArgs are browse's own flags: the port (0 has the system pick
// one), the time with no request after which the command ends (0 for
// never), the library/proofs directory, the directory to write the site
// into in place of serving it, and the site directory whose landmarks
// list names the members given a page of their own, empty for the
// module's own (siteOf).
type browseArgs struct {
	port      int
	timeout   time.Duration
	root      string
	write     string
	landmarks string
}

// parseBrowseArgs reads browse's own flags (browseArgs).
func parseBrowseArgs(args []string) (browseArgs, error) {
	parsed := browseArgs{port: browsePort}
	value := func(i int, flag string) (string, int, bool) {
		switch {
		case args[i] == flag && i+1 < len(args):
			return args[i+1], i + 1, true
		case strings.HasPrefix(args[i], flag+"="):
			return strings.TrimPrefix(args[i], flag+"="), i, true
		}
		return "", i, false
	}
	var err error
	for i := 0; i < len(args); i++ {
		if v, next, ok := value(i, "--port"); ok {
			if parsed.port, err = strconv.Atoi(v); err != nil {
				return browseArgs{}, fmt.Errorf("bad --port: %v", err)
			}
			i = next
		} else if v, next, ok := value(i, "--timeout"); ok {
			if parsed.timeout, err = time.ParseDuration(v); err != nil {
				return browseArgs{}, fmt.Errorf("bad --timeout: %v", err)
			}
			i = next
		} else if v, next, ok := value(i, "--root"); ok {
			parsed.root, i = v, next
		} else if v, next, ok := value(i, "--write"); ok {
			parsed.write, i = v, next
		} else if v, next, ok := value(i, "--landmarks"); ok {
			parsed.landmarks, i = v, next
		} else {
			return browseArgs{}, fmt.Errorf("browse: unknown argument %q — browse takes --port N, --timeout D, --root DIR, --write DIR and --landmarks DIR", args[i])
		}
	}
	return parsed, nil
}

// siteOf is the site's directory of the module a library/proofs
// directory lies in, the one browse reads where --landmarks names none:
// <module>/site, where it holds a landmarks list, and empty where it
// holds none.
func siteOf(root string) string {
	dir := filepath.Join(root, "..", "..", "site")
	if _, err := os.Stat(filepath.Join(dir, landmarks.ListFile)); os.IsNotExist(err) {
		return ""
	}
	return dir
}

// landmarkTitles are the members a site's landmarks list names, each
// with what its row says it is: the members a site written gives a page
// of their own (visualize.Site.Own).
func landmarkTitles(site string) (map[string]string, error) {
	list, err := landmarks.Load(site)
	if err != nil {
		return nil, err
	}
	titles := map[string]string{}
	for _, s := range list.Subjects {
		for _, r := range s.Rows {
			if _, held := titles[r.Member]; !held {
				titles[r.Member] = r.What
			}
		}
	}
	return titles, nil
}

// BrowseOutput is the line `xugo browse` prints once it serves: the
// address to open, and the size of the corpus it serves.
type BrowseOutput struct {
	Status   string `json:"status"`
	URL      string `json:"url"`
	Families int    `json:"families"`
	Members  int    `json:"members"`
}

// BrowseWritten is the line `xugo browse --write` prints: the directory
// the site is written into, and the size of the site and of the corpus.
type BrowseWritten struct {
	Status   string `json:"status"`
	Dir      string `json:"dir"`
	Files    int    `json:"files"`
	Bytes    int64  `json:"bytes"`
	Families int    `json:"families"`
	Members  int    `json:"members"`
}

// cmdBrowse serves the corpus to browse (library/visualize.Site): the
// family graph, any member's graph drawn as it is asked for, and a
// search of the members, on this machine alone.
//
//	xugo browse [--port N] [--timeout D] [--root DIR] [--landmarks DIR]
//	xugo browse --write DIR [--root DIR] [--landmarks DIR]
//
// It reads the corpus, prints the address it serves at as a line of
// JSON, and serves until it is interrupted — or, with --timeout, until
// no page has been asked for that long. With --write it serves nothing:
// it writes the same site into DIR, every member's page with it, to be
// published as the files they are. --root DIR names the library/proofs
// directory when the working directory is not under the module.
// --landmarks DIR names the site's directory, whose landmarks.json lists
// the members given a page of their own, titled as their rows say
// (visualize.Site.Own), and whose narrative/ holds the narratives of the
// members whose page shows one (visualize.Site.Narratives). Without it
// the directory is the module's own site/, where there is one (siteOf).
// A landmarks list or a narrative the corpus refuses ends the command.
func cmdBrowse(args []string) {
	parsed, err := parseBrowseArgs(args)
	if err != nil {
		fatal("%v", err)
	}
	port, timeout, root, write := parsed.port, parsed.timeout, parsed.root, parsed.write
	if root == "" {
		mod, err := moduleRoot()
		if err != nil {
			fatal("browse: %v (pass --root, the library/proofs directory)", err)
		}
		root = filepath.Join(mod, "library", "proofs")
	}
	corpus, err := index.Load(root)
	if err != nil {
		fatal("browse: %v", err)
	}
	siteDir := parsed.landmarks
	if siteDir == "" {
		siteDir = siteOf(root)
	}
	own := func(site *visualize.Site) *visualize.Site {
		if siteDir == "" {
			return site
		}
		titles, err := landmarkTitles(siteDir)
		if err == nil {
			err = site.Own(titles)
		}
		if err == nil {
			err = site.Narratives(filepath.Join(siteDir, visualize.NarrativeDir))
		}
		if err != nil {
			fatal("browse: the site's directory %s (--landmarks): %v", siteDir, err)
		}
		return site
	}
	if write != "" {
		size, err := own(visualize.NewSite(corpus, "xugo browse --write")).Write(write)
		if err != nil {
			fatal("browse: %v", err)
		}
		writeJSON(BrowseWritten{Status: "written", Dir: write, Files: size.Files, Bytes: size.Bytes,
			Families: len(corpus.Families), Members: len(corpus.Members)})
		return
	}
	ln, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", port))
	if err != nil {
		fatal("browse: %v (another port: xugo browse --port N; 0 has the system pick one)", err)
	}

	server := &http.Server{}
	stop := func(why string) {
		fmt.Fprintf(os.Stderr, "xugo browse: %s, shutting down\n", why)
		ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		server.Shutdown(ctx)
	}
	site := own(visualize.NewSite(corpus, "xugo browse"))
	server.Handler = site
	if timeout > 0 {
		var mu sync.Mutex
		idle := time.AfterFunc(timeout, func() { stop(fmt.Sprintf("no page asked for in %s", timeout)) })
		server.Handler = http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			mu.Lock()
			idle.Reset(timeout)
			mu.Unlock()
			site.ServeHTTP(w, r)
		})
	}

	writeJSON(BrowseOutput{
		Status:   "listening",
		URL:      fmt.Sprintf("http://127.0.0.1:%d/", ln.Addr().(*net.TCPAddr).Port),
		Families: len(corpus.Families),
		Members:  len(corpus.Members),
	})

	signals := make(chan os.Signal, 1)
	signal.Notify(signals, syscall.SIGINT, syscall.SIGTERM)
	go func() { stop(fmt.Sprintf("%s received", <-signals)) }()

	if err := server.Serve(ln); err != nil && err != http.ErrServerClosed {
		fatal("browse: %v", err)
	}
}
