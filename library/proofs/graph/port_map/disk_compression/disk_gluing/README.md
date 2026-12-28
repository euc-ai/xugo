# disk_gluing — gluing an uncrossed web into disks and windowing the pieces

The chapter ends the polygon half of the disk compression. It writes the value of a straight web as a sum of disks, and with that gives a port map the patch expansion, one exact expansion of its boundary value that the later families read.

A web over the N-gon at width w, as `polygon_web` defines it, is straight at the thickness $k = \lfloor w/(N^2 + 1) \rfloor$ when no two chords at least k bits wide cross. `DiskGluing` writes the value of such a web of cost C, at every boundary word, as an exact sum of bounded disk pieces, the boundary values of small disks with bounded tables that `port_map/disk_value` defines, each scaled by a power of two: at most $(2N(C + 32)w + 1)^{4N}$ pieces, their tables within $2^{1000 w}$ and their exponents at most N(C + 32)w in size; the thin chords, those less than k bits wide, have total width at most w. The proof extends the thick chords, closed by the chord (0, N), to a triangulation (`PaddedTriangulation` of `polygon_web`) and builds a disk on each of its intervals. A shared word records the thin-chord labels, and two row codes carry the endpoint labels of each recursive interval. Sewing the interval disks sums over the common dart label. After reindexing the root sum, the supported pairs of a thin-chord word and a full site-row assignment are in bijection with symmetric labelings. The reduction to bounded tables is `DiskBoundedPieceExpansion` of `port_map/disk_value`.

The patch expansion is `PatchWindows`. Under the crossing rule of `disk_crossing`, a port map on at most K vertices with tables bounded by 2^w compiles to a web (`PortMapPolygonWeb` of `polygon_web`), the web is near a sum of straight webs (`PolygonUncrossing` of `disk_crossing`), and each straight web is a sum of pieces; so the boundary value, an integer, is near a sum of bounded pieces scaled by powers of two. `DiskPieceWindows` makes such a sum exact with a few more pieces, on `DyadicWindowSplit` of `real/real_dyadic`. The result: there is a constant M such that, for all L and H above 2M and past a width, the boundary value is at every boundary word an exact sum of at most $2^{2w}$ pieces, each scaled by 2^e with e in the window [−Lw, (H + M)w], its tables within $2^{1000 (K + 1) w}$, and within $2^{1000 w}$ when e lies strictly between −(L − M)w and Hw. `catalog_round` reads the pieces as the alternatives of a part.

## Members

### Disk gluing ([disk_gluing.go](disk_gluing.go))

| Member | Statement |
|---|---|
| `DiskGluing` | Each terminal polygon admits an exact sum of small disk contractions with the prescribed terminal order. The total width of thin chords is at most w. |

### Patch expansion ([patch_expansion.go](patch_expansion.go))

| Member | Statement |
|---|---|
| `DiskPieceWindows` | An integer function of the first s letters of a word, bounded and near on every word to a dyadic sum of bounded pieces, is an exact dyadic sum of a few more pieces with exponents in [−Lw, (H + M)w], those strictly between −(L − M)w and Hw keeping their narrow tables. |
| `PatchWindows` | One exact dyadic expansion works for every exterior assignment. Its exponents occupy a bounded window and the interior terms use narrow local tables. |
| `PatchAlternatives` | Under the crossing rule a part whose tables are bounded by 2^w and vanish at labels from 2^w on expands, past a width W, into at most 2^(2w) alternative windows: disks on at most 3s vertices with the part's s stubs, tables within 2^(1000(K + 1)w), within 2^(1000w) when the exponent lies in the calm window, and exponents in [−Lw, (H + M)w], so that at every word of stub labels the part's boundary value over the wide alphabet is the sum of the alternatives' boundary values, each scaled by 2 to its exponent. |
