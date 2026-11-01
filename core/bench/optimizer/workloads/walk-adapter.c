#include "runtime.h"

#ifdef VIVE_WALK
// Include the unmodified output to call the checked procedure while retaining
// its two returned words in a production build without JSON or a ghost ledger.
#define main walk_cli
#include "walk.c"
#undef main
#else
extern bool walk(uint64_t *, uint64_t, bool, uint64_t *, uint64_t *);
#endif

bool bench_walk(bool short_case, uint64_t *cursor, uint64_t *digest) {
    struct vive_row rows[6];
    vive_init(rows, 6);
#ifdef VIVE_WALK
    uint64_t words[BENCH_SLOTS];
    vive_branch = short_case;
    bool ok = bench_frame(rows, words);
    if (ok) {
        *cursor = words[1];
        *digest = words[2];
    }
#else
    bool ok = vive_allocate(rows, 4096);
    if (ok) {
        ok = walk(rows[0].v.owner.cells, rows[0].v.owner.length, short_case, cursor, digest);
        vive_release(rows);
    }
#endif
    vive_dispose(rows, 6);
    return ok;
}
