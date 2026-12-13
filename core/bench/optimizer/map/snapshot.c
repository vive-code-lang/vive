#include "runtime.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

/* Inspect all words at the normal release site, including stale erased pairs. */
void __real_vv_rt_release(struct vive_row *);

void snapshot_cells(const uint64_t *cells, size_t n) {
    FILE *f = fopen(getenv("MAP_DUMP"), "wb");
    if (!f) abort();
    if (fwrite(cells, sizeof(uint64_t), n, f) != n || fclose(f)) abort();
}

void __wrap_vv_rt_release(struct vive_row *row) {
    snapshot_cells(row->v.owner.cells, row->v.owner.length);
    __real_vv_rt_release(row);
}

#ifdef SNAPSHOT_MAIN
extern bool collection(size_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    char *flags[] = {argv[0], "--allocation-fails"};
    if (!vv_rt_config(1 + atoi(argv[2]), flags)) return 2;
    uint64_t digest = UINT64_MAX;
    bool ok = collection(strtoull(argv[1], NULL, 10), &digest);
    printf("%d %" PRIu64 "\n", ok, digest);
    return 0;
}
#endif
