#include "runtime.h"

extern bool walk(uint64_t *cells, uint64_t length, bool short_case, uint64_t *cursor, uint64_t *digest);

/* The two comparison programs share the allocator, refusal controls, release
   receipts and full JSON reporter with the ordinary generated program. */
int main(int argc, char **argv) {
    if (!vv_rt_config(argc, argv)) return 2;
    struct vive_row rows[6];
    vv_rt_init(rows, 6);
    bool ok = vv_rt_allocate(&rows[0], 4096);
    if (ok) {
        ok = walk(rows[0].v.owner.cells, rows[0].v.owner.length, vv_rt_branch,
                  &rows[1].v.word, &rows[2].v.word);
        vv_rt_release(&rows[0]);
    }
    static const unsigned char yes[6] = {0, 1, 1, 0, 0, 0};
    static const unsigned char no[6] = {0};
    vv_rt_report(ok, rows, 6, ok ? yes : no);
    return 0;
}
