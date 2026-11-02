#include <stdbool.h>
#include <stdint.h>
/* The Rust control uses these two externs only in the separate phase/removal exports. */
bool map_phase_mark(uint64_t e) { (void)e; return true; }
bool map_removal_mark(uint64_t e) { (void)e; return true; }
#ifndef ONLY_MARKS
#include <inttypes.h>
#include <stdio.h>
extern bool rust_map_series(uint64_t, uint64_t, uint64_t, uint64_t *);
struct observed {
    int64_t acquisitions, releases, resizes, requested, live, arena, used, top, brk, minor;
};
extern void allocation_audit_begin(void), allocation_audit_end(void);
extern struct observed observed_state(void);
int main(void) {
    uint64_t n, salt, reserve, digest;
    int deny;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %d", &n, &salt, &reserve, &deny) == 4) {
        if (deny != -1) return 1;
        allocation_audit_begin();
        bool ok = rust_map_series(n, salt, reserve, &digest);
        struct observed s = observed_state();
        allocation_audit_end();
        printf("%d %"PRIu64" %"PRId64" %"PRId64" %"PRId64"\n",
               ok, digest, s.acquisitions, s.requested, s.releases);
    }
}
#endif
