#define VIVE_OWNER_TRACE_CAPACITY 128
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, reverse, width, code, mode;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &reverse, &width, &code, &mode, &denied) == 6) {
        size_t words = 3 + width + n;
        uint64_t *frame = malloc((words + 2) * sizeof(*frame));
        memset(frame, 0xff, (words + 2) * sizeof(*frame));
        uint64_t written = UINT64_MAX;
        trace_begin(denied);
        bool ok = vive_disjoint_image(n, reverse, width, code, mode,
                                      (uint8_t *)(frame + 1), 8 * words, &written);
        assert(!count && frame[0] == UINT64_MAX && frame[words+1] == UINT64_MAX);
        assert(written == (ok ? words : UINT64_MAX));
        printf("%u %u", attempts, ok);
        for (size_t i = 1; i <= words; ++i) {
            if (ok) printf(" %" PRIu64, frame[i]);
            else assert(frame[i] == UINT64_MAX);
        }
        printf(" |");
        for (unsigned i = 0; i < n_events; ++i)
            printf(" %u:%" PRIu64, events[i].attempt, events[i].head);
        putchar('\n');
        free(frame);
    }
}
