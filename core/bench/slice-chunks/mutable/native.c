#include "../../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n,width,kind,pattern,steps,fail,rest,denial;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &n,&width,&kind,&pattern,&steps,&fail,&rest,&denial) == 8) {
        size_t length = 5 + steps + n;
        uint64_t *frame = calloc(length + 2, sizeof(*frame));
        assert(frame);
        frame[0] = frame[length + 1] = UINT64_MAX;
        uint64_t digest = 0;
        trace_begin(denial == UINT64_MAX ? -1 : (int)denial);
        bool ok = vive_chunks((uint8_t *)(frame + 1), length * 8,
                              n, width, kind, pattern, steps, fail, rest, &digest);
        assert(!count && frame[0] == UINT64_MAX && frame[length+1] == UINT64_MAX);
        printf("%u %" PRIu64 " %u", ok, digest, attempts);
        for (size_t i=1; i<=length; ++i) printf(" %" PRIu64, frame[i]);
        putchar('\n');
        free(frame);
    }
}
