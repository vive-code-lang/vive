/* Link only into the instrumented CLI. */
#include "vive_backptr.h"
#include <inttypes.h>
#include <stdio.h>

extern bool __real_vive_av_backptr(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static uint64_t calls[6], bytes;

bool __wrap_vive_av_backptr(uint8_t *p, size_t size, uint64_t back, uint64_t count, uint64_t *out) {
    ++calls[back < 5 ? back : 5];
    bytes += count;
    return __real_vive_av_backptr(p, size, back, count, out);
}

__attribute__((destructor)) static void report(void) {
    fprintf(stderr, "backptr observed: back=1,2,3,4,larger %"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64"; bytes=%"PRIu64"\n",
            calls[1], calls[2], calls[3], calls[4], calls[5], bytes);
}
