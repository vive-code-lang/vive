/* Test-only wrapper around the real production export in a private relink. */
#include "vive_h264_entropy.h"
#include "events.h"

bool vive_checked_cavlc(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint8_t *, size_t, uint64_t *);
bool vive_h264_cavlc(const uint8_t *src, size_t bytes, uint64_t start, uint64_t limit,
                     uint64_t nc, uint64_t maximum, uint8_t *out, size_t n, uint64_t *end) {
    static int calls;
    const char *denial=getenv("VIVE_CAVLC_DENY_AT");
    ++calls;
    if (denial && calls == atoi(denial)) {
        fprintf(stderr,"injected CAVLC refusal at call %d\n", calls);
        return false;
    }
    if (!vive_checked_cavlc(src,bytes,start,limit,nc,maximum,out,n,end)) return false;
    int32_t result[17];
    for (int i=0; i<17; ++i) {
        const uint8_t *p=out+i*4;
        result[i]=(int32_t)((uint32_t)p[0] | (uint32_t)p[1]<<8 | (uint32_t)p[2]<<16 | (uint32_t)p[3]<<24);
    }
    entropy_event((int)start,(int)*end,(int)nc,(int)maximum,result[0],result+1);
    return true;
}
