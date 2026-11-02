/* Check a complete active grid independently of the checked implementation. */
#include "libavutil/buffer_internal.h"
static int sun_native_grid(const AVFrame *f, int p, int wide, int high, const uint8_t *forbidden, size_t bytes, int write)
{
    int64_t stride=f->linesize[p];
    uintptr_t first=(uintptr_t)f->data[p],step=FFABS(stride),span=(high-1)*step;
    if (!first || (write && high>1 && step<wide) || (stride<0 && first<span)) return 0;
    uintptr_t low=stride<0 ? first-span : first;
    if (span>UINTPTR_MAX-low || (uint64_t)wide>UINTPTR_MAX-low-span) return 0;
    if (f->buf[0]) {
        int ok=0;
        for (unsigned i=0; i<AV_NUM_DATA_POINTERS+(unsigned)f->nb_extended_buf; ++i) {
            AVBufferRef *b=i<AV_NUM_DATA_POINTERS?f->buf[i]:f->extended_buf[i-AV_NUM_DATA_POINTERS];
            if (b && (!write || !(b->buffer->flags & AV_BUFFER_FLAG_READONLY)) && low>=(uintptr_t)b->data &&
                low+span+wide-(uintptr_t)b->data<=b->size) { ok=1; break; }
        }
        if (!ok) return 0;
    }
    if (!bytes || low+span+wide<=(uintptr_t)forbidden || (uintptr_t)forbidden+bytes<=low) return 1;
    for (int y=0;y<high;y++) {
        uintptr_t at=low+y*step; if (at<(uintptr_t)forbidden+bytes && (uintptr_t)forbidden<at+wide) return 0;
    }
    return 1;
}
