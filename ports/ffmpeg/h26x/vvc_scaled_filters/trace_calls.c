/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Link this test-only DSP object ahead of libavcodec.a, so the real decoder
 * records each dispatched scaled prediction while executing the Surface worker. */
#include <stdatomic.h>
#define vive_vvc_scaled_predict counted_scaled_predict
#include "libavcodec/vvc/dsp.c"
#undef vive_vvc_scaled_predict
#undef VIVE_VVC_SCALED_FILTERS_H
#include <vive_vvc_scaled_filters.h>

static atomic_uint counts[3];

bool counted_scaled_predict(const uint8_t *src, size_t src_len,
    const uint8_t *hf, size_t hf_len, const uint8_t *vf, size_t vf_len, uint8_t *ring, size_t ring_len,
    uint8_t *dst, size_t dst_len, uint64_t origin, uint64_t target, uint64_t ss, uint64_t ds,
    uint64_t x, uint64_t y, uint64_t dx, uint64_t dy, uint64_t w, uint64_t h, uint64_t c, uint64_t depth,
    uint64_t big, uint64_t pixels, uint64_t denom, uint64_t weight, uint64_t offset)
{
    const int mode = !pixels ? 0 : (denom || weight != 1 || offset) ? 2 : 1;
    atomic_fetch_add(&counts[mode], 1);
    return vive_vvc_scaled_predict(src,src_len,hf,hf_len,vf,vf_len,ring,ring_len,dst,dst_len,origin,target,
                                  ss,ds,x,y,dx,dy,w,h,c,depth,big,pixels,denom,weight,offset);
}

__attribute__((destructor)) static void report(void)
{
    fprintf(stderr, "VVC scaled calls %u %u %u\n", atomic_load(&counts[0]), atomic_load(&counts[1]), atomic_load(&counts[2]));
}
