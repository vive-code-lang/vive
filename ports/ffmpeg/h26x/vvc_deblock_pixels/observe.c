/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe the three checked roots underneath the real FFmpeg DSP table. */
#define vive_vvc_deblock observe_deblock
#define vive_vvc_ladf observe_ladf
#include "libavcodec/vvc/dsp.c"
#undef vive_vvc_deblock
#undef vive_vvc_ladf
#undef VIVE_VVC_DEBLOCK_PIXELS_H
#include <vive_vvc_deblock_pixels.h>

uint64_t vvc_filter_calls[3][3][2];

bool observe_deblock(uint8_t *plane, size_t n, const uint8_t *beta, size_t nb,
                     const uint8_t *tc, size_t nt, const uint8_t *np, size_t nn,
                     const uint8_t *nq, size_t nq_size, const uint8_t *p, size_t pn,
                     const uint8_t *q, size_t qn, uint64_t origin, uint64_t across,
                     uint64_t along, uint64_t depth, uint64_t big, uint64_t chroma, uint64_t mode)
{
    vvc_filter_calls[(depth - 8) / 2][chroma][across == (depth == 8 ? 1u : 2u)]++;
    return vive_vvc_deblock(plane,n,beta,nb,tc,nt,np,nn,nq,nq_size,p,pn,q,qn,origin,across,along,depth,big,chroma,mode);
}

bool observe_ladf(const uint8_t *plane, size_t n, uint64_t origin, uint64_t across, uint64_t along,
                  uint64_t depth, uint64_t big, uint64_t *level)
{
    vvc_filter_calls[(depth - 8) / 2][2][across == (depth == 8 ? 1u : 2u)]++;
    return vive_vvc_ladf(plane,n,origin,across,along,depth,big,level);
}
