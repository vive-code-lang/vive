/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/vvc/ctu.h"
#include <vive_vvc_inter_pixels.h>

static int ff_vive_vvc_sad(const int16_t *src0, const int16_t *src1, int dx, int dy,
                   const int block_w, const int block_h)
{
    const size_t bytes = ((block_h + 3) * MAX_PB_SIZE + block_w + 4) * sizeof(*src0);
    uint64_t sad;
    av_assert0(vive_vvc_dmvr_sad((const uint8_t *)src0, bytes, (const uint8_t *)src1, bytes,
                                 block_w, block_h, MAX_PB_SIZE, dx, dy, HAVE_BIGENDIAN, &sad));
    return sad;
}
