/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdlib.h>
#include <string.h>
#include "qtrle_encode_vive.h"

/* Axis 0 is valid. The other axes expose physically short allocations to
 * ASan and require that a refused call keep both output words and bytes. */
int main(void)
{
    const unsigned widths[] = {1, 7, 126, 127, 128, 129, 254, 255, 256, 521};
    const unsigned depths[] = {16, 24, 32, 40};
    for (size_t mode = 0; mode < 4; ++mode) {
        unsigned depth = depths[mode], unit = depth == 40 ? 4 : depth / 8;
        for (size_t k = 0; k < sizeof(widths)/sizeof(*widths); ++k) {
            unsigned groups = widths[k], w = depth == 40 ? 4 * groups : groups, h = 5;
            uint64_t scratch, cap;
            if (!vive_qtrle_encode_sizes(w, h, depth, &scratch, &cap))
                abort();
            for (unsigned axis = 0; axis < 5; ++axis) {
                size_t row = groups*unit, pitch = row+11, extent = (h-1)*pitch+row;
                size_t ns = extent-(axis==1), np = extent-(axis==2);
                size_t nw = scratch-(axis==3), no = cap-(axis==4);
                uint8_t *src = malloc(ns), *prev = malloc(np), *work = malloc(nw), *dst = malloc(no);
                if (!src || !prev || !work || !dst)
                    abort();
                for (size_t i=0; i<ns; ++i)
                    src[i] = (uint8_t)((i%5 ? i : i/7) * 111);
                for (size_t i=0; i<np; ++i)
                    prev[i] = (uint8_t)((i%5 ? i : i/7) * 111 + (i%53==0));
                memset(dst, 0xdc, no);
                uint64_t size=991, key=992;
                int ok = vive_qtrle_encode(src, ns, prev, np, work, nw, dst, no, w, h,
                                           pitch, k&1, pitch, (k>>1)&1, depth, 1, 12, &size, &key);
                if (axis) {
                    if (ok || size!=991 || key!=992)
                        abort();
                    for (size_t i=0; i<no; ++i)
                        if (dst[i] != 0xdc)
                            abort();
                } else if (!ok || key || size > cap || size < 7)
                    abort();
                free(src); free(prev); free(work); free(dst);
            }
        }
    }
    return 0;
}
