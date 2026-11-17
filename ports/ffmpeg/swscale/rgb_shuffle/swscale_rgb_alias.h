/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_RGB_ALIAS_H
#define VIVE_SWS_RGB_ALIAS_H
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include <overlap_view.h>
#include <vive_swscale_rgb_shuffle.h>
#include <swscale_rgb_ordered_abi.h>
#include <alias_x86.h>
#include <alias_aarch64.h>
#include <alias_riscv.h>

enum ViveRgbBackend { VIVE_RGB_SCALAR, VIVE_RGB_X86, VIVE_RGB_AARCH64, VIVE_RGB_RISCV };
typedef struct ViveRgbBinding {
    enum ViveRgbBackend backend;
    unsigned profile, lanes;
} ViveRgbBinding;

/* Snapshot FFmpeg's selected CPU profile when it installs the row table. */
static ViveRgbBinding vive_rgb_binding(unsigned input, unsigned output, unsigned reverse,
                                       unsigned permutation, int flags)
{
#if ARCH_X86
    unsigned vector = permutation < 256 ? vive_rgb_x86_shuffle_vector(flags) : 0;
    if (vector || (permutation == 256 && vive_rgb_x86_mmx(flags))) return (ViveRgbBinding){VIVE_RGB_X86, vector, 0};
#elif ARCH_AARCH64
    unsigned arm = vive_rgb_aarch64_profile(input,output,reverse,permutation,flags);
    if (arm) return (ViveRgbBinding){VIVE_RGB_AARCH64, arm, vive_rgb_aarch64_lanes(arm)};
#elif ARCH_RISCV
    unsigned profile = permutation == 256 ? vive_rgb_riscv_narrow_profile(input,output) :
                                        vive_rgb_riscv_profile(permutation,flags);
    if (profile) return (ViveRgbBinding){VIVE_RGB_RISCV, profile, 0};
#endif
    return (ViveRgbBinding){VIVE_RGB_SCALAR, 0, 0};
}

static void vive_rgb_apply(const uint8_t *src, uint8_t *dst, int length,
                           unsigned input, unsigned output, unsigned reverse, unsigned swap,
                           unsigned permutation, ViveRgbBinding mode)
{
    if (length <= 0) return;
    size_t bytes = length, width = (input+7)/8, step = (output+7)/8;
    size_t count = bytes/width, capacity = count*step;
    uint64_t reads, writes;
    /* Public image conversion passes whole pixels. A bare internal row call
     * cannot grant storage beyond its declared input and complete output. */
    if (bytes % width) {
        av_assert0(vive_sws_rgb_footprint(bytes,input,output,reverse,HAVE_BIGENDIAN,permutation,
                                         mode.backend,mode.profile,mode.lanes,&reads,&writes));
        if (reads > bytes || writes > capacity) {
            bytes = count*width;
            if (!bytes) return;
        }
    }
    FFViveOverlapView view = ff_vive_overlap_view(src,bytes,dst,capacity);
    if (!view.shared && bytes % width == 0 && !(mode.backend == VIVE_RGB_AARCH64 && mode.profile >= 5)) {
        if (permutation < 256)
            av_assert0(vive_sws_rgb_shuffle(src,bytes,dst,capacity,permutation));
        else if (input == 30 || input >= 48)
            av_assert0(vive_sws_rgb_wide(src,bytes,dst,capacity,input,output,reverse,swap,HAVE_BIGENDIAN));
        else
            av_assert0(vive_sws_rgb_packed(src,bytes,dst,capacity,input,output,reverse,HAVE_BIGENDIAN));
        return;
    }
    av_assert0(vive_sws_rgb_footprint(bytes,input,output,reverse,HAVE_BIGENDIAN,permutation,
                                     mode.backend,mode.profile,mode.lanes,&reads,&writes));
    view = ff_vive_overlap_view(src,reads,dst,writes);
    av_assert0(vive_sws_rgb_ordered(view.prefix,view.before,view.suffix,view.after,dst,writes,view.middle,view.shared,
                                   bytes,input,output,reverse,swap,HAVE_BIGENDIAN,permutation,
                                   mode.backend,mode.profile,mode.lanes));
}
#endif
