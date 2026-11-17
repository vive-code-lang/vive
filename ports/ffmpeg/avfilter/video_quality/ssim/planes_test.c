/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The reference workers and x86 dispatch come from this build's pinned source. */
#include <assert.h>
#include <fenv.h>
#include <stdio.h>
#include "config.h"
#undef CONFIG_LIBVIVE_VIDEO_SSIM
#define CONFIG_LIBVIVE_VIDEO_SSIM 0
#define ff_vf_ssim ff_vf_ssim_test_reference
#include "libavfilter/vf_ssim.c"
#include "libavutil/cpu.h"
#include "libavutil/intfloat.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif
#include "video_ssim.h"

static unsigned compare(int width, int height, int depth, int flip, int jobs)
{
    int step = depth > 8 ? 2 : 1;
    int stride = FFALIGN((width + 8) * step, 32);
    size_t bytes = stride * height;
    size_t temp_bytes = 2 * SUM_LEN(width) * 4 * (depth > 8 ? sizeof(int64_t) : sizeof(int));
    uint8_t *a = av_malloc(bytes), *b = av_malloc(bytes);
    uint8_t *checked = av_mallocz(temp_bytes);
    int *work = av_mallocz(temp_bytes);
    assert(a && b && checked && work);
    uint32_t seed = 0xacc53591;
    int maximum = (1 << depth) - 1;
    for (int y = 0; y < height; y++) {
        for (int x = 0; x < stride / step; x++) {
            seed = seed * 1664525 + 1013904223;
            unsigned value = (seed >> 9) & maximum;
            unsigned other = ((x+y) & 3) ? value : (value ^ maximum);
            if (step == 1) {
                a[stride*y+x] = value;
                b[stride*y+x] = other;
            } else {
                ((uint16_t *)(a+stride*y))[x] = value;
                ((uint16_t *)(b+stride*y))[x] = other;
            }
        }
    }
    SSIMDSPContext dsp = {.ssim_4x4_line = ssim_4x4xn_8bit, .ssim_end_line = ssim_endn_8bit};
#if ARCH_X86 && HAVE_X86ASM
    ff_ssim_init_x86(&dsp);
#endif
    int offsets[] = {flip ? (height-1)*stride : 0, flip ? 0 : (height-1)*stride};
    int lines[] = {flip ? -stride : stride, flip ? stride : -stride};
    double score = 0;
    double *scores[3] = {&score, &score, &score};
    int *temps[3] = {work, work, work};
    ThreadData td = {.main_data = { a + offsets[0] }, .ref_data = { b + offsets[1] },
        .main_linesize = {lines[0]}, .ref_linesize = {lines[1]}, .planewidth = {width}, .planeheight = {height},
        .score = scores, .temp = temps, .nb_components = 1, .max = maximum, .dsp = &dsp};
    for (int j = 0; j < jobs; j++) {
        uint64_t bits;
        if (depth > 8) ssim_plane_16bit(NULL, &td, j, jobs);
        else ssim_plane(NULL, &td, j, jobs);
        assert(vive_video_ssim_plane(a, bytes, b, bytes, checked, temp_bytes, offsets[0], offsets[1],
                                     lines[0], lines[1], width, height, maximum, j, jobs,
                                     dsp.ssim_4x4_line != ssim_4x4xn_8bit,
                                     dsp.ssim_end_line != ssim_endn_8bit, HAVE_BIGENDIAN, &bits));
        if (bits != av_double2int(score) || memcmp(checked, work, temp_bytes)) {
            fprintf(stderr, "%dx%d depth %d slice %d/%d rounding %d: %a versus %a, scratch %d\n",
                    width, height, depth, j, jobs, fegetround(), score, av_int2double(bits),
                    memcmp(checked, work, temp_bytes));
            abort();
        }
    }
    av_free(a); av_free(b); av_free(checked); av_free(work);
    return jobs;
}

int main(void)
{
    const int flags = av_get_cpu_flags();
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const int depths[] = {8, 9, 10, 12, 14, 16};
    const int widths[] = {9, 13, 18, 22, 31, 39, 53, 110, 187};
    unsigned comparisons = 0;
    for (int m = 0; m < 4; m++) {
        assert(!fesetround(modes[m]));
        for (int dispatch = 0; dispatch < 2; dispatch++) {
            av_force_cpu_flags(dispatch ? flags : 0);
            for (int d = 0; d < 6; d++) {
                for (int w = 0; w < 9; w++)
                    comparisons += compare(widths[w], 9 + 4*w, depths[d], w & 1, 1 + w % 3);
            }
        }
    }
    printf("ssim: %u exact per-slice scores and rolling sum arrays\n", comparisons);
    return 0;
}
