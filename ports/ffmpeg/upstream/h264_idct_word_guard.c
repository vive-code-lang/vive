/* Compare FFmpeg's installed chroma callback with the checked replacement. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/h264dsp.h"
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include "h264_idct_adapter.h"

static uint32_t sample(uint32_t *state)
{
    *state ^= *state << 13;
    *state ^= *state >> 17;
    *state ^= *state << 5;
    return *state;
}

static void compare(const H264DSPContext *stock, const H264DSPContext *vive,
                    unsigned round, int stride, int paired)
{
    _Alignas(64) int16_t a[768], b[768];
    _Alignas(64) uint8_t p[2][512], q[2][512], expected[2][512];
    uint8_t nnz[120] = {0};
    int offsets[48] = {0}, native_offsets[48] = {0};
    /* The x86 group loads block offsets as unsigned. For a bottom-up Vive
     * view, compare identical logical rows with its native top-down view. */
    int native_stride = paired && stride < 0 ? -stride : stride;
    int origin = stride < 0 ? -7 * stride : 0;
    int native_origin = native_stride < 0 ? -7 * native_stride : 0;
    uint8_t *dst[] = {p[0] + native_origin, p[1] + native_origin};
    uint8_t *out[] = {q[0] + origin, q[1] + origin};
    uint32_t state = round + 264;

    for (size_t j = 0; j < sizeof(p); ++j)
        ((uint8_t *)p)[j] = sample(&state);
    for (int i = 0; i < 768; ++i)
        a[i] = (int16_t)sample(&state);
    for (int plane = 1; plane <= 2; ++plane) {
        for (int j = 0; j < 4; ++j) {
            int block = 16 * plane + j;
            int scan = 40 * plane + 12 + (j & 1) + 8 * (j >> 1);
            offsets[block] = 4 * (j & 1) + 4 * stride * (j >> 1);
            native_offsets[block] = 4 * (j & 1) + 4 * native_stride * (j >> 1);
            nnz[scan] = (round >> ((j & 1) + 2 * (plane - 1))) & 1;
            if (!nnz[scan]) {
                memset(&a[16 * block + 1], 0, 15 * sizeof(a[0]));
                if (round & 16) a[16 * block] = 0;
                else if ((round & 96) == 32) a[16 * block] = INT16_MAX;
                else if ((round & 96) == 64) a[16 * block] = INT16_MIN;
            }
        }
    }
    memcpy(b, a, sizeof(a));
    memcpy(q, p, sizeof(p));
    for (int plane = 0; plane < 2; ++plane)
        for (int y = 0; y < 8; ++y)
            memcpy(out[plane] + y * stride, dst[plane] + y * native_stride, 8);
    memcpy(expected, q, sizeof(q));
    stock->idct_add8(dst, native_offsets, a, native_stride, nnz);
    vive->idct_add8(out, offsets, b, stride, nnz);
    for (int plane = 0; plane < 2; ++plane)
        for (int y = 0; y < 8; ++y)
            memcpy(expected[plane] + origin + y * stride, dst[plane] + y * native_stride, 8);
    av_assert0(!memcmp(expected, q, sizeof(q)) && !memcmp(a, b, sizeof(a)));
}

int main(void)
{
    const int flags = av_get_cpu_flags();
    const int strides[] = {8, 16, 32, 64, -8, -16, -32, -64};
    for (int enabled = 0; enabled <= 1; ++enabled) {
        H264DSPContext stock = {0};
        int paired = 0;
        av_force_cpu_flags(enabled ? flags : 0);
        ff_h264dsp_init(&stock, 8, 1);
        H264DSPContext vive = stock;
        vive_h264dsp_idct_init(&vive, 8, 1);
#if ARCH_X86 && HAVE_SSE2_EXTERNAL
        paired = stock.idct_add8 == ff_h264_idct_add8_8_sse2;
        av_assert0(paired == (vive.idct_add8 == vive_420_words_8));
#endif
        for (unsigned i = 0; i < sizeof(strides) / sizeof(*strides); ++i)
            for (unsigned r = 0; r < 1024; ++r)
                compare(&stock, &vive, r, strides[i], paired);
        const char *precision = paired ? "paired signed-word" : "portable";
#if (ARCH_AARCH64 || ARCH_ARM) && HAVE_NEON
        if (stock.idct_add == ff_h264_idct_add_neon)
            precision = "rounded signed-word";
#endif
        printf("%s %s 8192 grouped chroma comparisons\n", enabled ? "configured" : "scalar", precision);
    }
    return 0;
}
