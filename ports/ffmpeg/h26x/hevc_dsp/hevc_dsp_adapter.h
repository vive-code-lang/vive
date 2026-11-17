/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_DSP_LOCAL
#include VIVE_HEVC_DSP_LOCAL
#else
#include "hevc_dsp.h"
#endif

#include "hevc_mc_adapter.h"
#include "sao_adapter.h"

static void vive_hevc_transform(int16_t *block, int size, int depth, int limit, int sine)
{
    int16_t line[32];
    av_assert0(vive_hevc_inverse_transform((uint8_t *)block, size * size * sizeof(*block),
               (uint8_t *)line, sizeof(line), size, limit, depth, HAVE_BIGENDIAN, sine));
}

static void vive_hevc_add(uint8_t *pixels, const int16_t *coeffs, ptrdiff_t stride,
                          int size, int depth)
{
    size_t pitch = stride < 0 ? -stride : stride;
    size_t tail = (size - 1) * pitch, origin = stride < 0 ? tail : 0;
    av_assert0(vive_hevc_add_residual(pixels - origin, tail + size * (1 + (depth > 8)),
               (const uint8_t *)coeffs, size * size * sizeof(*coeffs), origin, stride,
               size, depth, HAVE_BIGENDIAN));
}

static void vive_hevc_copy_pcm(uint8_t *dst, ptrdiff_t stride, int w, int h,
                               GetBitContext *gb, int bits, int depth)
{
    const size_t pitch = stride < 0 ? -stride : stride;
    size_t tail = h ? (h - 1) * pitch : 0, origin = stride < 0 ? tail : 0;
    const int start = get_bits_count(gb);
    uint64_t end;
    av_assert0(vive_hevc_pcm(gb->buffer, get_bits_bytesize(gb, 1), dst - origin,
               tail + w * (1 + (depth > 8)), origin, stride, w, h, depth, bits,
               start, HAVE_BIGENDIAN, &end));
    skip_bits_long(gb, end - start);
}

static void vive_hevc_dpcm(int16_t *block, int16_t log_size, int mode)
{
    const int size = 1 << log_size;
    av_assert0(vive_hevc_rdpcm((uint8_t *)block, size * size * sizeof(*block),
                               size, mode, HAVE_BIGENDIAN));
}

#define VIVE_HEVC_SIZE(D,N)                                                  \
static void vive_idct_##D##_##N(int16_t *block, int limit)                   \
{ vive_hevc_transform(block, N, D, limit, 0); }                              \
static void vive_dc_##D##_##N(int16_t *block)                                \
{ av_assert0(vive_hevc_inverse_dc((uint8_t *)block, 2*N*N, D, HAVE_BIGENDIAN)); } \
static void vive_add_##D##_##N(uint8_t *dst, const int16_t *c, ptrdiff_t s)   \
{ vive_hevc_add(dst, c, s, N, D); }

#define VIVE_HEVC_DEPTH(D)                                                   \
VIVE_HEVC_SIZE(D,4) VIVE_HEVC_SIZE(D,8) VIVE_HEVC_SIZE(D,16) VIVE_HEVC_SIZE(D,32) \
static void vive_luma_##D(int16_t *block)                                    \
{ vive_hevc_transform(block, 4, D, 4, 1); }                                  \
static void vive_dequant_##D(int16_t *block, int16_t log_size)               \
{ av_assert0(vive_hevc_dequant((uint8_t *)block, 2u << (2*log_size),          \
                               log_size, D, HAVE_BIGENDIAN)); }              \
static void vive_pcm_##D(uint8_t *p, ptrdiff_t s, int w, int h,              \
                         GetBitContext *gb, int bits)                        \
{ vive_hevc_copy_pcm(p, s, w, h, gb, bits, D); }

VIVE_HEVC_DEPTH(8)
VIVE_HEVC_DEPTH(9)
VIVE_HEVC_DEPTH(10)
VIVE_HEVC_DEPTH(12)

#define VIVE_HEVC_SET_SIZE(D,N,I) do {                  \
    dsp->idct[I] = vive_idct_##D##_##N;                 \
    dsp->idct_dc[I] = vive_dc_##D##_##N;                 \
    dsp->add_residual[I] = vive_add_##D##_##N;           \
} while (0)
#define VIVE_HEVC_SET_DEPTH(D)                          \
    VIVE_HEVC_SET_SIZE(D,4,0); VIVE_HEVC_SET_SIZE(D,8,1); \
    VIVE_HEVC_SET_SIZE(D,16,2); VIVE_HEVC_SET_SIZE(D,32,3); \
    dsp->transform_4x4_luma = vive_luma_##D;            \
    dsp->dequant = vive_dequant_##D;                    \
    dsp->put_pcm = vive_pcm_##D;

static void vive_hevc_reconstruction_init(HEVCDSPContext *dsp, int depth)
{
    ff_vive_hevc_mc_init(dsp, depth);
    ff_vive_hevc_filter_init(dsp, depth);
    dsp->transform_rdpcm = vive_hevc_dpcm;
    switch (depth) {
    case 9:  VIVE_HEVC_SET_DEPTH(9) break;
    case 10: VIVE_HEVC_SET_DEPTH(10) break;
    case 12: VIVE_HEVC_SET_DEPTH(12) break;
    default: VIVE_HEVC_SET_DEPTH(8) break;
    }
}
#undef VIVE_HEVC_SET_DEPTH
#undef VIVE_HEVC_SET_SIZE
#undef VIVE_HEVC_DEPTH
#undef VIVE_HEVC_SIZE
