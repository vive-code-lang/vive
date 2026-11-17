/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_swscale_yuv_unpack.h"
#include "swscale_avframe_span.h"
#include "shared_rows.h"
#include "libavutil/avassert.h"

typedef void FFVivePackedReader(uint8_t *, uint8_t *, uint8_t *, const uint8_t *,
                                int, int, int, int, int);
typedef struct FFViveUnpack {
    int mode, lanes;
} FFViveUnpack;

enum { FF_VIVE_UNPACK_C, FF_VIVE_UNPACK_MMX, FF_VIVE_UNPACK_NEON,
       FF_VIVE_UNPACK_X86, FF_VIVE_UNPACK_AVX512, FF_VIVE_UNPACK_RVV };

/* A void FFmpeg callback cannot report allocator failure. If a shared
 * arena cannot be materialized, the same checked schedule accesses one
 * bounded native byte at a time and preserves overlapping stores. */
bool ff_vive_sws_unpack_source_byte(uint64_t handle, uint64_t at, uint64_t *value)
{
    FFViveSharedRows *rows = (FFViveSharedRows *)(uintptr_t)handle;
    for (unsigned i = 0; i < 4; i++) {
        FFViveBlockSpan span = rows->plane[i];
        if (at >= span.at && at - span.at < span.size) {
            *value = span.address[at - span.at];
            return true;
        }
    }
    return false;
}

bool ff_vive_sws_unpack_publish_byte(uint64_t handle, uint64_t at, uint64_t value)
{
    FFViveSharedRows *rows = (FFViveSharedRows *)(uintptr_t)handle;
    for (unsigned i = 1; i < 4; i++) {
        FFViveBlockSpan span = rows->plane[i];
        if (at >= span.at && at - span.at < span.size) {
            ((uint8_t *)span.address)[at - span.at] = value;
            return true;
        }
    }
    return false;
}

static void ff_vive_unpack(const FFViveUnpack *reader, int luma_byte, int half,
                           const AVFrame *input, const AVFrame *output,
                           uint8_t *y, uint8_t *u, uint8_t *v, const uint8_t *src,
                           int w, int h, int ys, int cs, int vs, int ss)
{
    if (w <= 0 || h <= 0)
        return;
    uint64_t pixels, pairs, bounded;
    av_assert0(vive_sws_unpack_layout(w, h, ss, ys, cs, half, reader->mode, &pixels, &pairs, &bounded));
    int chroma_rows = h >> half;
    size_t samples = reader->mode == FF_VIVE_UNPACK_RVV ? pairs : (w + 1u) / 2;
    size_t source_bytes = reader->mode == FF_VIVE_UNPACK_RVV ? 2u * w : 4 * samples;
    VivePlaneSpan source = vive_plane_span(h, ss, source_bytes);
    VivePlaneSpan luma = vive_plane_span(h, ys, w);
    VivePlaneSpan chroma = chroma_rows && samples ? vive_plane_span(chroma_rows, cs, samples) : (VivePlaneSpan){0, 0};
    VivePlaneSpan u_span = chroma, v_span = chroma;
    if (pixels > (unsigned)w) {
        source = vive_frame_plane_span(input, 0, src, source, vive_plane_span(h, ss, 2 * pixels));
        luma = vive_frame_plane_span(output, 0, y, luma, vive_plane_span(h, ys, pixels));
        VivePlaneSpan request = vive_plane_span(chroma_rows, cs, pairs);
        u_span = vive_frame_plane_span(output, 1, u, chroma, request);
    }
    if (chroma_rows && samples && (vs != cs || pixels > (unsigned)w)) {
        /* Native readers advance V with U's pitch. Borrow both possible
         * row sequences, then select an address in V's actual view. */
        VivePlaneSpan actual = vive_plane_span(chroma_rows, vs, samples);
        VivePlaneSpan legacy = vive_plane_span(chroma_rows, cs, pairs);
        v_span = vive_frame_plane_span(output, 2, v, actual, vive_plane_span_union(actual, legacy));
    }
    if (vive_sws_unpack_yuv(src + source.low, source.len, y + luma.low, luma.len,
                            u_span.len ? u + u_span.low : u, u_span.len,
                            v_span.len ? v + v_span.low : v, v_span.len,
                            w, h, pixels, pairs, -source.low, -luma.low, -u_span.low, -v_span.low,
                            ss, ys, cs, vs, luma_byte, half, reader->mode))
        return;
    FFViveSharedRows rows = { .plane = {
        {src + source.low, source.len}, {y + luma.low, luma.len},
        {u_span.len ? u + u_span.low : u, u_span.len},
        {v_span.len ? v + v_span.low : v, v_span.len}
    }};
    int direct = ff_vive_shared_rows_open(&rows, 14) < 0;
    uint64_t windows[] = {
        rows.plane[0].at - source.low, rows.plane[1].at - luma.low,
        rows.plane[2].at - u_span.low, rows.plane[3].at - v_span.low,
        rows.plane[0].at + source.len, rows.plane[1].at + luma.len,
        rows.plane[2].at + u_span.len, rows.plane[3].at + v_span.len, rows.plane[3].at
    };
    int mode = bounded ? FF_VIVE_UNPACK_C : reader->mode;
    uint64_t lanes = reader->lanes;
#if ARCH_RISCV && HAVE_RVV
    if (mode == FF_VIVE_UNPACK_RVV)
        av_assert0(vive_sws_unpack_rvv_strip(&lanes));
    /* e8,m4: two source bytes for each active vector lane. */
    size_t needed = mode == FF_VIVE_UNPACK_RVV ? 2 * FFMIN((uint64_t)w, lanes) : 256;
    uint8_t temp[needed];
#else
    uint8_t temp[256];
#endif
    av_assert0(vive_swu_ordered(rows.data, direct ? 0 : rows.len, temp, sizeof(temp),
               (const uint8_t *)windows, sizeof(windows), direct ? (uintptr_t)&rows : 0,
               w, h, pixels, pairs, ss, ys, cs, vs, luma_byte, half, mode, lanes, AV_HAVE_BIGENDIAN));
    ff_vive_shared_rows_close(&rows, 14);

}

#define FF_VIVE_PACKED_READER(name, luma_byte, half)                             \
    static FFViveUnpack name##_reader;                                           \
    static void name##_checked(uint8_t *y, uint8_t *u, uint8_t *v,               \
                               const uint8_t *src, int w, int h,                 \
                               int ys, int cs, int ss)                           \
    {                                                                            \
        ff_vive_unpack(&name##_reader, luma_byte, half, NULL, NULL, y, u, v, src, \
                       w, h, ys, cs, cs, ss);                                    \
    }                                                                            \
    void ff_vive_##name(const AVFrame *input, const AVFrame *output, int vs,     \
                        uint8_t *y, uint8_t *u, uint8_t *v, const uint8_t *src,  \
                        int w, int h, int ys, int cs, int ss)                    \
    {                                                                            \
        if (name == name##_checked)                                              \
            ff_vive_unpack(&name##_reader, luma_byte, half, input, output,        \
                           y, u, v, src, w, h, ys, cs, vs, ss);                 \
        else                                                                     \
            name(y, u, v, src, w, h, ys, cs, ss);                               \
    }

FF_VIVE_PACKED_READER(yuyvtoyuv420, 0, 1)
FF_VIVE_PACKED_READER(uyvytoyuv420, 1, 1)
FF_VIVE_PACKED_READER(yuyvtoyuv422, 0, 0)
FF_VIVE_PACKED_READER(uyvytoyuv422, 1, 0)
#undef FF_VIVE_PACKED_READER

#if ARCH_X86_64 && HAVE_AVX2_EXTERNAL
extern FFVivePackedReader ff_uyvytoyuv422_avx2;
#endif
#if ARCH_X86_64 && HAVE_AVX_EXTERNAL && HAVE_AVX512ICL_EXTERNAL
extern FFVivePackedReader ff_uyvytoyuv422_avx512icl;
#endif

static void ff_vive_install_reader(FFVivePackedReader **slot, FFVivePackedReader *portable,
                                   FFVivePackedReader *checked, FFViveUnpack *reader)
{
    int mode = FF_VIVE_UNPACK_C, lanes = 0;
    if (*slot != portable) {
#if ARCH_AARCH64
        mode = FF_VIVE_UNPACK_NEON;
#elif ARCH_RISCV
        mode = FF_VIVE_UNPACK_RVV;
#elif ARCH_X86
        mode = FF_VIVE_UNPACK_MMX;
#if ARCH_X86_64
        if (slot == &uyvytoyuv422) {
            mode = FF_VIVE_UNPACK_X86;
            lanes = 32;
#if HAVE_AVX2_EXTERNAL
            if (*slot == ff_uyvytoyuv422_avx2) lanes = 64;
#endif
        }
#if HAVE_AVX_EXTERNAL && HAVE_AVX512ICL_EXTERNAL
        if (*slot == ff_uyvytoyuv422_avx512icl) {
            mode = FF_VIVE_UNPACK_AVX512;
            lanes = 128;
        }
#endif
#endif
#else
        return;
#endif
    }
    reader->lanes = lanes;
    reader->mode = mode;
    *slot = checked;
}

static av_cold void ff_vive_install_unpack(void)
{
#define INSTALL(name) ff_vive_install_reader(&name, name##_c, name##_checked, &name##_reader)
    INSTALL(yuyvtoyuv420);
    INSTALL(uyvytoyuv420);
    INSTALL(yuyvtoyuv422);
    INSTALL(uyvytoyuv422);
#undef INSTALL
}
