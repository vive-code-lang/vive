/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <graph_planes.h>

/* Each active channel of FFmpeg's portable operation block is one complete
 * mutable span. FFmpeg's chain supplies which lanes participate in this op. */
#define FF_VIVE_LANE(enable, data, op, arg) do {                              \
    if (enable)                                                              \
        av_assert0(vive_sws_graph_uint_lane((uint8_t *)(data),               \
                                           sizeof(block_t), sizeof(pixel_t), \
                                           AV_HAVE_BIGENDIAN, op, arg));     \
} while (0)

/* Separate the FFmpeg channel pointers from their on-wire layout. The same
 * checked row transfer can collect or scatter one component of a pixel. */
static inline void ff_vive_sws_layout(const void *const src[4], void *const dst[4],
                                     int elems, int bytes, int count, int packed, int writing)
{
    for (int k = 0; k < elems; k++) {
        int s = packed && !writing, d = packed && writing;
        const uint8_t *in = (const uint8_t *)src[s ? 0 : k] + (s ? k * bytes : 0);
        uint8_t *out = (uint8_t *)dst[d ? 0 : k] + (d ? k * bytes : 0);
        sws_graph_transfer(in, (s ? elems : 1) * bytes, out, (d ? elems : 1) * bytes,
                           bytes, count, 0);
    }
}

#define FF_VIVE_CAST(enable, src, dst, target, expand) do {                       \
    if (enable)                                                                  \
        av_assert0(vive_sws_graph_uint_cast((const uint8_t *)(src),               \
                    SWS_BLOCK_SIZE * sizeof(pixel_t), (uint8_t *)(dst),           \
                    SWS_BLOCK_SIZE * (target), sizeof(pixel_t), target,           \
                    AV_HAVE_BIGENDIAN, expand));                                 \
} while (0)

/* Unpacking reads the original packed word before writing X, Y, Z and W.
 * Retain that value even when the chain reuses a channel block. */
static inline void ff_vive_sws_fields(void *const lane[4], const int width[4],
                                     size_t count, unsigned bytes, bool pack, void *snapshot)
{
    uint64_t widths = 0;
    for (int k = 0; k < 4; k++) widths |= (uint64_t)width[k] << (8 * k);
    if (!pack)
        sws_graph_transfer(lane[0], bytes, snapshot, bytes, bytes, count, 0);
    for (int k = 0; k < 4; k++) {
        if (!width[k]) continue;
        const void *src = pack ? lane[k] : snapshot;
        void *dst = pack ? lane[0] : lane[k];
        av_assert0(vive_sws_graph_field(src == dst ? NULL : src, src == dst ? 0 : count * bytes,
                                       dst, count * bytes, bytes, AV_HAVE_BIGENDIAN, widths, k, pack));
    }
}

static inline uint32_t ff_vive_sws_fbits(float sample)
{
    uint32_t bits;
    memcpy(&bits, &sample, sizeof(bits));
    return bits;
}

#define FF_VIVE_FLOAT_LANE(enable, data, op, arg) do {                         \
    if (enable)                                                               \
        av_assert0(vive_sws_graph_float_lane((uint8_t *)(data), sizeof(block_t), \
                   AV_HAVE_BIGENDIAN, op, ff_vive_sws_fbits(arg)));           \
} while (0)

#define FF_VIVE_FLOAT_CAST(enable, src, dst, bytes, from_uint) do {            \
    if (enable)                                                               \
        av_assert0(vive_sws_graph_float_cast((const uint8_t *)(src),            \
                    SWS_BLOCK_SIZE * ((from_uint) ? (bytes) : 4),              \
                    (uint8_t *)(dst), SWS_BLOCK_SIZE * ((from_uint) ? 4 : (bytes)), \
                    bytes, AV_HAVE_BIGENDIAN, from_uint));                    \
} while (0)

static inline void ff_vive_sws_dither(const float *matrix, float *const lanes[4],
                                     const int8_t offset[4], int log_size,
                                     int x, int y, size_t count)
{
    size_t side = 1U << log_size;
    size_t capacity = log_size ? side * FFMAX(side, count) * sizeof(float) : 0;
    for (int i = 0; i < 4; i++) {
        av_assert0(vive_sws_graph_dither((const uint8_t *)matrix, capacity,
                    (uint8_t *)lanes[i], count * sizeof(float), AV_HAVE_BIGENDIAN,
                    log_size, x, y, offset[i]));
    }
}

static inline void ff_vive_sws_affine(float *const lane[4], const void *coeff,
                                     const void *offset, float *snapshot, int count, uint32_t mask)
{
    size_t span = (size_t)count * sizeof(float);
    for (int i = 0; i < 4; i++)
        sws_graph_transfer((const uint8_t *)lane[i], sizeof(float), (uint8_t *)(snapshot + i * count),
                           sizeof(float), sizeof(float), count, 0);
    for (int i = 0; i < 4; i++)
        av_assert0(vive_sws_graph_affine((const uint8_t *)snapshot, 4 * span, coeff,
                    sizeof(float[4][4]), offset, sizeof(float[4]), (uint8_t *)lane[i],
                    span, i, mask, AV_HAVE_BIGENDIAN));
}
