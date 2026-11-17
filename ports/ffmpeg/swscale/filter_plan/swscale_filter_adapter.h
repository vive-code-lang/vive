/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_filter.h>
#include "libavutil/intfloat.h"
#include <fenv.h>

/* Match the rounding of a multiply and add in this compilation unit. */
static bool swf_contracts(void)
{
    fenv_t saved;
    feholdexcept(&saved);
    volatile double x = 1.0 + 0x1p-27, y = 1.0 - 0x1p-27;
    volatile double residual = x * y - 1.0;
    fesetenv(&saved);
    return residual == -0x1p-54;
}

static int swf_init(int16_t **out, int32_t **positions, int *out_size, int step,
                    int src, int width, int align, int one, int flags, int cpu,
                    const SwsVector *source, const SwsVector *dest, const double params[2],
                    int src_pos, int dst_pos)
{
    uint64_t mode, raw_taps, minimum, taps, unit, zeros;
    uint8_t *raw = NULL, *working = NULL, *row = NULL;
    uint64_t a = av_double2int(params[0]), b = av_double2int(params[1]);
    size_t count = (size_t)width, pos_bytes = (count + 3) * sizeof(**positions);
    bool fused = swf_contracts();
    int ret = AVERROR(ENOMEM);

    emms_c();
    if (!FF_ALLOC_TYPED_ARRAY(*positions, width + 3))
        goto done;
    if (!vive_swf_shape(flags, step, src, width, src_pos, dst_pos, a, &mode, &raw_taps, &unit)) {
        ret = AVERROR(EINVAL);
        goto done;
    }
    size_t raw_pitch = raw_taps * sizeof(int64_t);
    raw = av_malloc_array(count, raw_pitch);
    if (!raw)
        goto done;
    av_assert0(vive_swf_raw(raw, count * raw_pitch, (uint8_t *)*positions, pos_bytes,
                            mode, raw_taps, unit, src, width, step, src_pos, dst_pos,
                            a, b, HAVE_BIGENDIAN, fused));
    int extended = raw_taps;
    if (source)
        extended += source->length - 1;
    if (dest)
        extended += dest->length - 1;
    av_assert0(extended > 0);
    size_t ext_pitch = extended * sizeof(int64_t);
    working = av_calloc(count, ext_pitch);
    if (!working)
        goto done;
    av_assert0(vive_swf_expand(raw, count * raw_pitch,
                               source ? (const uint8_t *)source->coeff : NULL,
                               source ? source->length * sizeof(*source->coeff) : 0,
                               working, count * ext_pitch, (uint8_t *)*positions, pos_bytes,
                               width, raw_taps, extended, HAVE_BIGENDIAN, fused));
    av_freep(&raw);
    av_assert0(vive_swf_trim(working, count * ext_pitch, (uint8_t *)*positions, pos_bytes,
                             width, extended, unit, HAVE_BIGENDIAN, &minimum));
    av_assert0(vive_swf_aligned(minimum, align, !!PPC_ALTIVEC(cpu),
                                (HAVE_MMX && (cpu & AV_CPU_FLAG_MMX)) || have_neon(cpu),
                                have_lasx(cpu) || have_lsx(cpu), &taps));
    if (taps >= MAX_FILTER_SIZE * 16 / ((flags & SWS_ACCURATE_RND) ? APCK_SIZE : 16)) {
        ret = RETCODE_USE_CASCADE;
        goto done;
    }
    *out_size = taps;
    if (flags & SWS_PRINT_INFO)
        av_log(NULL, AV_LOG_VERBOSE, "SwScaler: reducing / aligning filtersize %d -> %d\n",
               extended, *out_size);
    row = av_malloc_array(taps, sizeof(int64_t));
    if (!row)
        goto done;
    *out = av_calloc(count + 3, taps * sizeof(**out));
    if (!*out)
        goto done;
    av_assert0(vive_swf_finish(working, count * ext_pitch, (uint8_t *)*positions, pos_bytes,
                               row, taps * sizeof(int64_t), (uint8_t *)*out,
                               (count + 3) * taps * sizeof(**out), width, src, extended, taps,
                               minimum, !!(flags & SWS_BITEXACT), one, HAVE_BIGENDIAN, &zeros));
    while (zeros--)
        av_log(NULL, AV_LOG_WARNING, "SwScaler: zero vector in scaling\n");
    ret = 0;
done:
    if (ret < 0)
        av_log(NULL, ret == RETCODE_USE_CASCADE ? AV_LOG_DEBUG : AV_LOG_ERROR,
               "sws: initFilter failed\n");
    av_free(row);
    av_free(working);
    av_free(raw);
    return ret;
}
