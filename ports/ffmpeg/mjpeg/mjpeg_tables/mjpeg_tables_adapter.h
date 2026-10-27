/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg's MJPEG decoder by Fabrice Bellard and Michael Niedermayer. */
#ifdef VIVE_MJPEG_TABLES_LOCAL
#include VIVE_MJPEG_TABLES_LOCAL
#else
#include "tables_vive.h"
#endif

static int mjpeg_parse_len(MJpegDecodeContext *s, int *plen, const char *name)
{
    uint64_t used, declared, payload, valid;
    int left = FFMAX(0, bytestream2_get_bytes_left(&s->gB));
    if (!vive_jpeg_marker_length(s->gB.buffer, left, &used, &declared, &payload, &valid))
        return AVERROR_BUG;
    s->gB.buffer += used;
    if (!valid) {
        av_log(s->avctx, AV_LOG_ERROR, "%s: invalid len %d\n", name, (int)declared);
        return AVERROR_INVALIDDATA;
    }
    *plen = payload;
    return 0;
}

typedef struct JpegQuantJob {
    MJpegDecodeContext *s;
    const uint8_t *values;
} JpegQuantJob;

bool ff_vive_jpeg_quant_zero(uint64_t raw, uint64_t used, uint64_t explode)
{
    JpegQuantJob *job = (JpegQuantJob *)(uintptr_t)raw;
    job->s->gB.buffer = job->values + used;
    av_log(job->s->avctx, explode ? AV_LOG_ERROR : AV_LOG_WARNING, "dqt: 0 quant value\n");
    return true;
}

int ff_mjpeg_decode_dqt(MJpegDecodeContext *s)
{
    int len, ret = mjpeg_parse_len(s, &len, "dqt");
    if (ret < 0)
        return ret;
    for (;;) {
        uint64_t action, wide, id, used, scale, refused;
        if (!vive_jpeg_quant_header(s->gB.buffer, len, &action, &wide, &id))
            return AVERROR_BUG;
        if (!action)
            return 0;
        s->gB.buffer++;
        len--;
        if (action > 1) {
            if (action == 2)
                av_log(s->avctx, AV_LOG_ERROR, "dqt: invalid precision\n");
            return AVERROR_INVALIDDATA;
        }
        av_log(s->avctx, AV_LOG_DEBUG, "index=%d\n", (int)id);
        JpegQuantJob job = { s, s->gB.buffer };
        if (!vive_jpeg_quant_values(job.values, len, (uint8_t *)s->quant_matrixes[id],
                                    sizeof(s->quant_matrixes[id]), wide, HAVE_BIGENDIAN,
                                    !!(s->avctx->err_recognition & AV_EF_EXPLODE), (uintptr_t)&job,
                                    &used, &scale, &refused))
            return AVERROR_BUG;
        s->gB.buffer = job.values + used;
        if (refused)
            return AVERROR_INVALIDDATA;
        len -= used;
        s->qscale[id] = scale;
        av_log(s->avctx, AV_LOG_DEBUG, "qscale[%d]: %d\n", (int)id, (int)scale);
    }
}

int ff_mjpeg_decode_dht(MJpegDecodeContext *s)
{
    int len, ret = mjpeg_parse_len(s, &len, "dht");
    if (ret < 0)
        return ret;
    for (;;) {
        const uint8_t *table = s->gB.buffer;
        uint64_t action, kind, id, count, used;
        if (!vive_jpeg_huff_header(table, len, &action, &kind, &id, &count, &used))
            return AVERROR_BUG;
        s->gB.buffer += used;
        if (!action)
            return 0;
        if (action != 1)
            return AVERROR_INVALIDDATA;
        len -= used;
        ff_vlc_free(&s->vlcs[kind][id]);
        av_log(s->avctx, AV_LOG_DEBUG, "class=%d index=%d nb_codes=%d\n",
               (int)kind, (int)id, (int)count);
        ret = ff_mjpeg_build_vlc(&s->vlcs[kind][id], table, table + 17, kind, s->avctx);
        if (ret < 0)
            return ret;
        if (kind) {
            ff_vlc_free(&s->vlcs[2][id]);
            ret = ff_mjpeg_build_vlc(&s->vlcs[2][id], table, table + 17, 0, s->avctx);
            if (ret < 0)
                return ret;
        }
        if (!vive_jpeg_huff_save(table, used, s->raw_huffman_lengths[kind][id], 16,
                                s->raw_huffman_values[kind][id], 256, count))
            return AVERROR_BUG;
    }
}
