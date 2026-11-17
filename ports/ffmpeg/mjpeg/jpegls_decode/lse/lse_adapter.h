/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg JPEG-LS decoder, Copyright (c) 2003 Michael Niedermayer
 * and Copyright (c) 2006 Konstantin Shishkov. */
#include "lse_vive.h"

typedef struct JLSMarker {
    MJpegDecodeContext *s;
    const uint8_t *begin;
} JLSMarker;

static MJpegDecodeContext *jls_marker_position(uint64_t job, uint64_t at, uint64_t index)
{
    JLSMarker *m = (JLSMarker *)(uintptr_t)job;
    m->s->gB.buffer = m->begin + at;
    m->s->palette_index = index;
    return m->s;
}

bool ff_vive_jls_lse_preset(uint64_t job, uint64_t at, uint64_t maxval, uint64_t t1, uint64_t t2,
                            uint64_t t3, uint64_t reset)
{
    JLSMarker *m = (JLSMarker *)(uintptr_t)job;
    MJpegDecodeContext *s = m->s;
    s->gB.buffer = m->begin + at;
    s->maxval = maxval;
    s->t1 = t1;
    s->t2 = t2;
    s->t3 = t3;
    s->reset = reset;
    if (s->avctx->debug & FF_DEBUG_PICT_INFO)
        av_log(s->avctx, AV_LOG_DEBUG, "Coding parameters maxval:%d T1:%d T2:%d T3:%d reset:%d\n",
               s->maxval, s->t1, s->t2, s->t3, s->reset);
    return true;
}

bool ff_vive_jls_lse_palette_note(uint64_t job, uint64_t at, uint64_t index,
                                  uint64_t id, uint64_t tid, uint64_t width, uint64_t last)
{
    MJpegDecodeContext *s = jls_marker_position(job, at, index);
    if (s->avctx->debug & FF_DEBUG_PICT_INFO)
        av_log(s->avctx, AV_LOG_DEBUG, "LSE palette %d tid:%d wt:%d maxtab:%d\n",
               (int)id, (int)tid, (int)width, (int)last);
    return true;
}

bool ff_vive_jls_lse_message(uint64_t job, uint64_t at, uint64_t index,
                             uint64_t kind, uint64_t detail)
{
    MJpegDecodeContext *s = jls_marker_position(job, at, index);
    switch (kind) {
    case 1: av_log(s->avctx, AV_LOG_ERROR, "invalid id %d\n", (int)detail); break;
    case 2: avpriv_request_sample(s->avctx, "wt %d", (int)detail); break;
    case 3: avpriv_request_sample(s->avctx, ">8bit palette"); break;
    case 4: avpriv_request_sample(s->avctx, "oversize image"); break;
    }
    return true;
}

static bool jls_palette_format(int format)
{
    return format == AV_PIX_FMT_GRAY8 || format == AV_PIX_FMT_PAL8;
}

int ff_jpegls_decode_lse(MJpegDecodeContext *s)
{
    JLSMarker marker = { s, s->gB.buffer };
    bool accepts = jls_palette_format(s->avctx->pix_fmt) && s->picture_ptr &&
                   jls_palette_format(s->picture_ptr->format);
    uint8_t *palette = accepts ? s->picture_ptr->data[1] : NULL;
    uint64_t used, index, force, id, status;
    if (!vive_jls_lse_marker(marker.begin, bytestream2_get_bytes_left(&s->gB),
                             palette, palette ? AVPALETTE_SIZE : 0, (uintptr_t)&marker,
                             s->maxval, s->avctx->bits_per_raw_sample, accepts, HAVE_BIGENDIAN,
                             s->palette_index, s->force_pal8, &used, &index, &force, &id, &status))
        return AVERROR_INVALIDDATA;
    s->gB.buffer = marker.begin + used;
    s->palette_index = index;
    s->force_pal8 = force;
    switch (status) {
    case 0:
        ff_dlog(s->avctx, "ID=%i, T=%i,%i,%i\n", (int)id, s->t1, s->t2, s->t3);
        return 0;
    case 1: return 1;
    case 3: return AVERROR_PATCHWELCOME;
    case 4: return AVERROR(ENOSYS);
    default: return AVERROR_INVALIDDATA;
    }
}
