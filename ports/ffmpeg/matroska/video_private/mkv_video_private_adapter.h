/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_video_private.h"

typedef struct MkvVideoPrivate {
    MatroskaTrack *track;
    AVCodecParameters *par;
    void *log;
    int *offset;
} MkvVideoPrivate;

static MkvVideoPrivate *mkv_vp(uint64_t h) { return (MkvVideoPrivate *)(uintptr_t)h; }

bool ff_vive_mkv_vp_tag(uint64_t h, uint64_t at, uint64_t *tag)
{
    EbmlBin *bin = &mkv_vp(h)->track->codec_priv;
    return vive_mkv_qt_descriptor(bin->data, bin->size, at, 0, tag);
}

bool ff_vive_mkv_vp_lookup(uint64_t h, uint64_t table, uint64_t tag, uint64_t *id)
{
    const AVCodecTag *entries = table == 2 ? ff_codec_bmp_tags : table == 1 ? ff_codec_movvideo_tags : ff_codec_movaudio_tags;
    *id = ff_codec_get_id(entries, tag);
    return true;
}

bool ff_vive_mkv_vp_expand(uint64_t h, uint64_t size, uint64_t *status)
{
    EbmlBin *bin = &mkv_vp(h)->track->codec_priv;
    *status = av_buffer_realloc(&bin->buf, size);
    return true;
}

bool ff_vive_mkv_vp_shift(uint64_t h, uint64_t size)
{
    EbmlBin *bin = &mkv_vp(h)->track->codec_priv;
    bin->data = bin->buf->data;
    bin->size = size + 4;
    return vive_mkv_qt_prepend(bin->data, bin->size, size);
}

bool ff_vive_mkv_vp_vfw(uint64_t h, uint64_t size, uint64_t bits, uint64_t tag, uint64_t codec)
{
    MkvVideoPrivate *v = mkv_vp(h);
    v->track->codec_priv.size = size;
    v->track->ms_compat = 1;
    v->par->bits_per_coded_sample = bits;
    v->par->codec_tag = tag;
    v->par->codec_id = codec;
    *v->offset = 40;
    return true;
}

bool ff_vive_mkv_vp_qt_depth(uint64_t h, uint64_t *size, uint64_t *depth)
{
    EbmlBin *b = &mkv_vp(h)->track->codec_priv;
    *size = b->size;
    return vive_mkv_qt_descriptor(b->data, b->size, 0, 1, depth);
}

bool ff_vive_mkv_vp_unknown(uint64_t h, uint64_t tag)
{
    av_log(mkv_vp(h)->log, AV_LOG_ERROR, "mov FourCC not found %s.\n", av_fourcc2str(tag));
    return true;
}

bool ff_vive_mkv_vp_palette(uint64_t h, uint64_t codec, uint64_t *used)
{
    MatroskaTrack *t = mkv_vp(h)->track;
    FFIOContext io;
    ffio_init_read_context(&io, t->codec_priv.data, t->codec_priv.size);
    *used = !!ff_get_qtpalette(codec, &io.pub, t->palette);
    return true;
}

bool ff_vive_mkv_vp_qt(uint64_t h, uint64_t codec, uint64_t tag, uint64_t depth, uint64_t palette)
{
    MkvVideoPrivate *v = mkv_vp(h);
    v->par->codec_id = codec;
    v->par->codec_tag = tag;
    if (depth != UINT64_MAX) v->par->bits_per_coded_sample = depth;
    if (palette) v->track->has_palette = 1;
    return true;
}

bool ff_vive_mkv_vp_offset(uint64_t h, uint64_t offset)
{
    *mkv_vp(h)->offset = offset;
    return true;
}

bool ff_vive_mkv_vp_set_tag(uint64_t h, uint64_t tag)
{
    mkv_vp(h)->par->codec_tag = tag;
    return true;
}

bool ff_vive_mkv_vp_size(uint64_t h, uint64_t size)
{
    mkv_vp(h)->track->codec_priv.size = size;
    return true;
}
