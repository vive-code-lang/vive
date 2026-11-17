/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "demux_picture_abi.h"

typedef struct FlacPictureInput {
    AVFormatContext *s;
    uint8_t **owner, *source;
    AVBufferRef *picture;
    int size, repair, error, type, codec, desc, width, height, at, length, have;
} FlacPictureInput;
static inline FlacPictureInput *flac_picture_input(uint64_t ref) { return (FlacPictureInput *)(uintptr_t)ref; }
static bool flac_picture_error(FlacPictureInput *p, int error) { p->error = error; return false; }

bool ff_vfp_mime(uint64_t i, const uint8_t *name, size_t n, uint64_t *codec, uint64_t *match)
{
    const CodecMime *row = &ff_id3v2_mime_tags[i];
    *codec = row->id;
    *match = strlen(row->str) == n && (!n || !memcmp(name, row->str, n));
    return true;
}
bool ff_vfp_unknown(uint64_t ref, const uint8_t *name, size_t n)
{
    av_log(flac_picture_input(ref)->s, AV_LOG_WARNING, "Unknown attached picture mimetype: %.*s.\n",
           (int)n, n ? (const char *)name : "");
    return true;
}
bool ff_vfp_report(uint64_t ref, uint64_t issue, uint64_t a, uint64_t b)
{
    AVFormatContext *s = flac_picture_input(ref)->s;
    switch (issue) {
    case 0: av_log(s, AV_LOG_ERROR, "Attached picture metadata block too short\n"); break;
    case 1: av_log(s, AV_LOG_ERROR, "Invalid picture type: %d.\n", (int)a); break;
    case 2: av_log(s, AV_LOG_ERROR, "Could not read mimetype from an attached picture.\n"); break;
    case 4: av_log(s, AV_LOG_ERROR, "Attached picture metadata block too big %"PRIu32"\n", (uint32_t)a); break;
    case 5: av_log(s, AV_LOG_INFO, "Correcting truncated metadata picture size from %"PRIu32" to %"PRIu32"\n",
                   (uint32_t)a, (uint32_t)b); break;
    }
    return true;
}
bool ff_vfp_fields(uint64_t ref, uint64_t kind, uint64_t codec, uint64_t desc, uint64_t width,
                   uint64_t height, uint64_t at, uint64_t length, uint64_t have)
{
    FlacPictureInput *p = flac_picture_input(ref);
    p->type = kind;
    p->codec = codec;
    p->desc = desc;
    p->width = width;
    p->height = height;
    p->at = at;
    p->length = length;
    p->have = have;
    return true;
}
bool ff_vfp_inspect(uint64_t ref, uint64_t *storage)
{
    FlacPictureInput *p = flac_picture_input(ref);
    return vive_flac_demux_picture_layout(ref, p->source, FFMAX(p->size, 0), FF_ARRAY_ELEMS(ff_id3v2_picture_types),
        !!(p->s->error_recognition & AV_EF_EXPLODE), p->repair, storage);
}
bool ff_vfp_adopt(uint64_t ref)
{
    FlacPictureInput *p = flac_picture_input(ref);
    p->picture = av_buffer_create(p->source, p->size + AV_INPUT_BUFFER_PADDING_SIZE, av_buffer_default_free, NULL, 0);
    if (!p->picture)
        return flac_picture_error(p, AVERROR(ENOMEM));
    *p->owner = NULL;
    p->picture->data += p->at;
    p->picture->size = p->length + AV_INPUT_BUFFER_PADDING_SIZE;
    return true;
}
bool ff_vfp_allocate(uint64_t ref)
{
    FlacPictureInput *p = flac_picture_input(ref);
    p->picture = av_buffer_alloc(p->length + AV_INPUT_BUFFER_PADDING_SIZE);
    return p->picture ? true : flac_picture_error(p, AVERROR(ENOMEM));
}
bool ff_vfp_copy_payload(uint64_t ref)
{
    FlacPictureInput *p = flac_picture_input(ref);
    memcpy(p->picture->data, p->source + p->at, p->have);
    return true;
}
bool ff_vfp_read_tail(uint64_t ref)
{
    FlacPictureInput *p = flac_picture_input(ref);
    int ret = ffio_read_size(p->s->pb, p->picture->data + p->have, p->length - p->have);
    return ret < 0 ? flac_picture_error(p, ret) : true;
}
bool ff_vfp_pad(uint64_t ref, uint64_t *signature)
{
    FlacPictureInput *p = flac_picture_input(ref);
    memset(p->picture->data + p->length, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    *signature = AV_RB64(p->picture->data);
    return true;
}
bool ff_vfp_mark_png(uint64_t ref) { flac_picture_input(ref)->codec = AV_CODEC_ID_PNG; return true; }
bool ff_vfp_attach(uint64_t ref)
{
    FlacPictureInput *p = flac_picture_input(ref);
    int ret = ff_add_attached_pic(p->s, NULL, NULL, &p->picture, 0);
    if (ret < 0)
        return flac_picture_error(p, ret);
    AVStream *st = p->s->streams[p->s->nb_streams - 1];
    st->codecpar->codec_id = p->codec;
    st->codecpar->width = p->width;
    st->codecpar->height = p->height;
    av_dict_set(&st->metadata, "comment", ff_id3v2_picture_types[p->type], 0);
    if (p->desc)
        av_dict_set(&st->metadata, "title", (char *)p->source + p->desc, 0);
    return true;
}

int ff_flac_parse_picture(AVFormatContext *s, uint8_t **bufp, int size, int truncate_workaround)
{
    FlacPictureInput p = { .s = s, .owner = bufp, .source = *bufp, .size = size,
        .repair = truncate_workaround && s->strict_std_compliance <= FF_COMPLIANCE_NORMAL,
        .error = AVERROR_INVALIDDATA };
    bool ok = vive_flac_demux_picture((uintptr_t)&p);
    av_buffer_unref(&p.picture);
    return ok ? 0 : p.error;
}
