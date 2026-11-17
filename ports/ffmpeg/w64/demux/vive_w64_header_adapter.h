/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_w64.h"
#include "vive_w64_prefix_adapter.h"

bool ff_vive_w64_read_text(uint64_t io, uint64_t size, uint64_t *ptr, uint64_t *status)
{
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    char *value = av_malloc(size + 1);
    int ret = value ? avio_get_str16le(pb, size, value, size) : AVERROR(ENOMEM);
    if (ret >= 0)
        avio_skip(pb, size - ret);
    *ptr = (uintptr_t)value;
    *status = (uint32_t)ret;
    return true;
}

bool ff_vive_w64_release_text(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}

bool ff_vive_w64_store_text(uint64_t context, uint64_t key, uint64_t ptr)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    av_dict_set(&s->metadata, (const char *)(uintptr_t)key,
                (const char *)(uintptr_t)ptr, AV_DICT_DONT_STRDUP_VAL);
    return true;
}

bool ff_vive_w64_summary_filesize(uint64_t context, uint64_t *size)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    *size = avio_size(s->pb);
    return true;
}

bool ff_vive_w64_summary_position(uint64_t io, uint64_t *position)
{
    *position = avio_tell((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_w64_summary_word(uint64_t io, uint64_t *value)
{
    *value = avio_rl32((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_w64_summary_eof(uint64_t io, uint64_t *ended)
{
    *ended = avio_feof((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_w64_summary_key(uint64_t io, uint64_t key)
{
    uint8_t *name = (uint8_t *)(uintptr_t)key;
    memset(name, 0, 5);
    avio_read((AVIOContext *)(uintptr_t)io, name, 4);
    return true;
}

bool ff_vive_w64_summary_skip(uint64_t io, uint64_t size)
{
    avio_skip((AVIOContext *)(uintptr_t)io, (int64_t)size);
    return true;
}

typedef struct W64InputChunk {
    AVFormatContext *format;
    AVIOContext *io;
    AVStream *stream;
    WAVDemuxContext *wav;
    uint8_t *guid;
} W64InputChunk;

bool ff_vive_w64_next_guid(uint64_t context, uint64_t *complete, uint64_t *head, uint64_t *tail)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    *complete = avio_read(c->io, c->guid, 16) == 16;
    *head = *complete ? AV_RB64(c->guid) : 0;
    *tail = *complete ? AV_RB64(c->guid + 8) : 0;
    return true;
}

bool ff_vive_w64_read64(uint64_t io, uint64_t *value)
{
    *value = avio_rl64((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_w64_seekable(uint64_t io, uint64_t *value)
{
    *value = ((AVIOContext *)(uintptr_t)io)->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_w64_format_header(uint64_t context, uint64_t bytes, uint64_t *status)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    *status = (uint32_t)ff_get_wav_header(c->format, c->io, c->stream->codecpar, bytes, 0);
    return true;
}

bool ff_vive_w64_format_fields(uint64_t context, uint64_t *align, uint64_t *channels, uint64_t *bits)
{
    const W64InputChunk *c = (void *)(uintptr_t)context;
    const AVCodecParameters *par = c->stream->codecpar;
    *align = par->block_align;
    *channels = par->ch_layout.nb_channels;
    *bits = par->bits_per_coded_sample;
    return true;
}

bool ff_vive_w64_warn_align(uint64_t context, uint64_t previous)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    av_log(c->format, AV_LOG_WARNING, "invalid block_align: %d, broken file.\n", (int)previous);
    return true;
}

bool ff_vive_w64_put_align(uint64_t context, uint64_t value)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    c->stream->codecpar->block_align = value;
    return true;
}

bool ff_vive_w64_publish_pts(uint64_t context)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    avpriv_set_pts_info(c->stream, 64, 1, c->stream->codecpar->sample_rate);
    return true;
}

bool ff_vive_w64_duration(uint64_t context, uint64_t *duration)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    *duration = c->stream->duration;
    return true;
}

bool ff_vive_w64_put_duration(uint64_t context, uint64_t duration)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    c->stream->duration = (int64_t)duration;
    return true;
}

bool ff_vive_w64_data_end(uint64_t context, uint64_t position)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    c->wav->data_end = (int64_t)position;
    return true;
}

bool ff_vive_w64_unknown(uint64_t context)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    av_log(c->format, AV_LOG_DEBUG, "unknown guid: "FF_PRI_GUID"\n", FF_ARG_GUID(c->guid));
    return true;
}

bool ff_vive_w64_wav_metadata(uint64_t context)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    ff_metadata_conv_ctx(c->format, NULL, wav_metadata_conv);
    return true;
}

bool ff_vive_w64_info_metadata(uint64_t context)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    ff_metadata_conv_ctx(c->format, NULL, ff_riff_info_conv);
    return true;
}

bool ff_vive_w64_stream_probe(uint64_t context)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    handle_stream_probing(c->stream);
    return true;
}

bool ff_vive_w64_raw_parse(uint64_t context)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    ffstream(c->stream)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    return true;
}

bool ff_vive_w64_seek_data(uint64_t io, uint64_t at)
{
    avio_seek((AVIOContext *)(uintptr_t)io, (int64_t)at, SEEK_SET);
    return true;
}

bool ff_vive_w64_spdif(uint64_t context)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    set_spdif(c->format, c->wav);
    return true;
}

bool ff_vive_w64_max_size(uint64_t context)
{
    W64InputChunk *c = (void *)(uintptr_t)context;
    set_max_size(c->stream, c->wav);
    return true;
}

static int ff_vive_w64_header(AVFormatContext *s)
{
    AVIOContext *pb = s->pb;
    WAVDemuxContext *wav = s->priv_data;
    AVStream *st;
    uint8_t guid[16];
    int ret = ff_vive_w64_prefix(s, pb, wav, guid, &st);
    if (ret < 0)
        return ret;
    W64InputChunk input = { s, pb, st, wav, guid };
    char key[5];
    uint64_t status;
    if (!vive_w64_read_chunks((uintptr_t)&input, (uintptr_t)s, (uintptr_t)pb, (uintptr_t)key,
                              FF_SANE_NB_CHANNELS, (uint32_t)AVERROR_INVALIDDATA,
                              (uint32_t)AVERROR_EOF, &status))
        return AVERROR_INVALIDDATA;
    return (int32_t)status;
}
