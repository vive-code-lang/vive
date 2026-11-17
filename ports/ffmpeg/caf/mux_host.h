/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mux_abi.h"

typedef struct CAFWrite {
    AVFormatContext *format;
    AVPacket *packet;
} CAFWrite;

static CAFWrite *caf_writer(uint64_t job) { return (CAFWrite *)(uintptr_t)job; }
static CAFContext *caf_private(uint64_t job) { return caf_writer(job)->format->priv_data; }
static AVStream *caf_audio(uint64_t job) { return caf_writer(job)->format->streams[0]; }
static AVIOContext *caf_output(uint64_t job) { return caf_writer(job)->format->pb; }

bool ff_vive_caf_mux_stream(uint64_t job, uint64_t *codec, uint64_t *tag, uint64_t *rate,
                            uint64_t *channels, uint64_t *alignment, uint64_t *frames)
{
    const AVCodecParameters *par = caf_audio(job)->codecpar;
    *codec = par->codec_id;
    *tag = ff_codec_get_tag(ff_codec_caf_tags, par->codec_id);
    *rate = par->sample_rate;
    *channels = par->ch_layout.nb_channels;
    *alignment = par->block_align;
    *frames = par->frame_size;
    return true;
}

bool ff_vive_caf_mux_seekable(uint64_t job, uint64_t *yes)
{
    *yes = caf_output(job)->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_caf_mux_bits(uint64_t codec, uint64_t *depth)
{
    *depth = av_get_bits_per_sample(codec);
    return true;
}

bool ff_vive_caf_mux_channel_order(uint64_t job, uint64_t *native)
{
    *native = caf_audio(job)->codecpar->ch_layout.order == AV_CHANNEL_ORDER_NATIVE;
    return true;
}

bool ff_vive_caf_mux_write_channel(uint64_t job)
{
    ff_mov_write_chan(caf_output(job), caf_audio(job)->codecpar->ch_layout.u.mask);
    return true;
}

bool ff_vive_caf_mux_extra_size(uint64_t job, uint64_t *length)
{
    *length = caf_audio(job)->codecpar->extradata_size;
    return true;
}

bool ff_vive_caf_mux_write_extra(uint64_t job)
{
    const AVCodecParameters *par = caf_audio(job)->codecpar;
    avio_write(caf_output(job), par->extradata, par->extradata_size);
    return true;
}

bool ff_vive_caf_mux_error(uint64_t job, uint64_t reason)
{
    static const char *const messages[] = {
        "muxing codec currently unsupported\n", "unsupported codec\n",
        "Muxing variable packet size not supported on non seekable output\n",
        "Muxing variable frame size not supported on non seekable output\n",
    };
    av_log(caf_writer(job)->format, AV_LOG_ERROR, "%s", messages[reason]);
    return true;
}

bool ff_vive_caf_mux_set_frames(uint64_t job, uint64_t frames)
{
    caf_private(job)->frame_size = frames;
    return true;
}

bool ff_vive_caf_mux_set_data(uint64_t job, uint64_t offset)
{
    caf_private(job)->data = offset;
    return true;
}

bool ff_vive_caf_mux_packet_state(uint64_t job, uint64_t *align, uint64_t *frames, uint64_t *used,
                                  uint64_t *ticks)
{
    const CAFContext *caf = caf_private(job);
    *align = caf_audio(job)->codecpar->block_align;
    *frames = caf->frame_size;
    *used = caf->pakt_buf_size;
    *ticks = caf->total_duration;
    return true;
}

bool ff_vive_caf_mux_grow(uint64_t job, uint64_t minimum, uint64_t *success)
{
    CAFContext *caf = caf_private(job);
    uint8_t *buf = av_fast_realloc(caf->pakt_buf, &caf->pakt_buf_alloc_size, minimum);
    *success = !!buf;
    if (buf)
        caf->pakt_buf = buf;
    return true;
}

bool ff_vive_caf_mux_append(uint64_t job, const uint8_t *src, size_t len, uint64_t at, uint64_t next)
{
    CAFContext *caf = caf_private(job);
    memcpy(caf->pakt_buf + at, src, len);
    caf->pakt_buf_size = next;
    return true;
}

bool ff_vive_caf_mux_set_duration(uint64_t job, uint64_t ticks)
{
    caf_private(job)->total_duration = ticks;
    return true;
}

bool ff_vive_caf_mux_emit_packet(uint64_t job)
{
    const AVPacket *pkt = caf_writer(job)->packet;
    avio_write(caf_output(job), pkt->data, pkt->size);
    return true;
}

bool ff_vive_caf_mux_finish_state(uint64_t job, uint64_t *align, uint64_t *frames, uint64_t *used,
                                  uint64_t *ticks, uint64_t *data, uint64_t *count, uint64_t *priming)
{
    ff_vive_caf_mux_packet_state(job, align, frames, used, ticks);
    *data = caf_private(job)->data;
    *count = caf_audio(job)->nb_frames;
    *priming = caf_audio(job)->codecpar->initial_padding;
    return true;
}

bool ff_vive_caf_mux_emit_table(uint64_t job)
{
    CAFContext *caf = caf_private(job);
    avio_write(caf_output(job), caf->pakt_buf, caf->pakt_buf_size);
    return true;
}

bool ff_vive_caf_mux_free_table(uint64_t job)
{
    av_freep(&caf_private(job)->pakt_buf);
    return true;
}

bool ff_vive_caf_mux_creation_time(uint64_t job)
{
    ff_standardize_creation_time(caf_writer(job)->format);
    return true;
}

bool ff_vive_caf_mux_count_meta(uint64_t job, uint64_t *count)
{
    *count = av_dict_count(caf_writer(job)->format->metadata);
    return true;
}

bool ff_vive_caf_mux_next_meta(uint64_t job, uint64_t previous, uint64_t *entry)
{
    *entry = (uintptr_t)av_dict_iterate(caf_writer(job)->format->metadata,
                                        (const AVDictionaryEntry *)(uintptr_t)previous);
    return true;
}

bool ff_vive_caf_mux_meta_lengths(uint64_t handle, uint64_t *key, uint64_t *value)
{
    const AVDictionaryEntry *entry = (const AVDictionaryEntry *)(uintptr_t)handle;
    *key = strlen(entry->key);
    *value = strlen(entry->value);
    return true;
}

bool ff_vive_caf_mux_write_text(uint64_t job, uint64_t handle, uint64_t value)
{
    const AVDictionaryEntry *entry = (const AVDictionaryEntry *)(uintptr_t)handle;
    avio_put_str(caf_output(job), value ? entry->value : entry->key);
    return true;
}

bool ff_vive_caf_mux_put8(uint64_t job, uint64_t value)
{
    avio_w8(caf_output(job), value);
    return true;
}

bool ff_vive_caf_mux_put16(uint64_t job, uint64_t value)
{
    avio_wb16(caf_output(job), value);
    return true;
}

bool ff_vive_caf_mux_put32(uint64_t job, uint64_t value)
{
    avio_wb32(caf_output(job), value);
    return true;
}

bool ff_vive_caf_mux_put64(uint64_t job, uint64_t value)
{
    avio_wb64(caf_output(job), value);
    return true;
}

bool ff_vive_caf_mux_fourcc(uint64_t job, uint64_t value)
{
    avio_wl32(caf_output(job), value);
    return true;
}

bool ff_vive_caf_mux_blob(uint64_t job, const uint8_t *src, size_t len)
{
    avio_write(caf_output(job), src, len);
    return true;
}

bool ff_vive_caf_mux_tell(uint64_t job, uint64_t *offset)
{
    *offset = avio_tell(caf_output(job));
    return true;
}

bool ff_vive_caf_mux_seek(uint64_t job, uint64_t offset)
{
    avio_seek(caf_output(job), (int64_t)offset, SEEK_SET);
    return true;
}

static int caf_write_init(AVFormatContext *s)
{
    CAFWrite job = { .format = s };
    uint64_t status;
    return vive_caf_mux_init((uintptr_t)&job, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

static int caf_write_header(AVFormatContext *s)
{
    CAFWrite job = { .format = s };
    uint64_t status;
    return vive_caf_mux_header((uintptr_t)&job, AVERROR_INVALIDDATA, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

static int caf_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    CAFWrite job = { .format = s, .packet = pkt };
    uint8_t scratch[10];
    uint64_t status;
    return vive_caf_mux_packet((uintptr_t)&job, scratch, sizeof(scratch), pkt->size, pkt->duration,
                               SIZE_MAX, AVERROR(ERANGE), AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

static int caf_write_trailer(AVFormatContext *s)
{
    CAFWrite job = { .format = s };
    return vive_caf_mux_trailer((uintptr_t)&job) ? 0 : AVERROR_INVALIDDATA;
}

static void caf_write_deinit(AVFormatContext *s)
{
    CAFWrite job = { .format = s };
    vive_caf_mux_deinit((uintptr_t)&job);
}
