/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The Surface muxer owns the order of these AVFormat/AVIO operations.
 * The opaque handles belong to FFmpeg for the duration of each callback. */
#include "mux_abi.h"
#include "picture_adapter.h"

static AVFormatContext *fm_context(uint64_t ref) { return (AVFormatContext *)(uintptr_t)ref; }
static FlacMuxerContext *fm_private(uint64_t ref) { return fm_context(ref)->priv_data; }
static AVPacket *fm_packet(uint64_t ref) { return (AVPacket *)(uintptr_t)ref; }

bool ff_vive_flacf_options(uint64_t ref, uint64_t *count, uint64_t *padding, uint64_t *explode)
{
    AVFormatContext *s = fm_context(ref);
    *count = s->nb_streams;
    *padding = (int64_t)s->metadata_header_padding;
    *explode = !!(s->error_recognition & AV_EF_EXPLODE);
    return true;
}

bool ff_vive_flacf_state(uint64_t ref, uint64_t *audio, uint64_t *waiting, uint64_t *header)
{
    FlacMuxerContext *c = fm_private(ref);
    *audio = (int64_t)c->audio_stream_idx;
    *waiting = c->waiting_pics;
    *header = c->write_header;
    return true;
}

bool ff_vive_flacf_stream(uint64_t ref, uint64_t index, uint64_t *audio, uint64_t *video,
                          uint64_t *flac, uint64_t *gif, uint64_t *attached)
{
    const AVStream *st = fm_context(ref)->streams[index];
    *audio = st->codecpar->codec_type == AVMEDIA_TYPE_AUDIO;
    *video = st->codecpar->codec_type == AVMEDIA_TYPE_VIDEO;
    *flac = st->codecpar->codec_id == AV_CODEC_ID_FLAC;
    *gif = st->codecpar->codec_id == AV_CODEC_ID_GIF;
    *attached = !!(st->disposition & AV_DISPOSITION_ATTACHED_PIC);
    return true;
}

bool ff_vive_flacf_audio(uint64_t ref, uint64_t index)
{
    fm_private(ref)->audio_stream_idx = (int)(int64_t)index;
    return true;
}

bool ff_vive_flacf_waiting(uint64_t ref, uint64_t waiting)
{
    fm_private(ref)->waiting_pics = waiting;
    return true;
}

bool ff_vive_flacf_layout(uint64_t ref, uint64_t index, uint64_t *native,
                          uint64_t *mask, uint64_t *tagged)
{
    AVFormatContext *s = fm_context(ref);
    const AVChannelLayout *layout = &s->streams[index]->codecpar->ch_layout;
    *native = layout->order == AV_CHANNEL_ORDER_NATIVE;
    *mask = *native ? layout->u.mask : 0;
    *tagged = av_dict_get(s->metadata, "WAVEFORMATEXTENSIBLE_CHANNEL_MASK", NULL, 0) != NULL;
    return true;
}

bool ff_vive_flacf_set_mask(uint64_t ref, uint64_t mask)
{
    char text[32];
    snprintf(text, sizeof(text), "0x%"PRIx64, mask);
    av_dict_set(&fm_context(ref)->metadata, "WAVEFORMATEXTENSIBLE_CHANNEL_MASK", text, 0);
    return true;
}

bool ff_vive_flacf_diag(uint64_t ref, uint64_t diagnostic, uint64_t index, uint64_t *code)
{
    AVFormatContext *s = fm_context(ref);
    static const struct { int level, error; const char *text; } diagnostics[] = {
        {AV_LOG_ERROR, AVERROR(EINVAL), "Invalid audio stream. Exactly one FLAC audio stream is required.\n"},
        {AV_LOG_WARNING, 0, "Video stream #%d is not an attached picture. Ignoring\n"},
        {AV_LOG_ERROR, AVERROR_PATCHWELCOME, "GIF image support is not implemented.\n"},
        {AV_LOG_ERROR, AVERROR(EINVAL), "Can't write attached pictures without a header.\n"},
        {AV_LOG_ERROR, AVERROR(EINVAL), "Only audio streams and pictures are allowed in FLAC.\n"},
        {AV_LOG_ERROR, AVERROR(EINVAL), "No audio stream present.\n"},
        {AV_LOG_WARNING, 0, "A WAVEFORMATEXTENSIBLE_CHANNEL_MASK is already present, this muxer will not overwrite it.\n"},
        {0, AVERROR(EINVAL), NULL},
        {AV_LOG_ERROR, 0, "Out of memory in packet queue; skipping attached pictures\n"},
        {AV_LOG_WARNING, 0, "Got more than one picture in stream %d, ignoring.\n"},
        {AV_LOG_ERROR, 0, "Out of memory queueing an attached picture; skipping\n"},
        {AV_LOG_WARNING, 0, "No packets were sent for some of the attached pictures.\n"},
        {AV_LOG_WARNING, 0, "unable to rewrite FLAC header.\n"}
    };
    if (diagnostics[diagnostic].text)
        av_log(s, diagnostics[diagnostic].level, diagnostics[diagnostic].text, (int)index);
    *code = (int64_t)diagnostics[diagnostic].error;
    return true;
}

bool ff_vive_flacf_prefix(uint64_t ref, uint64_t *result)
{
    AVFormatContext *s = fm_context(ref);
    AVCodecParameters *p = s->streams[fm_private(ref)->audio_stream_idx]->codecpar;
    *result = (int64_t)ff_flac_write_header(s->pb, p->extradata, p->extradata_size, 0);
    return true;
}

bool ff_vive_flacf_saved_picture(uint64_t ref, uint64_t index, uint64_t *packet)
{
    *packet = (uintptr_t)fm_context(ref)->streams[index]->priv_data;
    return true;
}

bool ff_vive_flacf_picture(uint64_t ref, uint64_t packet, uint64_t *result)
{
    *result = (int64_t)flac_write_picture(fm_context(ref), fm_packet(packet));
    return true;
}

bool ff_vive_flacf_unref(uint64_t packet)
{
    av_packet_unref(fm_packet(packet));
    return true;
}

static const char *fm_vendor(const AVFormatContext *s)
{
    return s->flags & AVFMT_FLAG_BITEXACT ? "ffmpeg" : LIBAVFORMAT_IDENT;
}

bool ff_vive_flacf_comments_length(uint64_t ref, uint64_t *size)
{
    AVFormatContext *s = fm_context(ref);
    ff_metadata_conv(&s->metadata, ff_vorbiscomment_metadata_conv, NULL);
    *size = (int64_t)ff_vorbiscomment_length(s->metadata, fm_vendor(s), NULL, 0);
    return true;
}

bool ff_vive_flacf_comments_write(uint64_t ref)
{
    AVFormatContext *s = fm_context(ref);
    ff_vorbiscomment_write(s->pb, s->metadata, fm_vendor(s), NULL, 0);
    return true;
}

bool ff_vive_flacf_wb32(uint64_t ref, uint64_t value)
{
    avio_wb32(fm_context(ref)->pb, value);
    return true;
}

bool ff_vive_flacf_zeros(uint64_t ref, uint64_t length)
{
    ffio_fill(fm_context(ref)->pb, 0, length);
    return true;
}

bool ff_vive_flacf_packet_parts(uint64_t packet, uint64_t *extra, uint64_t *length)
{
    AVPacket *p = fm_packet(packet);
    size_t size;
    *extra = av_packet_get_side_data(p, AV_PKT_DATA_NEW_EXTRADATA, &size) ? size : 0;
    *length = p->size;
    return true;
}

bool ff_vive_flacf_store_extra(uint64_t ref, uint64_t packet)
{
    FlacMuxerContext *c = fm_private(ref);
    memcpy(c->streaminfo, av_packet_get_side_data(fm_packet(packet), AV_PKT_DATA_NEW_EXTRADATA, NULL),
           sizeof(c->streaminfo));
    c->updated_streaminfo = 1;
    return true;
}

bool ff_vive_flacf_write_audio(uint64_t ref, uint64_t packet)
{
    AVPacket *p = fm_packet(packet);
    avio_write(fm_context(ref)->pb, p->data, p->size);
    return true;
}

bool ff_vive_flacf_pop(uint64_t ref, uint64_t *packet)
{
    AVPacket *p = ffformatcontext(fm_context(ref))->pkt;
    *packet = avpriv_packet_list_get(&fm_private(ref)->queue, p) < 0 ? 0 : (uintptr_t)p;
    return true;
}

bool ff_vive_flacf_picture_status(uint64_t ref, uint64_t packet, uint64_t *index,
                                  uint64_t *attached, uint64_t *frames)
{
    *index = fm_packet(packet)->stream_index;
    AVStream *st = fm_context(ref)->streams[*index];
    *attached = !!(st->disposition & AV_DISPOSITION_ATTACHED_PIC);
    *frames = st->nb_frames;
    return true;
}

bool ff_vive_flacf_enqueue(uint64_t ref, uint64_t packet, uint64_t *code)
{
    *code = (int64_t)avpriv_packet_list_put(&fm_private(ref)->queue, fm_packet(packet), NULL, 0);
    return true;
}

bool ff_vive_flacf_clone_picture(uint64_t ref, uint64_t packet, uint64_t *saved)
{
    AVPacket *p = fm_packet(packet);
    AVStream *st = fm_context(ref)->streams[p->stream_index];
    st->priv_data = av_packet_clone(p);
    *saved = st->priv_data != NULL;
    return true;
}

bool ff_vive_flacf_patch_state(uint64_t ref, uint64_t *updated, uint64_t *seekable)
{
    *updated = fm_private(ref)->updated_streaminfo;
    *seekable = !!(fm_context(ref)->pb->seekable & AVIO_SEEKABLE_NORMAL);
    return true;
}

bool ff_vive_flacf_tell(uint64_t ref, uint64_t *at)
{
    *at = avio_tell(fm_context(ref)->pb);
    return true;
}

bool ff_vive_flacf_seek(uint64_t ref, uint64_t at)
{
    avio_seek(fm_context(ref)->pb, (int64_t)at, SEEK_SET);
    return true;
}

bool ff_vive_flacf_write_info(uint64_t ref)
{
    FlacMuxerContext *c = fm_private(ref);
    avio_write(fm_context(ref)->pb, c->streaminfo, sizeof(c->streaminfo));
    return true;
}

bool ff_vive_flacf_clear_queue(uint64_t ref)
{
    avpriv_packet_list_free(&fm_private(ref)->queue);
    return true;
}

bool ff_vive_flacf_free_picture(uint64_t ref, uint64_t index)
{
    av_packet_free((AVPacket **)&fm_context(ref)->streams[index]->priv_data);
    return true;
}

static int fm_call(AVFormatContext *s, bool (*callback)(uint64_t, uint64_t *))
{
    uint64_t result;
    return callback((uintptr_t)s, &result) ? (int)(int64_t)result : AVERROR_BUG;
}

static int flac_init(AVFormatContext *s) { return fm_call(s, vive_flac_format_mux_init); }
static int flac_write_header(AVFormatContext *s) { return fm_call(s, vive_flac_format_mux_header); }
static int flac_write_trailer(AVFormatContext *s) { return fm_call(s, vive_flac_format_mux_trailer); }
static void flac_deinit(AVFormatContext *s) { vive_flac_format_mux_close((uintptr_t)s); }

static int flac_write_packet(AVFormatContext *s, AVPacket *p)
{
    uint64_t result;
    return vive_flac_format_mux_packet((uintptr_t)s, (uintptr_t)p, &result)
           ? (int)(int64_t)result : AVERROR_BUG;
}
