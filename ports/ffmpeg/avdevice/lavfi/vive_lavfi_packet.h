/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lavfi.h>

typedef struct LavfiPacket {
    AVFormatContext *format;
    LavfiContext *state;
    AVPacket *packet;
    AVFrame *frame, *owned;
} LavfiPacket;

static LavfiPacket *reading(uint64_t ref) { return (void *)(uintptr_t)ref; }
static void release_wrapped(void *opaque, uint8_t *data)
{
    AVFrame *f = (AVFrame *)data;
    av_frame_free(&f);
}
bool ff_vive_lavfi_pending(uint64_t ref, uint64_t *size)
{
    *size = reading(ref)->state->subcc_packet.size;
    return true;
}
bool ff_vive_lavfi_take_pending(uint64_t ref)
{
    LavfiPacket *j = reading(ref);
    av_packet_move_ref(j->packet, &j->state->subcc_packet);
    return true;
}
bool ff_vive_lavfi_allocate_frame(uint64_t ref, uint64_t *ok)
{
    LavfiPacket *j = reading(ref);
    j->frame = j->owned = av_frame_alloc();
    *ok = j->frame != NULL;
    return true;
}
bool ff_vive_lavfi_sink_count(uint64_t ref, uint64_t *count)
{
    *count = reading(ref)->state->nb_sinks;
    return true;
}
bool ff_vive_lavfi_finished(uint64_t ref, uint64_t sink, uint64_t *yes)
{
    *yes = reading(ref)->state->sink_eof[sink];
    return true;
}
bool ff_vive_lavfi_peek(uint64_t ref, uint64_t sink, uint64_t *status)
{
    LavfiPacket *j = reading(ref);
    *status = av_buffersink_get_frame_flags(j->state->sinks[sink], j->frame, AV_BUFFERSINK_FLAG_PEEK);
    return true;
}
bool ff_vive_lavfi_mark_eof(uint64_t ref, uint64_t sink)
{
    reading(ref)->state->sink_eof[sink] = 1;
    return true;
}
bool ff_vive_lavfi_clock_key(uint64_t ref, uint64_t sink, uint64_t *key)
{
    LavfiPacket *j = reading(ref);
    AVRational tb = av_buffersink_get_time_base(j->state->sinks[sink]);
    double d = av_rescale_q_rnd(j->frame->pts, tb, AV_TIME_BASE_Q, AV_ROUND_NEAR_INF | AV_ROUND_PASS_MINMAX);
    uint64_t bits;
    memcpy(&bits, &d, sizeof(bits));
    /* An unsigned order key retains the native binary64 ties for large timestamps. */
    *key = bits >> 63 ? ~bits : bits ^ (UINT64_C(1) << 63);
    return true;
}
bool ff_vive_lavfi_unref_frame(uint64_t ref)
{
    av_frame_unref(reading(ref)->frame);
    return true;
}
bool ff_vive_lavfi_take_frame(uint64_t ref, uint64_t sink, uint64_t *stream, uint64_t *media)
{
    LavfiPacket *j = reading(ref);
    av_buffersink_get_frame_flags(j->state->sinks[sink], j->frame, 0);
    *stream = j->state->sink_stream_map[sink];
    *media = j->format->streams[*stream]->codecpar->codec_type;
    return true;
}
bool ff_vive_lavfi_wrap_frame(uint64_t ref, uint64_t *ok)
{
    LavfiPacket *j = reading(ref);
    AVBufferRef *buf = av_buffer_create((uint8_t *)j->frame, sizeof(*j->frame), release_wrapped, NULL, 0);
    *ok = buf != NULL;
    if (buf) {
        j->owned = NULL;
        j->packet->buf = buf; j->packet->data = buf->data; j->packet->size = buf->size;
        j->packet->flags |= AV_PKT_FLAG_TRUSTED;
    }
    return true;
}
bool ff_vive_lavfi_audio_shape(uint64_t ref, uint64_t *samples, uint64_t *width, uint64_t *channels)
{
    AVFrame *f = reading(ref)->frame;
    *samples = f->nb_samples; *width = av_get_bytes_per_sample(f->format); *channels = f->ch_layout.nb_channels;
    return true;
}
bool ff_vive_lavfi_copy_audio(uint64_t ref, uint64_t size, uint64_t *status)
{
    LavfiPacket *j = reading(ref);
    int ret = av_new_packet(j->packet, (int)size);
    if (ret >= 0) memcpy(j->packet->data, j->frame->data[0], size);
    *status = ret;
    return true;
}
bool ff_vive_lavfi_has_metadata(uint64_t ref, uint64_t *yes)
{
    *yes = reading(ref)->frame->metadata != NULL;
    return true;
}
bool ff_vive_lavfi_attach_metadata(uint64_t ref, uint64_t *status)
{
    LavfiPacket *j = reading(ref);
    size_t size;
    uint8_t *packed = av_packet_pack_dictionary(j->frame->metadata, &size);
    int ret = packed ? av_packet_add_side_data(j->packet, AV_PKT_DATA_STRINGS_METADATA, packed, size) : AVERROR(ENOMEM);
    if (ret < 0) av_free(packed);
    *status = ret;
    return true;
}
bool ff_vive_lavfi_caption(uint64_t ref, uint64_t sink, uint64_t *stream)
{
    *stream = reading(ref)->state->sink_stream_subcc_map[sink];
    return true;
}
bool ff_vive_lavfi_caption_size(uint64_t ref, uint64_t *present, uint64_t *size)
{
    AVFrameSideData *cc = av_frame_get_side_data(reading(ref)->frame, AV_FRAME_DATA_A53_CC);
    *present = cc != NULL; *size = cc ? cc->size : 0;
    return true;
}
bool ff_vive_lavfi_save_caption(uint64_t ref, uint64_t stream, uint64_t size, uint64_t *status)
{
    LavfiPacket *j = reading(ref); AVPacket *p = &j->state->subcc_packet;
    int ret = av_new_packet(p, size);
    if (ret >= 0) {
        AVFrameSideData *cc = av_frame_get_side_data(j->frame, AV_FRAME_DATA_A53_CC);
        memcpy(p->data, cc->data, size);
        p->stream_index = stream; p->pts = j->frame->pts;
    }
    *status = ret;
    return true;
}
bool ff_vive_lavfi_finish(uint64_t ref, uint64_t stream, uint64_t *size)
{
    LavfiPacket *j = reading(ref);
    j->packet->stream_index = stream; j->packet->pts = j->frame->pts; *size = j->packet->size;
    return true;
}
bool ff_vive_lavfi_release_frame(uint64_t ref)
{
    av_frame_free(&reading(ref)->owned);
    return true;
}
static int lavfi_read_packet(AVFormatContext *f, AVPacket *p)
{
    LavfiPacket j = { .format=f, .state=f->priv_data, .packet=p };
    uint64_t code;
    return vive_lavfi_packet((uintptr_t)&j, AVERROR_EOF, AVERROR(ENOMEM), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
