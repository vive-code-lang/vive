/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the public queue API using FFmpeg's packet/frame allocations. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "fftools/sync_queue.h"
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include "libavutil/dict.h"
#include "libavutil/error.h"
#include "libavutil/samplefmt.h"

static void submit_packet(SyncQueue *q, unsigned stream, AVRational tb, int64_t pts,
                          int64_t duration, uint8_t id, int expected)
{
    AVPacket *p = av_packet_alloc();
    uint8_t *data;
    av_assert0(p && av_new_packet(p, 3) == 0);
    data = p->data;
    p->data[0] = id;
    p->data[1] = id ^ 0x55;
    p->data[2] = id + 1;
    p->pts = pts;
    p->dts = pts;
    p->duration = duration;
    p->time_base = tb;
    av_assert0(sq_send(q, stream, SQPKT(p)) == expected);
    if (expected == 0) {
        av_assert0(!p->data && !p->buf);
    } else {
        av_assert0(p->data == data && p->data[0] == id && p->pts == pts);
    }
    av_packet_free(&p);
}

static void packet_result(SyncQueue *q, int wanted, int expected, int64_t pts,
                          int64_t duration, AVRational tb, uint8_t id)
{
    AVPacket *p = av_packet_alloc();
    int ret = sq_receive(q, wanted, SQPKT(p));
    printf("receive %d -> %d\n", wanted, ret);
    av_assert0(ret == expected);
    if (ret >= 0) {
        const uint8_t payload[] = { id, id ^ 0x55, id + 1 };
        av_assert0(p->pts == pts && p->dts == pts && p->duration == duration);
        av_assert0(p->time_base.num == tb.num && p->time_base.den == tb.den);
        av_assert0(p->size == sizeof(payload) && !memcmp(p->data, payload, sizeof(payload)));
        printf("%"PRId64" %"PRId64" %"PRId64" %d/%d ", p->pts, p->dts, p->duration,
               p->time_base.num, p->time_base.den);
        fwrite(p->data, 1, p->size, stdout);
        putchar('\n');
    }
    av_packet_free(&p);
}

static void packet_state(SyncQueue *q, int stream, int status)
{
    packet_result(q, stream, status, 0, 0, (AVRational){0}, 0);
}

static void packet_order(void)
{
    AVRational ms = {1, 1000}, halves = {1, 2}, quarters = {1, 4};
    SyncQueue *q = sq_alloc(SYNC_QUEUE_PACKETS, INT64_MAX, NULL);
    av_assert0(q && sq_add_stream(q, 1) == 0 && sq_add_stream(q, 1) == 1 && sq_add_stream(q, 0) == 2);

    /* A missing timestamp passes even before either limiting stream has a head. */
    submit_packet(q, 2, quarters, AV_NOPTS_VALUE, 0, 9, 0);
    packet_result(q, -1, 2, AV_NOPTS_VALUE, 0, quarters, 9);
    submit_packet(q, 0, ms, 0, 250, 10, 0);
    packet_state(q, -1, AVERROR(EAGAIN));
    submit_packet(q, 1, halves, 0, 1, 11, 0);
    submit_packet(q, 2, quarters, 0, 1, 12, 0);
    packet_state(q, 1, AVERROR(EAGAIN));
    packet_result(q, -1, 0, 0, 250, ms, 10);
    packet_result(q, -1, 2, 0, 1, quarters, 12);
    submit_packet(q, 0, ms, 250, 250, 13, 0);
    packet_result(q, 1, 1, 0, 1, halves, 11);
    packet_result(q, -1, 0, 250, 250, ms, 13);

    /* The first limiting EOF at 750 ms closes both streams already at 1 s. */
    submit_packet(q, 0, ms, 500, 250, 14, 0);
    submit_packet(q, 2, quarters, 1, 3, 15, 0);
    submit_packet(q, 1, halves, 1, 1, 16, 0);
    av_assert0(sq_send(q, 0, SQPKT(NULL)) == 0);
    submit_packet(q, 1, halves, 2, 1, 17, AVERROR_EOF);
    packet_result(q, -1, 0, 500, 250, ms, 14);
    packet_state(q, 2, AVERROR_EOF);
    packet_state(q, -1, AVERROR_EOF);
    sq_free(&q);
    av_assert0(!q);
}

static void packet_limits(void)
{
    AVRational a = {1, 10}, b = {1, 1000};
    SyncQueue *q = sq_alloc(SYNC_QUEUE_PACKETS, INT64_MAX, NULL);
    av_assert0(q && sq_add_stream(q, 0) == 0 && sq_add_stream(q, 0) == 1);
    sq_limit_frames(q, 1, 0);
    submit_packet(q, 1, b, 0, 1, 20, AVERROR_EOF);
    packet_state(q, 1, AVERROR_EOF);
    submit_packet(q, 0, a, 0, 1, 21, 0);
    packet_result(q, 0, 0, 0, 1, a, 21);
    /* Time bases may change after draining the queue. */
    submit_packet(q, 0, b, 100, 15, 22, 0);
    sq_limit_frames(q, 0, 2);
    submit_packet(q, 0, b, 115, 1, 23, AVERROR_EOF);
    packet_result(q, -1, 0, 100, 15, b, 22);
    packet_state(q, -1, AVERROR_EOF);
    sq_free(&q);
}

static void rescale_head(void)
{
    AVRational ticks = {1, 10}, ms = {1, 1000}, seconds = {1, 1};
    SyncQueue *q = sq_alloc(SYNC_QUEUE_PACKETS, INT64_MAX, NULL);
    av_assert0(q && sq_add_stream(q, 1) == 0 && sq_add_stream(q, 0) == 1);
    submit_packet(q, 0, ticks, 99, 1, 24, 0);
    packet_result(q, 0, 0, 99, 1, ticks, 24);
    /* A new end at 5 s must preserve the drained stream's previous 10 s head. */
    submit_packet(q, 0, ms, 4999, 1, 25, 0);
    submit_packet(q, 1, seconds, 8, 1, 26, 0);
    packet_result(q, 1, 1, 8, 1, seconds, 26);
    sq_free(&q);
}

static void late_cutoff(void)
{
    AVRational tb = {1, 10};
    SyncQueue *q = sq_alloc(SYNC_QUEUE_PACKETS, INT64_MAX, NULL);
    av_assert0(q && sq_add_stream(q, 1) == 0 && sq_add_stream(q, 0) == 1);
    submit_packet(q, 0, tb, -3, 1, 27, 0);
    submit_packet(q, 1, tb, -4, 1, 28, 0);
    packet_result(q, -1, 0, -3, 1, tb, 27);
    packet_result(q, -1, 1, -4, 1, tb, 28);
    av_assert0(sq_send(q, 0, SQPKT(NULL)) == 0);
    /* This stream reaches the finished limiting stream after its EOF. */
    submit_packet(q, 1, tb, -3, 1, 29, 0);
    submit_packet(q, 1, tb, -2, 1, 30, AVERROR_EOF);
    packet_result(q, -1, 1, -3, 1, tb, 29);
    packet_state(q, -1, AVERROR_EOF);
    sq_free(&q);
}

static void packet_overflow(int wanted)
{
    AVRational leading = {1, 8}, lagging = {1, 4};
    SyncQueue *q = sq_alloc(SYNC_QUEUE_PACKETS, 500000, NULL);
    av_assert0(q && sq_add_stream(q, 1) == 0 && sq_add_stream(q, 1) == 1);
    submit_packet(q, 1, lagging, 0, 0, 30, 0);
    submit_packet(q, 0, leading, 0, 1, 31, 0);
    packet_result(q, 1, 1, 0, 0, lagging, 30);
    submit_packet(q, 0, leading, 1, 2, 32, 0);
    packet_state(q, wanted, AVERROR(EAGAIN));
    /* Lead becomes exactly 500 ms. Advancing the lagging head releases one packet. */
    submit_packet(q, 0, leading, 3, 2, 33, 0);
    packet_result(q, wanted, 0, 0, 1, leading, 31);
    packet_state(q, wanted, AVERROR(EAGAIN));
    submit_packet(q, 0, leading, 5, 2, 34, 0);
    packet_result(q, wanted, 0, 1, 2, leading, 32);
    sq_free(&q);
}

static uint16_t sample_value(int index, int channel)
{
    return (uint16_t)(index * 79 + channel * 1103 + 17);
}

/* Hold the original backing ref to distinguish shared subframes from copies. */
static AVBufferRef *submit_audio(SyncQueue *q, enum AVSampleFormat format, int channels,
                                 int first, int count, int skew, int expected)
{
    AVFrame *f = av_frame_alloc();
    int planar = av_sample_fmt_is_planar(format);
    int planes = planar ? channels : 1;
    AVBufferRef *backing;
    char metadata[32];

    av_assert0(f);
    f->format = format;
    f->sample_rate = 8000;
    f->time_base = (AVRational){1, 16000};
    f->pts = 100 + 2 * first;
    f->duration = -1;
    f->nb_samples = count + skew;
    av_channel_layout_default(&f->ch_layout, channels);
    av_assert0(av_frame_get_buffer(f, av_cpu_max_align()) == 0);
    if (skew) {
        for (int p = 0; p < planes; p++) {
            f->extended_data[p] += sizeof(uint16_t);
            if (p < AV_NUM_DATA_POINTERS) f->data[p] = f->extended_data[p];
        }
        f->linesize[0] -= sizeof(uint16_t);
        f->nb_samples = count;
    }
    for (int i = 0; i < count; i++)
        for (int c = 0; c < channels; c++) {
            uint16_t *plane = (uint16_t *)f->extended_data[planar ? c : 0];
            plane[planar ? i : channels * i + c] = sample_value(first + i, c);
        }
    snprintf(metadata, sizeof(metadata), "%d", first);
    av_assert0(av_dict_set(&f->metadata, "first", metadata, 0) == 0);
    backing = av_buffer_ref(f->buf[0]);
    av_assert0(backing && sq_send(q, 0, SQFRAME(f)) == expected);
    if (expected == 0) av_assert0(!f->buf[0]);
    else av_assert0(f->buf[0] && f->nb_samples == count && f->pts == 100 + 2 * first);
    av_frame_free(&f);
    return backing;
}

static void audio_result(SyncQueue *q, enum AVSampleFormat format, int channels, int first,
                         int count, int metadata_start, AVBufferRef *backing, int shared)
{
    AVFrame *f = av_frame_alloc();
    int planar = av_sample_fmt_is_planar(format);
    const AVDictionaryEntry *entry;
    av_assert0(f && sq_receive(q, -1, SQFRAME(f)) == 0);
    av_assert0(f->format == format && f->ch_layout.nb_channels == channels && f->sample_rate == 8000);
    av_assert0(f->nb_samples == count && f->pts == 100 + 2 * first && f->duration == 2 * count);
    av_assert0(f->time_base.num == 1 && f->time_base.den == 16000);
    if (shared >= 0) av_assert0((f->buf[0]->buffer == backing->buffer) == shared);
    entry = av_dict_get(f->metadata, "first", NULL, 0);
    av_assert0(entry && atoi(entry->value) == metadata_start);
    printf("audio %d %d %"PRId64" %"PRId64" %d/%d %d %s\n", format, channels, f->pts,
           f->duration, f->time_base.num, f->time_base.den, f->nb_samples, entry->value);
    for (int p = 0; p < (planar ? channels : 1); p++) {
        const uint16_t *plane = (uint16_t *)f->extended_data[p];
        if (p < AV_NUM_DATA_POINTERS) av_assert0(f->data[p] == f->extended_data[p]);
        for (int i = 0; i < count; i++) {
            if (planar) av_assert0(plane[i] == sample_value(first + i, p));
            else for (int c = 0; c < channels; c++)
                av_assert0(plane[i * channels + c] == sample_value(first + i, c));
        }
        fwrite(plane, sizeof(*plane), count * (planar ? 1 : channels), stdout);
    }
    putchar('\n');
    av_frame_free(&f);
}

static void audio_state(SyncQueue *q, int status)
{
    AVFrame *f = av_frame_alloc();
    av_assert0(f && sq_receive(q, -1, SQFRAME(f)) == status);
    printf("audio status %d\n", status);
    av_frame_free(&f);
}

static void audio_split(enum AVSampleFormat format, int channels, int skew)
{
    SyncQueue *q = sq_alloc(SYNC_QUEUE_FRAMES, INT64_MAX, NULL);
    AVBufferRef *buf;
    int stride = 2 * (av_sample_fmt_is_planar(format) ? 1 : channels);
    int chunk = av_cpu_max_align() / stride + 1;
    av_assert0(q && sq_add_stream(q, 0) == 0);
    sq_frame_samples(q, 0, chunk);
    buf = submit_audio(q, format, channels, 0, 2 * chunk + 3, skew, 0);
    /* An aligned first slice shares storage. The sample step misaligns the next slice. */
    audio_result(q, format, channels, 0, chunk, 0, buf, !skew);
    audio_result(q, format, channels, chunk, chunk, 0, buf, 0);
    audio_state(q, AVERROR(EAGAIN));
    av_assert0(sq_send(q, 0, SQFRAME(NULL)) == 0);
    audio_result(q, format, channels, 2 * chunk, 3, 0, buf, -1);
    audio_state(q, AVERROR_EOF);
    av_buffer_unref(&buf);
    sq_free(&q);
}

static void audio_exact(enum AVSampleFormat format, int channels)
{
    int stride = 2 * (av_sample_fmt_is_planar(format) ? 1 : channels);
    int count = 2 * av_cpu_max_align() / stride;
    SyncQueue *q = sq_alloc(SYNC_QUEUE_FRAMES, INT64_MAX, NULL);
    av_assert0(q && sq_add_stream(q, 0) == 0);
    sq_frame_samples(q, 0, count);
    for (int skew = 0; skew <= 1; skew++) {
        AVBufferRef *buf = submit_audio(q, format, channels, skew * count, count, skew, 0);
        audio_result(q, format, channels, skew * count, count, skew * count, buf, !skew);
        av_buffer_unref(&buf);
    }
    av_assert0(sq_send(q, 0, SQFRAME(NULL)) == 0);
    audio_state(q, AVERROR_EOF);
    sq_free(&q);
}

static void audio_join(enum AVSampleFormat format, int channels)
{
    AVBufferRef *a, *b, *c, *refused;
    SyncQueue *q = sq_alloc(SYNC_QUEUE_FRAMES, INT64_MAX, NULL);
    av_assert0(q && sq_add_stream(q, 0) == 0);
    sq_frame_samples(q, 0, 7);
    sq_limit_frames(q, 0, 2);
    a = submit_audio(q, format, channels, 0, 3, 0, 0);
    audio_state(q, AVERROR(EAGAIN));
    b = submit_audio(q, format, channels, 3, 8, 0, 0);
    audio_result(q, format, channels, 0, 7, 0, a, 0);
    audio_state(q, AVERROR(EAGAIN));
    c = submit_audio(q, format, channels, 11, 5, 0, 0);
    refused = submit_audio(q, format, channels, 16, 3, 0, AVERROR_EOF);
    audio_result(q, format, channels, 7, 7, 3, b, 0);
    audio_result(q, format, channels, 14, 2, 11, c, -1);
    audio_state(q, AVERROR_EOF);
    av_buffer_unref(&a);
    av_buffer_unref(&b);
    av_buffer_unref(&c);
    av_buffer_unref(&refused);
    sq_free(&q);
}

int main(int argc, char **argv)
{
    const char *mode = argv[1];
    if (!strcmp(mode, "packet-order")) packet_order();
    else if (!strcmp(mode, "packet-limits")) packet_limits();
    else if (!strcmp(mode, "rescale-head")) rescale_head();
    else if (!strcmp(mode, "late-cutoff")) late_cutoff();
    else if (!strcmp(mode, "overflow-any")) packet_overflow(-1);
    else if (!strcmp(mode, "overflow-stream")) packet_overflow(0);
    else if (!strcmp(mode, "packed-split")) audio_split(AV_SAMPLE_FMT_S16, 2, 0);
    else if (!strcmp(mode, "planar-split")) audio_split(AV_SAMPLE_FMT_S16P, 10, 0);
    else if (!strcmp(mode, "packed-misaligned")) audio_split(AV_SAMPLE_FMT_S16, 2, 1);
    else if (!strcmp(mode, "planar-misaligned")) audio_split(AV_SAMPLE_FMT_S16P, 10, 1);
    else if (!strcmp(mode, "packed-exact")) audio_exact(AV_SAMPLE_FMT_S16, 2);
    else if (!strcmp(mode, "planar-exact")) audio_exact(AV_SAMPLE_FMT_S16P, 10);
    else if (!strcmp(mode, "packed-join")) audio_join(AV_SAMPLE_FMT_S16, 2);
    else if (!strcmp(mode, "planar-join")) audio_join(AV_SAMPLE_FMT_S16P, 10);
    else return 1;
    return 0;
}
