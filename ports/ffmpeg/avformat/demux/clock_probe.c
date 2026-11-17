/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"
#include "libavutil/avassert.h"
#include "libavutil/time.h"

static const uint8_t payload[] = { 0xff, 0xf1, 0x50, 0x40, 0x02, 0x5f, 0xfc, 0xa1, 0xa2, 0xa3, 0xa4 };
typedef struct Script {
    int calls;
    int64_t start;
} Script;

/* Leave a referenced or borrowed payload on both successful and failed reads.
 * This makes release, redo and passthrough visible at the public packet boundary. */
static int next_packet(AVFormatContext *s, AVPacket *pkt)
{
    Script *script = s->opaque;
    int i = script->calls++;
    printf("callback %d\n", i);
    if (i >= 9) return AVERROR_EOF;
    if (i % 2) {
        int err = av_new_packet(pkt, sizeof(payload));
        if (err < 0) return err;
        memcpy(pkt->data, payload, sizeof(payload));
    } else {
        pkt->data = (uint8_t *)payload;
        pkt->size = sizeof(payload);
    }
    pkt->stream_index = i % 3;
    pkt->pts = script->start + i;
    pkt->dts = i % 3 ? pkt->pts - 2 : AV_NOPTS_VALUE;
    pkt->duration = 5;
    pkt->pos = i * 13;
    pkt->flags = i == 2 || i == 6 ? AV_PKT_FLAG_CORRUPT : AV_PKT_FLAG_KEY;
    if (i == 1) return FFERROR_REDO;
    if (i == 3) return AVERROR(EAGAIN);
    if (i == 5) return AVERROR(EIO);
    return 0;
}

static const FFInputFormat test_format = {
    .p.name = "demux-clock-probe", .p.flags = AVFMT_NOFILE, .read_packet = next_packet,
};

static AVFormatContext *context(int bits, int groups, int probing, int discard, int correct)
{
    AVFormatContext *s = avformat_alloc_context();
    av_assert0(s);
    s->iformat = &test_format.p;
    s->correct_ts_overflow = correct;
    if (discard) s->flags |= AVFMT_FLAG_DISCARD_CORRUPT;
    s->probesize = probing == 1 ? 12 : 4096;
    for (int i = 0; i < 3; i++) {
        AVStream *st = avformat_new_stream(s, NULL);
        FFStream *sti = ffstream(st);
        avpriv_set_pts_info(st, bits, 1, 90000);
        st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
        st->codecpar->codec_id = AV_CODEC_ID_PCM_S16LE;
        st->codecpar->sample_rate = 48000;
        sti->request_probe = probing && i != 2 ? AVPROBE_SCORE_MAX : -1;
        sti->probe_packets = probing ? 4 : 0;
        sti->first_dts = i == 0 ? RELATIVE_TS_BASE : INT64_C(1) << 33;
        st->start_time = AV_NOPTS_VALUE;
        sti->cur_dts = (INT64_C(1) << 33) - 1;
    }
    if (groups) {
        AVProgram *a = av_new_program(s, 17);
        AVProgram *b = av_new_program(s, 29);
        av_program_add_stream_index(s, 17, 0);
        av_program_add_stream_index(s, 17, 1);
        av_program_add_stream_index(s, 29, 1);
        if (groups != 3) av_program_add_stream_index(s, 29, 2);
        if (groups == 2) {
            b->pts_wrap_reference = 167;
            b->pts_wrap_behavior = AV_PTS_WRAP_ADD_OFFSET;
        }
        if (groups == 3) {
            a->pts_wrap_reference = -9000;
            a->pts_wrap_behavior = AV_PTS_WRAP_SUB_OFFSET;
        }
    }
    return s;
}

static void snapshot(AVFormatContext *s, const AVPacket *p, int status)
{
    FormatContextInternal *fci = ff_fc_internal(s);
    int entries = 0;
    for (PacketListEntry *n = fci->raw_packet_buffer.head; n; n = n->next) entries++;
    printf("packet %d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %x %d %d %d",
           status, p->stream_index, p->size, p->pts, p->dts, p->duration, p->pos, p->flags,
           !!p->buf, entries, fci->raw_packet_buffer_size);
    for (int i = 0; i < p->size; i++) printf(" %02x", p->data[i]);
    putchar('\n');
    for (int i = 0; i < s->nb_streams; i++) {
        AVStream *st = s->streams[i];
        FFStream *sti = ffstream(st);
        printf("stream %d %"PRId64" %d %"PRId64" %"PRId64" %"PRId64" %d %d %d\n",
               i, sti->pts_wrap_reference, sti->pts_wrap_behavior, sti->first_dts, st->start_time,
               sti->cur_dts, sti->request_probe, sti->probe_packets, st->codecpar->codec_id);
    }
    for (int i = 0; i < s->nb_programs; i++) {
        AVProgram *pr = s->programs[i];
        printf("program %d %"PRId64" %d\n", pr->id, pr->pts_wrap_reference, pr->pts_wrap_behavior);
    }
}

static void history(int bits, int groups, int probing, int discard, int correct, int high)
{
    AVFormatContext *s = context(bits, groups, probing, discard, correct);
    Script script = { .start = high ? (INT64_C(1) << 33) - 19 : 7 };
    s->opaque = &script;
    AVPacket *p = av_packet_alloc();
    printf("history %d %d %d %d %d %d\n", bits, groups, probing, discard, correct, high);
    /* Buffer a packet before the format callback, as MOV does for stored media. */
    av_assert0(av_new_packet(p, 3) == 0);
    memcpy(p->data, "CAF", 3);
    p->stream_index = 1;
    p->dts = script.start;
    p->pts = AV_NOPTS_VALUE;
    int err = ff_buffer_packet(s, p);
    snapshot(s, p, err);
    do {
        av_packet_unref(p);
        err = ff_read_packet(s, p);
        snapshot(s, p, err);
    } while (err != AVERROR_EOF);
    av_packet_free(&p);
    avformat_free_context(s);
}

static void allocation_and_clock(void)
{
    AVFormatContext *s = context(33, 0, 0, 0, 1);
    Script script = {0};
    AVPacket *p = av_packet_alloc();
    s->opaque = &script;
    av_assert0(av_new_packet(p, 8) == 0);
    p->dts = 9;
    av_max_alloc(1);
    int err = ff_buffer_packet(s, p);
    av_max_alloc(SIZE_MAX);
    snapshot(s, p, err);
    av_assert0(err == AVERROR(ENOMEM) && !p->buf);
    av_max_alloc(1);
    err = ff_read_packet(s, p);
    av_max_alloc(SIZE_MAX);
    snapshot(s, p, err);
    av_assert0(err == AVERROR(ENOMEM) && !p->buf);
    s->use_wallclock_as_timestamps = 1;
    for (int i = 0; i < s->nb_streams; i++) s->streams[i]->time_base = AV_TIME_BASE_Q;
    int64_t before = av_gettime();
    err = ff_read_packet(s, p);
    int64_t after = av_gettime();
    av_assert0(err == 0 && p->pts == p->dts && p->pts >= before && p->pts <= after);
    puts("wallclock");
    av_packet_free(&p);
    avformat_free_context(s);
}

int main(void)
{
    const int widths[] = {3, 8, 16, 24, 31, 32, 33, 62, 63, 64};
    const int64_t values[] = {INT64_MIN, INT64_MIN+1, -1, 0, 1, 59999, 60000, INT64_C(1)<<33, INT64_MAX};
    av_log_set_level(AV_LOG_QUIET);
    AVFormatContext *s = context(33, 0, 0, 0, 1);
    AVStream *st = s->streams[0];
    for (int w = 0; w < FF_ARRAY_ELEMS(widths); w++) {
        st->pts_wrap_bits = widths[w];
        for (int b = -1; b <= 2; b++)
            for (int r = 0; r < FF_ARRAY_ELEMS(values); r++)
                for (int t = 0; t < FF_ARRAY_ELEMS(values); t++) {
                    ffstream(st)->pts_wrap_behavior = b;
                    ffstream(st)->pts_wrap_reference = values[r];
                    printf("wrap %d %d %d %d %"PRId64"\n", widths[w], b, r, t, ff_wrap_timestamp(st, values[t]));
                }
    }
    avformat_free_context(s);
    for (int w = 0; w < 3; w++)
        for (int g = 0; g < 4; g++)
            for (int p = 0; p < 3; p++)
                for (int d = 0; d < 2; d++)
                    for (int h = 0; h < 2; h++)
                        history((int[]){16, 33, 64}[w], g, p, d, h || p, h);
    allocation_and_clock();
    return 0;
}
