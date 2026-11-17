/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ffmpeg.h"
#include "libavutil/avassert.h"
#include "libavutil/time.h"

static int64_t now;
static int allocation, fail_allocation, frees, released, write_status;
static int64_t fixed_clock(void) { return now; }
static AVPacket *alloc_packet(void)
{
    return ++allocation == fail_allocation ? NULL : av_packet_alloc();
}
static void free_packet(AVPacket **p)
{
    frees += !!*p;
    av_packet_free(p);
}
static int mux_sink(AVFormatContext *ctx, AVPacket *pkt)
{
    printf("write %d pts=%"PRId64" dts=%"PRId64" dur=%"PRId64" tb=%d/%d\n",
           pkt->stream_index, pkt->pts, pkt->dts, pkt->duration, pkt->time_base.num, pkt->time_base.den);
    av_packet_unref(pkt);
    return write_status;
}

#define av_gettime_relative fixed_clock
#define av_interleaved_write_frame mux_sink
#define av_packet_alloc alloc_packet
#define av_packet_free free_packet
#include FFTOOLS_FIXTURE_UNIT
#undef av_packet_free
#undef av_packet_alloc

static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    vprintf(fmt, args);
}
static int64_t seek_size(void *ctx, int64_t offset, int whence)
{
    return whence == AVSEEK_SIZE ? *(int *)ctx : AVERROR(ENOSYS);
}
static int discard(void *ctx, const uint8_t *bytes, int len) { return len; }
static void release_data(void *ctx, uint8_t *data)
{
    ++released;
    av_free(data);
}

static void packet_write(int64_t limit, int size, int has_io, int strict, int64_t previous,
                         int sink_status, enum AVMediaType type, int enc, enum AVCodecID codec, int drop)
{
    AVOutputFormat format = {0};
    AVFormatContext *fc = avformat_alloc_context();
    AVStream *st = avformat_new_stream(fc, NULL);
    Muxer mux = { .fc = fc, .limit_filesize = limit };
    Encoder encoder = {0};
    MuxStream stream = { .ost = { .st = st, .enc = enc ? &encoder : NULL, .type = type, .index = 3 },
                         .last_mux_dts = previous, .ts_rescale_delta_last = AV_NOPTS_VALUE };
    fc->oformat = &format;
    st->time_base = (AVRational){1, 48000};
    st->codecpar->codec_type = type;
    st->codecpar->codec_id = codec;
    st->codecpar->sample_rate = 12000;
    st->codecpar->frame_size = 71;
    av_channel_layout_default(&st->codecpar->ch_layout, 1);
#if FFMPEG_OPT_VSYNC_DROP
    stream.ts_drop = drop;
#endif
    if (has_io) {
        fc->pb = avio_alloc_context(av_malloc(128), 128, 1, &size, NULL, discard, seek_size);
        avio_w8(fc->pb, 17);
    }
    AVPacket *pkt = av_packet_alloc();
    uint8_t *payload = av_malloc(48);
    pkt->buf = av_buffer_create(payload, 48, release_data, NULL, 0);
    pkt->data = payload;
    pkt->size = 48;
    pkt->pts = 12;
    pkt->dts = 10;
    pkt->duration = 5;
    pkt->time_base = (AVRational){1, 1000};
    exit_on_error = strict;
    write_status = sink_status;
    released = 0;
    int rc = write_packet(&mux, &stream.ost, pkt);
    printf("\nresult %d bytes=%"PRIu64" packets=%"PRIu64" file=%"PRId64
           " last=%"PRId64" delta=%"PRId64" released=%d\n",
           rc, stream.data_size_mux, atomic_load(&stream.ost.packets_written),
           of_filesize(&mux.of), stream.last_mux_dts, stream.ts_rescale_delta_last, released);
    av_assert0(!pkt->buf && released == 1);
    av_packet_free(&pkt);
    if (fc->pb) {
        av_freep(&fc->pb->buffer);
        avio_context_free(&fc->pb);
    }
    avformat_free_context(fc);
}

static void clocks(void)
{
    FrameData data = {0};
    AVBufferRef ref = { .data = (uint8_t *)&data };
    AVStream stream = { .time_base = { 1, 1000 } };
    OutputStream ost = { .st = &stream };
    AVPacket pkt = { .pts = 197, .dts = 194, .duration = 7, .size = 19 };
    mux_log_debug_ts(&ost, &pkt);
    pkt.opaque_ref = &ref;
    for (int scale = 0; scale < 4; scale++) {
        int64_t step = (int64_t[]){ 20, 500, 0, -15 }[scale];
        now = 20000;
        for (int mask = 0; mask < (1 << LATENCY_PROBE_NB); mask++) {
            for (int i = 0; i < LATENCY_PROBE_NB; i++)
                data.wallclock[i] = mask & (1 << i) ? now - step * (8-i) : INT64_MIN;
            mux_log_debug_ts(&ost, &pkt);
        }
    }
    for (int offset = -1; offset <= 1; offset++) {
        for (int i = 0; i < LATENCY_PROBE_NB; i++) data.wallclock[i] = INT64_MIN;
        data.wallclock[1] = 0;
        data.wallclock[2] = 50000 + offset;
        now = 1000000;
        mux_log_debug_ts(&ost, &pkt);
    }
}

static void reports(void)
{
    AVCodecParameters par[4] = {0};
    AVStream stream[4] = {0};
    Encoder enc = { .frames_encoded = 91, .samples_encoded = 88997 };
    MuxStream mux_stream[4] = {0};
    OutputStream *objects[4];
    Muxer mux = { .of = { .index = 3, .url = "fixture", .nb_streams = 4, .streams = objects } };
    enum AVMediaType kind[] = { AVMEDIA_TYPE_VIDEO, AVMEDIA_TYPE_AUDIO, AVMEDIA_TYPE_SUBTITLE, AVMEDIA_TYPE_DATA };
    for (int i = 0; i < 4; i++) {
        par[i].codec_type = kind[i];
        par[i].extradata_size = i * 701;
        stream[i].codecpar = &par[i];
        objects[i] = &mux_stream[i].ost;
        objects[i]->st = &stream[i];
        objects[i]->enc = i < 2 ? &enc : NULL;
        mux_stream[i].data_size_mux = 25 + i * 313;
        atomic_store(&objects[i]->packets_written, 3 + i);
    }
    const int64_t sizes[] = { -1, 0, 297, 3777, INT64_MAX };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(sizes); i++) {
        atomic_store(&mux.last_filesize, sizes[i]);
        mux_final_stats(&mux);
    }
    for (int i = 0; i < 4; i++) mux_stream[i].data_size_mux = 0;
    mux_final_stats(&mux);
    mux_stream[1].data_size_mux = (UINT64_C(1) << 55) + 5;
    mux_final_stats(&mux);
}

int main(void)
{
    av_log_set_callback(capture);
    for (int fail = 0; fail < 3; fail++) {
        MuxThreadContext thread;
        fail_allocation = fail;
        allocation = frees = 0;
        int rc = mux_thread_init(&thread);
        printf("thread %d rc=%d alloc=%d owned=%d%d freed=%d\n", fail, rc, allocation,
               !!thread.pkt, !!thread.fix_sub_duration_pkt, frees);
        mux_thread_uninit(&thread);
        av_assert0(!thread.pkt && !thread.fix_sub_duration_pkt);
        printf("thread-close %d\n", frees);
    }
    fail_allocation = 0;
    int io_sizes[] = { -1, 0, 9 };
    int64_t limits[] = { 0, 1, 9, 10, INT64_MAX };
    for (int io = 0; io <= 1; io++)
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 5; j++)
                packet_write(limits[j], io_sizes[i], io, 0, AV_NOPTS_VALUE, 0,
                             AVMEDIA_TYPE_VIDEO, 1, AV_CODEC_ID_RAWVIDEO, 0);
    packet_write(INT64_MAX, 119, 1, 1, 999, 0, AVMEDIA_TYPE_VIDEO, 1, AV_CODEC_ID_RAWVIDEO, 0);
    packet_write(INT64_MAX, 0, 0, 0, 999, 0, AVMEDIA_TYPE_VIDEO, 1, AV_CODEC_ID_RAWVIDEO, 0);
    packet_write(INT64_MAX, 0, 0, 0, AV_NOPTS_VALUE, AVERROR(EIO), AVMEDIA_TYPE_VIDEO, 1, AV_CODEC_ID_RAWVIDEO, 0);
    packet_write(INT64_MAX, 0, 0, 0, AV_NOPTS_VALUE, 0, AVMEDIA_TYPE_VIDEO, 1, AV_CODEC_ID_RAWVIDEO, 1);
    for (int encoded = 0; encoded <= 1; encoded++)
        for (int pcm = 0; pcm <= 1; pcm++)
            packet_write(INT64_MAX, 0, 0, 0, AV_NOPTS_VALUE, 0, AVMEDIA_TYPE_AUDIO, encoded,
                         pcm ? AV_CODEC_ID_PCM_U8 : AV_CODEC_ID_NONE, 0);
    clocks();
    reports();
    return 0;
}
