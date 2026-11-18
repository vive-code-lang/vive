/* SPDX-License-Identifier: LGPL-2.1-or-later */
int mpa_trace_encode_pcm(int argc, char **argv);
#define main mpa_trace_encode_pcm
#include "client.c"
#undef main

static FILE *trace_file;
static void mpa_capture_debug(void *ctx, int level, const char *fmt, va_list args)
{
    if (level != AV_LOG_DEBUG) return;
    va_list copy;
    va_copy(copy, args);
    int size = vsnprintf(NULL, 0, fmt, copy);
    va_end(copy);
    if (size < 0) exit(3);
    char *message = malloc((size_t)size + 1);
    if (!message) exit(3);
    vsnprintf(message, (size_t)size + 1, fmt, args);
    uint32_t header[] = { !!ctx, strlen(fmt), size };
    if (fwrite(header, sizeof(header), 1, trace_file) != 1 ||
        fwrite(fmt, 1, header[1], trace_file) != header[1] ||
        fwrite(message, 1, size, trace_file) != size) exit(3);
    free(message);
}

static void mpa_buffered_headers(void)
{
    static const uint32_t headers[] = {0, 0xfffb0000, 0xfffb9000, 0xfffb9010, 0xfffb9020,
                                       0xfffb9030, 0xfffb90c0, 0xfffd9030, 0xfff390f0};
#if TRACE_SHINE
    const AVCodec *codec = &ff_libshine_encoder.p;
#else
    const AVCodec *codec = &ff_libmp3lame_encoder.p;
#endif
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->sample_fmt = AV_SAMPLE_FMT_S16P;
    ctx->sample_rate = 44100;
    ctx->time_base = (AVRational){1,44100};
    ctx->bit_rate = 128000;
    av_channel_layout_default(&ctx->ch_layout, 2);
    if (avcodec_open2(ctx, codec, NULL) < 0) exit(3);
#if TRACE_SHINE
    SHINEContext *s = ctx->priv_data;
    AVFrame *queued = av_frame_alloc();
    queued->nb_samples = ctx->frame_size;
    queued->pts = 0;
    if (ff_af_queue_add(&s->afq, queued) < 0) exit(3);
    av_frame_free(&queued);
#else
    LAMEContext *s = ctx->priv_data;
#endif
    AVPacket *pkt = av_packet_alloc();
    for (int i = 0; i < FF_ARRAY_ELEMS(headers); i++) {
        int got = 0, rc;
        AV_WB32(s->buffer, headers[i]);
        s->buffer_index = 4;
#if TRACE_SHINE
        rc = libshine_encode_frame(ctx, pkt, NULL, &got);
#else
        rc = mp3lame_encode_frame(ctx, pkt, NULL, &got);
#endif
        printf("%08"PRIx32" %d %d\n", headers[i], rc, got);
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    avcodec_free_context(&ctx);
}

int main(int argc, char **argv)
{
    trace_file = fopen(getenv("MPA_DEBUG_TRACE"), "wb");
    if (!trace_file) return 3;
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(mpa_capture_debug);
    int rc = 0;
    if (argc == 2 && !strcmp(argv[1], "headers")) mpa_buffered_headers();
    else rc = mpa_trace_encode_pcm(argc, argv);
    if (fclose(trace_file)) return 3;
    return rc;
}
