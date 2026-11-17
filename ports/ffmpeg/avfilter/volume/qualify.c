/* Compare observable frames returned by an abuffer -> volume -> abuffersink graph. */
#include "config.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavfilter/avfilter.h>
#include <libavfilter/buffersink.h>
#include <libavfilter/buffersrc.h>
#include <libavutil/cpu.h>
#include <libavutil/error.h>
#include <libavutil/frame.h>
#include <libavutil/replaygain.h>
#include <libavutil/samplefmt.h>
#if ARCH_X86 && HAVE_X86ASM && defined(__SSE__)
#include <xmmintrin.h>
#endif

static void check(int ret)
{
    if (ret < 0) {
        fprintf(stderr, "%s\n", av_err2str(ret));
        exit(1);
    }
}

static void planes(AVFrame *frame, int write)
{
    int planar = av_sample_fmt_is_planar(frame->format);
    int channels = frame->ch_layout.nb_channels;
    int bytes = frame->nb_samples * av_get_bytes_per_sample(frame->format) * (planar ? 1 : channels);
    for (int p = 0; p < (planar ? channels : 1); ++p) {
        uint8_t *data = frame->extended_data[p];
        if (!write) {
            if (fread(data, 1, bytes, stdin) != (size_t)bytes)
                exit(1);
        } else {
            for (int i = 0; i < bytes; ++i)
                printf("%02x", data[i]);
        }
    }
}

static void write_frame(AVFrame *frame, int reused)
{
    const AVFrameSideData *side = av_frame_get_side_data(frame, AV_FRAME_DATA_REPLAYGAIN);
    const AVDictionaryEntry *tag = av_dict_get(frame->metadata, "test", NULL, 0);
    char layout[64];
    check(av_channel_layout_describe(&frame->ch_layout, layout, sizeof(layout)));
    printf("frame %s %s %d %d %" PRId64 " %" PRId64 " %s reuse=%d replay=",
           av_get_sample_fmt_name(frame->format), layout, frame->sample_rate, frame->nb_samples,
           frame->pts, frame->duration, tag ? tag->value : "-", reused);
    if (side) {
        const AVReplayGain *rg = (const AVReplayGain *)side->data;
        printf("%" PRId32 "/%" PRIu32 "/%" PRId32 "/%" PRIu32,
               rg->track_gain, rg->track_peak, rg->album_gain, rg->album_peak);
    } else {
        printf("-");
    }
    putchar(' ');
    planes(frame, 1);
    putchar('\n');
}

/* Atom is a scheduling hint. Force it only on a host that really supports
 * SSSE3. Never enable instructions absent from the CPU or FFmpeg build. */
static const struct { const char *name; int requires, flags; } kernels[] = {
    {"native", 0, -1}, {"scalar", 0, 0},
#if ARCH_X86 && HAVE_SSE2_EXTERNAL
    {"sse2", AV_CPU_FLAG_SSE2, AV_CPU_FLAG_MMX | AV_CPU_FLAG_SSE2},
#endif
#if ARCH_X86 && HAVE_SSSE3_EXTERNAL
    {"atom", AV_CPU_FLAG_SSSE3, AV_CPU_FLAG_MMX | AV_CPU_FLAG_SSE2 | AV_CPU_FLAG_SSSE3 | AV_CPU_FLAG_ATOM},
#endif
#if ARCH_X86 && HAVE_AVX_EXTERNAL
    {"avx", AV_CPU_FLAG_AVX, AV_CPU_FLAG_MMX | AV_CPU_FLAG_SSE2 | AV_CPU_FLAG_AVX},
#endif
};
static const size_t kernel_count = sizeof(kernels) / sizeof(kernels[0]);

int main(int argc, char **argv)
{
    int caps = av_get_cpu_flags(), mode = -1;
    if (argc == 2 && !strcmp(argv[1], "--kernels")) {
        for (size_t i = 0; i < kernel_count; ++i)
            if ((caps & kernels[i].requires) == kernels[i].requires)
                puts(kernels[i].name);
        return 0;
    }
    if (argc != 5 && argc != 7)
        return 2;
    if (argc == 7) {
        const int rounding[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
        size_t i = 0;
        while (i < kernel_count && strcmp(argv[5], kernels[i].name))
            ++i;
        if (i == kernel_count || (caps & kernels[i].requires) != kernels[i].requires)
            return 2;
        if (kernels[i].flags >= 0)
            av_force_cpu_flags(kernels[i].flags);
        mode = atoi(argv[6]);
        if (mode < 0 || mode > 3 || fesetround(rounding[mode]))
            return 2;
    }
    const char *format = argv[1], *options = argv[3], *scenario = argv[4];
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFilterContext *source, *volume, *sink;
    AVChannelLayout layout;
    av_channel_layout_default(&layout, atoi(argv[2]));
    char name[64], input[160];
    check(av_channel_layout_describe(&layout, name, sizeof(name)));
    snprintf(input, sizeof(input), "sample_fmt=%s:sample_rate=48000:time_base=1/96000:channel_layout=%s", format, name);
    graph->nb_threads = 1;
    avfilter_graph_set_auto_convert(graph, AVFILTER_AUTO_CONVERT_NONE);
    check(avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "in", input, NULL, graph));
    check(avfilter_graph_create_filter(&volume, avfilter_get_by_name("volume"), "gain", options, NULL, graph));
    check(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, graph));
    check(avfilter_link(source, 0, volume, 0));
    check(avfilter_link(volume, 0, sink, 0));
    check(avfilter_graph_config(graph, NULL));
    AVRational clock = av_buffersink_get_time_base(sink);
    printf("clock %d/%d\n", clock.num, clock.den);

    const AVReplayGain gains[] = {
        { 612347, 401237, -321987, 45111 }, { INT32_MIN, 30000, 456789, 234517 },
        { INT32_MIN, 0, INT32_MIN, 0 }, { 0, 0, INT32_MIN, 0 },
        { INT32_MIN, 0, 512843, 0 },
    };
    const char *commands[] = { "0.5", "bad(", "n+1", "2", "1" };
    for (int seq = 0; seq < 7; ++seq) {
#if ARCH_X86 && HAVE_X86ASM && defined(__SSE__)
        if (mode >= 0 && seq == 4) {
            /* Separate x87 from SIMD for the remaining three frames. The
             * upstream S32 instruction reads MXCSR even when these differ. */
            unsigned mxcsr = _mm_getcsr();
            if (fesetround(FE_TONEAREST))
                return 2;
            _mm_setcsr(mxcsr);
        }
#endif
        if (!strcmp(scenario, "commands") && seq > 0 && seq < 6) {
            int ret = avfilter_graph_send_command(graph, "gain", "volume", commands[seq - 1], NULL, 0, 0);
            printf("command %d\n", ret);
        }
        AVFrame *frame = av_frame_alloc(), *out = av_frame_alloc();
        frame->format = av_get_sample_fmt(format);
        frame->nb_samples = 17;
        frame->sample_rate = 48000;
        frame->pts = seq ? 41 + seq * 34 : AV_NOPTS_VALUE;
        frame->duration = 34;
        check(av_channel_layout_copy(&frame->ch_layout, &layout));
        check(av_frame_get_buffer(frame, 0));
        check(av_dict_set(&frame->metadata, "test", "volume", 0));
        if (!strcmp(scenario, "replay") && seq > 0 && seq < 6) {
            AVFrameSideData *sd = av_frame_new_side_data(frame, AV_FRAME_DATA_REPLAYGAIN, sizeof(AVReplayGain));
            if (!sd)
                return 1;
            memcpy(sd->data, &gains[seq - 1], sizeof(AVReplayGain));
        }
        planes(frame, 0);
        uintptr_t original = (uintptr_t)frame->data[0];
        int shared = seq & 1;
        int caller_rounding = fegetround();
        check(av_buffersrc_add_frame_flags(source, frame, shared ? AV_BUFFERSRC_FLAG_KEEP_REF : 0));
        check(av_buffersink_get_frame(sink, out));
        if (mode >= 0 && fegetround() != caller_rounding)
            return 1;
#if ARCH_X86 && HAVE_X86ASM && defined(__SSE__)
        if (mode >= 0 && ((_mm_getcsr() >> 13) & 3) != (unsigned)mode)
            return 1;
#endif
        write_frame(out, original == (uintptr_t)out->data[0]);
        if (shared) {
            printf("kept ");
            planes(frame, 1);
            putchar('\n');
        }
        av_frame_free(&frame);
        av_frame_free(&out);
    }
    check(av_buffersrc_add_frame_flags(source, NULL, 0));
    AVFrame *end = av_frame_alloc();
    int ret = av_buffersink_get_frame(sink, end);
    av_frame_free(&end);
    av_channel_layout_uninit(&layout);
    avfilter_graph_free(&graph);
    return ret == AVERROR_EOF ? 0 : 1;
}
