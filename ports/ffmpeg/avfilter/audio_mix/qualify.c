/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Exercise registered audio filters with a reproducible multi-source schedule. */
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavfilter/avfilter.h>
#include <libavfilter/buffersink.h>
#include <libavfilter/buffersrc.h>
#include <libavutil/common.h>
#include <libavutil/cpu.h>
#include <libavutil/error.h>
#include <libavutil/frame.h>
#include <libavutil/log.h>
#include <libavutil/mem.h>
#include <libavutil/samplefmt.h>

typedef struct {
    AVFilterContext *ctx;
    int length, step, offset, closed;
} Input;

enum {
    CHANGE_WEIGHTS = 1, CHANGE_NORMALIZE = 2, WEIGHT_FLAGS = 4,
    PADDED_FRAMES = 8, LIMITED_FRAME = 16
};

static void check(int result)
{
    if (result < 0) {
        fprintf(stderr, "%s\n", av_err2str(result));
        exit(1);
    }
}

/* Keep each native log argument intact so %g metrics can be compared at full precision. */
static void exact_log(void *ctx, int level, const char *fmt, va_list args)
{
    if (!strstr(fmt, "%g")) {
        av_log_default_callback(ctx, level, fmt, args);
        return;
    }
    char *hex = av_strdup(fmt);
    if (!hex)
        abort();
    for (char *p = hex; *p; ++p) {
        if (*p == '%' && p[1] == '%')
            ++p;
        else if (*p == '%' && p[1] == 'g')
            p[1] = 'a';
    }
    av_log_default_callback(ctx, level, hex, args);
    av_free(hex);
}

static int64_t timestamp(int stream, int offset)
{
    /* Source links tick twice per sample. The first stream has a PTS gap. */
    return 2 * (-19 + stream * 7 + offset + (!stream && offset >= 29 ? 11 : 0));
}

static void fill_sample(uint8_t *p, int width, int stream, int channel, int pos, int halfway, int multiply)
{
    uint64_t x = UINT64_C(0x9e3779b97f4a7c15) * (1 + stream * 997 + channel * 37 + pos);
    x ^= x >> 23;
    if (halfway && (pos & 3) != 3) {
        /* (1+ulp)*1.5 and 1+half_ulp lie exactly between adjacent floats. */
        uint64_t one = width == 4 ? UINT32_C(0x3f800000) : UINT64_C(0x3ff0000000000000);
        uint64_t bits = one;
        if (multiply)
            bits = stream ? (width == 4 ? UINT32_C(0x3fc00000) : UINT64_C(0x3ff8000000000000)) : one + 1;
        else if (stream)
            bits = width == 4 ? UINT32_C(0x33800000) : UINT64_C(0x3ca0000000000000);
        if ((pos + channel) % 2 && (!multiply || !stream))
            bits |= UINT64_C(1) << (width * 8 - 1);
        x = bits;
    } else if (width == 4) {
        x = (x & UINT32_C(0x807fffff)) | UINT32_C(0x3f000000);
    } else {
        x = (x & UINT64_C(0x800fffffffffffff)) | UINT64_C(0x3fe0000000000000);
    }
    if (width == 4) {
        uint32_t word = x;
        memcpy(p, &word, sizeof(word));
    } else {
        memcpy(p, &x, sizeof(x));
    }
}

static void seed_product_padding(AVFrame *f, int stream, int planar, int width, int limited)
{
    int channels = f->ch_layout.nb_channels;
    int lanes = f->nb_samples * (planar ? 1 : channels), padded = FFALIGN(lanes, 16);
    int backed = limited ? FFMIN(lanes + 2, padded) : lanes;
    for (int p = 0; p < (planar ? channels : 1); ++p) {
        uint8_t *data = f->extended_data[p];
        for (int i = lanes; i < padded; ++i) {
            /* Two backed tail samples overflow. Beyond the advertised buffer,
             * infinity times zero exposes a read as FE_INVALID. */
            double value = i < backed ? (stream ? 2.0 : (width == 4 ? FLT_MAX : DBL_MAX))
                                      : (stream ? 0.0 : INFINITY);
            if (width == 4) {
                float single = value;
                memcpy(data + i * width, &single, width);
            } else {
                memcpy(data + i * width, &value, width);
            }
        }
        if (limited) {
            AVBufferRef *buffer = av_frame_get_plane_buffer(f, p);
            buffer->size = (size_t)(data - buffer->data) + backed * width;
            f->linesize[0] = backed * width;
        }
    }
}

static void push(Input *in, int stream, int batch, enum AVSampleFormat fmt, const AVChannelLayout *layout,
                 int halfway, int multiply, int observe_padding)
{
    if (in->closed)
        return;
    if (in->offset == in->length) {
        check(av_buffersrc_close(in->ctx, timestamp(stream, in->offset), 0));
        in->closed = 1;
        return;
    }
    AVFrame *f = av_frame_alloc();
    f->format = fmt;
    f->sample_rate = 48000;
    f->nb_samples = FFMIN(batch, in->length - in->offset);
    f->pts = timestamp(stream, in->offset);
    f->duration = 2 * f->nb_samples;
    check(av_channel_layout_copy(&f->ch_layout, layout));
    check(av_frame_get_buffer(f, 0));
    int planar = av_sample_fmt_is_planar(fmt), width = av_get_bytes_per_sample(fmt);
    for (int i = 0; i < f->nb_samples; ++i) {
        for (int ch = 0; ch < layout->nb_channels; ++ch) {
            uint8_t *p = f->extended_data[planar ? ch : 0] + width * (planar ? i : i * layout->nb_channels + ch);
            fill_sample(p, width, stream, ch, in->offset + i, halfway, multiply);
        }
    }
    if (multiply && observe_padding)
        seed_product_padding(f, stream, planar, width, observe_padding & LIMITED_FRAME);
    in->offset += f->nb_samples;
    check(av_buffersrc_add_frame_flags(in->ctx, f, 0));
    av_frame_free(&f);
}

static void print_frame(AVFrame *f, int turn)
{
    int planar = av_sample_fmt_is_planar(f->format), channels = f->ch_layout.nb_channels;
    int bytes = f->nb_samples * av_get_bytes_per_sample(f->format) * (planar ? 1 : channels);
    printf("frame %d %s %d %d %d %" PRId64 " %" PRId64 " ", turn,
           av_get_sample_fmt_name(f->format), channels, f->sample_rate, f->nb_samples, f->pts, f->duration);
    for (int p = 0; p < (planar ? channels : 1); ++p)
        for (int i = 0; i < bytes; ++i)
            printf("%02x", f->extended_data[p][i]);
    putchar('\n');
}

static void observe_weight_commands(AVFilterContext *filter)
{
    static const char *const weights[] = {
        "0 -0 1 -1", "nan(0x4234567800000) 1", "-nan(0x1234567800000) 1", "0.375 -0.625 2 3"
    };
    fenv_t saved;
    feholdexcept(&saved);
    for (size_t i = 0; i < FF_ARRAY_ELEMS(weights); ++i) {
        feclearexcept(FE_ALL_EXCEPT);
        check(avfilter_process_command(filter, "weights", weights[i], NULL, 0, 0));
        printf("flags weights %x\n", (unsigned)fetestexcept(FE_ALL_EXCEPT));
    }
    fesetenv(&saved);
}

static int receive_frame(AVFilterContext *sink, AVFrame *out, int observe)
{
    if (!observe)
        return av_buffersink_get_frame(sink, out);
    fenv_t saved;
    feholdexcept(&saved);
    int status = av_buffersink_get_frame(sink, out);
    unsigned flags = fetestexcept(FE_ALL_EXCEPT);
    fesetenv(&saved);
    if (observe & PADDED_FRAMES)
        printf("flags receive %x\n", flags);
    if ((observe & LIMITED_FRAME) && ((flags & FE_INVALID) || (status >= 0 && !(flags & FE_OVERFLOW)))) {
        fprintf(stderr, "unexpected exceptions from a short audio plane: %x\n", flags);
        exit(1);
    }
    return status;
}

static int scenario(int argc, char **argv)
{
    if (argc < 9)
        return 2;
    const char *name = argv[1], *format = argv[2], *opts = argv[4];
    int commands = atoi(argv[5]), count = argc - 8;
    int padding = commands & (PADDED_FRAMES | LIMITED_FRAME);
    const char *control = argv[7];
    int halfway = strcmp(control, "stream") != 0;
    int rounding = !strcmp(control, "up") ? FE_UPWARD : !strcmp(control, "down") ? FE_DOWNWARD :
                   !strcmp(control, "zero") ? FE_TOWARDZERO : FE_TONEAREST;
    fenv_t saved;
    fegetenv(&saved);
    fesetround(rounding);
    feclearexcept(FE_ALL_EXCEPT);
    feraiseexcept(FE_DIVBYZERO);
    av_force_cpu_flags(!strcmp(argv[6], "scalar") ? 0 : -1);
    AVFilterGraph *graph = avfilter_graph_alloc();
    graph->nb_threads = 1;
    avfilter_graph_set_auto_convert(graph, AVFILTER_AUTO_CONVERT_NONE);
    AVChannelLayout layout;
    av_channel_layout_default(&layout, atoi(argv[3]));
    char layout_name[64], args[160];
    check(av_channel_layout_describe(&layout, layout_name, sizeof(layout_name)));
    snprintf(args, sizeof(args), "time_base=1/96000:sample_rate=48000:sample_fmt=%s:channel_layout=%s",
             format, layout_name);
    enum AVSampleFormat fmt = av_get_sample_fmt(format);
    Input *inputs = calloc(count, sizeof(*inputs));
    AVFilterContext *filter, *sink;
    check(avfilter_graph_create_filter(&filter, avfilter_get_by_name(name), "mix", *opts ? opts : NULL, NULL, graph));
    for (int i = 0; i < count; ++i) {
        char source_name[32];
        snprintf(source_name, sizeof(source_name), "input%d", i);
        if (sscanf(argv[i + 8], "%d:%d", &inputs[i].length, &inputs[i].step) != 2)
            return 2;
        check(avfilter_graph_create_filter(&inputs[i].ctx, avfilter_get_by_name("abuffer"), source_name, args, NULL, graph));
        check(avfilter_link(inputs[i].ctx, 0, filter, i));
    }
    check(avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "sink", NULL, NULL, graph));
    check(avfilter_link(filter, 0, sink, 0));
    check(avfilter_graph_config(graph, NULL));
    if (commands & WEIGHT_FLAGS)
        observe_weight_commands(filter);
    AVFrame *out = av_frame_alloc();
    for (int turn = 0; ; ++turn) {
        if ((commands & CHANGE_WEIGHTS) && turn == 2)
            check(avfilter_process_command(filter, "weights", "-0.5 1.5 0.25", NULL, 0, 0));
        if ((commands & CHANGE_NORMALIZE) && turn == 4)
            check(avfilter_process_command(filter, "normalize", "0", NULL, 0, 0));
        int open = 0;
        for (int i = 0; i < count; ++i) {
            /* A complete first vector gives subsequent short frames known pool padding. */
            int batch = (padding & PADDED_FRAMES) && !inputs[i].offset ? 16 : inputs[i].step + turn % 3;
            push(&inputs[i], i, batch, fmt, &layout, halfway, !strcmp(name, "amultiply"), padding);
            open += !inputs[i].closed;
        }
        int status;
        while ((status = receive_frame(sink, out, padding)) >= 0) {
            print_frame(out, turn);
            av_frame_unref(out);
        }
        if (status == AVERROR_EOF) {
            printf("eof %d\n", turn);
            break;
        }
        if (status != AVERROR(EAGAIN) || !open)
            check(status);
    }
    av_frame_free(&out);
    avfilter_graph_free(&graph);
    av_channel_layout_uninit(&layout);
    free(inputs);
    if (fegetround() != rounding || !(fetestexcept(FE_DIVBYZERO) & FE_DIVBYZERO)) {
        fprintf(stderr, "%s changed caller rounding or cleared a preexisting exception\n", name);
        return 1;
    }
    fesetenv(&saved);
    return 0;
}

int main(int argc, char **argv)
{
    av_log_set_callback(exact_log);
    int begin = 0;
    for (int end = 1; end <= argc; ++end) {
        if (end != argc && strcmp(argv[end], "--"))
            continue;
        puts("case");
        int status = scenario(end - begin, argv + begin);
        if (status)
            return status;
        begin = end;
    }
    return 0;
}
