/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include "../held_audio_test.h"
static int early_command(const char *mode)
{
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *source, *fx, *sink;
    int pending = strcmp(mode, "explicit") != 0;
    if (!g ||
        avfilter_graph_create_filter(&source, avfilter_get_by_name("abuffer"), "in",
                                     "sample_rate=48000:sample_fmt=dbl:channel_layout=stereo:time_base=1/48000",
                                     NULL, g) < 0 ||
        avfilter_graph_create_filter(&fx, avfilter_get_by_name("aexciter"), "effect",
                                     pending ? NULL : "drive=3.75", NULL, g) < 0 ||
        avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, g) < 0 ||
        avfilter_link(source, 0, fx, 0) < 0 || avfilter_link(fx, 0, sink, 0) < 0)
        return 1;
    feclearexcept(FE_ALL_EXCEPT);
    if (pending && avfilter_process_command(fx, "drive", "3.75", NULL, 0, 0))
        return 1;
    if (!strcmp(mode, "pending")) {
        printf("pending command FP exceptions: %d\n", fetestexcept(FE_ALL_EXCEPT));
    } else {
        AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
        if (avfilter_graph_config(g, NULL) < 0 || !in || !out)
            return 1;
        in->format = AV_SAMPLE_FMT_DBL;
        in->sample_rate = 48000;
        in->nb_samples = 31;
        av_channel_layout_default(&in->ch_layout, 2);
        if (av_frame_get_buffer(in, 0) < 0)
            return 1;
        for (int i = 0; i < 62; ++i)
            ((double *)in->data[0])[i] = ((i * 7) % 35 - 17) * .0625;
        if (av_buffersrc_add_frame(source, in) < 0 || av_buffersink_get_frame(sink, out) < 0 ||
            fwrite(out->data[0], 16, 31, stdout) != 31)
            return 1;
        av_frame_free(&in);
        av_frame_free(&out);
    }
    avfilter_graph_free(&g);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 2)
        return early_command(argv[1]);
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const char *options[] = { "listen=1:drive=3.78:freq=4350:blend=-.7",
                              "level_in=.83:amount=2.13:ceil=19000:drive=8.71:blend=3.19" };
    const double pattern[] = { .317, -.89, -.00001, .29, 1.21, -.73, 0., 0x1p-999 };
    for (unsigned i = 0; i < sizeof(modes) / sizeof(*modes); ++i) {
        if (fesetround(modes[i]))
            return 1;
        for (unsigned j = 0; j < sizeof(options) / sizeof(*options); ++j)
            if (held_audio_row("aexciter", options[j], AV_SAMPLE_FMT_DBL, 48000, pattern, 8, 193))
                return 1;
    }
    return 0;
}
