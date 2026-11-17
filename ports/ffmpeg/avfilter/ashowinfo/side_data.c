/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/defs.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavfilter/filters.h"
#include "libavutil/downmix_info.h"
#include "libavutil/replaygain.h"

extern const FFFilter ff_af_ashowinfo;
static AVFilterContext *watch;

static void log_frame(void *ctx, int level, const char *fmt, va_list args)
{
    if (ctx != watch)
        return;
    if (level == AV_LOG_WARNING)
        fputs("[warning]", stdout);
    vprintf(fmt, args);
}

static int side(AVFrame *f, enum AVFrameSideDataType type, const void *data, size_t size)
{
    AVFrameSideData *sd = av_frame_new_side_data(f, type, size);
    if (!sd)
        return AVERROR(ENOMEM);
    memcpy(sd->data, data, size);
    return 0;
}

static int run(void)
{
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *src, *sink, *info;
    AVFrame *f = av_frame_alloc(), *out = av_frame_alloc();
    int ret;

    g->nb_threads = 1;
    if ((ret = avfilter_graph_create_filter(&src, avfilter_get_by_name("abuffer"), "in",
             "time_base=1/8000:sample_rate=8000:channel_layout=hexadecagonal:sample_fmt=s16p", NULL, g)) < 0 ||
        (ret = avfilter_graph_create_filter(&info, &ff_af_ashowinfo.p, "observe", NULL, NULL, g)) < 0 ||
        (ret = avfilter_graph_create_filter(&sink, avfilter_get_by_name("abuffersink"), "out", NULL, NULL, g)) < 0 ||
        (ret = avfilter_link(src, 0, info, 0)) < 0 || (ret = avfilter_link(info, 0, sink, 0)) < 0 ||
        (ret = avfilter_graph_config(g, NULL)) < 0)
        goto done;
    watch = info;
    for (int n = 0; n < 12; n++) {
        enum AVMatrixEncoding matrix = n;
        enum AVAudioServiceType service = n;
        AVDownmixInfo mix = { .preferred_downmix_type = n % 5, .center_mix_level = 0.3125,
            .center_mix_level_ltrt = 0.5, .surround_mix_level = -0.25,
            .surround_mix_level_ltrt = 1.25, .lfe_mix_level = 0.75 };
        AVReplayGain gain = { .track_gain = n % 2 ? -293425 : INT32_MIN, .track_peak = n % 2 ? UINT32_MAX : 0,
            .album_gain = n % 2 ? INT32_MAX : INT32_MIN + 1, .album_peak = 65537 };
        uint8_t other[] = { 2, 5, 11 };
        f->pts = n == 3 ? AV_NOPTS_VALUE : 11 * n - 20;
        f->nb_samples = 7 + n;
        f->sample_rate = 8000;
        f->format = AV_SAMPLE_FMT_S16P;
        if ((ret = av_channel_layout_from_string(&f->ch_layout, "hexadecagonal")) < 0 ||
            (ret = av_frame_get_buffer(f, 0)) < 0)
            goto done;
        for (int c = 0; c < 16; c++)
            for (int i = 0; i < 2 * f->nb_samples; i++)
                f->extended_data[c][i] = 13 * c + 7 * n + i;
        if ((ret = side(f, AV_FRAME_DATA_MATRIXENCODING, &matrix, n == 11 ? 1 : sizeof(matrix))) < 0 ||
            (ret = side(f, AV_FRAME_DATA_DOWNMIX_INFO, &mix, n == 11 ? 1 : sizeof(mix))) < 0 ||
            (ret = side(f, AV_FRAME_DATA_REPLAYGAIN, &gain, n == 11 ? 1 : sizeof(gain))) < 0 ||
            (ret = side(f, AV_FRAME_DATA_AUDIO_SERVICE_TYPE, &service, n == 11 ? 1 : sizeof(service))) < 0 ||
            (ret = side(f, AV_FRAME_DATA_DISPLAYMATRIX, other, sizeof(other))) < 0 ||
            (ret = av_buffersrc_write_frame(src, f)) < 0 || (ret = av_buffersink_get_frame(sink, out)) < 0)
            goto done;
        for (int c = 0; c < 16; c++)
            if (f->extended_data[c] != out->extended_data[c]) {
                ret = AVERROR_BUG;
                goto done;
            }
        if (out->nb_side_data != f->nb_side_data || out->pts != f->pts || out->nb_samples != f->nb_samples) {
            ret = AVERROR_BUG;
            goto done;
        }
        av_frame_unref(out);
        av_frame_unref(f);
    }
    ret = 0;
done:
    watch = NULL;
    av_frame_free(&f);
    av_frame_free(&out);
    avfilter_graph_free(&g);
    return ret;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    av_log_set_callback(log_frame);
    for (unsigned i = 0; i < sizeof(modes) / sizeof(modes[0]); i++) {
        int ret;
        if (fesetround(modes[i]) || (ret = run()) < 0) {
            fprintf(stderr, "ashowinfo graph failed\n");
            return 1;
        }
    }
    return 0;
}
