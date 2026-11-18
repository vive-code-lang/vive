/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libswresample/swresample.h"
#include "libavutil/mem.h"
#include "libavutil/intfloat.h"
#include <stdio.h>
#include <fenv.h>

#define main original_ffplay_main
int original_ffplay_main(int argc, char **argv);
#include VIVE_FFPLAY_SOURCE
#undef main
#if defined(CONFIG_LIBVIVE_FFPLAY_AUDIO_DECODE) && CONFIG_LIBVIVE_FFPLAY_AUDIO_DECODE
static int sync_samples(VideoState *is, int samples)
{
    uint64_t result;
    if (!vive_play_audio_synchronize((uintptr_t)is, samples, &result)) abort();
    return (int)(int64_t)result;
}
#else
#define sync_samples synchronize_audio
#endif
/* Preserve the stock worker's arithmetic. Inlining constant test inputs can
 * move a multiply outside its original compound expression. */
static int (*volatile read_sync)(VideoState *, int) = sync_samples;
static int (*volatile read_frame)(VideoState *) = audio_decode_frame;

static char message[512];

static void record_log(void *context, int level, const char *fmt, va_list arguments)
{
    if (!context)
        vsnprintf(message + strlen(message), sizeof(message) - strlen(message), fmt, arguments);
}

static void clocks(VideoState *is, int master, double delta, int count, double threshold)
{
    is->av_sync_type = master ? AV_SYNC_AUDIO_MASTER : AV_SYNC_EXTERNAL_CLOCK;
    is->audio_st = (AVStream *)is;
    is->audclk.queue_serial = &is->audclk.serial;
    is->extclk.queue_serial = &is->extclk.serial;
    is->audclk.paused = is->extclk.paused = 1;
    is->audclk.pts = 1 + delta;
    is->extclk.pts = 1;
    is->audio_clock = 12.25;
    is->audio_diff_avg_coef = exp(log(0.01) / AUDIO_DIFF_AVG_NB);
    is->audio_diff_cum = -0.037123456789;
    is->audio_diff_avg_count = count;
    is->audio_diff_threshold = threshold;
}

static int compare_sync(void)
{
    const double offsets[] = {NAN, -10, -9.99999, -0.1, -0.0001, 0, 0.0001, 0.1, 9.99999, 10};
    const int histories[] = {0, 19, 20, 25}, samples[] = {11, 511, 1024};
    VideoState *is = av_mallocz(sizeof(*is));
    if (!is) abort();
    int cases = 0;
    for (int m = 0; m != 2; ++m)
        for (size_t d = 0; d < FF_ARRAY_ELEMS(offsets); ++d)
            for (size_t c = 0; c < FF_ARRAY_ELEMS(histories); ++c)
                for (size_t s = 0; s < FF_ARRAY_ELEMS(samples); ++s)
                    for (int t = 0; t != 2; ++t) {
                        clocks(is, m, offsets[d], histories[c], t ? 5 : 0.0001);
                        is->audio_src.freq = 48000;
                        message[0] = 0;
                        int wanted = read_sync(is, samples[s]);
                        printf("%d %d %016" PRIx64 " %s\n", wanted, is->audio_diff_avg_count,
                               av_double2int(is->audio_diff_cum), message);
                        ++cases;
                    }
    av_free(is);
    return cases;
}

static void enqueue(VideoState *is, enum AVSampleFormat format, int channels, int rate, int serial, double pts)
{
    Frame *af = frame_queue_peek_writable(&is->sampq);
    AVFrame *f = af->frame;
    af->serial = serial;
    af->pts = pts;
    f->format = format;
    f->nb_samples = 513;
    f->sample_rate = rate;
    av_channel_layout_default(&f->ch_layout, channels);
    if (av_frame_get_buffer(f, 0) < 0) abort();
    int planar = av_sample_fmt_is_planar(format), planes = planar ? channels : 1;
    for (int p = 0; p < planes; ++p)
        for (int i = 0; i < f->nb_samples * (planar ? 1 : channels); ++i) {
            int sample = ((i * 127 + p * 73 + serial * 31) % 30001) - 15000;
            if (format == AV_SAMPLE_FMT_FLTP) ((float *)f->data[p])[i] = sample / 32768.0f;
            else ((int16_t *)f->data[p])[i] = sample;
        }
    frame_queue_push(&is->sampq);
}

static void decode(int config, int stale, int sync, int unknown_pts)
{
    VideoState *is = av_mallocz(sizeof(*is));
    if (!is) abort();
    int format = config == 2 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_S16;
    int channels = config == 3 ? 1 : 2, rate = config == 1 ? 44100 : 48000;
    int64_t result;
    is->audioq.serial = 12;
    is->audio_clock_serial = -5;
    clocks(is, !sync, sync == 2 ? -0.3 : 0.2, 20, 0.001);
    is->audio_tgt.freq = is->audio_src.freq = config == 6 ? 0 : 48000;
    is->audio_tgt.fmt = is->audio_src.fmt = AV_SAMPLE_FMT_S16;
    av_channel_layout_default(&is->audio_tgt.ch_layout, 2);
    av_channel_layout_default(&is->audio_src.ch_layout, 2);
    if (frame_queue_init(&is->sampq, &is->audioq, 4, 1) < 0) abort();
    if (stale) enqueue(is, format, channels, rate, 11, 123.5);
    enqueue(is, format, channels, rate, 12, unknown_pts ? NAN : -0.725);
    is->audioq.abort_request = config == 5;
    is->paused = config == 4;
    if (config == 7 || config == 8) {
        if (swr_alloc_set_opts2(&is->swr_ctx, &is->audio_tgt.ch_layout, is->audio_tgt.fmt,
                                is->audio_tgt.freq, &is->audio_src.ch_layout, is->audio_src.fmt,
                                is->audio_src.freq, 0, NULL) < 0 || swr_init(is->swr_ctx) < 0) abort();
    }
    if (config == 7) av_max_alloc(64);
    message[0] = 0;
    result = read_frame(is);
    if (config == 7) {
        av_max_alloc(INT_MAX);
        if (!sync && result != AVERROR(ENOMEM)) abort();
    }
    printf("%" PRId64 " %d %d %d %d %d %d %d %d %d %016" PRIx64 " %016" PRIx64 " %s\n",
           result, is->sampq.rindex, is->sampq.size, is->sampq.rindex_shown, is->audio_clock_serial,
           is->audio_src.ch_layout.nb_channels, is->audio_src.freq, is->audio_src.fmt, !!is->swr_ctx,
           is->audio_buf && is->audio_buf != is->audio_buf1,
           av_double2int(is->audio_clock), av_double2int(is->audio_diff_cum), message);
    if (result > 0 && (int64_t)fwrite(is->audio_buf, 1, result, stdout) != result) abort();
    frame_queue_destroy(&is->sampq);
    swr_free(&is->swr_ctx);
    av_freep(&is->audio_buf1);
    av_channel_layout_uninit(&is->audio_tgt.ch_layout);
    av_channel_layout_uninit(&is->audio_src.ch_layout);
    av_free(is);
}

static int compare_frames(void)
{
    int frames = 0;
    for (int source = 0; source != 9; ++source)
        for (int stale = 0; stale != 2; ++stale)
            for (int sync = 0; sync != 3; ++sync)
                for (int pts = 0; pts != 2; ++pts) {
                    decode(source, stale, sync, pts);
                    ++frames;
                }
    return frames;
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    int frames = 0, decisions = 0, initial = fegetround();
    if (SDL_Init(SDL_INIT_TIMER) != 0) return 1;
    av_log_set_callback(record_log);
    for (size_t i = 0; i < FF_ARRAY_ELEMS(modes); ++i) {
        if (fesetround(modes[i]) != 0) return 1;
        decisions += compare_sync();
        frames += compare_frames();
    }
    fesetround(initial);
    SDL_Quit();
    printf("{\"rounding_modes\":%zu,\"sync_decisions\":%d,\"frames\":%d}\n",
           FF_ARRAY_ELEMS(modes), decisions, frames);
    return 0;
}
