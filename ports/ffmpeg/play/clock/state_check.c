/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The same deterministically sampled host clock drives stock and Surface. */
#include <assert.h>
#include <fenv.h>
#include <stdint.h>
#include "libavutil/time.h"

static unsigned next_tick;
static int64_t sample_tick(void)
{
    /* A host clock is an external observation. Keep Clang from folding a
     * known time before the test installs the caller's rounding mode. */
    static const volatile int64_t ticks[] = {0, 7, -1, 999999, 1000001, 19000007,
                                    9007199254740993LL, -72057594037927941LL};
    return ticks[next_tick++ % (sizeof(ticks) / sizeof(ticks[0]))];
}
#define av_gettime_relative sample_tick
int ffplay_program_main(int, char **);
#define main ffplay_program_main
#include VIVE_FFPLAY_SOURCE
#undef main
#include "libavutil/intfloat.h"

static void clock_log(void *opaque, int level, const char *format, va_list args)
{
    if (level == AV_LOG_TRACE)
        vprintf(format, args);
}

static void write_clock(const Clock *c, const int *owner)
{
    printf("%016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %d %d %d %u\n",
           av_double2int(c->pts), av_double2int(c->pts_drift), av_double2int(c->last_updated),
           av_double2int(c->speed), c->serial, c->paused, c->queue_serial == owner, next_tick);
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const double speeds[] = {0.0, 0.99, 1.0, 1.01, -1.0};
    VideoState *is = av_mallocz(sizeof(*is));
    AVStream stream = {0};
    int audio = 3, video = 5;
    assert(is);
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(clock_log);
    for (unsigned m = 0; m < FF_ARRAY_ELEMS(modes); m++) {
        assert(fesetround(modes[m]) == 0);
        next_tick = 0;
        init_clock(&is->audclk, &audio);
        init_clock(&is->vidclk, &video);
        init_clock(&is->extclk, &is->extclk.serial);
        write_clock(&is->audclk, &audio);
        write_clock(&is->vidclk, &video);
        set_clock(&is->audclk, 10.0, audio);
        set_clock(&is->vidclk, -0.0, video);
        set_clock(&is->extclk, 1.25, 9);
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(speeds); i++) {
            is->vidclk.paused = i % 2;
            set_clock_speed(&is->vidclk, speeds[i]);
            write_clock(&is->vidclk, &video);
        }
        for (int available = 0; available < 4; available++) {
            is->audio_st = available & 1 ? &stream : NULL;
            is->video_st = available & 2 ? &stream : NULL;
            for (int master = AV_SYNC_AUDIO_MASTER; master <= AV_SYNC_EXTERNAL_CLOCK; master++) {
                is->av_sync_type = master;
                printf("master %d %d %016" PRIx64 "\n", available, master, av_double2int(get_master_clock(is)));
            }
        }
        is->av_sync_type = AV_SYNC_AUDIO_MASTER;
        is->audio_st = &stream;
        is->max_frame_duration = 10.0;
        is->audclk.paused = is->vidclk.paused = 1;
        set_clock_at(&is->audclk, 4.0, audio, 1.0);
        static const volatile double positions[] = {3.75, 3.96, 4.0, 4.04, 4.25};
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(positions); ++i) {
            set_clock_at(&is->vidclk, positions[i], video - (i == 0), 1.0);
            const unsigned before = next_tick;
            feclearexcept(FE_ALL_EXCEPT);
            feraiseexcept(FE_DIVBYZERO);
            const double frame_seconds = i & 1 ? 0.125 : 0.04;
            Frame previous = {.serial = video, .pts = i & 1 ? NAN : 0.0, .duration = frame_seconds};
            Frame next = {.serial = video, .pts = frame_seconds};
            double delay = compute_target_delay(vp_duration(is, &previous, &next), is);
            printf("delay %u %016" PRIx64 " %x %u\n", i, av_double2int(delay),
                   fetestexcept(FE_ALL_EXCEPT), next_tick - before);
        }
        is->av_sync_type = AV_SYNC_VIDEO_MASTER;
        is->video_st = &stream;
        const unsigned before = next_tick;
        const double nominal = compute_target_delay(0.04, is);
        printf("video master %016" PRIx64 " %u\n", av_double2int(nominal), next_tick - before);
        for (int seq = video - 1; seq <= video + 1; seq++) {
            update_video_pts(is, 0.125, seq);
            write_clock(&is->vidclk, &video);
            write_clock(&is->extclk, &is->extclk.serial);
        }
    }
    assert(fesetround(FE_TONEAREST) == 0);
    av_free(is);
    return 0;
}
