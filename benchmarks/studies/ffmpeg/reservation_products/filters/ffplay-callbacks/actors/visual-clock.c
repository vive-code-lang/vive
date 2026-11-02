/* Source-only direct client included after the genuine original FFTools functions.
 * The normal player is separately exercised against its SDL device and real time. */
#include <fenv.h>
#include <inttypes.h>
#include <valgrind/callgrind.h>

static int vis_actor_active, vis_draws, vis_calls;
static int64_t vis_clock_us;
static uint64_t vis_seen, vis_speed_after;
static int vis_change_speed;

int64_t __real_av_gettime_relative(void);
int64_t __wrap_av_gettime_relative(void);
int64_t __wrap_av_gettime_relative(void)
{
    if (!vis_actor_active)
        return __real_av_gettime_relative();
    vis_calls++;
    return vis_clock_us;
}

static int vis_actor_present(VideoState *is)
{
    if (!vis_actor_active)
        return 0;
    vis_draws++;
    vis_seen = av_double2int(is->last_vis_time);
    if (vis_change_speed)
        rdftspeed = av_int2double(vis_speed_after);
    return 1;
}

int main(void)
{
    char label[64];
    unsigned mode, audio, disabled, paused, force, round, change;
    const int rounds[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    uint64_t last, speed, left, after;
    int64_t micros;
    AVFormatContext *format = avformat_alloc_context();
    AVStream *stream = avformat_new_stream(format, NULL);
    show_status = 0;
    while (scanf("%63s %u %u %u %u %u %u %" SCNd64 " %" SCNx64 " %" SCNx64 " %" SCNx64 " %u %" SCNx64,
                 label, &mode, &audio, &disabled, &paused, &force, &round, &micros,
                 &last, &speed, &left, &change, &after) == 13) {
        VideoState is = { 0 };
        double remaining = av_int2double(left);
        is.show_mode = mode;
        is.audio_st = audio ? stream : NULL;
        is.paused = paused;
        is.force_refresh = force;
        is.last_vis_time = av_int2double(last);
        display_disable = disabled;
        rdftspeed = av_int2double(speed);
        vis_clock_us = micros;
        vis_speed_after = after;
        vis_change_speed = change;
        vis_seen = 0;
        vis_calls = vis_draws = 0;
        fesetround(rounds[round]);
        feclearexcept(FE_ALL_EXCEPT);
        vis_actor_active = 1;
        const int count = getenv("S36_COUNT") != NULL;
        if (count) { CALLGRIND_TOGGLE_COLLECT; }
        video_refresh(&is, &remaining);
        if (count) { CALLGRIND_TOGGLE_COLLECT; }
        vis_actor_active = 0;
        int flags = fetestexcept(FE_ALL_EXCEPT);
        printf("%s %d %d %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %d %d\n",
               label, vis_calls, vis_draws, vis_seen, av_double2int(is.last_vis_time),
               av_double2int(remaining), flags, is.force_refresh);
    }
    avformat_free_context(format);
    return 0;
}
