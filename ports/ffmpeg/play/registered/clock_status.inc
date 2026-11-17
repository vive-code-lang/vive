/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive the original and checked players with the same packet levels and clock. */
#include <fenv.h>
#include <inttypes.h>

static void clock_state(VideoState *is)
{
    init_clock(&is->audclk, &is->audioq.serial);
    init_clock(&is->vidclk, &is->videoq.serial);
    init_clock(&is->extclk, &is->extclk.serial);
    set_clock_at(&is->audclk, 2.25, is->audioq.serial, 1.0);
    set_clock_at(&is->vidclk, 2.00, is->videoq.serial, 1.0);
    set_clock_at(&is->extclk, 1.75, 7, 1.0);
}

static void external_clock(int mode)
{
    static const int levels[] = { -1, 0, 2, 3, 10, 11, 38 };
    static const double speeds[] = { 0.899, 0.900, 0.9995, 1.0, 1.0005, 1.010, 1.011 };
    for (unsigned a = 0; a < FF_ARRAY_ELEMS(levels); a++)
        for (unsigned v = 0; v < FF_ARRAY_ELEMS(levels); v++)
            for (unsigned s = 0; s < FF_ARRAY_ELEMS(speeds); s++) {
                static VideoState is;
                double remaining = 0.25;
                is.av_sync_type = AV_SYNC_EXTERNAL_CLOCK;
                is.realtime = 1;
                is.audio_stream = levels[a] < 0 ? -1 : 0;
                is.video_stream = levels[v] < 0 ? -1 : 1;
                is.audioq.nb_packets = FFMAX(0, levels[a]);
                is.videoq.nb_packets = FFMAX(0, levels[v]);
                clock_state(&is);
                is.extclk.speed = speeds[s];
                scheduler_reads = 0;
                feclearexcept(FE_ALL_EXCEPT);
                video_refresh(&is, &remaining);
                int flags = fetestexcept(FE_ALL_EXCEPT);
                printf("external %d %d %d %u %d %d %016" PRIx64 " %016" PRIx64
                       " %016" PRIx64 "\n", mode, levels[a], levels[v], s, scheduler_reads,
                       flags, av_double2int(is.extclk.speed), av_double2int(is.extclk.pts),
                       av_double2int(is.extclk.last_updated));
            }
}

static void status_lines(AVStream *stream)
{
    static VideoState is;
    const int gaps[] = { 0, 29999, 1, 1, 60000 };
    is.av_sync_type = AV_SYNC_EXTERNAL_CLOCK;
    is.show_mode = SHOW_MODE_VIDEO;
    is.audioq.size = 2047;
    is.videoq.size = 32768;
    is.subtitleq.size = 8197;
    is.frame_drops_early = 3;
    is.frame_drops_late = 5;
    clock_state(&is);
    for (int streams = 0; streams < 8; streams++) {
        is.audio_st = streams & 1 ? stream : NULL;
        is.video_st = streams & 2 ? stream : NULL;
        is.subtitle_st = streams & 4 ? stream : NULL;
        for (int direct = 0; direct < 2; direct++) {
            show_status = direct ? 1 : -1;
            av_log_set_level(direct ? AV_LOG_ERROR : AV_LOG_INFO);
            scheduler_time += 30000;
            for (unsigned i = 0; i < FF_ARRAY_ELEMS(gaps); i++) {
                double remaining = 0.25;
                scheduler_time += gaps[i];
                scheduler_reads = 0;
                video_refresh(&is, &remaining);
                printf("status %d %d %u %d\n", streams, direct, i, scheduler_reads);
            }
        }
    }
}

int main(void)
{
    AVFormatContext *format = avformat_alloc_context();
    AVStream *stream = avformat_new_stream(format, NULL);
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    display_disable = 1;
    show_status = 0;
    scheduler_time = 1700123;
    for (unsigned r = 0; r < FF_ARRAY_ELEMS(modes); r++) {
        if (fesetround(modes[r]))
            return 1;
        external_clock(r);
    }
    if (fesetround(FE_TONEAREST))
        return 2;
    status_lines(stream);
    avformat_free_context(format);
    return 0;
}
