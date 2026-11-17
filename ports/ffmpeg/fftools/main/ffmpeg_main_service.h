/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffmpeg.c, Copyright (c) 2000-2003 Fabrice Bellard. */
#include "vive_ffmpeg_main.h"

typedef struct {
    int argc;
    char **argv;
    BenchmarkTimeStamps begin;
} FFViveMain;

bool ffm_boot(uint64_t job)
{
    FFViveMain *j = (FFViveMain *)(uintptr_t)job;
    init_dynload();
    setvbuf(stderr, NULL, _IONBF, 0);
    av_log_set_flags(AV_LOG_SKIP_REPEATED);
    parse_loglevel(j->argc, j->argv, options);
#if CONFIG_AVDEVICE
    avdevice_register_all();
#endif
    avformat_network_init();
    show_banner(j->argc, j->argv, options);
    return true;
}

bool ffm_allocate(uint64_t *address) { *address = (uintptr_t)sch_alloc(); return true; }
bool ffm_release(uint64_t address)
{
    Scheduler *scheduler = (Scheduler *)(uintptr_t)address;
    sch_free(&scheduler);
    return true;
}

bool ffm_parse(uint64_t job, uint64_t scheduler, uint64_t *status)
{
    FFViveMain *j = (FFViveMain *)(uintptr_t)job;
    *status = (int64_t)ffmpeg_parse_options(j->argc, j->argv, (Scheduler *)(uintptr_t)scheduler);
    return true;
}

bool ffm_files(uint64_t *inputs, uint64_t *outputs)
{
    *inputs = nb_input_files;
    *outputs = nb_output_files;
    return true;
}

bool ffm_missing(uint64_t empty)
{
    if (empty) {
        show_usage();
        av_log(NULL, AV_LOG_WARNING, "Use -h to get full help or, even better, run 'man %s'\n", program_name);
    } else {
        av_log(NULL, AV_LOG_FATAL, "At least one output file must be specified\n");
    }
    return true;
}

bool ffm_begin_benchmark(uint64_t job)
{
    FFViveMain *j = (FFViveMain *)(uintptr_t)job;
#if CONFIG_MEDIACODEC
    android_binder_threadpool_init_if_required();
#endif
    current_time = j->begin = get_benchmark_time_stamps();
    return true;
}

bool ffm_benchmarking(uint64_t *enabled) { *enabled = do_benchmark; return true; }
bool ffm_end_benchmark(uint64_t job)
{
    FFViveMain *j = (FFViveMain *)(uintptr_t)job;
    current_time = get_benchmark_time_stamps();
    av_log(NULL, AV_LOG_INFO, "bench: utime=%0.3fs stime=%0.3fs rtime=%0.3fs\n",
           (current_time.user_usec - j->begin.user_usec) / 1000000.0,
           (current_time.sys_usec - j->begin.sys_usec) / 1000000.0,
           (current_time.real_usec - j->begin.real_usec) / 1000000.0);
    return true;
}

bool ffm_announce(void)
{
    print_stream_maps();
    atomic_store(&transcode_init_done, 1);
    return true;
}

bool ffm_start(uint64_t scheduler, uint64_t *result)
{
    *result = (int64_t)sch_start((Scheduler *)(uintptr_t)scheduler);
    return true;
}
bool ffm_interactive(uint64_t *enabled) { *enabled = stdin_interaction; return true; }
bool ffm_prompt(void) { av_log(NULL, AV_LOG_INFO, "Press [q] to stop, [?] for help\n"); return true; }
bool ffm_clock(uint64_t *now) { *now = av_gettime_relative(); return true; }
bool ffm_wait(uint64_t scheduler, uint64_t previous, uint64_t *done, uint64_t *pts)
{
    int64_t ts = (int64_t)previous;
    *done = sch_wait((Scheduler *)(uintptr_t)scheduler, stats_period, &ts);
    *pts = ts;
    return true;
}
bool ffm_signals(uint64_t *count) { *count = received_nb_signals; return true; }
bool ffm_keyboard(uint64_t now, uint64_t *result)
{
    *result = (int64_t)check_keyboard_interaction((int64_t)now);
    return true;
}
bool ffm_report(uint64_t final, uint64_t start, uint64_t now, uint64_t ts)
{
    print_report((int)final, (int64_t)start, (int64_t)now, (int64_t)ts);
    return true;
}
bool ffm_stop(uint64_t scheduler, uint64_t previous, uint64_t *result, uint64_t *pts)
{
    int64_t ts = (int64_t)previous;
    *result = (int64_t)sch_stop((Scheduler *)(uintptr_t)scheduler, &ts);
    *pts = ts;
    return true;
}
bool ffm_trailer(uint64_t index, uint64_t *result)
{
    *result = (int64_t)of_write_trailer(output_files[index]);
    return true;
}
bool ffm_terminal(void) { term_exit(); return true; }
bool ffm_cleanup(uint64_t status) { ffmpeg_cleanup((int)status); return true; }
bool ffm_exiting(uint64_t status)
{
    av_log(NULL, AV_LOG_VERBOSE, "\n");
    av_log(NULL, AV_LOG_VERBOSE, "Exiting with exit code %d\n", (int)status);
    return true;
}
