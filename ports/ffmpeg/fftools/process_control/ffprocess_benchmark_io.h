/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFProcessBenchmark {
    const char *format;
    va_list *args;
    BenchmarkTimeStamps time;
} FFProcessBenchmark;

bool ffpc_sample(uint64_t job, uint64_t *real, uint64_t *user, uint64_t *sys,
                 uint64_t *last_real, uint64_t *last_user, uint64_t *last_sys)
{
    FFProcessBenchmark *sample = (FFProcessBenchmark *)(uintptr_t)job;
    sample->time = get_benchmark_time_stamps();
    *real = sample->time.real_usec;
    *user = sample->time.user_usec;
    *sys = sample->time.sys_usec;
    *last_real = current_time.real_usec;
    *last_user = current_time.user_usec;
    *last_sys = current_time.sys_usec;
    return true;
}

bool ffpc_sample_message(uint64_t job, uint64_t user, uint64_t sys, uint64_t real)
{
    FFProcessBenchmark *sample = (FFProcessBenchmark *)(uintptr_t)job;
    char message[1024];
    vsnprintf(message, sizeof(message), sample->format, *sample->args);
    av_log(NULL, AV_LOG_INFO, "bench: %8"PRIu64" user %8"PRIu64" sys %8"PRIu64" real %s \n",
           user, sys, real, message);
    return true;
}

bool ffpc_save_sample(uint64_t job)
{
    current_time = ((FFProcessBenchmark *)(uintptr_t)job)->time;
    return true;
}
