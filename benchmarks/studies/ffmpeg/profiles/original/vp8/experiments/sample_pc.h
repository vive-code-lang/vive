/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SAMPLE_PC_H
#define VIVE_FFMPEG_SAMPLE_PC_H

#include <link.h>
#include <signal.h>
#include <ucontext.h>

static uintptr_t samples[65536], load_address;
static volatile sig_atomic_t filled;

static void collect(int signo, siginfo_t *info, void *frame)
{
    if (filled < sizeof(samples)/sizeof(*samples))
        samples[filled++] = ((ucontext_t *)frame)->uc_mcontext.gregs[REG_RIP];
}

static int address(struct dl_phdr_info *info, size_t size, void *data)
{
    if (!*info->dlpi_name) {
        load_address = info->dlpi_addr;
        return 1;
    }
    return 0;
}

static timer_t sample_begin(int interval_us)
{
    dl_iterate_phdr(address, NULL);
    struct sigaction handler = {.sa_sigaction=collect,.sa_flags=SA_SIGINFO};
    sigemptyset(&handler.sa_mask);
    const int signal = SIGRTMIN + 3;
    av_assert0(sigaction(signal, &handler, NULL) == 0);
    struct sigevent event = {.sigev_notify=SIGEV_SIGNAL, .sigev_signo=signal};
    timer_t timer;
    av_assert0(timer_create(CLOCK_THREAD_CPUTIME_ID, &event, &timer) == 0);
    struct itimerspec when = { .it_interval={.tv_nsec=interval_us*1000L},.it_value={.tv_nsec=interval_us*1000L} };
    av_assert0(timer_settime(timer, 0, &when, NULL) == 0);
    return timer;
}

static void sample_write(const char *name)
{
    FILE *raw = fopen(name, "w");
    av_assert0(raw);
    for (int i = 0; i < filled; i++) fprintf(raw,"%lx\n",(unsigned long)(samples[i]-load_address));
    av_assert0(fclose(raw) == 0);
}

#endif
