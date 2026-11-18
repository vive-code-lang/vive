/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include "libavutil/avassert.h"
#include "libavutil/time.h"

#if defined(FFPC_FIXTURE_SIGACTION) && !defined(__linux__)
/* Use this host's POSIX ABI to exercise FFmpeg's Linux sigaction branch. */
#include "ffmpeg.h"
#include "ffmpeg_sched.h"
#include "ffmpeg_utils.h"
#include "cmdutils.h"
#include "graph/graphprint.h"
#define __linux__ 1
#endif

static int clock_reads;
static int64_t fixed_now(void) { return 71000 - 301 * clock_reads++; }
static int fixed_usage(int who, struct rusage *r)
{
    r->ru_utime.tv_sec = clock_reads;
    r->ru_utime.tv_usec = 295;
    r->ru_stime.tv_sec = 2 * clock_reads;
    r->ru_stime.tv_usec = 311 + clock_reads;
    return 0;
}

static int installed[16], installations;
static void (*record_signal(int sig, void (*handler)(int)))(int)
{
    installed[installations++] = sig;
    return signal(sig, handler);
}

#if defined(__linux__)
static int record_action(int sig, const struct sigaction *next, struct sigaction *old)
{
    if (next) {
        installed[installations++] = sig;
        av_assert0(next->sa_flags & SA_RESTART);
        av_assert0(sigismember(&next->sa_mask, SIGINT));
    }
    return sigaction(sig, next, old);
}
#define sigaction(sig, next, old) record_action(sig, next, old)
#endif
#define signal(sig, handler) record_signal(sig, handler)

static void print_installations(void)
{
    printf("installed");
    for (int i = 0; i < installations; i++) printf(" %d", installed[i]);
    puts("");
}

int process_original_main(int, char **);
#define av_gettime_relative fixed_now
#define getrusage fixed_usage
#define main process_original_main
#include FFTOOLS_FIXTURE_UNIT
#undef main

static void observe(void *logctx, int level, const char *fmt, va_list ap) { vprintf(fmt, ap); }

static void benchmark(void)
{
    char text[1223];
    memset(text, 'x', sizeof(text) - 1);
    text[sizeof(text) - 1] = 0;
    av_log_set_callback(observe);
    do_benchmark_all = 0;
    update_benchmark("disabled: %d", 123);
    av_assert0(clock_reads == 0);
    do_benchmark_all = 1;
    update_benchmark(NULL);
    update_benchmark("frame %d %s %g", 23, "test", 4.75);
    update_benchmark("%s", text);
    do_benchmark_all = 0;
    update_benchmark(NULL);
    printf("samples=%d user=%"PRId64" sys=%"PRId64" real=%"PRId64"\n",
           clock_reads, current_time.user_usec, current_time.sys_usec, current_time.real_usec);
}

#if HAVE_TERMIOS_H
static void tty(void)
{
    int master = posix_openpt(O_RDWR | O_NOCTTY);
    av_assert0(master >= 0 && !grantpt(master) && !unlockpt(master));
    int slave = open(ptsname(master), O_RDWR | O_NOCTTY);
    av_assert0(slave >= 0 && dup2(slave, 0) == 0);
    struct termios before = {0}, raw = {0}, after = {0};
    av_assert0(!tcgetattr(0, &before));
    stdin_interaction = 1;
    installations = 0;
    term_init();
    print_installations();
    av_assert0(!tcgetattr(0, &raw));
    int none = read_key();
    unsigned char key = 197;
    av_assert0(write(master, &key, 1) == 1);
    fd_set fds;
    FD_ZERO(&fds);
    FD_SET(0, &fds);
    av_assert0(select(1, &fds, NULL, NULL, NULL) == 1);
    int byte = read_key();
    sigset_t armed;
    sigemptyset(&armed);
    sigaddset(&armed, SIGTERM);
    av_assert0(!sigprocmask(SIG_UNBLOCK, &armed, NULL));
    av_assert0(!raise(SIGTERM));
    av_assert0(!tcgetattr(0, &after));
    tcflag_t changed = before.c_lflag ^ after.c_lflag;
    tcflag_t pending = 0;
#ifdef PENDIN
    pending = PENDIN;
#endif
    /* Returning to canonical mode can set PENDIN until the next read. */
    int restored = before.c_iflag == after.c_iflag && before.c_oflag == after.c_oflag &&
                   !(changed & ~pending) && before.c_cflag == after.c_cflag &&
                   !memcmp(before.c_cc, after.c_cc, sizeof(before.c_cc));
    printf("tty raw=%d,%d,%d,%d VMIN=%d VTIME=%d empty=%d key=%d restored=%d pending=%d\n",
           !(raw.c_iflag & (BRKINT | ICRNL | IXON)), !!(raw.c_oflag & OPOST),
           !(raw.c_lflag & (ECHO | ICANON | IEXTEN)), (raw.c_cflag & CSIZE) == CS8,
           raw.c_cc[VMIN], raw.c_cc[VTIME], none, byte, restored, !!(changed & pending));
    av_assert0(restored && received_sigterm == SIGTERM && none == -1 && byte == key);
    if (changed & pending) {
        char line[2];
        av_assert0(write(master, "p\n", 2) == 2 && read(0, line, 2) == 2);
        av_assert0(!tcgetattr(0, &after) && before.c_lflag == after.c_lflag);
    }
    close(slave);
    close(master);
}
#endif

static void signals(int initialized)
{
    int control[2];
    av_assert0(pipe(control) == 0);
    fflush(NULL);
    pid_t pid = fork();
    av_assert0(pid >= 0);
    if (pid == 0) {
        close(control[0]);
        sigset_t mask, previous;
        sigemptyset(&mask);
        sigaddset(&mask, SIGINT);
        sigprocmask(SIG_BLOCK, &mask, &previous);
        stdin_interaction = 0;
        installations = 0;
        term_init();
        print_installations();
        received_nb_signals = 0;
        received_sigterm = 0;
        atomic_store(&transcode_init_done, initialized);
        for (;;) {
            int record[] = {received_nb_signals, received_sigterm, int_cb.callback(int_cb.opaque)};
            av_assert0(write(control[1], record, sizeof(record)) == sizeof(record));
            sigsuspend(&previous);
        }
    }
    close(control[1]);
    for (int i = 0; i < 4; i++) {
        int record[3];
        av_assert0(read(control[0], record, sizeof(record)) == sizeof(record));
        av_assert0(record[0] == i && record[2] == (i > initialized));
        printf("signal%d count=%d sig=%d interrupt=%d\n", initialized, record[0], record[1], record[2]);
        av_assert0(!kill(pid, SIGINT));
    }
    int status;
    av_assert0(waitpid(pid, &status, 0) == pid && WIFEXITED(status));
    printf("signal%d exit=%d\n", initialized, WEXITSTATUS(status));
    av_assert0(WEXITSTATUS(status) == 123);
    close(control[0]);
}

int main(void)
{
    benchmark();
    signals(0);
    signals(1);
#if HAVE_TERMIOS_H
    tty();
#endif
    return 0;
}
