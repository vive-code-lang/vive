/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdio.h>
#include <unistd.h>
#include <sys/wait.h>
#include "libavutil/avassert.h"
#include "windows_fixture/windows.h"
#include "windows_fixture/conio.h"

#undef HAVE_TERMIOS_H
#undef HAVE_SETCONSOLECTRLHANDLER
#undef HAVE_PEEKNAMEDPIPE
#undef HAVE_GETSTDHANDLE
#undef HAVE_KBHIT
#define HAVE_TERMIOS_H 0
#define HAVE_SETCONSOLECTRLHANDLER 1
#define HAVE_PEEKNAMEDPIPE 1
#define HAVE_GETSTDHANDLE 1
#define HAVE_KBHIT 1

static PHANDLER_ROUTINE installed;
static int yields, handles, peeks, reads, console, ready, available, count, returned;
BOOL SetConsoleCtrlHandler(PHANDLER_ROUTINE handler, BOOL enable)
{
    installed = enable ? handler : NULL;
    return TRUE;
}
HANDLE GetStdHandle(DWORD type)
{
    av_assert0(type == STD_INPUT_HANDLE);
    ++handles;
    return (HANDLE)(uintptr_t)19;
}
BOOL GetConsoleMode(HANDLE handle, DWORD *mode) { return console; }
BOOL PeekNamedPipe(HANDLE h, void *buffer, DWORD size, DWORD *read, DWORD *bytes, DWORD *left)
{
    ++peeks;
    *bytes = available;
    return ready;
}
int kbhit(void) { return ready; }
int getch(void) { return returned; }
static ssize_t fake_read(int fd, void *buffer, size_t n)
{
    ++reads;
    *(unsigned char *)buffer = (unsigned char)returned;
    return count;
}

int process_original_main(int, char **);
#define read fake_read
#define main process_original_main
#include FFTOOLS_FIXTURE_UNIT
#undef main
#undef read

void Sleep(DWORD ms)
{
    av_assert0(!ms);
    if (++yields == 3) ffmpeg_exited = 1;
}

static void observe(void *ctx, int level, const char *fmt, va_list args) { vprintf(fmt, args); }

static void input_case(int is_console)
{
    console = is_console;
    for (int i = 0; i < 6; i++) {
        ready = i != 0;
        available = i > 1;
        count = i == 2 ? -1 : i == 3 ? 0 : 1;
        returned = i == 4 ? 249 : 63;
        int key = read_key();
        printf("keyboard %d/%d key=%d handles=%d peeks=%d read=%d\n", console, i, key, handles, peeks, reads);
    }
    fflush(stdout);
}

int main(void)
{
    stdin_interaction = 0;
    term_init();
    av_assert0(installed);
    av_log_set_callback(observe);
    const DWORD events[] = {CTRL_C_EVENT, CTRL_BREAK_EVENT, CTRL_CLOSE_EVENT, CTRL_LOGOFF_EVENT,
                            CTRL_SHUTDOWN_EVENT, 3, 4, 17};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(events); i++) {
        yields = ffmpeg_exited = received_sigterm = received_nb_signals = 0;
        BOOL handled = installed(events[i]);
        printf("console %u handled=%d sig=%d count=%d yields=%d\n",
               events[i], handled, received_sigterm, received_nb_signals, yields);
    }
    fflush(stdout);
    for (int is_console = 0; is_console <= 1; is_console++) {
        pid_t child = fork();
        av_assert0(child >= 0);
        if (!child) {
            input_case(is_console);
            _exit(0);
        }
        int status;
        av_assert0(waitpid(child, &status, 0) == child && status == 0);
    }
    return 0;
}
