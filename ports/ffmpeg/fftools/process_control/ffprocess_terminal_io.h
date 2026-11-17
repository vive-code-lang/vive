/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_process_control.h"

typedef struct FFProcessTerminal {
#if defined(__linux__)
    struct sigaction action;
#endif
#if HAVE_TERMIOS_H
    struct termios settings;
#else
    int unused;
#endif
} FFProcessTerminal;

static FFProcessTerminal *ffpc_terminal(uint64_t job)
{
    return (FFProcessTerminal *)(uintptr_t)job;
}

bool ffpc_mask(uint64_t job)
{
#if defined(__linux__)
    struct sigaction *action = &ffpc_terminal(job)->action;
    action->sa_handler = sigterm_handler;
    sigfillset(&action->sa_mask);
    action->sa_flags = SA_RESTART;
#endif
    return true;
}

bool ffpc_get_tty(uint64_t job, uint64_t *ok)
{
#if HAVE_TERMIOS_H
    *ok = !tcgetattr(0, &ffpc_terminal(job)->settings);
#else
    *ok = 0;
#endif
    return true;
}

bool ffpc_save_tty(uint64_t job)
{
#if HAVE_TERMIOS_H
    oldtty = ffpc_terminal(job)->settings;
    restore_tty = 1;
#endif
    return true;
}

bool ffpc_flags(uint64_t job, uint64_t *input, uint64_t *output, uint64_t *local, uint64_t *control)
{
#if HAVE_TERMIOS_H
    const struct termios *tty = &ffpc_terminal(job)->settings;
    *input = tty->c_iflag;
    *output = tty->c_oflag;
    *local = tty->c_lflag;
    *control = tty->c_cflag;
    return true;
#else
    return false;
#endif
}

bool ffpc_raw_masks(uint64_t *input, uint64_t *output, uint64_t *local, uint64_t *control, uint64_t *size8)
{
#if HAVE_TERMIOS_H
    *input = IGNBRK | BRKINT | PARMRK | ISTRIP | INLCR | IGNCR | ICRNL | IXON;
    *output = OPOST;
    *local = ECHO | ECHONL | ICANON | IEXTEN;
    *control = CSIZE | PARENB;
    *size8 = CS8;
    return true;
#else
    return false;
#endif
}

bool ffpc_apply_tty(uint64_t job, uint64_t input, uint64_t output, uint64_t local,
                    uint64_t control, uint64_t min, uint64_t timeout)
{
#if HAVE_TERMIOS_H
    struct termios *tty = &ffpc_terminal(job)->settings;
    tty->c_iflag = input;
    tty->c_oflag = output;
    tty->c_lflag = local;
    tty->c_cflag = control;
    tty->c_cc[VMIN] = min;
    tty->c_cc[VTIME] = timeout;
    tcsetattr(0, TCSANOW, tty);
#endif
    return true;
}

static void ffpc_register(FFProcessTerminal *state, int sig)
{
#if defined(__linux__)
    state->action.sa_handler = sigterm_handler;
    sigaction(sig, &state->action, NULL);
#else
    signal(sig, sigterm_handler);
#endif
}

bool ffpc_install(uint64_t job, uint64_t kind)
{
    FFProcessTerminal *state = ffpc_terminal(job);
    switch (kind) {
#if HAVE_TERMIOS_H
    case 0: ffpc_register(state, SIGQUIT); break;
#endif
    case 1: ffpc_register(state, SIGINT); break;
    case 2: ffpc_register(state, SIGTERM); break;
#ifdef SIGXCPU
    case 3: ffpc_register(state, SIGXCPU); break;
#endif
#ifdef SIGPIPE
    case 4: signal(SIGPIPE, SIG_IGN); break;
#endif
#if HAVE_SETCONSOLECTRLHANDLER
    case 5: SetConsoleCtrlHandler((PHANDLER_ROUTINE)CtrlHandler, TRUE); break;
#endif
    }
    return true;
}

enum {
#if defined(__linux__)
    FFPC_LINUX = 1,
#else
    FFPC_LINUX = 0,
#endif
#ifdef SIGXCPU
    FFPC_XCPU = 1,
#else
    FFPC_XCPU = 0,
#endif
#ifdef SIGPIPE
    FFPC_PIPE = 1,
#else
    FFPC_PIPE = 0,
#endif
#if HAVE_TERMIOS_H
    FFPC_INPUT = 1
#elif HAVE_KBHIT && HAVE_PEEKNAMEDPIPE && HAVE_GETSTDHANDLE
    FFPC_INPUT = 3
#elif HAVE_KBHIT
    FFPC_INPUT = 2
#else
    FFPC_INPUT = 0
#endif
};
