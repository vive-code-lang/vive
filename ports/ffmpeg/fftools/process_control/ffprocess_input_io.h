/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ffpc_select(uint64_t *ready)
{
#if HAVE_TERMIOS_H
    fd_set readers;
    struct timeval tv = {0};
    FD_ZERO(&readers);
    FD_SET(0, &readers);
    *ready = (int64_t)select(1, &readers, NULL, NULL, &tv);
    return true;
#else
    return false;
#endif
}

bool ffpc_read_byte(uint64_t *code, uint64_t *value)
{
#if HAVE_TERMIOS_H || (HAVE_KBHIT && HAVE_PEEKNAMEDPIPE && HAVE_GETSTDHANDLE)
    unsigned char byte = 0;
    *code = (int64_t)read(0, &byte, 1);
    *value = byte;
    return true;
#else
    return false;
#endif
}

#if HAVE_KBHIT && HAVE_PEEKNAMEDPIPE && HAVE_GETSTDHANDLE
static HANDLE ffpc_stdin_handle;
static int ffpc_is_pipe;
#endif

bool ffpc_origin(uint64_t *handle, uint64_t *pipe)
{
#if HAVE_KBHIT && HAVE_PEEKNAMEDPIPE && HAVE_GETSTDHANDLE
    *handle = (uintptr_t)ffpc_stdin_handle;
    *pipe = ffpc_is_pipe;
    return true;
#else
    return false;
#endif
}

bool ffpc_get_handle(uint64_t *handle, uint64_t *pipe)
{
#if HAVE_KBHIT && HAVE_PEEKNAMEDPIPE && HAVE_GETSTDHANDLE
    DWORD mode;
    ffpc_stdin_handle = GetStdHandle(STD_INPUT_HANDLE);
    ffpc_is_pipe = !GetConsoleMode(ffpc_stdin_handle, &mode);
    return ffpc_origin(handle, pipe);
#else
    return false;
#endif
}

bool ffpc_pipe_bytes(uint64_t handle, uint64_t *ok, uint64_t *count)
{
#if HAVE_KBHIT && HAVE_PEEKNAMEDPIPE && HAVE_GETSTDHANDLE
    DWORD available = 0;
    *ok = !!PeekNamedPipe((HANDLE)(uintptr_t)handle, NULL, 0, NULL, &available, NULL);
    *count = available;
    return true;
#else
    return false;
#endif
}

bool ffpc_kbhit(uint64_t *ready)
{
#if HAVE_KBHIT
    *ready = !!kbhit();
    return true;
#else
    return false;
#endif
}

bool ffpc_getch(uint64_t *key)
{
#if HAVE_KBHIT
    *key = (int64_t)getch();
    return true;
#else
    return false;
#endif
}
