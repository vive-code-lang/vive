/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ffpc_console_log(uint64_t event, uint64_t unknown)
{
    if (unknown) av_log(NULL, AV_LOG_ERROR, "Received unknown windows signal %ld\n", (long)event);
    else         av_log(NULL, AV_LOG_DEBUG, "\nReceived windows signal %ld\n", (long)event);
    return true;
}

bool ffpc_deliver(uint64_t terminate)
{
    sigterm_handler(terminate ? SIGTERM : SIGINT);
    return true;
}

bool ffpc_exited(uint64_t *done)
{
    *done = ffmpeg_exited;
    return true;
}

bool ffpc_yield(void)
{
#if HAVE_SETCONSOLECTRLHANDLER
    Sleep(0);
    return true;
#else
    return false;
#endif
}
