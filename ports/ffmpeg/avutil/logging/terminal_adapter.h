/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if defined(_WIN32) && HAVE_SETCONSOLETEXTATTRIBUTE && HAVE_GETSTDHANDLE
#define VLOG_WINDOWS_CONSOLE 1
#include <windows.h>
static HANDLE vlog_console;
static WORD vlog_original, vlog_background;
#else
#define VLOG_WINDOWS_CONSOLE 0
#endif
static int vlog_color = -1;

bool ff_vlt_tty(uint64_t *yes)
{
#if HAVE_ISATTY
    *yes = !!isatty(2);
#else
    *yes = 0;
#endif
    return true;
}
bool ff_vlt_state(uint64_t *mode,uint64_t *windows,uint64_t *console)
{
    if (vlog_color < 0) {
        const char *term = getenv("TERM");
#if VLOG_WINDOWS_CONSOLE
        DWORD flags;
        CONSOLE_SCREEN_BUFFER_INFO info;
        vlog_console = GetStdHandle(STD_ERROR_HANDLE);
        if (vlog_console != INVALID_HANDLE_VALUE && !GetConsoleMode(vlog_console, &flags))
            vlog_console = INVALID_HANDLE_VALUE;
        if (vlog_console != INVALID_HANDLE_VALUE) {
            GetConsoleScreenBufferInfo(vlog_console, &info);
            vlog_original = info.wAttributes;
            vlog_background = vlog_original & 0xf0;
        }
        int native = vlog_console != INVALID_HANDLE_VALUE;
#else
        int native = 0;
#endif
        uint64_t selected;
        if (!vive_avlog_terminal((const uint8_t *)term, term ? strlen(term) : 0, term != NULL,
                                getenv("AV_LOG_FORCE_NOCOLOR") != NULL, getenv("AV_LOG_FORCE_COLOR") != NULL,
                                getenv("AV_LOG_FORCE_256COLOR") != NULL, VLOG_WINDOWS_CONSOLE, native, &selected))
            return false;
        vlog_color = selected;
    }
    *mode = vlog_color;
    *windows = VLOG_WINDOWS_CONSOLE;
#if VLOG_WINDOWS_CONSOLE
    *console = vlog_console != INVALID_HANDLE_VALUE;
#else
    *console = 0;
#endif
    return true;
}
bool ff_vlt_write(const uint8_t *prefix,size_t p,const uint8_t *text,size_t n)
{
    if (p) fprintf(stderr,"%.*s%.*s\033[0m",(int)p,(const char *)prefix,(int)n,(const char *)text);
    else fwrite(text,1,n,stderr);
    return true;
}
bool ff_vlt_attr(uint64_t restore,uint64_t value)
{
#if VLOG_WINDOWS_CONSOLE
    SetConsoleTextAttribute(vlog_console, restore ? vlog_original : vlog_background | value);
#endif
    return true;
}
bool ff_vlt_wide(const uint8_t *units,size_t bytes)
{
#if VLOG_WINDOWS_CONSOLE
    DWORD written;
    WriteConsoleW(vlog_console, units, bytes / 2, &written, NULL);
#endif
    return true;
}
static void log_output_part(unsigned level,unsigned tint,char *text)
{
#if VLOG_WINDOWS_CONSOLE
    uint16_t storage[LINE_SZ];
#else
    uint8_t storage[40];
#endif
    av_assert0(vive_avlog_present((uint8_t *)text,strlen(text),(uint8_t *)storage,sizeof(storage),level,tint));
}
