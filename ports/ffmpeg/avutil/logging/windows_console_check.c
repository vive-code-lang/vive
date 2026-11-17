/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <windows.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/log.h"

static void output(HANDLE file, const void *data, DWORD size)
{
    DWORD written;
    if (!WriteFile(file, data, size, &written, NULL) || written != size) abort();
}

int main(int argc, char **argv)
{
    HANDLE transcript;
    if (argc > 1) {
        transcript = CreateFileA(argv[1], GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
        if (transcript == INVALID_HANDLE_VALUE) return 1;
    } else {
        HANDLE self = GetCurrentProcess();
        if (!DuplicateHandle(self, GetStdHandle(STD_OUTPUT_HANDLE), self, &transcript,
                             0, FALSE, DUPLICATE_SAME_ACCESS)) return 1;
    }

    HANDLE screen = CreateConsoleScreenBuffer(GENERIC_READ | GENERIC_WRITE,
                        FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, CONSOLE_TEXTMODE_BUFFER, NULL);
    if (screen == INVALID_HANDLE_VALUE) {
        DWORD create_error = GetLastError();
        FreeConsole();
        if (!AllocConsole()) {
            fprintf(stderr, "CreateConsoleScreenBuffer %lu, AllocConsole %lu\n",
                    (unsigned long)create_error, (unsigned long)GetLastError());
            return 2;
        }
        screen = CreateConsoleScreenBuffer(GENERIC_READ | GENERIC_WRITE,
                    FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, CONSOLE_TEXTMODE_BUFFER, NULL);
        if (screen == INVALID_HANDLE_VALUE) {
            fprintf(stderr, "new console buffer %lu\n", (unsigned long)GetLastError());
            return 3;
        }
    }
    const WORD initial = BACKGROUND_BLUE | FOREGROUND_GREEN | FOREGROUND_INTENSITY;
    CONSOLE_SCREEN_BUFFER_INFO info;
    if (!GetConsoleScreenBufferInfo(screen, &info)) return 4;
    COORD size = { info.dwSize.X > 100 ? info.dwSize.X : 100,
                   info.dwSize.Y > 64 ? info.dwSize.Y : 64 };
    COORD start = { 0, 0 };
    if (!SetConsoleScreenBufferSize(screen, size) ||
        !SetConsoleCursorPosition(screen,start) || !SetConsoleTextAttribute(screen, initial) ||
        !SetConsoleMode(screen, ENABLE_PROCESSED_OUTPUT | ENABLE_WRAP_AT_EOL_OUTPUT) ||
        !SetStdHandle(STD_ERROR_HANDLE, screen)) return 5;

    av_log_set_level(AV_LOG_TRACE);
    av_log_set_flags(0);
    av_log(NULL, AV_LOG_WARNING, "W%c", 1);
    av_log(NULL, AV_LOG_INFO | AV_LOG_C(33), "I");
    char text[2300];
    memset(text,'x',sizeof(text));
    /* The pair straddles the 1023-unit input boundary. The suffix also
       contains an invalid continuation, an overlong sequence and a BMP glyph. */
    memcpy(text+1022,"\xf0\x9f\x98\x83",4);
    memcpy(text+2041,"\xe2Z\xc0\xaf\xe2\x98\x83",7);
    text[sizeof(text)-1]=0;
    av_log(NULL, AV_LOG_ERROR, "%s", text);

    if (!GetConsoleScreenBufferInfo(screen, &info) || info.wAttributes != initial) return 6;
    DWORD count = (DWORD)info.dwCursorPosition.Y * info.dwSize.X + info.dwCursorPosition.X;
    if (count < 2000 || count > 2400) return 7;
    WCHAR characters[2400];
    WORD attributes[2400];
    DWORD read;
    if (!ReadConsoleOutputCharacterW(screen,characters,count,start,&read) || read!=count ||
        !ReadConsoleOutputAttribute(screen,attributes,count,start,&read) || read!=count) return 8;
    WORD warning = getenv("AV_LOG_FORCE_NOCOLOR") ? initial : (initial & 0xf0) | 14;
    if (characters[0]!='W' || characters[1]!='?' || characters[2]!='I' ||
        attributes[0]!=warning || attributes[1]!=warning || attributes[2]!=initial) return 9;
    output(transcript,&count,sizeof(count));
    output(transcript,characters,count*sizeof(*characters));
    output(transcript,attributes,count*sizeof(*attributes));
    CloseHandle(screen);
    CloseHandle(transcript);
    return 0;
}
