/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "host.h"

#include <stdio.h>
#include <string.h>

bool remux_requested(int argc, char **argv)
{
    bool input = false;
    for (int i = 1; i + 1 < argc; ++i) {
        if (!strcmp(argv[i], "-i")) {
            input = true;
            ++i;
        } else if (!strcmp(argv[i], "-f")) {
            if (input && !strcmp(argv[i+1], "matroska")) return true;
            ++i;
        }
    }
    return false;
}

static int usage(void)
{
    fputs("usage: vive-ffmpeg [-y] -copyts -i INPUT -map 0:v:0 "
          "[-map 0:a:0|0:a:0?] [-copyinkf] -c copy -f matroska OUTPUT\n", stderr);
    return 2;
}

int remux_command(int argc, char **argv)
{
    const char *input = NULL, *output = NULL;
    bool overwrite = false, keep_time = false, video = false, copy = false, matroska = false, copyinkf = false;
    uint64_t audio_mode = 0;
    for (int i = 1; i < argc; ++i) {
        const char *arg = argv[i];
        if (!strcmp(arg, "-y")) overwrite = true;
        else if (!strcmp(arg, "-copyts")) keep_time = true;
        else if (!strcmp(arg, "-copyinkf") && input) copyinkf = true;
        else if (!strcmp(arg, "-hide_banner") || !strcmp(arg, "-nostdin")) continue;
        else if ((!strcmp(arg, "-v") || !strcmp(arg, "-loglevel")) &&
                 i + 1 < argc && !strcmp(argv[i+1], "error")) ++i;
        else if (!strcmp(arg, "-i") && !input && i + 1 < argc) input = argv[++i];
        else if (!strcmp(arg, "-map") && input && i + 1 < argc) {
            const char *map = argv[++i];
            if (!video && !strcmp(map, "0:v:0")) video = true;
            else if (video && !audio_mode && !strcmp(map, "0:a:0?")) audio_mode = 1;
            else if (video && !audio_mode && !strcmp(map, "0:a:0")) audio_mode = 2;
            else return usage();
        } else if (!strcmp(arg, "-c") && input && i + 1 < argc && !strcmp(argv[i+1], "copy")) {
            copy = true;
            ++i;
        } else if (!strcmp(arg, "-f") && input && i + 1 < argc && !strcmp(argv[i+1], "matroska")) {
            matroska = true;
            ++i;
        } else if (input && !output && (arg[0] != '-' || !strcmp(arg, "-"))) output = arg;
        else return usage();
    }
    if (!input || !output || !keep_time || !video || !copy || !matroska) return usage();
    return vm_run_command(input, output, overwrite, audio_mode, copyinkf);
}
