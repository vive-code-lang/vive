/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "../media.h"
#include "host.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>

bool transcode_requested(int argc, char **argv) {
    bool input = false;
    for (int i = 1; i + 1 < argc; ++i) {
        if (!strcmp(argv[i], "-i")) {
            input = true;
            ++i;
        } else if (!strcmp(argv[i], "-f")) {
            return input && !strcmp(argv[i+1], "rawvideo");
        }
    }
    return false;
}

static int usage(void) {
    fputs("usage: vive-ffmpeg [-y] -i INPUT [-map 0:v:0] -pix_fmt rgb24|yuv420p "
#ifdef VIVE_WITH_HFLIP
          "[-vf hflip] "
#endif
          "[-frames:v COUNT] -f rawvideo OUTPUT\n", stderr);
    return 2;
}

int transcode_command(int argc, char **argv) {
    const char *input = NULL, *output = NULL, *format = NULL, *pixel = NULL;
    uint64_t limit = UINT64_MAX;
    bool overwrite = false;
#ifdef VIVE_WITH_HFLIP
    bool hflip = false;
#endif
    for (int i = 1; i < argc; ++i) {
        const char *arg = argv[i];
        if (!strcmp(arg, "-y")) {
            overwrite = true;
        } else if (!strcmp(arg, "-i") && !input && i + 1 < argc) {
            input = argv[++i];
        } else if (!strcmp(arg, "-map") && i + 1 < argc && !strcmp(argv[i+1], "0:v:0")) {
            ++i;
        } else if (!strcmp(arg, "-pix_fmt") && i + 1 < argc) {
            pixel = argv[++i];
#ifdef VIVE_WITH_HFLIP
        } else if (!strcmp(arg, "-vf") && !hflip && i + 1 < argc && !strcmp(argv[i+1], "hflip")) {
            hflip = true;
            ++i;
#endif
        } else if (!strcmp(arg, "-f") && i + 1 < argc) {
            format = argv[++i];
        } else if (!strcmp(arg, "-frames:v") && i + 1 < argc) {
            const char *value = argv[++i];
            char *end;
            if (*value < '0' || *value > '9') return usage();
            errno = 0;
            limit = strtoull(value, &end, 10);
            if (errno || *end) return usage();
        } else if ((!strcmp(arg, "-v") || !strcmp(arg, "-loglevel")) && i+1 < argc && !strcmp(argv[i+1], "error")) {
            ++i;
        } else if (!strcmp(arg, "-threads") && i+1 < argc && !strcmp(argv[i+1], "1")) {
            ++i;
        } else if (input && !output && (arg[0] != '-' || !strcmp(arg, "-"))) {
            output = arg;
        } else {
            return usage();
        }
    }
    if (!input || !output || !format || strcmp(format, "rawvideo") || !pixel) return usage();
    uint64_t pixfmt;
    if (!strcmp(pixel, "rgb24")) pixfmt = 0;
    else if (!strcmp(pixel, "yuv420p")) pixfmt = 1;
    else return usage();
#ifdef VIVE_WITH_HFLIP
    if (hflip) return vt_run_hflip_command(input, output, overwrite, pixfmt, limit);
#endif
    return vt_run_command(input, output, overwrite, pixfmt, limit);
}
