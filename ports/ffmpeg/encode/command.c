/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "encode.h"
#ifdef VIVE_WITH_RECODE
#include "../recode/host.h"
#endif

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool encode_requested(int argc, char **argv)
{
    /* This profile requests the encoder explicitly. The Y4M rawvideo
       command and Matroska stream copy continue using their own selectors. */
    for (int i = 1; i + 1 < argc; ++i)
        if ((!strcmp(argv[i], "-c:v") || !strcmp(argv[i], "-vcodec")) && !strcmp(argv[i+1], "mpeg4"))
            return true;
    return false;
}

static int usage(void)
{
    fputs("usage: vive-ffmpeg [-y] [-xerror] -f yuv4mpegpipe -i INPUT [-an] -c:v mpeg4 "
          "-bf 2 -g 12 -q:v 3 [-threads:v 1] [-frames:v N] -f matroska OUTPUT\n", stderr);
#ifdef VIVE_WITH_RECODE
    fputs("       vive-ffmpeg [-y] [-xerror] -f matroska -i INPUT [-map 0:v:0] [-an] -c:v mpeg4 "
#ifdef VIVE_PARALLEL_RECODE
          "[-vf hflip] "
#endif
          "-bf 2 -g 12 -q:v 3 [-threads:v 1] [-frames:v N] -f matroska OUTPUT\n", stderr);
#endif
#ifdef VIVE_PARALLEL_RECODE
    fputs("       vive-ffmpeg -f matroska -i INPUT -map 0:v:0 -map 0:a:0 -c:v mpeg4 "
          "-bf 2 -g 12 -q:v 3 -c:a copy -f matroska OUTPUT\n", stderr);
#endif
    return 2;
}

int encode_command(int argc, char **argv)
{
    const char *input = NULL, *output = NULL;
    bool overwrite = false, xerror = false, y4m = false, mkv = false, encoder = false, bf = false, gop = false, q = false;
#ifdef VIVE_WITH_RECODE
    bool recode = false, hflip = false;
#endif
#ifdef VIVE_PARALLEL_RECODE
    bool video_map = false, audio_map = false, audio_copy = false, no_audio = false;
#endif
    uint64_t limit = UINT64_MAX;
    int threads = 0;
    for (int i = 1; i < argc; ++i) {
        const char *a = argv[i];
        if (!strcmp(a, "-y")) overwrite = true;
        else if (!strcmp(a, "-xerror")) xerror = true;
        else if (!strcmp(a, "-nostdin") || !strcmp(a, "-hide_banner")) continue;
        else if (!strcmp(a, "-an")) {
#ifdef VIVE_PARALLEL_RECODE
            no_audio = true;
#endif
        }
        else if ((!strcmp(a, "-v") || !strcmp(a, "-loglevel")) &&
                 i + 1 < argc && !strcmp(argv[i+1], "error")) ++i;
        else if (!strcmp(a, "-f") && !input && i+1 < argc && !strcmp(argv[i+1],"yuv4mpegpipe")) {
            y4m = true; ++i;
#ifdef VIVE_WITH_RECODE
        } else if (!strcmp(a,"-f") && !input && i+1 < argc && !strcmp(argv[i+1],"matroska")) {
            recode = true; ++i;
        } else if (!strcmp(a,"-map") && recode && input && i+1 < argc && !strcmp(argv[i+1],"0:v:0")) {
            ++i;
#ifdef VIVE_PARALLEL_RECODE
            video_map = true;
        } else if (!strcmp(a,"-map") && video_map && !audio_map && i+1 < argc && !strcmp(argv[i+1],"0:a:0")) {
            audio_map = true; ++i;
        } else if (!strcmp(a,"-c:a") && recode && input && i+1 < argc && !strcmp(argv[i+1],"copy")) {
            audio_copy = true; ++i;
        } else if (!strcmp(a,"-vf") && recode && input && !hflip && i+1 < argc && !strcmp(argv[i+1],"hflip")) {
            hflip = true; ++i;
#endif
#endif
        } else if (!strcmp(a, "-i") && !input && i+1 < argc) input = argv[++i];
        else if ((!strcmp(a, "-c:v") || !strcmp(a, "-vcodec")) && input && i+1 < argc && !strcmp(argv[i+1],"mpeg4")) {
            encoder = true; ++i;
        } else if (!strcmp(a,"-bf") && input && i+1 < argc && !strcmp(argv[i+1],"2")) {
            bf = true; ++i;
        } else if (!strcmp(a,"-g") && input && i+1 < argc && !strcmp(argv[i+1],"12")) {
            gop = true; ++i;
        } else if (!strcmp(a,"-q:v") && input && i+1 < argc && !strcmp(argv[i+1],"3")) {
            q = true; ++i;
        } else if ((!strcmp(a,"-threads:v") || !strcmp(a,"-threads")) && i+1 < argc && !strcmp(argv[i+1],"1")) {
            if (input) threads = 1;
            ++i;
        } else if (!strcmp(a,"-frames:v") && input && i+1 < argc) {
            const char *n = argv[++i]; char *end;
            if (*n < '0' || *n > '9') return usage();
            errno = 0;
            limit = strtoull(n,&end,10);
            if (errno || *end) return usage();
        } else if (!strcmp(a,"-f") && input && i+1 < argc && !strcmp(argv[i+1],"matroska")) {
            mkv = true; ++i;
        } else if (input && !output && (a[0] != '-' || !strcmp(a,"-"))) output = a;
        else return usage();
    }
    if (!input || !output || !mkv || !encoder || !bf || !gop || !q) return usage();
#ifdef VIVE_WITH_RECODE
    if (recode && !y4m) {
        bool audio = false;
#ifdef VIVE_PARALLEL_RECODE
        if (audio_map != audio_copy || (audio_map && (no_audio || hflip || limit != UINT64_MAX))) return usage();
        audio = audio_map;
#endif
        return vr_run_command(input,output,overwrite,xerror,1,limit,hflip,audio);
    }
    if (recode) return usage();
#endif
    if (!y4m) return usage();
    return ve_run_command(input,output,overwrite,xerror,threads,limit);
}
