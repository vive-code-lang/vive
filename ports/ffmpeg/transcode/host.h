/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_TRANSCODE_HOST_H
#define VIVE_FFMPEG_TRANSCODE_HOST_H

#include <stdbool.h>
#include <stdint.h>

/* pixfmt: 0 = RGB24, 1 = YUV420P. UINT64_MAX requests all frames. */
int vt_run_command(const char *input, const char *output, bool overwrite,
                   uint64_t pixfmt, uint64_t limit);
#ifdef VIVE_WITH_HFLIP
int vt_run_hflip_command(const char *input, const char *output, bool overwrite,
                         uint64_t pixfmt, uint64_t limit);
#endif
#ifdef VIVE_WITH_QOI_PIPE
int vt_run_qoi_command(const char *input, const char *output, bool overwrite,
                       uint64_t limit, bool hflip);
#endif

#endif
