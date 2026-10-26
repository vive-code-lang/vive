/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_RECODE_HOST_H
#define VIVE_FFMPEG_RECODE_HOST_H

#include <stdbool.h>
#include <stdint.h>

int vr_run_command(const char *input, const char *output, bool overwrite, bool xerror,
                   int threads, uint64_t limit);
#endif
