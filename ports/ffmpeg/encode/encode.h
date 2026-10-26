/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_ENCODE_H
#define VIVE_FFMPEG_ENCODE_H

#include <stdbool.h>
#include <stdint.h>

bool encode_requested(int argc, char **argv);
int encode_command(int argc, char **argv);
int ve_run_command(const char *input, const char *output, bool overwrite, bool xerror, int threads, uint64_t limit);

#endif
