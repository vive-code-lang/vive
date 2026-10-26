/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_REMUX_HOST_H
#define VIVE_FFMPEG_REMUX_HOST_H

#include <stdbool.h>
#include <stdint.h>

bool remux_requested(int argc, char **argv);
int remux_command(int argc, char **argv);
int vm_run_command(const char *input, const char *output, bool overwrite, uint64_t audio_mode, bool copyinkf);

#endif
