/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_COMMAND_ARGS_H
#define VIVE_MPAUDIO_COMMAND_ARGS_H
#include <stdbool.h>
#include "formats.h"

enum MpaLog { MPA_QUIET, MPA_ERROR, MPA_INFO };
struct MpaCommandArgs {
    const char *input, *output; /* Normalized local paths or "-". */
    enum MpaDecoder decoder;
    enum MpaOutput format;
    enum MpaLog log;
    bool overwrite;
};

bool mpa_input_requested(int argc, char **argv);
bool mpa_command_args(int argc, char **argv, struct MpaCommandArgs *opts);

#endif
