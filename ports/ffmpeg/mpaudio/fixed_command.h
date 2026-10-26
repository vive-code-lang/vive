/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_FIXED_COMMAND_H
#define VIVE_MPAUDIO_FIXED_COMMAND_H
#include <stdbool.h>

bool mpa_fixed_command_requested(int argc, char **argv);
int mpa_fixed_command(int argc, char **argv);

#endif
