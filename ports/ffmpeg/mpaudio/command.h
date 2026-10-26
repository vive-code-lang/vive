/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_COMMAND_H
#define VIVE_MPAUDIO_COMMAND_H
#include <stdbool.h>

bool mpa_command_requested(int argc, char **argv);
int mpa_command(int argc, char **argv);

#endif
