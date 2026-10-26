/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_OGG_COMMAND_H
#define VIVE_OGG_COMMAND_H
#include <stdbool.h>

bool vive_ogg_requested(int argc, char **argv);
int vive_ogg_command(int argc, char **argv);
#endif
