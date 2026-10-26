/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_APNG_COMMAND_H
#define VIVE_APNG_COMMAND_H
#include <stdbool.h>

bool apng_command_requested(int argc, char **argv);
int apng_command(int argc, char **argv);
#endif
