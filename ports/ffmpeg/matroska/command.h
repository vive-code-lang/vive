#ifndef VIVE_MATROSKA_COMMAND_H
#define VIVE_MATROSKA_COMMAND_H
#include <stdbool.h>

bool vive_matroska_copy_requested(int argc, char **argv);
int vive_matroska_copy_command(int argc, char **argv);
#endif
