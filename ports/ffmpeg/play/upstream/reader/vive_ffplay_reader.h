/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_READER_H
#define VIVE_FFPLAY_READER_H
#include <stdbool.h>
#include <stdint.h>
bool vive_play_reader_run(uint64_t job, uint64_t eof_error);
bool vive_play_reader_seek_bounds(uint64_t target, uint64_t relative, uint64_t *low, uint64_t *high);
#endif
