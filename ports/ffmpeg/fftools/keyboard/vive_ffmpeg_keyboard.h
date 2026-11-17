/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_KEYBOARD_H
#define VIVE_FFMPEG_KEYBOARD_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffmpeg_keyboard(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1);

bool ffkey_byte(uint64_t, uint64_t, uint64_t);
bool ffkey_end(uint64_t, uint64_t);
bool ffkey_graph(uint64_t, uint64_t *);
bool ffkey_log(uint64_t);
bool ffkey_message(uint64_t);
bool ffkey_output(uint64_t, uint64_t *, uint64_t *);
bool ffkey_parse(uint64_t, uint64_t *);
bool ffkey_parsed(uint64_t, uint64_t, uint64_t);
bool ffkey_read(uint64_t *);
bool ffkey_send(uint64_t, uint64_t, uint64_t);
bool ffkey_start(uint64_t);

#endif
