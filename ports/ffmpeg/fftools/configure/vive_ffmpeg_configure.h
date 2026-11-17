/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CONFIGURE_H
#define VIVE_FFMPEG_CONFIGURE_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffmpeg_configure(uint64_t, uint64_t, uint64_t *);
bool ffc_split(uint64_t, uint64_t *);
bool ffc_globals(uint64_t, uint64_t *);
bool ffc_terminal(void);
bool ffc_graph_count(uint64_t, uint64_t *);
bool ffc_graph_create(uint64_t, uint64_t, uint64_t *);
bool ffc_group_count(uint64_t, uint64_t, uint64_t *);
bool ffc_begin_group(uint64_t, uint64_t, uint64_t);
bool ffc_parse_group(uint64_t, uint64_t *);
bool ffc_open_group(uint64_t, uint64_t, uint64_t *);
bool ffc_free_group(uint64_t);
bool ffc_group_message(uint64_t, uint64_t, uint64_t);
bool ffc_bind(uint64_t *);
bool ffc_start_times(void);
bool ffc_sync(uint64_t *);
bool ffc_free_graph(uint64_t, uint64_t);
bool ffc_free_context(uint64_t);
bool ffc_error_message(uint64_t, uint64_t);
#endif
