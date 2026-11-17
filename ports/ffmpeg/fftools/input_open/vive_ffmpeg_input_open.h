/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_INPUT_OPEN_H
#define VIVE_FFMPEG_INPUT_OPEN_H
#include <stdbool.h>
#include <stdint.h>
bool ffio_add_group(uint64_t, uint64_t, uint64_t *);
bool ffio_add_stream(uint64_t, uint64_t, uint64_t *);
bool ffio_allocate(uint64_t, uint64_t *);
bool ffio_check_options(uint64_t, uint64_t *);
bool ffio_clock(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffio_codec(uint64_t, uint64_t, uint64_t *);
bool ffio_context(uint64_t, uint64_t *);
bool ffio_counts(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffio_decoder(uint64_t, uint64_t, uint64_t *);
bool ffio_default_catchup(uint64_t, uint64_t *);
bool ffio_delayed(uint64_t, uint64_t, uint64_t *);
bool ffio_dump(uint64_t);
bool ffio_dump_attachment(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffio_format(uint64_t, uint64_t *);
bool ffio_free_context(uint64_t);
bool ffio_free_info(uint64_t, uint64_t);
bool ffio_free_infos(uint64_t);
bool ffio_free_used(uint64_t);
bool ffio_info(uint64_t, uint64_t *);
bool ffio_info_options(uint64_t, uint64_t *);
bool ffio_install(uint64_t, uint64_t, uint64_t, uint64_t);
bool ffio_match(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffio_message(uint64_t, uint64_t, uint64_t);
bool ffio_open(uint64_t, uint64_t *);
bool ffio_option(uint64_t, uint64_t);
bool ffio_rate(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffio_rates(uint64_t, uint64_t, uint64_t, uint64_t);
bool ffio_register(uint64_t, uint64_t *);
bool ffio_seek(uint64_t, uint64_t, uint64_t *);
bool ffio_times(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffio_used(uint64_t, uint64_t *);
bool ffio_wants_info(uint64_t, uint64_t *);
bool vive_ffmpeg_input_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
#endif
