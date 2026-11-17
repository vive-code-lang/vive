/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_PROTOCOL_OUTPUTS_H
#define FFMPEG_VIVE_PROTOCOL_OUTPUTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_md5_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_md5_write(uint64_t, uint64_t, uint64_t *);
bool vive_url_md5_close(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        uint8_t *, size_t, uint64_t *);
bool ff_vive_url_md5_alloc(uint64_t);
bool ff_vive_url_md5_start(uint64_t);
bool ff_vive_url_md5_update(uint64_t);
bool ff_vive_url_md5_release(uint64_t);
bool ff_vive_url_md5_open(uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_md5_write(uint64_t, uint64_t *);
bool ff_vive_url_md5_close(uint64_t);
bool ff_vive_url_md5_stdout(uint64_t, uint64_t *);

bool vive_url_tee_options(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_url_tee_token(const uint8_t *, size_t, uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_url_tee_open(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_url_tee_process(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tee_key_value(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tee_store_option(uint64_t, uint64_t *);
bool ff_vive_tee_bad_option(uint64_t, uint64_t);
bool ff_vive_tee_clear_options(uint64_t);
bool ff_vive_tee_token(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tee_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tee_parse(uint64_t, uint64_t *);
bool ff_vive_tee_open_child(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tee_release_name(uint64_t);
bool ff_vive_tee_release_options(uint64_t);
bool ff_vive_tee_write_child(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tee_close_child(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tee_free_children(uint64_t);
bool ff_vive_tee_child_info(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tee_finish_open(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
