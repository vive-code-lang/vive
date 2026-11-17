/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_CLIENT_HOST_H
#define FFMPEG_VIVE_URL_CLIENT_HOST_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
bool ff_vive_ctx_client_accept(uint64_t, uint64_t *);
bool ff_vive_ctx_client_alloc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_client_alloc_handle(uint64_t);
bool ff_vive_ctx_client_avio(uint64_t, uint64_t);
bool ff_vive_ctx_client_buffer(uint64_t, uint64_t);
bool ff_vive_ctx_client_close_buffered(uint64_t, uint64_t *);
bool ff_vive_ctx_client_close_lower(uint64_t, uint64_t);
bool ff_vive_ctx_client_close_owner(uint64_t, uint64_t *);
bool ff_vive_ctx_client_connected(uint64_t);
bool ff_vive_ctx_client_copy_policy(uint64_t, uint64_t);
bool ff_vive_ctx_client_dir_alloc(uint64_t);
bool ff_vive_ctx_client_dir_commit(uint64_t);
bool ff_vive_ctx_client_dir_release(uint64_t);
bool ff_vive_ctx_client_discard(uint64_t);
bool ff_vive_ctx_client_drop_buffer(uint64_t);
bool ff_vive_ctx_client_file_op(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_client_free_entry(uint64_t);
bool ff_vive_ctx_client_handshake(uint64_t, uint64_t *);
bool ff_vive_ctx_client_open_lower(uint64_t, uint64_t *);
bool ff_vive_ctx_client_path_caps(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ctx_client_path_op(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ctx_client_ready(uint64_t, uint64_t);
bool ff_vive_ctx_client_save_handle(uint64_t, uint64_t);
bool ff_vive_ctx_client_wrap(uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_url_client_accept(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_client_close(uint64_t, uint64_t, uint64_t *);
bool vive_url_client_dir_close(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_client_dir_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_client_dir_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_client_fdopen(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_client_file(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_client_handshake(uint64_t, uint64_t, uint64_t *);
bool vive_url_client_open(uint64_t, uint64_t *);
bool vive_url_client_path(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
