/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_PROTOCOLS_H
#define FFMPEG_VIVE_PROTOCOLS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_data_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_data_read(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_url_data_notice(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_url_data_borrow(uint64_t, uint64_t, uint64_t);
bool ff_vive_url_data_reserve(uint64_t, uint64_t);
bool ff_vive_url_data_decode(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_data_commit(uint64_t, uint64_t);
bool ff_vive_url_data_release(uint64_t);

bool vive_url_subfile_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_subfile_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_subfile_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_sub_open(uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_sub_close(uint64_t, uint64_t *);
bool ff_vive_url_sub_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_sub_read(uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_sub_position(uint64_t, uint64_t);
bool ff_vive_url_sub_end(uint64_t, uint64_t);
bool ff_vive_url_sub_log(uint64_t, uint64_t, uint64_t);

bool vive_url_fd_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_file_check(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_file_delete(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_file_io(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_file_move(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_url_file_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_file_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_file_access(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_file_bad_fd(uint64_t);
bool ff_vive_url_file_descriptor(uint64_t, uint64_t);
bool ff_vive_url_file_dup(uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_file_mode(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_url_file_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_file_packets(uint64_t, uint64_t, uint64_t);
bool ff_vive_url_file_rename(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_file_rmdir(uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_file_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_file_stat(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_url_file_streamed(uint64_t, uint64_t);
bool ff_vive_url_file_transfer(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_file_unlink(uint64_t, uint64_t, uint64_t *);
bool vive_url_file_directory(uint64_t, uint64_t, uint64_t *);
bool ff_vive_url_dir_allocate(uint64_t);
bool ff_vive_url_dir_next(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_url_dir_release(uint64_t);
bool ff_vive_url_dir_stat(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_url_dir_times(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_url_dir_name(uint64_t);

bool vive_url_concat_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_concat_entries(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_concat_token(const uint8_t *, size_t, uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_url_concat_close(uint64_t, uint64_t, uint64_t *);
bool vive_url_concat_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_concat_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_concat_error(uint64_t, uint64_t *);
bool ff_vive_concat_prefix(uint64_t);
bool ff_vive_concat_list_open(uint64_t, uint64_t, uint64_t *);
bool ff_vive_concat_list_read(uint64_t, uint64_t *);
bool ff_vive_concat_list_close(uint64_t);
bool ff_vive_concat_list_parse(uint64_t, uint64_t *);
bool ff_vive_concat_list_free(uint64_t);
bool ff_vive_concat_array(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_concat_name(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_concat_quoted(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_concat_name_free(uint64_t);
bool ff_vive_concat_open(uint64_t, uint64_t *);
bool ff_vive_concat_size(uint64_t, uint64_t *);
bool ff_vive_concat_discard(uint64_t);
bool ff_vive_concat_add(uint64_t, uint64_t, uint64_t);
bool ff_vive_concat_close(uint64_t, uint64_t, uint64_t *);
bool ff_vive_concat_free(uint64_t);
bool ff_vive_concat_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_concat_node_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_concat_node_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_concat_node_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_concat_current(uint64_t, uint64_t);

#endif
