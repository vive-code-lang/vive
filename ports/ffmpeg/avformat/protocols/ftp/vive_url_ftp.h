/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_FTP_H
#define FFMPEG_VIVE_URL_FTP_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_url_ftp_code(const uint8_t *, size_t, uint64_t *);
bool vive_url_ftp_line(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_ftp_passive(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_url_ftp_directory_name(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_ftp_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ftp_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ftp_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_ftp_read_directory(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_ftp_reply(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_url_ftp_command(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_url_ftp_contains(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_url_ftp_size(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_url_ftp_login(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_ftp_close(uint64_t);
bool vive_url_ftp_open_directory(uint64_t, uint64_t *);
bool vive_url_ftp_change_path(uint64_t, uint64_t, uint64_t *);
bool vive_url_ftp_socket(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ftp_control_read(uint64_t ref, uint8_t *data, size_t size, uint64_t *status);
bool ff_vive_ftp_read_line(uint64_t ref, uint8_t *line, size_t size, uint64_t *status);
bool ff_vive_ftp_record_line(uint64_t ref, const uint8_t *line, size_t size, uint64_t include);
bool ff_vive_ftp_error(uint64_t ref, uint64_t kind, uint64_t *status);
bool ff_vive_ftp_await(uint64_t ref, const uint8_t *codes, size_t size,
                       uint64_t capture, uint64_t *status);
bool ff_vive_ftp_issue(uint64_t ref, const uint8_t *verb, size_t nverb, uint64_t operand,
                       uint64_t number, const uint8_t *codes, size_t ncodes, uint64_t capture,
                       uint64_t wide, uint64_t *formatted, uint64_t *status);
bool ff_vive_ftp_has_password(uint64_t ref, uint64_t *present);
bool ff_vive_ftp_response_has(uint64_t ref, const uint8_t *needle, size_t size, uint64_t *found);
bool ff_vive_ftp_features_clear(uint64_t ref);
bool ff_vive_ftp_features_save(uint64_t ref);
bool ff_vive_ftp_utf8(uint64_t ref);
bool ff_vive_ftp_feature(uint64_t ref, const uint8_t *needle, size_t size, uint64_t *found);
bool ff_vive_ftp_session_state(uint64_t ref, uint64_t state);
bool ff_vive_ftp_listing_method(uint64_t ref, uint64_t method);
bool ff_vive_ftp_set_size(uint64_t ref, uint64_t accepted, uint64_t *valid);
bool ff_vive_ftp_save_pwd(uint64_t ref, uint64_t *status);
bool ff_vive_ftp_passive_port(uint64_t ref, uint64_t extended, uint64_t accepted, uint64_t *valid);
bool ff_vive_ftp_init(uint64_t ref, uint64_t state, uint64_t method, uint64_t pos, uint64_t size);
bool ff_vive_ftp_prepare(uint64_t ref);
bool ff_vive_ftp_path(uint64_t ref);
bool ff_vive_ftp_socket_state(uint64_t ref, uint64_t data, uint64_t *connected, uint64_t *writing, uint64_t *pos);
bool ff_vive_ftp_socket_open(uint64_t ref, uint64_t data, uint64_t *status);
bool ff_vive_ftp_socket_close(uint64_t ref, uint64_t data);
bool ff_vive_ftp_session_notice(uint64_t ref, uint64_t kind);
bool ff_vive_ftp_set_streamed(uint64_t ref, uint64_t value);
bool ff_vive_ftp_state(uint64_t ref, uint64_t *state, uint64_t *connected);
bool ff_vive_ftp_position(uint64_t ref, uint64_t pos);
bool ff_vive_ftp_progress(uint64_t ref, uint64_t pos, uint64_t size);
bool ff_vive_ftp_transfer(uint64_t ref, uint64_t write, uint64_t *status);
bool ff_vive_ftp_end_error(uint64_t ref, uint64_t status);
bool ff_vive_ftp_message(uint64_t ref, uint64_t kind);
bool ff_vive_ftp_free_fields(uint64_t ref);
bool ff_vive_ftp_alloc_dir(uint64_t ref);
bool ff_vive_ftp_forward(uint64_t ref, uint64_t shutdown, uint64_t flags, uint64_t *status);
bool ff_vive_ftp_entry_name(uint64_t ref, const uint8_t *text, size_t size);
bool ff_vive_ftp_entry_date(uint64_t ref, const uint8_t *text, size_t size);
bool ff_vive_ftp_entry_field(uint64_t ref, uint64_t field, uint64_t value);
bool ff_vive_ftp_entry_new(uint64_t ref, uint64_t utf8);
bool ff_vive_ftp_entry_drop(uint64_t ref);
bool ff_vive_ftp_entry_end(uint64_t ref);
bool ff_vive_ftp_dir_read(uint64_t ref, uint8_t *data, size_t size, uint64_t *status);
#endif
