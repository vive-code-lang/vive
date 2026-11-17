/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_MMS_H
#define FFMPEG_VIVE_MMS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_url_mms_guid(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_url_mms_copy(const uint8_t *, size_t, uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_mms_index(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mms_stream(uint64_t, uint64_t, uint64_t);
bool ff_vive_mms_header_notice(uint64_t, uint64_t, uint64_t);
bool vive_url_mmsh_headers(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_url_mmsh_open(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_url_mmsh_read(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_url_mmsh_time(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_mmsh_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mmsh_wire(uint64_t ref, uint8_t *dst, size_t size, uint64_t *actual);
bool ff_vive_mmsh_state(uint64_t ref, uint64_t *parsed, uint64_t *len, uint64_t *present,
                        uint64_t *offset, uint64_t *packet, uint64_t *remaining, uint64_t *streams);
bool ff_vive_mmsh_sequence(uint64_t ref,uint64_t seq);
bool ff_vive_mmsh_new_header(uint64_t ref, uint64_t size);
bool ff_vive_mmsh_header_bytes(uint64_t ref,uint64_t size,uint64_t *actual);
bool ff_vive_mmsh_length(uint64_t ref,uint64_t size);
bool ff_vive_mmsh_parse(uint64_t ref,uint64_t *status);
bool ff_vive_mmsh_mark(uint64_t ref,uint64_t parsed);
bool ff_vive_mmsh_packet(uint64_t ref,uint64_t size);
bool ff_vive_mmsh_copy(uint64_t ref,uint64_t header,uint64_t *result);
bool ff_vive_mmsh_stream(uint64_t ref,uint64_t i,uint64_t *id);
bool ff_vive_mmsh_log(uint64_t ref,uint64_t event,uint64_t a,uint64_t b);
bool ff_vive_mmsh_error(uint64_t ref,uint64_t kind,uint64_t *code);
bool ff_vive_mmsh_init(uint64_t ref,uint64_t *port);
bool ff_vive_mmsh_target(uint64_t ref,uint64_t port);
bool ff_vive_mmsh_alloc(uint64_t ref,uint64_t *status);
bool ff_vive_mmsh_headers(uint64_t ref,uint64_t port,uint64_t seq,uint64_t play,uint64_t timestamp);
bool ff_vive_mmsh_whitelist(uint64_t ref);
bool ff_vive_mmsh_connect(uint64_t ref,uint64_t *ret);
bool ff_vive_mmsh_disconnect(uint64_t ref);
bool ff_vive_mmsh_close(uint64_t ref);
bool ff_vive_mmsh_trial(uint64_t ref);
bool ff_vive_mmsh_reopen(uint64_t ref,uint64_t timestamp,uint64_t *status);
bool ff_vive_mmsh_finish_trial(uint64_t ref,uint64_t commit);
bool vive_url_mmst_send(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_mmst_open(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_url_mmst_read(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_url_mmst_close(uint64_t);
bool ff_vive_mmst_stream(uint64_t ref,uint64_t i,uint64_t *id);
bool ff_vive_mmst_send_wire(uint64_t ref,const uint8_t *data,size_t size,uint64_t *n);
bool ff_vive_mmst_utf_error(uint64_t ref);
bool ff_vive_mmst_send_error(uint64_t ref,uint64_t wanted,uint64_t got);
bool ff_vive_mmst_read_wire(uint64_t ref,uint8_t *dst,size_t size,uint64_t *got);
bool ff_vive_mmst_issue(uint64_t ref,uint64_t command,uint64_t *status);
bool ff_vive_mmst_ids(uint64_t ref,uint64_t *header,uint64_t *media,uint64_t *parsed,uint64_t *packet);
bool ff_vive_mmst_state(uint64_t ref,uint64_t *streams,uint64_t *offset,uint64_t *size,
                        uint64_t *remaining,uint64_t *connected);
bool ff_vive_mmst_publish(uint64_t ref,uint64_t n);
bool ff_vive_mmst_seq(uint64_t ref,uint64_t seq);
bool ff_vive_mmst_flags(uint64_t ref,uint64_t f);
bool ff_vive_mmst_get_flags(uint64_t ref,uint64_t *f);
bool ff_vive_mmst_header_id(uint64_t ref,uint64_t id);
bool ff_vive_mmst_collect(uint64_t ref,const uint8_t *src,size_t size,uint64_t *status);
bool ff_vive_mmst_notice(uint64_t ref,uint64_t event,uint64_t a,uint64_t b);
bool ff_vive_mmst_error(uint64_t ref,uint64_t kind,uint64_t *status);
bool ff_vive_mmst_copy(uint64_t ref,uint64_t header,uint64_t *got);
bool ff_vive_mmst_connect(uint64_t ref,uint64_t port,uint64_t *status);
bool ff_vive_mmst_initialize(uint64_t ref,uint64_t media,uint64_t header);
bool ff_vive_mmst_parse(uint64_t ref,uint64_t *status);
bool ff_vive_mmst_mark(uint64_t ref);
bool ff_vive_mmst_free(uint64_t ref);
#endif
