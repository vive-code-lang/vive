/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ID3_EXTRA_H
#define VIVE_ID3_EXTRA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_id3_extra_kind(const uint8_t *tag, size_t len, uint64_t wide, uint64_t *kind);
bool vive_id3_extra_mime(const uint8_t *mime, size_t len, uint64_t *index);
bool vive_id3_extra_trim(uint8_t *text, size_t len);
bool vive_id3_extra_release(uint64_t payload, uint64_t kind);
bool vive_id3_extra_read(uint64_t job, uint64_t kind, uint64_t length, uint64_t wide,
                         uint64_t signed_char, uint64_t picture_types);
bool vive_id3_extra_escape(const uint8_t *src, size_t len, uint64_t job);
bool vive_id3_extra_walk(uint64_t job, uint64_t head, uint64_t action, uint64_t *status);

bool ff_vive_id3ex_release(uint64_t payload, uint64_t kind, uint64_t field);
bool ff_vive_id3ex_new(uint64_t job, uint64_t *payload);
bool ff_vive_id3ex_discard(uint64_t job, uint64_t plain);
bool ff_vive_id3ex_append(uint64_t job, uint64_t kind);
bool ff_vive_id3ex_r8(uint64_t job, uint64_t *value);
bool ff_vive_id3ex_rb32(uint64_t job, uint64_t *value);
bool ff_vive_id3ex_tell(uint64_t job, uint64_t *value);
bool ff_vive_id3ex_seek(uint64_t job, uint64_t pos);
bool ff_vive_id3ex_skip(uint64_t job, uint64_t len);
bool ff_vive_id3ex_decode(uint64_t job, uint64_t field, uint64_t encoding, uint64_t count,
                          uint64_t *status, uint64_t *remaining);
bool ff_vive_id3ex_alloc_blob(uint64_t job, uint64_t kind, uint64_t count, uint64_t *ok);
bool ff_vive_id3ex_read_blob(uint64_t job, uint64_t kind, uint64_t count, uint64_t *actual);
bool ff_vive_id3ex_size(uint64_t job, uint64_t kind, uint64_t size);
bool ff_vive_id3ex_mime_string(uint64_t job, uint64_t len, uint64_t *read);
bool ff_vive_id3ex_mime_legacy(uint64_t job, uint64_t *read);
bool ff_vive_id3ex_set_mime(uint64_t job, uint64_t *known);
bool ff_vive_id3ex_type(uint64_t job, uint64_t index);
bool ff_vive_id3ex_finish_picture(uint64_t job, uint64_t size);
bool ff_vive_id3ex_times(uint64_t job, uint64_t start, uint64_t end);
bool ff_vive_id3ex_subtag(uint64_t job, uint64_t *actual, uint64_t *text);
bool ff_vive_id3ex_text(uint64_t job, uint64_t len);
bool ff_vive_id3ex_convert(uint64_t job);
bool ff_vive_id3ex_log(uint64_t job, uint64_t reason, uint64_t value);
bool ff_vive_id3ex_node(uint64_t obj, uint64_t action, uint64_t *kind,
                        uint64_t *exact, uint64_t *payload);
bool ff_vive_id3ex_next(uint64_t obj, uint64_t *next);
bool ff_vive_id3ex_free_node(uint64_t obj);
bool ff_vive_id3ex_attach(uint64_t job, uint64_t obj, uint64_t *rc);
bool ff_vive_id3ex_picture_info(uint64_t job, uint64_t obj, uint64_t *signature, uint64_t *title);
bool ff_vive_id3ex_picture_codec(uint64_t job, uint64_t obj, uint64_t png);
bool ff_vive_id3ex_picture_metadata(uint64_t job, uint64_t obj, uint64_t title);
bool ff_vive_id3ex_new_chapter(uint64_t job, uint64_t obj, uint64_t id, uint64_t *chapter);
bool ff_vive_id3ex_copy_chapter(uint64_t obj, uint64_t chapter, uint64_t *rc);
bool ff_vive_id3ex_priv_begin(uint64_t job, uint64_t obj, uint64_t *rc);
bool ff_vive_id3ex_priv_render(uint64_t job, uint64_t obj);
bool ff_vive_id3ex_priv_put(uint64_t job, uint64_t word, uint64_t count);
bool ff_vive_id3ex_priv_end(uint64_t job, uint64_t *rc);
bool ff_vive_id3ex_free_key(uint64_t job);
bool ff_vive_id3ex_priv_set(uint64_t job, uint64_t *rc);
#endif
