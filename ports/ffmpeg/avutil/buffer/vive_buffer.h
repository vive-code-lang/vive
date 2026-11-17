/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_BUFFER_H
#define VIVE_BUFFER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Checked production entries. Word handles refer to the pinned native ABI. */
bool vive_buffer_attach(uint64_t hdr, uint64_t data, uint64_t size, uint64_t cb, uint64_t opaque, uint64_t flags, uint64_t *ref);
bool vive_buffer_create(uint64_t data, uint64_t size, uint64_t cb, uint64_t opaque, uint64_t flags, uint64_t *ref);
bool vive_buffer_alloc(uint64_t size, uint64_t mode, uint64_t *ref);
bool vive_buffer_clone(uint64_t src, uint64_t *ref);
bool vive_buffer_unref(uint64_t slot, uint64_t *released);
bool vive_buffer_writable(uint64_t src, uint64_t *result);
bool vive_buffer_make_writable(uint64_t slot, uint64_t *result);
bool vive_buffer_resize(uint64_t slot, uint64_t size, uint64_t *result);
bool vive_buffer_replace(uint64_t slot, uint64_t src, uint64_t *result);
bool vive_buffer_copy(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len, uint64_t count, uint64_t *written);
bool vive_buffer_zero(uint8_t *dst, size_t size, uint64_t *written);

/* Private provider leaves, declared for FFmpeg's C ABI and prototype checks. */
bool ff_vive_buf_mem_new(uint64_t kind, uint64_t size, uint64_t *raw);
bool ff_vive_buf_mem_free(uint64_t raw);
bool ff_vive_buf_header_init(uint64_t hdr, uint64_t data, uint64_t size, uint64_t cb, uint64_t opaque, uint64_t flags);
bool ff_vive_buf_ref_init(uint64_t ref, uint64_t hdr, uint64_t data, uint64_t size);
bool ff_vive_buf_ref_clone(uint64_t dst, uint64_t src, uint64_t *hdr);
bool ff_vive_buf_ref_view(uint64_t ref, uint64_t *hdr, uint64_t *data, uint64_t *size);
bool ff_vive_buf_header_view(uint64_t hdr, uint64_t *data, uint64_t *flags, uint64_t *internal);
bool ff_vive_buf_ref_count(uint64_t hdr, uint64_t *count);
bool ff_vive_buf_acquire(uint64_t hdr);
bool ff_vive_buf_release(uint64_t hdr, uint64_t *before);
bool ff_vive_buf_invoke_free(uint64_t hdr);
bool ff_vive_buf_exchange(uint64_t slot, uint64_t incoming, uint64_t *hdr);
bool ff_vive_buf_slot_load(uint64_t slot, uint64_t *ref);
bool ff_vive_buf_slot_store(uint64_t slot, uint64_t ref);
bool ff_vive_buf_permit_realloc(uint64_t ref);
bool ff_vive_buf_resize_owned(uint64_t ref, uint64_t size);
bool ff_vive_buf_copy_data(uint64_t dst, uint64_t src, uint64_t count);
bool ff_vive_buf_zero_data(uint64_t data, uint64_t size);
bool ff_vive_buf_match_view(uint64_t dst, uint64_t src);
#endif
