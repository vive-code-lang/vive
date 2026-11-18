/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_CORE_IO_ABI_H
#define VIVE_FORMAT_CORE_IO_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_format_io_copy_lists(uint64_t dst, uint64_t src, uint64_t nomem, uint64_t *status);
bool vive_format_io_intra_only(uint64_t found, uint64_t media, uint64_t props, uint64_t *yes);
bool vive_format_io_set_url(uint64_t context, uint64_t url);
bool vive_format_io_check_url(uint64_t context, uint64_t url, uint64_t scheme, uint64_t capacity,
                              uint64_t invalid, uint64_t nomem, uint64_t *status);
bool vive_format_io_close(uint64_t context, uint64_t slot, uint64_t io, uint64_t *status);

bool ff_vive_fio_list_at(uint64_t context, uint64_t index, uint64_t *text);
bool ff_vive_fio_store_list(uint64_t context, uint64_t index, uint64_t text);
bool ff_vive_fio_duplicate(uint64_t text, uint64_t *copy);
bool ff_vive_fio_copy_error(uint64_t context);
bool ff_vive_fio_decompose(uint64_t url, uint64_t *status, uint64_t *span);
bool ff_vive_fio_write_scheme(uint64_t scheme, uint64_t url, uint64_t length);
bool ff_vive_fio_matches(uint64_t scheme, uint64_t list, uint64_t *yes);
bool ff_vive_fio_rejected(uint64_t context, uint64_t scheme, uint64_t field);
bool ff_vive_fio_release_url(uint64_t context);
bool ff_vive_fio_take_url(uint64_t context, uint64_t url);
bool ff_vive_fio_close_io(uint64_t context, uint64_t io, uint64_t *status);
bool ff_vive_fio_clear_io(uint64_t slot);
#endif
