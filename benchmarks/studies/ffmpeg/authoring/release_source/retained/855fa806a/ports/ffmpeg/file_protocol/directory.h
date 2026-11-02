/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FILE_DIRECTORY_H
#define VIVE_FILE_DIRECTORY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_protocol_dir_open(uint8_t *slot, size_t size, uint64_t host, uint64_t *status);
bool vive_protocol_dir_read(const uint8_t *slot, size_t size, uint64_t host, uint64_t nomem, uint64_t *status);
bool vive_protocol_dir_close(uint8_t *slot, size_t size, uint64_t *status);
bool vive_protocol_file_delete(uint64_t host, const uint8_t *path, size_t size, uint64_t notdir,
                               uint64_t alternate, uint64_t *status);
bool vive_protocol_file_move(uint64_t src, const uint8_t *from, size_t from_size, uint64_t dst,
                             const uint8_t *to, size_t to_size, uint64_t *status);

bool ff_vive_dir_open(uint64_t host, uint64_t *dir, uint64_t *status);
bool ff_vive_dir_close(uint64_t dir);
bool ff_vive_dir_alloc(uint64_t *entry);
bool ff_vive_dir_free(uint64_t entry);
bool ff_vive_dir_name(uint64_t host, uint64_t dir, uint64_t *present, uint64_t *length,
                      uint64_t *prefix, uint64_t *status);
bool ff_vive_dir_stat(uint64_t host, uint64_t *present, uint64_t *kind, uint64_t *mode,
                      uint64_t *modified, uint64_t *accessed, uint64_t *changed);
bool ff_vive_dir_meta(uint64_t host, uint64_t entry, uint64_t kind, uint64_t mode,
                      uint64_t modified, uint64_t accessed, uint64_t changed);
bool ff_vive_dir_give(uint64_t host, uint64_t entry);
bool ff_vive_dir_remove(uint64_t host, uint64_t offset, uint64_t unlink_file, uint64_t *status);
bool ff_vive_dir_rename(uint64_t src, uint64_t from, uint64_t dst, uint64_t to, uint64_t *status);
#endif
