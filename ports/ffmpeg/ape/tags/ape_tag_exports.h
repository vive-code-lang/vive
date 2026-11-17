/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_APE_TAG_EXPORTS_H
#define VIVE_APE_TAG_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ape_tag_read(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ape_tag_write(uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_ape_tag_key(const uint8_t *, size_t, uint64_t *);
#endif

typedef bool ApeTagGet(uint64_t, uint64_t *);
ApeTagGet ff_vat_size, ff_vat_read32, ff_vat_read8, ff_vat_stream, ff_vat_image,
          ff_vat_open_writer, ff_vat_dynamic_size, ff_vat_item_length;
typedef bool ApeTagAction(uint64_t);
ApeTagAction ff_vat_free_value, ff_vat_attachment, ff_vat_non_ascii, ff_vat_creation_time;
typedef bool ApeTagWord(uint64_t, uint64_t);
ApeTagWord ff_vat_seek, ff_vat_set_codec, ff_vat_item_text, ff_vat_output_items;
typedef bool ApeTagRead(uint64_t, uint64_t, uint64_t *);
ApeTagRead ff_vat_filename, ff_vat_picture, ff_vat_extra, ff_vat_reserve, ff_vat_value;
typedef bool ApeTagSlice(uint64_t, const uint8_t *, size_t);
ApeTagSlice ff_vat_store_filename, ff_vat_dynamic_bytes, ff_vat_output_bytes;
bool ff_vat_key_log(uint64_t, const uint8_t *, size_t, uint64_t);
bool ff_vat_store_text(uint64_t, const uint8_t *, size_t, uint64_t);
bool ff_vat_signature(uint64_t, uint64_t *, uint64_t *);
bool ff_vat_log(uint64_t, uint64_t, uint64_t);
bool ff_vat_next_item(uint64_t, uint64_t *, uint64_t *);
#endif
