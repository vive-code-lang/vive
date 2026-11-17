/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_TEXT_DATA_ADAPTER_H
#define VIVE_FFPROBE_TEXT_DATA_ADAPTER_H
#include "text_core_api.h"

bool ff_vive_text_newline(uint64_t out)
{ av_bprint_chars((AVBPrint *)(uintptr_t)out, '\n', 1); return true; }

bool ff_vive_text_append(uint64_t out, uint8_t *data, size_t capacity, uint64_t count)
{ av_bprint_append_data((AVBPrint *)(uintptr_t)out, (const char *)data, count); return true; }

bool ff_vive_text_reset_hash(uint64_t hash)
{ av_hash_init((struct AVHashContext *)(uintptr_t)hash); return true; }

bool ff_vive_text_update_hash(uint64_t hash, const uint8_t *data, size_t size)
{ av_hash_update((struct AVHashContext *)(uintptr_t)hash, data, size); return true; }

bool ff_vive_text_hash_hex(uint64_t hash, uint8_t *data, size_t size)
{ av_hash_final_hex((struct AVHashContext *)(uintptr_t)hash, data, (int)size); return true; }
#endif
