/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_OPTIONS_SERIALIZE_H
#define VIVE_AVUTIL_OPTIONS_SERIALIZE_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_option_serialize_separators(uint64_t key, uint64_t pair, uint64_t *accepted);
bool vive_option_serialize(uint64_t state, uint64_t object, uint64_t output, uint64_t mask,
                           uint64_t flags, uint64_t key, uint64_t pair, uint64_t *status);
#endif
bool vive_optser_invalid(uint64_t state);
bool vive_optser_begin(uint64_t state);
bool vive_optser_cancel(uint64_t state);
bool vive_optser_complete(uint64_t state, uint64_t *yes);
bool vive_optser_finish(uint64_t state, uint64_t *text, uint64_t *code);
bool vive_optser_child(uint64_t object, uint64_t previous, uint64_t *next);
bool vive_optser_next(uint64_t state, uint64_t object, uint64_t previous,
                      uint64_t *item, uint64_t *constant, uint64_t *bits, uint64_t *covers);
bool vive_optser_default(uint64_t object, uint64_t item, uint64_t *result);
bool vive_optser_read(uint64_t object, uint64_t item, uint64_t *ptr, uint64_t *code);
bool vive_optser_free(uint64_t ptr);
bool vive_optser_separator(uint64_t state, uint64_t which);
bool vive_optser_escape(uint64_t state, uint64_t item, uint64_t value);
bool vive_optser_publish(uint64_t state, uint64_t text, uint64_t owned);
bool vive_optser_fail_output(uint64_t state, uint64_t owned);
#endif
