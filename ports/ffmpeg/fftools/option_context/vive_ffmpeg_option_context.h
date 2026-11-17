/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OPTION_CONTEXT_H
#define VIVE_FFMPEG_OPTION_CONTEXT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffmpeg_oc_show_hardware(uint64_t none);
bool vive_ffmpeg_oc_init_device(uint64_t arg, uint64_t family, uint64_t none, uint64_t exit_code, uint64_t no_memory, uint64_t *result);
bool vive_ffmpeg_oc_filter_device(uint64_t name, uint64_t invalid, uint64_t *result);
bool vive_ffmpeg_oc_help(uint64_t name);
bool vive_ffmpeg_oc_uninit(uint64_t context, uint64_t offset_flag, uint64_t spec_flag, uint64_t per_stream, uint64_t string_type);
bool vive_ffmpeg_oc_timelimit(uint64_t opt, uint64_t arg, uint64_t supported, uint64_t *result);

bool voc_device_heading(uint64_t mode);
bool voc_next_type(uint64_t type, uint64_t *next);
bool voc_print_type(uint64_t type);
bool voc_device_blank(void);
bool voc_is_list(uint64_t arg, uint64_t *yes);
bool voc_create_device(uint64_t arg, uint64_t *code);
bool voc_legacy_arg(uint64_t family, uint64_t arg, uint64_t *text);
bool voc_free_arg(uint64_t text);
bool voc_current_filter(uint64_t *device);
bool voc_select_filter(uint64_t name, uint64_t *device);
bool voc_filter_error(uint64_t existing, uint64_t name);
bool voc_help_first(uint64_t name, uint64_t *value);
bool voc_help_long(uint64_t name, uint64_t *yes);
bool voc_help_full(uint64_t name, uint64_t *yes);
bool voc_help_unknown(uint64_t name);
bool voc_help_usage(void);
bool voc_help_intro(void);
bool voc_help_flags(uint64_t *exit_flag, uint64_t *expert, uint64_t *file, uint64_t *input, uint64_t *output, uint64_t *stream, uint64_t *video, uint64_t *audio, uint64_t *sub, uint64_t *data);
bool voc_help_section(uint64_t index, uint64_t required, uint64_t excluded);
bool voc_help_newline(void);
bool voc_help_classes(uint64_t *swscale, uint64_t *resample, uint64_t *codec_flags, uint64_t *audio_flags, uint64_t *filter_flags, uint64_t *bsf_flags);
bool voc_help_class(uint64_t index, uint64_t flags);
bool voc_option(uint64_t index, uint64_t *name, uint64_t *flags, uint64_t *type, uint64_t *offset);
bool voc_items(uint64_t place, uint64_t *array, uint64_t *count);
bool voc_free_specifier(uint64_t array, uint64_t i);
bool voc_free_parsed(uint64_t array, uint64_t i);
bool voc_free_string(uint64_t array, uint64_t i);
bool voc_clear_list(uint64_t place);
bool voc_free_at(uint64_t place);
bool voc_stream_maps(uint64_t context, uint64_t *count);
bool voc_free_map(uint64_t context, uint64_t index);
bool voc_free_maps(uint64_t context);
bool voc_attachments(uint64_t context, uint64_t *count);
bool voc_free_attachment(uint64_t context, uint64_t index);
bool voc_free_attachments(uint64_t context);
bool voc_free_ids(uint64_t context);
bool voc_parse_limit(uint64_t opt, uint64_t arg, uint64_t *code, uint64_t *seconds);
bool voc_set_limit(uint64_t soft, uint64_t hard, uint64_t *failed);
bool voc_limit_error(void);
bool voc_limit_unsupported(uint64_t opt);

#endif
