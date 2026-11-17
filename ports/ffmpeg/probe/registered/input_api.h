/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFPROBE_VIVE_INPUT_API_H
#define FFPROBE_VIVE_INPUT_API_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_ffprobe_input_open(uint64_t io,uint64_t alias,uint64_t find_info,uint64_t show_log,
                             uint64_t no_memory,uint64_t invalid,uint64_t unknown,uint64_t *status,uint64_t *fatal);
bool vive_ffprobe_input_close(uint64_t file,uint64_t count);

bool ff_vive_input_abandon(uint64_t io);
bool ff_vive_input_alloc(uint64_t io, uint64_t *ok);
bool ff_vive_input_allocate_decoder(uint64_t io,uint64_t i,uint64_t codec,uint64_t *ok);
bool ff_vive_input_allocate_streams(uint64_t io,uint64_t n,uint64_t *ok);
bool ff_vive_input_bind_stream(uint64_t io,uint64_t i);
bool ff_vive_input_by_id(uint64_t id,uint64_t *codec);
bool ff_vive_input_by_name(uint64_t name, uint64_t *codec);
bool ff_vive_input_cannot_open(uint64_t index);
bool ff_vive_input_classes(uint64_t codec,uint64_t *general,uint64_t *specific);
bool ff_vive_input_close_format(uint64_t file);
bool ff_vive_input_copy(uint64_t slot,uint64_t key,uint64_t val);
bool ff_vive_input_count(uint64_t io,uint64_t *n);
bool ff_vive_input_decoder_name(uint64_t media, uint64_t *name);
bool ff_vive_input_default(uint64_t slot,const uint8_t *key,size_t kn,const uint8_t *value,size_t vn);
bool ff_vive_input_delimiter(uint64_t key,uint64_t *colon);
bool ff_vive_input_describe(uint64_t io,uint64_t i,uint64_t *media,uint64_t *id,uint64_t *index,uint64_t *probing);
bool ff_vive_input_dictionaries(uint64_t io,uint64_t *format,uint64_t *global,uint64_t *local);
bool ff_vive_input_discover(uint64_t io,uint64_t *status);
bool ff_vive_input_discovery_slot(uint64_t io,uint64_t i,uint64_t *slot);
bool ff_vive_input_discovery_slots(uint64_t io,uint64_t n,uint64_t *ok);
bool ff_vive_input_dump(uint64_t io);
bool ff_vive_input_error(uint64_t io,uint64_t status);
bool ff_vive_input_first_byte(uint64_t key,uint64_t *byte);
bool ff_vive_input_forced(uint64_t io,uint64_t media,uint64_t *codec);
bool ff_vive_input_free_decoder(uint64_t file,uint64_t i);
bool ff_vive_input_free_dict(uint64_t slot);
bool ff_vive_input_free_discovery(uint64_t io);
bool ff_vive_input_free_streams(uint64_t file);
bool ff_vive_input_missing_name(uint64_t name);
bool ff_vive_input_missing_probe(uint64_t index);
bool ff_vive_input_multi(uint64_t slot,const uint8_t *key,size_t kn,const uint8_t *value,size_t vn);
bool ff_vive_input_next(uint64_t slot,uint64_t previous,uint64_t *next,uint64_t *key,uint64_t *value);
bool ff_vive_input_open_decoder(uint64_t io,uint64_t i,uint64_t codec,uint64_t *status);
bool ff_vive_input_open_format(uint64_t io,uint64_t *status);
bool ff_vive_input_option(uint64_t cls,uint64_t key,uint64_t flags,uint64_t *yes);
bool ff_vive_input_option_flags(uint64_t io,uint64_t *base,uint64_t *video,uint64_t *audio,uint64_t *subtitle);
bool ff_vive_input_packet_time_base(uint64_t io,uint64_t i);
bool ff_vive_input_parameters(uint64_t io,uint64_t i,uint64_t *status);
bool ff_vive_input_present(uint64_t slot,const uint8_t *key,size_t size,uint64_t *yes);
bool ff_vive_input_publish(uint64_t io);
bool ff_vive_input_remove(uint64_t slot,const uint8_t *key,size_t size);
bool ff_vive_input_rename(uint64_t io);
bool ff_vive_input_replace(uint64_t slot,const uint8_t *key,size_t kn,const uint8_t *value,size_t vn);
bool ff_vive_input_set_byte(uint64_t p,uint64_t byte);
bool ff_vive_input_set_codec(uint64_t io,uint64_t media,uint64_t codec);
bool ff_vive_input_skipped(uint64_t key);
bool ff_vive_input_specifier(uint64_t io,uint64_t i,uint64_t spec,uint64_t *status);
bool ff_vive_input_unsupported(uint64_t id,uint64_t index);
bool ff_vive_input_unused(uint64_t key,uint64_t index);
#endif
