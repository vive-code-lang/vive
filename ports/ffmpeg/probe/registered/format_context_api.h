/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFTOOLS_VIVE_FORMAT_CONTEXT_API_H
#define FFTOOLS_VIVE_FORMAT_CONTEXT_API_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

bool vive_ffprobe_format_context_lookup(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ffprobe_format_context_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ffprobe_format_context_writer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ffprobe_format_context_close(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_format_allocate(uint64_t io, uint64_t *ok);
bool ff_vive_format_allocate_hash(uint64_t io, uint64_t *rc);
bool ff_vive_format_bind(uint64_t io);
bool ff_vive_format_bind_writer(uint64_t io);
bool ff_vive_format_buffer_done(uint64_t io, uint64_t i);
bool ff_vive_format_buffer_init(uint64_t io, uint64_t i);
bool ff_vive_format_defaults(uint64_t io);
bool ff_vive_format_excessive_sections(uint64_t io, uint64_t maximum);
bool ff_vive_format_finish_list(void);
bool ff_vive_format_free(uint64_t io);
bool ff_vive_format_free_dictionary(uint64_t io);
bool ff_vive_format_free_options(uint64_t io);
bool ff_vive_format_free_private(uint64_t io);
bool ff_vive_format_free_private_options(uint64_t io);
bool ff_vive_format_hash_free(uint64_t io);
bool ff_vive_format_hash_name(uint64_t index, uint64_t *name);
bool ff_vive_format_init(uint64_t io, uint64_t *rc);
bool ff_vive_format_invalid_option(uint64_t io, uint64_t entry);
bool ff_vive_format_list_hash(uint64_t name);
bool ff_vive_format_malformed(uint64_t io);
bool ff_vive_format_next_option(uint64_t io, uint64_t prev, uint64_t *next);
bool ff_vive_format_options(uint64_t io);
bool ff_vive_format_owned(uint64_t io, uint64_t *live, uint64_t *uninit, uint64_t *opts);
bool ff_vive_format_parse(uint64_t io, uint64_t *rc);
bool ff_vive_format_prefix(uint64_t table, uint64_t i, uint64_t spelling, uint64_t *matched, uint64_t *following);
bool ff_vive_format_private_defaults(uint64_t io);
bool ff_vive_format_private_storage(uint64_t io, uint64_t *ok);
bool ff_vive_format_publish(uint64_t io);
bool ff_vive_format_requested(uint64_t io, uint64_t *size, uint64_t *opts, uint64_t *init);
bool ff_vive_format_set_option(uint64_t io, uint64_t entry, uint64_t *rc);
bool ff_vive_format_uninit(uint64_t io, uint64_t *rc);
bool ff_vive_format_unknown_hash(uint64_t io);
bool ff_vive_format_validate(uint64_t io, uint64_t *rc);
bool ff_vive_format_writer_defaults(uint64_t io);
#endif
