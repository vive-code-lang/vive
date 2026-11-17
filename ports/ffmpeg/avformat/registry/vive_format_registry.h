/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_REGISTRY_H
#define VIVE_FORMAT_REGISTRY_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_registry_extension_filename(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_registry_extension_url(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_registry_output_choose(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_registry_input_find(uint64_t, uint64_t *);
bool vive_registry_probe_scan(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_registry_codec_choose(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_registry_probe_buffer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_registry_output(uint64_t cursor, uint64_t *next, uint64_t *format, uint64_t *experimental, uint64_t *name, uint64_t *mime, uint64_t *extensions);
bool ff_vive_registry_input(uint64_t cursor, uint64_t *next, uint64_t *format, uint64_t *name);
bool ff_vive_registry_match_name(uint64_t text, uint64_t names, uint64_t *found);
bool ff_vive_registry_equal(uint64_t a, uint64_t b, uint64_t *equal);
bool ff_vive_registry_extension(uint64_t filename, uint64_t extensions, uint64_t *found);
bool ff_vive_registry_sequence(uint64_t filename, uint64_t *yes);
bool ff_vive_registry_profile(uint64_t raw, uint64_t *experimental, uint64_t *nofile, uint64_t *image, uint64_t *probe, uint64_t *extensions, uint64_t *mime);
bool ff_vive_registry_probe(uint64_t job, uint64_t raw, uint64_t at, uint64_t size, uint64_t *result);
bool ff_vive_registry_mime_log(uint64_t raw, uint64_t before, uint64_t after);
bool ff_vive_registry_codec_fields(uint64_t raw, uint64_t *name, uint64_t *video, uint64_t *audio, uint64_t *subtitle);
bool ff_vive_registry_image_codec(uint64_t file, uint64_t *codec);
bool ff_vive_registry_fetch_mime(uint64_t raw);
bool ff_vive_registry_small_probe(uint64_t raw, uint64_t size, uint64_t minimum);
bool ff_vive_registry_reserve(uint64_t raw, uint64_t bytes, uint64_t *status);
bool ff_vive_registry_read(uint64_t raw, uint64_t at, uint64_t bytes, uint64_t *status);
bool ff_vive_registry_detect(uint64_t raw, uint64_t offset, uint64_t count, uint64_t threshold, uint64_t *found, uint64_t *actual);
bool ff_vive_registry_announce(uint64_t raw, uint64_t size, uint64_t score);
bool ff_vive_registry_rewind(uint64_t raw, uint64_t count, uint64_t *status);
bool ff_vive_registry_release_mime(uint64_t raw);
#endif
