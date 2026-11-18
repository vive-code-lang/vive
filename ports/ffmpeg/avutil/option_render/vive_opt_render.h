/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_RENDER_H
#define VIVE_OPT_RENDER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ff_render_bool(uint64_t value, uint64_t *index);
bool vive_ff_render_duration(uint8_t *buf, size_t size, uint64_t value, uint64_t *length);
bool vive_ff_render_hex(const uint8_t *data, size_t length, uint8_t *buf, size_t size);
bool vive_ff_render_element(uint64_t kind, uint64_t option, uint64_t field, uint64_t buf,
                            uint64_t size, uint64_t flags, uint64_t invalid, uint64_t oom,
                            uint64_t *code, uint64_t *text);
bool vive_ff_render_get(uint64_t object, uint64_t name, uint64_t flags, uint64_t output,
                        uint64_t scratch, uint64_t size, uint64_t missing, uint64_t invalid,
                        uint64_t oom, uint64_t *code);

bool ff_vive_render_find(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_render_properties(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_render_deprecated(uint64_t, uint64_t, uint64_t);
bool ff_vive_render_pointer(uint64_t, uint64_t *);
bool ff_vive_render_publish(uint64_t, uint64_t);
bool ff_vive_render_binary_size(uint64_t, uint64_t *);
bool ff_vive_render_allocate(uint64_t, uint64_t *);
bool ff_vive_render_duplicate(uint64_t, uint64_t *);
bool ff_vive_render_hex(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_render_dictionary(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_render_array(uint64_t, uint64_t, uint64_t, uint64_t *);

#define FF_RENDER_PRINTER(name) bool ff_vive_render_##name(uint64_t, uint64_t, uint64_t, uint64_t *)
FF_RENDER_PRINTER(flags);
FF_RENDER_PRINTER(int);
FF_RENDER_PRINTER(uint);
FF_RENDER_PRINTER(int64);
FF_RENDER_PRINTER(uint64);
FF_RENDER_PRINTER(double);
FF_RENDER_PRINTER(float);
FF_RENDER_PRINTER(rational);
FF_RENDER_PRINTER(image);
FF_RENDER_PRINTER(pixel);
FF_RENDER_PRINTER(sample);
FF_RENDER_PRINTER(duration);
FF_RENDER_PRINTER(color);
FF_RENDER_PRINTER(bool);
FF_RENDER_PRINTER(layout);
FF_RENDER_PRINTER(constant);
#undef FF_RENDER_PRINTER
#endif
