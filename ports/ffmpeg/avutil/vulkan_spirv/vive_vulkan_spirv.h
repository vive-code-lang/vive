/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VULKAN_SPIRV_H
#define VIVE_VULKAN_SPIRV_H
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

static inline bool ff_vksp_pointer(uint64_t slot, uint64_t *value)
{
    void *p; memcpy(&p, (const void *)(uintptr_t)slot, sizeof(p));
    *value = (uintptr_t)p; return true;
}
static inline bool ff_vksp_store(uint64_t slot, uint64_t value)
{
    void *p = (void *)(uintptr_t)value;
    memcpy((void *)(uintptr_t)slot, &p, sizeof(p)); return true;
}

bool ff_vksc_shell(uint64_t *);
bool ff_vksc_initialize(uint64_t, uint64_t *);
bool ff_vksc_drop(uint64_t);
bool ff_vksc_shutdown(uint64_t);
bool ff_vksc_options(uint64_t *);
bool ff_vksc_configure(uint64_t, uint64_t, uint64_t);
bool ff_vksc_translate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vksc_free_options(uint64_t);
bool ff_vksc_diagnostics(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vksc_listing(uint64_t, uint64_t);
bool ff_vksc_message(uint64_t, uint64_t, uint64_t);
bool ff_vksc_status(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vksc_publish(uint64_t, uint64_t);
bool ff_vksc_release(uint64_t);
bool vive_vksc_open(uint64_t *);
bool vive_vksc_close(uint64_t);
bool vive_vksc_free(uint64_t);
bool vive_vksc_compile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vkgl_shell(uint64_t *);
bool ff_vkgl_drop(uint64_t);
bool ff_vkgl_lock(void);
bool ff_vkgl_unlock(void);
bool ff_vkgl_count(uint64_t *);
bool ff_vkgl_set_count(uint64_t);
bool ff_vkgl_start(uint64_t *);
bool ff_vkgl_stop(void);
bool ff_vkgl_shader(uint64_t, uint64_t, uint64_t *);
bool ff_vkgl_preprocess(uint64_t, uint64_t, uint64_t *);
bool ff_vkgl_parse(uint64_t, uint64_t, uint64_t *);
bool ff_vkgl_program(uint64_t *);
bool ff_vkgl_attach(uint64_t, uint64_t);
bool ff_vkgl_link(uint64_t, uint64_t *);
bool ff_vkgl_diagnostic(uint64_t, uint64_t, uint64_t);
bool ff_vkgl_drop_shader(uint64_t);
bool ff_vkgl_drop_program(uint64_t);
bool ff_vkgl_generate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkgl_listing(uint64_t, uint64_t);
bool ff_vkgl_warning(uint64_t, uint64_t);
bool ff_vkgl_publish(uint64_t, uint64_t);
bool vive_vkgl_open(uint64_t *);
bool vive_vkgl_close(uint64_t);
bool vive_vkgl_free(uint64_t);
bool vive_vkgl_compile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vive_vksp_stage(uint64_t, uint64_t *);

#endif
