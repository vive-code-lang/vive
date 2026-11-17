/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VULKAN_LOADER_H
#define VIVE_VULKAN_LOADER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct VKLExtension {
    const char *name;
    uint64_t flag;
} VKLExtension;
typedef struct VKLFunction {
    size_t offset;
    uint64_t flag;
    unsigned stages;
    const char *names[3];
} VKLFunction;
typedef struct VKLHost {
    void *opaque;
    uintptr_t (*lookup)(void *, unsigned, const char *);
    void (*install)(void *, size_t, uintptr_t);
    void (*missing)(void *, const char *);
} VKLHost;

static inline bool ff_vkl_compare(uint64_t names, uint64_t index, uint64_t table, uint64_t row,
                                  uint64_t *order)
{
    const char *const *inputs = (const char *const *)(uintptr_t)names;
    const VKLExtension *entries = (const VKLExtension *)(uintptr_t)table;
    *order = (int64_t)strcmp(inputs[index], entries[row].name);
    return true;
}
static inline bool ff_vkl_capability(uint64_t table, uint64_t row, uint64_t *mask)
{
    *mask = ((const VKLExtension *)(uintptr_t)table)[row].flag;
    return true;
}
static inline bool ff_vkl_requirement(uint64_t table, uint64_t row, uint64_t *stages, uint64_t *extension)
{
    const VKLFunction *entry = (const VKLFunction *)(uintptr_t)table + row;
    *stages = entry->stages;
    *extension = entry->flag;
    return true;
}
static inline bool ff_vkl_lookup(uint64_t host, uint64_t table, uint64_t row, uint64_t spelling, uint64_t *result)
{
    const VKLHost *h = (const VKLHost *)(uintptr_t)host;
    const VKLFunction *entry = (const VKLFunction *)(uintptr_t)table + row;
    *result = h->lookup(h->opaque, entry->stages, entry->names[spelling]);
    return true;
}
static inline bool ff_vkl_install(uint64_t host, uint64_t table, uint64_t row, uint64_t procedure)
{
    const VKLHost *h = (const VKLHost *)(uintptr_t)host;
    const VKLFunction *entry = (const VKLFunction *)(uintptr_t)table + row;
    h->install(h->opaque, entry->offset, (uintptr_t)procedure);
    return true;
}
static inline bool ff_vkl_missing(uint64_t host, uint64_t table, uint64_t row)
{
    const VKLHost *h = (const VKLHost *)(uintptr_t)host;
    h->missing(h->opaque, ((const VKLFunction *)(uintptr_t)table)[row].names[0]);
    return true;
}
bool vive_vkl_extensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkl_load(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
