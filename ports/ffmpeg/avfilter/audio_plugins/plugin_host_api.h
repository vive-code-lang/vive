/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PLUGIN_HOST_API_H
#define VIVE_PLUGIN_HOST_API_H
#include <stdbool.h>
#include <stdint.h>

#define VIVE_PLUGIN_API(tag) \
    bool vplug_##tag##_float(uint64_t, uint64_t *); \
    bool vplug_##tag##_rate(uint64_t, uint64_t *); \
    bool vplug_##tag##_all_counts(uint64_t, uint64_t *); \
    bool vplug_##tag##_layout(uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vplug_##tag##_common(uint64_t, uint64_t *); \
    bool vplug_##tag##_ref(uint64_t, uint64_t, uint64_t *); \
    bool vive_##tag##_plugin_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *)
#endif
