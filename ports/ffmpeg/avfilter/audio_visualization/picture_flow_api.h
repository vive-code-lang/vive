/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PICTURE_FLOW_API_H
#define VIVE_PICTURE_FLOW_API_H
#include <stdint.h>
#include <stdbool.h>
#define VIVE_PICTURE_FLOW_API(tag) \
    bool vive_##tag##_activate(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result); \
    bool vive_##tag##_formats(uint64_t x0, uint64_t *result); \
    bool vive_##tag##_hop(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result); \
    bool vpic_##tag##_consume(uint64_t, uint64_t, uint64_t *, uint64_t *); \
    bool vpic_##tag##_downstream(uint64_t, uint64_t *); \
    bool vpic_##tag##_draw(uint64_t, uint64_t, uint64_t *); \
    bool vpic_##tag##_forward(uint64_t, uint64_t, uint64_t); \
    bool vpic_##tag##_input_formats(uint64_t, uint64_t *); \
    bool vpic_##tag##_output_formats(uint64_t, uint64_t *); \
    bool vpic_##tag##_queued(uint64_t, uint64_t *); \
    bool vpic_##tag##_ready(uint64_t, uint64_t); \
    bool vpic_##tag##_request(uint64_t); \
    bool vpic_##tag##_stop(uint64_t, uint64_t); \
    bool vpic_##tag##_terminal(uint64_t, uint64_t *, uint64_t *, uint64_t *); \
    bool vpic_##tag##_wanted(uint64_t, uint64_t *)
#endif
