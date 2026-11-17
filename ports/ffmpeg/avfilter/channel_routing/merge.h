/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFILTER_CHANNEL_ROUTING_MERGE_H
#define VIVE_AVFILTER_CHANNEL_ROUTING_MERGE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_amerge_init(uint64_t ctx, uint64_t inputs, uint64_t *status);
bool vive_amerge_config(uint64_t job, uint64_t inputs);
bool vive_amerge_query(uint64_t layouts, uint64_t inputs, uint64_t mode, uint64_t *status);
bool vive_amerge_routes(const uint8_t *ids, size_t count, uint8_t *route, size_t routes,
                        uint64_t mode, uint64_t *layout, uint64_t *mask);
bool vive_amerge_activate(uint64_t batch, uint64_t inputs, uint64_t *status);
bool vive_amerge_samples(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                         const uint8_t *route, size_t width, uint64_t channels, uint64_t bps);

bool vma_alloc_inputs(uint64_t job, uint64_t *why);
bool vma_append_input(uint64_t job, uint64_t index, uint64_t *why);
bool vma_query_input(uint64_t job, uint64_t i, uint64_t *channels, uint64_t *why);
bool vma_too_many(uint64_t job, uint64_t *why);
bool vma_custom_layout(uint64_t job, uint64_t total, uint64_t *why);
bool vma_input_width(uint64_t job, uint64_t i, uint64_t *channels);
bool vma_add_channel(uint64_t job, uint64_t i, uint64_t ch, uint64_t flat);
bool vma_plan(uint64_t job, uint64_t total, uint64_t mode, uint64_t *layout, uint64_t *mask);
bool vma_native_layout(uint64_t job, uint64_t mask, uint64_t *why);
bool vma_default_layout(uint64_t job, uint64_t total, uint64_t *known);
bool vma_unspecified_layout(uint64_t job, uint64_t total);
bool vma_canonical_layout(uint64_t job, uint64_t *why);
bool vma_set_formats(uint64_t job, uint64_t *why);
bool vma_set_input(uint64_t job, uint64_t i, uint64_t *why);
bool vma_set_output(uint64_t job, uint64_t *why);
bool vma_downstream(uint64_t job, uint64_t *status);
bool vma_stop(uint64_t job, uint64_t i, uint64_t status);
bool vma_queued(uint64_t job, uint64_t i, uint64_t *samples);
bool vma_consume(uint64_t job, uint64_t i, uint64_t samples, uint64_t *why);
bool vma_use_clock(uint64_t job, uint64_t index);
bool vma_describe_input(uint64_t job, uint64_t index);
bool vma_describe_output(uint64_t job);
bool vma_allocate_frame(uint64_t job, uint64_t samples, uint64_t clock, uint64_t *raw, uint64_t *why);
bool vma_frame_layout(uint64_t job, uint64_t raw, uint64_t *why);
bool vma_copy_input(uint64_t job, uint64_t raw, uint64_t i, uint64_t offset, uint64_t *width, uint64_t *why);
bool vma_release_input(uint64_t job, uint64_t i);
bool vma_release_output(uint64_t raw);
bool vma_send_output(uint64_t job, uint64_t raw, uint64_t *why);
bool vma_acknowledge(uint64_t job, uint64_t i, uint64_t *status, uint64_t *pts);
bool vma_publish(uint64_t job, uint64_t status, uint64_t pts);
bool vma_wanted(uint64_t job);
bool vma_request(uint64_t job, uint64_t i);

#endif
