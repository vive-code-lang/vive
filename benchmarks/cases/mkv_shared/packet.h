/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* The bounded host retains the packet fields, reference transfer and aligned
   allocations used by these payload-only cases. The registered FFmpeg adapter
   and the complete native packet/side-data ABI remain in the historical study. */
typedef struct MkvBuffer {
    uint8_t *data;
    size_t size;
    uint32_t references;
    bool refuse_share;
} MkvBuffer;
typedef struct MkvRef { MkvBuffer *buffer; uint8_t *data; size_t size; } MkvRef;
typedef struct MkvPacket {
    MkvRef *buf;
    int64_t pts, dts;
    uint8_t *data;
    int32_t size, track, flags;
    void *side_data;
    int32_t side_data_count;
    int64_t duration, position;
    void *opaque;
    MkvRef *opaque_ref;
    int32_t timebase_num, timebase_den;
} MkvPacket;
typedef struct MkvNode { struct MkvNode *next; MkvPacket packet; } MkvNode;

static inline void *mkv_memory(size_t size) {
    return aligned_alloc(64, (size + 63) & ~(size_t)63);
}

static inline MkvRef *mkv_adopt(uint8_t *data, size_t size) {
    MkvBuffer *buffer = (MkvBuffer *)mkv_memory(sizeof *buffer);
    if (!buffer) return NULL;
    MkvRef *ref = (MkvRef *)mkv_memory(sizeof *ref);
    if (!ref) { free(buffer); return NULL; }
    buffer->data = data;
    buffer->size = size;
    buffer->references = 1;
    buffer->refuse_share = false;
    ref->buffer = buffer;
    ref->data = data;
    ref->size = size;
    return ref;
}

static inline MkvRef *mkv_hold(const MkvRef *original) {
    if (original->buffer->refuse_share) return NULL;
    MkvRef *ref = (MkvRef *)mkv_memory(sizeof *ref);
    if (!ref) return NULL;
    *ref = *original;
    __atomic_fetch_add(&ref->buffer->references, 1u, __ATOMIC_RELAXED);
    return ref;
}

static inline void mkv_drop(MkvRef *ref) {
    if (!ref) return;
    if (__atomic_fetch_sub(&ref->buffer->references, 1u, __ATOMIC_ACQ_REL) == 1) {
        free(ref->buffer->data);
        free(ref->buffer);
    }
    free(ref);
}

static inline void mkv_empty(MkvPacket *packet) {
    memset(packet, 0, sizeof *packet);
    packet->pts = packet->dts = INT64_MIN;
    packet->position = -1;
    packet->timebase_den = 1;
}

static inline void mkv_move(MkvPacket *to, MkvPacket *from) {
    *to = *from;
    mkv_empty(from);
}

#ifdef __cplusplus
extern "C" {
#endif
bool vmqd_allocate(uint64_t *);
bool vmqd_cancel(uint64_t);
bool vmqd_fill(uint64_t, uint64_t, uint64_t *);
bool vmqd_link(uint64_t, uint64_t);
bool vmqd_take(uint64_t, uint64_t, uint64_t *);
bool vmqd_release(uint64_t, uint64_t *);
bool vmkf_share(uint64_t, uint64_t *);
bool vmkf_adopt(uint64_t, uint64_t, uint64_t *);
bool vmkf_free(uint64_t);
#ifdef __cplusplus
}
#endif
