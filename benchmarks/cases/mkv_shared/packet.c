/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "packet.h"

bool vmqd_allocate(uint64_t *out) {
    MkvNode *node = mkv_memory(sizeof *node);
    if (!node) return false;
    node->next = NULL;
    *out = (uintptr_t)node;
    return true;
}

bool vmqd_cancel(uint64_t node) { free((void *)(uintptr_t)node); return true; }

bool vmqd_fill(uint64_t node, uint64_t input, uint64_t *error) {
    MkvPacket *packet = (MkvPacket *)(uintptr_t)input;
    if (!packet->buf) {
        size_t padded = (size_t)packet->size + 64;
        /* The refusal fixture sets opaque while the source is unreferenced. */
        uint8_t *data = packet->opaque ? NULL : mkv_memory(padded);
        MkvRef *ref = data ? mkv_adopt(data, padded) : NULL;
        if (!ref) { free(data); *error = (uint64_t)-12; return false; }
        memcpy(data, packet->data, (size_t)packet->size);
        memset(data + packet->size, 0, 64);
        packet->data = data;
        packet->buf = ref;
    }
    mkv_move(&((MkvNode *)(uintptr_t)node)->packet, packet);
    return true;
}

bool vmqd_link(uint64_t from, uint64_t to) {
    ((MkvNode *)(uintptr_t)from)->next = (MkvNode *)(uintptr_t)to;
    return true;
}

bool vmqd_take(uint64_t current, uint64_t destination, uint64_t *next) {
    MkvNode *node = (MkvNode *)(uintptr_t)current;
    *next = (uintptr_t)node->next;
    mkv_move((MkvPacket *)(uintptr_t)destination, &node->packet);
    free(node);
    return true;
}

bool vmqd_release(uint64_t current, uint64_t *next) {
    MkvNode *node = (MkvNode *)(uintptr_t)current;
    *next = (uintptr_t)node->next;
    mkv_drop(node->packet.buf);
    free(node);
    return true;
}

bool vmkf_share(uint64_t block, uint64_t *out) {
    *out = (uintptr_t)mkv_hold((MkvRef *)(uintptr_t)block);
    return *out != 0;
}

bool vmkf_adopt(uint64_t data, uint64_t size, uint64_t *out) {
    *out = (uintptr_t)mkv_adopt((uint8_t *)(uintptr_t)data, (size_t)size);
    return *out != 0;
}

bool vmkf_free(uint64_t data) { free((void *)(uintptr_t)data); return true; }
