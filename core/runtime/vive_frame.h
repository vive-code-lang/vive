/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FRAME_H
#define VIVE_FRAME_H

#include "vive_buffers.h"

/* Exclusive caller-owned storage for snapshots whose checked owner header
   stays fixed throughout the call. Zero initialization creates an empty workspace. */
typedef struct {
    uint64_t *data;
    size_t capacity;
    void (*release)(void *);
} vv_word_workspace;

static inline void vv_word_workspace_dispose(vv_word_workspace *workspace) {
    if (workspace->release) workspace->release(workspace->data);
    const vv_word_workspace empty = {NULL, 0, NULL};
    *workspace = empty;
}

#ifndef __cplusplus
#include "runtime.h"

/* A receipt follows its owner through records, containers and call frames. */
static inline void vv_issue_owner(struct vive_row *row, vv_owner *owner) {
#ifdef VV_OBSERVE_OWNERS
    owner->issued = true;
    owner->bank = row->bank;
    owner->epoch = row->next;
#else
    (void)owner;
#endif
    vive_issue(row);
}

static inline void vv_workspace_free(void *data) { VV_FREE(data); }

#if defined(__GNUC__)
__attribute__((cold))
#endif
static inline uint64_t *vv_workspace_grow(vv_word_workspace *workspace, size_t count) {
    uint64_t *next = vv_allocation_result(VV_MALLOC(count * sizeof *next));
    if (next) {
        vv_word_workspace_dispose(workspace);
        *workspace = (vv_word_workspace){.data = next, .capacity = count, .release = vv_workspace_free};
    }
    return next;
}

static inline bool vv_workspace_snapshot(vv_owner *out, vv_word_workspace *workspace,
                                         const uint64_t *source, size_t count) {
    if (!workspace || count > SIZE_MAX / sizeof *source) return false;
    uint64_t *data = workspace->data;
    if (count > workspace->capacity) {
        data = vv_workspace_grow(workspace, count);
        if (!data) return false;
    }
    vv_copy_disjoint_elements(data, source, count, sizeof *source);
    *out = (vv_owner){.data = data, .len = count};
    return true;
}

/* The input is the first owner issued in bank zero. An unbanked worker
   observes only the allocation decision and (in a traced build) its receipt. */
static inline bool vv_copy_entry_owner(vv_owner *out, const uint64_t *words, size_t count) {
    if (!vv_admits_allocation(0, 0) || !vv_owner_from(out, words, count)) return false;
#ifdef VV_OBSERVE_OWNERS
    out->issued = true;
#endif
    return true;
}
#endif /* !__cplusplus */
#endif
