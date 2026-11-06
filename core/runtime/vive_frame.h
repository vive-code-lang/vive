/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FRAME_H
#define VIVE_FRAME_H

#include "runtime.h"
#include "vive_core.h"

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

/* The input is the first owner issued in bank zero. An unbanked worker
   observes only the allocation decision and (in a traced build) its receipt. */
static inline bool vv_copy_entry_owner(vv_owner *out, const uint64_t *words, size_t count) {
    if (!vv_admits_allocation(0, 0) || !vv_owner_from(out, words, count)) return false;
#ifdef VV_OBSERVE_OWNERS
    out->issued = true;
#endif
    return true;
}
#endif
