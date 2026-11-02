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
#endif
