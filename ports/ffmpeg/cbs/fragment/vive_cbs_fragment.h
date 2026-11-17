/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_FRAGMENT_H
#define VIVE_CBS_FRAGMENT_H
#include "cbs_instance.h"

#define CBF_ALLOCATE      VIVE_CBS_HOST(frag_allocate)
#define CBF_COPY          VIVE_CBS_HOST(frag_copy)
#define CBF_INSTALL       VIVE_CBS_HOST(frag_install)
#define CBF_SHIFT         VIVE_CBS_HOST(frag_shift)
#define CBF_INITIALIZE    VIVE_CBS_HOST(frag_initialize)
#define CBF_COUNT         VIVE_CBS_HOST(frag_count)
#define CBF_BORROW_DATA   VIVE_CBS_HOST(frag_borrow_data)
#define CBF_OWN_DATA      VIVE_CBS_HOST(frag_own_data)
#define CBF_FREE_BYTES    VIVE_CBS_HOST(frag_free_bytes)
#define CBF_DROP_PENDING  VIVE_CBS_HOST(frag_drop_pending)
#define CBF_KEEP_CONTENT  VIVE_CBS_HOST(frag_keep_content)
#define CBF_STORE_CONTENT VIVE_CBS_HOST(frag_store_content)
#define CBF_STORE_DATA    VIVE_CBS_HOST(frag_store_data)
#define CBF_RELEASE_ROW   VIVE_CBS_HOST(frag_release_row)
#define CBF_RELEASE_DATA  VIVE_CBS_HOST(frag_release_data)
#define CBF_RELEASE_ARRAY VIVE_CBS_HOST(frag_release_array)
#define CBF_DISCARDED     VIVE_CBS_HOST(frag_discarded)

bool CBF_ALLOCATE(uint64_t, uint64_t);
bool CBF_COPY(uint64_t, uint64_t, uint64_t, uint64_t);
bool CBF_INSTALL(uint64_t, uint64_t);
bool CBF_SHIFT(uint64_t, uint64_t, uint64_t, uint64_t);
bool CBF_INITIALIZE(uint64_t, uint64_t);
bool CBF_COUNT(uint64_t, uint64_t);
bool CBF_BORROW_DATA(uint64_t);
bool CBF_OWN_DATA(uint64_t);
bool CBF_FREE_BYTES(uint64_t);
bool CBF_DROP_PENDING(uint64_t);
bool CBF_KEEP_CONTENT(uint64_t);
bool CBF_STORE_CONTENT(uint64_t, uint64_t);
bool CBF_STORE_DATA(uint64_t, uint64_t);
bool CBF_RELEASE_ROW(uint64_t, uint64_t);
bool CBF_RELEASE_DATA(uint64_t);
bool CBF_RELEASE_ARRAY(uint64_t);
bool CBF_DISCARDED(uint64_t, uint64_t, uint64_t *);

bool VIVE_CBS_ROOT(frag_plan)(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool VIVE_CBS_ROOT(frag_insert)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool VIVE_CBS_ROOT(frag_delete)(uint64_t, uint64_t, uint64_t);
bool VIVE_CBS_ROOT(frag_reset)(uint64_t, uint64_t, uint64_t);
bool VIVE_CBS_ROOT(frag_discard)(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
