/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_CONTENT_H
#define VIVE_CBS_CONTENT_H
#include "cbs_instance.h"

#define CBS_CONTENT_CANDIDATE VIVE_CBS_HOST(content_candidate)
#define CBS_CONTENT_SHAPE VIVE_CBS_HOST(content_shape)
#define CBS_CONTENT_EXCLUSIVE VIVE_CBS_HOST(content_exclusive)
#define CBS_CONTENT_ALLOCATE VIVE_CBS_HOST(content_allocate)
#define CBS_CONTENT_COPY VIVE_CBS_HOST(content_copy)
#define CBS_CONTENT_CLEAR_REF VIVE_CBS_HOST(content_clear_ref)
#define CBS_CONTENT_SOURCE_REF VIVE_CBS_HOST(content_source_ref)
#define CBS_CONTENT_RETAIN_REF VIVE_CBS_HOST(content_retain_ref)
#define CBS_CONTENT_RELEASE_REF VIVE_CBS_HOST(content_release_ref)
#define CBS_CONTENT_ROLLBACK VIVE_CBS_HOST(content_rollback)
#define CBS_CONTENT_CUSTOM_CLONE VIVE_CBS_HOST(content_custom_clone)
#define CBS_CONTENT_PUBLISH VIVE_CBS_HOST(content_publish)
#define CBS_CONTENT_RELEASE_PREVIOUS VIVE_CBS_HOST(content_release_previous)

bool CBS_CONTENT_CANDIDATE(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool CBS_CONTENT_SHAPE(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool CBS_CONTENT_EXCLUSIVE(uint64_t);
bool CBS_CONTENT_ALLOCATE(uint64_t, uint64_t);
bool CBS_CONTENT_COPY(uint64_t);
bool CBS_CONTENT_CLEAR_REF(uint64_t, uint64_t);
bool CBS_CONTENT_SOURCE_REF(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool CBS_CONTENT_RETAIN_REF(uint64_t, uint64_t);
bool CBS_CONTENT_RELEASE_REF(uint64_t, uint64_t);
bool CBS_CONTENT_ROLLBACK(uint64_t);
bool CBS_CONTENT_CUSTOM_CLONE(uint64_t, uint64_t *);
bool CBS_CONTENT_PUBLISH(uint64_t);
bool CBS_CONTENT_RELEASE_PREVIOUS(uint64_t);

bool VIVE_CBS_ROOT(content_matches)(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(content_release)(uint64_t, uint64_t);
bool VIVE_CBS_ROOT(content_acquire)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
