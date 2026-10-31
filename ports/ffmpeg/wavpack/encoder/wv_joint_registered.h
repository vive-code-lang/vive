/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

typedef struct WvPlaneSlot {
    int32_t **data;
    int *size;
} WvPlaneSlot;

bool ff_vive_wv_slot_resize(uint64_t handle, uint64_t bytes,
                            uint64_t *address, uint64_t *capacity)
{
    WvPlaneSlot *slot = (void *)(uintptr_t)handle;
    int32_t *plane = *slot->data;
    unsigned size = *slot->size;
    *slot->data = NULL;
    *slot->size = 0;
    av_fast_padded_malloc(&plane, &size, bytes);
    *address = (uintptr_t)plane;
    *capacity = size;
    return true;
}

bool ff_vive_wv_slot_install(uint64_t handle, uint64_t address, uint64_t capacity)
{
    WvPlaneSlot *slot = (void *)(uintptr_t)handle;
    *slot->data = (int32_t *)(uintptr_t)address;
    *slot->size = capacity;
    return true;
}

typedef struct WvJointJob {
    WavPackEncodeContext *s;
    const int32_t *left, *right;
} WvJointJob;

bool ff_vive_wv_joint_transform(uint64_t handle, uint64_t samples)
{
    WvJointJob *job = (void *)(uintptr_t)handle;
    WavPackEncodeContext *s = job->s;
    return vive_wv_joint_samples((const uint8_t *)job->left, s->samples_size[0],
                                 (const uint8_t *)job->right, s->samples_size[1],
                                 (uint8_t *)s->js_left, s->js_left_size,
                                 (uint8_t *)s->js_right, s->js_right_size,
                                 samples, HAVE_BIGENDIAN);
}

static int wv_prepare_stereo(WavPackEncodeContext *s, const int32_t *left,
                             const int32_t *right, int samples)
{
    WvJointJob job = {s, left, right};
    WvPlaneSlot delta = {&s->js_left, &s->js_left_size};
    WvPlaneSlot mid = {&s->js_right, &s->js_right_size};
    uint64_t status;
    return vive_wv_prepare_joint((uintptr_t)&job, (uintptr_t)&delta, (uintptr_t)&mid,
                                 samples, AVERROR(EINVAL), AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
