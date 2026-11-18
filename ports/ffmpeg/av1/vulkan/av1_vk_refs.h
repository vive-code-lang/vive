/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveVkAV1Refs {
    AVCodecContext *avctx;
    AV1DecContext *s;
    AV1VulkanDecodePicture *picture;
} ViveVkAV1Refs;

bool ff_vive_av1_vk_stored(uint64_t key, uint64_t index, uint64_t *present, uint64_t *slot)
{
    ViveVkAV1Refs *j = (void *)(uintptr_t)key;
    const AV1VulkanDecodePicture *p = j->s->ref[index].hwaccel_picture_private;
    *present = !!p;
    *slot = p ? p->frame_id : 0;
    return true;
}

bool ff_vive_av1_vk_assign(uint64_t key, uint64_t slot)
{
    ViveVkAV1Refs *j = (void *)(uintptr_t)key;
    j->picture->frame_id = slot;
    j->picture->frame_id_set = 1;
    return true;
}

bool ff_vive_av1_vk_bias(uint64_t key, uint64_t mask)
{
    ViveVkAV1Refs *j = (void *)(uintptr_t)key;
    j->picture->ref_frame_sign_bias_mask = mask;
    return true;
}

bool ff_vive_av1_vk_named(uint64_t key, uint64_t name, uint64_t *index, uint64_t *present, uint64_t *slot)
{
    ViveVkAV1Refs *j = (void *)(uintptr_t)key;
    *index = j->s->cur_frame.raw_frame_header->ref_frame_idx[name];
    const AV1Frame *ref = &j->s->ref[*index];
    const AV1VulkanDecodePicture *driver = ref->hwaccel_picture_private;
    *present = !!ref->f;
    *slot = ref->f ? driver->frame_id : 0;
    return true;
}

bool ff_vive_av1_vk_prepare_ref(uint64_t key, uint64_t index, uint64_t pos, uint64_t *status)
{
    ViveVkAV1Refs *j = (void *)(uintptr_t)key;
    AV1VulkanDecodePicture *p = j->picture;
    const AV1Frame *ref = &j->s->ref[index];
    *status = vk_av1_fill_pict(j->avctx, &p->ref_src[pos], &p->vp.ref_slots[pos], &p->vp.refs[pos],
                               &p->std_refs[pos], &p->vkav1_refs[pos], ref, 0, 0, ref->order_hints);
    return true;
}

bool ff_vive_av1_vk_current(uint64_t key, uint64_t grain, uint64_t *status)
{
    ViveVkAV1Refs *j = (void *)(uintptr_t)key;
    AV1VulkanDecodePicture *p = j->picture;
    *status = vk_av1_fill_pict(j->avctx, NULL, &p->vp.ref_slot, &p->vp.ref, &p->std_ref,
                               &p->vkav1_ref, &j->s->cur_frame, 1, grain, NULL);
    return true;
}
