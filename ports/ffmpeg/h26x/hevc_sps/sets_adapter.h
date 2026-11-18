/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_HEVC_SPS_LOCAL
#include VIVE_HEVC_SPS_LOCAL
#else
#include <vive_hevc_sps.h>
#endif

static inline HEVCParamSets *vive_sets(uint64_t store) { return (HEVCParamSets *)(uintptr_t)store; }

bool ff_vive_sets_sequence(uint64_t store, uint64_t id, uint64_t *present, uint64_t *parent)
{
    const HEVCSPS *sps = vive_sets(store)->sps_list[id];
    *present = !!sps;
    *parent = sps ? sps->vps_id : 0;
    return true;
}

bool ff_vive_sets_picture(uint64_t store, uint64_t id, uint64_t *present, uint64_t *parent)
{
    const HEVCPPS *pps = vive_sets(store)->pps_list[id];
    *present = !!pps;
    *parent = pps ? pps->sps_id : 0;
    return true;
}

bool ff_vive_sets_video(uint64_t store, uint64_t id, uint64_t *present)
{
    *present = !!vive_sets(store)->vps_list[id];
    return true;
}

#define VIVE_UNREF(name, array)                          \
    bool ff_vive_sets_drop_##name(uint64_t store, uint64_t id) \
    { av_refstruct_unref(&vive_sets(store)->array[id]); return true; }
VIVE_UNREF(sequence, sps_list)
VIVE_UNREF(picture, pps_list)
VIVE_UNREF(video, vps_list)
#undef VIVE_UNREF

static void remove_vps(HEVCParamSets *ps, int id)
{
    vive_hevc_forget_vps((uintptr_t)ps, id);
}
