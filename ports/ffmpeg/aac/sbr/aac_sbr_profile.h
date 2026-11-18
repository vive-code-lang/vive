/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AAC_SBR_PROFILE_H
#define FF_VIVE_AAC_SBR_PROFILE_H
#include <vive_aac_sbr.h>
#if USE_FIXED
#define SBR_HOST(name) ff_vive_sbr_fixed_##name
#define SBR_ROOT(name) vive_aac_sbr_##name##_fixed
typedef AVFixedDSPContext FFViveSBRVectorDSP;
#else
#define SBR_HOST(name) ff_vive_sbr_float_##name
#define SBR_ROOT(name) vive_aac_sbr_##name##_float
typedef AVFloatDSPContext FFViveSBRVectorDSP;
#endif
#define SBR_HOST_OPERATION(name, ...) \
    bool SBR_HOST(name)(uint64_t handle, __VA_ARGS__); \
    bool SBR_HOST(name)(uint64_t handle, __VA_ARGS__)
#define SBR_HOST_ACTION(name) \
    bool SBR_HOST(name)(uint64_t handle); \
    bool SBR_HOST(name)(uint64_t handle)
#endif
