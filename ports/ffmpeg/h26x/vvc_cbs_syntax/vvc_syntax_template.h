/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vvc_syntax_adapter.h>
#ifdef READ
#define VVS_CURSOR gb
#else
#define VVS_CURSOR pb
#endif
#define VVS_JOB VVCSyntax j = { .io = { .ctx = ctx, .VVS_CURSOR = rw } }
#define VVS_RESULT(call) ((call) ? 0 : j.io.error)
static int FUNC(rbsp_trailing_bits)(CodedBitstreamContext *ctx, RWContext *rw)
{
    VVS_JOB;
    return VVS_RESULT(vive_vvcsyn_alignment((uintptr_t)&j, 0));
}
static int FUNC(byte_alignment)(CodedBitstreamContext *ctx, RWContext *rw)
{
    VVS_JOB;
    return VVS_RESULT(vive_vvcsyn_alignment((uintptr_t)&j, 1));
}
static int FUNC(nal_unit_header)(CodedBitstreamContext *ctx, RWContext *rw, H266RawNALUnitHeader *header,
                                 int expected)
{
    VVS_JOB;
    return VVS_RESULT(vive_vvcsyn_header((uintptr_t)&j, (uintptr_t)header, (int64_t)expected));
}
static int FUNC(profile_tier_level)(CodedBitstreamContext *ctx, RWContext *rw, H266RawProfileTierLevel *tier,
                                    int present, int max_sublayer)
{
    VVS_JOB;
    return VVS_RESULT(vive_vvcsyn_tier((uintptr_t)&j, (uintptr_t)tier, present, (int64_t)max_sublayer));
}
static int FUNC(extension_data)(CodedBitstreamContext *ctx, RWContext *rw, H266RawExtensionData *ext)
{
    VVS_JOB;
    return VVS_RESULT(vive_vvcsyn_ext((uintptr_t)&j, (uintptr_t)ext));
}
#define VVS_AUX(name, type, kind) \
static int FUNC(name)(CodedBitstreamContext *ctx, RWContext *rw, type *obj) { \
    VVS_JOB; return VVS_RESULT(vive_vvcsyn_aux((uintptr_t)&j, (uintptr_t)obj, kind)); \
}
VVS_AUX(opi, H266RawOPI, VVC_OPI_NUT)
VVS_AUX(dci, H266RawDCI, VVC_DCI_NUT)
VVS_AUX(aud, H266RawAUD, VVC_AUD_NUT)
VVS_AUX(ph, H266RawPH, VVC_PH_NUT)
static int FUNC(sei)(CodedBitstreamContext *ctx, RWContext *rw, H266RawSEI *obj, int prefix)
{
    VVS_JOB;
    return VVS_RESULT(vive_vvcsyn_aux((uintptr_t)&j, (uintptr_t)obj, prefix ? VVC_PREFIX_SEI_NUT : VVC_SUFFIX_SEI_NUT));
}
#undef VVS_AUX
#undef VVS_RESULT
#undef VVS_JOB
#undef VVS_CURSOR
