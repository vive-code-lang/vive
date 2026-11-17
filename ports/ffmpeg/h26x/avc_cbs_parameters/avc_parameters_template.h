/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <avc_parameters_adapter.h>

#ifdef READ
#define AVCPS_CURSOR gb
#else
#define AVCPS_CURSOR pb
#endif

static int FUNC(param_header)(AVCParamJob *j, void *object, unsigned valid)
{
    return FUNC(nal_unit_header)(j->io.ctx, j->io.AVCPS_CURSOR, object, valid);
}

static int FUNC(param_trail)(AVCParamJob *j)
{
    return FUNC(rbsp_trailing_bits)(j->io.ctx, j->io.AVCPS_CURSOR);
}

#define AVCPS_SET(function, type, title)                                         \
static int FUNC(function)(CodedBitstreamContext *ctx, RWContext *rw, type *set)   \
{                                                                                \
    AVCParamJob j = { .io = { .ctx = ctx, .AVCPS_CURSOR = rw }, .heading = title,\
                      .header = FUNC(param_header), .trail = FUNC(param_trail) }; \
    return vive_avcps_##function((uintptr_t)&j, (uintptr_t)set) ? 0 : j.io.error; \
}
AVCPS_SET(sps, H264RawSPS, "Sequence Parameter Set")
AVCPS_SET(sps_extension, H264RawSPSExtension, "Sequence Parameter Set Extension")
AVCPS_SET(pps, H264RawPPS, "Picture Parameter Set")
#undef AVCPS_SET
#undef AVCPS_CURSOR
