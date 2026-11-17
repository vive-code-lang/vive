/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <avc_slice_adapter.h>
#ifdef READ
#define AVCS_CURSOR gb
#else
#define AVCS_CURSOR pb
#endif
static int FUNC(slice_nal_header)(AVCSliceSyntax *j, unsigned mask)
{
    return FUNC(nal_unit_header)(j->io.ctx, j->io.AVCS_CURSOR, &j->slice->nal_unit_header, mask);
}

static int FUNC(slice_header)(CodedBitstreamContext *ctx, RWContext *rw, H264RawSliceHeader *current)
{
    AVCSliceSyntax j = { .io = { .ctx = ctx, .AVCS_CURSOR = rw }, .slice = current,
                         .header = FUNC(slice_nal_header) };
    return vive_avcs_slice_header((uintptr_t)&j) ? 0 : j.io.error;
}
#undef AVCS_CURSOR
