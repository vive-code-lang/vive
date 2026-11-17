/* SPDX-License-Identifier: ISC */
#ifndef VIVE_FFMPEG_FAAN_ADAPTER_H
#define VIVE_FFMPEG_FAAN_ADAPTER_H
#include "libavutil/avassert.h"
#include "fdct_vive.h"

static void faan_block(int16_t *data, int fields)
{
    uint8_t workspace[64 * sizeof(float)];
    emms_c();
    av_assert0(vive_fdct_faan((uint8_t *)data, 128, workspace,
                              sizeof(workspace), fields, HAVE_BIGENDIAN));
}
void ff_faandct(int16_t *data) { faan_block(data, 0); }
void ff_faandct248(int16_t *data) { faan_block(data, 1); }
#endif
