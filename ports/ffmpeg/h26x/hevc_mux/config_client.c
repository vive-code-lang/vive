/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavformat/hevc.h"

static int mux_record(AVIOContext *pb, const uint8_t *data, int size, int mode)
{
    return mode < 2 ? ff_isom_write_hvcc(pb, data, size, mode & 1, NULL) :
                      ff_isom_write_lhvc(pb, data, size, mode & 1, NULL);
}

#define MUX_SAMPLE ff_hevc_annexb2mp4
#define MUX_SAMPLE_BUFFER ff_hevc_annexb2mp4_buf
#include "../mux_probe.h"
