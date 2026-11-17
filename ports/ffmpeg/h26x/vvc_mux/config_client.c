/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavformat/vvc.h"

static int mux_record(AVIOContext *pb, const uint8_t *data, int size, int mode)
{
    static const int completeness[] = { 0, 1, 2, 255 };
    return ff_isom_write_vvcc(pb, data, size, completeness[mode]);
}

#define MUX_SAMPLE ff_vvc_annexb2mp4
#define MUX_SAMPLE_BUFFER ff_vvc_annexb2mp4_buf
#include "../mux_probe.h"
