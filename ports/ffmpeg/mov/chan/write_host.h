/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

bool ff_vive_qt_chan_put32(uint64_t io, uint64_t value)
{
    avio_wb32((AVIOContext *)(uintptr_t)io, value);
    return true;
}

void ff_mov_write_chan(AVIOContext *pb, int64_t channel_layout)
{
    vive_qt_chan_write((uintptr_t)pb, channel_layout);
}
