/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

bool ff_vive_rg_writer_row(uint64_t catalog, uint64_t index, uint64_t *id, uint64_t *pointer)
{
    const AVCodecGuid *table = (const AVCodecGuid *)(uintptr_t)catalog;
    *id = table[index].id;
    *pointer = (uintptr_t)&table[index].guid;
    return true;
}

bool ff_vive_rg_emit(uint64_t io, const uint8_t *data, size_t len)
{
    avio_write((AVIOContext *)(uintptr_t)io, data, len);
    return true;
}

void ff_put_guid(AVIOContext *s, const ff_asf_guid *guid)
{
    vive_riff_guid_write((uintptr_t)s, *guid, sizeof(*guid));
}

const ff_asf_guid *ff_get_codec_guid(enum AVCodecID codec, const AVCodecGuid *table)
{
    uint64_t pointer;
    return vive_riff_guid_find((uintptr_t)table, codec, &pointer)
           ? (const ff_asf_guid *)(uintptr_t)pointer : NULL;
}
