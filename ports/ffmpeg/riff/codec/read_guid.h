/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"
#include "libavutil/intreadwrite.h"

bool ff_vive_rg_reader_id(uint64_t catalog, uint64_t index, uint64_t *id)
{
    const AVCodecGuid *table = (const AVCodecGuid *)(uintptr_t)catalog;
    *id = table[index].id;
    return true;
}

bool ff_vive_rg_reader_words(uint64_t catalog, uint64_t index, uint64_t *low, uint64_t *high)
{
    const AVCodecGuid *table = (const AVCodecGuid *)(uintptr_t)catalog;
    *low = AV_RL64(table[index].guid);
    *high = AV_RL64(table[index].guid + 8);
    return true;
}

int ff_get_guid(AVIOContext *s, ff_asf_guid *g)
{
    int ret = ffio_read_size(s, *g, sizeof(*g));
    uint64_t result;
    return vive_riff_guid_read_result(*g, sizeof(*g), ret, &result) ? (int)result : AVERROR_INVALIDDATA;
}

enum AVCodecID ff_codec_guid_get_id(const AVCodecGuid *table, ff_asf_guid guid)
{
    uint64_t id;
    return vive_riff_guid_codec((uintptr_t)table, guid, sizeof(ff_asf_guid), &id) ? id : AV_CODEC_ID_NONE;
}
