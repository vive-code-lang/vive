/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after the two ISO registries in libavformat/mov_chan.c. */
#include "libavutil/intreadwrite.h"
#include "vive_chnl.h"

_Static_assert(sizeof(iso_ch_layout_map[0]) == 4 && sizeof(iso_channel_position[0]) == 4 &&
               offsetof(AVChannelCustom, id) == 0, "ISO channel registry and row ABI");

typedef struct ViveChnlReader {
    AVFormatContext *format;
    AVIOContext *pb;
} ViveChnlReader;

bool ff_vive_chnl_layout_log(uint64_t io, uint64_t config)
{
    ViveChnlReader *reader = (ViveChnlReader *)(uintptr_t)io;
    av_log(reader->format, AV_LOG_TRACE, "'chnl' layout %d\n", (int)config);
    return true;
}

bool ff_vive_chnl_field(uint64_t io, uint64_t width, uint64_t *value)
{
    AVIOContext *pb = ((ViveChnlReader *)(uintptr_t)io)->pb;
    *value = width == 8 ? avio_rb64(pb) : avio_r8(pb);
    return true;
}

bool ff_vive_chnl_skip_coordinates(uint64_t io)
{
    avio_skip(((ViveChnlReader *)(uintptr_t)io)->pb, 3);
    return true;
}

int ff_vive_chnl_read(AVFormatContext *s, AVIOContext *pb, AVStream *st)
{
    const int channels = st->codecpar->ch_layout.nb_channels;
    AVChannelLayout layout = {0};
    uint8_t local_warnings[64], *warnings = local_warnings;
    ViveChnlReader reader = {s, pb};
    uint32_t header = avio_rb32(pb);
    uint64_t present, objects, diag;
    int ret;

    if (channels > FF_ARRAY_ELEMS(local_warnings) && !(warnings = av_malloc(channels)))
        return AVERROR(ENOMEM);
    if (channels > 0 && (ret = av_channel_layout_custom_init(&layout, channels)) < 0)
        goto done;
    if (!vive_mp4_chnl_read((uintptr_t)&reader, header, (const uint8_t *)iso_ch_layout_map, sizeof(iso_ch_layout_map),
                            (const uint8_t *)iso_channel_position, sizeof(iso_channel_position),
                            (uint8_t *)layout.u.map, (size_t)channels * sizeof(AVChannelCustom),
                            warnings, channels, channels, sizeof(AVChannelCustom), HAVE_BIGENDIAN,
                            AV_CHAN_UNKNOWN, &present, &objects, &diag)) {
        if (header)
            av_log(s, AV_LOG_ERROR, "Unsupported 'chnl' box with version %d, flags: %#x",
                   header >> 24, header & 0xffffff);
        ret = AVERROR_INVALIDDATA;
        goto done;
    }
    for (uint64_t i = 0; i < diag; i++)
        av_log(s, AV_LOG_WARNING, "speaker position %d is not implemented\n", warnings[i]);
    if (objects < 256)
        av_log(s, AV_LOG_TRACE, "'chnl' with object_count %"PRIu64"\n", objects);
    if (present) {
        ret = av_channel_layout_retype(&layout, 0, AV_CHANNEL_LAYOUT_RETYPE_FLAG_CANONICAL);
        if (ret < 0)
            goto done;
        av_channel_layout_uninit(&st->codecpar->ch_layout);
        st->codecpar->ch_layout = layout;
        layout = (AVChannelLayout){0};
    }
    ret = 0;
done:
    av_channel_layout_uninit(&layout);
    if (warnings != local_warnings)
        av_free(warnings);
    return ret;
}

int ff_vive_chnl_write(AVFormatContext *s, AVIOContext *pb, const AVChannelLayout *layout)
{
    const int n = layout->nb_channels;
    enum AVChannel local_ids[64], *ids = local_ids;
    uint8_t local_atom[80], *atom = local_atom;
    size_t capacity = FFMAX(22, 14 + (size_t)n);
    uint64_t used;
    int ret;

    if (n > FF_ARRAY_ELEMS(local_ids) && !(ids = av_malloc_array(n, sizeof(*ids))))
        return AVERROR(ENOMEM);
    if (capacity > sizeof(local_atom) && !(atom = av_malloc(capacity))) {
        ret = AVERROR(ENOMEM);
        goto done;
    }
    for (int i = 0; i < n; i++)
        ids[i] = av_channel_layout_channel_from_index(layout, i);
    if (!vive_mp4_chnl_write((const uint8_t *)iso_ch_layout_map, sizeof(iso_ch_layout_map),
                             (const uint8_t *)iso_channel_position, sizeof(iso_channel_position),
                             (const uint8_t *)ids, (size_t)n * sizeof(*ids), atom, capacity,
                             n, HAVE_BIGENDIAN, &used)) {
        char desc[128];
        av_channel_layout_describe(layout, desc, sizeof(desc));
        av_log(s, AV_LOG_ERROR, "unsupported channel layout %s\n", desc);
        ret = AVERROR(EINVAL);
        goto done;
    }
    avio_write(pb, atom, used);
    ret = used;
done:
    if (atom != local_atom)
        av_free(atom);
    if (ids != local_ids)
        av_free(ids);
    return ret;
}
