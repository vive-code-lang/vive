/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

typedef struct QtChanInput {
    AVFormatContext *format;
    AVIOContext *pb;
    AVChannelLayout *layout;
} QtChanInput;

static QtChanInput *qt_chan_input(uint64_t io) { return (QtChanInput *)(uintptr_t)io; }

bool ff_vive_qt_chan_be(uint64_t io, uint64_t *word)
{
    *word = avio_rb32(qt_chan_input(io)->pb);
    return true;
}

bool ff_vive_qt_chan_le(uint64_t io, uint64_t *word)
{
    *word = avio_rl32(qt_chan_input(io)->pb);
    return true;
}

bool ff_vive_qt_chan_eof(uint64_t io, uint64_t *eof)
{
    *eof = qt_chan_input(io)->pb->eof_reached;
    return true;
}

bool ff_vive_qt_chan_skip(uint64_t io, uint64_t bytes)
{
    avio_skip(qt_chan_input(io)->pb, bytes);
    return true;
}

bool ff_vive_qt_chan_count(uint64_t io, uint64_t *count)
{
    *count = qt_chan_input(io)->layout->nb_channels;
    return true;
}

bool ff_vive_qt_chan_set_count(uint64_t io, uint64_t count)
{
    qt_chan_input(io)->layout->nb_channels = count;
    return true;
}

bool ff_vive_qt_chan_uninit(uint64_t io)
{
    av_channel_layout_uninit(qt_chan_input(io)->layout);
    return true;
}

bool ff_vive_qt_chan_custom(uint64_t io, uint64_t count, uint64_t *result)
{
    *result = av_channel_layout_custom_init(qt_chan_input(io)->layout, count);
    return true;
}

bool ff_vive_qt_chan_id(uint64_t io, uint64_t index, uint64_t id)
{
    qt_chan_input(io)->layout->u.map[index].id = id;
    return true;
}

bool ff_vive_qt_chan_from_mask(uint64_t io, uint64_t mask)
{
    av_channel_layout_from_mask(qt_chan_input(io)->layout, mask);
    return true;
}

bool ff_vive_qt_chan_retype(uint64_t io, uint64_t *result)
{
    *result = av_channel_layout_retype(qt_chan_input(io)->layout, 0, AV_CHANNEL_LAYOUT_RETYPE_FLAG_CANONICAL);
    return true;
}

bool ff_vive_qt_chan_diagnostic(uint64_t io, uint64_t what, uint64_t a, uint64_t b, uint64_t c)
{
    AVFormatContext *s = qt_chan_input(io)->format;
    switch (what) {
    case 0:
        av_log(s, AV_LOG_DEBUG, "chan: layout=%"PRIu32" bitmap=%"PRIu32" num_descr=%"PRIu32"\n",
               (uint32_t)a, (uint32_t)b, (uint32_t)c);
        break;
    case 1:
        av_log(s, AV_LOG_ERROR, "got %"PRIu32" channel descriptions when at least %d were needed\n",
               (uint32_t)a, (int)b);
        break;
    case 2:
        av_log(s, c ? AV_LOG_ERROR : AV_LOG_WARNING,
               "got %"PRIu32" channel descriptions when number of channels is %d\n", (uint32_t)a, (int)b);
        break;
    case 3:
        av_log(s, AV_LOG_WARNING, "capping channel descriptions to the number of channels\n");
        break;
    case 4:
        av_log(s, AV_LOG_ERROR, "reached EOF while reading channel layout\n");
        break;
    case 5:
        av_log(s, AV_LOG_WARNING,
               "ignoring channel layout bitmap with %d channels because number of channels is %d\n", (int)a, (int)b);
        break;
    case 6:
        av_log(s, AV_LOG_WARNING, "ignoring layout tag with %d channels because number of channels is %d\n",
               (int)a, (int)b);
        break;
    }
    return true;
}

int ff_mov_read_chan(AVFormatContext *s, AVIOContext *pb, AVStream *st, int64_t size)
{
    QtChanInput io = { s, pb, &st->codecpar->ch_layout };
    uint64_t result;
    return vive_qt_chan_read((uintptr_t)&io, size, s->strict_std_compliance >= FF_COMPLIANCE_STRICT,
                             AVERROR_INVALIDDATA, &result) ? (int)result : AVERROR_INVALIDDATA;
}
