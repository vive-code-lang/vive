/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

typedef struct QtChanAtom {
    AVFormatContext *format;
    AVIOContext *pb;
    const AVCodecParameters *par;
    uint32_t *descriptions;
} QtChanAtom;

static QtChanAtom *qt_chan_atom(uint64_t job) { return (QtChanAtom *)(uintptr_t)job; }

bool ff_vive_qt_emit_tell(uint64_t job, uint64_t *pos)
{
    *pos = avio_tell(qt_chan_atom(job)->pb);
    return true;
}

bool ff_vive_qt_emit_choose(uint64_t job, uint64_t *result, uint64_t *tag, uint64_t *mask)
{
    QtChanAtom *atom = qt_chan_atom(job);
    uint32_t chosen, bitmap;
    *result = ff_mov_get_channel_layout_tag(atom->par, &chosen, &bitmap, &atom->descriptions);
    *tag = chosen;
    *mask = bitmap;
    return true;
}

bool ff_vive_qt_emit_warning(uint64_t job)
{
    av_log(qt_chan_atom(job)->format, AV_LOG_WARNING, "not writing 'chan' tag due to lack of channel information\n");
    return true;
}

bool ff_vive_qt_emit_single(uint64_t job, uint64_t *made)
{
    QtChanAtom *atom = qt_chan_atom(job);
    atom->descriptions = av_malloc(sizeof(*atom->descriptions));
    *made = !!atom->descriptions;
    return true;
}

bool ff_vive_qt_emit_set(uint64_t job, uint64_t i, uint64_t label)
{
    qt_chan_atom(job)->descriptions[i] = label;
    return true;
}

bool ff_vive_qt_emit_label(uint64_t job, uint64_t i, uint64_t *label)
{
    *label = qt_chan_atom(job)->descriptions[i];
    return true;
}

bool ff_vive_qt_emit_channels(uint64_t job, uint64_t *count)
{
    *count = qt_chan_atom(job)->par->ch_layout.nb_channels;
    return true;
}

bool ff_vive_qt_emit_put32(uint64_t job, uint64_t number)
{
    avio_wb32(qt_chan_atom(job)->pb, number);
    return true;
}

bool ff_vive_qt_emit_free(uint64_t job)
{
    av_free(qt_chan_atom(job)->descriptions);
    return true;
}

bool ff_vive_qt_emit_seek(uint64_t job, uint64_t pos)
{
    avio_seek(qt_chan_atom(job)->pb, (int64_t)pos, SEEK_SET);
    return true;
}

static int mov_write_chan_tag(AVFormatContext *s, AVIOContext *pb, MOVTrack *track)
{
    QtChanAtom atom = { s, pb, track->par, NULL };
    uint64_t size;
    return vive_qt_chan_atom((uintptr_t)&atom, track->multichannel_as_mono != 0, track->mono_as_fc > 0,
                             AVERROR(ENOSYS), AVERROR(ENOMEM), &size) ? (int)size : AVERROR_INVALIDDATA;
}
