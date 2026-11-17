/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

typedef struct QtChanChoice {
    const AVChannelLayout *channels;
    uint32_t *tag, *mask;
    uint32_t **descriptions, *allocated;
} QtChanChoice;

static QtChanChoice *qt_chan_choice(uint64_t job) { return (QtChanChoice *)(uintptr_t)job; }

bool ff_vive_qt_choice_channel(uint64_t job, uint64_t index, uint64_t *id)
{
    *id = av_channel_layout_channel_from_index(qt_chan_choice(job)->channels, index);
    return true;
}

bool ff_vive_qt_choice_outputs(uint64_t job, uint64_t tag, uint64_t mask)
{
    QtChanChoice *choice = qt_chan_choice(job);
    *choice->tag = tag;
    *choice->mask = mask;
    *choice->descriptions = NULL;
    return true;
}

bool ff_vive_qt_choice_alloc(uint64_t job, uint64_t *made)
{
    QtChanChoice *choice = qt_chan_choice(job);
    choice->allocated = av_malloc_array(choice->channels->nb_channels, sizeof(*choice->allocated));
    *made = !!choice->allocated;
    return true;
}

bool ff_vive_qt_choice_store(uint64_t job, uint64_t index, uint64_t label)
{
    qt_chan_choice(job)->allocated[index] = label;
    return true;
}

bool ff_vive_qt_choice_free(uint64_t job)
{
    av_free(qt_chan_choice(job)->allocated);
    return true;
}

bool ff_vive_qt_choice_publish(uint64_t job)
{
    QtChanChoice *choice = qt_chan_choice(job);
    *choice->descriptions = choice->allocated;
    return true;
}

int ff_mov_get_channel_layout_tag(const AVCodecParameters *par, uint32_t *tag, uint32_t *mask,
                                  uint32_t **descriptions)
{
    const AVChannelLayout *ch = &par->ch_layout;
    QtChanChoice choice = { ch, tag, mask, descriptions, NULL };
    uint64_t status;
    return vive_qt_chan_choose((uintptr_t)&choice, par->codec_id, ch->nb_channels, ch->order,
                               ch->order == AV_CHANNEL_ORDER_NATIVE ? ch->u.mask : 0,
                               AVERROR(ENOSYS), AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}
