/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "chapters_abi.h"

bool ff_vive_chapter_key(uint64_t chapter, uint64_t *id, uint64_t *start, uint64_t *num, uint64_t *den)
{
    const AVChapter *ch = (const AVChapter *)(uintptr_t)chapter;
    *id = ch->id;
    *start = ch->start;
    *num = (int64_t)ch->time_base.num;
    *den = (int64_t)ch->time_base.den;
    return true;
}

bool ff_vive_chapter_end(uint64_t chapter, uint64_t *end)
{
    *end = ((const AVChapter *)(uintptr_t)chapter)->end;
    return true;
}

bool ff_vive_chapter_set_end(uint64_t chapter, uint64_t end)
{
    ((AVChapter *)(uintptr_t)chapter)->end = end;
    return true;
}

static int compute_chapters_end(AVFormatContext *s)
{
    if (!s->nb_chapters)
        return 0;
    size_t bytes = (size_t)s->nb_chapters * sizeof(*s->chapters);
    AVChapter **table = av_memdup(s->chapters, bytes);
    if (!table)
        return AVERROR(ENOMEM);
    av_assert0(vive_demux_chapters_end((uint8_t *)table, bytes, sizeof(*table), HAVE_BIGENDIAN,
                                       s->duration, s->start_time, AV_TIME_BASE));
    av_free(table);
    return 0;
}
