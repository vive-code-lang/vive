/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_seekhead.h"

static MatroskaDemuxContext *mkv_sh_ctx(uint64_t word) { return (MatroskaDemuxContext *)(uintptr_t)word; }

bool ff_vive_mkv_seekhead_cursor(uint64_t ctx, uint64_t *id, uint64_t *pos)
{
    MatroskaDemuxContext *m = mkv_sh_ctx(ctx);
    *id = m->current_id;
    *pos = avio_tell(m->ctx->pb);
    return true;
}

bool ff_vive_mkv_seekhead_jump(uint64_t ctx, uint64_t target, uint64_t *pos)
{
    *pos = avio_seek(mkv_sh_ctx(ctx)->ctx->pb, target, SEEK_SET);
    return true;
}

bool ff_vive_mkv_seekhead_depth(uint64_t ctx, uint64_t *count)
{
    *count = mkv_sh_ctx(ctx)->num_levels;
    return true;
}

bool ff_vive_mkv_seekhead_open(uint64_t ctx)
{
    MatroskaDemuxContext *m = mkv_sh_ctx(ctx);
    m->levels[m->num_levels++] = (MatroskaLevel){ 0, EBML_UNKNOWN_LENGTH };
    m->current_id = 0;
    return true;
}

bool ff_vive_mkv_seekhead_parse(uint64_t ctx, uint64_t *status)
{
    MatroskaDemuxContext *m = mkv_sh_ctx(ctx);
    *status = ebml_parse(m, matroska_segment, m);
    return true;
}

bool ff_vive_mkv_seekhead_restore(uint64_t ctx, uint64_t id, uint64_t position, uint64_t *status)
{
    *status = matroska_reset_status(mkv_sh_ctx(ctx), id, position);
    return true;
}

bool ff_vive_mkv_seekhead_state(uint64_t ctx, uint64_t *seekable, uint64_t *base)
{
    MatroskaDemuxContext *m = mkv_sh_ctx(ctx);
    *seekable = m->ctx->pb->seekable & AVIO_SEEKABLE_NORMAL;
    *base = m->segment_start;
    return true;
}

bool ff_vive_mkv_seekhead_row(uint64_t ctx, uint64_t i, uint64_t *end, uint64_t *id, uint64_t *relative)
{
    const EbmlList *list = &mkv_sh_ctx(ctx)->seekhead;
    *end = (int64_t)i >= list->nb_elem;
    MatroskaSeekhead *row = *end ? NULL : (MatroskaSeekhead *)list->elem + i;
    *id = row ? row->id : 0;
    *relative = row ? row->pos : 0;
    return true;
}

bool ff_vive_mkv_seekhead_find(uint64_t ctx, uint64_t id, uint64_t pos, uint64_t *entry, uint64_t *parsed)
{
    MatroskaLevel1Element *row = matroska_find_level1_elem(mkv_sh_ctx(ctx), id, pos);
    *entry = (uintptr_t)row;
    *parsed = row ? row->parsed : 0;
    return true;
}

bool ff_vive_mkv_seekhead_save(uint64_t entry, uint64_t pos)
{
    ((MatroskaLevel1Element *)(uintptr_t)entry)->pos = pos;
    return true;
}

bool ff_vive_mkv_seekhead_parsed(uint64_t entry)
{
    ((MatroskaLevel1Element *)(uintptr_t)entry)->parsed = 1;
    return true;
}

bool ff_vive_mkv_seekhead_broken(uint64_t ctx)
{
    mkv_sh_ctx(ctx)->cues_parsing_deferred = -1;
    return true;
}

bool ff_vive_mkv_seekhead_index_info(uint64_t ctx, uint64_t *ignored, uint64_t *count,
                                    uint64_t *scale, uint64_t *base)
{
    MatroskaDemuxContext *m = mkv_sh_ctx(ctx);
    *ignored = m->ctx->flags & AVFMT_FLAG_IGNIDX;
    *count = m->index.nb_elem;
    *scale = m->time_scale;
    *base = m->segment_start;
    return true;
}

bool ff_vive_mkv_seekhead_index_row(uint64_t ctx, uint64_t i, uint64_t *time, uint64_t *count)
{
    MatroskaIndex *index = mkv_sh_ctx(ctx)->index.elem;
    *time = index[i].time;
    *count = index[i].pos.nb_elem;
    return true;
}

bool ff_vive_mkv_seekhead_coordinate(uint64_t ctx, uint64_t i, uint64_t j, uint64_t *track, uint64_t *relative)
{
    MatroskaIndex *index = mkv_sh_ctx(ctx)->index.elem;
    MatroskaIndexPos *row = (MatroskaIndexPos *)index[i].pos.elem + j;
    *track = row->track;
    *relative = row->pos;
    return true;
}

bool ff_vive_mkv_seekhead_track(uint64_t ctx, uint64_t num, uint64_t *stream)
{
    MatroskaTrack *t = matroska_find_track_by_num(mkv_sh_ctx(ctx), num);
    *stream = t ? (uintptr_t)t->stream : 0;
    return true;
}

bool ff_vive_mkv_seekhead_index(uint64_t stream, uint64_t pos, uint64_t time)
{
    av_add_index_entry((AVStream *)(uintptr_t)stream, pos, time, 0, 0, AVINDEX_KEYFRAME);
    return true;
}

bool ff_vive_mkv_seekhead_level_size(uint64_t ctx, uint64_t *count)
{
    *count = mkv_sh_ctx(ctx)->num_level1_elems;
    return true;
}

bool ff_vive_mkv_seekhead_level_row(uint64_t ctx, uint64_t i, uint64_t *entry, uint64_t *id,
                                   uint64_t *pos, uint64_t *parsed)
{
    MatroskaLevel1Element *row = &mkv_sh_ctx(ctx)->level1_elems[i];
    *entry = (uintptr_t)row;
    *id = row->id;
    *pos = row->pos;
    *parsed = row->parsed;
    return true;
}

bool ff_vive_mkv_seekhead_ignore(uint64_t ctx, uint64_t *ignored)
{
    *ignored = mkv_sh_ctx(ctx)->ctx->flags & AVFMT_FLAG_IGNIDX;
    return true;
}

bool ff_vive_mkv_seekhead_log(uint64_t ctx, uint64_t what, uint64_t extra)
{
    AVFormatContext *av = mkv_sh_ctx(ctx)->ctx;
    if (what == 0) av_log(av, AV_LOG_INFO, "Max EBML element depth (%d) reached, cannot parse further.\n", (int)extra);
    else av_log(av, AV_LOG_WARNING, "Dropping apparently-broken index.\n");
    return true;
}
