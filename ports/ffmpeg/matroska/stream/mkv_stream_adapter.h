/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_stream.h"

static MatroskaDemuxContext *mkv_s_context(uint64_t ctx)
{
    return (MatroskaDemuxContext *)(uintptr_t)ctx;
}

bool ff_vive_mkv_s_tell(uint64_t ctx, uint64_t *pos)
{
    *pos = avio_tell(mkv_s_context(ctx)->ctx->pb);
    return true;
}

bool ff_vive_mkv_s_seek(uint64_t ctx, uint64_t pos, uint64_t *result)
{
    *result = avio_seek(mkv_s_context(ctx)->ctx->pb, pos, SEEK_SET);
    return true;
}

bool ff_vive_mkv_s_reset(uint64_t ctx, uint64_t id, uint64_t pos)
{
    MatroskaDemuxContext *m = mkv_s_context(ctx);
    m->current_id = id;
    m->num_levels = 1;
    m->unknown_count = 0;
    m->resync_pos = pos;
    return true;
}

bool ff_vive_mkv_s_earliest(uint64_t ctx, uint64_t *pos)
{
    AVIOContext *pb = mkv_s_context(ctx)->ctx->pb;
    *pos = avio_tell(pb) + (pb->buffer - pb->buf_ptr);
    return true;
}

bool ff_vive_mkv_s_prefix(uint64_t ctx, uint64_t *id)
{
    *id = avio_rb32(mkv_s_context(ctx)->ctx->pb);
    return true;
}

bool ff_vive_mkv_s_byte(uint64_t ctx, uint64_t *byte)
{
    *byte = avio_r8(mkv_s_context(ctx)->ctx->pb);
    return true;
}

bool ff_vive_mkv_s_eof(uint64_t ctx, uint64_t *ended)
{
    *ended = avio_feof(mkv_s_context(ctx)->ctx->pb);
    return true;
}

bool ff_vive_mkv_s_error(uint64_t ctx, uint64_t *status)
{
    *status = mkv_s_context(ctx)->ctx->pb->error;
    return true;
}

bool ff_vive_mkv_s_open_segment(uint64_t ctx)
{
    mkv_s_context(ctx)->levels[0].length = EBML_UNKNOWN_LENGTH;
    return true;
}

bool ff_vive_mkv_s_done(uint64_t ctx)
{
    mkv_s_context(ctx)->done = 1;
    return true;
}

bool ff_vive_mkv_s_log(uint64_t ctx, uint64_t event, uint64_t num)
{
    AVFormatContext *s = mkv_s_context(ctx)->ctx;
    switch (event) {
    case 0:
        av_log(s, AV_LOG_WARNING, "Seek to desired resync point failed. Seeking to earliest point available instead.\n");
        break;
    case 1: av_log(s, AV_LOG_ERROR, "Invalid track number %"PRIu64"\n", num); break;
    case 2: av_log(s, AV_LOG_WARNING, "File extends beyond end of segment.\n"); break;
    }
    return true;
}

bool ff_vive_mkv_s_depth(uint64_t ctx, uint64_t *depth)
{
    *depth = mkv_s_context(ctx)->num_levels;
    return true;
}

bool ff_vive_mkv_s_segment(uint64_t ctx, uint64_t *status)
{
    *status = ebml_parse(mkv_s_context(ctx), matroska_segment, NULL);
    return true;
}

bool ff_vive_mkv_s_start(uint64_t ctx, uint64_t pos)
{
    mkv_s_context(ctx)->current_cluster.pos = pos;
    return true;
}

bool ff_vive_mkv_s_open(uint64_t ctx, uint64_t *status)
{
    MatroskaDemuxContext *m = mkv_s_context(ctx);
    *status = ebml_parse(m, matroska_cluster_enter, &m->current_cluster);
    return true;
}

bool ff_vive_mkv_s_child(uint64_t ctx, uint64_t *status)
{
    MatroskaDemuxContext *m = mkv_s_context(ctx);
    *status = ebml_parse(m, matroska_cluster_parsing, &m->current_cluster);
    return true;
}

bool ff_vive_mkv_s_block(uint64_t ctx, uint64_t *size, uint64_t *grouped, uint64_t *refs)
{
    MatroskaBlock *b = &mkv_s_context(ctx)->current_cluster.block;
    *size = b->bin.size;
    *grouped = b->non_simple;
    *refs = b->reference.count;
    return true;
}

bool ff_vive_mkv_s_dispatch(uint64_t ctx, uint64_t key, uint64_t *status)
{
    MatroskaDemuxContext *m = mkv_s_context(ctx);
    MatroskaCluster *cluster = &m->current_cluster;
    MatroskaBlock *b = &cluster->block;
    *status = matroska_parse_block(m, b->bin.buf, b->bin.data, b->bin.size, b->bin.pos,
                                   cluster->timecode, b->duration, (int)(int64_t)key,
                                   b->blockmore.elem, b->blockmore.nb_elem, cluster->pos, b->discard_padding);
    return true;
}

bool ff_vive_mkv_s_clear(uint64_t ctx)
{
    MatroskaBlock *block = &mkv_s_context(ctx)->current_cluster.block;
    ebml_free(matroska_blockgroup, block);
    memset(block, 0, sizeof(*block));
    return true;
}

bool ff_vive_mkv_s_state(uint64_t ctx, uint64_t *finished, uint64_t *saved)
{
    MatroskaDemuxContext *m = mkv_s_context(ctx);
    *finished = m->done;
    *saved = m->resync_pos;
    return true;
}

bool ff_vive_mkv_s_save_pos(uint64_t ctx, uint64_t pos)
{
    mkv_s_context(ctx)->resync_pos = pos;
    return true;
}

bool ff_vive_mkv_s_deliver(uint64_t ctx, uint64_t packet, uint64_t *status)
{
    *status = matroska_deliver_packet(mkv_s_context(ctx), (AVPacket *)(uintptr_t)packet);
    return true;
}

bool ff_vive_mkv_s_read_cluster(uint64_t ctx, uint64_t *status)
{
    *status = matroska_parse_cluster(mkv_s_context(ctx));
    return true;
}

bool ff_vive_mkv_s_resync(uint64_t ctx, uint64_t pos, uint64_t *status)
{
    *status = matroska_resync(mkv_s_context(ctx), pos);
    return true;
}

bool ff_vive_mkv_s_track_row(uint64_t ctx, uint64_t i, uint64_t *entry, uint64_t *id, uint64_t *kind)
{
    MatroskaTrack *tracks = mkv_s_context(ctx)->tracks.elem;
    *entry = (uintptr_t)&tracks[i];
    *id = tracks[i].num;
    *kind = tracks[i].type;
    return true;
}

bool ff_vive_mkv_s_clear_queue(uint64_t ctx)
{
    matroska_clear_queue(mkv_s_context(ctx));
    return true;
}

bool ff_vive_mkv_s_free_audio(uint64_t entry)
{
    av_freep(&((MatroskaTrack *)(uintptr_t)entry)->audio.buf);
    return true;
}

bool ff_vive_mkv_s_free_segment(uint64_t ctx)
{
    ebml_free(matroska_segment, mkv_s_context(ctx));
    return true;
}
