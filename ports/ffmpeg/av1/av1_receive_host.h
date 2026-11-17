/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_receive_api.h"

typedef struct {
    AVCodecContext *avctx;
    AV1DecContext *s;
    AVFrame *output;
} ViveAV1Receive;

static inline ViveAV1Receive *av1d(uint64_t job)
{
    return (ViveAV1Receive *)(uintptr_t)job;
}

static inline CodedBitstreamUnit *av1d_unit(uint64_t job, uint64_t i)
{
    return &av1d(job)->s->current_obu.units[i];
}

static inline AV1RawOBU *av1d_obu(uint64_t job, uint64_t i)
{
    return av1d_unit(job, i)->content;
}

static inline AV1RawTileGroup *av1d_tiles(uint64_t job, uint64_t i, uint64_t kind)
{
    AV1RawOBU *o = av1d_obu(job, i);
    return kind == AV1_OBU_FRAME ? &o->obu.frame.tile_group : &o->obu.tile_group;
}

bool ff_vive_av1d_position(uint64_t job, uint64_t *cursor, uint64_t *count)
{
    AV1DecContext *s = av1d(job)->s;
    *cursor = s->nb_unit;
    *count = s->current_obu.nb_units;
    return true;
}

bool ff_vive_av1d_pull(uint64_t job, uint64_t *status)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    *status = ff_decode_get_packet(d->avctx, s->pkt);
    return true;
}

bool ff_vive_av1d_split(uint64_t job, uint64_t *status, uint64_t *count)
{
    AV1DecContext *s = av1d(job)->s;
    *status = ff_cbs_read_packet(s->cbc, &s->current_obu, s->pkt);
    *count = s->current_obu.nb_units;
    return true;
}

bool ff_vive_av1d_begin(uint64_t job, uint64_t count)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    s->nb_unit = s->start_unit = 0;
    av_log(d->avctx, AV_LOG_DEBUG, "Total OBUs on this packet: %d.\n", (int)count);
    return true;
}

bool ff_vive_av1d_packet_reset(uint64_t job)
{
    AV1DecContext *s = av1d(job)->s;
    av_packet_unref(s->pkt);
    ff_cbs_fragment_reset(&s->current_obu);
    s->nb_unit = s->start_unit = 0;
    return true;
}

bool ff_vive_av1d_unit(uint64_t job, uint64_t i, uint64_t *kind, uint64_t *content, uint64_t *sequence, uint64_t *header)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    CodedBitstreamUnit *u = av1d_unit(job, i);
    *kind = u->type;
    *content = !!u->content;
    *sequence = !!s->raw_seq;
    *header = !!s->raw_frame_header;
    av_log(d->avctx, AV_LOG_DEBUG, "OBU idx:%d, type:%d, content available:%d.\n", (int)i, u->type, !!u->content);
    return true;
}

bool ff_vive_av1d_error(uint64_t job, uint64_t reason)
{
    ViveAV1Receive *d = av1d(job);
    static const char *const messages[] = {
        "Large scale tile decoding is unsupported.", "Failed to set context.", "HW accel decode params fail.",
        "Missing Sequence Header.", "Set output frame error.", "Get current frame error", "HW accel start frame fail.",
        "Missing Frame Header.", "HW accel decode slice fail.", "HW accel end frame fail.", "Set output frame error",
        "Failed to read packet.",
    };
    av_log(d->avctx, AV_LOG_ERROR, "%s\n", messages[reason]);
    return true;
}

bool ff_vive_av1d_unknown(uint64_t job, uint64_t i)
{
    ViveAV1Receive *d = av1d(job);
    CodedBitstreamUnit *u = av1d_unit(job, i);
    av_log(d->avctx, AV_LOG_DEBUG, "Unknown obu type: %d (%zu bits).\n", u->type, u->data_size);
    return true;
}

bool ff_vive_av1d_save_sequence(uint64_t job, uint64_t i, uint64_t *status)
{
    AV1DecContext *s = av1d(job)->s;
    CodedBitstreamUnit *u = av1d_unit(job, i);
    AV1RawOBU *o = av1d_obu(job, i);
    int ret = av_buffer_replace(&s->seq_data_ref, u->data_ref);
    *status = ret;
    if (ret < 0) return true;
    s->seq_data_ref->data = u->data;
    s->seq_data_ref->size = u->data_size;
    av_refstruct_replace(&s->seq_ref, u->content_ref);
    s->raw_seq = &o->obu.sequence_header;
    s->raw_frame_header = NULL;
    return true;
}

bool ff_vive_av1d_sequence_context(uint64_t job, uint64_t *status)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    *status = set_context_with_sequence(d->avctx, s->raw_seq);
    return true;
}

bool ff_vive_av1d_sequence_drop(uint64_t job)
{
    AV1DecContext *s = av1d(job)->s;
    s->raw_seq = NULL;
    return true;
}

bool ff_vive_av1d_sequence_ready(uint64_t job, uint64_t *params)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    s->operating_point_idc = s->raw_seq->operating_point_idc[s->operating_point];
    s->pix_fmt = AV_PIX_FMT_NONE;
    *params = !!FF_HW_HAS_CB(d->avctx, decode_params);
    return true;
}

bool ff_vive_av1d_params(uint64_t job, uint64_t *status)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    *status = FF_HW_CALL(d->avctx, decode_params, AV1_OBU_SEQUENCE_HEADER, s->seq_data_ref->data, s->seq_data_ref->size);
    return true;
}

bool ff_vive_av1d_save_header(uint64_t job, uint64_t i, uint64_t kind, uint64_t *existing, uint64_t *index)
{
    AV1DecContext *s = av1d(job)->s;
    CodedBitstreamUnit *u = av1d_unit(job, i);
    AV1RawOBU *o = av1d_obu(job, i);
    av_refstruct_replace(&s->header_ref, u->content_ref);
    s->raw_frame_header = kind == AV1_OBU_FRAME ? &o->obu.frame.header : &o->obu.frame_header;
    *existing = s->raw_frame_header->show_existing_frame;
    *index = s->raw_frame_header->frame_to_show_map_idx;
    return true;
}

bool ff_vive_av1d_drop_header(uint64_t job)
{
    AV1DecContext *s = av1d(job)->s;
    s->raw_frame_header = NULL;
    return true;
}

bool ff_vive_av1d_use_existing(uint64_t job, uint64_t index)
{
    AV1DecContext *s = av1d(job)->s;
    av1_frame_replace(&s->cur_frame, &s->ref[index]);
    return true;
}

bool ff_vive_av1d_current(uint64_t job, uint64_t *status)
{
    ViveAV1Receive *d = av1d(job);
    *status = get_current_frame(d->avctx);
    return true;
}

bool ff_vive_av1d_layer(uint64_t job, uint64_t i)
{
    AV1DecContext *s = av1d(job)->s;
    AV1RawOBU *o = av1d_obu(job, i);
    s->cur_frame.spatial_id = o->header.spatial_id;
    s->cur_frame.temporal_id = o->header.temporal_id;
    return true;
}

bool ff_vive_av1d_frame_state(uint64_t job, uint64_t *present, uint64_t *accelerated)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    *present = !!s->cur_frame.f;
    *accelerated = !!(d->avctx->hwaccel && *present);
    return true;
}

bool ff_vive_av1d_start(uint64_t job, uint64_t i, uint64_t *status)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    CodedBitstreamUnit *u = av1d_unit(job, i);
    *status = FF_HW_CALL(d->avctx, start_frame, s->pkt->buf, u->data, u->data_size);
    return true;
}

bool ff_vive_av1d_end(uint64_t job, uint64_t *status)
{
    ViveAV1Receive *d = av1d(job);
    *status = FF_HW_SIMPLE_CALL(d->avctx, end_frame);
    return true;
}

bool ff_vive_av1d_slice(uint64_t job, uint64_t i, uint64_t kind, uint64_t *status)
{
    ViveAV1Receive *d = av1d(job);
    AV1RawTileGroup *g = av1d_tiles(job, i, kind);
    *status = FF_HW_CALL(d->avctx, decode_slice, g->tile_data.data, g->tile_data.data_size);
    return true;
}

bool ff_vive_av1d_group(uint64_t job, uint64_t i, uint64_t kind, uint64_t *status, uint64_t *last, uint64_t *total)
{
    ViveAV1Receive *d = av1d(job);
    AV1DecContext *s = d->s;
    AV1RawTileGroup *g = av1d_tiles(job, i, kind);
    *status = get_tiles_info(d->avctx, g);
    *last = g->tg_end;
    *total = s->tile_num;
    return true;
}

bool ff_vive_av1d_show(uint64_t job, uint64_t *show)
{
    AV1DecContext *s = av1d(job)->s;
    *show = s->raw_frame_header->show_frame;
    return true;
}

bool ff_vive_av1d_flags(uint64_t job, uint64_t *flags)
{
    AV1DecContext *s = av1d(job)->s;
    *flags = s->raw_frame_header->refresh_frame_flags;
    return true;
}

bool ff_vive_av1d_refresh(uint64_t job, uint64_t slot)
{
    AV1DecContext *s = av1d(job)->s;
    av1_frame_replace(&s->ref[slot], &s->cur_frame);
    return true;
}

bool ff_vive_av1d_output(uint64_t job, uint64_t *status)
{
    ViveAV1Receive *d = av1d(job);
    *status = set_output_frame(d->avctx, d->output);
    return true;
}

bool ff_vive_av1d_output_ready(uint64_t job, uint64_t *ready)
{
    ViveAV1Receive *d = av1d(job);
    *ready = !!d->output->buf[0];
    return true;
}

bool ff_vive_av1d_cursor(uint64_t job, uint64_t i)
{
    AV1DecContext *s = av1d(job)->s;
    s->nb_unit = i;
    return true;
}

bool ff_vive_av1d_next_frame(uint64_t job, uint64_t i)
{
    AV1DecContext *s = av1d(job)->s;
    s->start_unit = i;
    return true;
}

bool ff_vive_av1d_metadata_kind(uint64_t job, uint64_t i, uint64_t *tag)
{
    AV1RawOBU *o = av1d_obu(job, i);
    *tag = o->obu.metadata.metadata_type;
    return true;
}

bool ff_vive_av1d_cll(uint64_t job, uint64_t i)
{
    AV1DecContext *s = av1d(job)->s;
    CodedBitstreamUnit *u = av1d_unit(job, i);
    AV1RawOBU *o = av1d_obu(job, i);
    av_refstruct_replace(&s->cll_ref, u->content_ref);
    s->cll = &o->obu.metadata.metadata.hdr_cll;
    return true;
}

bool ff_vive_av1d_mdcv(uint64_t job, uint64_t i)
{
    AV1DecContext *s = av1d(job)->s;
    CodedBitstreamUnit *u = av1d_unit(job, i);
    AV1RawOBU *o = av1d_obu(job, i);
    av_refstruct_replace(&s->mdcv_ref, u->content_ref);
    s->mdcv = &o->obu.metadata.metadata.hdr_mdcv;
    return true;
}

bool ff_vive_av1d_t35(uint64_t job, uint64_t i, uint64_t *status)
{
    AV1DecContext *s = av1d(job)->s;
    AV1RawOBU *o = av1d_obu(job, i);
    AV1RawMetadataITUTT35 md = o->obu.metadata.metadata.itut_t35;
    md.payload_ref = av_buffer_ref(md.payload_ref);
    int ret = md.payload_ref ? av_fifo_write(s->itut_t35_fifo, &md, 1) : AVERROR(ENOMEM);
    if (ret < 0) av_buffer_unref(&md.payload_ref);
    *status = ret;
    return true;
}

static int av1_receive_frame(AVCodecContext *avctx, AVFrame *frame)
{
    ViveAV1Receive d = {avctx, avctx->priv_data, frame};
    uint64_t status;
    return vive_av1_receive((uintptr_t)&d, AVERROR(EAGAIN), AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status)
        ? (int)status : AVERROR_INVALIDDATA;
}
