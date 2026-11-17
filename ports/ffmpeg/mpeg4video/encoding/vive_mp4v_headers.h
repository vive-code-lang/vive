/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mp4v_write.h>

static inline bool ff_vive_mp4v_put(uint64_t writer, uint64_t width, uint64_t value)
{
    PutBitContext *pb = (PutBitContext *)(uintptr_t)writer;
    if (width == 32) put_bits32(pb, value);
    else put_bits(pb, width, value);
    return true;
}
static inline bool ff_vive_mp4v_put_count(uint64_t writer, uint64_t *count)
{
    *count = put_bits_count((PutBitContext *)(uintptr_t)writer);
    return true;
}

#define HEADER_JOB Mpeg4EncContext *m4 = (Mpeg4EncContext *)(uintptr_t)job; MPVEncContext *s = &m4->m.s

static inline bool ff_vive_mp4v_stream_info(uint64_t job, uint64_t *writer, uint64_t *advanced,
                                            uint64_t *profile, uint64_t *level)
{
    HEADER_JOB;
    *writer = (uintptr_t)&s->pb;
    *advanced = m4->m.max_b_frames || s->c.quarter_sample;
    *profile = s->c.avctx->profile == AV_PROFILE_UNKNOWN ? UINT64_MAX : (unsigned)s->c.avctx->profile;
    *level = s->c.avctx->level == AV_LEVEL_UNKNOWN ? UINT64_MAX : (unsigned)s->c.avctx->level;
    return true;
}
static inline bool ff_vive_mp4v_gop_info(uint64_t job, uint64_t *pts, uint64_t *reordered, uint64_t *other,
                                         uint64_t *num, uint64_t *den, uint64_t *closed)
{
    HEADER_JOB;
    const MPVPicture *next = m4->m.reordered_input_picture[1];
    *pts = s->c.cur_pic.ptr->f->pts;
    *reordered = !!next;
    *other = next ? next->f->pts : 0;
    *num = s->c.avctx->time_base.num; *den = s->c.avctx->time_base.den;
    *closed = !!(s->c.avctx->flags & AV_CODEC_FLAG_CLOSED_GOP);
    return true;
}
static inline bool ff_vive_mp4v_save_base(uint64_t job, uint64_t time)
{
    HEADER_JOB;
    s->c.last_time_base = time;
    return true;
}
static inline bool ff_vive_mp4v_aspect(uint64_t job, uint64_t *code)
{
    HEADER_JOB;
    *code = ff_h263_aspect_to_info(s->c.avctx->sample_aspect_ratio);
    return true;
}
static inline bool ff_vive_mp4v_reduce(uint64_t job, uint64_t *num, uint64_t *den)
{
    HEADER_JOB;
    AVRational *r = &s->c.avctx->sample_aspect_ratio;
    av_reduce(&r->num, &r->den, r->num, r->den, 255);
    *num = r->num; *den = r->den;
    return true;
}
static inline bool ff_vive_mp4v_vol_info(uint64_t job, uint64_t *delay, uint64_t *den,
                                         uint64_t *width, uint64_t *height, uint64_t *progressive,
                                         uint64_t *quant, uint64_t *quarter, uint64_t *rtp,
                                         uint64_t *partitions, uint64_t *bitexact, uint64_t *old_increment)
{
    HEADER_JOB;
    *delay = s->c.low_delay; *den = s->c.avctx->time_base.den;
    *width = s->c.width; *height = s->c.height; *progressive = s->c.progressive_sequence;
    *quant = s->mpeg_quant; *quarter = s->c.quarter_sample; *rtp = s->rtp_mode;
    *partitions = s->data_partitioning;
    *bitexact = !!(s->c.avctx->flags & AV_CODEC_FLAG_BITEXACT);
    *old_increment = m4->time_increment_bits;
    return true;
}
static inline bool ff_vive_mp4v_set_increment(uint64_t job, uint64_t n)
{
    ((Mpeg4EncContext *)(uintptr_t)job)->time_increment_bits = n;
    return true;
}
static inline bool ff_vive_mp4v_matrix(uint64_t job, uint64_t inter)
{
    HEADER_JOB;
    ff_write_quant_matrix(&s->pb, inter ? s->c.avctx->inter_matrix : s->c.avctx->intra_matrix);
    return true;
}
static inline bool ff_vive_mp4v_ident(uint64_t job)
{
    HEADER_JOB;
    ff_put_string(&s->pb, LIBAVCODEC_IDENT, 0);
    return true;
}
static inline bool ff_vive_mp4v_frame_info(uint64_t job, uint64_t *picture, uint64_t *global, uint64_t *loose,
                                           uint64_t *number, uint64_t *partitioned)
{
    HEADER_JOB;
    *picture = s->c.pict_type;
    *global = !!(s->c.avctx->flags & AV_CODEC_FLAG_GLOBAL_HEADER);
    *loose = s->c.avctx->strict_std_compliance < FF_COMPLIANCE_VERY_STRICT;
    *number = s->picture_number; *partitioned = s->data_partitioning;
    return true;
}
static inline bool ff_vive_mp4v_set_partitioned(uint64_t job, uint64_t enabled)
{
    HEADER_JOB;
    s->partitioned_frame = enabled;
    return true;
}
static inline bool ff_vive_mp4v_clock_info(uint64_t job, uint64_t *time, uint64_t *den,
                                           uint64_t *last, uint64_t *bits)
{
    HEADER_JOB;
    *time = s->c.time; *den = s->c.avctx->time_base.den;
    *last = (int64_t)s->c.last_time_base; *bits = m4->time_increment_bits;
    return true;
}
static inline bool ff_vive_mp4v_frame_tools(uint64_t job, uint64_t *rounding, uint64_t *progressive,
                                            uint64_t *top, uint64_t *alternate, uint64_t *qp,
                                            uint64_t *forward, uint64_t *backward)
{
    HEADER_JOB;
    *rounding = s->c.no_rounding; *progressive = s->c.progressive_sequence;
    *top = !!(s->c.cur_pic.ptr->f->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST);
    *alternate = s->c.alternate_scan; *qp = s->c.qscale; *forward = s->f_code; *backward = s->b_code;
    return true;
}
static inline bool ff_vive_mp4v_clock_error(uint64_t job, uint64_t count)
{
    HEADER_JOB;
    av_log(s->c.avctx, AV_LOG_ERROR, "time_incr %"PRIu64" too large\n", count);
    return true;
}
#undef HEADER_JOB
#include <vive_mp4v_headers_local.h>
void ff_mpeg4_stuffing(PutBitContext *pbc)
{
    vive_mp4v_stuff((uintptr_t)pbc);
}
void ff_set_mpeg4_time(MPVEncContext *const s)
{
    if (s->c.pict_type == AV_PICTURE_TYPE_B) {
        ff_mpeg4_init_direct_mv(&s->c);
    } else {
        uint64_t base;
        if (vive_mp4v_encoder_clock(s->c.time, s->c.avctx->time_base.den, &base)) {
            s->c.last_time_base = s->c.time_base;
            s->c.time_base = (int64_t)base;
        }
    }
}
static void mpeg4_encode_visual_object_header(MPVMainEncContext *const m)
{
    vive_mp4v_write_visual((uintptr_t)mainctx_to_mpeg4(m));
}
static void mpeg4_encode_vol_header(Mpeg4EncContext *const m4, int vo, int vol)
{
    vive_mp4v_write_vol((uintptr_t)m4, vo, vol);
}
static int mpeg4_encode_picture_header(MPVMainEncContext *const m)
{
    uint64_t ret;
    put_bits_assume_flushed(&m->s.pb);
    return vive_mp4v_write_picture((uintptr_t)mainctx_to_mpeg4(m), &ret) ? (int)ret : AVERROR_INVALIDDATA;
}
