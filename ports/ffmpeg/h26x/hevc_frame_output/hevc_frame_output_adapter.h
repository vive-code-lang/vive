/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_FRAME_OUTPUT_LOCAL
#include VIVE_HEVC_FRAME_OUTPUT_LOCAL
#else
#include "hevc_frame_output.h"
#endif

typedef struct FFViveOutput {
    HEVCContext *s;
    HEVCLayerContext *layer;
    HEVCFrame *picture;
    AVFrame *out;
    const AVFilmGrainParams *grain;
    AVFrameSideData *timecodes;
} FFViveOutput;

static FFViveOutput *ff_vive_out(uint64_t j) { return (FFViveOutput *)(uintptr_t)j; }

bool ff_vive_hout_hdr_counts(uint64_t j, uint64_t m, uint64_t l)
{
    HEVCContext *s = ff_vive_out(j)->s;
    s->sei.common.mastering_display.present = m;
    s->sei.common.content_light.present = l;
    return true;
}

bool ff_vive_hout_common_sei(uint64_t j, uint64_t *status)
{
    FFViveOutput *o = ff_vive_out(j);
    const HEVCSPS *sps = o->picture->pps->sps;
    *status = (int64_t)ff_h2645_sei_to_frame(o->out, &o->s->sei.common, AV_CODEC_ID_HEVC,
              o->s->avctx, &sps->vui.common, sps->bit_depth, sps->bit_depth_chroma, o->picture->poc);
    return true;
}
bool ff_vive_hout_timecode_data(uint64_t j, uint64_t *present, uint64_t *status)
{
    FFViveOutput *o = ff_vive_out(j);
    *status = (int64_t)ff_frame_new_side_data(o->s->avctx, o->out, AV_FRAME_DATA_S12M_TIMECODE,
                                               4 * sizeof(uint32_t), &o->timecodes);
    *present = o->timecodes != NULL;
    return true;
}
bool ff_vive_hout_timecode_count(uint64_t j, uint64_t count)
{
    ((uint32_t *)ff_vive_out(j)->timecodes->data)[0] = count;
    return true;
}
bool ff_vive_hout_timecode_item(uint64_t j, uint64_t index)
{
    FFViveOutput *o = ff_vive_out(j);
    HEVCSEITimeCode *tc = &o->s->sei.timecode;
    uint32_t *data = (uint32_t *)o->timecodes->data;
    char text[AV_TIMECODE_STR_SIZE];
    data[index + 1] = av_timecode_get_smpte(o->s->avctx->framerate, tc->cnt_dropped_flag[index],
          tc->hours_value[index], tc->minutes_value[index], tc->seconds_value[index], tc->n_frames[index]);
    av_timecode_make_smpte_tc_string2(text, o->s->avctx->framerate, data[index + 1], 0, 0);
    av_dict_set(&o->out->metadata, "timecode", text, 0);
    return true;
}
bool ff_vive_hout_consume_timecodes(uint64_t j)
{
    ff_vive_out(j)->s->sei.timecode.num_clock_ts = 0;
    return true;
}
bool ff_vive_hout_hdr10_plus(uint64_t j, uint64_t *status)
{
    FFViveOutput *o = ff_vive_out(j);
    AVBufferRef *ref = av_buffer_ref(o->s->sei.common.dynamic_hdr_plus.info);
    *status = ref ? (int64_t)ff_frame_new_side_data_from_buf(o->s->avctx, o->out,
                              AV_FRAME_DATA_DYNAMIC_HDR_PLUS, &ref) : AVERROR(ENOMEM);
    return true;
}
bool ff_vive_hout_rpu(uint64_t j, uint64_t *status)
{
    FFViveOutput *o = ff_vive_out(j);
    AVFrameSideData *rpu = av_frame_new_side_data_from_buf(o->out, AV_FRAME_DATA_DOVI_RPU_BUFFER, o->s->rpu_buf);
    if (rpu) o->s->rpu_buf = NULL;
    *status = rpu ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}
bool ff_vive_hout_dovi(uint64_t j, uint64_t *status)
{
    FFViveOutput *o = ff_vive_out(j);
    *status = (int64_t)ff_dovi_attach_side_data(&o->s->dovi_ctx, o->out);
    return true;
}
bool ff_vive_hout_vivid(uint64_t j, uint64_t *status)
{
    FFViveOutput *o = ff_vive_out(j);
    *status = av_frame_side_data_add(&o->out->side_data, &o->out->nb_side_data,
              AV_FRAME_DATA_DYNAMIC_HDR_VIVID, &o->s->sei.common.dynamic_hdr_vivid.info,
              AV_FRAME_SIDE_DATA_FLAG_NEW_REF) ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

static int ff_vive_output_metadata(HEVCContext *s)
{
    FFViveOutput o = { .s=s, .picture=s->cur_frame, .out=s->cur_frame->f };
    uint64_t status;
    av_assert0(vive_hevc_output_metadata((uintptr_t)&o, !!IS_IRAP(s), !!s->no_rasl_output_flag,
               s->sei.common.mastering_display.present, s->sei.common.content_light.present,
               s->sei.timecode.present, s->sei.timecode.num_clock_ts, !!s->sei.common.dynamic_hdr_plus.info,
               !!s->rpu_buf, !!s->sei.common.dynamic_hdr_vivid.info, &status));
    return status;
}

typedef struct FFViveHash {
    HEVCContext *s;
    AVFrame *frame;
    char message[4 * (50 + 2 * 2 * 16)];
} FFViveHash;

static FFViveHash *ff_vive_hash(uint64_t j) { return (FFViveHash *)(uintptr_t)j; }

bool ff_vive_hhash_desc(uint64_t j, uint64_t *known, uint64_t *wide, uint64_t *cx, uint64_t *cy)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(ff_vive_hash(j)->frame->format);
    *known = d != NULL;
    *wide = d && d->comp[0].depth > 8;
    *cx = d ? d->log2_chroma_w : 0;
    *cy = d ? d->log2_chroma_h : 0;
    return true;
}
bool ff_vive_hhash_swap(uint64_t j, uint64_t *status)
{
#if HAVE_BIGENDIAN
    FFViveHash *h = ff_vive_hash(j);
    int *lines = h->frame->linesize;
    if (!h->s->checksum_buf)
        av_fast_malloc(&h->s->checksum_buf, &h->s->checksum_buf_size, FFMAX3(lines[0],lines[1],lines[2]));
    *status = h->s->checksum_buf ? 0 : (int64_t)AVERROR(ENOMEM);
#else
    *status = 0;
#endif
    return true;
}
bool ff_vive_hhash_has(uint64_t j, uint64_t i, uint64_t *yes)
{
    *yes = ff_vive_hash(j)->frame->data[i] != NULL;
    return true;
}
bool ff_vive_hhash_plane(uint64_t j, uint64_t i, uint64_t w, uint64_t rows, uint64_t wide,
                        uint64_t swap, uint64_t *matched)
{
    FFViveHash *h = ff_vive_hash(j);
    ptrdiff_t stride = h->frame->linesize[i];
    size_t tail = rows ? (rows - 1) * (stride < 0 ? -stride : stride) : 0;
    size_t origin = stride < 0 ? tail : 0;
    uint8_t workspace[88], digest[16], *scratch = NULL;
    uint8_t *expected = h->s->sei.picture_hash.md5[i];
#if HAVE_BIGENDIAN
    scratch = h->s->checksum_buf;
#endif
    av_assert0(vive_hevc_hash_plane(h->frame->data[i] - origin, tail + (w << wide),
               expected, 16, workspace, sizeof(workspace), scratch, swap ? w << wide : 0,
               digest, sizeof(digest), origin, stride, w, rows, wide, swap, matched));
#define FF_VIVE_MD5_FMT "%016" PRIx64 "%016" PRIx64
#define FF_VIVE_MD5_ARGS(p) AV_RB64(p), AV_RB64((p)+8)
    if (*matched)
        av_strlcatf(h->message, sizeof(h->message), "plane %d - correct " FF_VIVE_MD5_FMT "; ",
                    (int)i, FF_VIVE_MD5_ARGS(digest));
    else
        av_strlcatf(h->message, sizeof(h->message), "mismatching checksum of plane %d - "
                    FF_VIVE_MD5_FMT " != " FF_VIVE_MD5_FMT "; ", (int)i,
                    FF_VIVE_MD5_ARGS(digest), FF_VIVE_MD5_ARGS(expected));
#undef FF_VIVE_MD5_FMT
#undef FF_VIVE_MD5_ARGS
    return true;
}
bool ff_vive_hhash_report(uint64_t j, uint64_t status)
{
    FFViveHash *h = ff_vive_hash(j);
    av_log(h->s->avctx, status ? AV_LOG_ERROR : AV_LOG_DEBUG,
           "Verifying checksum for frame with POC %d: %s\n", h->s->poc, h->message);
    return true;
}

static int ff_vive_verify_picture(HEVCContext *s, AVFrame *f)
{
    FFViveHash h = { .s=s, .frame=f };
    uint64_t ret;
    av_assert0(vive_hevc_verify_picture((uintptr_t)&h, s->avctx->coded_width, s->avctx->coded_height,
               HAVE_BIGENDIAN, (int64_t)AVERROR_INVALIDDATA, (int64_t)AVERROR(EINVAL), &ret));
    return ret;
}

bool ff_vive_hout_grain(uint64_t j, uint64_t *kind)
{
    FFViveOutput *o = ff_vive_out(j);
    av_assert0(o->picture->frame_grain->buf[0]);
    o->grain = av_film_grain_params_select(o->out);
    *kind = o->grain->type;
    av_assert0(*kind != AV_FILM_GRAIN_PARAMS_NONE);
    return true;
}
bool ff_vive_hout_aom(uint64_t j)
{
    FFViveOutput *o = ff_vive_out(j);
    av_unused int ret = ff_aom_apply_film_grain(o->picture->frame_grain, o->out, o->grain);
    av_assert1(ret >= 0); return true;
}
bool ff_vive_hout_h274(uint64_t j)
{
    FFViveOutput *o = ff_vive_out(j);
    av_unused int ret = ff_h274_apply_film_grain(o->picture->frame_grain, o->out, o->grain);
    av_assert1(ret >= 0); return true;
}
bool ff_vive_hout_hw(uint64_t j, uint64_t *status)
{
    *status = (int64_t)FF_HW_SIMPLE_CALL(ff_vive_out(j)->s->avctx, end_frame);
    return true;
}
bool ff_vive_hout_hw_error(uint64_t j)
{
    av_log(ff_vive_out(j)->s->avctx, AV_LOG_ERROR, "hardware accelerator failed to decode picture\n");
    return true;
}
bool ff_vive_hout_verify(uint64_t j, uint64_t *status)
{
    FFViveOutput *o = ff_vive_out(j);
    *status = (int64_t)ff_vive_verify_picture(o->s,o->out);
    return true;
}
bool ff_vive_hout_decoded(uint64_t j)
{
    FFViveOutput *o = ff_vive_out(j);
    o->s->sei.picture_hash.is_md5 = 0;
    av_log(o->s->avctx, AV_LOG_DEBUG, "Decoded frame with POC %zu/%d.\n",
           o->layer - o->s->layers, o->s->poc);
    return true;
}
static int ff_vive_finish_output(HEVCContext *s, HEVCLayerContext *l)
{
    FFViveOutput o = { .s=s, .layer=l, .picture=l->cur_frame, .out=l->cur_frame->f };
    uint64_t ret;
    av_assert0(vive_hevc_finish_picture((uintptr_t)&o, o.picture->needs_fg, !!s->avctx->hwaccel,
               !!(s->avctx->err_recognition & AV_EF_CRCCHECK), !!s->sei.picture_hash.is_md5,
               !!(s->avctx->err_recognition & AV_EF_EXPLODE), (int64_t)AVERROR_BUG, &ret));
    return ret;
}
