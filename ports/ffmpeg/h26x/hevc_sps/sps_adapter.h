/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg HEVC parameter sets, copyright 2012–2013 Guillaume Martres,
 * Mickael Raulet and Gildas Cocherel, and 2013 Vittorio Giovara.
 */
#include <vive_hevc_sps.h>
#include <h26x_bit_context.h>

typedef struct ViveSPS {
    HEVCSPS *sps;
    GetBitContext *gb;
    AVCodecContext *avctx;
    const HEVCVPS *const *vps;
    unsigned *id;
    int error;
} ViveSPS;

static inline ViveSPS *sps_job(uint64_t job) { return (ViveSPS *)(uintptr_t)job; }

static bool vive_sps_result(ViveSPS *s, int rc)
{
    if (rc >= 0)
        return true;
    s->error = rc;
    return false;
}

bool ff_vive_sps_at(uint64_t job, uint64_t pos)
{
    ff_vive_h26x_at(sps_job(job)->gb, pos);
    return true;
}

bool ff_vive_sps_error_kind(uint64_t job, uint64_t pos, uint64_t which)
{
    static const int errors[] = { AVERROR_INVALIDDATA, AVERROR(EINVAL), AVERROR(ENOSYS), AVERROR_PATCHWELCOME };
    ff_vive_h26x_at(sps_job(job)->gb, pos);
    sps_job(job)->error = errors[which];
    return true;
}

bool ff_vive_sps_slot(uint64_t job, uint64_t id, uint64_t *supplied, uint64_t *present)
{
    const HEVCVPS *const *sets = sps_job(job)->vps;
    *supplied = !!sets;
    *present = sets && sets[id];
    return true;
}

bool ff_vive_sps_retain(uint64_t job, uint64_t id)
{
    ViveSPS *j = sps_job(job);
    j->sps->vps = av_refstruct_ref_c(j->vps[id]);
    return true;
}

bool ff_vive_sps_vps_state(uint64_t job, uint64_t *present, uint64_t *maximum, uint64_t *count)
{
    const HEVCVPS *v = sps_job(job)->sps->vps;
    *present = !!v;
    *maximum = v ? v->vps_max_sub_layers : 0;
    *count = v ? v->nb_layers : 0;
    return true;
}

bool ff_vive_sps_vps_dpb(uint64_t job, uint64_t *capacity, uint64_t *reorder, uint64_t *increase)
{
    const HEVCVPS *v = sps_job(job)->sps->vps;
    *capacity = v->dpb_size.max_dec_pic_buffering;
    *reorder = v->dpb_size.max_num_reorder_pics;
    *increase = v->dpb_size.max_latency_increase;
    return true;
}

bool ff_vive_sps_rep(uint64_t job, uint64_t *separate, uint64_t *chroma, uint64_t *depth,
                     uint64_t *width, uint64_t *height)
{
    const RepFormat *f = &sps_job(job)->sps->vps->rep_format;
    *separate = f->separate_colour_plane_flag;
    *chroma = f->chroma_format_idc;
    *depth = f->bit_depth_luma;
    *width = f->pic_width_in_luma_samples;
    *height = f->pic_height_in_luma_samples;
    return true;
}

bool ff_vive_sps_rep_window(uint64_t job, uint64_t *l, uint64_t *r, uint64_t *t, uint64_t *b)
{
    const RepFormat *f = &sps_job(job)->sps->vps->rep_format;
    *l = f->conf_win_left_offset; *r = f->conf_win_right_offset;
    *t = f->conf_win_top_offset;  *b = f->conf_win_bottom_offset;
    return true;
}

bool ff_vive_sps_set_id(uint64_t job, uint64_t id) { *sps_job(job)->id = id; return true; }
bool ff_vive_sps_id(uint64_t job, uint64_t *id) { *id = *sps_job(job)->id; return true; }

bool ff_vive_sps_ptl(uint64_t job, uint64_t pos, uint64_t layers, uint64_t *next)
{
    ViveSPS *j = sps_job(job);
    ff_vive_h26x_at(j->gb, pos);
    int rc = parse_ptl(j->gb, j->avctx, 1, &j->sps->ptl, layers);
    *next = get_bits_count(j->gb);
    return vive_sps_result(j, rc);
}

bool ff_vive_sps_image(uint64_t job, uint64_t pos, uint64_t w, uint64_t h)
{
    ViveSPS *j = sps_job(job);
    ff_vive_h26x_at(j->gb, pos);
    return vive_sps_result(j, av_image_check_size(w, h, 0, j->avctx));
}

bool ff_vive_sps_map(uint64_t job, uint64_t pos)
{
    ViveSPS *j = sps_job(job);
    ff_vive_h26x_at(j->gb, pos);
    return vive_sps_result(j, map_pixel_format(j->avctx, j->sps));
}

static HEVCWindow *sps_window(HEVCSPS *sps, unsigned index)
{
    HEVCWindow *windows[] = { &sps->pic_conf_win, &sps->output_window, &sps->vui.def_disp_win };
    return windows[index];
}

bool ff_vive_sps_window(uint64_t job, uint64_t index, uint64_t *l, uint64_t *r, uint64_t *t, uint64_t *b)
{
    const HEVCWindow *w = sps_window(sps_job(job)->sps, index);
    *l = w->left_offset; *r = w->right_offset; *t = w->top_offset; *b = w->bottom_offset;
    return true;
}

bool ff_vive_sps_set_window(uint64_t job, uint64_t index, uint64_t l, uint64_t r, uint64_t t, uint64_t b)
{
    *sps_window(sps_job(job)->sps, index) =
        (HEVCWindow){ .left_offset=l, .right_offset=r, .top_offset=t, .bottom_offset=b };
    return true;
}

bool ff_vive_sps_layer(uint64_t job, uint64_t index, uint64_t *capacity, uint64_t *reorder, uint64_t *increase)
{
    HEVCSPS *s = sps_job(job)->sps;
    *capacity = (uint32_t)s->temporal_layer[index].max_dec_pic_buffering;
    *reorder = (uint32_t)s->temporal_layer[index].num_reorder_pics;
    *increase = (uint32_t)s->temporal_layer[index].max_latency_increase;
    return true;
}

bool ff_vive_sps_set_layer(uint64_t job, uint64_t index, uint64_t capacity, uint64_t reorder, uint64_t increase)
{
    HEVCSPS *s = sps_job(job)->sps;
    s->temporal_layer[index].max_dec_pic_buffering = capacity;
    s->temporal_layer[index].num_reorder_pics = reorder;
    s->temporal_layer[index].max_latency_increase = increase;
    return true;
}

bool ff_vive_sps_defaults(uint64_t job)
{
    set_default_scaling_list_data(&sps_job(job)->sps->scaling_list);
    return true;
}

bool ff_vive_sps_scaling(uint64_t job, uint64_t pos, uint64_t *next)
{
    ViveSPS *j = sps_job(job);
    ff_vive_h26x_at(j->gb, pos);
    int rc = scaling_list_data(j->gb, j->avctx, &j->sps->scaling_list, j->sps);
    *next = get_bits_count(j->gb);
    return vive_sps_result(j, rc);
}

bool ff_vive_sps_pcm(uint64_t job, uint64_t luma, uint64_t chroma, uint64_t small, uint64_t large)
{
    HEVCSPS *s = sps_job(job)->sps;
    s->pcm.bit_depth = luma; s->pcm.bit_depth_chroma = chroma;
    s->pcm.log2_min_pcm_cb_size = small; s->pcm.log2_max_pcm_cb_size = large;
    return true;
}

bool ff_vive_sps_rps(uint64_t job, uint64_t pos, uint64_t i, uint64_t *next)
{
    ViveSPS *j = sps_job(job);
    ff_vive_h26x_at(j->gb, pos);
    int rc = ff_hevc_decode_short_term_rps(j->gb, j->avctx, &j->sps->st_rps[i], j->sps, 0);
    *next = get_bits_count(j->gb);
    return vive_sps_result(j, rc);
}

bool ff_vive_sps_long_ref(uint64_t job, uint64_t i, uint64_t poc)
{
    sps_job(job)->sps->lt_ref_pic_poc_lsb_sps[i] = poc;
    return true;
}

bool ff_vive_sps_sar(uint64_t job)
{
    sps_job(job)->sps->vui.common.sar = (AVRational){0, 1};
    return true;
}

bool ff_vive_sps_vui(uint64_t job, uint64_t pos, uint64_t apply, uint64_t *next)
{
    ViveSPS *j = sps_job(job);
    ff_vive_h26x_at(j->gb, pos);
    decode_vui(j->gb, j->avctx, apply, j->sps);
    *next = get_bits_count(j->gb);
    return true;
}

bool ff_vive_sps_palette(uint64_t job, uint64_t c, uint64_t i, uint64_t value)
{
    sps_job(job)->sps->sps_palette_predictor_initializer[c][i] = value;
    return true;
}

bool ff_vive_sps_ctbs(uint64_t job, uint64_t width, uint64_t height, uint64_t count)
{
    HEVCSPS *s = sps_job(job)->sps;
    s->ctb_width = width; s->ctb_height = height; s->ctb_size = count;
    return true;
}

bool ff_vive_sps_blocks(uint64_t job, uint64_t cw, uint64_t ch, uint64_t tw, uint64_t th, uint64_t pw, uint64_t ph)
{
    HEVCSPS *s = sps_job(job)->sps;
    s->min_cb_width = cw; s->min_cb_height = ch; s->min_tb_width = tw;
    s->min_tb_height = th; s->min_pu_width = pw; s->min_pu_height = ph;
    return true;
}

#include <sps_members.h>

int ff_hevc_parse_sps(HEVCSPS *sps, GetBitContext *gb, unsigned *sps_id, unsigned layer,
                      int apply, const HEVCVPS *const *vps, AVCodecContext *avctx)
{
    ViveSPS job = { sps, gb, avctx, vps, sps_id, AVERROR_INVALIDDATA };
    FFViveH26xBits input = ff_vive_h26x_bits(gb);
    return vive_hevc_parse_sps(input.data, input.bytes, (uintptr_t)&job, input.pos, input.end,
                               input.limit, (uint32_t)AVERROR_INVALIDDATA, layer, apply,
                               avctx->flags2 & AV_CODEC_FLAG2_IGNORE_CROP,
                               avctx->err_recognition & AV_EF_EXPLODE) ? 0 : job.error;
}
