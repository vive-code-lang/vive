/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_vps.h>
#include <h26x_bit_context.h>

static void hevc_vps_free(AVRefStructOpaque opaque, void *obj);
static void remove_vps(HEVCParamSets *ps, int id);
static int parse_ptl(GetBitContext *, AVCodecContext *, int, PTL *, int);
static int decode_hrd(GetBitContext *, int, HEVCHdrParams *, int);
static int decode_vps_ext(GetBitContext *, AVCodecContext *, HEVCVPS *, uint64_t);

typedef struct ViveVPSDecode {
    GetBitContext *gb;
    AVCodecContext *avctx;
    HEVCParamSets *ps;
    HEVCVPS *vps;
} ViveVPSDecode;

static ViveVPSDecode *vps_decode_job(uint64_t job)
{
    return (ViveVPSDecode *)(uintptr_t)job;
}

bool ff_vive_vps_create(uint64_t job, uint64_t *ok)
{
    ViveVPSDecode *d = vps_decode_job(job);
    d->vps = av_refstruct_alloc_ext(sizeof(*d->vps), 0, NULL, hevc_vps_free);
    *ok = d->vps != NULL;
    return true;
}

bool ff_vive_vps_capture(uint64_t job, uint64_t id, uint64_t *ok)
{
    ViveVPSDecode *d = vps_decode_job(job);
    d->vps->data_size = get_bits_bytesize(d->gb, 1);
    d->vps->data = av_memdup(d->gb->buffer, d->vps->data_size);
    *ok = d->vps->data != NULL;
    if (*ok)
        d->vps->vps_id = id;
    return true;
}

bool ff_vive_vps_discard(uint64_t job)
{
    av_refstruct_unref(&vps_decode_job(job)->vps);
    return true;
}

bool ff_vive_vps_replace(uint64_t job, uint64_t id)
{
    ViveVPSDecode *d = vps_decode_job(job);
    remove_vps(d->ps, id);
    d->ps->vps_list[id] = d->vps;
    d->vps = NULL;
    return true;
}

bool ff_vive_vps_notice(uint64_t job, uint64_t code, uint64_t value)
{
    AVCodecContext *ctx = vps_decode_job(job)->avctx;
    switch (code) {
    case 0: av_log(ctx, AV_LOG_DEBUG, "Decoding VPS\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "vps_base_layer_internal_flag or vps_base_layer_available_flag not set\n"); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "vps_reserved_ffff_16bits is not 0xffff\n"); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "vps_max_sub_layers out of range: %d\n", (int)value); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "vps_max_dec_pic_buffering_minus1 out of range: %d\n", (int)value); break;
    case 5: av_log(ctx, AV_LOG_WARNING, "vps_max_num_reorder_pics out of range: %d\n", (int)value); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "too many layer_id_included_flags\n"); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "vps_num_hrd_parameters %d is invalid\n", (int)value); break;
    case 8: av_log(ctx, AV_LOG_WARNING, "Ignoring unsupported VPS extension\n"); break;
    case 9: av_log(ctx, AV_LOG_ERROR, "Overread VPS by %d bits\n", (int)value); break;
    }
    return true;
}

bool ff_vive_vps_limits(uint64_t job, uint64_t layers, uint64_t sublayers, uint64_t nested)
{
    HEVCVPS *v = vps_decode_job(job)->vps;
    v->vps_max_layers = layers;
    v->vps_max_sub_layers = sublayers;
    v->vps_temporal_id_nesting_flag = nested;
    return true;
}

bool ff_vive_vps_ptl(uint64_t job, uint64_t layers, uint64_t pos, uint64_t *next, uint64_t *ok)
{
    ViveVPSDecode *d = vps_decode_job(job);
    ff_vive_h26x_at(d->gb, pos);
    *ok = parse_ptl(d->gb, d->avctx, 1, &d->vps->ptl, layers) >= 0;
    *next = get_bits_count(d->gb);
    return true;
}

bool ff_vive_vps_ordering(uint64_t job, uint64_t all)
{
    vps_decode_job(job)->vps->vps_sub_layer_ordering_info_present_flag = all;
    return true;
}

bool ff_vive_vps_buffer_limit(uint64_t job, uint64_t index, uint64_t buffer, uint64_t reorder, uint64_t latency)
{
    HEVCVPS *v = vps_decode_job(job)->vps;
    v->vps_max_dec_pic_buffering[index] = buffer;
    v->vps_num_reorder_pics[index] = reorder;
    v->vps_max_latency_increase[index] = latency;
    return true;
}

bool ff_vive_vps_layer_sets(uint64_t job, uint64_t maximum, uint64_t sets,
                            uint64_t outputs, uint64_t mask)
{
    HEVCVPS *v = vps_decode_job(job)->vps;
    v->vps_max_layer_id = maximum;
    v->vps_num_layer_sets = sets;
    v->num_output_layer_sets = outputs;
    v->ols[0] = mask;
    return true;
}

bool ff_vive_vps_timing(uint64_t job, uint64_t present, uint64_t units, uint64_t scale,
                        uint64_t proportional, uint64_t ticks, uint64_t count)
{
    HEVCVPS *v = vps_decode_job(job)->vps;
    v->vps_timing_info_present_flag = present;
    v->vps_num_units_in_tick = units;
    v->vps_time_scale = scale;
    v->vps_poc_proportional_to_timing_flag = proportional;
    v->vps_num_ticks_poc_diff_one = ticks;
    v->vps_num_hrd_parameters = count;
    return true;
}

bool ff_vive_vps_allocate_hrd(uint64_t job, uint64_t count, uint64_t *ok)
{
    HEVCVPS *v = vps_decode_job(job)->vps;
    v->hdr = av_calloc(count, sizeof(*v->hdr));
    *ok = v->hdr != NULL;
    return true;
}

bool ff_vive_vps_hrd(uint64_t job, uint64_t index, uint64_t common, uint64_t layers,
                       uint64_t pos, uint64_t *next)
{
    ViveVPSDecode *d = vps_decode_job(job);
    ff_vive_h26x_at(d->gb, pos);
    decode_hrd(d->gb, common, &d->vps->hdr[index], layers);
    *next = get_bits_count(d->gb);
    return true;
}

bool ff_vive_vps_layer_info(uint64_t job, uint64_t count, uint64_t base, uint64_t others)
{
    HEVCVPS *v = vps_decode_job(job)->vps;
    v->nb_layers = count;
    v->layer_idx[0] = base;
    memset(v->layer_idx + 1, others, sizeof(v->layer_idx) - 1);
    return true;
}

bool ff_vive_vps_layer_count(uint64_t job, uint64_t count)
{
    vps_decode_job(job)->vps->nb_layers = count;
    return true;
}

bool ff_vive_vps_extension(uint64_t job, uint64_t mask, uint64_t pos, uint64_t *next, uint64_t *status)
{
    ViveVPSDecode *d = vps_decode_job(job);
    ff_vive_h26x_at(d->gb, pos);
    int ret = decode_vps_ext(d->gb, d->avctx, d->vps, mask);
    *next = get_bits_count(d->gb);
    *status = ret == AVERROR_PATCHWELCOME ? 2 : ret < 0;
    return true;
}

bool ff_vive_vps_cached(uint64_t job, uint64_t id, const uint8_t *src, size_t size,
                        uint64_t *existing, uint64_t *same)
{
    const HEVCVPS *old = vps_decode_job(job)->ps->vps_list[id];
    *existing = old != NULL;
    *same = 0;
    return !old || vive_hevc_vps_equal(src, size, old->data, old->data_size, same);
}

static int vive_decode_vps(GetBitContext *gb, AVCodecContext *avctx, HEVCParamSets *ps)
{
    ViveVPSDecode d = { .gb = gb, .avctx = avctx, .ps = ps };
    FFViveH26xBits b = ff_vive_h26x_bits(gb);
    uint64_t next, result;
    if (!vive_hevc_decode_vps(b.data, b.bytes, b.pos, b.end, b.limit, (uintptr_t)&d,
                              !!(avctx->err_recognition & AV_EF_EXPLODE), &next, &result)) {
        av_refstruct_unref(&d.vps);
        return AVERROR_INVALIDDATA;
    }
    ff_vive_h26x_at(gb, next);
    switch (result) {
    case 0: return 0;
    case 2: return AVERROR(ENOMEM);
    case 3: return AVERROR_PATCHWELCOME;
    default: return AVERROR_INVALIDDATA;
    }
}
