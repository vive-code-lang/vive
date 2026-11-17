/* SPDX-License-Identifier: LGPL-2.1-or-later
 * HEVC parameter-set decoding. Copyright 2012–2013 Guillaume Martres,
 * Mickael Raulet and Gildas Cocherel, and 2013 Vittorio Giovara.
 */
#include <vive_hevc_vps_extension.h>

typedef struct ViveVPSExt {
    GetBitContext *bits;
    AVCodecContext *log;
    HEVCVPS *vps;
    PTL profile;
} ViveVPSExt;

static inline ViveVPSExt *vx_job(uint64_t address)
{
    return (ViveVPSExt *)(uintptr_t)address;
}

bool ff_vive_vx_inputs(uint64_t address, uint64_t *layers, uint64_t *sets,
                      uint64_t *base, uint64_t *extra)
{
    HEVCVPS *vps = vx_job(address)->vps;
    *layers = vps->vps_max_layers;
    *sets = vps->vps_num_layer_sets;
    *base = vps->layer_id_in_nuh[0];
    *extra = vps->num_add_layer_sets;
    return true;
}

bool ff_vive_vx_bits(uint64_t addr, uint64_t width, uint64_t *value)
{
    GetBitContext *gb = vx_job(addr)->bits;
    *value = width == 1 ? get_bits1(gb) : get_bits_long(gb, width);
    return true;
}

#define VX_READ(name, operation) \
    bool ff_vive_vx_##name(uint64_t addr, uint64_t *value) { \
        *value = (uint32_t)operation(vx_job(addr)->bits); \
        return true; \
    }
VX_READ(ue, get_ue_golomb)
VX_READ(ue31, get_ue_golomb_31)
VX_READ(ue_long, get_ue_golomb_long)
#undef VX_READ

bool ff_vive_vx_align(uint64_t addr)
{
    align_get_bits(vx_job(addr)->bits);
    return true;
}

bool ff_vive_vx_skip(uint64_t addr, uint64_t width)
{
    skip_bits_long(vx_job(addr)->bits, width);
    return true;
}

bool ff_vive_vx_profile(uint64_t addr, uint64_t present, uint64_t *valid)
{
    ViveVPSExt *job = vx_job(addr);
    *valid = parse_ptl(job->bits, job->log, present, &job->profile,
                       job->vps->vps_max_sub_layers) >= 0;
    return true;
}

#define VX_WRITE(name, member) \
    bool ff_vive_vx_##name(uint64_t addr, uint64_t value) { \
        vx_job(addr)->vps->member = value; \
        return true; \
    }
VX_WRITE(layer_count, nb_layers)
VX_WRITE(scalability, scalability_mask_flag)
VX_WRITE(direct_ref, num_direct_ref_layers[1])
VX_WRITE(extra_sets, num_add_layer_sets)
VX_WRITE(output_sets, num_output_layer_sets)
VX_WRITE(ref_layers_active, default_ref_layers_active)
VX_WRITE(output_layers, ols[1])
VX_WRITE(chroma, rep_format.chroma_format_idc)
VX_WRITE(separate_plane, rep_format.separate_colour_plane_flag)
VX_WRITE(no_poc, poc_lsb_not_present)
#undef VX_WRITE

bool ff_vive_vx_map_layer(uint64_t addr, uint64_t id)
{
    HEVCVPS *vps = vx_job(addr)->vps;
    vps->layer_idx[id] = 1;
    vps->layer_id_in_nuh[1] = id;
    return true;
}

bool ff_vive_vx_view_id(uint64_t addr, uint64_t i, uint64_t id)
{
    vx_job(addr)->vps->view_id[i] = id;
    return true;
}

bool ff_vive_vx_geometry(uint64_t addr, uint64_t width, uint64_t height)
{
    RepFormat *f = &vx_job(addr)->vps->rep_format;
    f->pic_width_in_luma_samples = width;
    f->pic_height_in_luma_samples = height;
    return true;
}

bool ff_vive_vx_depth(uint64_t addr, uint64_t y, uint64_t uv)
{
    RepFormat *f = &vx_job(addr)->vps->rep_format;
    f->bit_depth_luma = y;
    f->bit_depth_chroma = uv;
    return true;
}

bool ff_vive_vx_window(uint64_t addr, uint64_t l, uint64_t r, uint64_t t, uint64_t b)
{
    RepFormat *f = &vx_job(addr)->vps->rep_format;
    f->conf_win_left_offset = l;
    f->conf_win_right_offset = r;
    f->conf_win_top_offset = t;
    f->conf_win_bottom_offset = b;
    return true;
}

bool ff_vive_vx_prediction(uint64_t addr, uint64_t maximum, uint64_t aligned)
{
    HEVCVPS *vps = vx_job(addr)->vps;
    vps->max_one_active_ref_layer = maximum;
    vps->poc_lsb_aligned = aligned;
    return true;
}

bool ff_vive_vx_dpb(uint64_t addr, uint64_t buffering, uint64_t reorder, uint64_t latency)
{
    HEVCVPS *vps = vx_job(addr)->vps;
    vps->dpb_size.max_dec_pic_buffering = buffering;
    vps->dpb_size.max_num_reorder_pics = reorder;
    vps->dpb_size.max_latency_increase = latency;
    return true;
}

bool ff_vive_vx_notice(uint64_t addr, uint64_t code, uint64_t a, uint64_t b)
{
    static const struct { int level; const char *message; } messages[] = {
        [1] = { AV_LOG_VERBOSE, "Ignoring VPS extensions with a single layer\n" },
        [2] = { AV_LOG_ERROR, "VPS has %d layers, only 2 layers are supported\n" },
        [3] = { AV_LOG_ERROR, "VPS has %d layer sets, only 2 layer sets are supported\n" },
        [4] = { AV_LOG_ERROR, "Missing scalability mask\n" },
        [5] = { AV_LOG_ERROR, "Scalability type %d not supported\n" },
        [6] = { AV_LOG_WARNING, "Multiple scalability types presented\n" },
        [7] = { AV_LOG_ERROR, "Invalid layer_id_in_nuh[1]: %d\n" },
        [8] = { AV_LOG_WARNING, "Unsupported dimension_id %d for HEVC_SCALABILITY_AUXILIARY\n" },
        [9] = { AV_LOG_WARNING, "Unsupported num_add_layer_sets: %d\n" },
        [10] = { AV_LOG_ERROR, "Unexpected num_add_olss: %d\n" },
        [11] = { AV_LOG_WARNING, "Unsupported default_output_layer_idc: %d\n" },
        [12] = { AV_LOG_ERROR, "Unexpected extra rep formats\n" },
        [13] = { AV_LOG_ERROR, "chroma_and_bit_depth_vps_present_flag=0 in first rep_format\n" },
        [14] = { AV_LOG_ERROR, "Unsupported bit depth: %d %d\n" },
        [15] = { AV_LOG_ERROR, "Invalid direct_dep_type_len: %d\n" },
        [16] = { AV_LOG_WARNING, "Unsupported direct_dep_type: %d\n" },
        [17] = { AV_LOG_ERROR, "vps_non_vui_extension_length too large: %u\n" },
        [18] = { AV_LOG_WARNING, "VPS VUI not supported\n" },
        [19] = { AV_LOG_ERROR, "Dependent layer not included in layer ID?\n" },
        [20] = { AV_LOG_ERROR, "Invalid PTL index: %d\n" },
    };
    if (code == 17)
        av_log(vx_job(addr)->log, messages[code].level, messages[code].message, (unsigned)a);
    else
        av_log(vx_job(addr)->log, messages[code].level, messages[code].message,
               (int32_t)a, (int32_t)b);
    return true;
}

static int decode_vps_ext(GetBitContext *gb, AVCodecContext *avctx, HEVCVPS *vps,
                          uint64_t layer1_id_included)
{
    ViveVPSExt job = { .bits = gb, .log = avctx, .vps = vps };
    uint64_t status;
    if (!vive_hevc_vps_extension((uintptr_t)&job, layer1_id_included, &status))
        return AVERROR_INVALIDDATA;
    return status == 2 ? AVERROR_PATCHWELCOME : status == 1 ? AVERROR_INVALIDDATA : 0;
}
