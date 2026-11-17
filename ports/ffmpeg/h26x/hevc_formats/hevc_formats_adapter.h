/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_formats.h>

/* These tables bind compact Surface IDs to FFmpeg's public enumeration,
 * including the native-endian aliases selected by this build. */
static const enum AVPixelFormat hevc_software_formats[] = {
    AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUVJ420P, AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV444P,
    AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV422P10LE, AV_PIX_FMT_YUV444P10, AV_PIX_FMT_YUV420P12,
    AV_PIX_FMT_YUV444P12, AV_PIX_FMT_YUV422P12
};
static const enum AVPixelFormat hevc_alpha_formats[] = {
    AV_PIX_FMT_YUVA420P, AV_PIX_FMT_YUVA420P10, AV_PIX_FMT_YUVA444P, AV_PIX_FMT_YUVA422P,
    AV_PIX_FMT_YUVA422P10LE, AV_PIX_FMT_YUVA444P10, AV_PIX_FMT_YUVA444P12, AV_PIX_FMT_YUVA422P12
};
static const enum AVPixelFormat hevc_hw_formats[] = {
    AV_PIX_FMT_DXVA2_VLD, AV_PIX_FMT_D3D11VA_VLD, AV_PIX_FMT_D3D11, AV_PIX_FMT_D3D12,
    AV_PIX_FMT_VAAPI, AV_PIX_FMT_VDPAU, AV_PIX_FMT_CUDA, AV_PIX_FMT_VIDEOTOOLBOX, AV_PIX_FMT_VULKAN
};

typedef struct FFViveHevcFormats {
    HEVCContext *s;
    const HEVCSPS *sps;
    const HEVCVPS *vps;
    unsigned capabilities;
    enum AVPixelFormat offered[FF_ARRAY_ELEMS(hevc_hw_formats) + 3];
} FFViveHevcFormats;

static inline FFViveHevcFormats *hevc_formats(uint64_t ref)
{
    return (FFViveHevcFormats *)(uintptr_t)ref;
}

bool ff_vive_hfmt_alpha_state(uint64_t ref, uint64_t *layers, uint64_t *second, uint64_t *aux)
{
    const HEVCVPS *v = hevc_formats(ref)->s->vps;
    *layers = v->nb_layers;
    *second = v->layer_id_in_nuh[1];
    *aux = v->scalability_mask_flag & HEVC_SCALABILITY_AUXILIARY;
    return true;
}

bool ff_vive_hfmt_alpha_note(uint64_t ref, uint64_t value)
{
    av_log(hevc_formats(ref)->s->avctx, AV_LOG_DEBUG, "Multi layer video, %s alpha video\n", value ? "is" : "not");
    return true;
}

bool ff_vive_hfmt_views(uint64_t ref, uint64_t *layers, uint64_t *requested, uint64_t *left,
                        uint64_t *right, uint64_t *displays, uint64_t *capacity)
{
    FFViveHevcFormats *j = hevc_formats(ref);
    const HEVCSEITDRDI *d = &j->s->sei.tdrdi;
    *layers = j->vps->nb_layers;
    *requested = j->s->nb_view_ids;
    *displays = d->num_ref_displays;
    *left = d->left_view_id[0];
    *right = d->right_view_id[0];
    *capacity = FF_ARRAY_ELEMS(j->s->layers);
    return true;
}

bool ff_vive_hfmt_has_alpha(uint64_t ref, uint64_t *value)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(hevc_formats(ref)->s->avctx->pix_fmt);
    *value = !!(desc->flags & AV_PIX_FMT_FLAG_ALPHA);
    return true;
}

bool ff_vive_hfmt_view_id(uint64_t ref, uint64_t i, uint64_t *id)
{
    *id = hevc_formats(ref)->vps->view_id[i];
    return true;
}

bool ff_vive_hfmt_requested(uint64_t ref, uint64_t i, uint64_t *id)
{
    *id = (uint32_t)hevc_formats(ref)->s->view_ids[i];
    return true;
}

bool ff_vive_hfmt_masks(uint64_t ref, uint64_t decode, uint64_t display)
{
    HEVCContext *s = hevc_formats(ref)->s;
    s->layers_active_decode = decode;
    s->layers_active_output = display;
    return true;
}

bool ff_vive_hfmt_mask_note(uint64_t ref, uint64_t decode, uint64_t display)
{
    av_log(hevc_formats(ref)->s->avctx, AV_LOG_DEBUG, "decode/output layers: %x/%x\n",
           (unsigned)decode, (unsigned)display);
    return true;
}

bool ff_vive_hfmt_view_error(uint64_t ref, uint64_t reason, uint64_t value, uint64_t *status)
{
    AVCodecContext *avctx = hevc_formats(ref)->s->avctx;
    *status = (uint32_t)AVERROR(EINVAL);
    switch (reason) {
    case 0: av_log(avctx, AV_LOG_ERROR, "Invalid view ID requested: %d\n", (int32_t)value); break;
    case 1: av_log(avctx, AV_LOG_ERROR, "View ID %d not present in VPS\n", (int32_t)value); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "No layers selected\n"); *status = (uint32_t)AVERROR_BUG; break;
    case 3: av_log(avctx, AV_LOG_ERROR, "Too many layers requested: %u\n", (unsigned)value); break;
    case 4: *status = (uint32_t)AVERROR(ENOMEM); break;
    }
    return true;
}

bool ff_vive_hfmt_clear(uint64_t ref)
{
    HEVCContext *s = hevc_formats(ref)->s;
    av_freep(&s->view_ids_available);
    s->nb_view_ids_available = 0;
    av_freep(&s->view_pos_available);
    s->nb_view_pos_available = 0;
    return true;
}

bool ff_vive_hfmt_new(uint64_t ref, uint64_t pos, uint64_t count, uint64_t *ok)
{
    HEVCContext *s = hevc_formats(ref)->s;
    unsigned **field = pos ? &s->view_pos_available : &s->view_ids_available;
    *field = av_calloc(count, sizeof(**field));
    *ok = *field != NULL;
    return true;
}

bool ff_vive_hfmt_set_id(uint64_t ref, uint64_t i, uint64_t id)
{
    hevc_formats(ref)->s->view_ids_available[i] = id;
    return true;
}

bool ff_vive_hfmt_set_pos(uint64_t ref, uint64_t i, uint64_t position)
{
    static const unsigned values[] = { AV_STEREO3D_VIEW_UNSPEC, AV_STEREO3D_VIEW_LEFT, AV_STEREO3D_VIEW_RIGHT };
    hevc_formats(ref)->s->view_pos_available[i] = values[position];
    return true;
}

bool ff_vive_hfmt_counts(uint64_t ref, uint64_t ids, uint64_t pos)
{
    hevc_formats(ref)->s->nb_view_ids_available = ids;
    hevc_formats(ref)->s->nb_view_pos_available = pos;
    return true;
}

bool ff_vive_hfmt_prepare(uint64_t ref, uint64_t alpha, uint64_t *unsupported)
{
    FFViveHevcFormats *j = hevc_formats(ref);
    uint8_t order[FF_ARRAY_ELEMS(hevc_hw_formats) + 2];
    uint64_t used;
    size_t family;
    for (family = 0; family < FF_ARRAY_ELEMS(hevc_software_formats); family++)
        if (hevc_software_formats[family] == j->sps->pix_fmt)
            break;
    if (!vive_hevc_format_order(order, sizeof(order), family, j->capabilities, alpha, &used, unsupported))
        return false;
    for (size_t i = 0; i < used; i++) {
        unsigned id = order[i];
        j->offered[i] = id == 32 ? j->sps->pix_fmt : id >= 16 ? hevc_alpha_formats[id - 16]
                                                                : hevc_hw_formats[id - 1];
    }
    j->offered[used] = AV_PIX_FMT_NONE;
    return true;
}

bool ff_vive_hfmt_warn_alpha(uint64_t ref)
{
    FFViveHevcFormats *j = hevc_formats(ref);
    av_log(j->s->avctx, AV_LOG_WARNING, "No alpha pixel format map for %s\n", av_get_pix_fmt_name(j->sps->pix_fmt));
    return true;
}

bool ff_vive_hfmt_negotiate(uint64_t ref, uint64_t *format)
{
    FFViveHevcFormats *j = hevc_formats(ref);
    *format = (uint32_t)ff_get_format(j->s->avctx, j->offered);
    return true;
}

bool ff_vive_hfmt_set_format(uint64_t ref, uint64_t format)
{
    hevc_formats(ref)->s->avctx->pix_fmt = (enum AVPixelFormat)format;
    return true;
}

static int export_multilayer(HEVCContext *s, const HEVCVPS *vps)
{
    FFViveHevcFormats job = { .s = s, .vps = vps };
    uint64_t status;
    return vive_hevc_export_views((uintptr_t)&job, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}

int ff_hevc_is_alpha_video(const HEVCContext *s)
{
    FFViveHevcFormats job = { .s = (HEVCContext *)s };
    uint64_t value;
    vive_hevc_alpha_video((uintptr_t)&job, &value);
    return (int)value;
}

static enum AVPixelFormat get_format(HEVCContext *s, const HEVCSPS *sps)
{
    FFViveHevcFormats job = {
        .s = s, .sps = sps, .vps = sps->vps,
        .capabilities = CONFIG_HEVC_DXVA2_HWACCEL | (CONFIG_HEVC_D3D11VA_HWACCEL * 6) |
                        (CONFIG_HEVC_D3D12VA_HWACCEL << 3) | (CONFIG_HEVC_VAAPI_HWACCEL << 4) |
                        (CONFIG_HEVC_VDPAU_HWACCEL << 5) | (CONFIG_HEVC_NVDEC_HWACCEL << 6) |
                        (CONFIG_HEVC_VIDEOTOOLBOX_HWACCEL << 7) | (CONFIG_HEVC_VULKAN_HWACCEL << 8),
    };
    uint64_t status;
    return vive_hevc_select_format((uintptr_t)&job, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}
