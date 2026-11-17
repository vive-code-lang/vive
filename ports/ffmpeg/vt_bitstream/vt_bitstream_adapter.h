/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg videotoolbox.c, copyright (c) 2012 Sebastien Zwickert. */
#ifdef VIVE_VT_BITSTREAM_LOCAL
#include VIVE_VT_BITSTREAM_LOCAL
#else
#include <vive_vt_bitstream.h>
#endif

/* Storage belongs to FFmpeg until CoreFoundation copies the configuration
 * record. Surface borrows a NAL only for the duration of each measure/write. */
typedef struct {
    const HEVCContext *h;
    uint8_t *data;
    size_t capacity;
} FFViveVTRecord;

typedef struct {
    const uint8_t *data;
    size_t bytes;
    int present;
} FFViveVTParam;

static inline FFViveVTParam vvt_param(const HEVCContext *h, unsigned group, unsigned index)
{
    if (group == 0) {
        const HEVCVPS *p = h->ps.vps_list[index];
        if (p) return (FFViveVTParam){ p->data, p->data_size, 1 };
    } else if (group == 1) {
        const HEVCSPS *p = h->ps.sps_list[index];
        if (p) return (FFViveVTParam){ p->data, p->data_size, 1 };
    } else {
        const HEVCPPS *p = h->ps.pps_list[index];
        if (p) return (FFViveVTParam){ p->data, p->data_size, 1 };
    }
    return (FFViveVTParam){ 0 };
}

bool vvt_parameter_unit(uint64_t job, uint64_t group, uint64_t index, uint64_t at,
                        uint64_t writing, uint64_t *present, uint64_t *bytes)
{
    FFViveVTRecord *q = (FFViveVTRecord *)(uintptr_t)job;
    FFViveVTParam p = vvt_param(q->h, group, index);
    *present = p.present;
    if (!p.present) {
        *bytes = 0;
        return true;
    }
    if (!writing)
        return vive_h26x_escaped_size(p.data, p.bytes, bytes);
    return vive_vt_parameter_unit(p.data, p.bytes, q->data, q->capacity, at, bytes);
}

bool vvt_group_header(uint64_t job, uint64_t at, uint64_t kind, uint64_t count)
{
    FFViveVTRecord *q = (FFViveVTRecord *)(uintptr_t)job;
    return vive_vt_hvcc_group(q->data, q->capacity, at, kind, count);
}

CFDataRef ff_videotoolbox_avcc_extradata_create(AVCodecContext *avctx)
{
    const H264Context *h = avctx->priv_data;
    VTContext *vt = avctx->internal->hwaccel_priv_data;
    const SPS *s = h->ps.sps;
    const PPS *p = h->ps.pps;
    uint64_t capacity, used;
    if (!vive_vt_avcc_size(s->data, s->data_size, p->data, p->data_size, &capacity))
        return NULL;
    uint8_t *data = av_malloc(capacity);
    if (!data)
        return NULL;
    CFDataRef result = NULL;
    if (vive_vt_avcc_write(s->data, s->data_size, p->data, p->data_size, data, capacity,
                           AV_RB24(s->data + 1), &used)) {
        av_assert0(used == capacity);
        if (vt) memcpy(vt->sps, s->data + 1, sizeof(vt->sps));
        result = CFDataCreate(kCFAllocatorDefault, data, used);
    }
    av_free(data);
    return result;
}

CFDataRef ff_videotoolbox_hvcc_extradata_create(AVCodecContext *avctx)
{
    const HEVCContext *h = avctx->priv_data;
    const HEVCPPS *p = h->pps;
    const HEVCSPS *s = p->sps;
    const PTLCommon *ptl = &s->vps->ptl.general_ptl;
    FFViveVTRecord q = { .h = h };
    uint64_t capacity, used;
    if (!vive_vt_hvcc_arrays((uintptr_t)&q, 0, HEVC_MAX_VPS_COUNT, HEVC_MAX_SPS_COUNT,
                             HEVC_MAX_PPS_COUNT, &capacity))
        return NULL;
    q.capacity = capacity;
    q.data = av_malloc(q.capacity);
    if (!q.data)
        return NULL;
    CFDataRef result = NULL;
    if (vive_vt_hvcc_header(ptl->profile_compatibility_flag, sizeof(ptl->profile_compatibility_flag),
            q.data, q.capacity, ptl->profile_space, ptl->tier_flag, ptl->profile_idc,
            ptl->progressive_source_flag, ptl->interlaced_source_flag,
            ptl->non_packed_constraint_flag, ptl->frame_only_constraint_flag,
            ptl->level_idc, s->vui.min_spatial_segmentation_idc, p->entropy_coding_sync_enabled_flag,
            p->tiles_enabled_flag, s->chroma_format_idc, s->bit_depth, s->bit_depth_chroma,
            s->max_sub_layers, s->temporal_id_nesting) &&
        vive_vt_hvcc_arrays((uintptr_t)&q, 1, HEVC_MAX_VPS_COUNT, HEVC_MAX_SPS_COUNT,
                            HEVC_MAX_PPS_COUNT, &used)) {
        av_assert0(used == capacity);
        result = CFDataCreate(kCFAllocatorDefault, q.data, used);
    }
    av_free(q.data);
    return result;
}

static int vvt_store(VTContext *vt, const uint8_t *src, uint32_t bytes, size_t at, int prefix)
{
    size_t needed = at + bytes + (prefix ? 4 : 0);
    uint8_t *data = av_fast_realloc(vt->bitstream, &vt->allocated_size, needed);
    if (!data)
        return AVERROR(ENOMEM);
    vt->bitstream = data;
    uint64_t used;
    if (!vive_vt_packet_write(src, bytes, data + at, vt->allocated_size - at, prefix, &used))
        return AVERROR_INVALIDDATA;
    vt->bitstream_size = at + used;
    return 0;
}

int ff_videotoolbox_buffer_copy(VTContext *vt, const uint8_t *src, uint32_t bytes)
{
    return vvt_store(vt, src, bytes, 0, 0);
}

int ff_videotoolbox_buffer_append(VTContext *vt, const uint8_t *src, uint32_t bytes)
{
    return vvt_store(vt, src, bytes, vt->bitstream_size, 0);
}

static int videotoolbox_common_decode_slice(AVCodecContext *avctx, const uint8_t *src, uint32_t bytes)
{
    VTContext *vt = avctx->internal->hwaccel_priv_data;
    return vvt_store(vt, src, bytes, vt->bitstream_size, 1);
}

typedef struct {
    AVCodecContext *avctx;
    const uint8_t *src;
    uint32_t bytes;
} FFViveVTChunk;

bool vvt_copy_sample(uint64_t handle, uint64_t *status)
{
    FFViveVTChunk *c = (FFViveVTChunk *)(uintptr_t)handle;
    *status = ff_videotoolbox_buffer_copy(c->avctx->internal->hwaccel_priv_data, c->src, c->bytes);
    return true;
}

bool vvt_add_unit(uint64_t handle, uint64_t *status)
{
    FFViveVTChunk *c = (FFViveVTChunk *)(uintptr_t)handle;
    *status = videotoolbox_common_decode_slice(c->avctx, c->src, c->bytes);
    return true;
}

bool vvt_initial_sps(uint64_t handle, uint64_t *signature)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)handle;
    const H264Context *h = avctx->priv_data;
    *signature = AV_RB24(h->ps.sps->data + 1);
    return true;
}

static int vvt_avc_ingest(AVCodecContext *avctx, const uint8_t *src, uint32_t bytes, int start)
{
    const H264Context *h = avctx->priv_data;
    FFViveVTChunk c = { avctx, src, bytes };
    uint64_t status;
    return vive_vt_avc_packet((uintptr_t)&c, h->is_avc, start, &status) ? (int)status : AVERROR_INVALIDDATA;
}

int ff_videotoolbox_h264_start_frame(AVCodecContext *avctx, const AVBufferRef *buffer_ref,
                                     const uint8_t *src, uint32_t bytes)
{
    return vvt_avc_ingest(avctx, src, bytes, 1);
}

int ff_videotoolbox_h264_decode_slice(AVCodecContext *avctx, const uint8_t *src, uint32_t bytes)
{
    return vvt_avc_ingest(avctx, src, bytes, 0);
}

static int videotoolbox_h264_decode_params(AVCodecContext *avctx, int type, const uint8_t *src,
                                          uint32_t bytes)
{
    VTContext *vt = avctx->internal->hwaccel_priv_data;
    uint64_t changed;
    if (!vive_vt_avc_parameters(src, bytes, vt->sps, sizeof(vt->sps), (uintptr_t)avctx, type, &changed))
        return AVERROR_INVALIDDATA;
    vt->reconfig_needed |= changed;
    return ff_videotoolbox_h264_decode_slice(avctx, src, bytes);
}

static CFDataRef videotoolbox_esds_extradata_create(AVCodecContext *avctx)
{
    size_t capacity = avctx->extradata_size + (size_t)29 + VIDEOTOOLBOX_ESDS_EXTRADATA_PADDING;
    uint8_t *data = av_mallocz(capacity);
    if (!data)
        return NULL;
    uint64_t used;
    CFDataRef record = NULL;
    if (vive_vt_esds_write(avctx->extradata, avctx->extradata_size, data, capacity, &used))
        record = CFDataCreate(kCFAllocatorDefault, data, used);
    av_free(data);
    return record;
}

static enum AVPixelFormat videotoolbox_best_pixel_format(AVCodecContext *avctx)
{
    static const enum AVPixelFormat formats[][3] = {
        { AV_PIX_FMT_NV12, AV_PIX_FMT_P010 },
        { AV_PIX_FMT_NV16, AV_PIX_FMT_P210, AV_PIX_FMT_P216 },
        { AV_PIX_FMT_NV24, AV_PIX_FMT_P410, AV_PIX_FMT_P416 },
        { AV_PIX_FMT_AYUV, AV_PIX_FMT_AYUV64 },
    };
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(avctx->sw_pix_fmt);
    if (!d)
        return AV_PIX_FMT_NV12;
    uint64_t family, precision;
    av_assert0(vive_vt_pixel_layout(d->comp[0].depth, d->log2_chroma_w, d->log2_chroma_h,
        !!(d->flags & AV_PIX_FMT_FLAG_ALPHA),
        HAVE_KCVPIXELFORMATTYPE_444YPCBCR16BIPLANARVIDEORANGE,
        HAVE_KCVPIXELFORMATTYPE_444YPCBCR10BIPLANARVIDEORANGE,
        HAVE_KCVPIXELFORMATTYPE_444YPCBCR8BIPLANARVIDEORANGE,
        HAVE_KCVPIXELFORMATTYPE_422YPCBCR10BIPLANARVIDEORANGE,
        HAVE_KCVPIXELFORMATTYPE_422YPCBCR8BIPLANARVIDEORANGE,
        HAVE_KCVPIXELFORMATTYPE_420YPCBCR10BIPLANARVIDEORANGE, &family, &precision));
    return formats[family][precision];
}
