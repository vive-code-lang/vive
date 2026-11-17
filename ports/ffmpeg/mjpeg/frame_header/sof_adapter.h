/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "sof_vive.h"
#include "sof_formats.h"

typedef struct ViveSOF {
    MJpegDecodeContext *s;
    const uint8_t *marker;
} ViveSOF;

static inline MJpegDecodeContext *sof_context(uint64_t job)
{
    return ((ViveSOF *)(uintptr_t)job)->s;
}

bool ff_vive_sof_reset(uint64_t job)
{
    MJpegDecodeContext *s = sof_context(job);
    s->cur_scan = 0;
    memset(s->upscale_h, 0, sizeof(s->upscale_h));
    memset(s->upscale_v, 0, sizeof(s->upscale_v));
    return true;
}

bool ff_vive_sof_length(uint64_t job, uint64_t *rc, uint64_t *size)
{
    int length = 0;
    *rc = (int64_t)mjpeg_parse_len(sof_context(job), &length, "sof");
    *size = length;
    return true;
}

bool ff_vive_sof_cursor(uint64_t job, uint64_t after)
{
    ViveSOF *frame = (void *)(uintptr_t)job;
    frame->s->gB.buffer = frame->marker + after;
    return true;
}

bool ff_vive_sof_profile(uint64_t job, uint64_t *raw, uint64_t *pegasus, uint64_t *lossless,
                         uint64_t *progressive, uint64_t *ls, uint64_t *bayer, uint64_t *lowres)
{
    MJpegDecodeContext *s = sof_context(job);
    *raw = s->avctx->bits_per_raw_sample; *pegasus = s->pegasus_rct;
    *lossless = s->lossless; *progressive = s->progressive; *ls = s->ls;
    *bayer = s->bayer; *lowres = s->avctx->lowres;
    return true;
}

bool ff_vive_sof_geometry(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *depth,
                          uint64_t *orig, uint64_t *first, uint64_t *multi, uint64_t *num, uint64_t *den)
{
    MJpegDecodeContext *s = sof_context(job);
    *w = s->width; *h = s->height; *depth = s->bits; *orig = s->orig_height;
    *first = s->first_picture; *multi = s->multiscope;
    *num = s->avctx->pkt_timebase.num; *den = s->avctx->pkt_timebase.den;
    return true;
}

bool ff_vive_sof_fields(uint64_t job, uint64_t *interlaced, uint64_t *bottom, uint64_t *polarity,
                        uint64_t *got, uint64_t *n)
{
    MJpegDecodeContext *s = sof_context(job);
    *interlaced = s->interlaced; *bottom = s->bottom_field; *polarity = s->interlace_polarity;
    *got = s->got_picture; *n = s->nb_components;
    return true;
}

bool ff_vive_sof_stream(uint64_t job, uint64_t *smv, uint64_t *tag, uint64_t *frames, uint64_t *size)
{
    MJpegDecodeContext *s = sof_context(job);
    *smv = s->avctx->codec_id == AV_CODEC_ID_SMVJPEG;
    *tag = s->avctx->codec_tag; *frames = s->smv_frames_per_jpeg; *size = s->buf_size;
    return true;
}

bool ff_vive_sof_factor(uint64_t job, uint64_t i, uint64_t *h, uint64_t *v)
{
    MJpegDecodeContext *s = sof_context(job);
    *h = s->h_count[i]; *v = s->v_count[i];
    return true;
}

bool ff_vive_sof_color(uint64_t job, uint64_t *rgb, uint64_t *adobe, uint64_t *itu,
                       uint64_t *force, uint64_t *palette)
{
    MJpegDecodeContext *s = sof_context(job);
    *rgb = s->rgb; *adobe = s->adobe_transform; *itu = s->cs_itu601;
    *force = s->force_pal8; *palette = s->palette_index;
    return true;
}

bool ff_vive_sof_formats(uint64_t job, uint64_t *saved, uint64_t *palette,
                         uint64_t *discard, uint64_t *hardware)
{
    MJpegDecodeContext *s = sof_context(job);
    *saved = s->avctx->pix_fmt == s->hwaccel_sw_pix_fmt;
    *palette = s->avctx->pix_fmt == AV_PIX_FMT_PAL8;
    *discard = s->avctx->skip_frame == AVDISCARD_ALL;
    *hardware = !!s->avctx->hwaccel;
    return true;
}

bool ff_vive_sof_rct(uint64_t job)
{
    sof_context(job)->rct = 1;
    return true;
}

bool ff_vive_sof_precision(uint64_t job, uint64_t bits, uint64_t known)
{
    MJpegDecodeContext *s = sof_context(job);
    av_log(s->avctx, known ? AV_LOG_INFO : AV_LOG_DEBUG, "Changing bps from %d to %d\n",
           s->avctx->bits_per_raw_sample, (int)bits);
    s->avctx->bits_per_raw_sample = bits;
    init_idct(s->avctx);
    return true;
}

bool ff_vive_sof_image_size(uint64_t job, uint64_t w, uint64_t h, uint64_t *rc)
{
    MJpegDecodeContext *s = sof_context(job);
    av_log(s->avctx, AV_LOG_DEBUG, "sof0: picture: %dx%d\n", (int)w, (int)h);
    *rc = (int64_t)av_image_check_size(w, h, 0, s->avctx);
    return true;
}

bool ff_vive_sof_start_components(uint64_t job, uint64_t n)
{
    MJpegDecodeContext *s = sof_context(job);
    s->nb_components = n;
    s->h_max = s->v_max = 1;
    return true;
}

bool ff_vive_sof_put_component(uint64_t job, uint64_t i, uint64_t id, uint64_t table,
                               uint64_t hm, uint64_t vm, uint64_t at)
{
    MJpegDecodeContext *s = sof_context(job);
    s->component_id[i] = id; s->quant_index[i] = table;
    s->h_max = hm; s->v_max = vm;
    return ff_vive_sof_cursor(job, at);
}

bool ff_vive_sof_note_component(uint64_t job, uint64_t i, uint64_t h, uint64_t v)
{
    MJpegDecodeContext *s = sof_context(job);
    av_log(s->avctx, AV_LOG_DEBUG, "component %d %d:%d id: %d quant:%d\n",
           (int)i,(int)h,(int)v,s->component_id[i],s->quant_index[i]);
    return true;
}

bool ff_vive_sof_cmyk(uint64_t job)
{
    sof_context(job)->adobe_transform = 0;
    return true;
}

bool ff_vive_sof_resize(uint64_t job, uint64_t w, uint64_t h, uint64_t bits, uint64_t shape)
{
    MJpegDecodeContext *s = sof_context(job);
    s->width = w; s->height = h; s->bits = bits;
    for (int i = 0; i < MAX_COMPONENTS; i++) {
        unsigned byte = (shape >> (8 * (3 - i))) & 255;
        s->h_count[i] = byte >> 4; s->v_count[i] = byte & 15;
    }
    s->interlaced = s->got_picture = 0;
    return true;
}

bool ff_vive_sof_new_field(uint64_t job, uint64_t bottom, uint64_t top)
{
    MJpegDecodeContext *s = sof_context(job);
    s->interlaced = 1; s->bottom_field = bottom;
    s->picture_ptr->flags |= AV_FRAME_FLAG_INTERLACED | AV_FRAME_FLAG_TOP_FIELD_FIRST * top;
    return true;
}

bool ff_vive_sof_dimensions(uint64_t job, uint64_t w, uint64_t h, uint64_t *status)
{
    *status = (int64_t)ff_set_dimensions(sof_context(job)->avctx, w, h);
    return true;
}

bool ff_vive_sof_display_height(uint64_t job, uint64_t h)
{
    sof_context(job)->avctx->height = h;
    return true;
}

bool ff_vive_sof_coded_height(uint64_t job, uint64_t *h)
{
    *h = sof_context(job)->avctx->coded_height;
    return true;
}

bool ff_vive_sof_end_resize(uint64_t job)
{
    sof_context(job)->first_picture = 0;
    return true;
}

bool ff_vive_sof_note_format(uint64_t job, uint64_t rgb, uint64_t shape)
{
    MJpegDecodeContext *s = sof_context(job);
    s->rgb = rgb;
    av_log(s->avctx, AV_LOG_DEBUG, "pix fmt id %x\n", (unsigned)shape);
    return true;
}

bool ff_vive_sof_set_format(uint64_t job, uint64_t fmt, uint64_t range, uint64_t h, uint64_t v)
{
    MJpegDecodeContext *s = sof_context(job);
    if (fmt) s->avctx->pix_fmt = vive_sof_formats[fmt];
    if (range) s->avctx->color_range = range == 1 ? AVCOL_RANGE_MPEG : AVCOL_RANGE_JPEG;
    AV_WL32(s->upscale_h, h); AV_WL32(s->upscale_v, v);
    return true;
}

bool ff_vive_sof_descriptor(uint64_t job, uint64_t *present)
{
    MJpegDecodeContext *s = sof_context(job);
    s->pix_desc = av_pix_fmt_desc_get(s->avctx->pix_fmt);
    *present = !!s->pix_desc;
    return true;
}

bool ff_vive_sof_negotiate(uint64_t job, uint64_t *state)
{
    MJpegDecodeContext *s = sof_context(job);
    const enum AVPixelFormat choices[] = {
#if CONFIG_MJPEG_NVDEC_HWACCEL
        AV_PIX_FMT_CUDA,
#endif
#if CONFIG_MJPEG_VAAPI_HWACCEL
        AV_PIX_FMT_VAAPI,
#endif
        s->avctx->pix_fmt, AV_PIX_FMT_NONE
    };
    s->hwaccel_pix_fmt = ff_get_format(s->avctx, choices);
    if (s->hwaccel_pix_fmt >= 0) s->hwaccel_sw_pix_fmt = s->avctx->pix_fmt;
    *state = (int64_t)s->hwaccel_pix_fmt;
    return true;
}

bool ff_vive_sof_use_format(uint64_t job)
{
    MJpegDecodeContext *s = sof_context(job);
    s->avctx->pix_fmt = s->hwaccel_pix_fmt;
    return true;
}

bool ff_vive_sof_allocate_frame(uint64_t job, uint64_t *status)
{
    MJpegDecodeContext *s = sof_context(job);
    av_frame_unref(s->picture_ptr);
    *status = (int64_t)ff_get_buffer(s->avctx, s->picture_ptr, AV_GET_BUFFER_FLAG_REF);
    return true;
}

bool ff_vive_sof_ready(uint64_t job)
{
    MJpegDecodeContext *s = sof_context(job);
    s->picture_ptr->pict_type = AV_PICTURE_TYPE_I;
    s->picture_ptr->flags |= AV_FRAME_FLAG_KEY;
    s->got_picture = 1;
    return true;
}

bool ff_vive_sof_clear_palette(uint64_t job)
{
    return vive_mjpeg_sof_clear_palette(sof_context(job)->picture_ptr->data[1], AVPALETTE_SIZE);
}

bool ff_vive_sof_note_frame(uint64_t job)
{
    MJpegDecodeContext *s = sof_context(job);
    ff_dlog(s->avctx, "%d %d %d %d %d %d\n", s->width, s->height, s->linesize[0],
            s->linesize[1], s->interlaced, s->avctx->height);
    return true;
}

bool ff_vive_sof_frame_stride(uint64_t job, uint64_t i, uint64_t *stride)
{
    *stride = (int64_t)sof_context(job)->picture_ptr->linesize[i];
    return true;
}

bool ff_vive_sof_put_stride(uint64_t job, uint64_t i, uint64_t stride)
{
    sof_context(job)->linesize[i] = (int32_t)stride;
    return true;
}

bool ff_vive_sof_allocate_blocks(uint64_t job, uint64_t i, uint64_t size, uint64_t stride, uint64_t *status)
{
    MJpegDecodeContext *s = sof_context(job);
    av_freep(&s->blocks[i]); av_freep(&s->last_nnz[i]);
    s->blocks[i] = av_calloc(size, sizeof(**s->blocks));
    s->last_nnz[i] = av_calloc(size, sizeof(**s->last_nnz));
    if (!s->blocks[i] || !s->last_nnz[i]) {
        *status = (int64_t)AVERROR(ENOMEM);
    } else {
        s->block_stride[i] = stride;
        *status = 0;
    }
    return true;
}

bool ff_vive_sof_blank_bands(uint64_t job)
{
    MJpegDecodeContext *s = sof_context(job);
    memset(s->coefs_finished, 0, sizeof(s->coefs_finished));
    return true;
}

bool ff_vive_sof_hw_storage(uint64_t job, uint64_t *status)
{
    MJpegDecodeContext *s = sof_context(job);
    const FFHWAccel *hw = ffhwaccel(s->avctx->hwaccel);
    s->hwaccel_picture_private = av_mallocz(hw->frame_priv_data_size);
    *status = s->hwaccel_picture_private ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_sof_hw_start(uint64_t job, uint64_t *status)
{
    MJpegDecodeContext *s = sof_context(job);
    const FFHWAccel *hw = ffhwaccel(s->avctx->hwaccel);
    *status = (int64_t)hw->start_frame(s->avctx, NULL, s->raw_image_buffer, s->raw_image_buffer_size);
    return true;
}

bool ff_vive_sof_reject(uint64_t job, uint64_t reason, uint64_t x, uint64_t y, uint64_t z, uint64_t *status)
{
    MJpegDecodeContext *s = sof_context(job);
    int a = x, b = y, detail = z, rc = AVERROR_INVALIDDATA;
    switch (reason) {
    case VIVE_SOF_INVALID: break;
    case VIVE_SOF_DEPTH: av_log(s->avctx, AV_LOG_ERROR, "bits %d is invalid\n", a); break;
    case VIVE_SOF_LOWRES_LOSSLESS: av_log(s->avctx, AV_LOG_ERROR, "lowres is not possible with lossless jpeg\n"); rc = AVERROR(ENOSYS); break;
    case VIVE_SOF_FIELD_COMPONENTS: av_log(s->avctx, AV_LOG_ERROR, "nb_components changing in interlaced picture\n"); break;
    case VIVE_SOF_LS_DEPTH: avpriv_report_missing_feature(s->avctx, "JPEG-LS that is not <= 8 bits/component or 16-bit gray"); rc = AVERROR_PATCHWELCOME; break;
    case VIVE_SOF_COMPONENT_LENGTH: av_log(s->avctx, AV_LOG_ERROR, "decode_sof0: error, len(%d) mismatch %d components\n", a, b); break;
    case VIVE_SOF_QUANTIZER: av_log(s->avctx, AV_LOG_ERROR, "quant_index is invalid\n"); break;
    case VIVE_SOF_SAMPLING: av_log(s->avctx, AV_LOG_ERROR, "Invalid sampling factor in component %d %d:%d\n", a,b,detail); break;
    case VIVE_SOF_LS_SAMPLING: avpriv_report_missing_feature(s->avctx, "Subsampling in JPEG-LS"); rc = AVERROR_PATCHWELCOME; break;
    case VIVE_SOF_BAYER_PROGRESSIVE: avpriv_request_sample(s->avctx, "progressively coded bayer picture"); break;
    case VIVE_SOF_FIELD_PROGRESSIVE: avpriv_request_sample(s->avctx, "progressively coded interlaced picture"); break;
    case VIVE_SOF_PIXEL_LAYOUT: avpriv_report_missing_feature(s->avctx, "Pixel format 0x%x bits:%d", (unsigned)a,b); rc = AVERROR_PATCHWELCOME; break;
    case VIVE_SOF_LOWRES_SAMPLING: avpriv_report_missing_feature(s->avctx, "Lowres for weird subsampling"); rc = AVERROR_PATCHWELCOME; break;
    case VIVE_SOF_LS_COMPONENTS: av_log(s->avctx, AV_LOG_ERROR, "Unsupported number of components %d\n", a); rc = AVERROR_PATCHWELCOME; break;
    case VIVE_SOF_DESCRIPTOR: av_log(s->avctx, AV_LOG_ERROR, "Could not get a pixel format descriptor.\n"); rc = AVERROR_BUG; break;
    case VIVE_SOF_NEGOTIATION: rc = AVERROR(EINVAL); break;
    case VIVE_SOF_CODING_FORMAT: av_log(s->avctx, AV_LOG_ERROR, "Unsupported coding and pixel format combination\n"); rc = AVERROR_PATCHWELCOME; break;
    }
    *status = (int64_t)rc;
    return true;
}

int ff_mjpeg_decode_sof(MJpegDecodeContext *s)
{
    ViveSOF job = {s, s->gB.buffer};
    uint64_t status;
    return vive_mjpeg_sof_header(job.marker, bytestream2_get_bytes_left(&s->gB),
                                 (uintptr_t)&job, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}
