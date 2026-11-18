/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg n8.1.1 ProRes decoder. Copyright 2010–2011 Maxim Poliakovski and Elvis Presley. */
typedef struct ProresFrameJob {
    AVCodecContext *avctx;
    ProresContext *ctx;
    AVPacket *packet;
    AVFrame *frame;
    int *got;
    int result;
} ProresFrameJob;

static inline ProresFrameJob *pr_job(uint64_t key)
{
    return (ProresFrameJob *)(uintptr_t)key;
}

static bool pr_status(ProresFrameJob *job, int ret)
{
    if (ret < 0) job->result = ret;
    return ret >= 0;
}

bool ff_vive_pr_bad(uint64_t key, uint64_t reason)
{
    static const char *const messages[] = {
        "", "wrong frame header size", "unsupported version", "invalid alpha mode",
        "truncated quantization matrix", "wrong picture header size", "wrong picture data size",
        "unsupported slice resolution", "empty slice table", "wrong slice count",
        "wrong slice data size", "slice out of bounds", "wrong macroblock count",
    };
    ProresFrameJob *j = pr_job(key);
    av_log(j->avctx, AV_LOG_ERROR, "%s\n", messages[reason]);
    j->result = reason == 2 ? AVERROR_PATCHWELCOME : reason == 8 ? AVERROR(EINVAL) : AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_pr_dimensions(uint64_t key, uint64_t width, uint64_t height, uint64_t *changed)
{
    ProresFrameJob *j = pr_job(key);
    *changed = width != j->avctx->width || height != j->avctx->height;
    if (!*changed) return true;
    av_log(j->avctx, AV_LOG_WARNING, "picture resolution change: %dx%d -> %dx%d\n",
           j->avctx->width, j->avctx->height, (int)width, (int)height);
    return pr_status(j, ff_set_dimensions(j->avctx, width, height));
}
bool ff_vive_pr_raw(uint64_t key, uint64_t field, uint64_t alpha, uint64_t *old)
{
    ProresContext *ctx = pr_job(key)->ctx;
    *old = ctx->frame_type;
    ctx->frame_type = field;
    ctx->alpha_info = alpha;
    return true;
}
bool ff_vive_pr_format(uint64_t key, uint64_t field, uint64_t alpha, uint64_t pixel, uint64_t force)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUVA422P10, AV_PIX_FMT_YUV444P10, AV_PIX_FMT_YUVA444P10,
        AV_PIX_FMT_YUV422P12, AV_PIX_FMT_YUVA422P12, AV_PIX_FMT_YUV444P12, AV_PIX_FMT_YUVA444P12,
    };
    ProresFrameJob *j = pr_job(key);
    ProresContext *ctx = j->ctx;
    ctx->alpha_info = alpha;
    ctx->scan = field ? ctx->interlaced_scan : ctx->progressive_scan;
    if (field) j->frame->flags |= AV_FRAME_FLAG_INTERLACED;
    if (field == 1) j->frame->flags |= AV_FRAME_FLAG_TOP_FIELD_FIRST;
    if (!force && ctx->pix_fmt == formats[pixel]) return true;
    ctx->pix_fmt = formats[pixel];
#if HWACCEL_MAX
    enum AVPixelFormat choices[HWACCEL_MAX + 2], *p = choices;
#if CONFIG_PRORES_VIDEOTOOLBOX_HWACCEL
    *p++ = AV_PIX_FMT_VIDEOTOOLBOX;
#endif
#if CONFIG_PRORES_VULKAN_HWACCEL
    *p++ = AV_PIX_FMT_VULKAN;
#endif
    *p++ = ctx->pix_fmt;
    *p = AV_PIX_FMT_NONE;
    int ret = ff_get_format(j->avctx, choices);
    if (!pr_status(j, ret)) return false;
    j->avctx->pix_fmt = ret;
#else
    j->avctx->pix_fmt = ctx->pix_fmt;
#endif
    return true;
}
bool ff_vive_pr_color(uint64_t key, uint64_t primaries, uint64_t transfer, uint64_t matrix)
{
    AVCodecContext *avctx = pr_job(key)->avctx;
    avctx->color_primaries = primaries;
    avctx->color_trc = transfer;
    avctx->colorspace = matrix;
    avctx->color_range = AVCOL_RANGE_MPEG;
    return true;
}
bool ff_vive_pr_quant(uint64_t key, uint64_t chroma, uint64_t explicit, uint64_t offset)
{
    ProresFrameJob *j = pr_job(key);
    uint8_t *dst = chroma ? j->ctx->qmat_chroma : j->ctx->qmat_luma;
    return vive_prores_read_quant(j->packet->data, j->packet->size, j->ctx->prodsp.idct_permutation, 64,
                                  chroma ? j->ctx->qmat_luma : NULL, chroma ? 64 : 0,
                                  dst, 64, offset, explicit);
}
bool ff_vive_pr_size(uint64_t key, uint64_t *width, uint64_t *height)
{
    const AVCodecContext *avctx = pr_job(key)->avctx;
    *width = avctx->width;
    *height = avctx->height;
    return true;
}
bool ff_vive_pr_geometry(uint64_t key, uint64_t mbw, uint64_t mbh, uint64_t width, uint64_t count, uint64_t *replace)
{
    ProresContext *ctx = pr_job(key)->ctx;
    ctx->mb_width = mbw;
    ctx->mb_height = mbh;
    ctx->slice_mb_width = width;
    ctx->slice_mb_height = 1;
    *replace = !ctx->slices || ctx->slice_count != count;
    return true;
}
bool ff_vive_pr_table_reset(uint64_t key)
{
    ProresContext *ctx = pr_job(key)->ctx;
    av_freep(&ctx->slices);
    ctx->slice_count = 0;
    return true;
}
bool ff_vive_pr_table_alloc(uint64_t key, uint64_t count, uint64_t *array)
{
    SliceContext *slices = av_calloc(count, sizeof(*slices));
    if (!slices) return pr_status(pr_job(key), AVERROR(ENOMEM));
    *array = (uintptr_t)slices;
    return true;
}
bool ff_vive_pr_table_adopt(uint64_t key, uint64_t array, uint64_t count)
{
    ProresContext *ctx = pr_job(key)->ctx;
    ctx->slices = (SliceContext *)(uintptr_t)array;
    ctx->slice_count = count;
    return true;
}
bool ff_vive_pr_slice(uint64_t key, uint64_t i, uint64_t offset, uint64_t length, uint64_t x, uint64_t y, uint64_t count)
{
    ProresFrameJob *j = pr_job(key);
    SliceContext *s = &j->ctx->slices[i];
    s->data = j->packet->data + offset;
    s->data_size = length;
    s->mb_x = x;
    s->mb_y = y;
    s->mb_count = count;
    return true;
}
bool ff_vive_pr_begin(uint64_t key)
{
    ProresFrameJob *j = pr_job(key);
    j->ctx->frame = j->frame;
    j->ctx->first_field = 1;
    return true;
}
bool ff_vive_pr_frame_buffer(uint64_t key)
{
    ProresFrameJob *j = pr_job(key);
    return pr_status(j, ff_thread_get_buffer(j->avctx, j->frame, 0));
}
bool ff_vive_pr_hw_drop(uint64_t key)
{
    av_refstruct_unref(&pr_job(key)->ctx->hwaccel_picture_private);
    return true;
}
bool ff_vive_pr_hw_alloc(uint64_t key)
{
    ProresFrameJob *j = pr_job(key);
    return pr_status(j, ff_hwaccel_frame_priv_alloc(j->avctx, &j->ctx->hwaccel_picture_private));
}
bool ff_vive_pr_finish_setup(uint64_t key, uint64_t *hardware)
{
    ProresFrameJob *j = pr_job(key);
    ff_thread_finish_setup(j->avctx);
    *hardware = HWACCEL_MAX && j->avctx->hwaccel;
    return true;
}
bool ff_vive_pr_hw_start(uint64_t key)
{
    ProresFrameJob *j = pr_job(key);
    const FFHWAccel *hw = ffhwaccel(j->avctx->hwaccel);
    return pr_status(j, hw->start_frame(j->avctx, j->packet->buf, j->packet->data, j->packet->size));
}
bool ff_vive_pr_hw_slice(uint64_t key, uint64_t index)
{
    ProresFrameJob *j = pr_job(key);
    const SliceContext *s = &j->ctx->slices[index];
    return pr_status(j, ffhwaccel(j->avctx->hwaccel)->decode_slice(j->avctx, s->data, s->data_size));
}
bool ff_vive_pr_hw_end(uint64_t key)
{
    ProresFrameJob *j = pr_job(key);
    return pr_status(j, ffhwaccel(j->avctx->hwaccel)->end_frame(j->avctx));
}
bool ff_vive_pr_execute(uint64_t key)
{
    ProresFrameJob *j = pr_job(key);
    j->avctx->execute2(j->avctx, prores_vive_slice_thread, j->packet, NULL, j->ctx->slice_count);
    return true;
}
bool ff_vive_pr_failed(uint64_t key, uint64_t index, uint64_t *bad)
{
    *bad = pr_job(key)->ctx->slices[index].ret < 0;
    return true;
}
bool ff_vive_pr_damage(uint64_t key, uint64_t total)
{
    ProresFrameJob *j = pr_job(key);
    j->frame->decode_error_flags = FF_DECODE_ERROR_INVALID_BITSTREAM;
    return !total || pr_status(j, j->ctx->slices[0].ret);
}
bool ff_vive_pr_second(uint64_t key)
{
    pr_job(key)->ctx->first_field = 0;
    return true;
}
bool ff_vive_pr_publish(uint64_t key, uint64_t got)
{
    ProresFrameJob *j = pr_job(key);
    if (got) *j->got = 1;
    j->result = got ? j->packet->size : 0;
    return true;
}
static av_cold int prores_vive_init(AVCodecContext *avctx)
{
    ProresContext *ctx = avctx->priv_data;
    static const int profiles[] = {
        AV_PROFILE_PRORES_PROXY, AV_PROFILE_PRORES_LT, AV_PROFILE_PRORES_STANDARD,
        AV_PROFILE_PRORES_HQ, AV_PROFILE_PRORES_4444, AV_PROFILE_PRORES_XQ, AV_PROFILE_UNKNOWN,
    };
    struct vive_prores_decode_profile_result setup = vive_prores_decode_profile(avctx->codec_tag);
    avctx->bits_per_raw_sample = setup.out_depth;
    avctx->profile = profiles[setup.out_profile];
    if (avctx->profile == AV_PROFILE_UNKNOWN)
        av_log(avctx, AV_LOG_WARNING, "Unknown prores profile %d\n", avctx->codec_tag);
#if !CONFIG_LIBVIVE_PRORES_ALPHA
    ctx->unpack_alpha = setup.out_depth == 10 ? unpack_alpha_10 : unpack_alpha_12;
#endif
    av_log(avctx, AV_LOG_DEBUG, "Auto bitdepth precision. Use %db decoding based on codec tag.\n",
           avctx->bits_per_raw_sample);
    ff_blockdsp_init(&ctx->bdsp);
    ff_proresdsp_init(&ctx->prodsp, setup.out_depth);
    av_assert0(vive_prores_permute(ff_prores_progressive_scan, 64, ctx->prodsp.idct_permutation, 64,
                                  ctx->progressive_scan, 64));
    av_assert0(vive_prores_permute(ff_prores_interlaced_scan, 64, ctx->prodsp.idct_permutation, 64,
                                  ctx->interlaced_scan, 64));
    ctx->pix_fmt = AV_PIX_FMT_NONE;
    return 0;
}
static int prores_vive_decode_frame(AVCodecContext *avctx, AVFrame *frame, int *got, AVPacket *packet)
{
    ProresFrameJob j = { avctx, avctx->priv_data, packet, frame, got, AVERROR_INVALIDDATA };
    vive_prores_decode_frame((uintptr_t)&j, packet->data, packet->size, avctx->bits_per_raw_sample,
                             avctx->skip_alpha, avctx->skip_frame == AVDISCARD_ALL);
    return j.result;
}
