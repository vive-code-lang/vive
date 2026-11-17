/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_evc_xevd.h>

typedef struct FFViveXevd {
    AVCodecContext *av;
    XevdContext *ctx;
    AVFrame *frame;
    AVPacket *au, *image_pkt;
    XEVD_IMGB *img;
    int config_size;
} FFViveXevd;

static inline FFViveXevd *xd(uint64_t key) { return (FFViveXevd *)(uintptr_t)key; }

bool ff_vive_xd_errors(uint64_t j, uint64_t *again, uint64_t *eof, uint64_t *external,
                       uint64_t *invalid, uint64_t *oom)
{
    *again = (uint32_t)AVERROR(EAGAIN);
    *eof = (uint32_t)AVERROR_EOF;
    *external = (uint32_t)AVERROR_EXTERNAL;
    *invalid = (uint32_t)AVERROR_INVALIDDATA;
    *oom = (uint32_t)AVERROR(ENOMEM);
    return true;
}
bool ff_vive_xd_threads(uint64_t j, uint64_t *requested, uint64_t *cpus, uint64_t *maximum)
{
    *requested = (uint32_t)xd(j)->av->thread_count;
    *cpus = av_cpu_count();
    *maximum = XEVD_MAX_TASK_CNT;
    return true;
}
bool ff_vive_xd_create(uint64_t j, uint64_t threads, uint64_t *ok)
{
    XevdContext *c = xd(j)->ctx;
    c->cdsc = (XEVD_CDSC){ .threads = threads };
    c->id = xevd_create(&c->cdsc, NULL);
    *ok = c->id != NULL;
    return true;
}
bool ff_vive_xd_new_packet(uint64_t j, uint64_t *ok)
{
    *ok = (xd(j)->ctx->pkt = av_packet_alloc()) != NULL;
    return true;
}
bool ff_vive_xd_destroy(uint64_t j)
{
    XevdContext *c = xd(j)->ctx;
    if (c->id)
        xevd_delete(c->id);
    c->id = NULL;
    return true;
}
bool ff_vive_xd_draining(uint64_t j, uint64_t on)
{
    xd(j)->ctx->draining_mode = on;
    return true;
}
bool ff_vive_xd_free_packet(uint64_t j, uint64_t which)
{
    FFViveXevd *p = xd(j);
    AVPacket **slots[] = { &p->ctx->pkt, &p->au, &p->image_pkt };
    av_packet_free(slots[which]);
    return true;
}
bool ff_vive_xd_unref_input(uint64_t j)
{
    av_packet_unref(xd(j)->ctx->pkt);
    return true;
}
bool ff_vive_xd_acquire(uint64_t j, uint64_t *status, uint64_t *size, uint64_t *draining)
{
    FFViveXevd *p = xd(j);
    *status = (uint32_t)ff_decode_get_packet(p->av, p->ctx->pkt);
    *size = p->ctx->pkt->size;
    *draining = p->ctx->draining_mode;
    return true;
}
bool ff_vive_xd_rotate(uint64_t j, uint64_t *ok)
{
    FFViveXevd *p = xd(j);
    AVPacket *fresh = av_packet_alloc();
    *ok = fresh != NULL;
    if (fresh) {
        p->au = p->ctx->pkt;
        p->ctx->pkt = fresh;
    }
    return true;
}
bool ff_vive_xd_info(uint64_t j, uint64_t offset, uint64_t *status, uint64_t *length)
{
    XEVD_INFO info;
    int rc = xevd_info(xd(j)->au->data + offset, XEVD_NAL_UNIT_LENGTH_BYTE, 1, &info);
    *status = (uint32_t)rc;
    *length = XEVD_FAILED(rc) ? 0 : (uint32_t)info.nalu_len;
    return true;
}
bool ff_vive_xd_decode(uint64_t j, uint64_t offset, uint64_t length, uint64_t *status,
                       uint64_t *sps, uint64_t *consumed, uint64_t *frame, uint64_t *intra)
{
    FFViveXevd *p = xd(j);
    XEVD_STAT stat = { 0 };
    XEVD_BITB bits = { .addr = p->au->data + offset, .ssize = (int)length };
    bits.pdata[0] = p->au;
    bits.ts[XEVD_TS_DTS] = p->au->dts;
    *status = (uint32_t)xevd_decode(p->ctx->id, &bits, &stat);
    *sps = stat.nalu_type == XEVD_NUT_SPS;
    *consumed = (uint32_t)stat.read;
    *frame = (uint32_t)stat.fnum;
    *intra = stat.stype == XEVD_ST_I;
    return true;
}
bool ff_vive_xd_pull(uint64_t j, uint64_t *status, uint64_t *delayed, uint64_t *done, uint64_t *present)
{
    FFViveXevd *p = xd(j);
    int rc = xevd_pull(p->ctx->id, &p->img);
    *status = (uint32_t)rc;
    *delayed = rc == XEVD_OK_FRM_DELAYED;
    *done = rc == XEVD_ERR_UNEXPECTED;
    *present = p->img != NULL;
    return true;
}
bool ff_vive_xd_mark_key(uint64_t j)
{
    xd(j)->frame->pict_type = AV_PICTURE_TYPE_I;
    xd(j)->frame->flags |= AV_FRAME_FLAG_KEY;
    return true;
}

static const int xevd_query_ids[] = {
    XEVD_CFG_GET_CODED_WIDTH, XEVD_CFG_GET_CODED_HEIGHT, XEVD_CFG_GET_WIDTH,
    XEVD_CFG_GET_HEIGHT, XEVD_CFG_GET_COLOR_SPACE, XEVD_CFG_GET_MAX_CODING_DELAY
};
static const char *const xevd_query_names[] = {
    "coded_width", "coded_height", "width", "height", "color_space", "max_coding_delay"
};
bool ff_vive_xd_format_begin(uint64_t j)
{
    xd(j)->av->pix_fmt = AV_PIX_FMT_YUV420P10;
    xd(j)->config_size = 4;
    return true;
}
bool ff_vive_xd_query(uint64_t j, uint64_t field, uint64_t *status, uint64_t *color)
{
    FFViveXevd *p = xd(j);
    AVCodecContext *a = p->av;
    int value = 0;
    int *dest[] = { &a->coded_width, &a->coded_height, &a->width, &a->height, &value, &a->has_b_frames };
    *status = (uint32_t)xevd_config(p->ctx->id, xevd_query_ids[field], dest[field], &p->config_size);
    *color = (uint32_t)value;
    return true;
}
bool ff_vive_xd_color_codes(uint64_t j, uint64_t *gray, uint64_t *y420, uint64_t *y422, uint64_t *y444)
{
    *gray = XEVD_CS_YCBCR400_10LE;
    *y420 = XEVD_CS_YCBCR420_10LE;
    *y422 = XEVD_CS_YCBCR422_10LE;
    *y444 = XEVD_CS_YCBCR444_10LE;
    return true;
}
bool ff_vive_xd_format_set(uint64_t j, uint64_t index)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_GRAY10LE, AV_PIX_FMT_YUV420P10LE, AV_PIX_FMT_YUV422P10LE,
        AV_PIX_FMT_YUV444P10LE, AV_PIX_FMT_NONE
    };
    xd(j)->av->pix_fmt = formats[index];
    return true;
}
bool ff_vive_xd_stream_error(uint64_t j, uint64_t field)
{
    av_log(xd(j)->av, AV_LOG_ERROR, "Failed to get %s\n", xevd_query_names[field]);
    return true;
}
bool ff_vive_xd_image(uint64_t j, uint64_t *cs, uint64_t *width, uint64_t *height,
                      uint64_t *old_w, uint64_t *old_h)
{
    FFViveXevd *p = xd(j);
    *cs = p->img->cs;
    *width = p->img->w[0];
    *height = p->img->h[0];
    *old_w = p->av->width;
    *old_h = p->av->height;
    return true;
}
bool ff_vive_xd_dimensions(uint64_t j, uint64_t width, uint64_t height, uint64_t *status)
{
    *status = (uint32_t)ff_set_dimensions(xd(j)->av, width, height);
    return true;
}
bool ff_vive_xd_buffer(uint64_t j, uint64_t *status)
{
    *status = (uint32_t)ff_get_buffer(xd(j)->av, xd(j)->frame, 0);
    return true;
}
bool ff_vive_xd_layout(uint64_t j, uint64_t *planes, uint64_t *hs, uint64_t *vs)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(xd(j)->av->pix_fmt);
    *planes = d ? d->nb_components : 0;
    *hs = d ? d->log2_chroma_w : 0;
    *vs = d ? d->log2_chroma_h : 0;
    return true;
}
bool ff_vive_xd_transfer(uint64_t j, uint64_t plane, uint64_t width, uint64_t rows)
{
    FFViveXevd *p = xd(j);
    const uint8_t *src = p->img->a[plane];
    uint8_t *dst = p->frame->data[plane];
    ptrdiff_t ss = p->img->s[plane], ds = p->frame->linesize[plane];
    if (!src || !dst || !rows)
        return true;
    ptrdiff_t slast = ss * (ptrdiff_t)(rows - 1), dlast = ds * (ptrdiff_t)(rows - 1);
    ptrdiff_t slow = FFMIN(0, slast), dlow = FFMIN(0, dlast);
    return vive_xevd_copy_plane(src + slow, FFABS(slast) + width,
                                dst + dlow, FFABS(dlast) + width,
                                -slow, -dlow, ss, ds, width, rows);
}
bool ff_vive_xd_image_packet(uint64_t j, uint64_t *present)
{
    FFViveXevd *p = xd(j);
    p->image_pkt = p->img->pdata[0];
    *present = p->image_pkt != NULL;
    return true;
}
bool ff_vive_xd_frame_props(uint64_t j, uint64_t *status)
{
    FFViveXevd *p = xd(j);
    *status = (uint32_t)ff_decode_frame_props_from_pkt(p->av, p->frame, p->image_pkt);
    return true;
}
bool ff_vive_xd_stamp(uint64_t j)
{
    FFViveXevd *p = xd(j);
    p->frame->pkt_dts = p->img->ts[XEVD_TS_DTS];
    p->frame->pts = p->img->ts[XEVD_TS_PTS];
    return true;
}
bool ff_vive_xd_unref_frame(uint64_t j)
{
    av_frame_unref(xd(j)->frame);
    return true;
}
bool ff_vive_xd_release_image(uint64_t j)
{
    FFViveXevd *p = xd(j);
    p->img->release(p->img);
    p->img = NULL;
    return true;
}

bool ff_vive_xd_note(uint64_t j, uint64_t event, uint64_t a, uint64_t b)
{
    AVCodecContext *av = xd(j)->av;
    switch (event) {
    case 0: av_log(av, AV_LOG_ERROR, "Cannot create XEVD encoder\n"); break;
    case 1: av_log(av, AV_LOG_ERROR, "Cannot allocate memory for AVPacket\n"); break;
    case 2: av_log(av, AV_LOG_ERROR, "Unknown color space\n"); break;
    case 3: av_log(av, AV_LOG_ERROR, "Not supported pixel format: %s\n", av_get_pix_fmt_name(av->pix_fmt)); break;
    case 4: av_log(av, AV_LOG_ERROR, "Cannot set new dimension\n"); break;
    case 5: av_log(av, AV_LOG_ERROR, "Invalid data needed to fill frame properties\n"); break;
    case 6: av_log(av, AV_LOG_ERROR, "Image copying error\n"); break;
    case 7: av_log(av, AV_LOG_ERROR, "ff_decode_frame_props_from_pkt error\n"); break;
    case 8: av_log(av, AV_LOG_DEBUG, "Draining process completed\n"); break;
    case 9: av_log(av, AV_LOG_ERROR, "Failed to pull the decoded image (xevd error code: %d)\n", (int)a); break;
    case 10: av_log(av, AV_LOG_ERROR, "Invalid decoded image data\n"); break;
    case 11: av_log(av, AV_LOG_ERROR, "Cannot get bitstream information\n"); break;
    case 12: av_log(av, AV_LOG_ERROR, "Invalid bitstream size! [%d]\n", (int)a); break;
    case 13: av_log(av, AV_LOG_ERROR, "Invalid bitstream\n"); break;
    case 14: av_log(av, AV_LOG_ERROR, "Failed to decode bitstream\n"); break;
    case 15: av_log(av, AV_LOG_ERROR, "Failed to export stream params\n"); break;
    case 16: av_log(av, AV_LOG_INFO, "Different reading of bitstream (in:%d, read:%d)\n,", (int)a, (int)b); break;
    case 17: av_log(av, AV_LOG_ERROR, "Failed to pull the decoded image (xevd error code: %d, frame#=%d)\n", (int)a, (int)b); break;
    }
    return true;
}

static av_cold int libxevd_init(AVCodecContext *av)
{
    FFViveXevd job = { .av = av, .ctx = av->priv_data };
    uint64_t result;
    return vive_xevd_open((uintptr_t)&job, &result) ? (int32_t)result : AVERROR_BUG;
}

static int libxevd_receive_frame(AVCodecContext *av, AVFrame *frame)
{
    FFViveXevd job = { .av = av, .ctx = av->priv_data, .frame = frame };
    uint64_t result;
    return vive_xevd_receive((uintptr_t)&job, &result) ? (int32_t)result : AVERROR_BUG;
}

static av_cold int libxevd_close(AVCodecContext *av)
{
    FFViveXevd job = { .av = av, .ctx = av->priv_data };
    uint64_t result;
    return vive_xevd_close((uintptr_t)&job, &result) ? (int32_t)result : AVERROR_BUG;
}
