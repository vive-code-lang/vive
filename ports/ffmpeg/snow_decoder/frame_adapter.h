/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SnowDecodeFrame {
    SnowContext *s;
    AVFrame *out;
    int *got;
    const AVPacket *packet;
    DWTCompose window[MAX_DECOMPOSITIONS];
    int position[MAX_DECOMPOSITIONS][4];
} SnowDecodeFrame;

static SnowDecodeFrame *vsdf_job(uint64_t h) { return (SnowDecodeFrame *)(uintptr_t)h; }

bool vsdf_packet(uint64_t h, uint64_t *ctx, uint64_t *mc, uint64_t *intra, uint64_t *info,
                 uint64_t *mvs, uint64_t *width, uint64_t *height)
{
    SnowDecodeFrame *f = vsdf_job(h);
    RangeCoder *c = &f->s->c;
    uint8_t table[512];
    uint64_t low, span, cursor, end;
    uint8_t *data = f->packet->data;
    int size = f->packet->size;
    if (!vive_snow_start_coder(data, FFMAX(size, 2), table, sizeof(table), size,
                               &low, &span, &cursor, &end)) return false;
    c->low = low; c->range = span; c->bytestream_start = data;
    c->bytestream = data + cursor; c->bytestream_end = data + end; c->overread = 0;
    c->outstanding_byte = -1; c->outstanding_count = 0;
    memcpy(c->zero_state, table, 256); memcpy(c->one_state, table + 256, 256);
    const AVCodecContext *av = f->s->avctx;
    *ctx = (uintptr_t)f->s; *mc = av->debug & 2048; *intra = av->debug & 512;
    *info = av->debug & FF_DEBUG_PICT_INFO; *mvs = av->export_side_data & AV_CODEC_EXPORT_DATA_MVS;
    *width = av->width; *height = av->height;
    return true;
}
bool vsdf_type(uint64_t h, uint64_t key)
{
    vsd_context(h)->current_picture->pict_type = key ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    return true;
}
bool vsdf_header(uint64_t h, uint64_t *v) { *v = (uint32_t)decode_header(vsd_context(h)); return true; }
bool vsdf_drop_preview(uint64_t h) { av_frame_unref(vsd_context(h)->mconly_picture); return true; }
bool vsdf_buffer(uint64_t h, uint64_t preview, uint64_t *v)
{
    SnowContext *s = vsd_context(h);
    *v = (uint32_t)ff_get_buffer(s->avctx, preview ? s->mconly_picture : s->current_picture, AV_GET_BUFFER_FLAG_REF);
    return true;
}
bool vsdf_formats(uint64_t h, uint64_t *present, uint64_t *current, uint64_t *wanted)
{
    SnowContext *s = vsd_context(h);
    *present = !!s->current_picture->data[0]; *current = (uint32_t)s->current_picture->format;
    *wanted = (uint32_t)s->avctx->pix_fmt;
    return true;
}
bool vsdf_log(uint64_t h, uint64_t kind)
{
    SnowContext *s = vsd_context(h);
    switch (kind) {
    case 0: av_log(s->avctx, AV_LOG_ERROR, "pixel format changed\n"); break;
    case 1: av_log(s->avctx, AV_LOG_ERROR, "keyframe:%d qlog:%d qbias: %d mvscale: %d "
                   "decomposition_type:%d decomposition_count:%d\n", s->keyframe, s->qlog, s->qbias,
                   s->mv_scale, s->spatial_decomposition_type, s->spatial_decomposition_count); break;
    case 2: av_log(s->avctx, AV_LOG_ERROR, "error at end of frame\n"); break;
    }
    return true;
}
bool vsdf_common(uint64_t h, uint64_t *v)
{
    *v = (uint32_t)ff_snow_common_init_after_header(vsd_context(h)->avctx);
    return true;
}
bool vsdf_dimensions(uint64_t h, uint64_t *planes, uint64_t *levels, uint64_t *depth, uint64_t *kind,
                     uint64_t *qlog, uint64_t *key, uint64_t *chroma, uint64_t *refs)
{
    SnowContext *s = vsd_context(h);
    *planes = s->nb_planes; *levels = s->spatial_decomposition_count; *depth = s->block_max_depth;
    *kind = s->spatial_decomposition_type; *qlog = (uint32_t)s->qlog; *key = s->keyframe;
    *chroma = s->chroma_v_shift; *refs = s->max_ref_frames;
    return true;
}
bool vsdf_plane(uint64_t h, uint64_t i, uint64_t *w, uint64_t *height)
{
    Plane *p = &vsd_context(h)->plane[i];
    *w = p->width; *height = p->height;
    return true;
}
bool vsdf_pool_drop(uint64_t h) { ff_slice_buffer_destroy(&vsd_context(h)->sb); return true; }
bool vsdf_pool_new(uint64_t h, uint64_t height, uint64_t count, uint64_t width, uint64_t *v)
{
    SnowContext *s = vsd_context(h);
    *v = (uint32_t)ff_slice_buffer_init(&s->sb, height, count, width, s->spatial_idwt_buffer);
    return true;
}
bool vsdf_taps(uint64_t h, uint64_t plane, uint64_t *diag, uint64_t *length,
               uint64_t *a, uint64_t *b, uint64_t *c)
{
    Plane *p = &vsd_context(h)->plane[plane];
    *diag = p->diag_mc; *length = p->htaps;
    *a = (uint8_t)p->hcoeff[0]; *b = (uint8_t)p->hcoeff[1]; *c = (uint8_t)p->hcoeff[2];
    return true;
}
bool vsdf_fast(uint64_t h, uint64_t p, uint64_t v) { vsd_context(h)->plane[p].fast_mc = v; return true; }
bool vsdf_make_blocks(uint64_t h, uint64_t *w, uint64_t *height)
{
    SnowContext *s = vsd_context(h);
    ff_snow_alloc_blocks(s);
    *w = s->b_width; *height = s->b_height;
    return true;
}
bool vsdf_rotate(uint64_t h, uint64_t *v) { *v = (uint32_t)ff_snow_frames_prepare(vsd_context(h)); return true; }
bool vsdf_size(uint64_t h, uint64_t w, uint64_t height)
{
    AVFrame *f = vsd_context(h)->current_picture;
    f->width = w; f->height = height;
    return true;
}
bool vsdf_motion_size(uint64_t blocks, uint64_t shift, uint64_t *status, uint64_t *bytes)
{
    size_t n = 0;
    *status = (uint32_t)av_size_mult(blocks, sizeof(AVMotionVector) << shift, &n);
    *bytes = n;
    return true;
}
bool vsdf_motion_alloc(uint64_t h, uint64_t n, uint64_t *present)
{
    SnowContext *s = vsd_context(h);
    av_fast_malloc(&s->avmv, &s->avmv_size, n);
    *present = !!s->avmv;
    return true;
}
bool vsdf_motion_free(uint64_t h)
{
    SnowContext *s = vsd_context(h);
    s->avmv_size = 0; av_freep(&s->avmv);
    return true;
}
bool vsdf_motion_reset(uint64_t h) { vsd_context(h)->avmv_index = 0; return true; }
bool vsdf_blocks(uint64_t h, uint64_t *v) { *v = (uint32_t)decode_blocks(vsd_context(h)); return true; }
bool vsdf_debug_zero(uint64_t h, uint64_t w, uint64_t height)
{
    SnowContext *s = vsd_context(h);
    memset(s->spatial_dwt_buffer, 0, w * height * sizeof(*s->spatial_dwt_buffer));
    return true;
}
bool vsdf_debug_predict(uint64_t h, uint64_t p)
{
    snow_predict_debug_plane(vsd_context(h), p);
    return true;
}
bool vsdf_debug_copy(uint64_t h, uint64_t p, uint64_t w, uint64_t height)
{
    SnowContext *s = vsd_context(h);
    AVFrame *from = s->current_picture, *to = s->mconly_picture;
    ptrdiff_t stride = from->linesize[p], out_stride = to->linesize[p];
    ptrdiff_t last = stride * ((ptrdiff_t)height - 1), out_last = out_stride * ((ptrdiff_t)height - 1);
    ptrdiff_t low = FFMIN(last,0), out_low = FFMIN(out_last,0);
    return vive_snow_copy_samples(from->data[p] + low, FFABS(last) + w,
                                  to->data[p] + out_low, FFABS(out_last) + w,
                                  -low, stride, -out_low, out_stride, w, height);
}
bool vsdf_unpack(uint64_t h, uint64_t p, uint64_t level, uint64_t o)
{
    SnowContext *s = vsd_context(h); SubBand *b = &s->plane[p].band[level][o];
    unpack_coeffs(s, b, b->parent, o); return true;
}
bool vsdf_begin_inverse(uint64_t h, uint64_t w, uint64_t height, uint64_t kind, uint64_t count)
{
    SnowDecodeFrame *f = vsdf_job(h);
    ff_spatial_idwt_buffered_init(f->window, &f->s->sb, w, height, 1, kind, count);
    return true;
}
bool vsdf_band_height(uint64_t h, uint64_t p, uint64_t level, uint64_t o, uint64_t *height)
{
    *height = vsd_context(h)->plane[p].band[level][o].height;
    return true;
}
bool vsdf_project(uint64_t h, uint64_t p, uint64_t level, uint64_t o, uint64_t mode, uint64_t first, uint64_t end)
{
    SnowDecodeFrame *f = vsdf_job(h);
    int *i = &f->position[level][o];
    int next = snow_project(f->s, &f->s->plane[p].band[level][o], &f->s->sb, mode, first, end,
                            !mode && first ? *i : 0, 0);
    if (!mode) *i = next;
    return true;
}
bool vsdf_inverse(uint64_t h, uint64_t w, uint64_t height, uint64_t kind, uint64_t levels, uint64_t y)
{
    SnowDecodeFrame *f = vsdf_job(h); SnowContext *s = f->s;
    ff_spatial_idwt_buffered_slice(&s->dwt, f->window, &s->sb, s->temp_idwt_buffer, w, height, 1, kind, levels, y);
    return true;
}
bool vsdf_rescale(uint64_t h, uint64_t y, uint64_t w)
{
    IDWTELEM *row = slice_buffer_get_line(&vsd_context(h)->sb, y);
    return vive_snow_scale_residual((uint8_t *)row, w * sizeof(*row), w, HAVE_BIGENDIAN);
}
bool vsdf_predict(uint64_t h, uint64_t p, uint64_t y)
{
    SnowContext *s = vsd_context(h);
    predict_slice_buffered(s, &s->sb, s->spatial_idwt_buffer, p, 1, y);
    return true;
}
bool vsdf_release(uint64_t h, uint64_t y) { ff_slice_buffer_release(&vsd_context(h)->sb,y); return true; }
bool vsdf_flush(uint64_t h) { ff_slice_buffer_flush(&vsd_context(h)->sb); return true; }
bool vsdf_finish_math(uint64_t h) { emms_c(); return true; }
bool vsdf_release_ref(uint64_t h, uint64_t i) { av_frame_unref(vsd_context(h)->last_picture[i]); return true; }
bool vsdf_transfer(uint64_t h, uint64_t preview, uint64_t *v, uint64_t *count)
{
    SnowDecodeFrame *f = vsdf_job(h);
    *v = (uint32_t)av_frame_ref(f->out, preview ? f->s->mconly_picture : f->s->current_picture);
    *count = f->s->avmv_index;
    return true;
}
bool vsdf_attach(uint64_t h, uint64_t count, uint64_t *ok)
{
    SnowDecodeFrame *f = vsdf_job(h);
    size_t n = count * sizeof(AVMotionVector);
    AVFrameSideData *data = av_frame_new_side_data(f->out, AV_FRAME_DATA_MOTION_VECTORS, n);
    if (data) memcpy(data->data, f->s->avmv, n);
    *ok = !!data;
    return true;
}
bool vsdf_ready(uint64_t h, uint64_t *used)
{
    SnowDecodeFrame *f = vsdf_job(h);
    *f->got = 1;
    *used = f->s->c.bytestream - f->s->c.bytestream_start;
    return true;
}
bool vsdf_close(uint64_t h) { ff_snow_common_end(vsd_context(h)); return true; }
static int decode_frame(AVCodecContext *av, AVFrame *out, int *got, AVPacket *pkt)
{
    SnowDecodeFrame f = {.s=av->priv_data, .out=out, .got=got, .packet=pkt};
    uint64_t status;
    return vive_snow_decode_frame((uintptr_t)&f, (uint32_t)AVERROR(ENOMEM), (uint32_t)AVERROR_PATCHWELCOME, &status)
        ? (int32_t)status : AVERROR_BUG;
}
static av_cold int decode_end(AVCodecContext *av)
{
    vive_snow_decoder_close((uintptr_t)av->priv_data);
    return 0;
}
