/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/VP4, Copyright (C) 2003-2004 the FFmpeg project, 2019 Peter Ross. */
typedef struct {
    AVCodecContext *avctx;
    Vp3DecodeContext *s;
    AVFrame *output;
    int *got;
    GetBitContext bits;
} VP3FrameJob;

static inline VP3FrameJob *vp3_job(uint64_t id) { return (void *)(uintptr_t)id; }

bool ff_vp3_frame_message(uint64_t id, uint64_t reason)
{
    AVCodecContext *c = vp3_job(id)->avctx;
    static const char *const names[] = { "unpack_superblocks", "vp4_unpack_macroblocks", "unpack_modes",
                                         "unpack_vectors", "unpack_block_qpis", "unpack_dct_coeffs",
                                         "vp4_unpack_dct_coeffs" };
    switch (reason) {
    case 0: av_log(c, AV_LOG_ERROR, "midstream reconfiguration with multithreading is unsupported, try -threads 1\n"); break;
    case 1: av_log(c, AV_LOG_ERROR, "Header packet passed to frame decoder, skipping\n"); break;
    case 2: av_log(c, AV_LOG_ERROR, "Data packet without prior valid headers\n"); break;
    case 3: av_log(c, AV_LOG_ERROR, "This build does not support decoding VP4.\n"); break;
    case 4: av_log(c, AV_LOG_ERROR, "Warning, unsupported keyframe coding type?!\n"); break;
    case 5: avpriv_request_sample(c, "macroblock dimension mismatch"); break;
    case 6: avpriv_request_sample(c, "unexpected macroblock dimension multiplier/divider"); break;
    case 7: av_log(c, AV_LOG_WARNING, "vp3: first frame not a keyframe\n"); break;
    case 8: avpriv_request_sample(c, "unknown bits"); break;
    default: av_log(c, AV_LOG_ERROR, "error in %s\n", names[reason - 10]); break;
    }
    return true;
}

bool ff_vp3_end_decoder(uint64_t id)
{
    vp3_decode_end(vp3_job(id)->avctx);
    return true;
}

bool ff_vp3_config_packet(uint64_t id, uint64_t setup, uint64_t position, uint64_t *status)
{
#if CONFIG_THEORA_DECODER
    VP3FrameJob *j = vp3_job(id);
    skip_bits_long(&j->bits, position);
    *status = (int64_t)(setup ? theora_decode_tables(j->avctx, &j->bits) : theora_decode_header(j->avctx, &j->bits));
#else
    *status = (int64_t)AVERROR_DECODER_NOT_FOUND;
#endif
    return true;
}

bool ff_vp3_restart(uint64_t id, uint64_t *status)
{
    *status = (int64_t)vp3_decode_init(vp3_job(id)->avctx);
    return true;
}

bool ff_vp3_key_flag(uint64_t id, uint64_t key)
{
    vp3_job(id)->s->keyframe = key;
    return true;
}

bool ff_vp3_controls(uint64_t id, uint64_t *version, uint64_t *frags, uint64_t *threads,
                     uint64_t *skip_frame, uint64_t *skip_filter, uint64_t *vp4)
{
    VP3FrameJob *j = vp3_job(id);
    *version = j->s->version; *frags = !!j->s->all_fragments;
    *threads = !!(j->avctx->active_thread_type & FF_THREAD_FRAME);
    *skip_frame = (int64_t)j->avctx->skip_frame; *skip_filter = (int64_t)j->avctx->skip_loop_filter;
    *vp4 = CONFIG_VP4_DECODER;
    return true;
}

bool ff_vp3_quantizers(uint64_t id, uint64_t count, uint64_t skip)
{
    VP3FrameJob *j = vp3_job(id);
    j->s->nqps = count;
    if (j->avctx->debug & FF_DEBUG_PICT_INFO)
        av_log(j->avctx, AV_LOG_INFO, " VP3 %sframe #%"PRId64": Q index = %d\n",
               j->s->keyframe ? "key" : "", j->avctx->frame_num + 1, j->s->qps[0]);
    j->s->skip_loop_filter = skip;
    return true;
}

bool ff_vp3_rebuild_filter(uint64_t id)
{
    init_loop_filter(vp3_job(id)->s);
    return true;
}

bool ff_vp3_rebuild_quant(uint64_t id, uint64_t index)
{
    init_dequantizer(vp3_job(id)->s, index);
    return true;
}

bool ff_vp3_borrow_frame(uint64_t id, uint64_t golden, uint64_t *status)
{
    VP3FrameJob *j = vp3_job(id);
    ProgressFrame *slot = golden ? &j->s->golden_frame : &j->s->last_frame;
    *status = (int64_t)ff_progress_frame_get_buffer(j->avctx, slot, AV_GET_BUFFER_FLAG_REF);
    return true;
}

bool ff_vp3_begin_picture(uint64_t id, uint64_t key, uint64_t *scratch, uint64_t *pitch)
{
    Vp3DecodeContext *s = vp3_job(id)->s;
    FFSWAP(ProgressFrame, s->last_frame, s->current_frame);
    AVFrame *p = s->current_frame.f;
    p->pict_type = key ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    p->flags = (p->flags & ~AV_FRAME_FLAG_KEY) | (key ? AV_FRAME_FLAG_KEY : 0);
    *scratch = !!s->edge_emu_buffer; *pitch = (int64_t)p->linesize[0];
    return true;
}

bool ff_vp3_workspace(uint64_t id, uint64_t size, uint64_t *ok)
{
    Vp3DecodeContext *s = vp3_job(id)->s;
    s->edge_emu_buffer = av_malloc(size);
    *ok = !!s->edge_emu_buffer;
    return true;
}

bool ff_vp3_set_version(uint64_t id, uint64_t version)
{
    VP3FrameJob *j = vp3_job(id);
    j->s->version = version;
    if (!j->avctx->frame_num) av_log(j->avctx, AV_LOG_DEBUG, "VP version: %d\n", (int)version);
    return true;
}

bool ff_vp3_mb_size(uint64_t id, uint64_t *w, uint64_t *h)
{
    Vp3DecodeContext *s = vp3_job(id)->s;
    *w = s->macroblock_width; *h = s->macroblock_height;
    return true;
}

bool ff_vp3_set_golden(uint64_t id)
{
    Vp3DecodeContext *s = vp3_job(id)->s;
    ff_progress_frame_replace(&s->golden_frame, &s->current_frame);
    return true;
}

bool ff_vp3_has_golden(uint64_t id, uint64_t *present)
{
    *present = !!vp3_job(id)->s->golden_frame.f;
    return true;
}

bool ff_vp3_seed_reference(uint64_t id)
{
    Vp3DecodeContext *s = vp3_job(id)->s;
    s->golden_frame.f->pict_type = AV_PICTURE_TYPE_I;
    ff_progress_frame_replace(&s->last_frame, &s->golden_frame);
    ff_progress_frame_report(&s->golden_frame, INT_MAX);
    return true;
}

bool ff_vp3_prepare_data(uint64_t id, uint64_t position)
{
    VP3FrameJob *j = vp3_job(id);
    skip_bits_long(&j->bits, position);
    ff_thread_finish_setup(j->avctx);
    memset(j->s->all_fragments, 0, (size_t)j->s->fragment_count * sizeof(Vp3Fragment));
    return true;
}

bool ff_vp3_unpack(uint64_t id, uint64_t stage, uint64_t *status)
{
    VP3FrameJob *j = vp3_job(id);
    Vp3DecodeContext *s = j->s;
    int err;
    switch (stage) {
    case 0: err = unpack_superblocks(s, &j->bits); break;
#if CONFIG_VP4_DECODER
    case 1: err = vp4_unpack_macroblocks(s, &j->bits); break;
    case 6: err = vp4_unpack_dct_coeffs(s, &j->bits); break;
#endif
    case 2: err = unpack_modes(s, &j->bits); break;
    case 3: err = unpack_vectors(s, &j->bits); break;
    case 4: err = unpack_block_qpis(s, &j->bits); break;
    case 5: err = unpack_dct_coeffs(s, &j->bits); break;
    default: err = AVERROR_BUG; break;
    }
    *status = (int64_t)err;
    return true;
}

bool ff_vp3_damage(uint64_t id)
{
    Vp3DecodeContext *s = vp3_job(id)->s;
    ff_progress_frame_report(&s->current_frame, INT_MAX);
    ff_progress_frame_unref(&s->last_frame);
    return true;
}

bool ff_vp3_display_shape(uint64_t id, uint64_t *h, uint64_t *cy, uint64_t *flip, uint64_t *slices)
{
    Vp3DecodeContext *s = vp3_job(id)->s;
    *h = s->height; *cy = s->chroma_y_shift; *flip = s->flipped_image; *slices = s->c_superblock_height;
    return true;
}

bool ff_vp3_display_stride(uint64_t id, uint64_t plane, uint64_t *pitch)
{
    *pitch = (int64_t)vp3_job(id)->s->current_frame.f->linesize[plane];
    return true;
}

bool ff_vp3_display_offset(uint64_t id, uint64_t plane, uint64_t offset)
{
    vp3_job(id)->s->data_offset[plane] = offset;
    return true;
}

bool ff_vp3_start_slices(uint64_t id)
{
    vp3_job(id)->s->last_slice_end = 0;
    return true;
}

bool ff_vp3_render_slice(uint64_t id, uint64_t index)
{
    render_slice(vp3_job(id)->s, index);
    return true;
}

bool ff_vp3_filter_row(uint64_t id, uint64_t plane, uint64_t row)
{
    apply_loop_filter(vp3_job(id)->s, plane, row, row + 1);
    return true;
}

bool ff_vp3_finish_picture(uint64_t id, uint64_t height)
{
    Vp3DecodeContext *s = vp3_job(id)->s;
    vp3_draw_horiz_band(s, height);
    ff_progress_frame_unref(&s->last_frame);
    return true;
}

bool ff_vp3_crop_sizes(uint64_t id, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h,
                       uint64_t *coded_w, uint64_t *coded_h)
{
    VP3FrameJob *j = vp3_job(id);
    *x = j->s->offset_x; *y = j->s->offset_y; *w = j->avctx->width; *h = j->avctx->height;
    *coded_w = j->avctx->coded_width; *coded_h = j->avctx->coded_height;
    return true;
}

bool ff_vp3_publish(uint64_t id, uint64_t left, uint64_t right, uint64_t top, uint64_t bottom, uint64_t *status)
{
    VP3FrameJob *j = vp3_job(id);
    int rc = av_frame_ref(j->output, j->s->current_frame.f);
    if (rc >= 0) {
        j->output->crop_left = left; j->output->crop_right = right;
        j->output->crop_top = top; j->output->crop_bottom = bottom;
        *j->got = 1;
    }
    *status = (int64_t)rc;
    return true;
}

static int vp3_decode_frame(AVCodecContext *c, AVFrame *out, int *got, AVPacket *packet)
{
    VP3FrameJob j = { .s = c->priv_data, .avctx = c, .output = out, .got = got };
    int rc = init_get_bits8(&j.bits, packet->data, packet->size);
    if (rc < 0) return rc;
    uint64_t status;
    return vive_vp3_frame((uintptr_t)&j, packet->data, packet->size + AV_INPUT_BUFFER_PADDING_SIZE,
                          packet->size, j.s->theora, HAVE_BIGENDIAN, VP3_RW(j.s->qps),
                          VP3_RO(j.s->filter_limit_values), AVERROR_PATCHWELCOME,
                          AVERROR_DECODER_NOT_FOUND, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
