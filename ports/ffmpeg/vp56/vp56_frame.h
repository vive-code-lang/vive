/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Decoder-owned storage remains live for the synchronous header and worker callbacks. */
typedef struct VP56HeaderState {
    const uint8_t *def_coeff_reorder;
    int sub_version, filter_header, interlaced;
    int filter_mode, sample_variance_threshold, max_vector_length, filter_selection;
    int deblock_filtering, golden_frame, use_huffman, quantizer;
} VP56HeaderState;

static VP56HeaderState vp56_header_state(const VP56Context *s)
{
    return (VP56HeaderState) {
        .def_coeff_reorder = s->def_coeff_reorder,
        .sub_version = s->sub_version,
        .filter_header = s->filter_header,
        .interlaced = s->interlaced,
        .filter_mode = s->filter_mode,
        .sample_variance_threshold = s->sample_variance_threshold,
        .max_vector_length = s->max_vector_length,
        .filter_selection = s->filter_selection,
        .deblock_filtering = s->deblock_filtering,
        .golden_frame = s->golden_frame,
        .use_huffman = s->use_huffman,
        .quantizer = s->quantizer,
    };
}

static void vp56_restore_header(VP56Context *s, const VP56HeaderState *state)
{
    s->def_coeff_reorder = state->def_coeff_reorder;
    s->sub_version = state->sub_version;
    s->filter_header = state->filter_header;
    s->interlaced = state->interlaced;
    s->filter_mode = state->filter_mode;
    s->sample_variance_threshold = state->sample_variance_threshold;
    s->max_vector_length = state->max_vector_length;
    s->filter_selection = state->filter_selection;
    s->deblock_filtering = state->deblock_filtering;
    s->golden_frame = state->golden_frame;
    s->use_huffman = state->use_huffman;
    if (state->quantizer < 0)
        s->quantizer = state->quantizer;
    else
        ff_vp56_init_dequant(s, state->quantizer);
}

typedef struct {
    VP56Context *s;
    AVFrame *output, *current;
    const AVPacket *packet;
    int *got;
    int width, height, coded_width, coded_height;
    VP56HeaderState headers[2];
    VP56Model models[2];
} ViveVP56Frame;

bool ff_vp56_save_header(uint64_t handle, uint64_t context, uint64_t slot)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    f->headers[slot] = vp56_header_state((VP56Context *)(uintptr_t)context);
    return true;
}

bool ff_vp56_restore_header(uint64_t handle, uint64_t context, uint64_t slot)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    vp56_restore_header((VP56Context *)(uintptr_t)context, &f->headers[slot]);
    return true;
}

bool ff_vp56_parse_plane(uint64_t handle, uint64_t context, uint64_t offset, uint64_t size,
                         uint64_t *status)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    VP56Context *s = (void *)(uintptr_t)context;
    const uint8_t *data = f->packet->data;
    *status = (int64_t)s->parse_header(s, offset ? data + offset : data, size);
    return true;
}

bool ff_vp56_reference_state(uint64_t context, uint64_t *key, uint64_t *previous)
{
    VP56Context *s = (void *)(uintptr_t)context;
    *key = !!(s->frames[VP56_FRAME_CURRENT]->flags & AV_FRAME_FLAG_KEY);
    *previous = !!s->frames[VP56_FRAME_PREVIOUS]->buf[0];
    return true;
}

bool ff_vp56_mark_key(uint64_t context)
{
    VP56Context *s = (void *)(uintptr_t)context;
    s->frames[VP56_FRAME_CURRENT]->flags |= AV_FRAME_FLAG_KEY;
    return true;
}

bool ff_vp56_get_buffer(uint64_t context, uint64_t *status)
{
    VP56Context *s = (void *)(uintptr_t)context;
    *status = (int64_t)ff_get_buffer(s->avctx, s->frames[VP56_FRAME_CURRENT], AV_GET_BUFFER_FLAG_REF);
    return true;
}

bool ff_vp56_reset_dimensions(uint64_t context)
{
    VP56Context *s = (void *)(uintptr_t)context;
    ff_set_dimensions(s->avctx, 0, 0);
    return true;
}

bool ff_vp56_attach_alpha(uint64_t color, uint64_t alpha, uint64_t *status)
{
    VP56Context *s = (void *)(uintptr_t)color, *a = (void *)(uintptr_t)alpha;
    *status = (int64_t)av_frame_replace(a->frames[VP56_FRAME_CURRENT], s->frames[VP56_FRAME_CURRENT]);
    return true;
}

bool ff_vp56_free_blocks(uint64_t context)
{
    VP56Context *s = (void *)(uintptr_t)context;
    av_freep(&s->macroblocks);
    return true;
}

bool ff_vp56_save_dimensions(uint64_t handle)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    const AVCodecContext *c = f->s->avctx;
    f->width = c->width; f->height = c->height;
    f->coded_width = c->coded_width; f->coded_height = c->coded_height;
    return true;
}

bool ff_vp56_restore_dimensions(uint64_t handle)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    AVCodecContext *c = f->s->avctx;
    c->width = f->width; c->height = f->height;
    c->coded_width = f->coded_width; c->coded_height = f->coded_height;
    return true;
}

bool ff_vp56_alpha_size_changed(uint64_t context)
{
    VP56Context *s = (void *)(uintptr_t)context;
    av_log(s->avctx, AV_LOG_ERROR, "Alpha reconfiguration\n");
    return true;
}

bool ff_vp56_huffman(uint64_t context, uint64_t *enabled)
{
    VP56Context *s = (void *)(uintptr_t)context;
    *enabled = s->use_huffman;
    return true;
}

bool ff_vp56_save_model(uint64_t handle, uint64_t context, uint64_t slot)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    VP56Context *s = (void *)(uintptr_t)context;
    f->models[slot] = *s->modelp;
    return true;
}

bool ff_vp56_restore_model(uint64_t handle, uint64_t context, uint64_t slot)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    VP56Context *s = (void *)(uintptr_t)context;
    *s->modelp = f->models[slot];
    return true;
}

bool ff_vp56_execute(uint64_t handle, uint64_t jobs, uint64_t *dispatch, uint64_t *color,
                     uint64_t *alpha, uint64_t *discarded)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    int results[2] = { 0 };
    f->s->discard_frame = 0;
    *dispatch = (int64_t)f->s->avctx->execute2(f->s->avctx, ff_vp56_decode_mbs, NULL, results, jobs);
    *color = (int64_t)results[0];
    *alpha = (int64_t)results[1];
    *discarded = f->s->discard_frame;
    return true;
}

bool ff_vp56_publish_frame(uint64_t handle, uint64_t *status)
{
    ViveVP56Frame *f = (void *)(uintptr_t)handle;
    int ret = av_frame_ref(f->output, f->current);
    if (ret >= 0) *f->got = 1;
    *status = (int64_t)ret;
    return true;
}

int ff_vp56_decode_frame(AVCodecContext *avctx, AVFrame *output, int *got, AVPacket *packet)
{
    VP56Context *s = avctx->priv_data, *a = s->alpha_context;
    ViveVP56Frame f;
    uint64_t status;
    int decode = avctx->pix_fmt == AV_PIX_FMT_YUVA420P;
    f.s = s; f.output = output; f.current = s->frames[VP56_FRAME_CURRENT];
    f.packet = packet; f.got = got;
    return vive_vp56_decode_frame((uintptr_t)&f, packet->data, packet->size,
                                  (uintptr_t)s, (uintptr_t)a, s->has_alpha, decode,
                                  s->filter_header, decode ? a->filter_header : 0,
                                  AVERROR_INVALIDDATA, AVERROR(ENOMEM), &status) ?
           (int)(int64_t)status : AVERROR_BUG;
}

bool ff_vp56_model_kind(uint64_t context, uint64_t key)
{
    VP56Context *s = (void *)(uintptr_t)context;
    s->frames[VP56_FRAME_CURRENT]->pict_type = key ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    return true;
}

bool ff_vp56_model_defaults(uint64_t context)
{
    VP56Context *s = (void *)(uintptr_t)context;
    s->default_models_init(s);
    return true;
}

bool ff_vp56_model_types(uint64_t context)
{
    vp56_parse_mb_type_models((VP56Context *)(uintptr_t)context);
    return true;
}

bool ff_vp56_model_vectors(uint64_t context)
{
    VP56Context *s = (void *)(uintptr_t)context;
    s->parse_vector_models(s);
    return true;
}

bool ff_vp56_model_previous(uint64_t context)
{
    VP56Context *s = (void *)(uintptr_t)context;
    s->mb_type = VP56_MB_INTER_NOVEC_PF;
    return true;
}

bool ff_vp56_models_coefficients(uint64_t context, uint64_t *status)
{
    VP56Context *s = (void *)(uintptr_t)context;
    *status = s->parse_coeff_models(s);
    return true;
}
