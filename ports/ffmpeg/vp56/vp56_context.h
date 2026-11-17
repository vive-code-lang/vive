/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP56, Copyright (C) 2006 Aurelien Jacobs <aurel@gnuage.org>. */
bool ff_vp56_init_dsp(uint64_t context, uint64_t alpha)
{
    VP56Context *s = (void *)(uintptr_t)context;
    s->avctx->pix_fmt = alpha ? AV_PIX_FMT_YUVA420P : AV_PIX_FMT_YUV420P;
    ff_h264chroma_init(&s->h264chroma, 8);
    ff_hpeldsp_init(&s->hdsp, s->avctx->flags);
    ff_videodsp_init(&s->vdsp, 8);
    ff_vp3dsp_init(&s->vp3dsp);
    return true;
}

bool ff_vp56_set_defaults(uint64_t context, uint64_t alpha, uint64_t direction, uint64_t first,
                          uint64_t second, uint64_t quantizer, uint64_t deblock)
{
    VP56Context *s = (void *)(uintptr_t)context;
    s->edge_emu_buffer_alloc = NULL;
    s->above_blocks = NULL;
    s->macroblocks = NULL;
    s->quantizer = (int)quantizer;
    s->deblock_filtering = deblock;
    s->golden_frame = 0;
    s->filter = NULL;
    s->has_alpha = alpha;
    s->modelp = &s->model;
    s->flip = (int)direction;
    s->frbi = first;
    s->srbi = second;
    return true;
}

bool ff_vp56_storage(uint64_t context, uint64_t *above, uint64_t *blocks, uint64_t *edge)
{
    VP56Context *s = (void *)(uintptr_t)context;
    *above = (uintptr_t)&s->above_blocks;
    *blocks = (uintptr_t)&s->macroblocks;
    *edge = (uintptr_t)&s->edge_emu_buffer_alloc;
    return true;
}

bool ff_vp56_release(uint64_t slot)
{
    av_freep((void *)(uintptr_t)slot);
    return true;
}

av_cold int ff_vp56_init_context(AVCodecContext *avctx, VP56Context *s, int flip, int has_alpha)
{
    uint64_t status;
    s->avctx = avctx;
    return vive_vp56_context_init((uintptr_t)s, flip, has_alpha, avctx->skip_alpha,
                                  ff_zigzag_direct, 64, s->idct_scantable, sizeof(s->idct_scantable),
                                  FF_ARRAY_ELEMS(s->frames), AVERROR(ENOMEM), &status) ?
           (int)(int64_t)status : AVERROR_BUG;
}

av_cold int ff_vp56_free_context(VP56Context *s)
{
    return vive_vp56_context_close((uintptr_t)s, FF_ARRAY_ELEMS(s->frames)) ? 0 : AVERROR_BUG;
}
