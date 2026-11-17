/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void lcr_free_context(AVRefStructOpaque unused, void *object)
{
    FFViveLCEVCRuntime j = { .lcevc = object };
    vive_lcr_release((uintptr_t)&j, j.lcevc->initialized, !!j.lcevc->frag);
}

bool ff_vive_lcr_alloc_context(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    j->lcevc = av_refstruct_alloc_ext(sizeof(*j->lcevc), 0, NULL, lcr_free_context);
    return j->lcevc != NULL;
}

bool ff_vive_lcr_alloc_fragment(uint64_t h)
{
    FFLCEVCContext *l = lcr(h)->lcevc;
    l->frag = av_mallocz(sizeof(*l->frag));
    return l->frag != NULL;
}

bool ff_vive_lcr_open_cbs(uint64_t h, uint64_t *status)
{
    FFViveLCEVCRuntime *j = lcr(h);
    *status = ff_cbs_init(&j->lcevc->cbc, AV_CODEC_ID_LCEVC, j->logctx);
    return true;
}

bool ff_vive_lcr_select_idr(uint64_t h)
{
    static const CodedBitstreamUnitType idr = LCEVC_IDR_NUT;
    CodedBitstreamContext *cbs = lcr(h)->lcevc->cbc;
    cbs->decompose_unit_types = &idr;
    cbs->nb_decompose_unit_types = 1;
    return true;
}

bool ff_vive_lcr_publish(uint64_t h)
{
    FFViveLCEVCRuntime *j = lcr(h);
    *j->out_context = j->lcevc;
    return true;
}

bool ff_vive_lcr_drop_context(uint64_t h)
{
    av_refstruct_unref(&lcr(h)->lcevc);
    return true;
}

bool ff_vive_lcr_finish_pending(uint64_t h)
{
    LCEVC_SynchronizeDecoder(lcr(h)->lcevc->decoder, true);
    return true;
}

bool ff_vive_lcr_release_units(uint64_t h)
{
    ff_cbs_fragment_free(lcr(h)->lcevc->frag);
    return true;
}

bool ff_vive_lcr_free_fragment(uint64_t h)
{
    av_freep(&lcr(h)->lcevc->frag);
    return true;
}

bool ff_vive_lcr_close_cbs(uint64_t h)
{
    ff_cbs_close(&lcr(h)->lcevc->cbc);
    return true;
}

bool ff_vive_lcr_clear_context(uint64_t h)
{
    *lcr(h)->lcevc = (FFLCEVCContext){0};
    return true;
}

bool ff_vive_lcr_drop_frame(uint64_t h)
{
    av_frame_free(&lcr(h)->fc->frame);
    return true;
}

bool ff_vive_lcr_free_frame_job(uint64_t h)
{
    av_free(lcr(h)->fc);
    return true;
}

bool ff_vive_lcr_read_fragment(uint64_t h, uint64_t *status)
{
    FFViveLCEVCRuntime *j = lcr(h);
    const AVFrameSideData *sd = av_frame_get_side_data(j->input, AV_FRAME_DATA_LCEVC);
    *status = ff_cbs_read(j->lcevc->cbc, j->lcevc->frag, sd->buf, sd->data, sd->size);
    return true;
}

bool ff_vive_lcr_configuration(uint64_t h, uint64_t *kind, uint64_t *width, uint64_t *height)
{
    FFViveLCEVCRuntime *j = lcr(h);
    if (ff_cbs_lcevc_find_process_block(j->lcevc->cbc, j->lcevc->frag,
                                        LCEVC_PAYLOAD_TYPE_GLOBAL_CONFIG, &j->block) < 0)
        return false;
    LCEVCRawGlobalConfig *gc = j->block->payload;
    *kind = gc->resolution_type;
    *width = gc->custom_resolution_width;
    *height = gc->custom_resolution_height;
    return true;
}

bool ff_vive_lcr_dimensions(uint64_t h, uint64_t width, uint64_t height)
{
    FFViveLCEVCRuntime *j = lcr(h);
    *j->width = width;
    *j->height = height;
    return true;
}

bool ff_vive_lcr_parse_error(uint64_t h)
{
    av_log(lcr(h)->logctx, AV_LOG_ERROR, "Failed to parse Access Unit.\n");
    return true;
}

bool ff_vive_lcr_reset(uint64_t h)
{
    ff_cbs_fragment_reset(lcr(h)->lcevc->frag);
    return true;
}

int ff_lcevc_alloc(FFLCEVCContext **out, void *logctx)
{
    FFViveLCEVCRuntime j = { .out_context = out, .logctx = logctx };
    uint64_t status;
    if (!vive_lcr_alloc((uintptr_t)&j, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

int ff_lcevc_parse_frame(FFLCEVCContext *l, const AVFrame *frame, int *w, int *height, void *logctx)
{
    FFViveLCEVCRuntime j = { .lcevc = l, .input = frame, .width = w, .height = height, .logctx = logctx };
    uint64_t status;
    if (!vive_lcr_parse((uintptr_t)&j, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

void ff_lcevc_unref(void *opaque)
{
    FFLCEVCFrame *fc = opaque;
    FFViveLCEVCRuntime j = { .lcevc = fc->lcevc, .fc = fc };
    vive_lcr_unref_frame((uintptr_t)&j);
}
