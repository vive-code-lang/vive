/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_refs.h>

static inline HEVCLayerContext *hdpb_layer(uint64_t layer)
{
    return (HEVCLayerContext *)(uintptr_t)layer;
}

bool ff_vive_hdpb_layer(uint64_t context, uint64_t index, uint64_t *layer)
{
    HEVCContext *s = (HEVCContext *)(uintptr_t)context;
    *layer = (uintptr_t)&s->layers[index];
    return true;
}

bool ff_vive_hdpb_slot(uint64_t layer, uint64_t index, uint64_t *live, uint64_t *poc,
                       uint64_t *flags, uint64_t *base)
{
    const HEVCFrame *f = &hdpb_layer(layer)->DPB[index];
    *live = f->f != NULL;
    *poc = (uint32_t)f->poc;
    *flags = f->flags;
    *base = (uint32_t)f->base_layer_frame;
    return true;
}

bool ff_vive_hdpb_flags(uint64_t layer, uint64_t index, uint64_t *flags)
{
    *flags = hdpb_layer(layer)->DPB[index].flags;
    return true;
}

bool ff_vive_hdpb_release(uint64_t layer, uint64_t index, uint64_t mask)
{
    ff_hevc_unref_frame(&hdpb_layer(layer)->DPB[index], (int)mask);
    return true;
}

bool ff_vive_hdpb_emit(uint64_t context, uint64_t layer, uint64_t index,
                       uint64_t corrupt, uint64_t *status)
{
    HEVCContext *s = (HEVCContext *)(uintptr_t)context;
    HEVCFrame *frame = &hdpb_layer(layer)->DPB[index];
    AVFrame *f = frame->needs_fg ? frame->frame_grain : frame->f;
    if (corrupt)
        f->flags |= AV_FRAME_FLAG_CORRUPT;
    f->pkt_dts = s->pkt_dts;
    *status = (uint32_t)av_container_fifo_write(s->output_fifo, f, AV_CONTAINER_FIFO_FLAG_REF);
    return true;
}

bool ff_vive_hdpb_log(uint64_t context, uint64_t layer, uint64_t index, uint64_t output)
{
    HEVCContext *s = (HEVCContext *)(uintptr_t)context;
    av_log(s->avctx, AV_LOG_DEBUG, "%s frame with POC %d/%d.\n",
           output ? "Output" : "Discarded", (int)layer, s->layers[layer].DPB[index].poc);
    return true;
}

static int hevc_refs_output(HEVCContext *s, unsigned decode, unsigned display,
                            unsigned reorder, unsigned buffering, int discard)
{
    uint64_t status;
    vive_hevc_ref_output((uintptr_t)s, FF_ARRAY_ELEMS(s->layers),
                         FF_ARRAY_ELEMS(s->layers[0].DPB), decode, display,
                         reorder, buffering, discard, &status);
    return (int32_t)status;
}

