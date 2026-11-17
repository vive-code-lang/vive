/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Derived from FFmpeg dts2pts, Copyright (c) 2022 James Almer. */
#include <vive_dts2pts.h>

typedef struct DTS2PTSContext {
    AVFifo *fifo;
    struct AVTreeNode *root;
    AVRefStructPool *pool;
    CodedBitstreamContext *cbc;
    CodedBitstreamFragment au;
    unsigned capacity;
    uint8_t order[88];
    bool hevc;
} DTS2PTSContext;

typedef struct {
    AVBSFContext *ctx;
    DTS2PTSContext *s;
    AVPacket *in, *out;
    int error;
} DTS2PTSCall;

static DTS2PTSCall *d2p_call(uint64_t ref)
{
    return (DTS2PTSCall *)(uintptr_t)ref;
}

static bool d2p_status(DTS2PTSCall *call, int ret)
{
    if (ret < 0)
        call->error = ret;
    return ret >= 0;
}

static int d2p_cmp(const void *a, const void *b)
{
    const DTS2PTSNode *key = a, *node = b;
    return key->poc == node->poc ? FFDIFFSIGN(key->gop, node->gop)
                                 : FFDIFFSIGN(key->poc, node->poc);
}

static int d2p_free(void *opaque, void *elem)
{
    DTS2PTSNode *node = elem;
    av_refstruct_unref(&node);
    return 0;
}

static int d2p_shift_node(void *opaque, void *elem)
{
    DTS2PTSNode *node = elem;
    node->poc -= *(const int *)opaque;
    return 0;
}

static int d2p_same_gop(void *opaque, void *elem)
{
    const DTS2PTSNode *node = elem;
    return FFDIFFSIGN(((const int *)opaque)[1], node->gop);
}

bool ff_vive_d2p_shift(uint64_t ref, uint64_t amount, uint64_t one_gop, uint64_t gop)
{
    int key[] = { amount, gop };
    av_tree_enumerate(d2p_call(ref)->s->root, key, one_gop ? d2p_same_gop : NULL, d2p_shift_node);
    return true;
}

bool ff_vive_d2p_insert(uint64_t ref, uint64_t poc, uint64_t gop, uint64_t stamp, uint64_t duration)
{
    DTS2PTSCall *call = d2p_call(ref);
    struct AVTreeNode *tree_node = av_tree_node_alloc();
    DTS2PTSNode *entry, *prior;
    if (!tree_node)
        return d2p_status(call, AVERROR(ENOMEM));
    entry = av_refstruct_pool_get(call->s->pool);
    if (!entry) {
        av_free(tree_node);
        return d2p_status(call, AVERROR(ENOMEM));
    }
    *entry = (DTS2PTSNode){ .poc = poc, .gop = gop, .dts = stamp, .duration = duration };
    prior = av_tree_insert(&call->s->root, entry, d2p_cmp, &tree_node);
    if (prior && prior != entry) {
        *prior = *entry;
        av_refstruct_unref(&entry);
        av_free(tree_node);
    }
    return true;
}

bool ff_vive_d2p_find(uint64_t ref, uint64_t poc, uint64_t gop,
                      uint64_t *exact, uint64_t *lower, uint64_t *upper)
{
    DTS2PTSNode key = { .poc = poc, .gop = gop };
    void *neighbors[2] = { NULL, NULL };
    *exact = (uintptr_t)av_tree_find(d2p_call(ref)->s->root, &key, d2p_cmp, neighbors);
    *lower = (uintptr_t)neighbors[0];
    *upper = (uintptr_t)neighbors[1];
    return true;
}

bool ff_vive_d2p_node(uint64_t ref, uint64_t *poc, uint64_t *stamp, uint64_t *duration)
{
    const DTS2PTSNode *entry = (const DTS2PTSNode *)(uintptr_t)ref;
    *poc = entry->poc;
    *stamp = entry->dts;
    *duration = entry->duration;
    return true;
}

bool ff_vive_d2p_remove(uint64_t ref, uint64_t node)
{
    DTS2PTSNode *entry = (DTS2PTSNode *)(uintptr_t)node;
    struct AVTreeNode *detached = NULL;
    av_tree_insert(&d2p_call(ref)->s->root, entry, d2p_cmp, &detached);
    av_refstruct_unref(&entry);
    av_free(detached);
    return true;
}

bool ff_vive_d2p_enqueue(uint64_t ref, uint64_t poc, uint64_t step, uint64_t gop)
{
    DTS2PTSCall *call = d2p_call(ref);
    DTS2PTSFrame frame = { call->in, poc, step, gop };
    return d2p_status(call, av_fifo_write(call->s->fifo, &frame, 1));
}

bool ff_vive_d2p_dequeue(uint64_t ref, uint64_t *poc, uint64_t *step, uint64_t *gop,
                         uint64_t *duration)
{
    DTS2PTSCall *call = d2p_call(ref);
    DTS2PTSFrame frame;
    if (!d2p_status(call, av_fifo_read(call->s->fifo, &frame, 1)))
        return false;
    av_packet_move_ref(call->out, frame.pkt);
    av_packet_free(&frame.pkt);
    *poc = frame.poc;
    *step = frame.poc_diff;
    *gop = frame.gop;
    *duration = call->out->duration;
    return true;
}

bool ff_vive_d2p_space(uint64_t ref, uint64_t *space)
{
    *space = av_fifo_can_write(d2p_call(ref)->s->fifo);
    return true;
}

bool ff_vive_d2p_count(uint64_t ref, uint64_t *count)
{
    *count = av_fifo_can_read(d2p_call(ref)->s->fifo);
    return true;
}

bool ff_vive_d2p_log_queued(uint64_t ref, uint64_t poc, uint64_t gop,
                            uint64_t position, uint64_t stamp)
{
    DTS2PTSCall *call = d2p_call(ref);
    if (call->s->hevc)
        av_log(call->ctx, AV_LOG_DEBUG, "Queueing frame with POC %d, GOP %d, nb_frame %d, dts %"PRId64"\n",
               (int)poc, (int)gop, (int)position, (int64_t)stamp);
    else
        av_log(call->ctx, AV_LOG_DEBUG, "Queueing frame with POC %d, GOP %d, dts %"PRId64"\n",
               (int)poc, (int)gop, (int64_t)stamp);
    return true;
}

bool ff_vive_d2p_log_generated(uint64_t ref, uint64_t poc, uint64_t gop, uint64_t previous)
{
    DTS2PTSCall *call = d2p_call(ref);
    const DTS2PTSNode *entry = (const DTS2PTSNode *)(uintptr_t)previous;
    av_log(call->ctx, AV_LOG_DEBUG, "Queueing frame for POC %d, GOP %d, dts %"PRId64", "
           "generated from POC %d, GOP %d, dts %"PRId64", duration %"PRId64"\n",
           (int)poc, (int)gop, call->out->pts, entry->poc, entry->gop, entry->dts, entry->duration);
    return true;
}

bool ff_vive_d2p_log_output(uint64_t ref, uint64_t poc, uint64_t gop)
{
    DTS2PTSCall *call = d2p_call(ref);
    av_log(call->ctx, AV_LOG_DEBUG, "Returning frame for POC %d, GOP %d, dts %"PRId64", pts %"PRId64"\n",
           (int)poc, (int)gop, call->out->dts, call->out->pts);
    return true;
}

bool ff_vive_d2p_hevc_latency(uint64_t ref, uint64_t latency, uint64_t poc, uint64_t position)
{
    av_log(d2p_call(ref)->ctx, AV_LOG_DEBUG, "Latency %d, poc %d, nb_frame %d\n",
           (int)latency, (int)poc, (int)position);
    return true;
}

bool ff_vive_d2p_missing(uint64_t ref, uint64_t poc)
{
    av_log(d2p_call(ref)->ctx, AV_LOG_WARNING, "No timestamp for POC %d in tree\n", (int)poc);
    return true;
}

bool ff_vive_d2p_bad_poc(uint64_t ref)
{
    av_log(d2p_call(ref)->ctx, AV_LOG_ERROR, "ff_h264_init_poc() failure\n");
    return true;
}

bool ff_vive_d2p_pts(uint64_t ref, uint64_t stamp)
{
    d2p_call(ref)->out->pts = stamp;
    return true;
}

bool ff_vive_d2p_packet_times(uint64_t ref, uint64_t *dts, uint64_t *duration)
{
    const AVPacket *in = d2p_call(ref)->in;
    *dts = in->dts;
    *duration = in->duration;
    return true;
}

bool ff_vive_d2p_take(uint64_t ref, uint64_t *ended)
{
    DTS2PTSCall *call = d2p_call(ref);
    int ret = ff_bsf_get_packet(call->ctx, &call->in);
    *ended = ret == AVERROR_EOF;
    return *ended || d2p_status(call, ret);
}

bool ff_vive_d2p_parse(uint64_t ref, uint64_t *units)
{
    DTS2PTSCall *call = d2p_call(ref);
    int ret = ff_cbs_read_packet(call->s->cbc, &call->s->au, call->in);
    if (ret < 0)
        av_log(call->ctx, AV_LOG_WARNING, "Failed to parse access unit.\n");
    *units = call->s->au.nb_units;
    return d2p_status(call, ret);
}

bool ff_vive_d2p_unit_type(uint64_t ref, uint64_t index, uint64_t *nal)
{
    *nal = d2p_call(ref)->s->au.units[index].type;
    return true;
}

bool ff_vive_d2p_finish(uint64_t ref, uint64_t retained)
{
    DTS2PTSCall *call = d2p_call(ref);
    ff_cbs_fragment_reset(&call->s->au);
    if (!retained)
        av_packet_free(&call->in);
    call->in = NULL;
    return true;
}

bool ff_vive_d2p_empty(uint64_t ref)
{
    av_log(d2p_call(ref)->ctx, AV_LOG_ERROR, "No slices in access unit\n");
    return true;
}

#include <dts2pts_cbs.h>

static int dts2pts_init(AVBSFContext *ctx)
{
    static const CodedBitstreamUnitType avc_units[] = {
        H264_NAL_SPS, H264_NAL_PPS, H264_NAL_IDR_SLICE, H264_NAL_SLICE,
    };
    DTS2PTSContext *s = ctx->priv_data;
    int ret;
    s->hevc = ctx->par_in->codec_id == AV_CODEC_ID_HEVC;
    s->capacity = s->hevc ? HEVC_MAX_DPB_SIZE * 2 : H264_MAX_DPB_FRAMES * 4;
    s->fifo = av_fifo_alloc2(s->capacity, sizeof(DTS2PTSFrame), 0);
    s->pool = av_refstruct_pool_alloc(sizeof(DTS2PTSNode), AV_REFSTRUCT_POOL_FLAG_NO_ZEROING);
    if (!s->fifo || !s->pool)
        return AVERROR(ENOMEM);
    ret = ff_cbs_init(&s->cbc, ctx->par_in->codec_id, ctx);
    if (ret < 0)
        return ret;
    if (!s->hevc) {
        s->cbc->decompose_unit_types = avc_units;
        s->cbc->nb_decompose_unit_types = FF_ARRAY_ELEMS(avc_units);
    }
    vive_tr_reset(s->order, sizeof(s->order), s->hevc, ctx->par_in->video_delay);
    if (ctx->par_in->extradata_size) {
        ret = ff_cbs_read_extradata(s->cbc, &s->au, ctx->par_in);
        if (ret < 0)
            av_log(ctx, AV_LOG_WARNING, "Failed to parse extradata.\n");
        ff_cbs_fragment_reset(&s->au);
    }
    return 0;
}

static int dts2pts_filter(AVBSFContext *ctx, AVPacket *out)
{
    DTS2PTSContext *s = ctx->priv_data;
    DTS2PTSCall call = { .ctx = ctx, .s = s, .out = out, .error = AVERROR_INVALIDDATA };
    uint64_t ended;
    if (vive_tr_receive((uintptr_t)&call, s->order, sizeof(s->order), s->hevc, s->capacity, &ended))
        return ended ? AVERROR_EOF : 0;
    av_packet_unref(out);
    return call.error;
}

static void dts2pts_flush(AVBSFContext *ctx)
{
    DTS2PTSContext *s = ctx->priv_data;
    DTS2PTSFrame frame;
    vive_tr_reset(s->order, sizeof(s->order), s->hevc, ctx->par_in->video_delay);
    while (s->fifo && av_fifo_read(s->fifo, &frame, 1) >= 0)
        av_packet_free(&frame.pkt);
    av_tree_enumerate(s->root, NULL, NULL, d2p_free);
    av_tree_destroy(s->root);
    s->root = NULL;
    ff_cbs_fragment_reset(&s->au);
    if (s->cbc)
        ff_cbs_flush(s->cbc);
}

static void dts2pts_close(AVBSFContext *ctx)
{
    DTS2PTSContext *s = ctx->priv_data;
    dts2pts_flush(ctx);
    av_fifo_freep2(&s->fifo);
    av_refstruct_pool_uninit(&s->pool);
    ff_cbs_fragment_free(&s->au);
    ff_cbs_close(&s->cbc);
}
