/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_LAYOUT_STORAGE_H
#define VIVE_AAC_LAYOUT_STORAGE_H
#include <vive_aac_layout.h>

typedef struct ViveAACOutput {
    AACDecContext *ac;
    uint8_t (*layout)[3];
} ViveAACOutput;

static uint64_t sniff_channel_order(uint8_t (*layout)[3], int tags);
static inline AACDecContext *aac_layout_context(uint64_t ptr) { return (void *)(uintptr_t)ptr; }
static inline ViveAACOutput *aac_layout_job(uint64_t ptr) { return (void *)(uintptr_t)ptr; }
static inline OutputConfiguration *aac_layout_oc(uint64_t ptr) { return (void *)(uintptr_t)ptr; }

#define AAC_LAYOUT(name, ...) bool ff_vive_aaclayout_##name(__VA_ARGS__); bool ff_vive_aaclayout_##name(__VA_ARGS__)

AAC_LAYOUT(element, uint64_t ac, uint64_t kind, uint64_t id, uint64_t *che)
{
    *che = (uintptr_t)aac_layout_context(ac)->che[kind][id];
    return true;
}

AAC_LAYOUT(create, uint64_t ac, uint64_t kind, uint64_t id, uint64_t *result)
{
    AACDecContext *s = aac_layout_context(ac);
    *result = (uint32_t)s->proc.sbr_ctx_alloc_init(s, &s->che[kind][id], kind);
    return true;
}

AAC_LAYOUT(output, uint64_t ac, uint64_t channel, uint64_t kind, uint64_t id, uint64_t side)
{
    AACDecContext *s = aac_layout_context(ac);
    s->output_element[channel] = &s->che[kind][id]->ch[side];
    return true;
}

AAC_LAYOUT(alias, uint64_t ac, uint64_t kind, uint64_t id, uint64_t *che)
{
    *che = (uintptr_t)aac_layout_context(ac)->tag_che_map[kind][id];
    return true;
}

AAC_LAYOUT(set_alias, uint64_t ac, uint64_t kind, uint64_t id, uint64_t che)
{
    aac_layout_context(ac)->tag_che_map[kind][id] = (void *)(uintptr_t)che;
    return true;
}

AAC_LAYOUT(close_sbr, uint64_t ac, uint64_t che)
{
    aac_layout_context(ac)->proc.sbr_ctx_close((void *)(uintptr_t)che);
    return true;
}

AAC_LAYOUT(free, uint64_t ac, uint64_t kind, uint64_t id)
{
    av_freep(&aac_layout_context(ac)->che[kind][id]);
    return true;
}

AAC_LAYOUT(clear_output, uint64_t ac)
{
    AACDecContext *s = aac_layout_context(ac);
    memset(s->output_element, 0, sizeof(s->output_element));
    return true;
}

AAC_LAYOUT(too_many, uint64_t ac)
{
    av_log(aac_layout_context(ac)->avctx, AV_LOG_ERROR, "Too many channels\n");
    return true;
}

AAC_LAYOUT(reset_planes, uint64_t che)
{
    ChannelElement *e = (void *)(uintptr_t)che;
    e->ch[0].output = e->ch[0].ret_buf;
    e->ch[1].output = e->ch[1].ret_buf;
    return true;
}

AAC_LAYOUT(unref_frame, uint64_t ac)
{
    av_frame_unref(aac_layout_context(ac)->frame);
    return true;
}

AAC_LAYOUT(channels, uint64_t ac, uint64_t *count)
{
    *count = aac_layout_context(ac)->avctx->ch_layout.nb_channels;
    return true;
}

AAC_LAYOUT(allocate_frame, uint64_t ac, uint64_t samples, uint64_t *status)
{
    AACDecContext *s = aac_layout_context(ac);
    s->frame->nb_samples = samples;
    *status = (uint32_t)ff_get_buffer(s->avctx, s->frame, 0);
    return true;
}

AAC_LAYOUT(routed, uint64_t ac, uint64_t index, uint64_t *output)
{
    *output = (uintptr_t)aac_layout_context(ac)->output_element[index];
    return true;
}

AAC_LAYOUT(frame_plane, uint64_t ac, uint64_t index, uint64_t output)
{
    SingleChannelElement *elem = (void *)(uintptr_t)output;
    elem->output = (void *)aac_layout_context(ac)->frame->extended_data[index];
    return true;
}

AAC_LAYOUT(context, uint64_t job, uint64_t *ac, uint64_t *frame, uint64_t *alias,
           uint64_t *reorder, uint64_t *ps)
{
    ViveAACOutput *j = aac_layout_job(job);
    *ac = (uintptr_t)j->ac;
    *frame = !!j->ac->frame;
    *alias = j->ac->oc[1].layout_map == j->layout;
    *reorder = j->ac->output_channel_order == CHANNEL_ORDER_DEFAULT;
    *ps = (int64_t)j->ac->oc[1].m4ac.ps;
    return true;
}

AAC_LAYOUT(save, uint64_t job, uint64_t tags)
{
    ViveAACOutput *j = aac_layout_job(job);
    memcpy(j->ac->oc[1].layout_map, j->layout, tags * sizeof(*j->layout));
    j->ac->oc[1].layout_map_tags = tags;
    return true;
}

AAC_LAYOUT(tag, uint64_t job, uint64_t i, uint64_t *kind, uint64_t *id, uint64_t *position)
{
    const uint8_t *e = aac_layout_job(job)->layout[i];
    *kind = e[0];
    *id = e[1];
    *position = e[2];
    return true;
}

AAC_LAYOUT(bad_id, uint64_t ac)
{
    avpriv_request_sample(aac_layout_context(ac)->avctx, "Too large remapped id");
    return true;
}

AAC_LAYOUT(sniff, uint64_t job, uint64_t tags, uint64_t *mask)
{
    *mask = sniff_channel_order(aac_layout_job(job)->layout, tags);
    return true;
}

AAC_LAYOUT(uninit, uint64_t ac)
{
    av_channel_layout_uninit(&aac_layout_context(ac)->oc[1].ch_layout);
    return true;
}

AAC_LAYOUT(mask, uint64_t ac, uint64_t mask)
{
    av_channel_layout_from_mask(&aac_layout_context(ac)->oc[1].ch_layout, mask);
    return true;
}

AAC_LAYOUT(count, uint64_t ac, uint64_t channels)
{
    AVChannelLayout *layout = &aac_layout_context(ac)->oc[1].ch_layout;
    layout->order = AV_CHANNEL_ORDER_UNSPEC;
    layout->nb_channels = channels;
    return true;
}

AAC_LAYOUT(apply, uint64_t ac, uint64_t status)
{
    AACDecContext *s = aac_layout_context(ac);
    av_channel_layout_copy(&s->avctx->ch_layout, &s->oc[1].ch_layout);
    s->oc[1].status = status;
    return true;
}

AAC_LAYOUT(configs, uint64_t ac, uint64_t *prior, uint64_t *live, uint64_t *saved, uint64_t *active)
{
    AACDecContext *s = aac_layout_context(ac);
    *prior = (uintptr_t)&s->oc[0];
    *live = (uintptr_t)&s->oc[1];
    *saved = s->oc[0].status;
    *active = s->oc[1].status;
    return true;
}

AAC_LAYOUT(entries, uint64_t config, uint64_t *count)
{
    *count = aac_layout_oc(config)->usac.nb_elems;
    return true;
}

AAC_LAYOUT(replace, uint64_t dst, uint64_t src, uint64_t i)
{
    av_refstruct_replace(&aac_layout_oc(dst)->usac.elems[i].ext.pl_buf,
                         aac_layout_oc(src)->usac.elems[i].ext.pl_buf);
    return true;
}

AAC_LAYOUT(drop, uint64_t dst, uint64_t i)
{
    av_refstruct_unref(&aac_layout_oc(dst)->usac.elems[i].ext.pl_buf);
    return true;
}

AAC_LAYOUT(copy, uint64_t dst, uint64_t src)
{
    *aac_layout_oc(dst) = *aac_layout_oc(src);
    return true;
}

AAC_LAYOUT(unlock, uint64_t live)
{
    aac_layout_oc(live)->status = OC_NONE;
    return true;
}

AAC_LAYOUT(restore, uint64_t ac)
{
    AACDecContext *s = aac_layout_context(ac);
    OutputConfiguration *live = &s->oc[1];
    s->avctx->ch_layout = live->ch_layout;
    ff_aac_output_configure(s, live->layout_map, live->layout_map_tags, live->status, 0);
    return true;
}
#undef AAC_LAYOUT

static int frame_configure_elements(AVCodecContext *avctx)
{
    uint64_t result;
    return vive_aac_layout_frame((uintptr_t)avctx->priv_data, MAX_ELEM_ID, &result)
        ? (int32_t)result : AVERROR_INVALIDDATA;
}

static int push_output_configuration(AACDecContext *ac)
{
    uint64_t pushed;
    return vive_aac_layout_trial((uintptr_t)ac, 1, &pushed) && pushed;
}

static void pop_output_configuration(AACDecContext *ac)
{
    uint64_t restored;
    vive_aac_layout_trial((uintptr_t)ac, 0, &restored);
}

int ff_aac_output_configure(AACDecContext *ac, uint8_t layout_map[MAX_ELEM_ID * 4][3], int tags,
                            enum OCStatus oc_type, int get_new_frame)
{
    uint8_t remap[TYPE_END * MAX_ELEM_ID] = { 0 }, counts[TYPE_END] = { 0 };
    ViveAACOutput job = { .ac = ac, .layout = layout_map };
    uint64_t result;
    return vive_aac_layout_output((uintptr_t)&job, remap, sizeof(remap), counts, sizeof(counts),
                                  tags, oc_type, get_new_frame, MAX_ELEM_ID, MAX_CHANNELS, &result)
        ? (int32_t)result : AVERROR_INVALIDDATA;
}
#endif
