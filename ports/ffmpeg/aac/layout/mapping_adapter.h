/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_LAYOUT_MAPPING_ADAPTER_H
#define VIVE_AAC_LAYOUT_MAPPING_ADAPTER_H
#include <vive_aac_layout.h>

typedef struct ViveAACDefaultMap {
    AACDecContext *ac;
    AVCodecContext *avctx;
    int *tags;
} ViveAACDefaultMap;

#define AAC_MAP(name, ...) bool ff_vive_aacmap_##name(__VA_ARGS__); bool ff_vive_aacmap_##name(__VA_ARGS__)

static inline ViveAACDefaultMap *aac_default_map(uint64_t job)
{
    return (ViveAACDefaultMap *)(uintptr_t)job;
}

static inline AACDecContext *aac_map_context(uint64_t ac)
{
    return (AACDecContext *)(uintptr_t)ac;
}

AAC_MAP(tag_count, uint64_t job, uint64_t count)
{
    *aac_default_map(job)->tags = count;
    return true;
}

AAC_MAP(invalid, uint64_t job, uint64_t config)
{
    av_log(aac_default_map(job)->avctx, AV_LOG_ERROR, "invalid default channel configuration (%d)\n", (int)config);
    return true;
}

AAC_MAP(wide_state, uint64_t job, uint64_t *present, uint64_t *count)
{
    AACDecContext *ac = aac_default_map(job)->ac;
    *present = !!ac;
    *count = ac ? ac->warned_71_wide : 0;
    return true;
}

AAC_MAP(wide_count, uint64_t job, uint64_t value)
{
    aac_default_map(job)->ac->warned_71_wide = value;
    return true;
}

AAC_MAP(wide_message, uint64_t job)
{
    av_log(aac_default_map(job)->avctx, AV_LOG_INFO,
           "Assuming an incorrectly encoded 7.1 channel layout instead of a spec-compliant "
           "7.1(wide) layout, use -strict %d to decode according to the specification instead.\n",
           FF_COMPLIANCE_STRICT);
    return true;
}

int ff_aac_set_default_channel_config(AACDecContext *ac, AVCodecContext *avctx,
                                      uint8_t (*layout_map)[3], int *tags, int channel_config)
{
    ViveAACDefaultMap job = { ac, avctx, tags };
    uint64_t ok, count;
    if (!vive_aac_layout_default((uint8_t *)layout_map, sizeof(ff_aac_channel_layout_map[0]),
            (const uint8_t *)ff_tags_per_config, sizeof(ff_tags_per_config),
            (const uint8_t *)ff_aac_channel_layout_map, sizeof(ff_aac_channel_layout_map),
            (uintptr_t)&job, channel_config, avctx->strict_std_compliance, &ok, &count))
        return AVERROR_INVALIDDATA;
    return ok ? 0 : AVERROR_INVALIDDATA;
}

AAC_MAP(state, uint64_t ac, uint64_t *config, uint64_t *mapped)
{
    AACDecContext *d = aac_map_context(ac);
    *config = d->oc[1].m4ac.chan_config;
    *mapped = d->tags_mapped;
    return true;
}

AAC_MAP(get, uint64_t ac, uint64_t type, uint64_t id, uint64_t *element)
{
    *element = (uintptr_t)aac_map_context(ac)->tag_che_map[type][id];
    return true;
}

AAC_MAP(push, uint64_t ac)
{
    push_output_configuration(aac_map_context(ac));
    return true;
}

AAC_MAP(trial_message, uint64_t ac, uint64_t type)
{
    av_log(aac_map_context(ac)->avctx, AV_LOG_DEBUG, "%s\n",
           type == TYPE_CPE ? "mono with CPE" : "stereo with SCE");
    return true;
}

AAC_MAP(stereo, uint64_t ac, uint8_t *layout, size_t size, uint64_t *ok, uint64_t *tags)
{
    AACDecContext *d = aac_map_context(ac);
    int count = 0;
    int status = ff_aac_set_default_channel_config(d, d->avctx, (uint8_t (*)[3])layout, &count, 2);
    *ok = status >= 0;
    *tags = count;
    return true;
}

AAC_MAP(trial, uint64_t ac, uint8_t *layout, size_t size, uint64_t tags, uint64_t *ok)
{
    *ok = ff_aac_output_configure(aac_map_context(ac), (uint8_t (*)[3])layout, tags, OC_TRIAL_FRAME, 1) >= 0;
    return true;
}

AAC_MAP(config, uint64_t ac, uint64_t config)
{
    aac_map_context(ac)->oc[1].m4ac.chan_config = config;
    return true;
}

AAC_MAP(ps, uint64_t ac, uint64_t value)
{
    aac_map_context(ac)->oc[1].m4ac.ps = value;
    return true;
}

AAC_MAP(sbr, uint64_t ac, uint64_t *value)
{
    *value = aac_map_context(ac)->oc[1].m4ac.sbr;
    return true;
}

AAC_MAP(remapped, uint64_t ac, uint64_t *count)
{
    *count = aac_map_context(ac)->warned_remapping_once;
    return true;
}

AAC_MAP(remap_message, uint64_t ac, uint64_t type, uint64_t id, uint64_t target)
{
    av_log(aac_map_context(ac)->avctx, AV_LOG_WARNING,
           "This stream seems to incorrectly report its last channel as %s[%d], mapping to %s\n",
           type == TYPE_SCE ? "SCE" : "LFE", (int)id, target == TYPE_LFE ? "LFE[0]" : "SCE[1]");
    return true;
}

AAC_MAP(warned, uint64_t ac, uint64_t value)
{
    aac_map_context(ac)->warned_remapping_once = value;
    return true;
}

AAC_MAP(count, uint64_t ac, uint64_t mapped)
{
    aac_map_context(ac)->tags_mapped = mapped;
    return true;
}

AAC_MAP(bind, uint64_t ac, uint64_t type, uint64_t id, uint64_t source, uint64_t index, uint64_t *element)
{
    AACDecContext *d = aac_map_context(ac);
    ChannelElement *che = d->che[source][index];
    d->tag_che_map[type][id] = che;
    *element = (uintptr_t)che;
    return true;
}

ChannelElement *ff_aac_get_che(AACDecContext *ac, int type, int elem_id)
{
    uint8_t layout[4 * MAX_ELEM_ID][3];
    uint64_t element = 0;
    vive_aac_layout_find((uint8_t *)layout, sizeof(layout),
                         (const uint8_t *)ff_tags_per_config, sizeof(ff_tags_per_config),
                         (uintptr_t)ac, type, elem_id, &element);
    return (ChannelElement *)(uintptr_t)element;
}

#undef AAC_MAP
#endif
