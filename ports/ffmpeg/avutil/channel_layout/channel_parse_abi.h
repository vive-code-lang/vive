/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Transient FFmpeg ABI objects for one public layout-string call. */
typedef struct ViveChannelParse {
    AVChannelLayout *out, extra;
    const char *src;
    char *list, *key, *value;
    AVChannelCustom item, *map;
    int count;
} ViveChannelParse;
#define CHANNELS_PARSE(p) ((ViveChannelParse *)(uintptr_t)(p))

bool ff_vive_channel_use_standard(uint64_t raw, uint64_t i)
{
    *CHANNELS_PARSE(raw)->out = standard_layouts[i];
    return true;
}
bool ff_vive_channel_zero_layout(uint64_t raw) { return ff_vive_channel_empty(CHANNELS_WORD(CHANNELS_PARSE(raw)->out)); }
bool ff_vive_channel_set_fields(uint64_t raw, uint64_t order, uint64_t count, uint64_t mask)
{
    AVChannelLayout *l = CHANNELS_PARSE(raw)->out;
    l->order = order;
    l->nb_channels = count;
    l->u.mask = mask;
    return true;
}
bool ff_vive_channel_set_count(uint64_t raw, uint64_t count) { CHANNELS_PARSE(raw)->out->nb_channels = count; return true; }
bool ff_vive_channel_read_extra(uint64_t raw, uint64_t at, uint64_t *status, uint64_t *order, uint64_t *count, uint64_t *mask)
{
    ViveChannelParse *j = CHANNELS_PARSE(raw);
    *status = (int64_t)av_channel_layout_from_string(&j->extra, j->src + at);
    *order = j->extra.order;
    *count = (uint32_t)j->extra.nb_channels;
    *mask = ch_native_mask(&j->extra);
    return true;
}
bool ff_vive_channel_drop_extra(uint64_t raw) { av_channel_layout_uninit(&CHANNELS_PARSE(raw)->extra); return true; }
bool ff_vive_channel_new_join(uint64_t raw, uint64_t count)
{
    AVChannelLayout *l = CHANNELS_PARSE(raw)->out;
    l->order = AV_CHANNEL_ORDER_CUSTOM;
    l->u.map = av_calloc(count, CHANNELS_STRIDE);
    return l->u.map != NULL;
}
bool ff_vive_channel_fill_join(uint64_t raw, uint64_t first, uint64_t *accepted)
{
    ViveChannelParse *j = CHANNELS_PARSE(raw);
    size_t size = (first + j->extra.nb_channels) * CHANNELS_STRIDE;
    return vive_channel_join(CHANNELS_VIEW(&j->extra), CHANNELS_NAME, first, (uint8_t *)j->out->u.map, size, accepted);
}
bool ff_vive_channel_uninit_job(uint64_t raw) { av_channel_layout_uninit(CHANNELS_PARSE(raw)->out); return true; }
bool ff_vive_channel_open_list(uint64_t raw, uint64_t end)
{
    ViveChannelParse *j = CHANNELS_PARSE(raw);
    j->list = av_strdup(j->src);
    if (!j->list) return false;
    j->list[end] = 0;
    return true;
}
bool ff_vive_channel_take_token(uint64_t raw, uint64_t at, uint64_t *status, uint64_t *after, uint64_t *keyed)
{
    ViveChannelParse *j = CHANNELS_PARSE(raw);
    const char *cursor = j->list + at;
    *status = (int64_t)av_opt_get_key_value(&cursor, "@", "+", AV_OPT_FLAG_IMPLICIT_KEY, &j->key, &j->value);
    *after = cursor - j->list;
    *keyed = j->key != NULL;
    return true;
}
bool ff_vive_channel_read_token(uint64_t raw, uint64_t keyed, uint64_t *id)
{
    ViveChannelParse *j = CHANNELS_PARSE(raw);
    *id = (uint32_t)av_channel_from_string(keyed ? j->key : j->value);
    return true;
}
bool ff_vive_channel_save_token(uint64_t raw, uint64_t id, uint64_t keyed)
{
    ViveChannelParse *j = CHANNELS_PARSE(raw);
    j->item.id = (enum AVChannel)(uint32_t)id;
    av_strlcpy(j->item.name, keyed ? j->value : "", sizeof(j->item.name));
    av_freep(&j->key);
    av_freep(&j->value);
    return true;
}
bool ff_vive_channel_append_item(uint64_t raw)
{
    ViveChannelParse *j = CHANNELS_PARSE(raw);
    return av_dynarray2_add((void **)&j->map, &j->count, sizeof(j->item), (void *)&j->item) != NULL;
}
bool ff_vive_channel_close_list(uint64_t raw) { av_freep(&CHANNELS_PARSE(raw)->list); return true; }
bool ff_vive_channel_drop_items(uint64_t raw) { av_freep(&CHANNELS_PARSE(raw)->map); return true; }
bool ff_vive_channel_commit_items(uint64_t raw, uint64_t *count)
{
    ViveChannelParse *j = CHANNELS_PARSE(raw);
    j->out->order = AV_CHANNEL_ORDER_CUSTOM;
    j->out->nb_channels = j->count;
    j->out->u.map = j->map;
    j->map = NULL;
    *count = j->out->nb_channels;
    return true;
}
bool ff_vive_channel_canonicalize(uint64_t raw, uint64_t target, uint64_t flags)
{
    return av_channel_layout_retype(CHANNELS_PARSE(raw)->out, target, flags) == 0;
}
bool ff_vive_channel_set_errno(uint64_t clear, uint64_t event)
{
    if (clear) errno = 0;
    ch_number_errno(event);
    return true;
}
bool ff_vive_channel_set_default(uint64_t raw, uint64_t count, uint64_t *order)
{
    AVChannelLayout *l = CHANNELS_PARSE(raw)->out;
    av_channel_layout_default(l, count);
    *order = l->order;
    return true;
}
int av_channel_layout_from_string(AVChannelLayout *l, const char *text)
{
    ViveChannelParse job = { .out = l, .src = text };
    uint64_t status;
    return vive_channel_from_text(CHANNELS_WORD(&job), (const uint8_t *)text, strlen(text), CHANNELS_STANDARDS,
                                  LONG_MAX, AVERROR(EINVAL), AVERROR(ENOMEM), &status) ? (int)status : AVERROR(EINVAL);
}
