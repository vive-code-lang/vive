/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vive_channel_alloc_map(uint64_t count, uint64_t clear, uint64_t *ptr)
{
    AVChannelCustom *map = clear ? av_calloc(count, sizeof(*map)) : av_malloc_array(count, sizeof(*map));
    *ptr = (uintptr_t)map;
    return map != NULL;
}

bool vive_channel_free_map(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}

bool vive_channel_fill_map(uint64_t ptr, uint64_t count)
{
    uint64_t n;
    return vive_channel_map_init_records((uint8_t *)(uintptr_t)ptr, count * sizeof(AVChannelCustom),
                                         sizeof(AVChannelCustom), count, HAVE_BIGENDIAN, &n);
}

bool vive_channel_copy_map(uint64_t src, uint64_t dst, uint64_t count)
{
    uint64_t n;
    size_t size = count * sizeof(AVChannelCustom);
    return vive_channel_map_copy_records((const uint8_t *)(uintptr_t)src, size, (uint8_t *)(uintptr_t)dst, size, &n);
}

bool vive_channel_order_of(uint64_t layout, uint64_t *order)
{
    *order = ((AVChannelLayout *)(uintptr_t)layout)->order;
    return true;
}

bool vive_channel_take_map(uint64_t layout, uint64_t *ptr)
{
    AVChannelLayout *l = (AVChannelLayout *)(uintptr_t)layout;
    *ptr = (uintptr_t)l->u.map;
    l->u.map = NULL;
    return true;
}

bool vive_channel_zero_layout(uint64_t layout)
{
    memset((void *)(uintptr_t)layout, 0, sizeof(AVChannelLayout));
    return true;
}

bool vive_channel_copy_fields(uint64_t dst, uint64_t src, uint64_t *order, uint64_t *count)
{
    AVChannelLayout *d = (AVChannelLayout *)(uintptr_t)dst;
    *d = *(const AVChannelLayout *)(uintptr_t)src;
    *order = d->order;
    *count = (uint32_t)d->nb_channels;
    return true;
}

bool vive_channel_store_map(uint64_t dst, uint64_t count, uint64_t ptr)
{
    AVChannelLayout *l = (AVChannelLayout *)(uintptr_t)dst;
    l->order = AV_CHANNEL_ORDER_CUSTOM;
    l->nb_channels = count;
    l->u.map = (AVChannelCustom *)(uintptr_t)ptr;
    return true;
}

bool vive_channel_store_mask(uint64_t dst, uint64_t count, uint64_t mask)
{
    AVChannelLayout *l = (AVChannelLayout *)(uintptr_t)dst;
    l->order = AV_CHANNEL_ORDER_NATIVE;
    l->nb_channels = count;
    l->u.mask = mask;
    return true;
}
