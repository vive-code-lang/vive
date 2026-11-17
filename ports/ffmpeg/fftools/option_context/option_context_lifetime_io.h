/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool voc_option(uint64_t index, uint64_t *name, uint64_t *flags, uint64_t *type, uint64_t *offset)
{
    const OptionDef *entry = options + index;
    *name = (uintptr_t)entry->name;
    *flags = entry->flags;
    *type = entry->type;
    *offset = (entry->flags & OPT_FLAG_OFFSET) ? entry->u.off : 0;
    return true;
}

bool voc_items(uint64_t place, uint64_t *array, uint64_t *count)
{
    SpecifierOptList *list = (SpecifierOptList *)(uintptr_t)place;
    *array = (uintptr_t)list->opt;
    *count = list->nb_opt;
    return true;
}

bool voc_free_specifier(uint64_t array, uint64_t i)
{
    SpecifierOpt *items = (SpecifierOpt *)(uintptr_t)array;
    av_freep(&items[i].specifier);
    return true;
}

bool voc_free_parsed(uint64_t array, uint64_t i)
{
    SpecifierOpt *items = (SpecifierOpt *)(uintptr_t)array;
    stream_specifier_uninit(&items[i].stream_spec);
    return true;
}

bool voc_free_string(uint64_t array, uint64_t i)
{
    SpecifierOpt *items = (SpecifierOpt *)(uintptr_t)array;
    av_freep(&items[i].u.str);
    return true;
}

bool voc_clear_list(uint64_t place)
{
    SpecifierOptList *list = (SpecifierOptList *)(uintptr_t)place;
    av_freep(&list->opt);
    list->nb_opt = 0;
    return true;
}

bool voc_free_at(uint64_t place)
{
    av_freep((void *)(uintptr_t)place);
    return true;
}

bool voc_stream_maps(uint64_t context, uint64_t *count)
{
    OptionsContext *o = (OptionsContext *)(uintptr_t)context;
    *count = o->nb_stream_maps;
    return true;
}

bool voc_free_map(uint64_t context, uint64_t index)
{
    OptionsContext *o = (OptionsContext *)(uintptr_t)context;
    av_freep(&o->stream_maps[index].linklabel);
    return true;
}

bool voc_free_maps(uint64_t context)
{
    OptionsContext *o = (OptionsContext *)(uintptr_t)context;
    av_freep(&o->stream_maps);
    return true;
}

bool voc_attachments(uint64_t context, uint64_t *count)
{
    OptionsContext *o = (OptionsContext *)(uintptr_t)context;
    *count = o->nb_attachments;
    return true;
}

bool voc_free_attachment(uint64_t context, uint64_t index)
{
    OptionsContext *o = (OptionsContext *)(uintptr_t)context;
    av_freep(&o->attachments[index]);
    return true;
}

bool voc_free_attachments(uint64_t context)
{
    OptionsContext *o = (OptionsContext *)(uintptr_t)context;
    av_freep(&o->attachments);
    return true;
}

bool voc_free_ids(uint64_t context)
{
    OptionsContext *o = (OptionsContext *)(uintptr_t)context;
    av_dict_free(&o->streamid);
    return true;
}
