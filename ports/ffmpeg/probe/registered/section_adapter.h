/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_ffprobe.h>

static uint8_t ffprobe_projection[FF_ARRAY_ELEMS(sections)];

bool ff_vive_probe_child(uint64_t node, uint64_t edge, uint64_t *child)
{
    *child = (int64_t)sections[node].children_ids[edge];
    return true;
}

bool ff_vive_probe_set_selection(uint64_t node, uint64_t all, uint64_t entries)
{
    EntrySelection *row = &selected_entries[node];
    row->show_all_entries = all;
    if (!all) av_dict_copy(&row->entries_to_show, (const AVDictionary *)(uintptr_t)entries, 0);
    return true;
}

bool ff_vive_probe_direct_selection(uint64_t node, uint64_t *enabled)
{
    const EntrySelection *row = &selected_entries[node];
    *enabled = row->show_all_entries || row->entries_to_show;
    return true;
}

bool ff_vive_probe_dictionary_has(uint64_t dict, uint64_t key, uint64_t *found)
{
    *found=av_dict_get((const AVDictionary *)(uintptr_t)dict, (const char *)(uintptr_t)key, NULL, 0) != NULL;
    return true;
}
