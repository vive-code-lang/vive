/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_probe_add_name(uint64_t io, uint8_t *field, size_t field_size, uint8_t *section, size_t section_size)
{
    AVDictionary **entries = (AVDictionary **)(uintptr_t)io;
    av_log(NULL, AV_LOG_VERBOSE, "Adding '%s' to the entries to show in section '%s'\n", field,
           section);
    av_dict_set(entries, (const char *)field, "", 0);
    return true;
}

bool ff_vive_probe_equal_name(uint64_t id, uint64_t unique, uint8_t *key, size_t size, uint64_t *yes)
{
    const char *name = unique ? sections[id].unique_name : sections[id].name;
    *yes = name && !strcmp((const char *)key, name);
    return true;
}

bool ff_vive_probe_match_log(uint64_t id, uint8_t *key, size_t size)
{
    const AVTextFormatSection *s = &sections[id];
    av_log(NULL, AV_LOG_DEBUG, "'%s' matches section with unique name '%s'\n", key,
           (char *)av_x_if_null(s->unique_name, s->name));
    return true;
}

bool ff_vive_probe_dictionary(uint64_t io, uint64_t *value)
{ *value = (uintptr_t)*(AVDictionary **)(uintptr_t)io; return true; }

bool ff_vive_probe_release_names(uint64_t io)
{ av_dict_free((AVDictionary **)(uintptr_t)io); return true; }
