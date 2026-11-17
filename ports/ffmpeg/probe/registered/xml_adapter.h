/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void ff_vive_xml_section(AVTextFormatContext *out, const void *data, bool open)
{
    XMLContext *xml=out->priv;
    const AVTextFormatSection *s=tf_get_section(out,out->level), *p=tf_get_parent_section(out,out->level);
    uint8_t scratch[512];
    uint64_t depth,within;
    if (!s) return;
    const char *kind=open && (s->flags & AV_TEXTFORMAT_SECTION_FLAG_HAS_TYPE) ? s->get_type(data) : NULL;
    av_assert0(vive_ffprobe_writer_xml_section((uintptr_t)out,scratch,sizeof(scratch),
        (const uint8_t *)s->name,strlen(s->name),(const uint8_t *)kind,kind ? strlen(kind) : 0,
        open,out->level,xml->indent_level,s->flags,p ? p->flags : 0,out->level && out->nb_item[out->level-1],
        xml->fully_qualified,xml->within_tag,&depth,&within));
    xml->indent_level=depth; xml->within_tag=within;
}
static void ff_vive_xml_field(AVTextFormatContext *out, const char *key, const char *value, int64_t number, int integer)
{
    XMLContext *xml=out->priv;
    const AVTextFormatSection *s=tf_get_section(out,out->level);
    uint8_t scratch[512];
    if (!s) return;
    av_assert0(vive_ffprobe_writer_xml_field((uintptr_t)out,scratch,sizeof(scratch),
        (const uint8_t *)s->element_name,s->element_name ? strlen(s->element_name) : 0,
        (const uint8_t *)key,strlen(key),(const uint8_t *)value,value ? strlen(value) : 0,
        integer,number,xml->indent_level,out->nb_item[out->level],!!(s->flags & AV_TEXTFORMAT_SECTION_FLAG_HAS_VARIABLE_FIELDS)));
}
