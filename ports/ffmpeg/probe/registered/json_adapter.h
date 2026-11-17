/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void ff_vive_json_section(AVTextFormatContext *out, bool open)
{
    JSONContext *json=out->priv;
    const AVTextFormatSection *s=tf_get_section(out,out->level), *p=tf_get_parent_section(out,out->level);
    uint8_t scratch[512];
    uint64_t depth, counted;
    if (!s) return;
    av_assert0(vive_ffprobe_writer_json_section((uintptr_t)out,scratch,sizeof(scratch),
        (const uint8_t *)s->name,strlen(s->name),open,out->level,json->indent_level,s->flags,p ? p->flags : 0,
        out->level && out->nb_item[out->level-1],json->compact,&depth,&counted));
    json->indent_level=depth;
    out->nb_item[out->level]+=counted;
}
static void ff_vive_json_field(AVTextFormatContext *out, const char *key, const char *value, int64_t number)
{
    JSONContext *json=out->priv;
    const AVTextFormatSection *s=tf_get_section(out,out->level), *p=tf_get_parent_section(out,out->level);
    uint8_t scratch[512];
    if (!s) return;
    av_assert0(vive_ffprobe_writer_json_field((uintptr_t)out,scratch,sizeof(scratch),
        (const uint8_t *)key,strlen(key),(const uint8_t *)value,value ? strlen(value) : 0,
        !value,number,json->indent_level,out->nb_item[out->level],p ? p->flags : 0,json->compact));
}
