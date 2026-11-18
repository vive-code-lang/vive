/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVUTIL_OPTION_VALUE_H
#define VIVE_FFMPEG_AVUTIL_OPTION_VALUE_H
/* Both text and dictionary callers have already resolved the destination. */
static int opt_set_resolved(void *obj, void *target, const AVOption *o, const char *value, void *field)
{
#if CONFIG_LIBVIVE_OPT_PARSE_VALUES
    return ff_media_parse_text(obj, target, o, value, field, FF_MEDIA_RESOLVED);
#else
    return ((o->type & AV_OPT_TYPE_FLAG_ARRAY) ? opt_set_array : opt_set_elem)(obj, target, o, value, field);
#endif
}
#endif
