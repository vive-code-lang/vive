/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_registry.h>
#include <codec_registry_rows.h>
#include "libavutil/avassert.h"
#define CREG_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CREG_PTR(T,p) ((T *)(uintptr_t)(p))
#define CREG_CALL(name, ...) av_assert0(vive_creg_##name(__VA_ARGS__))

bool ff_vive_creg_extent(uint64_t *base,uint64_t *stride,uint64_t *count)
{ *base=CREG_WORD(creg_records);*stride=sizeof(*creg_records);*count=CREG_COUNT;return true; }
bool ff_vive_creg_record(uint64_t position,uint64_t *id,uint64_t *address)
{ const AVCodecDescriptor *desc=&creg_records[position];*id=(uint32_t)desc->id;*address=CREG_WORD(desc);return true; }
bool ff_vive_creg_alias(uint64_t sorted,uint64_t *position,uint64_t *length)
{ *position=creg_names[sorted].row;*length=creg_names[sorted].length;return true; }
bool ff_vive_creg_compare(uint64_t obj,uint64_t len,uint64_t key,uint64_t bytes,uint64_t *ordering)
{
    const uint8_t *name=(const uint8_t *)CREG_PTR(const AVCodecDescriptor,obj)->name;
    return vive_creg_compare(name,len,CREG_PTR(const uint8_t,key),bytes,ordering);
}
bool ff_vive_creg_media(uint64_t obj,uint64_t *media)
{ *media=(uint64_t)(int64_t)CREG_PTR(const AVCodecDescriptor,obj)->type;return true; }

const AVCodecDescriptor *avcodec_descriptor_get(enum AVCodecID id)
{ uint64_t out;CREG_CALL(find,(uint32_t)id,&out);return CREG_PTR(const AVCodecDescriptor,out); }
const AVCodecDescriptor *avcodec_descriptor_next(const AVCodecDescriptor *previous)
{ uint64_t out;CREG_CALL(next,CREG_WORD(previous),&out);return CREG_PTR(const AVCodecDescriptor,out); }
const AVCodecDescriptor *avcodec_descriptor_get_by_name(const char *name)
{
    uint64_t out;
    const char *key=name ? name : "";
    CREG_CALL(named,CREG_WORD(key),strlen(key),&out);
    return CREG_PTR(const AVCodecDescriptor,out);
}
enum AVMediaType avcodec_get_type(enum AVCodecID id)
{ uint64_t out;CREG_CALL(type,(uint32_t)id,&out);return (enum AVMediaType)(int)out; }
