/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_side_data.h>
#include <frame_side_descriptors.h>

static inline AVFrameSideData *side_entry(uint64_t p) { return (AVFrameSideData *)(uintptr_t)p; }
static inline AVFrameSideData **side_table(uint64_t p) { return (AVFrameSideData **)(uintptr_t)p; }
static inline AVFrameSideData ***side_array(uint64_t p) { return (AVFrameSideData ***)(uintptr_t)p; }
static inline int *side_count(uint64_t p) { return (int *)(uintptr_t)p; }
static inline AVBufferRef *side_ref(uint64_t p) { return (AVBufferRef *)(uintptr_t)p; }

bool ff_vive_sd_array(uint64_t slots, uint64_t size, uint64_t *table, uint64_t *n)
{
    *table = (uintptr_t)*side_array(slots);
    *n = (uint64_t)(int64_t)*side_count(size);
    return true;
}
bool ff_vive_sd_count(uint64_t size, uint64_t *n) { *n=(uint64_t)(int64_t)*side_count(size); return true; }
bool ff_vive_sd_set_count(uint64_t size, uint64_t n) { *side_count(size)=(int)n; return true; }
bool ff_vive_sd_entry(uint64_t table, uint64_t i, uint64_t *p) { *p=(uintptr_t)side_table(table)[i]; return true; }
bool ff_vive_sd_slot(uint64_t table, uint64_t i, uint64_t *p) { *p=(uintptr_t)&side_table(table)[i]; return true; }
bool ff_vive_sd_store(uint64_t table, uint64_t i, uint64_t p) { side_table(table)[i]=side_entry(p); return true; }
bool ff_vive_sd_drop_table(uint64_t slots) { av_freep(side_array(slots)); return true; }
bool ff_vive_sd_dispose_slot(uint64_t slot) { av_freep(side_table(slot)); return true; }
bool ff_vive_sd_dispose_node(uint64_t p) { av_free(side_entry(p)); return true; }
bool ff_vive_sd_category(uint64_t p, uint64_t *kind) { *kind=(unsigned)side_entry(p)->type; return true; }
bool ff_vive_sd_properties(uint64_t kind, uint64_t *props)
{
    const AVSideDataDescriptor *d = av_frame_side_data_desc((enum AVFrameSideDataType)kind);
    *props = d ? d->props : 0;
    return true;
}
bool ff_vive_sd_reserve(uint64_t slots, uint64_t n)
{
    AVFrameSideData ***where = side_array(slots);
    AVFrameSideData **next = av_realloc_array(*where, n, sizeof(*next));
    if (!next) return false;
    *where = next;
    return true;
}
bool ff_vive_sd_new_entry(uint64_t kind, uint64_t ref, uint64_t data, uint64_t size, uint64_t *p)
{
    AVFrameSideData *e = av_mallocz(sizeof(*e));
    if (!e) return false;
    e->type = (enum AVFrameSideDataType)kind;
    e->buf = side_ref(ref);
    e->data = (uint8_t *)(uintptr_t)data;
    e->size = size;
    *p = (uintptr_t)e;
    return true;
}
bool ff_vive_sd_buffer_new(uint64_t n, uint64_t *ref) { *ref=(uintptr_t)av_buffer_alloc(n); return true; }
bool ff_vive_sd_buffer_clone(uint64_t ref, uint64_t *out)
{
    AVBufferRef *copy = av_buffer_ref(side_ref(ref));
    if (!copy) return false;
    *out = (uintptr_t)copy;
    return true;
}
bool ff_vive_sd_buffer_view(uint64_t ref, uint64_t *data, uint64_t *n)
{ *data=(uintptr_t)side_ref(ref)->data; *n=side_ref(ref)->size; return true; }
bool ff_vive_sd_drop_buffer(uint64_t ref) { AVBufferRef *r=side_ref(ref); av_buffer_unref(&r); return true; }
bool ff_vive_sd_drop_payload(uint64_t p) { av_buffer_unref(&side_entry(p)->buf); return true; }
bool ff_vive_sd_drop_metadata(uint64_t p) { av_dict_free(&side_entry(p)->metadata); return true; }
bool ff_vive_sd_set_payload(uint64_t p, uint64_t ref, uint64_t data, uint64_t n)
{
    AVFrameSideData *e = side_entry(p);
    e->buf = side_ref(ref); e->data = (uint8_t *)(uintptr_t)data; e->size = n;
    return true;
}
bool ff_vive_sd_buffer_input(uint64_t slot, uint64_t *ref)
{ *ref=(uintptr_t)*(AVBufferRef **)(uintptr_t)slot; return true; }
bool ff_vive_sd_take_input(uint64_t slot) { *(AVBufferRef **)(uintptr_t)slot=NULL; return true; }
bool ff_vive_sd_entry_payload(uint64_t p, uint64_t *ref, uint64_t *data, uint64_t *n)
{
    const AVFrameSideData *e=side_entry(p);
    *ref=(uintptr_t)e->buf; *data=(uintptr_t)e->data; *n=e->size;
    return true;
}
bool ff_vive_sd_copy_dictionary(uint64_t p, uint64_t *dict, uint64_t *status)
{
    AVDictionary *copy=NULL;
    *status=(uint64_t)(int64_t)av_dict_copy(&copy,side_entry(p)->metadata,0);
    *dict=(uintptr_t)copy;
    return true;
}
bool ff_vive_sd_drop_dictionary(uint64_t dict)
{ AVDictionary *d=(AVDictionary *)(uintptr_t)dict; av_dict_free(&d); return true; }
bool ff_vive_sd_publish_metadata(uint64_t d, uint64_t s, uint64_t dict)
{
    AVFrameSideData *dst=side_entry(d), *src=side_entry(s);
    dst->metadata=(AVDictionary *)(uintptr_t)dict; dst->data=src->data; dst->size=src->size;
    return true;
}
bool ff_vive_sd_replace_buffer(uint64_t d, uint64_t s, uint64_t *status)
{ *status=(uint64_t)(int64_t)av_buffer_replace(&side_entry(d)->buf,side_entry(s)->buf); return true; }
bool ff_vive_sd_copy_metadata(uint64_t d, uint64_t s, uint64_t *status)
{ *status=(uint64_t)(int64_t)av_dict_copy(&side_entry(d)->metadata,side_entry(s)->metadata,0); return true; }
bool ff_vive_sd_error(uint64_t kind, uint64_t *status)
{
    static const int errors[]={AVERROR(ENOMEM), AVERROR(EINVAL), AVERROR(EEXIST)};
    *status=(uint64_t)(int64_t)errors[kind];
    return true;
}

const AVSideDataDescriptor *av_frame_side_data_desc(enum AVFrameSideDataType type)
{
    uint64_t index;
    return vive_sd_index((unsigned)type, FF_ARRAY_ELEMS(vive_side_descriptors), &index) &&
           vive_side_descriptors[index].name ? &vive_side_descriptors[index] : NULL;
}
const char *av_frame_side_data_name(enum AVFrameSideDataType type)
{
    const AVSideDataDescriptor *d=av_frame_side_data_desc(type);
    return d ? d->name : NULL;
}
const AVFrameSideData *av_frame_side_data_get_c(const AVFrameSideData *const *sd,int count,enum AVFrameSideDataType type)
{
    uint64_t p;
    av_assert0(vive_sd_find((uintptr_t)sd,(uint64_t)(int64_t)count,(unsigned)type,&p));
    return side_entry(p);
}
void av_frame_side_data_remove(AVFrameSideData ***sd,int *n,enum AVFrameSideDataType type)
{
    uint64_t ignored;
    av_assert0(vive_sd_remove((uintptr_t)sd,(uintptr_t)n,0,(unsigned)type,&ignored));
}
void av_frame_side_data_remove_by_props(AVFrameSideData ***sd,int *n,int props)
{
    uint64_t ignored;
    av_assert0(vive_sd_remove((uintptr_t)sd,(uintptr_t)n,1,(unsigned)props,&ignored));
}
void av_frame_side_data_free(AVFrameSideData ***sd,int *n)
{
    uint64_t ignored;
    av_assert0(vive_sd_free((uintptr_t)sd,(uintptr_t)n,&ignored));
}
AVFrameSideData *ff_frame_side_data_add_from_buf(AVFrameSideData ***sd,int *n,enum AVFrameSideDataType type,AVBufferRef *buf)
{
    uint64_t item;
    av_assert0(vive_sd_append((uintptr_t)sd,(uintptr_t)n,(unsigned)type,(uintptr_t)buf,&item));
    return side_entry(item);
}
AVFrameSideData *av_frame_side_data_new(AVFrameSideData ***sd,int *n,enum AVFrameSideDataType type,size_t length,unsigned flags)
{
    uint64_t item;
    av_assert0(vive_sd_new((uintptr_t)sd,(uintptr_t)n,(unsigned)type,length,flags,&item));
    return side_entry(item);
}
AVFrameSideData *av_frame_side_data_add(AVFrameSideData ***sd,int *n,enum AVFrameSideDataType type,AVBufferRef **ref,unsigned flags)
{
    uint64_t item;
    av_assert0(vive_sd_add((uintptr_t)sd,(uintptr_t)n,(unsigned)type,(uintptr_t)ref,flags,&item));
    return side_entry(item);
}
int av_frame_side_data_clone(AVFrameSideData ***sd,int *n,const AVFrameSideData *src,unsigned flags)
{
    uint64_t status;
    av_assert0(vive_sd_clone((uintptr_t)sd,(uintptr_t)n,(uintptr_t)src,flags,&status));
    return (int)(int64_t)status;
}
