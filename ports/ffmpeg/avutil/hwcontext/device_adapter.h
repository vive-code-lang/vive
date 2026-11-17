/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avstring.h"
#include <hwdev_catalog.h>
#include "device_api.h"

#define HWD_PTR(word) ((void *)(uintptr_t)(word))
#define HWD_WORD(ptr) ((uint64_t)(uintptr_t)(ptr))

static FFHWDeviceContext *hwd_data(uint64_t owner)
{
    return (FFHWDeviceContext *)((AVBufferRef *)HWD_PTR(owner))->data;
}

static const char *hwd_class_name(void *opaque)
{
    return ((FFHWDeviceContext *)opaque)->hw_type->name;
}
static const AVClass hwd_class = {
    .class_name = "AVHWDeviceContext", .item_name = hwd_class_name,
    .category = AV_CLASS_CATEGORY_HWDEVICE, .version = LIBAVUTIL_VERSION_INT,
};

bool ff_hwd_backend_at(uint64_t index, uint64_t *entry, uint64_t *kind)
{
    const HWContextType *impl = hw_table[index];
    *entry = HWD_WORD(impl);
    *kind = impl ? impl->type : AV_HWDEVICE_TYPE_NONE;
    return true;
}

enum AVHWDeviceType av_hwdevice_find_type_by_name(const char *name)
{
    uint64_t kind;
    av_assert0(vive_hwreg_parse((const uint8_t *)name, av_strnlen(name, HWDEV_LONGEST_NAME + 1), (const uint8_t *)hwdev_labels,
                                sizeof(hwdev_labels), hwdev_names, sizeof(hwdev_names), &kind));
    return (enum AVHWDeviceType)kind;
}
const char *av_hwdevice_get_type_name(enum AVHWDeviceType kind)
{
    uint64_t offset;
    av_assert0(vive_hwreg_name((unsigned)kind, hwdev_names, sizeof(hwdev_names), &offset));
    return offset ? hwdev_labels + offset : NULL;
}
enum AVHWDeviceType av_hwdevice_iterate_types(enum AVHWDeviceType previous)
{
    uint64_t kind;
    av_assert0(vive_hwreg_next((unsigned)previous, &kind));
    return (enum AVHWDeviceType)kind;
}

static void hwd_destructor(void *opaque, uint8_t *data)
{
    av_assert0(vive_hwdev_destroy(HWD_WORD(data)));
}
bool ff_hwd_new(uint64_t *out) { *out = HWD_WORD(av_mallocz(sizeof(FFHWDeviceContext))); return true; }
bool ff_hwd_alloc_bytes(uint64_t size, uint64_t *out) { *out = HWD_WORD(av_mallocz(size)); return true; }
bool ff_hwd_private_size(uint64_t backend, uint64_t *out)
{
    *out = ((const HWContextType *)HWD_PTR(backend))->device_hwctx_size;
    return true;
}
bool ff_hwd_set_private(uint64_t ctx, uint64_t data)
{
    ((AVHWDeviceContext *)HWD_PTR(ctx))->hwctx = HWD_PTR(data);
    return true;
}
bool ff_hwd_wrap(uint64_t ctx, uint64_t *out)
{
    *out = HWD_WORD(av_buffer_create(HWD_PTR(ctx), sizeof(AVHWDeviceContext), hwd_destructor,
                                     NULL, AV_BUFFER_FLAG_READONLY));
    return true;
}
bool ff_hwd_identify(uint64_t c, uint64_t backend)
{
    FFHWDeviceContext *ctx = HWD_PTR(c);
    ctx->hw_type = HWD_PTR(backend);
    ctx->p.type = ctx->hw_type->type;
    ctx->p.av_class = &hwd_class;
    return true;
}
bool ff_hwd_uninit(uint64_t c)
{
    FFHWDeviceContext *ctx = HWD_PTR(c);
    if (ctx->hw_type->device_uninit) ctx->hw_type->device_uninit(&ctx->p);
    return true;
}
bool ff_hwd_user_free(uint64_t c)
{
    AVHWDeviceContext *ctx = HWD_PTR(c);
    if (ctx->free) ctx->free(ctx);
    return true;
}
bool ff_hwd_release_parent(uint64_t c)
{
    av_buffer_unref(&((FFHWDeviceContext *)HWD_PTR(c))->source_device);
    return true;
}
bool ff_hwd_free_storage(uint64_t c)
{
    AVHWDeviceContext *ctx = HWD_PTR(c);
    av_freep(&ctx->hwctx);
    av_free(ctx);
    return true;
}
bool ff_hwd_can_init(uint64_t ref, uint64_t *out) { *out = hwd_data(ref)->hw_type->device_init != NULL; return true; }
bool ff_hwd_init(uint64_t ref, uint64_t *out)
{
    FFHWDeviceContext *ctx = hwd_data(ref);
    *out = (int64_t)ctx->hw_type->device_init(&ctx->p);
    return true;
}
bool ff_hwd_create(uint64_t ref, uint64_t name, uint64_t options, uint64_t flags,
                   uint64_t unavailable, uint64_t *out)
{
    FFHWDeviceContext *ctx = hwd_data(ref);
    *out = ctx->hw_type->device_create ?
        (uint64_t)(int64_t)ctx->hw_type->device_create(&ctx->p, HWD_PTR(name), HWD_PTR(options), (int)flags) : unavailable;
    return true;
}
bool ff_hwd_derive(uint64_t dst, uint64_t src, uint64_t options, uint64_t flags,
                   uint64_t unavailable, uint64_t *out)
{
    FFHWDeviceContext *ctx = hwd_data(dst);
    *out = ctx->hw_type->device_derive ?
        (uint64_t)(int64_t)ctx->hw_type->device_derive(&ctx->p, &hwd_data(src)->p, HWD_PTR(options), (int)flags) : unavailable;
    return true;
}
bool ff_hwd_parent(uint64_t ref, uint64_t *kind, uint64_t *previous)
{
    FFHWDeviceContext *ctx = hwd_data(ref);
    *kind = ctx->p.type;
    *previous = HWD_WORD(ctx->source_device);
    return true;
}
bool ff_hwd_set_parent(uint64_t ref, uint64_t other)
{
    hwd_data(ref)->source_device = HWD_PTR(other);
    return true;
}
bool ff_hwd_retain(uint64_t ref, uint64_t *out) { *out = HWD_WORD(av_buffer_ref(HWD_PTR(ref))); return true; }
bool ff_hwd_release(uint64_t ref) { AVBufferRef *tmp = HWD_PTR(ref); av_buffer_unref(&tmp); return true; }
bool ff_hwd_publish(uint64_t slot, uint64_t ref)
{
    *(AVBufferRef **)HWD_PTR(slot) = HWD_PTR(ref);
    return true;
}
bool ff_hwd_config_size(uint64_t ref, uint64_t *out)
{
    *out = hwd_data(ref)->hw_type->device_hwconfig_size;
    return true;
}
bool ff_hwd_can_query(uint64_t ref, uint64_t *out)
{
    *out = hwd_data(ref)->hw_type->frames_get_constraints != NULL;
    return true;
}
bool ff_hwd_constraints_new(uint64_t *ptr) { *ptr = HWD_WORD(av_mallocz(sizeof(AVHWFramesConstraints))); return true; }
bool ff_hwd_set_limits(uint64_t ptr, uint64_t max)
{
    AVHWFramesConstraints *c = HWD_PTR(ptr);
    c->max_width = c->max_height = max;
    return true;
}
bool ff_hwd_query(uint64_t ref, uint64_t config, uint64_t ptr, uint64_t *out)
{
    FFHWDeviceContext *ctx = hwd_data(ref);
    *out = (int64_t)ctx->hw_type->frames_get_constraints(&ctx->p, HWD_PTR(config), HWD_PTR(ptr));
    return true;
}
bool ff_hwd_release_formats(uint64_t ptr, uint64_t hw)
{
    AVHWFramesConstraints *c = HWD_PTR(ptr);
    av_freep(hw ? &c->valid_hw_formats : &c->valid_sw_formats);
    return true;
}
bool ff_hwd_free(uint64_t ptr) { av_free(HWD_PTR(ptr)); return true; }
bool ff_hwd_load(uint64_t slot, uint64_t *ptr) { *ptr = HWD_WORD(*(AVHWFramesConstraints **)HWD_PTR(slot)); return true; }
bool ff_hwd_free_slot(uint64_t slot) { av_freep(HWD_PTR(slot)); return true; }

AVBufferRef *av_hwdevice_ctx_alloc(enum AVHWDeviceType type)
{
    uint64_t ref;
    av_assert0(vive_hwdev_alloc((unsigned)type, &ref)); return HWD_PTR(ref);
}
int av_hwdevice_ctx_init(AVBufferRef *ref)
{
    uint64_t status;
    av_assert0(vive_hwdev_initialize(HWD_WORD(ref), &status)); return (int)status;
}
int av_hwdevice_ctx_create(AVBufferRef **out, enum AVHWDeviceType type, const char *device,
                           AVDictionary *options, int flags)
{
    uint64_t status;
    av_assert0(vive_hwdev_create(HWD_WORD(out), (unsigned)type, HWD_WORD(device), HWD_WORD(options),
                                 (unsigned)flags, AVERROR(ENOMEM), AVERROR(ENOSYS), &status)); return (int)status;
}
int av_hwdevice_ctx_create_derived_opts(AVBufferRef **out, enum AVHWDeviceType type, AVBufferRef *src,
                                        AVDictionary *options, int flags)
{
    uint64_t status;
    av_assert0(vive_hwdev_derive(HWD_WORD(out), (unsigned)type, HWD_WORD(src), HWD_WORD(options),
                                 (unsigned)flags, AVERROR(ENOMEM), AVERROR(ENOSYS), &status)); return (int)status;
}
int av_hwdevice_ctx_create_derived(AVBufferRef **out, enum AVHWDeviceType type, AVBufferRef *src, int flags)
{
    return av_hwdevice_ctx_create_derived_opts(out, type, src, NULL, flags);
}
void *av_hwdevice_hwconfig_alloc(AVBufferRef *ref)
{
    uint64_t result;
    av_assert0(vive_hwdev_config(HWD_WORD(ref), &result)); return HWD_PTR(result);
}
AVHWFramesConstraints *av_hwdevice_get_hwframe_constraints(AVBufferRef *ref, const void *hwconfig)
{
    uint64_t result;
    av_assert0(vive_hwdev_constraints(HWD_WORD(ref), HWD_WORD(hwconfig), INT_MAX, &result)); return HWD_PTR(result);
}
void av_hwframe_constraints_free(AVHWFramesConstraints **values)
{
    av_assert0(vive_hwdev_clear(HWD_WORD(values)));
}
