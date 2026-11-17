/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Substitute the two driver constructors. Device name resolution, dictionary
 * parsing, registry operations and buffer ownership still run inside FFmpeg. */
#define av_hwdevice_ctx_create fixture_create
#define av_hwdevice_ctx_create_derived fixture_derive
#include HARDWARE_SOURCE
#undef av_hwdevice_ctx_create
#undef av_hwdevice_ctx_create_derived
#include "libavutil/avassert.h"

typedef struct MemoryDevice {
    AVHWDeviceContext public;
    uint8_t mask;
    AVBufferRef *parent;
} MemoryDevice;

static unsigned allocated, released;
static int trace;
int hardware_fixture_cli_main(int, char **);

static void release_memory_device(void *opaque, uint8_t *data)
{
    MemoryDevice *d = (MemoryDevice *)data;
    av_buffer_unref(&d->parent);
    av_free(d);
    released++;
}

static AVBufferRef *memory_device(enum AVHWDeviceType type, uint8_t mask, AVBufferRef *parent)
{
    MemoryDevice *d = av_mallocz(sizeof(*d));
    av_assert0(d);
    d->public.type = type;
    d->public.hwctx = d;
    d->mask = mask;
    d->parent = parent ? av_buffer_ref(parent) : NULL;
    allocated++;
    return av_buffer_create((uint8_t *)d, sizeof(*d), release_memory_device, NULL, 0);
}

static uint8_t transfer(AVBufferRef *device, uint8_t value)
{
    AVHWDeviceContext *ctx = (AVHWDeviceContext *)device->data;
    MemoryDevice *d = ctx->hwctx;
    return (d->parent ? transfer(d->parent, value) : value) ^ d->mask;
}

int fixture_create(AVBufferRef **out, enum AVHWDeviceType type, const char *device,
                   AVDictionary *options, int flags)
{
    const AVDictionaryEntry *mask = av_dict_get(options, "mask", NULL, 0);
    const AVDictionaryEntry *tag = av_dict_get(options, "tag", NULL, 0);
    av_assert0(!flags);
    if (trace)
        printf("create %s device=%s mask=%s tag=%s\n", av_hwdevice_get_type_name(type),
               device ? device : "(null)", mask ? mask->value : "(none)", tag ? tag->value : "(none)");
    *out = memory_device(type, mask ? atoi(mask->value) : 1, NULL);
    /* Exercise release of a partially initialized driver reference. */
    return device && !strcmp(device, "fail") ? AVERROR(EIO) : 0;
}

int fixture_derive(AVBufferRef **out, enum AVHWDeviceType type, AVBufferRef *src, int flags)
{
    av_assert0(!flags && src);
    if (trace)
        printf("derive %s from %s\n", av_hwdevice_get_type_name(type),
               av_hwdevice_get_type_name(((AVHWDeviceContext *)src->data)->type));
    *out = memory_device(type, 64, src);
    return 0;
}

int main(int argc, char **argv)
{
    HWDevice *first, *auto0, *derived, *other, *empty;
    AVBufferRef *held;
    if (argc > 1) return hardware_fixture_cli_main(argc, argv);
    trace = 1;
    av_assert0(!hw_device_for_filter());
    av_assert0(hw_device_init_from_string("cuda=first:memory0,mask=17,tag=blue", &first) == 0);
    av_assert0(hw_device_get_by_name("first") == first && hw_device_get_by_type(AV_HWDEVICE_TYPE_CUDA) == first);
    av_assert0(transfer(hw_device_for_filter(), 7) == (7 ^ 17));
    av_assert0(hw_device_init_from_string("cuda=first", NULL) == AVERROR(EINVAL));
    av_assert0(hw_device_init_from_string("cuda:memory1,mask=34", &auto0) == 0);
    av_assert0(!strcmp(auto0->name, "cuda0") && !hw_device_get_by_type(AV_HWDEVICE_TYPE_CUDA));
    av_assert0(transfer(hw_device_for_filter(), 7) == (7 ^ 34));
    filter_hw_device = first;
    av_assert0(hw_device_for_filter() == first->device_ref);
    filter_hw_device = NULL;
    av_assert0(hw_device_init_from_string("vulkan=child@first", &derived) == 0);
    av_assert0(transfer(hw_device_for_filter(), 7) == (7 ^ 17 ^ 64));
    held = av_buffer_ref(derived->device_ref);
    av_assert0(held && av_buffer_get_ref_count(first->device_ref) == 2);

    av_assert0(hw_device_init_from_string("cuda=cuda2,mask=3", NULL) == 0);
    av_assert0(hw_device_init_from_type(AV_HWDEVICE_TYPE_CUDA, NULL, &other) == 0);
    av_assert0(!strcmp(other->name, "cuda1"));
    av_assert0(hw_device_init_from_string("cuda=,mask=7", &empty) == 0);
    av_assert0(hw_device_get_by_name("") == empty && transfer(empty->device_ref, 0) == 7);
    av_assert0(hw_device_init_from_string("vaapi=direct:cardX", &other) == 0);
    av_assert0(!strcmp(other->name, "direct"));
    av_assert0(hw_device_init_from_string("vaapi=bare:", NULL) == 0);
    av_assert0(hw_device_init_from_string("vaapi=options:,mask=12", NULL) == 0);
    av_assert0(hw_device_init_from_string("vaapi=options2,tag=a\\,b,mask=12", NULL) == 0);
    av_assert0(hw_device_init_from_string("vaapi=bad@absent", NULL) == AVERROR(EINVAL));
    av_assert0(hw_device_init_from_string("vaapi=bad:dev,broken", NULL) == AVERROR(EINVAL));
    av_assert0(hw_device_init_from_string("not_a_device", NULL) == AVERROR(EINVAL));
    av_assert0(hw_device_init_from_string("cuda=bad:fail", NULL) == AVERROR(EIO));
    av_assert0(hw_device_init_from_type(AV_HWDEVICE_TYPE_VAAPI, "fail", NULL) == AVERROR(EIO));
    av_assert0(!hw_device_get_by_name("bad"));
    hw_device_free_all();
    av_assert0(!hw_device_get_by_type(AV_HWDEVICE_TYPE_CUDA) && !hw_device_for_filter());
    av_assert0(transfer(held, 7) == (7 ^ 17 ^ 64));
    av_buffer_unref(&held);
    av_assert0(allocated == released);
    printf("all %u devices released, including the retained derived chain\n", released);
    return 0;
}
