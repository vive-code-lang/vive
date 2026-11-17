/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_device.h>

typedef struct DeviceListing {
    AVFormatContext *format;
    const AVInputFormat *input;
    const AVOutputFormat *output;
    const char *name;
    AVDictionary *options;
    AVDictionary *copy;
    AVDeviceInfoList **result;
} DeviceListing;

bool ff_vive_device_messages(uint64_t ref, uint64_t *device, uint64_t *application)
{
    AVFormatContext *s = (void *)(uintptr_t)ref;
    *device = s->oformat && ffofmt(s->oformat)->control_message;
    *application = s->control_message_cb != NULL;
    return true;
}

bool ff_vive_device_deliver(uint64_t ref, uint64_t to_device, uint64_t type, uint64_t data, uint64_t size, uint64_t *code)
{
    AVFormatContext *s = (void *)(uintptr_t)ref;
    *code = to_device ? ffofmt(s->oformat)->control_message(s, type, (void *)(uintptr_t)data, size)
                      : s->control_message_cb(s, type, (void *)(uintptr_t)data, size);
    return true;
}

static int device_message(AVFormatContext *s, int out, int type, void *data, size_t size)
{
    uint64_t code;
    return vive_device_message((uintptr_t)s, out, type, (uintptr_t)data, size, AVERROR(ENOSYS), &code)
        ? (int)(int64_t)code : AVERROR_BUG;
}

int avdevice_app_to_dev_control_message(AVFormatContext *s, enum AVAppToDevMessageType type, void *data, size_t size)
{
    return device_message(s, 1, type, data, size);
}

int avdevice_dev_to_app_control_message(AVFormatContext *s, enum AVDevToAppMessageType type, void *data, size_t size)
{
    return device_message(s, 0, type, data, size);
}

bool ff_vive_device_listers(uint64_t ref, uint64_t *input, uint64_t *output, uint64_t *in_fn, uint64_t *out_fn)
{
    AVFormatContext *s = (void *)(uintptr_t)ref;
    *input = s->iformat != NULL;
    *output = s->oformat != NULL;
    *in_fn = s->iformat && ffifmt(s->iformat)->get_device_list;
    *out_fn = s->oformat && ffofmt(s->oformat)->get_device_list;
    return true;
}

bool ff_vive_device_allocate_list(uint64_t slot, uint64_t *list)
{
    AVDeviceInfoList **entry = (void *)(uintptr_t)slot;
    *entry = av_mallocz(sizeof(**entry));
    if (*entry)
        (*entry)->default_device = -1;
    *list = (uintptr_t)*entry;
    return true;
}

bool ff_vive_device_clear_slot(uint64_t slot)
{
    *(AVDeviceInfoList **)(uintptr_t)slot = NULL;
    return true;
}

bool ff_vive_device_enumerate(uint64_t ref, uint64_t list, uint64_t output, uint64_t *code)
{
    AVFormatContext *s = (void *)(uintptr_t)ref;
    AVDeviceInfoList *dst = (void *)(uintptr_t)list;
    *code = output ? ffofmt(s->oformat)->get_device_list(s, dst) : ffifmt(s->iformat)->get_device_list(s, dst);
    return true;
}

bool ff_vive_device_get_list(uint64_t ref, uint64_t *list)
{
    *list = (uintptr_t)*(AVDeviceInfoList **)(uintptr_t)ref;
    return true;
}

bool ff_vive_device_count(uint64_t ref, uint64_t *count)
{
    *count = ((AVDeviceInfoList *)(uintptr_t)ref)->nb_devices;
    return true;
}

bool ff_vive_device_drop_entry(uint64_t ref, uint64_t index)
{
    AVDeviceInfo *dev = ((AVDeviceInfoList *)(uintptr_t)ref)->devices[index];
    if (dev) {
        av_freep(&dev->device_name);
        av_freep(&dev->device_description);
        av_freep(&dev->media_types);
        av_free(dev);
    }
    return true;
}

bool ff_vive_device_drop_list(uint64_t ref)
{
    AVDeviceInfoList **slot = (void *)(uintptr_t)ref;
    av_freep(&(*slot)->devices);
    av_freep(slot);
    return true;
}

int avdevice_list_devices(AVFormatContext *s, AVDeviceInfoList **list)
{
    uint64_t status;
    av_assert0(s && list && (s->iformat || s->oformat));
    return vive_device_list((uintptr_t)s, (uintptr_t)list, AVERROR(ENOSYS), AVERROR(ENOMEM), &status)
        ? (int)(int64_t)status : AVERROR_BUG;
}

void avdevice_free_list_devices(AVDeviceInfoList **list)
{
    av_assert0(list);
    vive_device_free_list((uintptr_t)list);
}

bool ff_vive_device_make_context(uint64_t ref, uint64_t output, uint64_t *code)
{
    DeviceListing *job = (void *)(uintptr_t)ref;
    *code = output ? avformat_alloc_output_context2(&job->format, job->output, job->name, NULL)
                   : ff_alloc_input_device_context(&job->format, job->input, job->name);
    return true;
}

bool ff_vive_device_copy_options(uint64_t ref)
{
    DeviceListing *job = (void *)(uintptr_t)ref;
    av_dict_copy(&job->copy, job->options, 0);
    return true;
}

bool ff_vive_device_apply_options(uint64_t ref, uint64_t *code)
{
    DeviceListing *job = (void *)(uintptr_t)ref;
    *code = av_opt_set_dict2(job->format, &job->copy, AV_OPT_SEARCH_CHILDREN);
    return true;
}

bool ff_vive_device_list_context(uint64_t ref, uint64_t *code)
{
    DeviceListing *job = (void *)(uintptr_t)ref;
    *code = avdevice_list_devices(job->format, job->result);
    return true;
}

bool ff_vive_device_drop_options(uint64_t ref)
{
    DeviceListing *job = (void *)(uintptr_t)ref;
    av_dict_free(&job->copy);
    return true;
}

bool ff_vive_device_drop_context(uint64_t ref)
{
    DeviceListing *job = (void *)(uintptr_t)ref;
    avformat_free_context(job->format);
    return true;
}

static int device_listing(DeviceListing *job, int output)
{
    uint64_t status;
    return vive_device_list_context((uintptr_t)job, output, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

int avdevice_list_input_sources(const AVInputFormat *device, const char *name, AVDictionary *opts,
                                AVDeviceInfoList **list)
{
    DeviceListing job = { .input = device, .name = name, .options = opts, .result = list };
    return device_listing(&job, 0);
}

int avdevice_list_output_sinks(const AVOutputFormat *device, const char *name, AVDictionary *opts,
                               AVDeviceInfoList **list)
{
    DeviceListing job = { .output = device, .name = name, .options = opts, .result = list };
    return device_listing(&job, 1);
}
