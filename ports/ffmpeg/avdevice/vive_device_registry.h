/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_device.h>

bool ff_vive_device_install(uint64_t inputs, uint64_t outputs)
{
    avpriv_register_devices((const FFOutputFormat *const *)(uintptr_t)outputs,
                            (const FFInputFormat *const *)(uintptr_t)inputs);
    return true;
}

bool ff_vive_device_entry(uint64_t output, uint64_t index, uint64_t *format, uint64_t *category)
{
    const AVClass *class = NULL;
    if (output) {
        const FFOutputFormat *device = outdev_list[index];
        *format = (uintptr_t)device;
        if (device)
            class = device->p.priv_class;
    } else {
        const FFInputFormat *device = indev_list[index];
        *format = (uintptr_t)device;
        if (device)
            class = device->p.priv_class;
    }
    *category = class ? class->category : AV_CLASS_CATEGORY_NA;
    return true;
}

av_cold void avdevice_register_all(void)
{
    vive_device_register((uintptr_t)indev_list, (uintptr_t)outdev_list);
}

static const void *device_next(const void *previous, int output, AVClassCategory category)
{
    uint64_t result;
    AVClassCategory generic = output ? AV_CLASS_CATEGORY_DEVICE_OUTPUT : AV_CLASS_CATEGORY_DEVICE_INPUT;
    return vive_device_next(output, (uintptr_t)previous, generic, category, &result) ? (void *)(uintptr_t)result : NULL;
}

av_cold const AVInputFormat *av_input_audio_device_next(const AVInputFormat *d)
{
    return device_next(d, 0, AV_CLASS_CATEGORY_DEVICE_AUDIO_INPUT);
}

av_cold const AVInputFormat *av_input_video_device_next(const AVInputFormat *d)
{
    return device_next(d, 0, AV_CLASS_CATEGORY_DEVICE_VIDEO_INPUT);
}

av_cold const AVOutputFormat *av_output_audio_device_next(const AVOutputFormat *d)
{
    return device_next(d, 1, AV_CLASS_CATEGORY_DEVICE_AUDIO_OUTPUT);
}

av_cold const AVOutputFormat *av_output_video_device_next(const AVOutputFormat *d)
{
    return device_next(d, 1, AV_CLASS_CATEGORY_DEVICE_VIDEO_OUTPUT);
}
