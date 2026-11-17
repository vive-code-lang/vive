/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

bool voc_device_heading(uint64_t mode)
{
    printf("%s\n", mode ? "Supported hardware device types:" : "Hardware acceleration methods:");
    return true;
}

bool voc_next_type(uint64_t type, uint64_t *next)
{
    *next = av_hwdevice_iterate_types((enum AVHWDeviceType)type);
    return true;
}

bool voc_print_type(uint64_t type)
{
    printf("%s\n", av_hwdevice_get_type_name((enum AVHWDeviceType)type));
    return true;
}

bool voc_device_blank(void)
{
    printf("\n");
    return true;
}

bool voc_is_list(uint64_t arg, uint64_t *yes)
{
    *yes = !strcmp((const char *)(uintptr_t)arg, "list");
    return true;
}

bool voc_create_device(uint64_t arg, uint64_t *code)
{
    *code = hw_device_init_from_string((const char *)(uintptr_t)arg, NULL);
    return true;
}

bool voc_legacy_arg(uint64_t family, uint64_t arg, uint64_t *text)
{
    const char *prefix = family == 1 ? "vaapi:" : "qsv=__qsv_device:hw_any,child_device=";
    *text = (uintptr_t)av_asprintf("%s%s", prefix, (const char *)(uintptr_t)arg);
    return true;
}

bool voc_free_arg(uint64_t text)
{
    av_free((void *)(uintptr_t)text);
    return true;
}

bool voc_current_filter(uint64_t *device)
{
    *device = (uintptr_t)filter_hw_device;
    return true;
}

bool voc_select_filter(uint64_t name, uint64_t *device)
{
    filter_hw_device = hw_device_get_by_name((const char *)(uintptr_t)name);
    *device = (uintptr_t)filter_hw_device;
    return true;
}

bool voc_filter_error(uint64_t existing, uint64_t name)
{
    if (existing)
        av_log(NULL, AV_LOG_ERROR, "Only one filter device can be used.\n");
    else
        av_log(NULL, AV_LOG_ERROR, "Invalid filter device %s.\n", (const char *)(uintptr_t)name);
    return true;
}
