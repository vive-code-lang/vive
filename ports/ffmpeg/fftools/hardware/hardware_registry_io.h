/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg device, string and dictionary operations. */

bool vhw_count(uint64_t *n)
{
    *n = nb_hw_devices;
    return true;
}

bool vhw_entry(uint64_t i, uint64_t *dev, uint64_t *type)
{
    HWDevice *d = hw_devices[i];
    *dev = (uintptr_t)d;
    *type = d->type;
    return true;
}

bool vhw_same_name(uint64_t dev, uint64_t name, uint64_t *matches)
{
    *matches = !strcmp(((HWDevice *)(uintptr_t)dev)->name, (const char *)(uintptr_t)name);
    return true;
}

bool vhw_grow(uint64_t *code)
{
    *code = av_reallocp_array(&hw_devices, nb_hw_devices + 1, sizeof(*hw_devices));
    return true;
}

bool vhw_clear_count(void)
{
    nb_hw_devices = 0;
    return true;
}

bool vhw_new_entry(uint64_t *dev)
{
    hw_devices[nb_hw_devices] = av_mallocz(sizeof(HWDevice));
    *dev = (uintptr_t)hw_devices[nb_hw_devices];
    return true;
}

bool vhw_retain_entry(void)
{
    nb_hw_devices++;
    return true;
}

bool vhw_name_storage(uint64_t type, uint64_t *name, uint64_t *digits)
{
    *digits = strlen(av_hwdevice_get_type_name(type));
    *name = (uintptr_t)av_malloc(*digits + 4);
    return true;
}

bool vhw_format_name(uint64_t type, uint64_t name, uint64_t digits, uint64_t index)
{
    snprintf((char *)(uintptr_t)name, digits + 4, "%s%d", av_hwdevice_get_type_name(type), (int)index);
    return true;
}

bool vhw_by_name(uint64_t name, uint64_t *dev)
{
    *dev = (uintptr_t)hw_device_get_by_name((const char *)(uintptr_t)name);
    return true;
}

bool vhw_release_name(uint64_t name)
{
    av_free((void *)(uintptr_t)name);
    return true;
}

bool vhw_explicit_filter(uint64_t *dev)
{
    *dev = (uintptr_t)filter_hw_device;
    return true;
}

bool vhw_device_ref(uint64_t dev, uint64_t *ref)
{
    *ref = (uintptr_t)((HWDevice *)(uintptr_t)dev)->device_ref;
    return true;
}

bool vhw_warn_filter(uint64_t n, uint64_t dev)
{
    HWDevice *d = (HWDevice *)(uintptr_t)dev;
    av_log(NULL, AV_LOG_WARNING, "There are %d hardware devices. device %s of type %s is picked for filters by default. "
           "Set hardware device explicitly with the filter_hw_device option if device %s is not usable for filters.\n",
           (int)n, d->name, av_hwdevice_get_type_name(d->type), d->name);
    return true;
}

bool vhw_free_entry(uint64_t i)
{
    av_freep(&hw_devices[i]->name);
    av_buffer_unref(&hw_devices[i]->device_ref);
    av_freep(&hw_devices[i]);
    return true;
}

bool vhw_free_table(void)
{
    av_freep(&hw_devices);
    return true;
}
