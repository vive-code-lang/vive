/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg device, string and dictionary operations. */

bool vhw_copy_field(uint64_t ctx, uint64_t field, uint64_t start, uint64_t n, uint64_t *address)
{
    VHWParse *c = (VHWParse *)(uintptr_t)ctx;
    char **out = field == 0 ? &c->type_name : field == 1 ? &c->name : &c->device;
    *out = av_strndup(c->arg + start, n);
    *address = (uintptr_t)*out;
    return true;
}

bool vhw_lookup_type(uint64_t name, uint64_t *type)
{
    *type = av_hwdevice_find_type_by_name((const char *)(uintptr_t)name);
    return true;
}

bool vhw_default_name(uint64_t type, uint64_t *name)
{
    *name = (uintptr_t)hw_device_default_name(type);
    return true;
}

bool vhw_remember_name(uint64_t ctx, uint64_t name)
{
    ((VHWParse *)(uintptr_t)ctx)->name = (char *)(uintptr_t)name;
    return true;
}

bool vhw_suffix(uint64_t ctx, uint64_t pos, uint64_t *address)
{
    *address = (uintptr_t)(((VHWParse *)(uintptr_t)ctx)->arg + pos);
    return true;
}

bool vhw_parse_options(uint64_t ctx, uint64_t pos, uint64_t *code)
{
    VHWParse *c = (VHWParse *)(uintptr_t)ctx;
    *code = av_dict_parse_string(&c->options, c->arg + pos, "=", ",", 0);
    return true;
}

bool vhw_create(uint64_t ctx, uint64_t type, uint64_t device, uint64_t *code)
{
    VHWParse *c = (VHWParse *)(uintptr_t)ctx;
    *code = av_hwdevice_ctx_create(&c->ref, type, (const char *)(uintptr_t)device, c->options, 0);
    return true;
}

bool vhw_derive(uint64_t ctx, uint64_t type, uint64_t src, uint64_t *code)
{
    VHWParse *c = (VHWParse *)(uintptr_t)ctx;
    *code = av_hwdevice_ctx_create_derived(&c->ref, type, ((HWDevice *)(uintptr_t)src)->device_ref, 0);
    return true;
}

bool vhw_append(uint64_t *dev)
{
    *dev = (uintptr_t)hw_device_add();
    return true;
}

bool vhw_store_device(uint64_t ctx, uint64_t type, uint64_t dev, uint64_t target)
{
    VHWParse *c = (VHWParse *)(uintptr_t)ctx;
    HWDevice *d = (HWDevice *)(uintptr_t)dev;
    d->name = c->name;
    d->type = type;
    d->device_ref = c->ref;
    if (target) *(HWDevice **)(uintptr_t)target = d;
    c->name = NULL;
    return true;
}

bool vhw_error(uint64_t ctx, uint64_t reason, uint64_t code)
{
    static const char *const messages[] = {
        NULL, "unknown device type", "named device already exists", "invalid source device name",
        "failed to parse options", "parse error"
    };
    if (reason)
        av_log(NULL, AV_LOG_ERROR, "Invalid device specification \"%s\": %s\n", ((VHWParse *)(uintptr_t)ctx)->arg, messages[reason]);
    else
        av_log(NULL, AV_LOG_ERROR, "Device creation failed: %d.\n", (int)code);
    return true;
}

bool vhw_unref(uint64_t ctx)
{
    av_buffer_unref(&((VHWParse *)(uintptr_t)ctx)->ref);
    return true;
}

bool vhw_free_inputs(uint64_t ctx)
{
    VHWParse *c = (VHWParse *)(uintptr_t)ctx;
    av_freep(&c->type_name);
    av_freep(&c->name);
    av_freep(&c->device);
    av_dict_free(&c->options);
    return true;
}
