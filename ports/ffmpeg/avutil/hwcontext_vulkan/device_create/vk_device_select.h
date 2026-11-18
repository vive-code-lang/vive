/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFVkSelectionCall {
    AVHWDeviceContext *ctx;
    VulkanDeviceSelection *select;
    uint32_t count;
    VkPhysicalDevice *devices;
    VkPhysicalDeviceProperties2 *properties;
    VkPhysicalDeviceIDProperties *ids;
    VkPhysicalDeviceDriverProperties *drivers;
    VkPhysicalDeviceDrmPropertiesEXT *drm;
} FFVkSelectionCall;

#define SC VKDC_PTR(FFVkSelectionCall, s)
#define SP ((VulkanDevicePriv *)SC->ctx->hwctx)

bool ff_vkdcs_errors(uint64_t *nomem, uint64_t *nodev, uint64_t *invalid)
{
    *nomem = AVERROR(ENOMEM);
    *nodev = AVERROR(ENODEV);
    *invalid = AVERROR(EINVAL);
    return true;
}

bool ff_vkdcs_enumerate(uint64_t s, uint64_t devices, uint64_t *ret, uint64_t *count)
{
    *ret = SP->vkctx.vkfn.EnumeratePhysicalDevices(SP->p.inst, &SC->count, VKDC_PTR(VkPhysicalDevice, devices));
    *count = SC->count;
    return true;
}

bool ff_vkdcs_allocate(uint64_t s, uint64_t which, uint64_t n, uint64_t *result)
{
    switch (which) {
    case 0: *result = VKDC_WORD(SC->devices = av_malloc_array(n, sizeof(*SC->devices))); break;
    case 1: *result = VKDC_WORD(SC->properties = av_calloc(n, sizeof(*SC->properties))); break;
    case 2: *result = VKDC_WORD(SC->ids = av_calloc(n, sizeof(*SC->ids))); break;
    case 3: *result = VKDC_WORD(SC->drivers = av_calloc(n, sizeof(*SC->drivers))); break;
    case 4: *result = VKDC_WORD(SC->drm = av_calloc(n, sizeof(*SC->drm))); break;
    }
    return true;
}

bool ff_vkdcs_drm_enabled(uint64_t s, uint64_t *enabled)
{
    *enabled = !!(SP->vkctx.extensions & FF_VK_EXT_DEVICE_DRM);
    return true;
}

bool ff_vkdcs_with_drm(uint64_t s, uint64_t i)
{
    SC->drm[i].sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRM_PROPERTIES_EXT;
    SC->drivers[i].pNext = &SC->drm[i];
    return true;
}

bool ff_vkdcs_query(uint64_t s, uint64_t i)
{
    SC->drivers[i].sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES;
    SC->ids[i].sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ID_PROPERTIES;
    SC->ids[i].pNext = &SC->drivers[i];
    SC->properties[i].sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
    SC->properties[i].pNext = &SC->ids[i];
    SP->vkctx.vkfn.GetPhysicalDeviceProperties2(SC->devices[i], &SC->properties[i]);
    return true;
}

bool ff_vkdcs_criteria(uint64_t s, uint64_t *uuid, uint64_t *drm, uint64_t *name,
                       uint64_t *pci, uint64_t *vendor, uint64_t *index)
{
    const VulkanDeviceSelection *selection = SC->select;
    *uuid = selection->has_uuid;
    *drm = selection->has_drm;
    *name = VKDC_WORD(selection->name);
    *pci = selection->pci_device;
    *vendor = selection->vendor_id;
    *index = (uint32_t)selection->index;
    return true;
}

bool ff_vkdcs_uuid_equal(uint64_t s, uint64_t i, uint64_t *same)
{
    *same = !strncmp((const char *)SC->ids[i].deviceUUID, (const char *)SC->select->uuid, VK_UUID_SIZE);
    return true;
}

bool ff_vkdcs_drm_numbers(uint64_t s, uint64_t i, uint64_t *major, uint64_t *minor,
                          uint64_t *pmajor, uint64_t *pminor, uint64_t *rmajor, uint64_t *rminor)
{
    *major = SC->select->drm_major;
    *minor = SC->select->drm_minor;
    *pmajor = SC->drm[i].primaryMajor;
    *pminor = SC->drm[i].primaryMinor;
    *rmajor = SC->drm[i].renderMajor;
    *rminor = SC->drm[i].renderMinor;
    return true;
}

bool ff_vkdcs_name_contains(uint64_t s, uint64_t i, uint64_t *same)
{
    *same = !!strstr(SC->properties[i].properties.deviceName, SC->select->name);
    return true;
}

bool ff_vkdcs_ids(uint64_t s, uint64_t i, uint64_t *pci, uint64_t *vendor)
{
    *pci = SC->properties[i].properties.deviceID;
    *vendor = SC->properties[i].properties.vendorID;
    return true;
}

bool ff_vkdcs_apply(uint64_t s, uint64_t i)
{
    SP->p.phys_dev = SC->devices[i];
    SP->props = SC->properties[i];
    SP->props.pNext = NULL;
    SP->dprops = SC->drivers[i];
    SP->dprops.pNext = NULL;
    return true;
}

bool ff_vkdcs_type(uint64_t s, uint64_t i, uint64_t *type)
{
    *type = SC->properties[i].properties.deviceType;
    return true;
}

bool ff_vkdcs_device_line(uint64_t s, uint64_t selected, uint64_t i, uint64_t type)
{
    static const char *const types[] = { "unknown", "integrated", "discrete", "virtual", "software" };
    const VkPhysicalDeviceProperties *prop = &SC->properties[i].properties;
    av_log(SC->ctx, AV_LOG_VERBOSE,
           selected ? "Device %d selected: %s (%s) (0x%x)\n" : "    %d: %s (%s) (0x%x)\n",
           (int)i, prop->deviceName, types[type], prop->deviceID);
    return true;
}

bool ff_vkdcs_report(uint64_t s, uint64_t event, uint64_t detail)
{
    AVHWDeviceContext *ctx = SC->ctx;
    const VulkanDeviceSelection *sel = SC->select;
    switch (event) {
    case 0: av_log(ctx, AV_LOG_ERROR, "No devices found: %s!\n", ff_vk_ret2str((VkResult)detail)); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Failed enumerating devices: %s\n", ff_vk_ret2str((VkResult)detail)); break;
    case 2: av_log(ctx, AV_LOG_VERBOSE, "GPU listing:\n"); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Unable to find device by given UUID!\n"); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Unable to find device by given DRM node numbers %i:%i!\n", sel->drm_major, sel->drm_minor); break;
    case 6: av_log(ctx, AV_LOG_VERBOSE, "Requested device: %s\n", sel->name); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "Unable to find device \"%s\"!\n", sel->name); break;
    case 8: av_log(ctx, AV_LOG_VERBOSE, "Requested device: 0x%x\n", sel->pci_device); break;
    case 9: av_log(ctx, AV_LOG_ERROR, "Unable to find device with PCI ID 0x%x!\n", sel->pci_device); break;
    case 10: av_log(ctx, AV_LOG_VERBOSE, "Requested vendor: 0x%x\n", sel->vendor_id); break;
    case 11: av_log(ctx, AV_LOG_ERROR, "Unable to find device with Vendor ID 0x%x!\n", sel->vendor_id); break;
    case 12: av_log(ctx, AV_LOG_ERROR, "Unable to find device with index %i!\n", sel->index); break;
    }
    return true;
}

static int find_device(AVHWDeviceContext *ctx, VulkanDeviceSelection *select)
{
    FFVkSelectionCall call = { .ctx = ctx, .select = select };
    uint64_t result;
    av_assert0(vive_vkdcs_select(VKDC_WORD(&call), &result));
    return (int)result;
}

#undef SP
#undef SC
