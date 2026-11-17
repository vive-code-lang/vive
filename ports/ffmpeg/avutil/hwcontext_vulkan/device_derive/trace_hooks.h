/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct DeriveTrace {
    char events[24];
    unsigned length;
    int flag, attr_status, attr_supported;
    unsigned attr_value;
    const char *vendor;
    int stat_fails, device_fails, pci, uuid_fails, create_status;
    uint32_t major, minor, pci_id;
    AVHWDeviceContext *dst;
    AVDictionary *opts;
    VulkanDeviceSelection selection;
    int disable, created;
} DeriveTrace;

static DeriveTrace tr;
static void event(char e)
{
    tr.events[tr.length++] = e;
    tr.events[tr.length] = 0;
}
static int trace_create(AVHWDeviceContext *dst, VulkanDeviceSelection *sel,
                        int disable, AVDictionary *opts, int flags)
{
    event('C');
    if (opts != tr.opts || flags != tr.flag || dst != tr.dst) abort();
    tr.selection = *sel;
    tr.disable = disable;
    tr.created++;
    return tr.create_status;
}
#define vulkan_device_create_internal trace_create

#if CONFIG_VAAPI
#if VA_CHECK_VERSION(1, 15, 0)
static VAStatus trace_attrs(VADisplay display, VADisplayAttribute *attr, int count)
{
    event('A');
    if ((uintptr_t)display != 77 || count != 1 || attr->type != VADisplayPCIID) abort();
    attr->value = tr.attr_value;
    attr->flags = tr.attr_supported ? VA_DISPLAY_ATTRIB_GETTABLE : VA_DISPLAY_ATTRIB_NOT_SUPPORTED;
    return tr.attr_status;
}
#define vaGetDisplayAttributes trace_attrs
#endif
static const char *trace_vendor(VADisplay display)
{
    event('V');
    if ((uintptr_t)display != 77) abort();
    return tr.vendor;
}
#define vaQueryVendorString trace_vendor
#endif

#if CONFIG_LIBDRM
static int trace_stat(int fd, struct stat *st)
{
    event('S');
    if (fd != 78) abort();
    if (tr.stat_fails) { errno = EBADF; return -1; }
    st->st_dev = makedev(tr.major, tr.minor);
    st->st_rdev = makedev(1, 1);
    return 0;
}
static int trace_drm(int fd, drmDevicePtr *out)
{
    static drmDevice device;
    static drmPciDeviceInfo pci;
    event('G');
    if (fd != 78) abort();
    if (tr.device_fails) { errno = ENODEV; return -1; }
    device.bustype = tr.pci ? DRM_BUS_PCI : DRM_BUS_PLATFORM;
    pci.device_id = tr.pci_id;
    device.deviceinfo.pci = tr.pci ? &pci : NULL;
    *out = &device;
    return 0;
}
static void trace_free(drmDevicePtr *device)
{
    event('F');
    if (!*device) abort();
    *device = NULL;
}
#define fstat trace_stat
#define drmGetDevice trace_drm
#define drmFreeDevice trace_free
#endif

#if CONFIG_CUDA
static CUresult CUDAAPI trace_uuid(CUuuid *uuid, CUdevice dev)
{
    event('U');
    if (dev != 79) abort();
    if (tr.uuid_fails) return CUDA_ERROR_UNKNOWN;
    for (unsigned i = 0; i < sizeof(*uuid); i++) ((uint8_t *)uuid)[i] = 19*i;
    return CUDA_SUCCESS;
}
static CUresult CUDAAPI trace_name(CUresult e, const char **s)
{
    event('N');
    *s = "CUDA_ERROR_UNKNOWN";
    return CUDA_SUCCESS;
}
static CUresult CUDAAPI trace_description(CUresult e, const char **s)
{
    event('E');
    *s = "trace error";
    return CUDA_SUCCESS;
}
#endif
