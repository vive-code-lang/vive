/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "trace_provider.c"

static int cases, mismatches;

static void run(const char *label, enum AVHWDeviceType type, void *hwctx, const char *calls,
                int expected_status, unsigned pci, unsigned vendor, int drm, int uuid)
{
    AVHWDeviceContext src = { .type = type, .hwctx = hwctx };
    AVHWDeviceContext dst = { 0 };
    AVDictionary *opts = NULL;
    tr.events[0] = 0;
    tr.length = tr.created = 0;
    tr.disable = -1;
    memset(&tr.selection, 0, sizeof(tr.selection));
    av_dict_set(&opts, "derive-test", label, 0);
    tr.flag = 0x0a532000 | cases;
    tr.opts = opts;
    tr.dst = &dst;
    int status = ff_hwcontext_type_vulkan.device_derive(&dst, &src, opts, tr.flag);
    int expected_create = !!strchr(calls, 'C');
    int valid = !strcmp(tr.events, calls) && status == expected_status && tr.created == expected_create;
    if (expected_create) {
        valid &= tr.selection.pci_device == pci && tr.selection.vendor_id == vendor;
        valid &= tr.selection.has_drm == drm && tr.selection.has_uuid == uuid && tr.disable == uuid;
        valid &= tr.selection.drm_major == (drm ? tr.major : 0) && tr.selection.drm_minor == (drm ? tr.minor : 0);
        valid &= !tr.selection.name && !tr.selection.index;
        for (unsigned i=0; i<sizeof(tr.selection.uuid); i++)
            valid &= tr.selection.uuid[i] == (uuid ? (uint8_t)(19*i) : 0);
    }
    printf("%02d %s [%s] status=%d pci=%04x vendor=%04x node=%u:%u uuid=%d disable=%d\n",
           cases, label, tr.events, status, tr.selection.pci_device, tr.selection.vendor_id,
           tr.selection.drm_major, tr.selection.drm_minor, tr.selection.has_uuid, tr.disable);
    if (!valid) {
        fprintf(stderr, "%s expected [%s] status=%d pci=%x vendor=%x drm=%d uuid=%d\n", label, calls, expected_status, pci, vendor, drm, uuid);
        mismatches++;
    }
    cases++;
    av_dict_free(&opts);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    run("other", AV_HWDEVICE_TYPE_VDPAU, NULL, "", AVERROR(ENOSYS), 0,0,0,0);
#if CONFIG_VAAPI
    AVVAAPIDeviceContext va = { .display = (VADisplay)(uintptr_t)77 };
    for (int attr=0; attr<4; attr++) {
        static const char *vendors[] = { NULL, "", "vendor", "amd", "AMAD", "AAMD", "AMDx", "fooAMDbar", "AM" };
        tr.attr_status = attr == 0 ? VA_STATUS_ERROR_OPERATION_FAILED : VA_STATUS_SUCCESS;
        tr.attr_supported = attr != 1;
        tr.attr_value = attr == 2 ? 0xaabb0000U : 0xaabb0abcU;
        for (unsigned i=0; i<sizeof(vendors)/sizeof(vendors[0]); i++) {
            tr.vendor = vendors[i]; tr.create_status = i & 1 ? -765 : 7;
            char calls[4] = "";
            unsigned pci = 0, vendor = 0;
#if VA_CHECK_VERSION(1, 15, 0)
            strcat(calls, "A");
            if (attr == 3) pci = 0xabc;
#endif
            if (!pci) {
                strcat(calls, "V");
                if (i >= 5 && i <= 7) vendor = 0x1002;
            }
            if (pci || tr.vendor) strcat(calls, "C");
            run("va", AV_HWDEVICE_TYPE_VAAPI, &va, calls, pci || tr.vendor ? tr.create_status : AVERROR_EXTERNAL, pci,vendor,0,0);
        }
    }
#else
    run("va-disabled", AV_HWDEVICE_TYPE_VAAPI, NULL, "", AVERROR(ENOSYS), 0,0,0,0);
#endif
#if CONFIG_LIBDRM
    AVDRMDeviceContext drm = { .fd = 78 };
    tr.major = 259; tr.minor = 0x12345; tr.pci_id = 0xe01a; tr.create_status = -123;
    tr.stat_fails = 1;
    run("drm-stat-error", AV_HWDEVICE_TYPE_DRM, &drm,"S",AVERROR_EXTERNAL,0,0,0,0);
    tr.stat_fails = 0; tr.device_fails = 1;
    run("drm-info-error", AV_HWDEVICE_TYPE_DRM, &drm,"SG",AVERROR_EXTERNAL,0,0,0,0);
    tr.device_fails = 0; tr.pci = 0;
    run("drm-platform", AV_HWDEVICE_TYPE_DRM, &drm,"SGFC",tr.create_status,0,0,1,0);
    tr.pci = 1; tr.create_status = 29;
    run("drm-pci", AV_HWDEVICE_TYPE_DRM, &drm,"SGFC",tr.create_status,tr.pci_id,0,1,0);
#else
    run("drm-disabled", AV_HWDEVICE_TYPE_DRM, NULL, "", AVERROR(ENOSYS), 0,0,0,0);
#endif
#if CONFIG_CUDA
    CudaFunctions cu = { .cuDeviceGetUuid = trace_uuid, .cuGetErrorName = trace_name, .cuGetErrorString = trace_description };
    AVCUDADeviceContextInternal internal = { .cuda_dl = &cu, .cuda_device = 79 };
    AVCUDADeviceContext cuda = { .internal = &internal };
    tr.uuid_fails = 0; tr.create_status = -245;
    run("cuda", AV_HWDEVICE_TYPE_CUDA, &cuda, "UC",tr.create_status,0,0,0,1);
    tr.uuid_fails = 1;
    run("cuda-failure", AV_HWDEVICE_TYPE_CUDA, &cuda,"UNE",AVERROR_EXTERNAL,0,0,0,0);
#else
    run("cuda-disabled", AV_HWDEVICE_TYPE_CUDA, NULL, "", AVERROR(ENOSYS), 0,0,0,0);
#endif
    printf("%d cases, %d mismatches\n", cases, mismatches);
    return !!mismatches;
}
