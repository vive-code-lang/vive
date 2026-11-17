"""Compile the registered Vulkan device and hardware-frame workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from avutil.hwcontext_vulkan.device_create.build import WORKERS as DEVICE_CREATE, extension_catalog
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
WORKERS = {
    "formats": ("vkhwf_lookup", "vkhwf_choose", "vkhwf_constraints", "vkhwf_transfer_formats", "vkhwf_allocate_frame"),
    "queues": ("vkhwq_setup",),
    "synchronization": ("vkhws_extent", "vkhws_prepare"),
    "host_copy": ("vkhwh_copy",),
    "buffer_copy": ("vkhwb_transfer",),
    "device_features": ("vkhwd_chain", "vkhwd_needed"),
    "pool/memory": ("vkhwp_memory", "vkhwp_release_frame", "vkhwp_bind"),
    "pool/images": ("vkhwp_create", "vkhwp_pool"),
    "pool/frames": ("vkhwp_frames_init", "vkhwp_frames_uninit", "vkhwp_get_buffer"),
    "device_state/state": ("vkds_free_device", "vkds_uninit", "vkds_queue_lock", "vkds_init"),
    "device_open": ("vkhwo_open",),
    "routes": ("vkhwr_map", "vkhwr_transfer"),
    "device_derive/derive": ("vkderive_derive",),
    **DEVICE_CREATE,
}
ROOTS = tuple(root for group in WORKERS.values() for root in group)
DRM_ROOTS = ("vkdrm_import_frame", "vkdrm_sync_frame", "vkdrm_export_frame", "vkdrm_unmap")
VAAPI_ROOT = "vkdrm_vaapi"
CUDA_ROOTS = ("vkcuda_transfer", "vkcuda_release")
WORKERS["drm/interop"] = DRM_ROOTS + (VAAPI_ROOT,)
WORKERS["cuda/interop"] = CUDA_ROOTS

def format_catalog(native):
    (_, _, data), = checked_tables(native, HERE / "catalog.vive")
    aspects = {"color": "VK_IMAGE_ASPECT_COLOR_BIT", "plane2": "ASPECT_2PLANE", "plane3": "ASPECT_3PLANE"}
    rows, index = [], []
    for i, row in enumerate(bytes(data).split(b"\0")[:-1]):
        pixel, vk, aspect, planes, images, *separate = row.decode("ascii").split()
        pixel = "AV_PIX_FMT_" + pixel
        formats = ", ".join("VK_FORMAT_" + fmt for fmt in separate)
        rows.append(f"    {{ VK_FORMAT_{vk}, {pixel}, {aspects[aspect]}, {planes}, {images}, "
                    f"{len(separate)}, {{ {formats} }} }},")
        index.append(f"    [{pixel}] = {i + 1},")
    return "\n".join(["static const struct FFVkFormatEntry vk_formats_list[] = {", *rows, "};",
                       "static const uint8_t ff_vkhwf_index[AV_PIX_FMT_NB] = {", *index, "};", ""])


def feature_catalog(native):
    lines = []
    for group, _, data in checked_tables(native, HERE / "feature_catalog.vive"):
        chain = group == "vk_feature_chain"
        lines.append("static const FFVKHWFeature ff_vkhwd_chain[] = {" if chain
                     else "static const size_t ff_vkhwd_fields[] = {")
        for row in bytes(data).split(b"\0")[:-1]:
            guard, member, *metadata = row.decode().split()
            if guard != "-":
                lines.append("#ifdef " + guard)
            offset = f"offsetof(VulkanDeviceFeatures, {member})"
            lines.append("    { " + ", ".join([offset, *metadata]) + " }," if chain else "    " + offset + ",")
            if guard != "-":
                lines.append("#endif")
        lines.append("};")
    return "\n".join(lines) + "\n"


def library(out, native, cc, runtime, *, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.rglob("vk_*.h"):
        copyfile(header, out / header.name)
    (out / "vk_hwformat_catalog.h").write_text(format_catalog(native))
    (out / "vk_hwfeature_catalog.h").write_text(feature_catalog(native))
    (out / "vk_device_extension_catalog.h").write_text(extension_catalog(native))
    groups = [(HERE / (name + ".vive"), roots, (HERE / (name + ".vive"),))
              for name, roots in WORKERS.items()]
    return archive_exports(out, native, runtime, cc, "vk_hwcontext_api.h", "libvive_hwcontext_vulkan.a",
                           groups, flags=flags)
