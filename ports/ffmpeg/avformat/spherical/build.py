"""Build MOV and Matroska spherical projection interpretation in the original demuxers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
MOV = ("mov_spherical_sv3d", "mov_spherical_vexu", "mov_spherical_xml")
MKV = ("mkv_spherical",)


def library(out, native, cc, runtime):
    include = out / "sphere_formats"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_sphere_formats.h", out / "vive_sphere_formats.h")
    for name in ("fields.h", "mov_adapter.h", "matroska_adapter.h"):
        copyfile(HERE / name, include / name)
    xml = HERE / "xml.vive"
    labels = next(values for name, _, values in checked_tables(native, xml) if name == "mov_xml_keys")
    positions = [0, *(i + 1 for i, byte in enumerate(labels) if byte == 0)]
    offsets = b"".join(pos.to_bytes(4, "big") for pos in positions)
    (include / "xml_keys.h").write_text(
        f"static const uint8_t sphere_xml_text[] = {{ {', '.join(map(str, labels))} }};\n"
        f"static const uint8_t sphere_xml_offsets[] = {{ {', '.join(map(str, offsets))} }};\n")
    mov = HERE / "mov.vive"
    mkv = HERE / "matroska.vive"
    return archive_exports(out, native, runtime, cc, "vive_sphere_formats.h", "libvive_sphere_formats.a",
                           [(mov, MOV[:2], (mov,)), (xml, MOV[2:], (xml, mov)),
                            (mkv, MKV, (mkv, runtime.parent / "std/ambient_f64.vive"))])
