"""Build the checked common H.264, HEVC, VVC and LCEVC NAL header reader."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent


class HeaderLibrary(NativeLibrary):
    def build(self, out, core, native, cc, local_exports=True, *, flags=()):
        archive = super().build(out, core, native, cc, local_exports, flags=flags)
        lines = ["/* SPDX-License-Identifier: LGPL-2.1-or-later */"]
        for name, _, data in checked_tables(native, HERE / "names.vive"):
            labels = bytes(data).split(b"\0")[:-1]
            lines.append(f"static const char *const {name}[] = {{")
            lines.extend("    " + c_string(label) + "," for label in labels)
            lines.append("};")
        (out / "nal_header_names.h").write_text("\n".join(lines) + "\n")
        return archive


LIB = HeaderLibrary(HERE, "vive_nal_headers.h", "nal_headers_adapter.h",
                    "VIVE_NAL_HEADERS_LOCAL", "libvive_nal_headers.a",
                    ((HERE / "header.vive", ("h26x_header",), ()),))


if __name__ == "__main__":
    LIB.main(__doc__)
