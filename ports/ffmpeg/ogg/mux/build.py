"""Install the registered Ogg mux workers and their host interface."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .registration import write_registration

HERE = Path(__file__).resolve().parent
HEADERS = tuple("ogg_mux_header_" + part for part in ("build", "ident", "prefix", "comment"))
PAGES = tuple("ogg_mux_page_" + part for part in ("seal", "append", "buffer"))
STREAMS = tuple("ogg_mux_stream_" + part for part in ("init", "close", "xiph_prefix", "theora_info"))
PACKETS = tuple("ogg_mux_" + part for part in ("header", "flush", "packet"))
XIPH = ("xiph_split_headers",)


def library(out, native, cc, runtime):
    include = out / "ogg_mux"
    include.mkdir(parents=True, exist_ok=True)
    write_registration(native, HERE / "registration.vive", include / "formats.h")
    groups = []
    for name, roots in (("headers", HEADERS), ("pages", PAGES), ("streams", STREAMS),
                        ("packets", PACKETS), ("xiph", XIPH)):
        for suffix in ("_abi.h", "_host.h"):
            header = name + suffix
            copyfile(HERE / header, include / header)
        module = HERE / (name + ".vive")
        grants = () if name == "xiph" else (module,)
        if name in ("streams", "packets"):
            grants += (HERE / "pages.vive",)
        groups.append((module, roots, grants))
    return archive_exports(out, native, runtime, cc, "ogg_mux/headers_abi.h", "libvive_ogg_mux.a", groups)
