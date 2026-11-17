"""Build the Surface implementation of libavutil's Base64 API."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables


HERE = Path(__file__).resolve().parent
ROOTS = ("av_b64_encoded_size", "av_b64_encode", "av_b64_decode")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_av_base64.h", "base64_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "overlap_view.h", out / "vive_base64_overlap.h")
    (_, _, alphabet), = checked_tables(compiler, HERE / "alphabet.vive")
    inverse = [255] * 256
    for value, symbol in enumerate(alphabet):
        inverse[symbol] = value
    tables = (("alphabet", alphabet), ("decode_table", inverse))
    (out / "vive_base64_alphabet.h").write_text("".join(
        f"static const uint8_t {name}[] = {{{', '.join(map(str, values))}}};\n"
        for name, values in tables))
    source = HERE / "wire.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_av_base64.h",
                           "libvive_base64.a", [(source, ROOTS, (source,))])
