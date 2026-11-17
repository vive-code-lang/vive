"""Regenerate the checked codec tables from the FFmpeg 8.1.1 C declarations."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import re
from audio_codebooks.images import Layout
from audio_codebooks.source import Array, cli, elements, flatten, import_package
from twinvq.codebooks.build import MEMBERS, UNITS, banks


def record_members(source):
    # Keep FFmpeg's contiguous struct; the decoder indexes across its fields.
    rec = re.search(r"struct twinvq_data\s*\{(?P<fields>.*?)\}\s*tab\s*=\s*\{(?P<body>.*?)^\};",
                    source, flags=re.S | re.M)
    fields = {name: (ctype, int(size)) for ctype, name, size in
              re.findall(r"\b(int16_t|float)\s+(\w+)\[(\d+)\];", rec["fields"])}
    result = []
    for item in re.finditer(r"^\.(\w+)\s*=\s*\{(.*?)\}\s*,?", rec["body"], re.M | re.S):
        name, body = item.groups()
        ctype, size = fields.pop(name)
        layout = Layout(MEMBERS, name, ctype, (size,), True, 0)
        result.append(Array(layout, flatten(elements(body), (size,)),
                            rec.start("body") + item.start(), rec.start("body") + item.end()))
    if fields:
        raise ValueError(f"unimported twinvq_data members: {', '.join(fields)}")
    return result


def generate(ffmpeg, config, clang, dest):
    """Import the contiguous TwinVQ record, the MetaSound vectors and RALF VLC banks."""
    import_package(ffmpeg, config, clang, dest, "twinvq-codebooks", "use checked TwinVQ, MetaSound and RALF tables",
                   "twinvq_codebooks/ralfdata_0.h", {unit + ".h": caller for unit, caller in UNITS.items()},
                   extra_arrays={"twinvq_data.h": record_members}, banks=banks)


if __name__ == "__main__":
    cli(generate, HERE)
