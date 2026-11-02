"""Issue the six checked FFmpeg checksum exports and build their archive or local header."""
from pathlib import Path
import shutil
import subprocess

GROUPS = (("frame", ("framehash_record",)), ("stream", ("hashenc_slot", "hashenc_trailer", "hashenc_hex")),
          ("header", ("framehash_header_tag", "framehash_header_line")))
HEADERS = ("hashenc_adapter.h", "hashenc_vive.h", "header_adapter.h", "packet_adapter.h", "span_adapter.h")


def checked_sources(project, target, current):
    project = project.resolve()
    pending = [project/"ports/ffmpeg/hashenc"/(name+".vive") for name, _ in GROUPS]
    visited = set()
    while pending:
        source = pending.pop()
        if source in visited:
            continue
        visited.add(source)
        body = source.read_text()
        for line in body.splitlines():
            if line.startswith("import ") and line.endswith(".vive"):
                pending.append((source.parent/line.removeprefix("import ")).resolve())
        dest = target/source.relative_to(project)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if current:
            body = "".join(line for line in body.splitlines(keepends=True) if line.strip() != "import storage")
        dest.write_text(body)
    return target/"ports/ffmpeg/hashenc"


def emit(project, directory, native, runtime, cc, *, current=False, local=False):
    directory.mkdir(parents=True, exist_ok=True)
    source = checked_sources(project, directory/"source", current)
    original = project/"ports/ffmpeg/hashenc"
    for name in HEADERS:
        shutil.copyfile(original/name, directory/name)
    objects = []
    header_command = [native, "export-local", "--host-prototypes"]
    for module, names in GROUPS:
        path = source/(module+".vive")
        pairs = [word for name in names for word in (name, "vive_"+name)]
        grant = ["--trust-foreign-module", path]
        subprocess.run([native, "export-many", path, directory, *pairs, *grant], check=True)
        if module != GROUPS[0][0]:
            header_command.append("--from")
        header_command.extend([path, *pairs, *grant])
        for name in names:
            unit = directory/("vive_"+name+".c")
            obj = unit.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-include", directory/"hashenc_vive.h",
                            "-c", unit, "-o", obj], check=True)
            objects.append(obj)
    if local:
        headers = directory/"hashenc_adapter_exports"
        headers.mkdir(exist_ok=True)
        with (headers/"checked.h").open("wb") as output:
            subprocess.run(header_command, check=True, stdout=output)
        shutil.copyfile(project/"ports/ffmpeg/avutil/local_exports.h", headers/"local.h")
        adapter = directory/"hashenc_adapter.h"
        adapter.write_text('#define VIVE_FFMPEG_HOST_HEADER <hashenc_vive.h>\n'
                           '#define VIVE_HASHENC_LOCAL "hashenc_adapter_exports/local.h"\n' + adapter.read_text())
    archive = directory/"libvive_hashenc.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive
