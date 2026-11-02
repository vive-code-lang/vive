# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build a documented intermediate-row control against the same selected CAF archive."""
from pathlib import Path
import shlex
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
BORROW = """        put_info_field(pb, entry->key, key);
        put_info_field(pb, entry->value, value);"""
COPY = """        uint64_t size = key + value;
        uint8_t local[1024];
        uint8_t *row = size > sizeof(local) ? av_malloc(size) : local;
        if (!row)
            return AVERROR(ENOMEM);
        uint64_t used;
        bool copied = vive_caf_copy_row((const uint8_t *)entry->key, key,
                                        (const uint8_t *)entry->value, value, row, size, &used);
        if (copied)
            put_info_field(pb, (const char *)row, used);
        if (row != local)
            av_free(row);
        if (!copied)
            return AVERROR_INVALIDDATA;"""
DECL = """extern bool vive_caf_copy_row(const uint8_t *, uint64_t, const uint8_t *, uint64_t,
                              uint8_t *, uint64_t, uint64_t *);
"""


def build(target, source, compiler, runtime, cc):
    checked = target / "vive"
    control = target / "copied-row"
    control.mkdir(exist_ok=True)
    original = (checked / "src/libavformat/cafenc.c").resolve()
    text = original.read_text()
    if text.count(BORROW) != 1:
        raise ValueError("expected the historical borrowed CAF metadata writes")
    host = control / "cafenc.c"
    host.write_text(text.replace("static void put_info_field(", DECL + "static void put_info_field(").replace(BORROW, COPY))
    generated = control / "caf_copy_row.c"
    with generated.open("w") as out:
        subprocess.run([compiler, "export", HERE / "caf_copy.vive", "caf_copy_row", "vive_caf_copy_row"],
                       stdout=out, check=True)
    checked_object = control / "caf_copy_row.o"
    subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", generated, "-o", checked_object], check=True)
    recipes = subprocess.check_output(["make", "-snW", original, "V=1", "libavformat/cafenc.o"],
                                      cwd=checked, text=True)
    command, = (shlex.split(line) for line in recipes.splitlines() if " -o libavformat/cafenc.o " in line)
    host_object = control / "cafenc.o"
    command[command.index("-o") + 1] = str(host_object)
    if "-MF" in command:
        command[command.index("-MF") + 1] = str(control / "cafenc.d")
    command[-1] = str(host)
    subprocess.run([*command, "-I", original.parent], cwd=checked, check=True)
    archive = control / "libavformat.a"
    shutil.copyfile(checked / "libavformat/libavformat.a", archive)
    subprocess.run(["ar", "rcs", archive, host_object, checked_object], check=True)
    for program in ("ffmpeg", "ffprobe", "api"):
        upstream = ("ffprobe" if program == "api" else program) + "_g"
        recipes = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", upstream],
                                          cwd=checked, text=True)
        link, = (shlex.split(line) for line in recipes.splitlines() if " -o " + upstream + " " in line)
        link[link.index("-lavformat")] = str(archive)
        link[link.index(upstream)] = str(control / program)
        if program == "api":
            link = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
            obj = control / "index_client.o"
            subprocess.run([cc, "-O2", "-I", checked, "-I", checked / "src", "-c", source / "index_client.c", "-o", obj],
                           check=True)
            link.insert(link.index(str(control / program)) + 1, str(obj))
        subprocess.run(link, cwd=checked, check=True)
