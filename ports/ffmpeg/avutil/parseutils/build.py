"""Build the public libavutil format, color, clock and info-tag parsers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
VIDEO = ("pu_ratio", "pu_video_size", "pu_video_rate")
COLOR = ("pu_color", "pu_color_index")
CALENDAR = ("avcal_strptime", "avcal_timegm", "avcal_parse_time")
ROOTS = (*VIDEO, *COLOR, "pu_find_tag", *CALENDAR)


def compile_colors(compiler, dest):
    (_, _, values), = checked_tables(compiler, HERE / "colors.vive")
    data = bytes(values)
    entries = []
    p = 0
    while p < len(data):
        r, g, b = data[p:p + 3]
        end = data.index(0, p + 3)
        entries.append((data[p + 3:end].decode("ascii"), r, g, b))
        p = end + 1
    width = max(len(name) for name, *_ in entries) + 1
    rows = [f'typedef struct {{ uint8_t rgb_color[4]; char name[{width}]; }} ColorEntry;',
            'static const ColorEntry color_table[] = {']
    rows += [f'    {{ {{ {r}, {g}, {b}, 0 }}, "{name}" }},' for name, r, g, b in entries]
    dest.write_text("\n".join([*rows, "};", ""]))


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_parseutils.h", link / "vive_parseutils.h")
    compile_colors(compiler, link / "parse_colors.h")
    groups = [(HERE / name, roots, (HERE / name,)) for name, roots in
              (("video.vive", VIDEO), ("color.vive", COLOR), ("tag.vive", ("pu_find_tag",)),
               ("calendar.vive", CALENDAR))]
    return archive_exports(link, compiler, runtime, cc, "vive_parseutils.h", "libvive_parseutils.a", groups)
