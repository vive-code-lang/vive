"""Relink the preceding builtin hybrid with its original, uncorrected image2 reader."""
import os
import shlex
import subprocess


def build(selected, stock_source, prior, jobs):
    prior.mkdir(parents=True, exist_ok=True)
    avformat = prior / "libavformat"
    avformat.mkdir(exist_ok=True)
    source_view = prior.parent / "src-prior-hybrid"
    selected_source = (selected / "src").resolve()
    (source_view / "libavformat").mkdir(parents=True, exist_ok=True)
    for source in selected_source.iterdir():
        target = source_view / source.name
        if not target.exists():
            target.symlink_to(source)
    for source in (selected_source / "libavformat").iterdir():
        target = source_view / "libavformat" / source.name
        if not target.exists():
            unit = stock_source / "libavformat/img2dec.c" if source.name == "img2dec.c" else source
            target.symlink_to(unit)
    source_link = prior / "src"
    if source_link.is_symlink() and source_link.resolve() != source_view:
        source_link.unlink()
    if not source_link.exists():
        source_link.symlink_to(source_view)
    # Reuse the selected profile's other objects, headers and configured linker.
    for source in selected.iterdir():
        if source.name not in {"libavformat", "ffmpeg", "ffmpeg_g", "ffprobe", "ffprobe_g"}:
            target = prior / source.name
            if not target.exists():
                target.symlink_to(source.resolve())
    for source in (selected / "libavformat").iterdir():
        if source.name not in {"libavformat.a", "img2dec.o", "img2dec.d"}:
            target = avformat / source.name
            if not target.exists():
                target.symlink_to(source.resolve())
    lines = subprocess.check_output(
        ["make", "-sn", "-W", "src/libavformat/img2dec.c", "V=1", "libavformat/img2dec.o"],
        cwd=selected, text=True,
    ).splitlines()
    recipe = shlex.split(next(line for line in lines if "-c" in line.split() and "img2dec.c" in line))
    subprocess.run(recipe, cwd=prior, check=True)
    env = os.environ | {"GIT_CEILING_DIRECTORIES": os.pathsep.join(map(str, (selected.parent, stock_source.parent)))}
    subprocess.run(["make", "-j" + str(jobs), "ffmpeg", "ffprobe"], cwd=prior, env=env, check=True)
