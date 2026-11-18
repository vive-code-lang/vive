"""Link a hardware encoder parameter probe with the original constructor and level selector."""
from pathlib import Path
import subprocess

from upstream.qoi_upstream_check import link_line
from upstream.registered_client import registered_object


def imports(build, obj):
    return {name.lstrip("_") for name in subprocess.check_output(
        ["nm", "-u", build / obj], text=True).split()}


def registered_probe(native, surface, work, probe, *, params, levels, init, original, root, backends, level_symbols):
    for build, checked in ((native, False), (surface, True)):
        if (root in imports(build, params.with_suffix(".o"))) != checked:
            raise ValueError(f"{build}: unexpected parameter builder")
        encoders = subprocess.check_output([build / "ffmpeg", "-hide_banner", "-encoders"], text=True)
        actual = [name for name, obj in backends if name in encoders and
                  init in imports(build, f"libavcodec/{obj}.o")]
        if not actual:
            raise ValueError(f"{build}: no registered encoder calls {init}")
        print(f"{build.name}: {', '.join(actual)} calls {init}", flush=True)
    renames = [f"-D{name}=original_{name}" for name in level_symbols]
    objects = [
        registered_object(native, params, native / "src" / params, work / "original_params.o",
                          f"-D{init}={original}", *renames),
        registered_object(native, levels, native / "src" / levels, work / "original_levels.o", *renames),
        registered_object(surface, params, probe, work / "probe.o"),
    ]
    exe = work / "compare"
    link = [arg for arg in link_line(surface) if not arg.endswith(".o")]
    link[1:1] = objects
    link[link.index("-o") + 1] = exe
    subprocess.run(link, cwd=surface, check=True)
    return exe
