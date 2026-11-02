"""Recount three original PNG renderer sources and reissue their public C exports."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "authoring_history"), str(HERE.parents[3])]
from benchmarks.tokenizer import load_tokenizer, select_environment
from issuers import original_core
from png import BASE, WINDOW, WINDOWS, git_file

WINDOW_REV = "3859745a7f5d4e7df23629f502516a61c447a75a"
ORIGINAL = {"published": [638, 4899, 4843, 30556], "offset": [655, 5059, 5003, 30173],
            "window": [607, 4661, 4608, 27792]}


def source_port(role, directory, programs, sources):
    if programs:
        return programs / role / "ports/ffmpeg"
    tree = directory / role
    port = tree / "ports/ffmpeg"
    port.mkdir(parents=True)
    revision = WINDOW if role == "window" else BASE
    for name in ("png.vive", "png_file.vive", "png_file_raster.vive"):
        origin = BASE if name == "png_file.vive" else revision
        (port / name).write_bytes(git_file(origin, "ports/ffmpeg/" + name, sources))
    if role == "offset":
        subprocess.run(["git", "apply", "--whitespace=nowarn", "--include=ports/ffmpeg/*.vive",
                        WINDOWS / "offset-control.patch"], cwd=tree, check=True,
                       env={**os.environ, "GIT_CEILING_DIRECTORIES": str(directory)})
    return port


def emit(core, port):
    return subprocess.check_output([core / ".lake/build/bin/nativeC", "export", port / "png_file.vive",
                                    "png_file_render", "vive_png_file_render"], cwd=core)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--programs", type=Path, help="original standalone PNG source/product trees")
    parser.add_argument("--sources", type=Path, help="original PNG source snapshots prepared by png.py stage")
    parser.add_argument("--previous-core", type=Path, help="prepared dee9f2332 Core tree")
    parser.add_argument("--core", type=Path, help="prepared 3859745a7 Core tree")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-png-source-issuers")
    parser.add_argument("--tokenizer-env", type=Path, default=os.environ.get("VIVE_BENCH_TOKEN_ENV"))
    parser.add_argument("--out", type=Path, help="retain all emitted C and the recount")
    args = parser.parse_args()
    select_environment(args.tokenizer_env)
    tokenizer = load_tokenizer()
    if tokenizer.__version__ != "0.13.0":
        raise SystemExit("This receipt used tiktoken 0.13.0. Select its environment with --tokenizer-env.")
    encodings = {name: tokenizer.get_encoding(name) for name in ("o200k_base", "cl100k_base")}
    previous = original_core(args.cache, BASE, BASE, lake=args.lake, existing=args.previous_core)
    window = original_core(args.cache, WINDOW_REV, WINDOW_REV, lake=args.lake, existing=args.core)
    with tempfile.TemporaryDirectory(prefix="vive-png-source-") as temporary:
        out = (args.out or Path(temporary)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        rows = []
        for role in ORIGINAL:
            port = source_port(role, Path(temporary), args.programs.resolve() if args.programs else None, args.sources)
            modules = {}
            for name in ("png.vive", "png_file_raster.vive"):
                text = (port / name).read_text()
                modules[name] = {"source_lines": len(text.splitlines()),
                                 **{key: len(encoding.encode(text)) for key, encoding in encodings.items()}}
            counts = {key: sum(module[key] for module in modules.values())
                      for key in ("source_lines", "o200k_base", "cl100k_base")}
            generated = emit(previous if role == "published" else window, port)
            (out / (role + ".c")).write_bytes(generated)
            if args.programs:
                linked_source = args.programs / role / "build/png_file_render.c"
                if linked_source.read_bytes() != generated:
                    raise ValueError(f"{role} differs from the C linked into its qualified standalone program")
            if role == "published":
                same_renderer = emit(window, port) == generated
            rows.append({"role": role, "modules": modules, **counts, "generated_c_bytes": len(generated),
                         "original_lines_o200k_cl100k_c_bytes": ORIGINAL[role]})
        report = {"receipt": "3859745a7:ports/ffmpeg/results/png/windows/README.md",
                  "previous_core": BASE, "window_core": WINDOW_REV, "tokenizer": tokenizer.__version__,
                  "published_c_equal_under_both_issuers": same_renderer,
                  "compared_with_linked_standalone_c": bool(args.programs), "rows": rows}
        encoded = json.dumps(report, indent=2) + "\n"
        if args.out:
            (out / "qualification.json").write_text(encoded)
        print(encoded, end="")


if __name__ == "__main__":
    main()
