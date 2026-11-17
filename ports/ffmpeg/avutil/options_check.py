"""Compare public AVOption clients over the stock and checked static libraries."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

PUBLIC = {
    "option_string/interchange.c": (),
    "option_lookup/query.c": (),
    "option_access/access.c": (),
    "option_number/numeric.c": (),
    "option_expression/public.c": (),
    "option_values/public.c": (),
    "option_parse_values/public.c": (),
    "option_arrays/lifecycle.c": (),
    "option_render/public.c": (),
    "option_listing/public.c": (),
    "option_ranges/query.c": (),
    "option_defaults/initialize.c": (),
}
ELF = {
    "option_ranges/query.c": ("av_mallocz",),
    "dict_option/client.c": ("av_strdup",),
    "option_string/public.c": ("av_malloc", "av_realloc"),
    "option_serialize/public.c": ("av_malloc", "av_realloc", "av_strdup", "av_memdup"),
}
PUBLIC_CALLS = {
    "option_access/access.c": (((), ("aliases",)),),
    "option_parse_values/public.c": (
        ((), ()),
        (("log-formats",), ("log-formats",)),
        (("detached",), ("borrowed",)),
    ),
}
LIFETIME = {
    "dict_option/lifetime.c": ((), [(case,) for case in
        ("set-same", "set-same-oom", "copy-self", "apply-success", "apply-failure")]),
    "dict_option/alias.c": (("av_strdup",), [(case,) for case in
        ("get-self", "get-borrow", "get-partial", "get-oom", "array-self-copy",
         "array-inside", "array-borrow", "array-borrow-last", "array-later-error",
         "array-invalid", "array-min", "array-copy-failure", "array-unrelated", "typed-array")]),
}


def executable(source, build, avutil, extra, wraps, path, cc, sanitize):
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    subprocess.run([cc, "-O2", *flags, "-I", build, "-I", build / "src", HERE / source,
                    avutil, *extra, *("-Wl,--wrap=" + s for s in wraps), "-lm", "-pthread",
                    "-o", path], check=True)
    return path


def parser_histories():
    caps = ("cap", "cap-implicit", "cap-empty", "cap-escape", "cap-quoted", "cap-trailing",
            "cap-unknown", "cap-separator", "cap-pair-separator", "cap-both-separators",
            "cap-unmodified-option", "cap-array-failure")
    basic = ("source", "source-error", "key-sep", "pair-sep", "shorthand", "blob-malformed")
    nested = ("blob-source", "dict-source", "dict-key", "array-source", "dict-array-source",
              "blob-shorthand", "array-shorthand", "blob-keys", "dict-pairs", "channel-source",
              "channel-array-keys")
    for mode in ("0", "1"):
        for name in caps:
            yield [name, mode, "0"], []
        for wide in ("0", "1"):
            for name in basic:
                yield [name, mode, wide], []
            for name in nested:
                for failure in ([], ["error"]):
                    yield [name, mode, wide], failure


def check_parser_inputs(stock, vive, avutil, archives, work, cc, sanitize):
    source = "option_string/lifetime.c"
    control = executable(source, stock, stock / "libavutil/libavutil.a", [], (), work / "stock-input", cc, sanitize)
    candidate = executable(source, vive, avutil, archives, (), work / "vive-input", cc, sanitize)
    count = 0
    for args, tail in parser_histories():
        # Stock receives independent input strings and the same mutable option
        # object. This keeps its oracle defined when a setter releases a field.
        expected = subprocess.check_output([control, *args, "detached", *tail])
        actual = subprocess.check_output([candidate, *args, "raw", *tail])
        if actual != expected:
            raise RuntimeError(f"borrowed parser input differed for {args + tail}: {actual!r} != {expected!r}")
        count += 1
    subprocess.run([candidate, "same-output", "0", "0"], check=True, stdout=subprocess.DEVNULL)
    print(f"option string parser matched {count} detached stock input histories")

    binary = executable("option_string/binary_array.c", vive, avutil, archives, (), work / "vive-binary-array", cc, sanitize)
    subprocess.run([binary, "parser"], check=True)


def check(args):
    stock, vive, work = (p.resolve() for p in (args.stock, args.vive, args.work))
    work.mkdir(exist_ok=True, parents=True)
    checked = args.avutil.resolve() if args.avutil else vive / "libavutil/libavutil.a"
    sources = PUBLIC | ELF if sys.platform.startswith("linux") else PUBLIC
    for source, wraps in sources.items():
        name = source.removesuffix(".c").replace("/", "-")
        left = executable(source, stock, stock / "libavutil/libavutil.a", [], wraps,
                          work / ("stock-" + name), args.cc, args.sanitize)
        right = executable(source, vive, checked, args.library, wraps,
                           work / ("vive-" + name), args.cc, args.sanitize)
        for stock_args, vive_args in PUBLIC_CALLS.get(source, (((), ()),)):
            expected = subprocess.check_output([left, *stock_args])
            actual = subprocess.check_output([right, *vive_args])
            label = " ".join((name, *vive_args))
            if expected != actual:
                raise RuntimeError(f"public transcript differs in {label}")
            print(f"{label} matched {len(actual)} bytes")
        if source == "option_arrays/lifecycle.c":
            subprocess.run([right, "ownership"], check=True)
    check_parser_inputs(stock, vive, checked, args.library, work, args.cc, args.sanitize)
    if not sys.platform.startswith("linux"):
        return
    for source, (wraps, cases) in LIFETIME.items():
        binary = executable(source, vive, checked, args.library, wraps, work / source.replace("/", "-"),
                            args.cc, args.sanitize)
        for argv in cases:
            subprocess.run([binary, *argv], check=True, stdout=subprocess.DEVNULL)
        print(f"{source} passed {len(cases)} checked ownership cases")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        cli.add_argument("--" + name, type=Path, required=True)
    cli.add_argument("--avutil", type=Path, help="replacement checked libavutil archive")
    cli.add_argument("--library", action="append", type=Path, default=[])
    cli.add_argument("--cc", default="clang")
    cli.add_argument("--sanitize", action="store_true")
    check(cli.parse_args())
