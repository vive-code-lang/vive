"""Rebuild each expression provider at the FFmpeg member that called it."""
from dataclasses import replace

from reservation_products.filters.build import sdk
from reservation_products.filters.registered import build_actor


def components(study, source, prefix):
    paths = study.manifest["sources"][source]["files"]
    order = ("native-count.patch", "native-arguments.patch", "native-bitwise.patch")
    return [prefix + name for name in order
            if "ports/ffmpeg/avutil/expr/" + name in paths]


def build(study, args):
    for origin in ("git", "official"):
        requested = [(name, role) for name, role in study.manifest["roles"].items()
                     if not args.arm or name in args.arm or origin + "-" + name in args.arm]
        if not requested:
            continue
        upstream = sdk(args, origin)
        for name, role in requested:
            source = role["source"]
            kind = role["kind"]
            pristine = role["provider"] == "original"
            checked = role["provider"] == "checked"
            geq = kind == "geq"
            package = "avfilter/geq" if geq else "avutil/expr"
            patches = [] if pristine else components(study, source, "../../avutil/expr/" if geq else "")
            if geq and not pristine:
                patches = ["native-integrals.patch", *patches]
            if checked:
                patches.append("ffmpeg.patch")
            clients = {"ffmpeg": {}} if geq else {"actor": {"file": kind + ".c"}}
            spec = {"package": package, "module": package.replace("/", ".") + ".build",
                    "members": ["libavfilter/vf_geq", "libavutil/eval"] if geq else ["libavutil/eval"],
                    "clients": clients}
            actor = {"source": source, "provider": checked, "patches": patches,
                     "defines": {"CONFIG_LIBVIVE_AVEXPR": int(checked and not geq),
                                 "CONFIG_LIBVIVE_GEQ": int(checked and geq)}}
            local = replace(study, manifest=study.manifest | {"registered": spec})
            build_actor(local, args, upstream, origin, name, actor)


def jobs(study, products, work):
    from reservation_products.filters.expressions.receiver import jobs as marked_jobs
    return marked_jobs(study, products, work)
