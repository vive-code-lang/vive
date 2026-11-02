"""Build FFmpeg command products from one stock link line and the checked public adapters."""
from dataclasses import dataclass
import gzip
import json
from pathlib import Path
import re
import shlex
import shutil
import tempfile
import time

import registered
from benchmarks.source_patches import source_cache


OPTIONS = [
    "--disable-everything", "--disable-programs", "--enable-ffmpeg", "--disable-doc", "--disable-debug",
    "--disable-autodetect", "--disable-network", "--disable-shared", "--enable-static", "--disable-avdevice",
    "--enable-protocol=file,pipe", "--enable-demuxer=rawvideo,pcm_s16le,pcm_u8,flac",
    "--enable-muxer=rawvideo,pcm_s16le,pcm_u8,pcm_f32le,flac", "--enable-decoder=rawvideo,pcm_s16le,pcm_u8,flac",
    "--enable-encoder=rawvideo,pcm_s16le,pcm_u8,pcm_f32le,flac",
    "--enable-filter=aloop,aformat,asetnsamples,amix,aresample,asplit,amerge,split,hflip,vstack,areverse,channelmap,apad,format,null,anull",
    "--optflags=-O2", "--extra-cflags=-fno-stack-protector",
]
GROUPS = {
    "buffer": {
        1: "av_buffer_unref", 2: "av_buffer_ref", 4: "av_buffer_create av_buffer_alloc av_buffer_allocz",
        8: "av_buffer_default_free av_buffer_get_ref_count av_buffer_get_opaque av_buffer_is_writable av_buffer_make_writable av_buffer_realloc av_buffer_replace",
        16: "av_buffer_pool_init av_buffer_pool_init2 av_buffer_pool_get av_buffer_pool_uninit av_buffer_pool_buffer_get_opaque",
    },
    "samplefmt": {
        1: "av_get_sample_fmt_name av_get_sample_fmt av_get_alt_sample_fmt av_get_packed_sample_fmt av_get_planar_sample_fmt av_get_sample_fmt_string av_get_bytes_per_sample av_sample_fmt_is_planar",
        2: "av_samples_get_buffer_size av_samples_fill_arrays", 4: "av_samples_alloc av_samples_alloc_array_and_samples",
        8: "av_samples_copy av_samples_set_silence",
    },
}
UNITS = {"fifo": ["fifo"], "audio": ["audio_fifo"], "samplefmt": ["samplefmt"], "buffer": ["buffer"],
         "ungated": ["buffer"], "pool": ["pool"], "buffers": ["buffer", "pool"], "frame": ["frame"], "channels": ["channels"]}


@dataclass(frozen=True)
class Product:
    name: str
    image: Path
    mask: int | None = None


def stock(args, upstream):
    if args.stock_build:
        return args.stock_build.resolve()
    version = registered.run([args.cc, "--version"]).splitlines()[0]
    target = registered.run([args.cc, "-dumpmachine"]).strip()
    out = args.cache / ("cli-stock-" + target + "-" + re.search(r"version ([\d.]+)", version)[1])
    with registered.lock(out.with_suffix(".lock")):
        out.mkdir(parents=True, exist_ok=True)
        if not (out / "ffbuild/config.mak").is_file():
            registered.run([upstream / "configure", *OPTIONS, "--cc=" + args.cc], cwd=out)
        registered.run(["make", "-j" + str(args.jobs), "ffmpeg_g", "libavfilter/framepool.o"], cwd=out)
    return out


def timed_exporter(directory, native):
    script = directory / "nativeC-observer"
    log = directory / "exports.jsonl"
    script.write_text("#!/usr/bin/env python3\nimport json, subprocess, sys, time\n"
                      "begin = time.perf_counter_ns()\n"
                      f"result = subprocess.run([{str(native)!r}, *sys.argv[1:]])\n"
                      f"with open({str(log)!r}, 'a') as stream:\n"
                      "    print(json.dumps({'operation': sys.argv[1], 'ns': time.perf_counter_ns()-begin}), file=stream)\n"
                      "raise SystemExit(result.returncode)\n")
    script.chmod(0o755)
    return script, log


def link_template(build):
    lines = registered.run(["make", "-n", "-j1", "V=1", "-W", "fftools/ffmpeg.o", "ffmpeg_g"], cwd=build)
    return next(shlex.split(line) for line in lines.splitlines() if " -o ffmpeg_g " in line)


def link(build, template, image, objects):
    argv = list(template)
    argv[argv.index("-o") + 1] = str(image)
    first_library = next(i for i, word in enumerate(argv) if word.startswith("-lav"))
    argv[first_library:first_library] = [str(x) for x in objects]
    registered.run(argv, cwd=build)


def prototype(header, name):
    clean = re.sub(r"/\*.*?\*/", "", header, flags=re.S)
    declaration = re.search(r"^[^#{};\n]*\b" + name + r"\s*\([^;{}]*?\)\s*;", clean, flags=re.M)[0]
    declaration = " ".join(declaration[:-1].split())
    arguments = declaration.split(name + "(", 1)[1][:-1]
    parts, start, nesting = [], 0, 0
    for index, char in enumerate(arguments):
        if char == "(":
            nesting += 1
        elif char == ")":
            nesting -= 1
        elif char == "," and not nesting:
            parts.append(arguments[start:index])
            start = index + 1
    parts.append(arguments[start:])
    names = []
    for part in parts:
        pointer = re.search(r"\(\s*\*\s*(\w+)\s*\)", part)
        names.append(pointer[1] if pointer else re.search(r"(\w+)\s*$", part)[1])
    return declaration, ", ".join(names)


def dispatch(directory, group, objects, args, upstream, build):
    """Keep both implementations in one ELF. A process-level mask selects each public call family."""
    unit = objects[0]
    renamed = directory / "checked-api.o"
    groups = {name: bit for bit, names in GROUPS[group].items() for name in names.split()}
    defined = {s.split()[-1] for s in registered.run(["nm", "-g", "--defined-only", unit]).splitlines()
               if s.split() and s.split()[-1].startswith(("av_", "avpriv_", "ff_"))}
    missing = set(groups) - defined
    if missing:
        raise ValueError(f"checked {group} unit lacks {sorted(missing)}")
    names_file = directory / "symbols.txt"
    names_file.write_text("".join(f"{name} checked_{name}\n" for name in sorted(defined)))
    registered.run([shutil.which("llvm-objcopy") or "objcopy", "--redefine-syms=" + str(names_file), unit, renamed])
    body = [f'#include "libavutil/{group}.h"', "#include <stdatomic.h>", "#include <stdio.h>", "#include <stdlib.h>",
            "static unsigned mask, empty_gate;", "static const char *trace;", f"static _Atomic unsigned long counts[{len(groups)}][2], empty, live;",
            '__attribute__((constructor)) static void setup(void) {const char *v=getenv("VIVE_AVUTIL_MASK");mask=v?strtoul(v,0,0):0;trace=getenv("VIVE_AVUTIL_TRACE");empty_gate=getenv("VIVE_AVUTIL_EMPTY_GATE")!=NULL;}']
    header = (upstream / "libavutil" / (group + ".h")).read_text()
    for index, (name, bit) in enumerate(groups.items()):
        declaration, call = prototype(header, name)
        body.extend([f"extern __typeof__({name}) checked_{name}, __real_{name};",
                     declaration.replace(name + "(", "__wrap_" + name + "(") + " {",
                     f"unsigned use_native=(mask & {bit})!=0; if(trace) atomic_fetch_add_explicit(&counts[{index}][use_native],1,memory_order_relaxed);"])
        if name == "av_buffer_unref":
            body.append("if(trace) atomic_fetch_add_explicit(buf && *buf ? &live : &empty,1,memory_order_relaxed);")
            body.append("if(empty_gate && !use_native && (!buf || !*buf))return;")
        body.append(f"if(use_native) return __real_{name}({call}); return checked_{name}({call}); }}")
    body.append('__attribute__((destructor)) static void report(void) { if(!trace)return; FILE *f=fopen(trace,"w");if(!f)abort();')
    for index, (name, bit) in enumerate(groups.items()):
        body.append(f'fprintf(f,"{name} {bit} %lu %lu\\n",atomic_load(&counts[{index}][0]),atomic_load(&counts[{index}][1]));')
    body.append('fprintf(f,"unref_slots 0 %lu %lu\\n",atomic_load(&empty),atomic_load(&live));fclose(f);}')
    source, wrapper = directory / "dispatch.c", directory / "dispatch.o"
    source.write_text("\n".join(body) + "\n")
    registered.run([args.cc, "-std=gnu11", "-O2", "-I", build, "-I", upstream, "-c", source, "-o", wrapper])
    return [wrapper, renamed, *objects[1:], *["-Wl,--wrap," + name for name in groups]]


def elf(image):
    wanted = {"swr_convert", "swri_audio_convert", "av_get_sample_fmt_name", "av_samples_set_silence",
              "vive_unused_placement_witness"}
    names = {}
    for line in registered.run(["nm", "-n", image]).splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[2] in wanted:
            names[fields[2]] = fields[0]
    sections = dict(re.findall(r"\[\s*\d+\]\s+(\.plt|\.text)\s+\w+\s+([\da-f]+)",
                               registered.run(["readelf", "-SW", image])))
    imports = sorted({line.split()[-1].split("@")[0] for line in registered.run(["nm", "-D", image]).splitlines()
                      if " U " in line})
    return {"symbol_addresses": names, "section_addresses": sections, "imports": imports, "executable_bytes": image.stat().st_size}


class Products:
    def __init__(self, args, upstream, build, directory, cores, revisions):
        probes = (probe for revision in revisions.values() for group, packages in UNITS.items()
                  for folder in (directory / revision).glob(group + "-*")
                  if (folder / "registration.json").is_file()
                  for probe in registered.member_patches(folder, packages))
        self.directory = source_cache(directory, "avutil-commands", probes)
        self.args, self.upstream, self.build = args, upstream, build
        for revision in revisions.values():
            (self.directory / revision).mkdir(parents=True, exist_ok=True)
        self.cores, self.revisions, self.template = cores, revisions, link_template(build)
        self.stock = Product("stock", build / "ffmpeg_g")
        self.units, self.images, self.evidence = {}, {}, {}

    def unit(self, issuer, group, linkage):
        key = issuer, group, linkage
        if key in self.units:
            return self.units[key]
        folder = self.directory / self.revisions[issuer] / (group + "-" + linkage)
        receipt = folder / "registration.json"
        with registered.lock(folder.with_suffix(".lock")):
            if not receipt.is_file():
                with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
                    work = Path(tmp)
                    adapters = {}
                    if group == "ungated":
                        canonical = registered.SUBJECTS / "buffer/buffer_vive.h"
                        early = "    av_assert0(vive_buffer_unref((uintptr_t)buf, &out));"
                        gate = "    if (buf && *buf)\n    " + early
                        assert canonical.read_text().count(gate) == 1
                        adapters["buffer"] = work / "ungated.h"
                        adapters["buffer"].write_text(canonical.read_text().replace(gate, early))
                    native, log = timed_exporter(work, self.cores[issuer] / ".lake/build/bin/nativeC")
                    start = time.perf_counter_ns()
                    objects, _, imports = registered.registration(
                        self.args, self.upstream, self.build, work, group, linkage, self.cores[issuer],
                        packages=UNITS[group], native_tool=native, adapters=adapters,
                        issuer_tools=self.args.before_tools if issuer == "before" else None)
                    meta = {"build_wall_ns": time.perf_counter_ns() - start, "exports": [json.loads(row) for row in log.read_text().splitlines()],
                            "host_objects": imports, "objects": [str(p.relative_to(work)) for p in objects]}
                    (work / "registration.json").write_text(json.dumps(meta))
                    work.rename(folder)
            meta = json.loads(receipt.read_text())
        self.evidence["/".join(key)] = meta
        self.units[key] = [folder / path for path in meta["objects"]]
        return self.units[key]

    def image(self, issuer, groups, linkage="external", switch=None):
        label = issuer + "-" + "-".join(groups) + "-" + linkage + ("-dispatch" if switch else "")
        if label in self.images:
            return self.images[label]
        folder = self.directory / self.revisions[issuer] / ("cli-" + label)
        image = folder / "ffmpeg"
        parts = [self.unit(issuer, group, linkage) for group in groups]
        with registered.lock(folder.with_suffix(".lock")):
            if not image.is_file():
                with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
                    work = Path(tmp)
                    objects = [obj for part in parts for obj in part[:-1]] + [parts[0][-1]]
                    if switch:
                        objects = dispatch(work, switch, objects, self.args, self.upstream, self.build)
                    link(self.build, self.template, work / "ffmpeg", objects)
                    work.rename(folder)
        self.images[label] = Product(label, image)
        return self.images[label]

    def placement(self):
        root = self.directory / "stock-placement"
        with registered.lock(root.with_suffix(".lock")):
            root.mkdir(exist_ok=True)
            with gzip.open(registered.HERE / "evidence/samplefmt/residual-linux.json.gz", "rt") as f:
                sources = json.load(f)
            products = []
            for name, source in (("relink", None), ("ret", "stock_control_source"), ("plt", "stock_plt_source")):
                image = root / name
                if not image.is_file():
                    objects = []
                    if source:
                        assembly, obj = root / (name + ".S"), root / (name + ".o")
                        assembly.write_text(sources[source])
                        registered.run([self.args.cc, "-c", assembly, "-o", obj])
                        objects = [obj, "-Wl,-u,vive_unused_placement_witness"]
                    link(self.build, self.template, image, objects)
                products.append(Product("stock-" + name, image))
        return products


def checked_probe(builder, issuer, groups):
    """Observe checked export calls in an untimed external-registration executable."""
    folder = builder.directory / builder.revisions[issuer] / ("probe-" + "-".join(groups))
    image = folder / "ffmpeg"
    parts = [builder.unit(issuer, part, "external") for part in groups]
    with registered.lock(folder.with_suffix(".lock")):
        if image.is_file():
            return image
        with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
            work = Path(tmp)
            includes, entries = [], {}
            for group in groups:
                for name in UNITS[group]:
                    _, _, _, header_name, modules = registered.PACKAGES[name]
                    canonical = registered.SUBJECTS / registered.ORIGINAL.get(name, name)
                    header_path = canonical / header_name
                    includes.append(f'#include "{header_path}"')
                    header = registered.run([builder.args.cc, "-E", "-P", "-x", "c", header_path])
                    for filename, _ in modules:
                        for root in registered.public_roots(canonical / filename, header_path):
                            symbol = "vive_" + root
                            decl, arguments = prototype(header, symbol)
                            entries[symbol] = name, decl, arguments
            body = ["#include <stdatomic.h>", "#include <stdio.h>", "#include <stdlib.h>", *includes,
                    f"static _Atomic unsigned long hits[{len(entries)}];"]
            for index, (symbol, (_, decl, arguments)) in enumerate(entries.items()):
                body.extend([f"extern __typeof__({symbol}) __real_{symbol};",
                             decl.replace(symbol + "(", "__wrap_" + symbol + "(") + " {",
                             f"atomic_fetch_add_explicit(&hits[{index}],1,memory_order_relaxed); return __real_{symbol}({arguments}); }}"])
            body.append('__attribute__((destructor)) static void save(void) {FILE *f=fopen(getenv("VIVE_CHECKED_CALLS"),"w");if(!f)abort();')
            for index, (symbol, (unit, _, _)) in enumerate(entries.items()):
                body.append(f'fprintf(f,"{unit} {symbol} %lu\\n",atomic_load(&hits[{index}]));')
            body.append("fclose(f);}")
            c, obj = work / "probe.c", work / "probe.o"
            c.write_text("\n".join(body) + "\n")
            registered.run([builder.args.cc, "-std=gnu11", "-O2", "-c", c, "-o", obj])
            objects = [obj, *[o for p in parts for o in p[:-1]], parts[0][-1], *["-Wl,--wrap," + x for x in entries]]
            link(builder.build, builder.template, work / "ffmpeg", objects)
            work.rename(folder)
    return image
