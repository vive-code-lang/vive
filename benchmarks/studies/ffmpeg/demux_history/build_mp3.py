# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build the registered MP3 callbacks and their historical one-executable controls."""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
MPA = Path("ports/ffmpeg/mpaudio")
EXPORTS = {
    "mpa_sync_start": "packet", "mpa_sync_step": "direct_sync", "mpa_probe_score": "probe",
    "mp3_tag_span": "tags", "mp3_tag_read": "tags", "mp3_tag_toc": "tags", "mp3_tag_crc": "tags",
    "mp3_vbri_span": "tags", "mp3_seek_route": "seek", "mp3_seek_timestamp": "seek",
    "mp3_seek_begin": "seek", "mp3_seek_step": "seek", "mp3_read_packet": "read_packet",
}
REGISTRATIONS = {
    "selected": "ff_mp3_demuxer", "packet-prior": "ff_mp3_packet_prior", "seek-prior": "bench_mp3_prior",
    "seek-tags": "bench_mp3_tags", "seek-single": "bench_mp3_single", "seek-selected": "bench_mp3_seek",
}


def apply(tree, patch):
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(tree.parent))
    subprocess.run(["git", "apply", "--whitespace=nowarn", patch], cwd=tree, env=env, check=True)


def stock_sdk(args):
    if args.stock_build:
        return args.stock_build
    stock = args.cache / "historical/demux-history-stock"
    if (stock / "ffmpeg").is_file() and (stock / "ffprobe").is_file():
        return stock
    stock.mkdir(parents=True, exist_ok=True)
    source = args.ffmpeg_source
    if source is None:
        source = stock.parent / "demux-history-stock-source"
        source.mkdir(parents=True, exist_ok=True)
        subprocess.run(["tar", "-xzf", args.archive, "--strip-components=1", "-C", source], check=True)
    options = ["--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc", "--disable-debug",
               "--enable-static", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
               "--enable-demuxer=mp3,wav,aiff,mov,pcm_s16le", "--enable-muxer=mp3,mov,pcm_s16le,pcm_f32le,null", "--enable-parser=mpegaudio",
               "--enable-decoder=mp3,mp3float,pcm_s16le", "--enable-encoder=pcm_s16le,pcm_f32le",
               "--enable-filter=anull,aformat,aresample", "--cc=" + args.cc]
    with (stock / "build.log").open("w") as log:
        subprocess.run([source / "configure", *options], cwd=stock, stdout=log, stderr=subprocess.STDOUT, check=True)
        subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg", "ffprobe"], cwd=stock,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    return stock


def recipe(stock, changed, target):
    lines = subprocess.check_output(["make", "-snW", changed, "V=1", target], cwd=stock, text=True).splitlines()
    command, = (shlex.split(line) for line in lines if " -o " + target + " " in line)
    return command


def host_object(stock, source, obj, *flags):
    original = (stock / "src/libavformat" / source.name).resolve()
    command = recipe(stock, original, "libavformat/" + source.stem + ".o")
    command[command.index("-o") + 1] = str(obj)
    if "-MF" in command:
        command[command.index("-MF") + 1] = str(obj.with_suffix(".d"))
    command[-1] = str(source)
    subprocess.run([*command, "-I", original.parent, "-DCONFIG_LIBVIVE_MPAUDIO=1", *flags], cwd=stock, check=True)


def checked_object(args, core, folder, module, proc, symbol, adapter):
    generated = folder / (symbol + ".c")
    obj = generated.with_suffix(".o")
    trust = ["--trust-foreign-module", module.parent.parent / "avformat/packet/read.vive"] if proc == "mp3_read_packet" else []
    canonical = "vive_" + proc
    with generated.open("w") as code:
        subprocess.run([args.native_c, "export", module, proc, canonical, *trust], cwd=core, stdout=code, check=True)
    subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime", "-include", adapter,
                    "-c", generated, "-o", obj], check=True)
    if symbol != canonical:
        subprocess.run(["objcopy", "--redefine-sym", canonical + "=" + symbol, obj], check=True)
    return obj


def registration(args, core, stock, selected, work, name, symbol):
    tree = work / name
    shutil.copytree(selected, tree, dirs_exist_ok=True)
    if name != "selected":
        apply(tree, HERE / "sources/variants" / (name + ".patch"))
    port = tree / MPA
    for stem, header in [("demux", "avio"), ("tags", "tags"), ("seek", "seek")]:
        shutil.copyfile(port / "demux" / (header + ".h"), tree / ("vive_mpaudio_" + stem + ".h"))
    obj = tree / ("mp3dec.o" if name == "selected" else name + ".o")
    host_object(stock, tree / "libavformat/mp3dec.c", obj, "-I", tree, "-Dff_mp3_demuxer=" + symbol)
    undefined = subprocess.check_output(["nm", "-u", obj], text=True).split()
    renames, objects = [], [obj]
    for proc, module in EXPORTS.items():
        original = "vive_" + proc
        if original not in undefined:
            continue
        exported = original if name == "selected" else name.replace("-", "_") + "_" + original
        if exported != original:
            renames += ["--redefine-sym", original + "=" + exported]
        objects.append(checked_object(args, core, tree, port / (module + ".vive"), proc, exported, port / "adapter_vive.h"))
    if renames:
        subprocess.run(["objcopy", *renames, obj], check=True)
    return objects


def link(stock, archive, destination, tool, client=None, flags=()):
    target = tool + "_g"
    command = recipe(stock, "libavformat/libavformat.a", target)
    command[command.index("-lavformat")] = str(archive)
    command[command.index(target)] = str(destination)
    if client:
        command = [arg for arg in command if not (arg.startswith("fftools/") and arg.endswith(".o"))]
        obj = destination.with_suffix(".o")
        subprocess.run([command[0], "-O2", "-I", stock, "-I", stock / "src", *flags, "-c", client, "-o", obj], check=True)
        command.insert(command.index(str(destination)) + 1, str(obj))
    subprocess.run(command, cwd=stock, check=True)


def build(args, issuer_revision, ffmpeg):
    stock = stock_sdk(args)
    core = args.native_c.parents[3]
    product = args.cache / "historical/mp3-demux"
    product.mkdir(parents=True, exist_ok=True)
    source = args.sources / "mp3-demux"
    selected = product / "source"
    shutil.copytree(source, selected, dirs_exist_ok=True)
    host = selected / "libavformat"
    host.mkdir(exist_ok=True)
    for file in ("mp3dec.c", "demux.c"):
        shutil.copyfile(stock / "src/libavformat" / file, host / file)
    apply(selected, HERE / "sources/mp3-host.patch")
    work = product / "variants"
    objects = []
    for name, symbol in REGISTRATIONS.items():
        objects.extend(registration(args, core, stock, selected, work, name, symbol))
    for symbol in ("stock_mp3_demuxer", "bench_mp3_stock"):
        obj = work / (symbol + ".o")
        subprocess.run(["objcopy", "--redefine-sym", "ff_mp3_demuxer=" + symbol,
                        stock / "libavformat/mp3dec.o", obj], check=True)
        objects.append(obj)
    provider = work / "demux.o"
    host_object(stock, host / "demux.c", provider)
    byte_crc = checked_object(args, core, work, HERE / "crc_byte.vive", "mp3_crc_byte", "byte_mp3_tag_crc",
                              source / MPA / "adapter_vive.h")
    archive = product / "libavformat.a"
    shutil.copyfile(stock / "libavformat/libavformat.a", archive)
    subprocess.run(["ar", "rcs", archive, provider, byte_crc, *objects], check=True)
    clients = source / MPA / "demux"
    for name in ("seek", "packet", "probe"):
        link(stock, archive, product / name, "ffprobe", clients / (name + "_benchmark.c"))
    for name, crc in (("crc-word", "vive_mp3_tag_crc"), ("crc-byte", "byte_mp3_tag_crc")):
        link(stock, archive, product / name, "ffprobe", clients / "crc_benchmark.c",
             ["-Dprior_mp3_tag_crc=seek_selected_vive_mp3_tag_crc", "-Dvive_mp3_tag_crc=" + crc])
    for arm, library in (("stock", stock / "libavformat/libavformat.a"), ("checked", archive)):
        link(stock, library, product / ("chooser-" + arm), "ffprobe", clients / "content_probe.c")
    switched = work / "switch"
    switched.mkdir(exist_ok=True)
    text = (host / "mp3dec.c").read_text()
    text = text.replace("const FFInputFormat ff_mp3_demuxer =", '#include "switch.h"\nconst FFInputFormat ff_mp3_demuxer =')
    text = text.replace("= mp3_read_probe,", "= history_probe,").replace("= mp3_read_packet,", "= history_packet,")
    (switched / "mp3dec.c").write_text(text)
    host_object(stock, switched / "mp3dec.c", switched / "mp3dec.o", "-I", HERE, "-I", work / "selected",
                "-Dvive_mp3_tag_crc=history_crc")
    selector = switched / "crc-select.o"
    subprocess.run([args.cc, "-O3", "-fPIC", "-I", stock / "src", "-I", stock, "-c", HERE / "crc_select.c",
                    "-o", selector], check=True)
    switch_archive = switched / "libavformat.a"
    shutil.copyfile(archive, switch_archive)
    subprocess.run(["ar", "rcs", switch_archive, switched / "mp3dec.o", selector], check=True)
    for tool in ("ffmpeg", "ffprobe"):
        link(stock, switch_archive, product / tool, tool)
    link(stock, switch_archive, product / "open", "ffprobe", HERE / "open.c")
    for name, symbol in REGISTRATIONS.items():
        if not name.startswith("seek-"):
            continue
        directory = work / name
        unit = directory / "mp3dec.o"
        subprocess.run(["objcopy", "--redefine-sym", symbol + "=ff_mp3_demuxer", directory / (name + ".o"), unit],
                       check=True)
        library = directory / "libavformat.a"
        shutil.copyfile(archive, library)
        subprocess.run(["ar", "rcs", library, unit], check=True)
        link(stock, library, product / ("ffmpeg-" + name), "ffmpeg")
    profiles = json.loads((HERE / "sources/profiles.json").read_text())["profiles"]["mp3-demux"]
    result = {"ffmpeg_revision": ffmpeg, "checked_source": profiles["revision"], "registrations": profiles["variants"],
              "issuer_revision": issuer_revision, "c_compiler": subprocess.check_output([args.cc, "--version"],
              text=True).splitlines()[0], "stock_build": str(stock)}
    (product / "build.json").write_text(json.dumps(result, indent=2) + "\n")
