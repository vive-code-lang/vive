"""Build the original AVCodec timing client and bind it to each complete codec product."""
from dataclasses import dataclass
from importlib import util
from pathlib import Path
import os
import platform
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from counted import element_induction
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from benchmarks.studies.stdlib.hash_policies.products import build_lock, compiler

PORT = "e60435bcabef21a541954ec597a77a9e815063cc"
CONTROLS = "b883cb505f6ab153b629c808a1ce06ccf8e6392d"
PACKET = Path("benchmarks/cases/ports/ffmpeg/audio/audio_convert")
RESULTS = Path("ports/ffmpeg/results/pcm24")
ACTORS = {"pair": ("stock","original"), "memcpy": ("stock","original","direct"),
          "frozen": ("before","after","cpp","rust"), "counted": ("after","counted","cpp","rust")}
SOURCES = ("ports/ffmpeg/pcm24.vive", "ports/ffmpeg/upstream/pcm24_timing.c",
           "ports/ffmpeg/upstream/pcm24_control.py", "ports/ffmpeg/upstream/pcm24_bench.py",
           *(str(RESULTS / name) for name in ("upstream-timings.tsv","upstream-memcpy-timings.tsv",
             "upstream-benchmark.json","upstream-memcpy-benchmark.json","upstream-memcpy-check.json",
             "upstream-release.json")))
spec = util.spec_from_file_location("pcm24_artifacts", HERE.parent/"reservation_products/audio/pcm24-artifacts/run.py")
artifacts = util.module_from_spec(spec)
spec.loader.exec_module(artifacts)


def stage(args):
    files = {CONTROLS: [str(PACKET/"baseline.cpp"), str(PACKET/"baseline.rs")]} if args.kind in ("frozen","counted") else {}
    return stage_snapshot(args.repo,args.cache,"clock-source-"+args.kind,PORT,
                          {"revision":PORT,"files":SOURCES,"git_files":files})


@dataclass(frozen=True)
class Program:
    image: Path
    observer: Path | None = None

    def run(self, direction, size, cycles):
        if self.observer:
            env = {**os.environ, "DYLD_INSERT_LIBRARIES":str(self.observer), "VIVE_PCM24_DIRECTION":direction,
                   "VIVE_PCM24_SIZE":str(size), "VIVE_PCM24_CYCLES":str(cycles)}
            command = [self.image]
        else:
            env = None
            command = [self.image,direction,str(size),str(cycles)]
        return tuple(map(int,subprocess.check_output(command,env=env,text=True).split()))


def original_images(args, inputs):
    if platform.system()!="Darwin" or args.kind in ("frozen","counted"):
        raise ValueError("--retained-images selects the original stock, SDK-macro and direct-call Mach-O programs on macOS")
    products = args.retained_images.resolve()
    directory = args.cache/"retained-image-clock"
    directory.mkdir(parents=True,exist_ok=True)
    observer = directory/"observe.dylib"
    if not observer.is_file():
        stock = products/"stock"
        unit = directory/"timer.o"
        subprocess.run([args.cc,"-std=c11","-O3","-fPIC","-Dmain=pcm24_timer_main",
                        "-I",stock/"src","-I",stock,"-c",inputs/"ports/ffmpeg/upstream/pcm24_timing.c","-o",unit],check=True)
        subprocess.run([args.cc,"-std=c11","-O3","-dynamiclib","-Wl,-undefined,dynamic_lookup",
                        HERE/"retained_image.c",unit,"-o",observer],check=True)
    images = {"stock":products/"stock/ffmpeg_g","original":products/"vive/ffmpeg_g","direct":products/"direct-control/ffmpeg"}
    return {arm:Program(images[arm],observer) for arm in ACTORS[args.kind]}


def provider(args, arm, inputs, builds, core, directory):
    edition = "after" if arm=="counted" else arm
    archive = directory/("libpcm24-"+arm+".a")
    if archive.is_file():
        return archive
    if arm in ("cpp","rust"):
        wrapper = directory/(arm+"-adapter.o")
        subprocess.run([args.cc,"-std=c11","-O3","-fPIC","-I",core/"runtime",
                        "-DCONVERT="+arm+"_audio_convert","-c",HERE/"packet_adapter.c","-o",wrapper],check=True)
        if arm=="rust":
            subprocess.run([args.rustc,"--edition=2021","--crate-type=staticlib","-Copt-level=3","-Cpanic=abort",
                            inputs/PACKET/"baseline.rs","-o",archive],check=True)
            objects = [wrapper]
        else:
            packet = directory/"cpp-packet.o"
            subprocess.run([args.cxx,"-std=c++20","-O3","-fPIC","-c",inputs/PACKET/"baseline.cpp","-o",packet],check=True)
            objects = [wrapper,packet]
    else:
        cc = args.cc
        if arm=="direct":
            from y4m_build import ffmpeg_link
            cc = ffmpeg_link(builds/"vive")[0]
        objects = []
        for name in ("decode_s24be","encode_s24be"):
            unit = directory/(arm+"-"+name+".c")
            obj = unit.with_suffix(".o")
            if arm=="direct":
                source = (builds/"link"/(name+".c")).read_text()
                if source.count("    memcpy(")!=1:
                    raise ValueError(f"{name} does not contain the original SDK-macro call")
                unit.write_text(source.replace("    memcpy(", "    (memcpy)("))
            elif args.issued_maps:
                shutil.copyfile(args.issued_maps/(edition+"-"+name+".c"),unit)
            else:
                program = inputs/"ports/ffmpeg/pcm24.vive"
                if edition=="after":
                    current = directory/"pcm24.vive"
                    current.write_text(re.sub(r"(?m)^import storage[ \t]*\r?\n","",program.read_text()))
                    program = current
                with unit.open("wb") as output:
                    subprocess.run([core/".lake/build/bin/nativeC","export",program,name,"vive_"+name],stdout=output,check=True)
            if arm=="counted":
                element_induction(unit)
            subprocess.run([cc,"-std=c11","-O3","-fPIC","-I",core/"runtime","-c",unit,"-o",obj],check=True)
            objects.append(obj)
    subprocess.run(["ar","rcs",archive,*objects],check=True)
    return archive


def build(args, inputs):
    if args.retained_images and not args.stage_only:
        return original_images(args,inputs)
    original = artifacts.source(args.repo,args.cache/"artifact-inputs")
    upstream = original/"ports/ffmpeg/upstream"
    sys.path.insert(0,str(upstream))
    import pcm24_bench
    import pcm24_build
    original_core = original/"core"
    editions = ("before","after") if args.kind=="frozen" else ("after",) if args.kind=="counted" else ()
    cores = {role:compiler(args,role,build=not (args.stage_only or args.issued_maps)) for role in editions}
    if args.stage_only:
        return {}
    builds = args.products.resolve() if args.products else artifacts.source_build(args,original,pcm24_build)
    directory = args.cache/("programs-"+args.kind)
    directory.mkdir(parents=True,exist_ok=True)
    actors = {}
    for arm in ACTORS[args.kind]:
        program = directory/("timing-"+arm)
        if not program.is_file():
            archive = None
            if arm not in ("stock","original"):
                edition = "after" if arm=="counted" else arm
                archive = provider(args,arm,inputs,builds,cores.get(edition,original_core),directory)
            pcm24_bench.driver(builds/("stock" if arm=="stock" else "vive"),directory,arm,archive)
        if args.check_only and arm not in ("stock","original"):
            grade = directory/(arm+"-provider-check")
            subprocess.run([args.cc,"-std=c11","-O2",HERE/"provider_check.c",directory/("libpcm24-"+arm+".a"),
                            "-pthread","-ldl","-lm","-o",grade],check=True)
            subprocess.run([grade],check=True)
        actors[arm] = Program(program)
    return actors
