"""Compare separately compiled and jointly optimized checked H.264 callbacks using identical LLVM inputs."""
from pathlib import Path
import json
import shutil

from benchmarks.studies.ffmpeg.reservation_products.sdk import command, compile_unit, link_tool
from benchmarks.toolchain_sources import issuer_lock
from h264_idct_bench import client


def bitcode(build, upstream, selected, stage, core, names, cc, folder, trace):
    key = "traced" if trace else "release"
    work = folder / key
    work.mkdir(parents=True, exist_ok=True)
    log = work / "build.log"
    name = "libavcodec/h264pred"
    adapter = work / "registration.bc"
    flags = ["-emit-llvm", "-fno-semantic-interposition", "-DCONFIG_LIBVIVE_H264_PRED=1", "-I"+str(stage / "upstream")]
    compile_unit(build, upstream, selected / "source", name, adapter, flags, log)
    modules = [adapter]
    for export in names:
        stem = "h264_pred" if len(names) == 1 else export
        original = (selected / (stem + ".c")).read_text()
        definition = "bool vive_" + export + "("
        if original.count(definition) != 1:
            raise ValueError(f"Cannot locate the single issued definition of vive_{export}")
        candidate = work / (export + ".c")
        candidate.write_text(original.replace(definition, "__attribute__((always_inline)) " + definition, 1))
        module = work / (export + ".bc")
        tracing = ["-Dvive_" + export + "=vive_traced_" + export] if trace else []
        command([cc, "-std=c11", "-O3", "-fPIC", "-fno-semantic-interposition", "-emit-llvm", "-I", core / "runtime",
                 *tracing, "-c", candidate, "-o", module], work, log)
        modules.append(module)
    if trace:
        capture = work / "capture.bc"
        command([cc, "-O3", "-std=c11", "-fPIC", "-fno-semantic-interposition", "-emit-llvm", "-I", stage / "upstream",
                 "-c", stage / "upstream/h264_pred_capture.c", "-o", capture], work, log)
        modules.append(capture)
    return modules


def linked_objects(modules, folder, cc, llvm_link, joined):
    folder.mkdir(parents=True, exist_ok=True)
    log = folder / "build.log"
    if joined:
        module = folder / "registered.bc"
        command([llvm_link, *modules, "-o", module], folder, log)
        modules = [module]
    objects = []
    for module in modules:
        obj = folder / (module.stem + ".o")
        command([cc, "-O3", "-fPIC", "-c", module, "-o", obj], folder, log)
        objects.append(obj)
    return objects


def build_pair(build, upstream, selected, stage, core, names, cc, output, llvm_link=None):
    companion = Path(shutil.which(cc) or cc).resolve().with_name("llvm-link")
    llvm_link = llvm_link or (companion if companion.is_file() else shutil.which("llvm-link"))
    if llvm_link is None:
        raise FileNotFoundError("The specialization study needs llvm-link for the selected Clang version.")
    output.mkdir(parents=True, exist_ok=True)
    programs = {role:output / role for role in ("split","specialized")}
    with issuer_lock(output / "products"):
        if all((path / "build.json").is_file() for path in programs.values()):
            return programs
        for trace in (False, True):
            kind = "traced" if trace else "release"
            modules = bitcode(build, upstream, selected, stage, core, names, cc, output / "modules", trace)
            for role, folder in programs.items():
                objects = linked_objects(modules, folder / kind, cc, llvm_link, role == "specialized")
                link_tool(build, "ffmpeg", folder / ("trace-ffmpeg" if trace else "ffmpeg"), objects, [], folder / "build.log")
                if not trace:
                    client(build, folder / "resident", cc, source=stage / "h264_idct_bench.c", link_objects=objects)
        for role, folder in programs.items():
            receipt = json.loads((selected / "build.json").read_text())
            receipt.update(role=role, native_bytes=(folder / "resident").stat().st_size,
                           ir_link="separate" if role == "split" else "joint",
                           llvm_link=str(llvm_link), always_inline_exports=names,
                           release_objects={p.name:p.stat().st_size for p in (folder / "release").glob("*.o")})
            (folder / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return programs
