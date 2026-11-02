"""Issue the historical DPX archive group and the isolated FITS row controls."""
from pathlib import Path
import os
import shutil
import sys
import tempfile


role, source, output, native, compiler, *inputs = sys.argv[1:]
project, out, native = Path(source), Path(output), Path(native)


def export(tree):
    core = tree/"core"
    port = tree/"ports/ffmpeg"
    sys.path.insert(0,str(port))
    os.environ["VIVE_STDLIB"] = str(core/"std")
    if role == "dpx":
        from dpx.build import library as dpx
        from parser_combine.build import library as combine
        from imagepipe.build import library as imagepipe
        dpx(out,native,compiler,core/"runtime")
        combine(out,native,compiler,core/"runtime")
        imagepipe(out,core,compiler,native=native)
        for header in ("vive_imagepipe.h","imagepipe_adapter.h"):
            shutil.copy2(port/"imagepipe"/header,out/header)
    elif role == "r56":
        from fits.build import library
        library(out,native,compiler,core/"runtime")
    else:
        from avutil.local_exports import archive_exports
        if role == "previous-rows":
            header = "vive_dpx.h"
            shutil.copy2(port/"dpx"/header,out/header)
            modules = [port/"dpx/encode.vive",port/"dpx/decode.vive"]
            groups = [(src,(name,),()) for src,name in zip(modules,("dpx_pack_row","dpx_unpack_row"))]
            archive_exports(out,native,core/"runtime",compiler,header,"libdpx-oldrows.a",groups,
                            flags=("-O3",),inline_private=modules)
        elif role == "fixed":
            header = "fits_vive.h"
            shutil.copy2(port/"fits"/header,out/header)
            src = port/"fits/fixed.vive"
            shutil.copy2(inputs[1],src)
            modules = (port/"fits/pixels.vive",core/"std/ambient_f64.vive")
            archive_exports(out,native,core/"runtime",compiler,header,"libvive_fixed.a",
                            [(src,("fits_s16_fixed",),modules)],
                            flags=("-O3","-fno-math-errno","-include",str(port/"fits/numeric.h")),
                            inline_private=(src,))


if role == "dpx":
    export(project)
else:
    with tempfile.TemporaryDirectory() as temp:
        tree = Path(temp)/"project"
        shutil.copytree(project,tree)
        previous = Path(inputs[0])
        relative = Path("ports/ffmpeg/dpx") if role=="previous-rows" else Path("ports/ffmpeg/fits")
        files = ("encode.vive","decode.vive") if role=="previous-rows" else ("pixels.vive",)
        for file in files:
            shutil.copy2(previous/relative/file,tree/relative/file)
        export(tree)
