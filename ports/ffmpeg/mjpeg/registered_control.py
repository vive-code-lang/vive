"""Relink one changed checked provider in the original libavcodec caller."""
import shutil
import subprocess

from avutil.rational.build import recipe
from bsf.annexb_build import library, SAN
from bsf.annexb_controls import edit, relink, source_tree


def changed_binary(product, source, core, work, groups, change, unit, cc, local, sanitize, imports=()):
    provider = source.name
    header = provider+"_vive.h"
    changed = source_tree(work, source, (provider+"_adapter.h", header, *groups))
    for dependency in imports:
        target = changed / dependency
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / dependency, target)
    file, before, after = change
    edit(changed/file, before, after)
    archive = library(changed, work/"link", core, core/".lake/build/bin/nativeC", cc,
                      SAN if sanitize else (), local, groups, header, "VIVE_"+provider.upper()+"_LOCAL")
    obj = None
    if local:
        target = "libavcodec/"+unit+".o"
        flags = recipe(product, "src/libavcodec/"+unit+".c", target, " -o " + target + " ")
        obj = work/"registered.o"
        flags.insert(1, "-I" + str(work/"link"))
        for opt, value in (("-o",obj),("-MT",obj),("-MF",obj.with_suffix(".d"))):
            flags[flags.index(opt)+1] = str(value)
        subprocess.run(flags, cwd=product, check=True)
    relink(product, None, archive, work/"ffmpeg", obj, provider=provider)
    return work/"ffmpeg"
