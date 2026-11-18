from pathlib import Path
from rkmpp.build import exports

MODULES = {"session": ("open", "close", "flush"), "input": ("send", "receive"),
           "output": ("drm_format", "picture")}
ROOTS = tuple("rkd_" + name for names in MODULES.values() for name in names)

def library(out, compiler, cc, runtime):
    return exports(Path(__file__).resolve().parent, MODULES, "rkd", out, compiler, cc, runtime)
