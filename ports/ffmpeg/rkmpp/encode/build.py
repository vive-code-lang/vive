from pathlib import Path
from rkmpp.build import exports

MODULES = {"config": ("config",), "session": ("open", "close", "flush"),
           "frame": ("receive",), "packet": ("output", "payload")}
ROOTS = tuple("rke_" + name for names in MODULES.values() for name in names)

def library(out, compiler, cc, runtime):
    return exports(Path(__file__).resolve().parent, MODULES, "rke", out, compiler, cc, runtime)
