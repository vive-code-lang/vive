"""Emit the original external Netpbm leaves and the inline registered controller."""
from pathlib import Path
import importlib
import sys


def main(port, out, native, cc):
    sys.path.insert(0,str(port))
    core = port.parents[1]/'core'
    for module in ('pnm.decoder','pam','pam.decoder','pnm.pgmyuv.decoder','pnm.pfm.decoder','pnm.phm.decoder'):
        importlib.import_module(module+'.build').library(out,core,native,cc)
    importlib.import_module('pnm.controller.build').library(out,native,cc,core/'runtime')


if __name__ == '__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),sys.argv[4])
