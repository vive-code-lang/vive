"""Issue the historical external or co-compiled roots using their own provider builder."""
import importlib
from pathlib import Path
import sys

codec,source,out,native,cc,placement = sys.argv[1:]
project = Path(source)
sys.path.insert(0,str(project/'ports/ffmpeg'))
importlib.import_module(codec+'.build').library(Path(out),project/'core',Path(native),cc,local_exports=placement=='local')
