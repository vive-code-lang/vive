"""Build one historical AVI decoder's external checked roots against its Core runtime."""
from pathlib import Path
import importlib
import sys

name = sys.argv[1]
project, output, native = map(Path,sys.argv[2:5])
sys.path.insert(0,str(project/'ports/ffmpeg'))
importlib.import_module(name+'.build').library(output,project/'core',native,sys.argv[5])
