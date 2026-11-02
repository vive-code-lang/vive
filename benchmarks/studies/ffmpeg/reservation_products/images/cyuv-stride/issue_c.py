"""Run the public checked C registration's original normal provider entry point."""
from pathlib import Path
import sys

project,core,native,output = map(Path,sys.argv[1:5])
sys.path.insert(0,str(project/'ports/ffmpeg'))
from cyuv.build import library
library(output,core,native,sys.argv[5])
