"""Issue the three external MACE exports using the original port builder."""
from pathlib import Path
import sys

_, source, output, native, compiler = sys.argv[1:]
project = Path(source)
sys.path.insert(0,str(project/"ports/ffmpeg"))
from mace.build import library

library(Path(output),project/"core",Path(native),compiler)
