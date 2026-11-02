"""Run an original port's checked archive builder in its own source namespace."""
import importlib
from pathlib import Path
import sys


port, source, output, native, compiler = sys.argv[1:]
source = Path(source)
sys.path.insert(0, str(source/"ports/ffmpeg"))
builder = importlib.import_module(port+".build")
builder.library(Path(output), Path(native), compiler, source/"core/runtime")
