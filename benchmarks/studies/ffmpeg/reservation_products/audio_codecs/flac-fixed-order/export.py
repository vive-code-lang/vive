"""Invoke the original FLAC package exporter for the selected Core and port revision."""
from pathlib import Path
import sys

_, source, output, native, compiler = sys.argv[1:]
source=Path(source)
sys.path.insert(0,str(source/"ports/ffmpeg/upstream"))
from flac_build import library

library(Path(output),Path(native),compiler,source)
