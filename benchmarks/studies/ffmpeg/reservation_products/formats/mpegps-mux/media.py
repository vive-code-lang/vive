# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Restore the exact chronological FFmpeg MPEG-1/MP2 packets used by the registered muxer."""

import lzma
from pathlib import Path

HERE = Path(__file__).resolve().parent


def restore(root, inputs):
    root.mkdir(parents=True, exist_ok=True)
    for count in (35, 560):
        name = f'mpegps-{count}'
        data = (inputs[name].read_bytes() if name in inputs else
                lzma.decompress((HERE / f'packets-{count}.nut.xz').read_bytes()))
        (root / (name + '.nut')).write_bytes(data)
