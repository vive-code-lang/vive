"""Unpack a pinned FFmpeg source and apply the selected registration patches."""
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile


def source(archive,target,patches):
    if target.is_dir():
        return target
    with tempfile.TemporaryDirectory(dir=target.parent) as temp:
        with tarfile.open(archive) as bundle:
            bundle.extractall(temp,filter='data')
        tree,=Path(temp).iterdir()
        for patch in patches:
            subprocess.run(['git','apply','--whitespace=nowarn',patch],cwd=tree,check=True,
                           env={**os.environ,'GIT_CEILING_DIRECTORIES':str(tree.parent)})
        tree.rename(target)
    return target
