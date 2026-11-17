"""Install the range cursor used by checked FFmpeg codec providers."""
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory


def install_cursor(directory):
    source = Path(__file__).with_name("vive_vpx_cursor.h")
    with TemporaryDirectory(dir=directory) as staging:
        fresh = Path(staging) / source.name
        copyfile(source, fresh)
        fresh.replace(directory / source.name)
