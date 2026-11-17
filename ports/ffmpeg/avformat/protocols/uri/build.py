"""Build the component parser, path resolver and URL writer."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
ROOTS=('url_uri_components','url_uri_resolve','url_uri_join')


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for h in HERE.glob('*.h'):copyfile(h,out/h.name)
    groups=[(HERE/src,(name,),(HERE/src,)) for src,name in zip(('components.vive','resolve.vive','join.vive'),ROOTS)]
    return archive_exports(out,native,runtime,cc,'vive_url_uri.h','libvive_url_uri.a',groups)
