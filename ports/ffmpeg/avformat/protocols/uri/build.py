"""Build the component parser, path resolver and URL writer."""
from pathlib import Path

from avutil.local_exports import archive_exports
from native_exports import publish_if_changed

HERE = Path(__file__).resolve().parent
ROOTS = ('url_uri_components', 'url_uri_resolve', 'url_uri_join')


def library(out, native, cc, runtime):
    publish_if_changed(out / 'uri_abi.h', (HERE / 'uri_abi.h').read_bytes())
    groups = [(HERE / src, (name,), (HERE / src,)) for src, name in zip(('components.vive', 'resolve.vive', 'join.vive'), ROOTS)]
    return archive_exports(out, native, runtime, cc, 'vive_url_uri.h', 'libvive_url_uri.a', groups, generated_header=True)
