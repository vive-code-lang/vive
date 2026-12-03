"""Compile the borrowed-byte AV1 client through the installed Surface frontend."""
import subprocess


def write_source(root, work):
    source = work/'header.vive'
    subprocess.run([
        root/'surface/vive', 'emit-core-export',
        root/'surface/tests/libraries/borrowed-bytes/av1/costs/program.vive',
        '--entry', 'header', '--core-library', root/'surface/tests/libraries/borrowed-bytes/av1/header.vive',
        '--core-query', 'compiled', '--output', source,
    ], check=True)
    return source
