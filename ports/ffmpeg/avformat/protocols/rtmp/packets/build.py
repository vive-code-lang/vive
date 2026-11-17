"""Build RTMP chunk streams and AMF0 wire operations."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FRAMING = ('rtmp_packet_reserve', 'rtmp_packet_new', 'rtmp_packet_read', 'rtmp_packet_write')
AMF = ('amf_write_scalar', 'amf_write_text', 'amf_read_scalar', 'amf_read_text',
       'amf_text_matches', 'amf_tag_size', 'amf_field')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    groups = []
    for module, roots in [('framing.vive', FRAMING), ('amf.vive', (*AMF, 'amf_dump_packet'))]:
        src = HERE / module
        groups.append((src, roots, (src,)))
    return archive_exports(out, native, runtime, cc, 'vive_rtmp_packets.h', 'libvive_rtmp_packets.a', groups)
