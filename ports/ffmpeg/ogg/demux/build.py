"""Checked roots called by FFmpeg's Ogg demuxer."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .registration import write_registration


HERE = Path(__file__).resolve().parent
MODULES = {
    'assembly': ('ogg_assembly_piece', 'ogg_assembly_scan'),
    'body': ('ogg_body_copy', 'ogg_body_read'),
    'clock': ('ogg_clock_take', 'ogg_clock_granule', 'ogg_clock_key'),
    'close': ('ogg_close_stream', 'ogg_close_tracks'),
    'delivery': ('ogg_deliver_packet',),
    'framing': ('ogg_page_fields',),
    'headers': ('ogg_header_read',),
    'intake': ('ogg_probe_header', 'ogg_capture_chunk', 'ogg_capture_read'),
    'lacing': ('ogg_demux_lace_table',),
    'length': ('ogg_duration_read',),
    'pages': ('ogg_page_install',),
    'publication': ('ogg_packet_payload', 'ogg_packet_skip_data'),
    'reset': ('ogg_reset_streams',),
    'save': ('ogg_snapshot_copy', 'ogg_snapshot_save'),
    'seek': ('ogg_seek_run',),
    'snapshot': ('ogg_snapshot_discard', 'ogg_snapshot_restore'),
    'streams': ('ogg_codec_lookup', 'ogg_stream_scan', 'ogg_stream_replace'),
    'tail': ('ogg_tail_run',),
    'timestamp': ('ogg_timestamp_read',),
    'track': ('ogg_track_create',),
    'wire': ('ogg_wire_read',),
}
# These two roots supply the standalone packet-lacing path. When the original
# ogglacing provider is selected, its existing ABI supplies both operations.
STANDALONE = ('ogg_assembly_piece', 'ogg_demux_lace_table')
ROOTS = tuple(name for names in MODULES.values() for name in names if name not in STANDALONE)
DEPENDENCIES = {'assembly': ('transition',), 'body': ('streams',),
                'tail': ('transition',), 'track': ('streams',),
                'delivery': ('publication',), 'pages': ('intake',)}
FOREIGN = {
    'assembly', 'body', 'close', 'delivery', 'headers', 'intake',
    'length', 'publication', 'reset', 'save', 'seek', 'snapshot',
    'streams', 'tail', 'timestamp', 'track', 'wire',
}


def library(out, native, cc, runtime):
    include = out / 'ogg_demux'
    include.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, include / header.name)
    write_registration(native, HERE / 'registration.vive', include)
    groups = []
    for module, names in MODULES.items():
        source = HERE / (module + '.vive')
        grants = [source] if module in FOREIGN else []
        grants.extend(HERE / (name + '.vive') for name in DEPENDENCIES.get(module, ()))
        groups.append((source, names, tuple(grants)))
    return archive_exports(out, native, runtime, cc, 'ogg_demux/demux_abi.h', 'libvive_ogg_demux.a', groups)
