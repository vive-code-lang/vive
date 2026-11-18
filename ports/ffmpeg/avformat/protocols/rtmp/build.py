"""Compile the checked RTMP protocol workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    'tunnel': ('rtmp_tunnel_open', 'rtmp_tunnel_read', 'rtmp_tunnel_write', 'rtmp_tunnel_close', 'rtmp_tunnel_port'),
    'media': ('rtmp_flv_offset', 'rtmp_flv_tag', 'rtmp_flv_aggregate', 'rtmp_append_media', 'rtmp_notify'),
    'control': ('rtmp_control', 'rtmp_dispatch', 'rtmp_get_packet', 'rtmp_read_media'),
    'commands': ('rtmp_command',),
    'session': ('rtmp_names', 'rtmp_open_session'),
    'publish': ('rtmp_write_media', 'rtmp_frame_name', 'rtmp_seek_media', 'rtmp_pause_media', 'rtmp_close_session'),
    'handshake': ('rtmp_client_handshake', 'rtmp_server_handshake'),
    'connect': ('rtmp_connect_object',),
    'invoke': ('rtmp_track_add', 'rtmp_track_find', 'rtmp_send', 'rtmp_invoke', 'rtmp_result',
               'rtmp_invoke_failure', 'rtmp_status_code', 'rtmp_numeric_result'),
    'replies': ('rtmp_server_connect', 'rtmp_server_invoke'),
    'auth': ('rtmp_authenticate',),
    'swf': ('rtmp_swf_file', 'rtmp_swf_verification', 'rtmp_duration_tag'),
}
SESSION_ROOTS = tuple(root for name, roots in MODULES.items() if name != 'tunnel' for root in roots)
TUNNEL_ROOTS = MODULES['tunnel'][:-1]


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    groups = []
    for name, roots in MODULES.items():
        module = HERE / (name + '.vive')
        groups.append((module, roots, (module,)))
    return archive_exports(out, native, runtime, cc, 'vive_url_rtmp.h', 'libvive_url_rtmp.a', groups)
