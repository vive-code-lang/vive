"""Build UDP and UDPLite callbacks and shared network source filters."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
OPEN = ('url_udp_open', 'url_udp_close')
PEER = ('url_udp_remote_url', 'url_udp_remote_addr')
IO = ('url_udp_read', 'url_udp_write')
WORKERS = ('url_udp_rx_task', 'url_udp_tx_task')
FILTERS = ('url_ip_filter', 'url_ip_parse')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    modules = (('socket.vive', OPEN + ('udp_queue_capacity',)), ('endpoint.vive', PEER),
               ('datagram.vive', IO + WORKERS), ('filters.vive', FILTERS))
    return archive_exports(out, native, runtime, cc, 'vive_udp.h', 'libvive_udp.a',
                           [(HERE / name, roots, (HERE / name,)) for name, roots in modules])
