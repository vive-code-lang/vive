"""Build FFmpeg's shared socket waits, address racing, listener and proxy rules."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
WAITS = ('net_wait_once', 'net_wait_timeout', 'net_sleep_interruptible')
SOCKETS = ('net_socket', 'net_multicast', 'net_listen_socket', 'net_accept_socket',
           'net_listen_bind', 'net_listen_connect')
ROOTS = (*WAITS, *SOCKETS, 'net_connect_race', 'net_no_proxy')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    poll, sockets, race = (HERE / (name + '.vive') for name in ('poll', 'socket', 'race'))
    return archive_exports(out, native, runtime, cc, 'vive_network_support.h', 'libvive_network_support.a', [
        (poll, WAITS, (poll,)),
        (sockets, SOCKETS, (sockets, poll)),
        (race, ('net_connect_race',), (race, sockets, poll)),
        (HERE / 'proxy.vive', ('net_no_proxy',), ()),
    ])
