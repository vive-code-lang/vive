"""Build socket transport and Gopher URL procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
UNIX = ('url_unix_open', 'url_unix_close')
GOPHER = ('url_gopher_open',)
SOCKET = ('url_socket_io',)
TCP = ('url_tcp_open', 'url_tcp_configure', 'url_tcp_accept', 'url_tcp_shutdown', 'url_tcp_window')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    tcp_dir = HERE.parent / 'tcp'
    for header in (*HERE.glob('*.h'), *tcp_dir.glob('*.h')):
        copyfile(header, out / header.name)
    unix, gopher = HERE / 'unix.vive', HERE / 'gopher.vive'
    socket, tcp = HERE / 'socket.vive', tcp_dir / 'tcp.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_network.h', 'libvive_url_network.a',
                           [(unix, UNIX, (unix, socket)), (gopher, GOPHER + ('url_gopher_request',), (gopher,)),
                            (socket, SOCKET, (socket,)), (tcp, TCP, (tcp, socket))])
