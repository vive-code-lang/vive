"""Build the Microsoft Media Server stream header and transport procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ASF = ('url_mms_copy', 'url_mms_index')
HTTP = ('url_mmsh_headers', 'url_mmsh_open', 'url_mmsh_read', 'url_mmsh_time', 'url_mmsh_seek')
TCP = ('url_mmst_send', 'url_mmst_open', 'url_mmst_read', 'url_mmst_close')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    src = HERE/'asf.vive'
    http = HERE/'http.vive'
    commands, tcp = HERE/'tcp_commands.vive', HERE/'tcp.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_mms.h', 'libvive_url_mms.a',
                           [(src, ASF + ('url_mms_guid',), (src,)), (http, HTTP, (http,)),
                            (commands, TCP[:1], (commands,)), (tcp, TCP[1:], (tcp,))])
