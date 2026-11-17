"""Build RTP/RTCP transport and SRTP packet protection for FFmpeg."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
CRYPTO = ('srtp_set_crypto', 'srtp_output_size', 'srtp_seal', 'srtp_open_packet')
TRANSPORT = ('url_rtp_set_remote', 'url_rtp_fec', 'url_rtp_open', 'url_rtp_close',
             'url_rtp_read', 'url_rtp_write')
SECURE = ('url_srtp_open', 'url_srtp_close', 'url_srtp_read', 'url_srtp_write')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    return archive_exports(out, native, runtime, cc, 'vive_rtp.h', 'libvive_rtp.a', [
        (HERE / 'cipher.vive', CRYPTO, (HERE / 'cipher.vive',)),
        (HERE / 'child.vive', ('url_rtp_udp_query',), ()),
        (HERE / 'transport.vive', TRANSPORT, (HERE / 'transport.vive',)),
        (HERE / 'secure.vive', SECURE, (HERE / 'secure.vive',)),
    ])
