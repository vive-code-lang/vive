"""Build protocol lookup, unbuffered transfers, URL lifetime and buffered clients."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
LOOKUP = ('url_context_lookup',)
OPEN = ('url_context_create','url_context_open','url_context_connect','url_context_close')
TRANSFER = ('url_context_transfer','url_context_seek','url_context_size')
CLIENT = ('url_client_fdopen','url_client_open','url_client_close','url_client_accept',
          'url_client_handshake','url_client_path','url_client_dir_open','url_client_dir_read',
          'url_client_dir_close','url_client_file')
ROOTS = LOOKUP + OPEN + TRANSFER + CLIENT

lookup, opened, transfer, client = (HERE / f'{name}.vive' for name in ('lookup','open','transfer','client'))
LIBRARY = NativeLibrary(HERE, 'vive_url_context.h', 'context_abi.h', 'VIVE_URL_CONTEXT_LOCAL',
                        'libvive_url_context.a',
                        ((lookup,LOOKUP+('url_context_scheme',),(lookup,)),(opened,OPEN,(opened,lookup)),
                         (transfer,TRANSFER,(transfer,)),(client,CLIENT,(client,))),
                        generated_header=True, host_headers=('client_abi.h','transfer_abi.h'))


def library(out,native,cc,runtime,*,local_exports=False):
    return LIBRARY.build(out,runtime.parent,native,cc,local_exports=local_exports)
