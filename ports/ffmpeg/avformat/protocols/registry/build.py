"""Build URL registry iterators, lookup and pattern filters."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
ROOTS = ('url_registry_next','url_registry_class','url_registry_filter','url_registry_equal')
source = HERE / 'registry.vive'
LIBRARY = NativeLibrary(HERE,'vive_url_registry.h','registry_abi.h','VIVE_URL_REGISTRY_LOCAL',
                        'libvive_url_registry.a',((source,ROOTS,(source,)),), generated_header=True)


def library(out,native,cc,runtime,*,local_exports=False):
    return LIBRARY.build(out,runtime.parent,native,cc,local_exports=local_exports)
