"""Build the registered Theora stream-header, setup-table and extradata readers."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

modules = {"header": "theora_identification", "setup": "theora_setup", "extradata": "theora_open"}
ROOTS = tuple(modules.values())
sources = tuple((HERE / (module + ".vive"), (root,), (HERE / (module + ".vive"),))
                for module, root in modules.items())
LIBRARY = NativeLibrary(HERE, "theora_vive.h", "theora_adapter.h", "VIVE_THEORA_LOCAL",
                        "libvive_theora.a", sources,
                        host_headers=('theora_host.h',))

library = LIBRARY.build


if __name__ == "__main__":
    LIBRARY.main(__doc__)
