from pathlib import Path
import os

here = Path(__file__).resolve().parent


def fixture(directory, payload, *, direct_words=False, provider=None):
    lib = "std.vector_extend_within" if provider is None else f'"{os.path.relpath(provider, directory)}"'
    names = ("vector_extend_copy_within" if direct_words else
             "vector_extend_from_within, vector_extend_within_finish, "
             "vector_extend_within_into_partial, vector_extend_within_put, vector_extend_within_source")
    workload = os.path.relpath(here / "workload.vive", directory)
    owns = str(payload == "owner").lower()
    direct = str(direct_words).lower()
    path = directory / "trace.vive"
    path.write_text(f'import {lib} ({names})\nimport "{workload}" (Within)\n\n'
                    f'instantiate Within {payload} {owns} {direct} vector_extend\n')
    return path
