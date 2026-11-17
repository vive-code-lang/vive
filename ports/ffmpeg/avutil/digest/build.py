"""Build checked libavutil digest selection, state transitions and result formats."""
from pathlib import Path

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ENGINE = HERE / "engine.vive"
HASH = HERE / "hash.vive"
HMAC = HERE / "hmac.vive"
ENGINE_ROOTS = ("digest_start", "digest_feed", "digest_finish")
HASH_ROOTS = ("hash_open", "hash_drop", "hash_render")
ROOTS = ("hash_shape", *ENGINE_ROOTS, *HASH_ROOTS)
HMAC_ROOTS = ("hmac_open", "hmac_init", "hmac_final")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    (_, _, catalog), = checked_tables(compiler, HERE / "catalog.vive")
    (_, _, alphabet), = checked_tables(compiler, HERE.parent / "base64/alphabet.vive")
    with (link / "digest_catalog.h").open("w") as header:
        for name, values in (("catalog", catalog), ("base64_alphabet", alphabet)):
            data = ", ".join(str(value) for value in values)
            header.write(f"static const uint8_t ff_vive_{name}[] = {{ {data} }};\n")
    groups = ((HERE / "catalog.vive", ("hash_shape",), ()),
              (ENGINE, ENGINE_ROOTS, (ENGINE,)),
              (HASH, HASH_ROOTS, (HASH, ENGINE)),
              (HMAC, HMAC_ROOTS, (HMAC, ENGINE)))
    return archive_exports(link, compiler, runtime, cc, HERE / "digest_abi.h", "libvive_digest.a", groups)
