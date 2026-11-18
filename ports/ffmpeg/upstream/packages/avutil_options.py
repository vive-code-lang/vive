"""Registered string, dictionary-valued and serialized AVOptions."""
from functools import partial
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

AVUTIL = Path(__file__).resolve().parents[2] / "avutil"


def archive(directory, stem, feature, modules, link, compiler, cc, runtime):
    interface = f"vive_{stem}.h"
    for header in (interface, stem + "_roots.h", stem + "_adapter.h"):
        copyfile(directory / header, link / header)
    if stem in ("optmap", "optstr"):
        copyfile(directory.parent / "option_value.h", link / "vive_optset.h")
    if stem == "optstr":
        copyfile(directory / "optstr_storage.h", link / "optstr_storage.h")
    groups = [(directory / (module + ".vive"), names,
               tuple(directory / (grant + ".vive") for grant in grants))
              for module, names, grants in modules]
    return archive_exports(link, compiler, runtime, cc, interface,
                           "libvive_" + feature.replace("-", "_") + ".a", groups)


def option_package(feature, folder, stem, modules, configure_only=(), native_patches=(), configured_roots=()):
    directory = AVUTIL / folder
    conditional = {name for _, name in configured_roots}
    names = tuple(name for _, roots, _ in modules for name in roots
                  if name not in configure_only and name not in conditional)
    return Package(feature, f"avutil/{folder}/ffmpeg.patch", "libavutil/opt", names,
                   partial(archive, directory, stem, feature, modules), (),
                   configured_roots=configured_roots, native_patches=native_patches)


packages = (
    option_package("dict-options", "dict_option", "optmap", (
        ("owned", ("optmap_clear", "optmap_same_slot", "optmap_set_text", "optmap_replace",
                   "optmap_get", "optmap_format", "optmap_text_equal", "optmap_is_default",
                   "optmap_apply"), ("owned",)),
    ), configured_roots=(("!CONFIG_LIBVIVE_OPT_ARRAYS", "optmap_clear"),
                         ("!CONFIG_LIBVIVE_OPT_ARRAYS", "optmap_same_slot"),
                         ("!CONFIG_LIBVIVE_OPT_RENDER", "optmap_format"))),
    option_package("option-string", "option_string", "optstr", (
        ("option", ("option_key_value", "option_set_text", "option_read_at"), ("option", "release")),
        ("input", ("option_set_input", "option_copy_text", "option_preserve"), ("input", "release")),
        ("key", ("option_key_span", "option_shorthand_limit"), ()),
    ), configure_only=("option_key_span",), native_patches=("binary-array-layout.patch",)),
    option_package("option-serialize", "option_serialize", "optser", (
        ("serialize", ("option_serialize",), ("serialize",)),
        ("separators", ("option_serialize_separators",), ()),
    ), configure_only=("option_serialize_separators",)),
)
