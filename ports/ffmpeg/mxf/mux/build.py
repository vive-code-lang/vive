"""Build the checked MXF muxer in external-archive or caller-local form."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

ROOTS = {
    "io.vive": ("mxf_mux_rewrite_length", "mxf_mux_set_id", "mxf_mux_material_id"),
    "essence.vive": ("mxf_mux_edit_size", "mxf_mux_d10", "mxf_mux_system", "mxf_mux_random_index"),
    "index.vive": ("mxf_mux_index",),
    "ber_write.vive": ("mxf_mux_write_ber",),
    "partition.vive": ("mxf_mux_partition", "mxf_mux_atom_body", "mxf_mux_footer"),
    "packet.vive": ("mxf_mux_packet", "mxf_mux_annexb"),
    "metadata.vive": ("mxf_mux_metadata", "mxf_mux_utf16"),
    "tags.vive": ("mxf_mux_primer", "mxf_mux_local_tag", "mxf_mux_essence_index",
                  "mxf_mux_codec_ul", "mxf_mux_refs", "mxf_mux_containers"),
    "stream.vive": ("mxf_mux_init", "mxf_mux_timecode", "mxf_mux_timestamp",
                    "mxf_mux_chroma", "mxf_mux_umid_seed"),
    "interleave.vive": ("mxf_mux_compare", "mxf_mux_interleave", "mxf_mux_deinit"),
}


def group(source, procedures):
    trusted = [HERE / source]
    if source != "io.vive":
        trusted.append(HERE / "io.vive")
    if source == "metadata.vive":
        trusted.append(HERE / "tags.vive")
    return HERE / source, procedures, tuple(trusted)


LIBRARY = NativeLibrary(
    HERE, "mxf_mux.h", "mxf_mux_adapter.h", "VIVE_MXF_MUX_LOCAL", "libvive_mxf_mux.a",
    tuple(group(source, names) for source, names in ROOTS.items()),
    host_headers=("mxf_mux_entries.h", "mxf_output_host.h", "mxf_essence_host.h",
                  "mxf_index_host.h", "mxf_partition_host.h", "mxf_packet_host.h",
                  "mxf_interleave_host.h", "mxf_stream_host.h", "mxf_tags_host.h",
                  "mxf_metadata_host.h"),
)


if __name__ == "__main__":
    LIBRARY.main(__doc__)
