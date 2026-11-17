"""Build checked FFmpeg buffered I/O procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    'io': ('url_buf_write','url_buf_read','url_buf_feof','url_buf_flush','url_buf_marker','io_next_byte'),
    'dynamic': ('avio_dyn_write','avio_dyn_seek','avio_dyn_open','avio_dyn_finish','avio_dyn_restart'),
    'wire': ('avio_buffered_word','avio_buffer_word','avio_wire_integer','avio_wire_varint','avio_wire_line','avio_wire_lines','avio_wire_get_string','avio_wire_get16','avio_wire_put16'),
    'storage': ('avio_buf_init','avio_buf_grow','avio_buf_limit','avio_buf_rewind','avio_buf_checksum','avio_buf_seekback'),
    'text': ('avio_buf_bprint','avio_buf_read_print','avio_buf_printf','avio_buf_options','avio_buf_strings','avio_buf_put_string','avio_buf_pause','avio_buf_seek_time','avio_buf_checked_read'),
    'seek': ('url_buf_seek','url_buf_size'),
}
ROOTS = tuple(name for group in MODULES.values() for name in group)


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for h in HERE.glob('*.h'): copyfile(h,out/h.name)
    paths=tuple(HERE/(name+'.vive') for name in MODULES)
    groups=[(path,roots,paths) for path,roots in zip(paths,MODULES.values())]
    return archive_exports(out,native,runtime,cc,'vive_aviobuf.h','libvive_aviobuf.a',groups)
