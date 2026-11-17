"""Build the registered FFmpeg local and nested URL protocols."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

MODULES = {
    'data': ('url_data_open', 'url_data_read'),
    'subfile': ('url_subfile_open', 'url_subfile_read', 'url_subfile_seek'),
    'file': ('url_file_io', 'url_file_open', 'url_file_seek', 'url_fd_open', 'url_file_check',
             'url_file_delete', 'url_file_move', 'url_file_directory'),
    'concat': ('url_concat_open', 'url_concat_entries', 'url_concat_token', 'url_concat_read',
               'url_concat_seek', 'url_concat_close'),
}
FLAGS = ('--enable-protocol=file,pipe,fd,data,subfile,concat,concatf',
         '--enable-demuxer=data', '--enable-muxer=data')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    groups = [(HERE / (name + '.vive'), roots, (HERE / (name + '.vive'),))
              for name, roots in MODULES.items()]
    return archive_exports(out, native, runtime, cc, 'vive_protocols.h', 'libvive_protocols.a', groups)


if __name__ == '__main__':
    args = annexb_build.options(HERE, __doc__)
    def build_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / 'runtime')
    annexb_build.registered(args, HERE, FLAGS, build_library, version3=False)
