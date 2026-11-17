from avformat.protocols.build import FLAGS, MODULES, library
from . import Package


package = Package(
    feature='protocols', patch='avformat/protocols/ffmpeg.patch', caller='libavformat/file',
    roots=MODULES['file'][:-1], configured_roots=(('HAVE_LSTAT', 'url_file_directory'),),
    additional_callers=(('libavformat/data_uri', MODULES['data']),
                        ('libavformat/subfile', MODULES['subfile']),
                        ('libavformat/concat', MODULES['concat'])),
    library=library, native_options=FLAGS,
)
