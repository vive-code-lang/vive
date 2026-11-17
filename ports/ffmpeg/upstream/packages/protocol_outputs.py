from avformat.protocols.output.build import MD5, OPTIONS, TEE, library
from . import Package


package = Package(
    feature='url-outputs', patch='avformat/protocols/output/ffmpeg.patch', caller='libavformat/md5proto',
    roots=MD5, library=library, native_options=('--enable-protocol=tee,md5,file,pipe',),
    additional_callers=(('libavformat/teeproto', TEE), ('libavformat/tee_common', OPTIONS)),
)
