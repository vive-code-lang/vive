from avformat.protocols.gateway.build import ROOTS, library
from . import Package


package = Package(
    feature='url-gateway', patch='avformat/protocols/gateway/ffmpeg.patch',
    caller='libavformat/ipfsgateway', roots=ROOTS, library=library,
    native_options=('--enable-protocol=ipfs_gateway,ipns_gateway',),
    caller_conditions=(('libavformat/ipfsgateway', 'CONFIG_IPFS_GATEWAY_PROTOCOL'),),
)
